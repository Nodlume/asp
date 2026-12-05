import type { Predicate } from './build.js';
import { CodecError } from './codec.js';
import { isGLit, type GLit, type GroundAtom, type GroundProgram } from './ground.js';
import { SatSolver } from './sat.js';
import { compareTuple, groundKey } from './terms.js';

/**
 * Stable-model search for ground answer set programs: translates a `GroundProgram`
 * into SAT clauses, runs the CDCL solver, and rejects non-stable candidates with
 * lazily added loop formulas.
 */

/**
 * One stable model. `get` and `has` query all true atoms via typed `Predicate`
 * handles (regardless of `show`), while `atoms`, `symbols`, and `toString()`
 * reflect the `show` projection.
 */
export interface Model {
  /** Decode all true atoms of `pred` (including hidden predicates) into typed tuples sorted in Clingo term order. */
  get<Args extends readonly unknown[]>(pred: Predicate<Args>): Args[];
  /** Compile-time checked membership test over all true atoms (including hidden predicates). */
  has<Args extends readonly unknown[]>(pred: Predicate<Args>, ...args: Args): boolean;
  /** True atoms selected by `show` (all atoms when `shows` is `null`), sorted by key. */
  atoms: GroundAtom[];
  /** Every true atom, sorted by key. */
  all: GroundAtom[];
  /** Keys of the shown atoms, e.g. `['col(1,r)', 'col(2,b)']`. */
  symbols: string[];
  /** Shown symbols joined with single spaces. */
  toString(): string;
}

/** Controls how many stable models `solve` enumerates and lets the caller stop early. */
export interface SolveOptions {
  /** Maximum number of models to compute. 0 (or any value <= 0) = all. Default 1. */
  models?: number;
  /** Called for each model; return `false` to stop enumerating. */
  onModel?: (model: Model) => boolean | void;
}

/**
 * Outcome of `solve`. When enumeration stops because of the `models` limit or
 * `onModel`, `exhausted` is false even if no further models exist.
 */
export interface SolveResult {
  /** Stable models in the order they were found. */
  models: Model[];
  /** True if at least one stable model exists. */
  satisfiable: boolean;
  /** True if every stable model was enumerated (no more exist). */
  exhausted: boolean;
  /** SAT solver counters, the number of loop formulas added, and total SAT variables (atoms plus auxiliary gates). */
  stats: { conflicts: number; decisions: number; loopFormulas: number; variables: number };
}

interface Support {
  /** SAT variable that is true iff this support's body holds. */
  v: number;
  /** Atom ids occurring positively in the body (including inside aggregate conditions). */
  pos: number[];
}

/**
 * Compute the stable models of a ground program.
 *
 * Encoding: Clark's completion over the rules (each atom is equivalent to the disjunction
 * of its rule bodies), choice rules as unconstrained supports, `#count` and choice bounds
 * through a unary counter network. A CDCL SAT solver finds models of the completion;
 * each candidate is checked for unfounded sets, and loop formulas are added lazily
 * until the model is stable (the ASSAT approach).
 */
export function solve(gp: GroundProgram, options: SolveOptions = {}): SolveResult {
  const sat = new SatSolver();
  const n = gp.atoms.length;
  const TRUE = sat.newVar();
  sat.addClause([TRUE]);
  const FALSE = -TRUE;
  const atomVar = new Int32Array(n);
  for (let i = 0; i < n; i++) atomVar[i] = sat.newVar();
  const supports: Support[][] = Array.from({ length: n }, () => []);
  let loopFormulas = 0;

  // ----------------------------------------------------------- gate helpers
  const conjCache = new Map<string, number>();
  const disjCache = new Map<string, number>();

  function conj(lits: number[]): number {
    const set = [...new Set(lits)].filter((l) => l !== TRUE);
    if (set.some((l) => l === FALSE)) return FALSE;
    if (set.length === 0) return TRUE;
    if (set.length === 1) return set[0];
    set.sort((a, b) => a - b);
    const key = set.join(',');
    let v = conjCache.get(key);
    if (v !== undefined) return v;
    v = sat.newVar();
    for (const l of set) sat.addClause([-v, l]);
    sat.addClause([v, ...set.map((l) => -l)]);
    conjCache.set(key, v);
    return v;
  }

  function disj(lits: number[]): number {
    const set = [...new Set(lits)].filter((l) => l !== FALSE);
    if (set.some((l) => l === TRUE)) return TRUE;
    if (set.length === 0) return FALSE;
    if (set.length === 1) return set[0];
    set.sort((a, b) => a - b);
    const key = set.join(',');
    let v = disjCache.get(key);
    if (v !== undefined) return v;
    v = sat.newVar();
    for (const l of set) sat.addClause([-l, v]);
    sat.addClause([-v, ...set]);
    disjCache.set(key, v);
    return v;
  }

  /** Variable equivalent to `lower <= |{true lits}| <= upper`. */
  function countVar(lits: number[], lower: number | null, upper: number | null): number {
    const m = lits.length;
    const lo = Math.max(lower ?? 0, 0);
    const hi = Math.min(upper ?? m, m);
    if (lo > m || hi < lo) return FALSE;
    if (lo === 0 && hi === m) return TRUE;
    const needed = Math.max(lo, hi + 1 <= m ? hi + 1 : 0);
    // ge[i] = at least i of the literals seen so far are true (unary counter, both directions).
    let ge: number[] = [TRUE];
    for (const t of lits) {
      const next: number[] = [TRUE];
      for (let i = 1; i <= Math.min(ge.length, needed); i++) {
        const carry = conj([ge[i - 1], t]);
        next.push(i < ge.length ? disj([ge[i], carry]) : carry);
      }
      ge = next;
    }
    const parts: number[] = [];
    if (lo > 0) parts.push(ge[lo]);
    if (hi < m) parts.push(-ge[hi + 1]);
    return conj(parts);
  }

  const litOf = (l: GLit) => (l.neg ? -atomVar[l.atom] : atomVar[l.atom]);

  // ----------------------------------------------------------- encode rules
  for (const rule of gp.rules) {
    const bodyLits: number[] = [];
    const pos: number[] = [];
    for (const item of rule.body) {
      if (isGLit(item)) {
        bodyLits.push(litOf(item));
        if (!item.neg) pos.push(item.atom);
      } else {
        const byTuple = new Map<string, number[]>();
        for (const el of item.elements) {
          const c = conj(el.cond.map(litOf));
          for (const l of el.cond) if (!l.neg) pos.push(l.atom);
          let list = byTuple.get(el.tuple);
          if (!list) byTuple.set(el.tuple, (list = []));
          list.push(c);
        }
        const tupleVars = [...byTuple.values()].map(disj);
        const cv = countVar(tupleVars, item.lower, item.upper);
        bodyLits.push(item.negated ? -cv : cv);
      }
    }
    if (rule.head === null && rule.choice === null) {
      if (!sat.addClause(bodyLits.map((l) => -l))) return unsat(sat, loopFormulas);
      continue;
    }
    const body = conj(bodyLits);
    if (rule.head !== null) {
      supports[rule.head].push({ v: body, pos });
      sat.addClause([-body, atomVar[rule.head]]);
      continue;
    }
    const choice = rule.choice!;
    const elementLits: number[] = [];
    for (const el of choice.elements) {
      const condPos = pos.slice();
      for (const l of el.cond) if (!l.neg) condPos.push(l.atom);
      const s = conj([body, ...el.cond.map(litOf)]);
      supports[el.atom].push({ v: s, pos: condPos });
      elementLits.push(conj([s, atomVar[el.atom]]));
    }
    if (choice.lower !== null || choice.upper !== null) {
      const cv = countVar(elementLits, choice.lower, choice.upper);
      if (!sat.addClause([-body, cv])) return unsat(sat, loopFormulas);
    }
  }
  // Completion: an atom is true only if one of its supports holds.
  for (let a = 0; a < n; a++) {
    const sups = [...new Set(supports[a].map((s) => s.v))];
    if (!sat.addClause([-atomVar[a], ...sups])) return unsat(sat, loopFormulas);
  }

  // Reverse index for the unfounded-set computation: atom -> atoms whose supports mention it positively.
  const dependents: number[][] = Array.from({ length: n }, () => []);
  for (let a = 0; a < n; a++) for (const s of supports[a]) for (const p of new Set(s.pos)) dependents[p].push(a);

  // ----------------------------------------------------------- enumerate stable models
  const maxModels = options.models ?? 1;
  const models: Model[] = [];
  let exhausted = false;
  const truth = new Uint8Array(n);
  const founded = new Uint8Array(n);

  while (sat.solve()) {
    for (let a = 0; a < n; a++) truth[a] = sat.value(atomVar[a]) ? 1 : 0;
    const unfounded = unfoundedSet(truth, founded, supports, dependents, sat);
    if (unfounded.length === 0) {
      const model = makeModel(gp, truth);
      models.push(model);
      const stop = options.onModel?.(model) === false;
      if (stop || (maxModels > 0 && models.length >= maxModels)) break;
      const blocking: number[] = [];
      for (let a = 0; a < n; a++) blocking.push(truth[a] ? -atomVar[a] : atomVar[a]);
      if (!sat.addClause(blocking)) {
        exhausted = true;
        break;
      }
      continue;
    }
    // Add loop formulas for the unfounded set and for each of its strongly connected components.
    const inU = new Uint8Array(n);
    for (const a of unfounded) inU[a] = 1;
    const sets = [unfounded, ...sccs(unfounded, inU, supports)];
    for (const set of sets) {
      const mark = new Uint8Array(n);
      for (const a of set) mark[a] = 1;
      const clause: number[] = set.map((a) => -atomVar[a]);
      const external = new Set<number>();
      for (const a of set) for (const s of supports[a]) if (!s.pos.some((p) => mark[p])) external.add(s.v);
      clause.push(...external);
      loopFormulas++;
      if (!sat.addClause(clause)) {
        exhausted = true;
        break;
      }
    }
    if (exhausted) break;
  }
  if (!sat.satisfiable) exhausted = true;
  return {
    models,
    satisfiable: models.length > 0,
    exhausted,
    stats: { conflicts: sat.stats.conflicts, decisions: sat.stats.decisions, loopFormulas, variables: sat.numVars },
  };
}

function unsat(sat: SatSolver, loopFormulas: number): SolveResult {
  return {
    models: [],
    satisfiable: false,
    exhausted: true,
    stats: { conflicts: sat.stats.conflicts, decisions: sat.stats.decisions, loopFormulas, variables: sat.numVars },
  };
}

/** True atoms that cannot be derived from founded atoms via a support whose body holds. */
function unfoundedSet(
  truth: Uint8Array,
  founded: Uint8Array,
  supports: Support[][],
  dependents: number[][],
  sat: SatSolver,
): number[] {
  const n = truth.length;
  founded.fill(0);
  // A support's `v` may be a bare (possibly negative) literal when the body has a single element.
  const litTrue = (l: number) => (l > 0 ? sat.value(l) : !sat.value(-l));
  const canFound = (a: number): boolean => {
    for (const s of supports[a]) {
      if (!litTrue(s.v)) continue;
      let ok = true;
      for (const p of s.pos) {
        if (truth[p] && !founded[p]) {
          ok = false;
          break;
        }
      }
      if (ok) return true;
    }
    return false;
  };
  const queue: number[] = [];
  for (let a = 0; a < n; a++)
    if (truth[a] && canFound(a)) {
      founded[a] = 1;
      queue.push(a);
    }
  while (queue.length > 0) {
    const a = queue.pop()!;
    for (const d of dependents[a]) {
      if (truth[d] && !founded[d] && canFound(d)) {
        founded[d] = 1;
        queue.push(d);
      }
    }
  }
  const out: number[] = [];
  for (let a = 0; a < n; a++) if (truth[a] && !founded[a]) out.push(a);
  return out;
}

/** Tarjan's SCCs of the positive dependency graph restricted to `nodes`. Singletons without a self-edge are dropped. */
function sccs(nodes: number[], inSet: Uint8Array, supports: Support[][]): number[][] {
  const index = new Map<number, number>();
  const low = new Map<number, number>();
  const onStack = new Set<number>();
  const stack: number[] = [];
  const result: number[][] = [];
  let counter = 0;
  const edges = (a: number): number[] => {
    const out: number[] = [];
    for (const s of supports[a]) for (const p of s.pos) if (inSet[p]) out.push(p);
    return out;
  };
  const visit = (v: number): void => {
    index.set(v, counter);
    low.set(v, counter);
    counter++;
    stack.push(v);
    onStack.add(v);
    for (const w of edges(v)) {
      if (!index.has(w)) {
        visit(w);
        low.set(v, Math.min(low.get(v)!, low.get(w)!));
      } else if (onStack.has(w)) {
        low.set(v, Math.min(low.get(v)!, index.get(w)!));
      }
    }
    if (low.get(v) === index.get(v)) {
      const comp: number[] = [];
      let w: number;
      do {
        w = stack.pop()!;
        onStack.delete(w);
        comp.push(w);
      } while (w !== v);
      if (comp.length > 1 || edges(v).includes(v)) result.push(comp);
    }
  };
  for (const v of nodes) if (!index.has(v)) visit(v);
  return result.filter((c) => c.length < nodes.length);
}

function makeModel(gp: GroundProgram, truth: Uint8Array): Model {
  const all: GroundAtom[] = [];
  for (let a = 0; a < truth.length; a++) if (truth[a]) all.push(gp.atoms[a]);
  all.sort((x, y) => (x.key < y.key ? -1 : x.key > y.key ? 1 : 0));
  const shows = gp.shows;
  const atoms = shows === null ? all : all.filter((a) => shows.some((s) => s.name === a.name && s.arity === a.args.length));
  const keys = new Set(all.map((a) => a.key));
  const symbols = atoms.map((a) => a.key);
  return {
    get<Args extends readonly unknown[]>(pred: Predicate<Args>): Args[] {
      const matching = all.filter((a) => a.name === pred.name && a.args.length === pred.arity);
      matching.sort((x, y) => compareTuple(x.args, y.args));
      return matching.map((a) => pred.codecs.map((c, i) => c.decode(a.args[i])) as unknown as Args);
    },
    has<Args extends readonly unknown[]>(pred: Predicate<Args>, ...args: Args): boolean {
      if (args.length !== pred.arity) {
        throw new CodecError(`predicate "${pred.name}" expects ${pred.arity} argument${pred.arity === 1 ? '' : 's'}, got ${args.length}`);
      }
      const encoded = pred.codecs.map((c, i) => c.encode(args[i]));
      const key = encoded.length === 0 ? pred.name : `${pred.name}(${encoded.map(groundKey).join(',')})`;
      return keys.has(key);
    },
    atoms,
    all,
    symbols,
    toString: () => symbols.join(' '),
  };
}
