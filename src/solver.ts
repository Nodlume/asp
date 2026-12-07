/**
 * Stable-model search for ground answer set programs: translates a `GroundProgram`
 * into SAT clauses, runs the CDCL solver, and rejects non-stable candidates with
 * lazily added loop formulas.
 */

import type { Predicate } from './build.js';
import { CodecError } from './codec.js';
import { isGLit, type GCount, type GLit, type GroundAtom, type GroundProgram } from './ground.js';
import { SatSolver } from './sat.js';
import { compareTuple, groundKey } from './terms.js';

/** Thrown when solver options are invalid or SAT encoding exceeds `maxVars`. */
export class SolveError extends Error {}

/**
 * One stable model. `get` and `has` query all true atoms via typed `Predicate`
 * handles (regardless of `show`), while `atoms`, `symbols`, and `toString()`
 * reflect the `show` projection.
 */
export interface Model {
  /** Decode all true atoms of `pred` (including hidden predicates) into typed tuples sorted in Clingo term order. */
  get<Args extends readonly unknown[]>(pred: Predicate<Args>): Args[];
  /**
   * Compile-time checked membership test over all true atoms (including hidden predicates).
   * Throws `CodecError` when the number of arguments differs from the predicate's arity.
   */
  has<Args extends readonly unknown[]>(pred: Predicate<Args>, ...args: NoInfer<Args>): boolean;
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
  /** Maximum SAT variables (atoms plus auxiliary gates) allowed during encoding and search. Default 2_000_000. */
  maxVars?: number;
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

interface CompiledAgg {
  item: GCount;
}

interface Support {
  /** SAT literal that is true iff this support's body holds. */
  v: number;
  /** Atom ids occurring positively as direct body or choice-condition literals. */
  directPos: number[];
  /** Ground `#count` body aggregates on this rule. */
  aggs: CompiledAgg[];
  /** Union of `directPos` and positive condition atoms inside `aggs` (for dependency indexing). */
  allPos: number[];
}

const DEFAULT_MAX_VARS = 2_000_000;

/**
 * Compute the stable models of a ground program.
 *
 * Encoding: Clark's completion over the rules (each atom is equivalent to the disjunction
 * of its rule bodies), choice rules as unconstrained supports, `#count` and choice bounds
 * through a unary counter network. A CDCL SAT solver finds models of the completion;
 * each candidate is checked for unfounded sets, and loop formulas are added lazily
 * until the model is stable (the ASSAT approach).
 *
 * After each stable model, a blocking clause over every atom (not just the shown ones)
 * excludes it, so models that differ only in hidden atoms are reported separately and
 * may have identical `symbols`. A constraint or completion clause that is unsatisfiable
 * while encoding returns an unsatisfiable, exhausted result before any search.
 */
export function solve(gp: GroundProgram, options: SolveOptions = {}): SolveResult {
  const maxModels = options.models ?? 1;
  if (typeof maxModels !== 'number' || !Number.isSafeInteger(maxModels)) {
    throw new SolveError(`models option must be a safe integer, got ${String(options.models)}`);
  }
  const maxVars = options.maxVars ?? DEFAULT_MAX_VARS;
  if (typeof maxVars !== 'number' || !Number.isSafeInteger(maxVars) || maxVars < 1) {
    throw new SolveError(`maxVars option must be a positive safe integer, got ${String(options.maxVars)}`);
  }

  const sat = new SatSolver();
  const allocVar = (): number => {
    if (sat.numVars >= maxVars) {
      throw new SolveError(`SAT encoding exceeded maxVars (${maxVars})`);
    }
    return sat.newVar();
  };

  const n = gp.atoms.length;
  const TRUE = allocVar();
  sat.addClause([TRUE]);
  const FALSE = -TRUE;
  const atomVar = new Int32Array(n);
  for (let i = 0; i < n; i++) atomVar[i] = allocVar();
  const supports: Support[][] = Array.from({ length: n }, () => []);
  let loopFormulas = 0;

  // Classical consistency: an atom `p(t1..tk)` and its classical negation `-p(t1..tk)` cannot both hold.
  const atomByCanonicalKey = new Map<string, number>();
  for (let i = 0; i < n; i++) {
    const a = gp.atoms[i];
    const ckey = a.args.length === 0 ? a.name : `${a.name}(${a.args.map(groundKey).join(',')})`;
    atomByCanonicalKey.set(ckey, i);
  }
  for (let i = 0; i < n; i++) {
    const a = gp.atoms[i];
    if (!a.name.startsWith('-')) continue;
    const posName = a.name.slice(1);
    const posKey = a.args.length === 0 ? posName : `${posName}(${a.args.map(groundKey).join(',')})`;
    const posId = atomByCanonicalKey.get(posKey);
    if (posId !== undefined) {
      if (!sat.addClause([-atomVar[posId], -atomVar[i]])) return unsat(sat, loopFormulas);
    }
  }

  // ----------------------------------------------------------- gate helpers
  const conjCache = new Map<string, number>();
  const disjCache = new Map<string, number>();

  // conj/disj return a literal equivalent to the AND/OR of `lits`. Constants fold away
  // and single literals pass through, so the result may be TRUE, FALSE, or a negative
  // literal rather than a fresh gate. Gates are shared via a cache keyed by the sorted set.
  function conj(lits: number[]): number {
    const set = [...new Set(lits)].filter((l) => l !== TRUE);
    if (set.some((l) => l === FALSE)) return FALSE;
    if (set.length === 0) return TRUE;
    if (set.length === 1) return set[0];
    set.sort((a, b) => a - b);
    const key = set.join(',');
    let v = conjCache.get(key);
    if (v !== undefined) return v;
    v = allocVar();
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
    v = allocVar();
    for (const l of set) sat.addClause([-l, v]);
    sat.addClause([-v, ...set]);
    disjCache.set(key, v);
    return v;
  }

  /** Variable equivalent to `lower <= |{true lits}| <= upper`. */
  function countVar(lits: number[], lower: number | null, upper: number | null): number {
    let trueCount = 0;
    const filtered: number[] = [];
    for (const l of lits) {
      if (l === TRUE) trueCount++;
      else if (l !== FALSE) filtered.push(l);
    }
    const m = filtered.length;
    const adjLower = lower !== null ? lower - trueCount : null;
    const adjUpper = upper !== null ? upper - trueCount : null;
    const lo = Math.max(adjLower ?? 0, 0);
    const hi = Math.min(adjUpper ?? m, m);
    if (lo > m || hi < lo) return FALSE;
    if (lo === 0 && hi === m) return TRUE;
    const needed = Math.max(lo, hi + 1 <= m ? hi + 1 : 0);
    // ge[i] = at least i of the literals seen so far are true (unary counter, both directions).
    let ge: number[] = [TRUE];
    for (const t of filtered) {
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

  function aggExternalLit(ca: CompiledAgg, mark: Uint8Array): number {
    const { item } = ca;
    const byTuple = new Map<string, number[]>();
    for (const el of item.elements) {
      if (el.cond.some((l) => !l.neg && mark[l.atom] === 1)) continue;
      const c = conj(el.cond.map(litOf));
      let list = byTuple.get(el.tuple);
      if (!list) byTuple.set(el.tuple, (list = []));
      list.push(c);
    }
    const extTupleVars = [...byTuple.values()].map(disj);
    return countVar(extTupleVars, item.lower, null);
  }

  // ----------------------------------------------------------- encode rules
  for (const rule of gp.rules) {
    const bodyLits: number[] = [];
    const directPos: number[] = [];
    const aggPos: number[] = [];
    const aggs: CompiledAgg[] = [];
    for (const item of rule.body) {
      if (isGLit(item)) {
        bodyLits.push(litOf(item));
        if (!item.neg) directPos.push(item.atom);
      } else {
        const hasPosLower = !item.negated && item.lower !== null && item.lower > 0;
        const byTuple = new Map<string, number[]>();
        for (const el of item.elements) {
          const c = conj(el.cond.map(litOf));
          if (hasPosLower) {
            for (const l of el.cond) if (!l.neg) aggPos.push(l.atom);
          }
          let list = byTuple.get(el.tuple);
          if (!list) byTuple.set(el.tuple, (list = []));
          list.push(c);
        }
        const tupleVars = [...byTuple.values()].map(disj);
        const cv = countVar(tupleVars, item.lower, item.upper);
        bodyLits.push(item.negated ? -cv : cv);
        if (hasPosLower) aggs.push({ item });
      }
    }
    if (rule.head === null && rule.choice === null) {
      if (!sat.addClause(bodyLits.map((l) => -l))) return unsat(sat, loopFormulas);
      continue;
    }
    const body = conj(bodyLits);
    if (rule.head !== null) {
      supports[rule.head].push({
        v: body,
        directPos,
        aggs,
        allPos: [...directPos, ...aggPos],
      });
      sat.addClause([-body, atomVar[rule.head]]);
      continue;
    }
    const choice = rule.choice!;
    const condsByAtom = new Map<number, number[]>();
    for (const el of choice.elements) {
      const elemDirectPos = directPos.slice();
      for (const l of el.cond) if (!l.neg) elemDirectPos.push(l.atom);
      const s = conj([body, ...el.cond.map(litOf)]);
      supports[el.atom].push({
        v: s,
        directPos: elemDirectPos,
        aggs,
        allPos: [...elemDirectPos, ...aggPos],
      });
      let list = condsByAtom.get(el.atom);
      if (!list) condsByAtom.set(el.atom, (list = []));
      list.push(s);
    }
    if (choice.lower !== null || choice.upper !== null) {
      const elementLits: number[] = [];
      for (const [atom, conds] of condsByAtom) {
        elementLits.push(conj([disj(conds), atomVar[atom]]));
      }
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
  for (let a = 0; a < n; a++) for (const s of supports[a]) for (const p of new Set(s.allPos)) dependents[p].push(a);

  // ----------------------------------------------------------- enumerate stable models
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
    // Snapshot which supports currently hold in SAT before addClause resets decision levels.
    const litTrueNow = (l: number) => (l > 0 ? sat.value(l) : !sat.value(-l));
    const activeSupport = new WeakSet<Support>();
    for (const a of unfounded) {
      for (const s of supports[a]) {
        if (litTrueNow(s.v)) activeSupport.add(s);
      }
    }

    // Add loop formulas for the unfounded set and for any SCC subsets not externally supported in `truth`.
    const inU = new Uint8Array(n);
    for (const a of unfounded) inU[a] = 1;
    const candidateSets = [unfounded, ...sccs(unfounded, inU, supports)];
    const outsideSet = new Uint8Array(n);

    for (const set of candidateSets) {
      const mark = new Uint8Array(n);
      for (const a of set) mark[a] = 1;
      for (let a = 0; a < n; a++) outsideSet[a] = truth[a] && !mark[a] ? 1 : 0;

      // Skip proper SCC subsets that already have an external support in the current candidate `truth`.
      if (set !== unfounded) {
        let alreadySupported = false;
        for (const a of set) {
          if (supports[a].some((s) => activeSupport.has(s) && supportFounds(s, outsideSet, truth))) {
            alreadySupported = true;
            break;
          }
        }
        if (alreadySupported) continue;
      }

      const clause: number[] = set.map((a) => -atomVar[a]);
      const external = new Set<number>();
      for (const a of set) {
        for (const s of supports[a]) {
          if (s.directPos.some((p) => mark[p] === 1)) continue;
          const extLit =
            s.aggs.length === 0 ? s.v : conj([s.v, ...s.aggs.map((ca) => aggExternalLit(ca, mark))]);
          if (extLit !== FALSE) external.add(extLit);
        }
      }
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

/** Result for a program found unsatisfiable during encoding, before any model search. */
function unsat(sat: SatSolver, loopFormulas: number): SolveResult {
  return {
    models: [],
    satisfiable: false,
    exhausted: true,
    stats: { conflicts: sat.stats.conflicts, decisions: sat.stats.decisions, loopFormulas, variables: sat.numVars },
  };
}

function aggFounded(agg: GCount, founded: Uint8Array, truth: Uint8Array): boolean {
  const need = agg.lower ?? 0;
  if (need <= 0) return true;
  const foundedTuples = new Set<string>();
  for (const el of agg.elements) {
    let holdsInFounded = true;
    for (const l of el.cond) {
      if (l.neg) {
        if (truth[l.atom]) {
          holdsInFounded = false;
          break;
        }
      } else if (!truth[l.atom] || !founded[l.atom]) {
        holdsInFounded = false;
        break;
      }
    }
    if (holdsInFounded) {
      foundedTuples.add(el.tuple);
      if (foundedTuples.size >= need) return true;
    }
  }
  return false;
}

function supportFounds(s: Support, founded: Uint8Array, truth: Uint8Array): boolean {
  for (const p of s.directPos) {
    if (truth[p] && !founded[p]) return false;
  }
  for (const ca of s.aggs) {
    if (!aggFounded(ca.item, founded, truth)) return false;
  }
  return true;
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
      if (supportFounds(s, founded, truth)) return true;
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

/**
 * Iterative Tarjan's SCCs of the positive dependency graph restricted to `nodes`. Singletons
 * without a self-edge are dropped, as is a component covering all of `nodes`, since `solve`
 * already adds a loop formula for the whole unfounded set.
 */
function sccs(nodes: number[], inSet: Uint8Array, supports: Support[][]): number[][] {
  const index = new Map<number, number>();
  const low = new Map<number, number>();
  const onStack = new Set<number>();
  const tarjanStack: number[] = [];
  const result: number[][] = [];
  let counter = 0;

  const edgesOf = (a: number): number[] => {
    const seen = new Set<number>();
    const out: number[] = [];
    for (const s of supports[a]) {
      for (const p of s.allPos) {
        if (inSet[p] && !seen.has(p)) {
          seen.add(p);
          out.push(p);
        }
      }
    }
    return out;
  };

  interface Frame {
    v: number;
    edges: number[];
    idx: number;
  }

  const callStack: Frame[] = [];

  for (const start of nodes) {
    if (index.has(start)) continue;

    index.set(start, counter);
    low.set(start, counter);
    counter++;
    tarjanStack.push(start);
    onStack.add(start);
    callStack.push({ v: start, edges: edgesOf(start), idx: 0 });

    while (callStack.length > 0) {
      const top = callStack[callStack.length - 1];
      const { v, edges } = top;
      if (top.idx < edges.length) {
        const w = edges[top.idx++];
        if (!index.has(w)) {
          index.set(w, counter);
          low.set(w, counter);
          counter++;
          tarjanStack.push(w);
          onStack.add(w);
          callStack.push({ v: w, edges: edgesOf(w), idx: 0 });
        } else if (onStack.has(w)) {
          low.set(v, Math.min(low.get(v)!, index.get(w)!));
        }
        continue;
      }

      callStack.pop();
      if (callStack.length > 0) {
        const parent = callStack[callStack.length - 1].v;
        low.set(parent, Math.min(low.get(parent)!, low.get(v)!));
      }

      if (low.get(v) === index.get(v)) {
        const comp: number[] = [];
        let w: number;
        do {
          w = tarjanStack.pop()!;
          onStack.delete(w);
          comp.push(w);
        } while (w !== v);
        if (comp.length > 1 || edges.includes(v)) result.push(comp);
      }
    }
  }

  return result.filter((c) => c.length < nodes.length);
}

/**
 * Snapshots the current truth assignment into a `Model`. `has` rebuilds the atom key from
 * the encoded arguments with `groundKey`, so it matches only if that format agrees with
 * the keys on the program's ground atoms.
 */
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
    has<Args extends readonly unknown[]>(pred: Predicate<Args>, ...args: NoInfer<Args>): boolean {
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
