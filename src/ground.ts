/**
 * Grounder: turns a program with variables into a propositional program over
 * integer atom ids.
 *
 * Rules are instantiated repeatedly against the set of atoms that could
 * possibly be derived, until a pass adds no new atom (a fixpoint). Ids are
 * then assigned to that set; negative literals on atoms outside it are
 * dropped as trivially true, and rules needing such an atom positively are
 * discarded. Aggregates are grounded as `#count` items (`GCount`).
 */
import { program as normalizeProgram, ruleToString, ruleVarNames, type ProgramInput } from './build.js';
import {
  EvalError,
  arithmeticVars,
  compareOp,
  evalTerm,
  expandTerm,
  groundKey,
  hasExpandableTerm,
  isBound,
  termToString,
  termVars,
  undo,
  unify,
  type Substitution,
} from './terms.js';
import type {
  AggregateLiteral,
  Atom,
  ChoiceElement,
  CmpLiteral,
  ConditionLiteral,
  GroundTerm,
  Literal,
  Program,
  Rule,
  ShowSignature,
  Term,
} from './types.js';

// ------------------------------------------------------------------ ground program types

/** A ground atom that may be derivable; `id` is its index in `GroundProgram.atoms`. */
export interface GroundAtom {
  id: number;
  name: string;
  args: GroundTerm[];
  /** Canonical text, e.g. `edge(1,2)`. */
  key: string;
}

/** A ground literal: atom id, with `neg` set for default negation (`not a`). */
export interface GLit {
  atom: number;
  neg: boolean;
}

/**
 * A ground `#count` aggregate body item. `lower`/`upper` are inclusive
 * bounds, null when absent. Elements whose condition needs an underivable
 * atom positively are dropped, so `elements` may be empty.
 */
export interface GCount {
  kind: 'count';
  negated: boolean;
  lower: number | null;
  upper: number | null;
  /** Distinct tuples are counted once; each tuple may have several alternative conditions. */
  elements: { tuple: string; cond: GLit[] }[];
}

/** One item of a ground rule body; distinguish the variants with `isGLit`. */
export type GBodyItem = GLit | GCount;

/**
 * A ground choice head: each element's atom may be chosen when its condition
 * holds. `lower`/`upper` bound the number chosen, null when absent.
 */
export interface GChoice {
  elements: { atom: number; cond: GLit[] }[];
  lower: number | null;
  upper: number | null;
}

/**
 * A ground rule. `head` set means a normal rule, `choice` set means a choice
 * rule, and both null means an integrity constraint. An empty body is a fact.
 */
export interface GRule {
  /** Head atom id for normal rules, null for constraints and choice rules. */
  head: number | null;
  choice: GChoice | null;
  body: GBodyItem[];
}

/**
 * Output of `ground`: `atoms` indexed by id, rules deduplicated by their
 * ground text, and `shows` copied unchanged from the input program.
 */
export interface GroundProgram {
  atoms: GroundAtom[];
  rules: GRule[];
  shows: ShowSignature[] | null;
}

/** Options for `ground`. */
export interface GroundOptions {
  /** Abort when more than this many ground atoms exist (guards against non-terminating programs). Default 1e6. */
  maxAtoms?: number;
}

/**
 * Thrown for unsafe rules, invalid range/pool placement, non-integer aggregate
 * or choice bounds, and exceeding `maxAtoms`. An `EvalError` while instantiating
 * a rule is not rethrown; that instance is skipped instead.
 */
export class GroundError extends Error {}

/** Type guard separating a plain literal from a `GCount` (checks for an `atom` field). */
export const isGLit = (item: GBodyItem): item is GLit => 'atom' in item;

// ------------------------------------------------------------------ private representations

interface AtomRec {
  name: string;
  args: GroundTerm[];
  key: string;
}

interface KLit {
  atom: AtomRec;
  neg: boolean;
}
interface KCount {
  kind: 'count';
  negated: boolean;
  lower: number | null;
  upper: number | null;
  elements: { tuple: string; cond: KLit[] }[];
}
interface KRule {
  head: AtomRec | null;
  choice: { elements: { atom: AtomRec; cond: KLit[] }[]; lower: number | null; upper: number | null } | null;
  body: (KLit | KCount)[];
}

type PreparedLiteral =
  | { kind: 'pos'; lit: { atom: Atom }; required: Set<string>; sig: string }
  | { kind: 'neg'; lit: { atom: Atom }; required: Set<string> }
  | { kind: 'cmp'; lit: CmpLiteral }
  | { kind: 'agg'; lit: AggregateLiteral; required: Set<string>; elements: { terms: Term[]; condition: PreparedLiteral[] }[] };

interface PreparedRule {
  rule: Rule;
  text: string;
  varNames: Map<string, string>;
  body: PreparedLiteral[];
  choice?: { elements: { atom: Atom; condition: PreparedLiteral[] }[]; lower?: Term; upper?: Term };
}

const sig = (name: string, arity: number) => `${name}/${arity}`;

function literalVars(l: Literal | ConditionLiteral, out: Set<string>): Set<string> {
  switch (l.kind) {
    case 'atom':
      for (const a of l.atom.args) termVars(a, out);
      break;
    case 'cmp':
      termVars(l.left, out);
      termVars(l.right, out);
      break;
    case 'aggregate':
      if (l.lower) termVars(l.lower, out);
      if (l.upper) termVars(l.upper, out);
      for (const e of l.elements) {
        for (const t of e.terms) termVars(t, out);
        for (const c of e.condition) literalVars(c, out);
      }
      break;
  }
  return out;
}

function rejectExpandableInAtom(atom: Atom, text: string): void {
  for (const a of atom.args) {
    if (hasExpandableTerm(a)) {
      throw new GroundError(`range and pool terms are only allowed in rule heads and "=" assignments in "${text}"`);
    }
  }
}

function prepareCondition(lits: ConditionLiteral[], text: string): PreparedLiteral[] {
  return lits.map((l) => prepareLiteral(l, new Set(), text));
}

function prepareLiteral(l: Literal, outsideVars: Set<string>, text: string): PreparedLiteral {
  switch (l.kind) {
    case 'atom': {
      rejectExpandableInAtom(l.atom, text);
      if (l.negated) return { kind: 'neg', lit: l, required: literalVars(l, new Set()) };
      const required = new Set<string>();
      for (const a of l.atom.args) arithmeticVars(a, required);
      return { kind: 'pos', lit: l, required, sig: sig(l.atom.name, l.atom.args.length) };
    }
    case 'cmp':
      return { kind: 'cmp', lit: l };
    case 'aggregate': {
      const own = literalVars(l, new Set());
      const required = new Set<string>();
      for (const v of own) if (outsideVars.has(v)) required.add(v);
      if (l.lower) for (const v of termVars(l.lower)) required.add(v);
      if (l.upper) for (const v of termVars(l.upper)) required.add(v);
      for (const e of l.elements) {
        for (const t of e.terms) {
          if (hasExpandableTerm(t)) {
            throw new GroundError(`range and pool terms are only allowed in rule heads and "=" assignments in "${text}"`);
          }
        }
      }
      return {
        kind: 'agg',
        lit: l,
        required,
        elements: l.elements.map((e) => ({ terms: e.terms, condition: prepareCondition(e.condition, text) })),
      };
    }
  }
}

function prepareRule(rule: Rule): PreparedRule {
  const text = rule.text ?? ruleToString(rule);
  const varNames = ruleVarNames(rule);
  // Variables outside each aggregate: head + other body literals.
  const headVars = new Set<string>();
  if (rule.head.kind === 'atom') for (const a of rule.head.atom.args) termVars(a, headVars);
  if (rule.head.kind === 'choice') {
    for (const e of rule.head.elements) {
      for (const a of e.atom.args) termVars(a, headVars);
      for (const c of e.condition) literalVars(c, headVars);
    }
    if (rule.head.lower) termVars(rule.head.lower, headVars);
    if (rule.head.upper) termVars(rule.head.upper, headVars);
  }
  const body = rule.body.map((l, i) => {
    const outside = new Set(headVars);
    rule.body.forEach((o, j) => {
      if (j !== i) literalVars(o, outside);
    });
    return prepareLiteral(l, outside, text);
  });
  const prepared: PreparedRule = { rule, text, varNames, body };
  if (rule.head.kind === 'choice') {
    prepared.choice = {
      elements: rule.head.elements.map((e: ChoiceElement) => ({ atom: e.atom, condition: prepareCondition(e.condition, text) })),
      lower: rule.head.lower,
      upper: rule.head.upper,
    };
  }
  checkSafety(prepared);
  return prepared;
}

// ------------------------------------------------------------------ static safety

function staticReady(item: PreparedLiteral, bound: Set<string>): boolean {
  if (item.kind !== 'cmp') {
    for (const v of item.required) if (!bound.has(v)) return false;
    return true;
  }
  const lv = termVars(item.lit.left);
  const rv = termVars(item.lit.right);
  const lb = [...lv].every((v) => bound.has(v));
  const rb = [...rv].every((v) => bound.has(v));
  if (lb && rb) return true;
  if (item.lit.op !== '=') return false;
  return (item.lit.left.kind === 'var' && rb) || (item.lit.right.kind === 'var' && lb);
}

function unsafe(vars: Set<string>, varNames: Map<string, string>, text: string): never {
  const names = [...vars].map((v) => varNames.get(v) ?? (v.startsWith('_') ? '_' : v));
  throw new GroundError(`unsafe rule: variable${names.length > 1 ? 's' : ''} ${names.join(', ')} not bound by a positive body literal in "${text}"`);
}

/** Simulate the binding order; bind everything the literals can bind. Throws listing unbound variables. */
function bindAll(items: PreparedLiteral[], bound: Set<string>, varNames: Map<string, string>, text: string): void {
  const remaining = [...items];
  let progress = true;
  while (remaining.length > 0 && progress) {
    progress = false;
    for (let i = 0; i < remaining.length; i++) {
      const it = remaining[i];
      if (!staticReady(it, bound)) continue;
      if (it.kind === 'pos') for (const a of it.lit.atom.args) for (const v of termVars(a)) bound.add(v);
      else if (it.kind === 'cmp' && it.lit.op === '=') {
        if (it.lit.left.kind === 'var') bound.add(it.lit.left.name);
        if (it.lit.right.kind === 'var') bound.add(it.lit.right.name);
      }
      remaining.splice(i, 1);
      progress = true;
      break;
    }
  }
  if (remaining.length > 0) {
    const unbound = new Set<string>();
    for (const it of remaining) {
      if (it.kind === 'cmp') {
        termVars(it.lit.left, unbound);
        termVars(it.lit.right, unbound);
      } else for (const v of it.required) unbound.add(v);
    }
    for (const v of [...unbound]) if (bound.has(v)) unbound.delete(v);
    unsafe(unbound, varNames, text);
  }
}

function requireBound(vars: Set<string>, bound: Set<string>, varNames: Map<string, string>, text: string): void {
  const missing = new Set<string>();
  for (const v of vars) if (!bound.has(v)) missing.add(v);
  if (missing.size > 0) unsafe(missing, varNames, text);
}

function checkSafety(pr: PreparedRule): void {
  const { text, varNames } = pr;
  const bound = new Set<string>();
  bindAll(pr.body, bound, varNames, text);
  for (const it of pr.body) {
    if (it.kind !== 'agg') continue;
    for (const el of it.elements) {
      const local = new Set(bound);
      bindAll(el.condition, local, varNames, text);
      const tv = new Set<string>();
      for (const t of el.terms) termVars(t, tv);
      requireBound(tv, local, varNames, text);
    }
  }
  const head = pr.rule.head;
  if (head.kind === 'atom') {
    const hv = new Set<string>();
    for (const a of head.atom.args) termVars(a, hv);
    requireBound(hv, bound, varNames, text);
  } else if (head.kind === 'choice' && pr.choice) {
    const bv = new Set<string>();
    if (pr.choice.lower) termVars(pr.choice.lower, bv);
    if (pr.choice.upper) termVars(pr.choice.upper, bv);
    requireBound(bv, bound, varNames, text);
    for (const el of pr.choice.elements) {
      const local = new Set(bound);
      bindAll(el.condition, local, varNames, text);
      const av = new Set<string>();
      for (const a of el.atom.args) termVars(a, av);
      requireBound(av, local, varNames, text);
    }
  }
}

// ------------------------------------------------------------------ grounder

class Grounder {
  private readonly possible = new Map<string, AtomRec>();
  private readonly byPred = new Map<string, AtomRec[]>();
  private rules = new Map<string, KRule>();
  private changed = false;
  private readonly maxAtoms: number;

  constructor(
    private readonly program: Program,
    options: GroundOptions,
  ) {
    this.maxAtoms = options.maxAtoms ?? 1_000_000;
  }

  run(): GroundProgram {
    const prepared = this.program.rules.map(prepareRule);
    do {
      this.changed = false;
      this.rules = new Map();
      for (const pr of prepared) this.groundRule(pr);
    } while (this.changed);
    return this.finish();
  }

  private atomRec(name: string, args: GroundTerm[]): AtomRec {
    const key = args.length === 0 ? name : `${name}(${args.map(groundKey).join(',')})`;
    return { name, args, key };
  }

  private addPossible(rec: AtomRec): void {
    if (this.possible.has(rec.key)) return;
    this.possible.set(rec.key, rec);
    const s = sig(rec.name, rec.args.length);
    let list = this.byPred.get(s);
    if (!list) this.byPred.set(s, (list = []));
    list.push(rec);
    this.changed = true;
    if (this.possible.size > this.maxAtoms) throw new GroundError(`more than ${this.maxAtoms} ground atoms; is the program finite?`);
  }

  private ready(item: PreparedLiteral, sub: Substitution): boolean {
    switch (item.kind) {
      case 'pos':
      case 'neg':
      case 'agg':
        for (const v of item.required) if (!sub.has(v)) return false;
        return true;
      case 'cmp': {
        const lb = isBound(item.lit.left, sub);
        const rb = isBound(item.lit.right, sub);
        if (lb && rb) return true;
        if (item.lit.op !== '=') return false;
        return (item.lit.left.kind === 'var' && rb) || (item.lit.right.kind === 'var' && lb);
      }
    }
  }

  /** Enumerate substitutions satisfying `items` (as far as the possible-atom set is concerned). */
  private match(
    items: PreparedLiteral[],
    sub: Substitution,
    trail: string[],
    varNames: Map<string, string>,
    text: string,
    cb: () => void,
  ): void {
    if (items.length === 0) {
      cb();
      return;
    }
    const idx = items.findIndex((it) => this.ready(it, sub));
    if (idx < 0) {
      const unbound = new Set<string>();
      for (const it of items) {
        if (it.kind === 'cmp') {
          termVars(it.lit.left, unbound);
          termVars(it.lit.right, unbound);
        } else for (const v of it.required) unbound.add(v);
      }
      for (const v of [...unbound]) if (sub.has(v)) unbound.delete(v);
      unsafe(unbound, varNames, text);
    }
    const item = items[idx];
    const rest = items.slice(0, idx).concat(items.slice(idx + 1));
    switch (item.kind) {
      case 'pos': {
        const candidates = this.byPred.get(item.sig);
        if (!candidates) return;
        const n = candidates.length;
        for (let i = 0; i < n; i++) {
          const rec = candidates[i];
          const mark = trail.length;
          let ok = true;
          for (let k = 0; k < rec.args.length && ok; k++) ok = unify(item.lit.atom.args[k], rec.args[k], sub, trail);
          if (ok) this.match(rest, sub, trail, varNames, text, cb);
          undo(sub, trail, mark);
        }
        return;
      }
      case 'neg':
      case 'agg':
        this.match(rest, sub, trail, varNames, text, cb);
        return;
      case 'cmp': {
        const { left, right, op } = item.lit;
        const lb = isBound(left, sub);
        const rb = isBound(right, sub);
        if (lb && rb) {
          let holds: boolean;
          try {
            holds = compareOp(op, evalTerm(left, sub), evalTerm(right, sub));
          } catch (e) {
            if (e instanceof EvalError) return;
            throw e;
          }
          if (holds) this.match(rest, sub, trail, varNames, text, cb);
          return;
        }
        const [v, valueTerm] = left.kind === 'var' && !lb ? [left.name, right] : [(right as { name: string }).name, left];
        let values: GroundTerm[];
        try {
          values = expandTerm(valueTerm, sub);
        } catch (e) {
          if (e instanceof EvalError) return;
          throw e;
        }
        for (const value of values) {
          const mark = trail.length;
          sub.set(v, value);
          trail.push(v);
          this.match(rest, sub, trail, varNames, text, cb);
          undo(sub, trail, mark);
        }
        return;
      }
    }
  }

  private groundAtom(atom: Atom, sub: Substitution): AtomRec {
    return this.atomRec(atom.name, atom.args.map((a) => evalTerm(a, sub)));
  }

  private expandAtom(atom: Atom, sub: Substitution): AtomRec[] {
    let combos: GroundTerm[][] = [[]];
    for (const arg of atom.args) {
      const values = expandTerm(arg, sub);
      const next: GroundTerm[][] = [];
      for (const c of combos) for (const v of values) next.push([...c, v]);
      combos = next;
    }
    return combos.map((args) => this.atomRec(atom.name, args));
  }

  private instantiateCondition(items: PreparedLiteral[], sub: Substitution): KLit[] {
    const out: KLit[] = [];
    for (const it of items) {
      if (it.kind === 'pos') out.push({ atom: this.groundAtom(it.lit.atom, sub), neg: false });
      else if (it.kind === 'neg') out.push({ atom: this.groundAtom(it.lit.atom, sub), neg: true });
    }
    return out;
  }

  private boundValue(t: Term | undefined, sub: Substitution): number | null {
    if (!t) return null;
    const v = evalTerm(t, sub);
    if (v.kind !== 'num') throw new GroundError(`aggregate bound must be an integer, got ${termToString(v)}`);
    return v.value;
  }

  private groundAggregate(
    item: Extract<PreparedLiteral, { kind: 'agg' }>,
    sub: Substitution,
    trail: string[],
    varNames: Map<string, string>,
    text: string,
  ): KCount {
    const elements = new Map<string, { tuple: string; cond: KLit[] }>();
    for (const el of item.elements) {
      this.match(el.condition, sub, trail, varNames, text, () => {
        let tuple: string;
        try {
          tuple = el.terms.map((t) => groundKey(evalTerm(t, sub))).join(',');
        } catch (e) {
          if (e instanceof EvalError) return;
          throw e;
        }
        const cond = this.instantiateCondition(el.condition, sub);
        const key = `${tuple}|${cond.map((c) => (c.neg ? 'not ' : '') + c.atom.key).join(',')}`;
        if (!elements.has(key)) elements.set(key, { tuple, cond });
      });
    }
    return {
      kind: 'count',
      negated: item.lit.negated,
      lower: this.boundValue(item.lit.lower, sub),
      upper: this.boundValue(item.lit.upper, sub),
      elements: [...elements.values()],
    };
  }

  private groundRule(pr: PreparedRule): void {
    const sub: Substitution = new Map();
    const trail: string[] = [];
    const { text, varNames } = pr;
    this.match(pr.body, sub, trail, varNames, text, () => {
      let body: (KLit | KCount)[];
      try {
        body = [];
        for (const it of pr.body) {
          if (it.kind === 'pos') body.push({ atom: this.groundAtom(it.lit.atom, sub), neg: false });
          else if (it.kind === 'neg') body.push({ atom: this.groundAtom(it.lit.atom, sub), neg: true });
          else if (it.kind === 'agg') body.push(this.groundAggregate(it, sub, trail, varNames, text));
        }
      } catch (e) {
        if (e instanceof EvalError) return;
        throw e;
      }
      const head = pr.rule.head;
      try {
        if (head.kind === 'none') {
          this.addRule({ head: null, choice: null, body });
        } else if (head.kind === 'atom') {
          for (const atom of this.expandAtom(head.atom, sub)) {
            this.addPossible(atom);
            this.addRule({ head: atom, choice: null, body });
          }
        } else {
          const elements: { atom: AtomRec; cond: KLit[] }[] = [];
          const seen = new Set<string>();
          for (const el of pr.choice!.elements) {
            this.match(el.condition, sub, trail, varNames, text, () => {
              const cond = this.instantiateCondition(el.condition, sub);
              for (const atom of this.expandAtom(el.atom, sub)) {
                const key = `${atom.key}|${cond.map((c) => (c.neg ? 'not ' : '') + c.atom.key).join(',')}`;
                if (seen.has(key)) continue;
                seen.add(key);
                this.addPossible(atom);
                elements.push({ atom, cond });
              }
            });
          }
          const lower = this.boundValue(pr.choice!.lower, sub);
          const upper = this.boundValue(pr.choice!.upper, sub);
          this.addRule({ head: null, choice: { elements, lower, upper }, body });
        }
      } catch (e) {
        if (e instanceof EvalError) return;
        throw e;
      }
    });
  }

  private addRule(rule: KRule): void {
    const litKey = (l: KLit) => (l.neg ? 'not ' : '') + l.atom.key;
    const bodyKey = rule.body
      .map((b) =>
        'atom' in b
          ? litKey(b)
          : `${b.negated ? 'not ' : ''}${b.lower ?? ''}#count{${b.elements.map((e) => `${e.tuple}:${e.cond.map(litKey).join(',')}`).join(';')}}${b.upper ?? ''}`,
      )
      .join(',');
    const headKey = rule.head
      ? rule.head.key
      : rule.choice
        ? `${rule.choice.lower ?? ''}{${rule.choice.elements.map((e) => `${e.atom.key}:${e.cond.map(litKey).join(',')}`).join(';')}}${rule.choice.upper ?? ''}`
        : '';
    const key = `${headKey}:-${bodyKey}`;
    if (!this.rules.has(key)) this.rules.set(key, rule);
  }

  private finish(): GroundProgram {
    const atoms: GroundAtom[] = [];
    const ids = new Map<string, number>();
    for (const rec of this.possible.values()) {
      ids.set(rec.key, atoms.length);
      atoms.push({ id: atoms.length, name: rec.name, args: rec.args, key: rec.key });
    }
    // Negative literals on atoms that can never be derived are simply true; drop them.
    // A positive literal on such an atom cannot occur (it was matched against possible atoms).
    const convert = (lits: KLit[]): GLit[] | null => {
      const out: GLit[] = [];
      for (const l of lits) {
        const id = ids.get(l.atom.key);
        if (id === undefined) {
          if (l.neg) continue;
          return null;
        }
        out.push({ atom: id, neg: l.neg });
      }
      return out;
    };
    const rules: GRule[] = [];
    for (const r of this.rules.values()) {
      const body: GBodyItem[] = [];
      let dead = false;
      for (const b of r.body) {
        if ('atom' in b) {
          const c = convert([b]);
          if (c === null) {
            dead = true;
            break;
          }
          body.push(...c);
        } else {
          const elements: GCount['elements'] = [];
          for (const e of b.elements) {
            const cond = convert(e.cond);
            if (cond) elements.push({ tuple: e.tuple, cond });
          }
          body.push({ kind: 'count', negated: b.negated, lower: b.lower, upper: b.upper, elements });
        }
      }
      if (dead) continue;
      let choice: GChoice | null = null;
      if (r.choice) {
        const elements: GChoice['elements'] = [];
        for (const e of r.choice.elements) {
          const cond = convert(e.cond);
          if (cond) elements.push({ atom: ids.get(e.atom.key)!, cond });
        }
        choice = { elements, lower: r.choice.lower, upper: r.choice.upper };
      }
      rules.push({ head: r.head ? ids.get(r.head.key)! : null, choice, body });
    }
    return { atoms, rules, shows: this.program.shows };
  }
}

/** Ground a program (or rule list / spec) into propositional rules over integer atom ids. */
export function ground(input: ProgramInput, options: GroundOptions = {}): GroundProgram {
  return new Grounder(normalizeProgram(input), options).run();
}

/** Render a ground program in Clingo-like text (useful for debugging). */
export function groundToString(gp: GroundProgram): string {
  const a = (id: number) => gp.atoms[id].key;
  const lit = (l: GLit) => (l.neg ? 'not ' : '') + a(l.atom);
  const item = (b: GBodyItem) =>
    isGLit(b)
      ? lit(b)
      : `${b.negated ? 'not ' : ''}${b.lower !== null ? `${b.lower} <= ` : ''}#count{${b.elements.map((e) => `${e.tuple}${e.cond.length ? ' : ' + e.cond.map(lit).join(',') : ''}`).join('; ')}}${b.upper !== null ? ` <= ${b.upper}` : ''}`;
  const lines: string[] = [];
  for (const r of gp.rules) {
    let head = '';
    if (r.head !== null) head = a(r.head);
    else if (r.choice) {
      head = `${r.choice.lower !== null ? `${r.choice.lower} ` : ''}{ ${r.choice.elements.map((e) => `${a(e.atom)}${e.cond.length ? ' : ' + e.cond.map(lit).join(',') : ''}`).join('; ')} }${r.choice.upper !== null ? ` ${r.choice.upper}` : ''}`;
    }
    const body = r.body.map(item).join(', ');
    lines.push(body ? `${head}${head ? ' ' : ''}:- ${body}.` : `${head}.`);
  }
  return lines.join('\n');
}
