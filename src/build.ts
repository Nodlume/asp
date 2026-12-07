/**
 * Strongly typed TypeScript builders for ASP predicates, logic variables,
 * arithmetic/range/pool expressions, comparisons, `#count` aggregates,
 * rules, programs, and Clingo rendering.
 */
import {
  CodecError,
  assertIdent,
  boolCodec,
  brandExpr,
  intCodec,
  isExpr,
  makeExpr,
  resolveArg,
  resolveTerm,
  strCodec,
  type ArgInputs,
  type Codec,
  type DecodedTuple,
  type Expr,
  type TermInput,
} from './codec.js';
import { assertVarIdent, termToString } from './terms.js';
import type {
  AggregateElement,
  Atom,
  BinOp,
  ChoiceElement,
  CmpLiteral,
  CmpOp,
  ConditionLiteral,
  Head,
  Literal,
  NegAggregateLiteral,
  NegAtomLiteral,
  PosAggregateLiteral,
  PosAtomLiteral,
  Program,
  Rule,
  ShowSignature,
  Term,
  VarTerm,
} from './types.js';

// ------------------------------------------------------------------ variables

/** A typed logic variable usable wherever `Expr<T>` is accepted. */
export interface Var<out T> extends Expr<T> {
  readonly term: VarTerm;
  /** Unique identifier for the grounder's substitution. */
  readonly id: string;
  /** Human-readable variable name used in diagnostics and `programToString`. */
  readonly label: string;
}

const VAR_LABEL_RE = /^[A-Z_][A-Za-z0-9_']*$/;
let varCounter = 0;

function makeVar<T>(codec: Codec<T>, label?: string): Var<T> {
  const n = ++varCounter;
  if (label !== undefined && !VAR_LABEL_RE.test(label)) {
    throw new CodecError(`invalid variable label "${label}": must start with an uppercase letter or "_"`);
  }
  const id = `V${n}`;
  const display = label ?? id;
  const term: VarTerm = { kind: 'var', name: id, label: display };
  return brandExpr({ kind: 'expr', term, codec, id, label: display });
}

type TupleOf<T, N extends number, Acc extends T[] = []> = number extends N
  ? T[]
  : `${N}` extends `-${string}` | `${string}.${string}`
    ? T[]
    : Acc['length'] extends N
      ? Acc
      : TupleOf<T, N, [...Acc, T]>;

type VarsFromLabels<T, L extends readonly string[]> = { -readonly [I in keyof L]: Var<T> };

function makeManyVars<T>(codec: Codec<T>, countOrLabels: [number] | readonly string[]): Var<T>[] {
  if (countOrLabels.length === 1 && typeof countOrLabels[0] === 'number') {
    const count = countOrLabels[0];
    if (!Number.isInteger(count) || count < 0) throw new CodecError(`invalid variable count ${count}`);
    return Array.from({ length: count }, () => makeVar(codec));
  }
  return (countOrLabels as readonly string[]).map((label) => makeVar(codec, label));
}

/** Factory for typed logic variables (`v(codec, label?)`, `v.int()`, `v.ints(3)`, `v.str()`, `v.bool()`). */
export interface VarFactory {
  <T>(codec: Codec<T>, label?: string): Var<T>;
  /** Fresh integer variable (`Var<number>`). */
  int(label?: string): Var<number>;
  /** Allocate `n` fresh integer variables (`const [X, Y, Z] = v.ints(3)`). */
  ints<N extends number>(count: N): TupleOf<Var<number>, N>;
  /** Allocate named integer variables (`const [X, Y, Z] = v.ints('X', 'Y', 'Z')`). */
  ints<const L extends readonly [string, ...string[]]>(...labels: L): VarsFromLabels<number, L>;
  /** Fresh string variable (`Var<string>`). */
  str(label?: string): Var<string>;
  /** Fresh boolean variable (`Var<boolean>`). */
  bool(label?: string): Var<boolean>;
  /** Allocate `n` fresh variables of `codec`. */
  many<T, N extends number>(codec: Codec<T>, count: N): TupleOf<Var<T>, N>;
  /** Allocate named variables of `codec`. */
  many<T, const L extends readonly [string, ...string[]]>(codec: Codec<T>, ...labels: L): VarsFromLabels<T, L>;
}

/** Create typed logic variables; every call allocates a distinct variable identity. */
export const v: VarFactory = Object.assign(
  <T>(codec: Codec<T>, label?: string): Var<T> => makeVar(codec, label),
  {
    int: (label?: string): Var<number> => makeVar(intCodec, label),
    ints: (...args: [number] | string[]): Var<number>[] => makeManyVars(intCodec, args),
    str: (label?: string): Var<string> => makeVar(strCodec, label),
    bool: (label?: string): Var<boolean> => makeVar(boolCodec, label),
    many: <T>(codec: Codec<T>, ...args: [number] | string[]): Var<T>[] => makeManyVars(codec, args),
  },
) as VarFactory;

// ------------------------------------------------------------------ predicates

/** A typed predicate handle: callable to build positive atoms, usable in `show`, `facts`, `model.get`, and `model.has`. */
export interface Predicate<Args extends readonly unknown[] = readonly unknown[]> extends ShowSignature {
  readonly name: string;
  readonly arity: number;
  readonly codecs: { readonly [I in keyof Args]: Codec<Args[I]> };
  (...args: ArgInputs<Args>): PosAtomLiteral;
}

/** A positive predicate handle with `.neg` for classical negation (`-p`). */
export interface PosPredicate<Args extends readonly unknown[] = readonly unknown[]> extends Predicate<Args> {
  /** Classical negation `-p` with the same argument signature. */
  readonly neg: Predicate<Args>;
}

function makePredicate<Args extends readonly unknown[]>(
  name: string,
  codecs: { readonly [I in keyof Args]: Codec<Args[I]> },
): Predicate<Args> {
  const arity = codecs.length;
  const apply = (...args: ArgInputs<Args>): PosAtomLiteral => {
    if (args.length !== arity) {
      throw new CodecError(`predicate "${name}" expects ${arity} argument${arity === 1 ? '' : 's'}, got ${args.length}`);
    }
    const termArgs = codecs.map((c, i) => resolveArg(c, args[i]));
    return { kind: 'atom', atom: { name, args: termArgs }, negated: false };
  };
  Object.defineProperty(apply, 'name', { value: name, configurable: true });
  return Object.assign(apply, { arity, codecs }) as Predicate<Args>;
}

/** Declare a typed predicate `p(c1, c2, ...)`. Omit codecs for a 0-arity propositional atom. */
export function predicate<const Cs extends readonly Codec<any>[]>(
  name: string,
  ...codecs: Cs
): PosPredicate<DecodedTuple<Cs>> {
  assertIdent(name, 'predicate name');
  type Args = DecodedTuple<Cs>;
  const TypedCodecs = Object.freeze([...codecs]) as unknown as { readonly [I in keyof Args]: Codec<Args[I]> };
  const pos = makePredicate<Args>(name, TypedCodecs);
  const neg = makePredicate<Args>(`-${name}`, TypedCodecs);
  return Object.assign(pos, { neg });
}

// ------------------------------------------------------------------ term expressions

/** Wrap a literal TypeScript value as an `Expr<T>` using `codec`. */
export function lit<T>(codec: Codec<T>, value: T): Expr<T> {
  return makeExpr(codec.encode(value), codec);
}

/** Integer range `from..to` (expands in rule heads and `=` assignments). */
export function range(from: TermInput<number>, to: TermInput<number>): Expr<number> {
  return makeExpr({ kind: 'range', from: resolveTerm(intCodec, from), to: resolveTerm(intCodec, to) }, intCodec);
}

/** Pool of alternative terms `(a; b; ...)` (expands in rule heads and `=` assignments). */
export function pool<T>(codec: Codec<T>, ...items: readonly [TermInput<NoInfer<T>>, ...TermInput<NoInfer<T>>[]]): Expr<T>;
export function pool<T>(first: Expr<T>, ...rest: readonly TermInput<NoInfer<T>>[]): Expr<T>;
export function pool(first: number, ...rest: readonly TermInput<number>[]): Expr<number>;
export function pool(...args: unknown[]): Expr<any> {
  if (args.length === 0) throw new CodecError('pool requires at least one alternative');
  const first = args[0];
  let codec: Codec<any>;
  let rawItems: unknown[];
  if (typeof first === 'object' && first !== null && 'encode' in first && 'decode' in first && !isExpr(first)) {
    codec = first as Codec<any>;
    rawItems = args.slice(1);
  } else if (isExpr(first)) {
    codec = first.codec as Codec<any>;
    rawItems = args;
  } else if (typeof first === 'number') {
    codec = intCodec;
    rawItems = args;
  } else {
    throw new CodecError('pool requires a Codec, an Expr, or numeric arguments');
  }
  if (rawItems.length === 0) throw new CodecError('pool requires at least one alternative');
  const terms = rawItems.map((item) => resolveTerm(codec, item));
  return makeExpr(terms.length === 1 ? terms[0] : { kind: 'pool', terms }, codec);
}

function binop(op: BinOp, left: TermInput<number>, right: TermInput<number>): Expr<number> {
  return makeExpr({ kind: 'binop', op, left: resolveTerm(intCodec, left), right: resolveTerm(intCodec, right) }, intCodec);
}

/** Integer addition `left + right`. */
export const add = (left: TermInput<number>, right: TermInput<number>): Expr<number> => binop('+', left, right);
/** Integer subtraction `left - right`. */
export const sub = (left: TermInput<number>, right: TermInput<number>): Expr<number> => binop('-', left, right);
/** Integer multiplication `left * right`. */
export const mul = (left: TermInput<number>, right: TermInput<number>): Expr<number> => binop('*', left, right);
/** Integer division `left / right` (truncates toward zero; division by zero skips the rule instance). */
export const div = (left: TermInput<number>, right: TermInput<number>): Expr<number> => binop('/', left, right);
/** Integer modulo `left \ right` (division by zero skips the rule instance). */
export const mod = (left: TermInput<number>, right: TermInput<number>): Expr<number> => binop('\\', left, right);
/** Integer exponentiation `left ** right` (truncated). */
export const pow = (left: TermInput<number>, right: TermInput<number>): Expr<number> => binop('**', left, right);

/** Unary arithmetic negation `-x`. */
export function neg(term: TermInput<number>): Expr<number> {
  const inner = resolveTerm(intCodec, term);
  if (inner.kind === 'num' && Number.isSafeInteger(-inner.value)) {
    const v = -inner.value;
    return makeExpr({ kind: 'num', value: v === 0 ? 0 : v }, intCodec);
  }
  return makeExpr({ kind: 'neg', term: inner }, intCodec);
}

/** Integer absolute value `|x|`. */
export function abs(term: TermInput<number>): Expr<number> {
  return makeExpr({ kind: 'abs', term: resolveTerm(intCodec, term) }, intCodec);
}

// ------------------------------------------------------------------ literals & comparisons

/** Default negation `not p(...)` on a positive atom or `#count` aggregate. */
export function not(literal: PosAtomLiteral): NegAtomLiteral;
export function not(literal: PosAggregateLiteral): NegAggregateLiteral;
export function not(literal: PosAtomLiteral | PosAggregateLiteral): NegAtomLiteral | NegAggregateLiteral {
  if (literal.negated) throw new CodecError('"not not" is not supported');
  return { ...literal, negated: true };
}

/** Same-sort comparison signature blocking accidental cross-sort comparisons at compile time. */
export interface CmpBuilder {
  <T>(left: Expr<T>, right: TermInput<NoInfer<T>>): CmpLiteral;
  <T>(left: NoInfer<T>, right: Expr<T>): CmpLiteral;
  (left: number, right: number): CmpLiteral;
}

function makeCmp(op: CmpOp): CmpBuilder {
  return ((left: unknown, right: unknown): CmpLiteral => {
    if (isExpr(left)) {
      return { kind: 'cmp', op, left: left.term, right: resolveTerm(left.codec as Codec<unknown>, right) };
    }
    if (isExpr(right)) {
      return { kind: 'cmp', op, left: resolveTerm(right.codec as Codec<unknown>, left), right: right.term };
    }
    if (typeof left === 'number' && typeof right === 'number') {
      return { kind: 'cmp', op, left: intCodec.encode(left), right: intCodec.encode(right) };
    }
    throw new CodecError(`comparison "${op}" requires at least one typed Expr (or two integers)`);
  }) as CmpBuilder;
}

/** Equality comparison or assignment (`left = right`). */
export const eq: CmpBuilder = makeCmp('=');
/** Inequality comparison (`left != right`). */
export const neq: CmpBuilder = makeCmp('!=');
/** Less-than comparison (`left < right`). */
export const lt: CmpBuilder = makeCmp('<');
/** Less-than-or-equal comparison (`left <= right`). */
export const lte: CmpBuilder = makeCmp('<=');
/** Greater-than comparison (`left > right`). */
export const gt: CmpBuilder = makeCmp('>');
/** Greater-than-or-equal comparison (`left >= right`). */
export const gte: CmpBuilder = makeCmp('>=');

// ------------------------------------------------------------------ choice elements & #count aggregates

/** Attach condition literals to a choice head atom (`atom : c1, c2`). */
export function given(atom: PosAtomLiteral, ...condition: ConditionLiteral[]): ChoiceElement {
  return { atom: atom.atom, condition };
}

function shiftBound(bound: TermInput<number>, delta: 1 | -1): Term {
  const term = resolveTerm(intCodec, bound);
  if (term.kind === 'num' && Number.isSafeInteger(term.value + delta)) {
    const shifted = term.value + delta;
    return { kind: 'num', value: shifted === 0 ? 0 : shifted };
  }
  return { kind: 'binop', op: delta > 0 ? '+' : '-', left: term, right: { kind: 'num', value: 1 } };
}

/** Builder returned by `count(...)` / `countElements(...)` for setting cardinality bounds. */
export interface CountBuilder {
  /** `#count{...} = value` */
  eq(value: TermInput<number>): PosAggregateLiteral;
  /** `#count{...} != value` (normalised to `not #count{...} = value`) */
  neq(value: TermInput<number>): NegAggregateLiteral;
  /** `#count{...} < upper` */
  lt(upper: TermInput<number>): PosAggregateLiteral;
  /** `#count{...} <= upper` */
  lte(upper: TermInput<number>): PosAggregateLiteral;
  /** `#count{...} > lower` */
  gt(lower: TermInput<number>): PosAggregateLiteral;
  /** `#count{...} >= lower` */
  gte(lower: TermInput<number>): PosAggregateLiteral;
  /** `lower <= #count{...} <= upper` */
  between(lower: TermInput<number>, upper: TermInput<number>): PosAggregateLiteral;
}

function makeCountBuilder(elements: AggregateElement[]): CountBuilder {
  return {
    eq(value) {
      const t = resolveTerm(intCodec, value);
      return { kind: 'aggregate', fn: 'count', negated: false, lower: t, upper: t, elements };
    },
    neq(value) {
      const t = resolveTerm(intCodec, value);
      return { kind: 'aggregate', fn: 'count', negated: true, lower: t, upper: t, elements };
    },
    lt(upper) {
      return { kind: 'aggregate', fn: 'count', negated: false, upper: shiftBound(upper, -1), elements };
    },
    lte(upper) {
      return { kind: 'aggregate', fn: 'count', negated: false, upper: resolveTerm(intCodec, upper), elements };
    },
    gt(lower) {
      return { kind: 'aggregate', fn: 'count', negated: false, lower: shiftBound(lower, 1), elements };
    },
    gte(lower) {
      return { kind: 'aggregate', fn: 'count', negated: false, lower: resolveTerm(intCodec, lower), elements };
    },
    between(lower, upper) {
      return {
        kind: 'aggregate',
        fn: 'count',
        negated: false,
        lower: resolveTerm(intCodec, lower),
        upper: resolveTerm(intCodec, upper),
        elements,
      };
    },
  };
}

function normalizeTupleTerms(terms: Expr<unknown> | readonly Expr<unknown>[]): Term[] {
  const list = Array.isArray(terms) ? terms : [terms as Expr<unknown>];
  if (list.length === 0) throw new CodecError('#count element tuple requires at least one expression');
  return list.map((e) => {
    if (!isExpr(e)) throw new CodecError('#count tuple items must be typed Expr values (such as variables)');
    return e.term;
  });
}

/** Build one `t1,..,tn : cond` entry for a multi-element `#count` aggregate (`countElements`). */
export function elem(terms: Expr<unknown> | readonly Expr<unknown>[], ...condition: ConditionLiteral[]): AggregateElement {
  return { terms: normalizeTupleTerms(terms), condition };
}

/** Single-element `#count{ tuple : condition... }` aggregate; chain `.eq`, `.neq`, `.gt`, `.gte`, `.lt`, `.lte`, or `.between`. */
export function count(terms: Expr<unknown> | readonly Expr<unknown>[], ...condition: ConditionLiteral[]): CountBuilder {
  return makeCountBuilder([elem(terms, ...condition)]);
}

/** Multi-element `#count{ e1 ; e2 ; ... }` aggregate constructed from `elem(...)` entries. */
export function countElements(elements: readonly AggregateElement[]): CountBuilder {
  return makeCountBuilder([...elements]);
}

// ------------------------------------------------------------------ rules & programs

/** A `Rule` that also supports fluent `.when(...body)` chaining. */
export interface BuildableRule extends Rule {
  /** Return a new `Rule` appending `body` literals to this rule's body. */
  when(...body: Literal[]): Rule;
}

function withText(rule: { head: Head; body: Literal[] }): Rule {
  const r: Rule = { head: rule.head, body: rule.body };
  r.text = ruleToString(r);
  return r;
}

function makeBuildable(head: Head, initialBody: Literal[]): BuildableRule {
  const base = withText({ head, body: initialBody });
  return Object.assign(base, {
    when(...more: Literal[]): Rule {
      return withText({ head, body: [...initialBody, ...more] });
    },
  });
}

/** Assert a single unconditional fact `atom.`. */
export function fact(atom: PosAtomLiteral): Rule {
  return withText({ head: { kind: 'atom', atom: atom.atom }, body: [] });
}

/** Assert bulk ground tuples for a predicate (`facts(edge, [[1, 2], [2, 3]])`) or multiple atom facts (`facts(a(), b())`). */
export function facts<Args extends readonly unknown[]>(pred: Predicate<Args>, tuples: Iterable<Readonly<Args>>): Rule[];
export function facts(...atoms: PosAtomLiteral[]): Rule[];
export function facts(...args: unknown[]): Rule[] {
  if (typeof args[0] === 'function') {
    const pred = args[0] as Predicate<readonly unknown[]>;
    const tuples = args[1] as Iterable<readonly unknown[]>;
    const arity = pred.arity;
    const out: Rule[] = [];
    for (const tuple of tuples) {
      if (!Array.isArray(tuple) || tuple.length !== arity) {
        throw new CodecError(
          `predicate "${pred.name}" expects ${arity} argument${arity === 1 ? '' : 's'}, got ${Array.isArray(tuple) ? tuple.length : typeof tuple}`,
        );
      }
      const termArgs = pred.codecs.map((c, i) => c.encode(tuple[i]));
      out.push(withText({ head: { kind: 'atom', atom: { name: pred.name, args: termArgs } }, body: [] }));
    }
    return out;
  }
  return (args as PosAtomLiteral[]).map(fact);
}

/** Normal rule `head :- body.` (body may be passed inline or chained via `.when(...)`). */
export function rule(head: PosAtomLiteral, ...body: Literal[]): BuildableRule {
  return makeBuildable({ kind: 'atom', atom: head.atom }, body);
}

/** Cardinality bounds for a choice head `[min] { ... } [max]` or `{ ... } = exact`. */
export type ChoiceBounds =
  | { readonly min?: TermInput<number>; readonly max?: TermInput<number>; readonly exact?: undefined }
  | { readonly exact: TermInput<number>; readonly min?: undefined; readonly max?: undefined };

/** Choice rule `[min] { e1; e2; ... } [max] [:- body].` Chain `.when(...body)` to add body literals. */
export function choice(elements: readonly (PosAtomLiteral | ChoiceElement)[], bounds?: ChoiceBounds): BuildableRule {
  const normalized: ChoiceElement[] = elements.map((el) =>
    'kind' in el && el.kind === 'atom' ? { atom: el.atom, condition: [] } : (el as ChoiceElement),
  );
  let lower: Term | undefined;
  let upper: Term | undefined;
  if (bounds) {
    if (bounds.exact !== undefined) {
      const exact = resolveTerm(intCodec, bounds.exact);
      lower = exact;
      upper = exact;
    } else {
      if (bounds.min !== undefined) lower = resolveTerm(intCodec, bounds.min);
      if (bounds.max !== undefined) upper = resolveTerm(intCodec, bounds.max);
    }
  }
  return makeBuildable({ kind: 'choice', elements: normalized, lower, upper }, []);
}

/** Integrity constraint `:- body.` forbidding models in which every literal in `body` holds. */
export function forbid(...body: Literal[]): Rule {
  return withText({ head: { kind: 'none' }, body });
}

/** Program specification accepted by `program`, `ground`, and `answerSets`. */
export interface ProgramSpec {
  readonly rules: ReadonlyArray<Rule | readonly Rule[]>;
  /** Predicates to project into `model.atoms` / `model.symbols`; omit or pass `null` to show all true atoms. */
  readonly show?: readonly ShowSignature[] | null;
}

/** Flexible program input: a normalized `Program`, a `{ rules, show? }` spec, or a flat/nested rule array. */
export type ProgramInput = Program | ProgramSpec | ReadonlyArray<Rule | readonly Rule[]>;

function normalizeShows(shows: readonly ShowSignature[] | null | undefined): ShowSignature[] | null {
  if (shows === undefined || shows === null) return null;
  if (!Array.isArray(shows)) throw new CodecError('expected show signature array');
  return shows.map((s) => {
    if (!s || (typeof s !== 'object' && typeof s !== 'function')) {
      throw new CodecError('expected ShowSignature object');
    }
    assertIdent(s.name, 'predicate name', true);
    if (typeof s.arity !== 'number' || !Number.isSafeInteger(s.arity) || s.arity < 0) {
      throw new CodecError(`invalid predicate arity ${String(s.arity)} for "${s.name}"`);
    }
    return { name: s.name, arity: s.arity === 0 ? 0 : s.arity };
  });
}

function flattenRules(entries: ReadonlyArray<Rule | readonly Rule[]>): Rule[] {
  const out: Rule[] = [];
  for (const entry of entries) {
    if (Array.isArray(entry)) {
      for (const r of entry) out.push(withText(r));
    } else {
      out.push(withText(entry as Rule));
    }
  }
  return out;
}

/** Normalize a `ProgramInput` into a `Program` AST. */
export function program(input: ProgramInput): Program {
  if (!input || typeof input !== 'object') {
    throw new CodecError('expected program array or object');
  }
  if (Array.isArray(input)) {
    return { rules: flattenRules(input), shows: null };
  }
  if ('shows' in input) {
    return { rules: flattenRules(input.rules), shows: normalizeShows(input.shows) };
  }
  const spec = input as ProgramSpec;
  return {
    rules: flattenRules(spec.rules),
    shows: normalizeShows(spec.show),
  };
}

// ------------------------------------------------------------------ Clingo printer & variable label disambiguation

function collectRuleVars(rule: Rule): VarTerm[] {
  const out: VarTerm[] = [];
  const visitTerm = (term: Term): void => {
    switch (term.kind) {
      case 'var':
        out.push(term);
        break;
      case 'fn':
        for (const a of term.args) visitTerm(a);
        break;
      case 'binop':
        visitTerm(term.left);
        visitTerm(term.right);
        break;
      case 'neg':
      case 'abs':
        visitTerm(term.term);
        break;
      case 'range':
        visitTerm(term.from);
        visitTerm(term.to);
        break;
      case 'pool':
        for (const a of term.terms) visitTerm(a);
        break;
    }
  };
  const visitLit = (lit: Literal | ConditionLiteral): void => {
    switch (lit.kind) {
      case 'atom':
        for (const a of lit.atom.args) visitTerm(a);
        break;
      case 'cmp':
        visitTerm(lit.left);
        visitTerm(lit.right);
        break;
      case 'aggregate':
        if (lit.lower) visitTerm(lit.lower);
        if (lit.upper) visitTerm(lit.upper);
        for (const el of lit.elements) {
          for (const t of el.terms) visitTerm(t);
          for (const c of el.condition) visitLit(c);
        }
        break;
    }
  };
  if (rule.head.kind === 'atom') for (const a of rule.head.atom.args) visitTerm(a);
  else if (rule.head.kind === 'choice') {
    if (rule.head.lower) visitTerm(rule.head.lower);
    if (rule.head.upper) visitTerm(rule.head.upper);
    for (const el of rule.head.elements) {
      for (const a of el.atom.args) visitTerm(a);
      for (const c of el.condition) visitLit(c);
    }
  }
  for (const b of rule.body) visitLit(b);
  return out;
}

/**
 * Compute per-rule display names for variable IDs, disambiguating
 * distinct `Var` instances that happen to share the same human label (`X`, `X_2`).
 */
export function ruleVarNames(rule: Rule): Map<string, string> {
  const vars = collectRuleVars(rule);
  const byId = new Map<string, string>();
  const used = new Set<string>();
  for (const v of vars) {
    if (byId.has(v.name)) continue;
    if (v.name.startsWith('_') && (v.label === undefined || v.label === '_')) {
      byId.set(v.name, '_');
      continue;
    }
    const base = v.label ?? v.name;
    let candidate = base;
    let suffix = 2;
    while (used.has(candidate)) candidate = `${base}_${suffix++}`;
    used.add(candidate);
    byId.set(v.name, candidate);
  }
  return byId;
}

const CMP_OPS = new Set<CmpOp>(['=', '!=', '<', '<=', '>', '>=']);
const BIN_OPS = new Set<BinOp>(['+', '-', '*', '/', '\\', '**']);

/** Render a single `Rule` in standard Clingo syntax. */
export function ruleToString(rule: Rule): string {
  const names = ruleVarNames(rule);
  const renderTerm = (t: Term): string => {
    if (t.kind === 'var') {
      const display = names.get(t.name) ?? t.label ?? t.name;
      assertVarIdent(display, 'variable');
      return display;
    }
    if (t.kind === 'fn') {
      if (!Array.isArray(t.args)) throw new CodecError('expected function term args array');
      if (t.name === '') return `(${t.args.map(renderTerm).join(',')}${t.args.length === 1 ? ',' : ''})`;
      assertIdent(t.name, 'function name', true);
      return t.args.length === 0 ? t.name : `${t.name}(${t.args.map(renderTerm).join(',')})`;
    }
    if (t.kind === 'binop') {
      if (!BIN_OPS.has(t.op)) throw new CodecError(`invalid binary operator "${String(t.op)}"`);
      return `(${renderTerm(t.left)}${t.op}${renderTerm(t.right)})`;
    }
    if (t.kind === 'neg') return `-${renderTerm(t.term)}`;
    if (t.kind === 'abs') return `|${renderTerm(t.term)}|`;
    if (t.kind === 'range') return `${renderTerm(t.from)}..${renderTerm(t.to)}`;
    if (t.kind === 'pool') {
      if (!Array.isArray(t.terms) || t.terms.length === 0) {
        throw new CodecError('pool term requires at least one alternative');
      }
      return `(${t.terms.map(renderTerm).join(';')})`;
    }
    return termToString(t);
  };
  const renderAtom = (a: Atom): string => {
    assertIdent(a.name, 'predicate name', true);
    return a.args.length === 0 ? a.name : `${a.name}(${a.args.map(renderTerm).join(',')})`;
  };
  const renderLit = (l: Literal | ConditionLiteral): string => {
    switch (l.kind) {
      case 'atom':
        return `${l.negated ? 'not ' : ''}${renderAtom(l.atom)}`;
      case 'cmp':
        if (!CMP_OPS.has(l.op)) throw new CodecError(`invalid comparison operator "${String(l.op)}"`);
        return `${renderTerm(l.left)} ${l.op} ${renderTerm(l.right)}`;
      case 'aggregate': {
        if (l.fn !== 'count') throw new CodecError(`unsupported aggregate "${String(l.fn)}"`);
        const elems = l.elements
          .map((e) => `${e.terms.map(renderTerm).join(',')}${e.condition.length ? ' : ' + e.condition.map(renderLit).join(', ') : ''}`)
          .join('; ');
        return `${l.negated ? 'not ' : ''}${l.lower ? `${renderTerm(l.lower)} <= ` : ''}#count{ ${elems} }${l.upper ? ` <= ${renderTerm(l.upper)}` : ''}`;
      }
      default:
        throw new CodecError(`unknown literal kind "${String((l as { kind?: unknown }).kind)}"`);
    }
  };
  let head = '';
  if (rule.head.kind === 'atom') head = renderAtom(rule.head.atom);
  else if (rule.head.kind === 'choice') {
    const elems = rule.head.elements
      .map((e) => `${renderAtom(e.atom)}${e.condition.length ? ' : ' + e.condition.map(renderLit).join(', ') : ''}`)
      .join('; ');
    head = `${rule.head.lower ? `${renderTerm(rule.head.lower)} ` : ''}{ ${elems} }${rule.head.upper ? ` ${renderTerm(rule.head.upper)}` : ''}`;
  } else if (rule.head.kind !== 'none') {
    throw new CodecError(`unknown rule head kind "${String((rule.head as { kind?: unknown }).kind)}"`);
  }
  const body = rule.body.map(renderLit).join(', ');
  if (!body) return head ? `${head}.` : ':-.';
  return head ? `${head} :- ${body}.` : `:- ${body}.`;
}

/** Render an entire `Program` (or `ProgramInput`) in standard Clingo `.lp` syntax. */
export function programToString(input: ProgramInput): string {
  const prog = program(input);
  const lines = prog.rules.map(ruleToString);
  if (prog.shows !== null) {
    if (prog.shows.length === 0) lines.push('#show.');
    else for (const s of prog.shows) lines.push(`#show ${s.name}/${s.arity}.`);
  }
  return lines.join('\n');
}
