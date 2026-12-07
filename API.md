# @quokkaquery/asp — API

Compact signatures. Import from `@quokkaquery/asp`.

## One-shot

```ts
interface AnswerSetOptions {
  models?: number;      // 1; 0 = all
  onModel?(m: Model): boolean | void;
  maxAtoms?: number;    // 1e6
  maxSteps?: number;    // min(MAX_SAFE_INTEGER, max(maxAtoms * 2_000, 100_000))
  maxVars?: number;     // 2e6
}
function answerSets(input: ProgramInput, options?: AnswerSetOptions): SolveResult
```

## Codecs (`t`)

```ts
interface Codec<T> { readonly encode: (value: T) => GroundTerm; readonly decode: (term: GroundTerm) => T }
type Infer<C> = C extends Codec<infer T> ? T : C extends Expr<infer U> ? U : never
class CodecError extends TypeError {}

interface EnumSymCodec<S extends string> extends Codec<S> {
  readonly values: readonly S[];
  pool(...subset: readonly S[]): Expr<S>;
}
interface TupleCodec<Args extends readonly unknown[]> extends Codec<Args> { (...args: ArgInputs<Args>): Expr<Args> }
interface FnCodec<Args extends readonly unknown[]> extends Codec<Args> { readonly name: string; (...args: ArgInputs<Args>): Expr<Args> }

const t: {
  readonly int: Codec<number>;
  readonly str: Codec<string>;
  readonly bool: Codec<boolean>;
  sym(): Codec<string>;
  sym<const S extends readonly [string, ...string[]]>(...allowed: S): EnumSymCodec<S[number]>;
  tuple<const Cs extends readonly Codec<any>[]>(...codecs: Cs): TupleCodec<DecodedTuple<Cs>>;
  fn<const Cs extends readonly [Codec<any>, ...Codec<any>[]]>(name: string, ...codecs: Cs): FnCodec<DecodedTuple<Cs>>;
  readonly term: Codec<GroundTerm>;
}
```

## Predicates, Variables & Expressions

```ts
interface Expr<out T> { readonly kind: 'expr'; readonly term: Term; readonly codec: Codec<T> }
interface Var<out T> extends Expr<T> { readonly term: VarTerm; readonly id: string; readonly label: string }
type TermInput<T> = Expr<T> | T
type ArgInput<T> = Expr<T> | T | Wildcard
const _: Wildcard                                // fresh anonymous variable per argument slot

interface Predicate<Args extends readonly unknown[]> extends ShowSignature {
  readonly name: string;
  readonly arity: number;
  readonly codecs: { readonly [I in keyof Args]: Codec<Args[I]> };
  (...args: ArgInputs<Args>): PosAtomLiteral;
}
interface PosPredicate<Args extends readonly unknown[]> extends Predicate<Args> { readonly neg: Predicate<Args> }

function predicate<const Cs extends readonly Codec<any>[]>(name: string, ...codecs: Cs): PosPredicate<DecodedTuple<Cs>>

const v: {
  <T>(codec: Codec<T>, label?: string): Var<T>;
  int(label?: string): Var<number>;
  ints<N extends number>(count: N): Var<number>[];
  ints<const L extends readonly [string, ...string[]]>(...labels: L): { [I in keyof L]: Var<number> };
  str(label?: string): Var<string>;
  bool(label?: string): Var<boolean>;
  many<T, N extends number>(codec: Codec<T>, count: N): Var<T>[];
  many<T, const L extends readonly [string, ...string[]]>(codec: Codec<T>, ...labels: L): { [I in keyof L]: Var<T> };
}

function lit<T>(codec: Codec<T>, value: T): Expr<T>
function range(from: TermInput<number>, to: TermInput<number>): Expr<number>
function pool<T>(codec: Codec<T>, ...items: [TermInput<NoInfer<T>>, ...TermInput<NoInfer<T>>[]]): Expr<T>
function pool<T>(first: Expr<T>, ...rest: TermInput<NoInfer<T>>[]): Expr<T>
function pool(first: number, ...rest: TermInput<number>[]): Expr<number>

function add(l: TermInput<number>, r: TermInput<number>): Expr<number>
function sub(l: TermInput<number>, r: TermInput<number>): Expr<number>
function mul(l: TermInput<number>, r: TermInput<number>): Expr<number>
function div(l: TermInput<number>, r: TermInput<number>): Expr<number>
function mod(l: TermInput<number>, r: TermInput<number>): Expr<number>
function pow(l: TermInput<number>, r: TermInput<number>): Expr<number>
function neg(t: TermInput<number>): Expr<number>
function abs(t: TermInput<number>): Expr<number>
```

## Literals, Aggregates, Rules & Programs

```ts
function not(literal: PosAtomLiteral): NegAtomLiteral
function not(literal: PosAggregateLiteral): NegAggregateLiteral

const eq: CmpBuilder; const neq: CmpBuilder; const lt: CmpBuilder; const lte: CmpBuilder; const gt: CmpBuilder; const gte: CmpBuilder
// Same-sort enforced: <T>(left: Expr<T>, right: TermInput<NoInfer<T>>) => CmpLiteral (and symmetric overload)

function given(atom: PosAtomLiteral, ...condition: ConditionLiteral[]): ChoiceElement
function elem(terms: Expr<unknown> | readonly Expr<unknown>[], ...condition: ConditionLiteral[]): AggregateElement
function count(terms: Expr<unknown> | readonly Expr<unknown>[], ...condition: ConditionLiteral[]): CountBuilder
function countElements(elements: readonly AggregateElement[]): CountBuilder
// CountBuilder: .eq(n) | .neq(n) | .lt(n) | .lte(n) | .gt(n) | .gte(n) | .between(lo, hi)

type ChoiceBounds = { min?: TermInput<number>; max?: TermInput<number> } | { exact: TermInput<number> }
interface BuildableRule extends Rule { when(...body: Literal[]): Rule }

function fact(atom: PosAtomLiteral): Rule
function facts<Args extends readonly unknown[]>(pred: Predicate<Args>, tuples: Iterable<Readonly<Args>>): Rule[]
function facts(...atoms: PosAtomLiteral[]): Rule[]
function rule(head: PosAtomLiteral, ...body: Literal[]): BuildableRule
function choice(elements: readonly (PosAtomLiteral | ChoiceElement)[], bounds?: ChoiceBounds): BuildableRule
function forbid(...body: Literal[]): Rule

interface ProgramSpec { readonly rules: ReadonlyArray<Rule | readonly Rule[]>; readonly show?: readonly ShowSignature[] | null }
type ProgramInput = Program | ProgramSpec | ReadonlyArray<Rule | readonly Rule[]>

function program(input: ProgramInput): Program
function ruleToString(rule: Rule): string
function programToString(input: ProgramInput): string
```

## Grounding

```ts
function ground(input: ProgramInput, options?: { maxAtoms?: number; maxSteps?: number }): GroundProgram   // throws GroundError
function groundToString(gp: GroundProgram): string
class GroundError extends Error {}

interface GroundAtom { id: number; name: string; args: GroundTerm[]; key: string }
interface GLit { atom: number; neg: boolean }
interface GCount { kind: 'count'; negated: boolean; lower: number | null; upper: number | null; elements: { tuple: string; cond: GLit[] }[] }
type GBodyItem = GLit | GCount;  const isGLit: (b: GBodyItem) => b is GLit
interface GChoice { elements: { atom: number; cond: GLit[] }[]; lower: number | null; upper: number | null }
interface GRule { head: number | null; choice: GChoice | null; body: GBodyItem[] }
interface GroundProgram { atoms: GroundAtom[]; rules: GRule[]; shows: ShowSignature[] | null }
```

## Solving

```ts
function solve(gp: GroundProgram, options?: { models?: number; onModel?(m: Model): boolean | void; maxVars?: number }): SolveResult
class SolveError extends Error {}

interface Model {
  get<Args extends readonly unknown[]>(pred: Predicate<Args>): Args[];
  has<Args extends readonly unknown[]>(pred: Predicate<Args>, ...args: Args): boolean;
  atoms: GroundAtom[];     // shown true atoms, sorted by key
  all: GroundAtom[];       // all true atoms, sorted by key
  symbols: string[];       // shown atom keys
  toString(): string;      // shown keys joined by ' '
}

interface SolveResult {
  models: Model[];
  satisfiable: boolean;
  exhausted: boolean;
  stats: { conflicts: number; decisions: number; loopFormulas: number; variables: number };
}
```

## Terms & SAT Core

```ts
type GroundTerm = { kind: 'num'; value: number } | { kind: 'sym'; name: string } | { kind: 'str'; value: string } | { kind: 'fn'; name: string; args: GroundTerm[] }
function termToString(t: Term | GroundTerm): string;  function groundKey(g: GroundTerm): string
function compareGround(a: GroundTerm, b: GroundTerm): number;  function compareTuple(a: readonly GroundTerm[], b: readonly GroundTerm[]): number
function groundEquals(a: GroundTerm, b: GroundTerm): boolean
function evalTerm(t: Term, sub: Substitution): GroundTerm     // throws EvalError
function expandTerm(t: Term, sub: Substitution): GroundTerm[]
function termVars(t: Term): Set<string>
function unify(pattern: Term, ground: GroundTerm, sub: Substitution, trail: string[]): boolean

class SatSolver { newVar(): number; addClause(lits: number[]): boolean; solve(): boolean; value(v: number): boolean; satisfiable: boolean; stats }
```
