# @quokkaquery/asp — API

Compact signatures. Import from `@quokkaquery/asp`.

## One-shot

```ts
interface AnswerSetOptions { models?: number /* 1; 0 = all */; onModel?(m: Model): boolean | void; consts?: Record<string, number | string>; maxAtoms?: number /* 1e6 */ }
function answerSets(source: string, options?: AnswerSetOptions): SolveResult
```

## Parsing

```ts
function parse(source: string): Program                  // throws ParseError (line, col)
function parseTerm(source: string): Term
function tokenize(source: string): Token[]
class ParseError extends Error { line: number; col: number }

type Term = { kind: 'num'; value } | { kind: 'sym'; name } | { kind: 'str'; value } | { kind: 'var'; name }
  | { kind: 'fn'; name; args: Term[] } | { kind: 'binop'; op; left; right } | { kind: 'neg'; term } | { kind: 'abs'; term }
  | { kind: 'range'; from; to } | { kind: 'pool'; terms: Term[] }
interface Atom { name: string; args: Term[] }            // classical negation: name '-p'
type Literal = AtomLiteral | CmpLiteral | AggregateLiteral
interface AtomLiteral { kind: 'atom'; atom: Atom; negated: boolean }
interface CmpLiteral { kind: 'cmp'; op: CmpOp; left: Term; right: Term }
interface AggregateLiteral { kind: 'aggregate'; fn: 'count'; negated; lower?: Term; upper?: Term; elements: { terms: Term[]; condition: ConditionLiteral[] }[] }
type Head = { kind: 'atom'; atom } | { kind: 'choice'; elements: { atom; condition }[]; lower?; upper? } | { kind: 'none' }
interface Rule { head: Head; body: Literal[]; text?: string }
interface Program { rules: Rule[]; shows: { name; arity }[] | null; consts: Record<string, Term> }
```

## Grounding

```ts
function ground(program: Program, options?: { consts?: Record<string, number | string>; maxAtoms?: number }): GroundProgram  // throws GroundError
function groundToString(gp: GroundProgram): string
class GroundError extends Error

interface GroundAtom { id: number; name: string; args: GroundTerm[]; key: string }
interface GLit { atom: number; neg: boolean }
interface GCount { kind: 'count'; negated; lower: number | null; upper: number | null; elements: { tuple: string; cond: GLit[] }[] }
type GBodyItem = GLit | GCount;  const isGLit: (b: GBodyItem) => b is GLit
interface GChoice { elements: { atom: number; cond: GLit[] }[]; lower: number | null; upper: number | null }
interface GRule { head: number | null; choice: GChoice | null; body: GBodyItem[] }
interface GroundProgram { atoms: GroundAtom[]; rules: GRule[]; shows: ShowSignature[] | null }
```

## Solving

```ts
function solve(gp: GroundProgram, options?: { models?: number; onModel?(m: Model): boolean | void }): SolveResult
interface Model { atoms: GroundAtom[] /* shown */; all: GroundAtom[]; symbols: string[]; has(key): boolean; toString(): string }
interface SolveResult { models: Model[]; satisfiable: boolean; exhausted: boolean; stats: { conflicts; decisions; loopFormulas; variables } }
```

## Terms

```ts
type GroundTerm = { kind: 'num'; value } | { kind: 'sym'; name } | { kind: 'str'; value } | { kind: 'fn'; name; args: GroundTerm[] }
function termToString(t: Term | GroundTerm): string;  function groundKey(g: GroundTerm): string
function compareGround(a, b): number;  function groundEquals(a, b): boolean      // ints < symbols < strings < functions
function evalTerm(t: Term, sub: Map<string, GroundTerm>): GroundTerm             // throws EvalError
function expandTerm(t: Term, sub): GroundTerm[]                                  // ranges and pools
function termVars(t: Term): Set<string>
function unify(pattern: Term, ground: GroundTerm, sub, trail: string[]): boolean
```

## SAT core

```ts
class SatSolver { newVar(): number; addClause(lits: number[]): boolean; solve(): boolean; value(v): boolean; satisfiable: boolean; stats }
```
