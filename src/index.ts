/**
 * Public entry point for `@quokkaquery/asp`: re-exports the typed codecs,
 * rule/program builders, Clingo printer, term utilities, grounder, stable-model
 * solver, and CDCL SAT core, plus `answerSets` as a one-call ground → solve pipeline.
 */
import type { ProgramInput } from './build.js';
import { ground, type GroundOptions } from './ground.js';
import { solve, type SolveOptions, type SolveResult } from './solver.js';

export type {
  AggregateElement,
  AggregateLiteral,
  Atom,
  AtomLiteral,
  BinOp,
  ChoiceElement,
  CmpLiteral,
  CmpOp,
  ConditionLiteral,
  GroundTerm,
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

export {
  t,
  _,
  CodecError,
  isExpr,
  isWildcard,
  tupleCodec,
  fnCodec,
  type ArgInput,
  type ArgInputs,
  type Codec,
  type DecodedTuple,
  type EnumSymCodec,
  type Expr,
  type FnCodec,
  type Infer,
  type TermInput,
  type TupleCodec,
  type Wildcard,
} from './codec.js';

export {
  predicate,
  v,
  lit,
  range,
  pool,
  add,
  sub,
  mul,
  div,
  mod,
  pow,
  neg,
  abs,
  not,
  eq,
  neq,
  lt,
  lte,
  gt,
  gte,
  given,
  elem,
  count,
  countElements,
  fact,
  facts,
  rule,
  choice,
  forbid,
  program,
  ruleToString,
  programToString,
  type BuildableRule,
  type ChoiceBounds,
  type CmpBuilder,
  type CountBuilder,
  type PosPredicate,
  type Predicate,
  type ProgramInput,
  type ProgramSpec,
  type Var,
  type VarFactory,
} from './build.js';

export {
  EvalError,
  termToString,
  groundKey,
  compareGround,
  compareTuple,
  groundEquals,
  evalTerm,
  expandTerm,
  hasExpandableTerm,
  termVars,
  unify,
  type Substitution,
} from './terms.js';

export {
  ground,
  groundToString,
  GroundError,
  isGLit,
  type GroundProgram,
  type GroundAtom,
  type GroundOptions,
  type GRule,
  type GLit,
  type GCount,
  type GBodyItem,
  type GChoice,
} from './ground.js';

export { solve, SolveError, type Model, type SolveOptions, type SolveResult } from './solver.js';
export { SatSolver } from './sat.js';

/** Combined grounder and solver options accepted by `answerSets`. */
export interface AnswerSetOptions extends GroundOptions, SolveOptions {}

/**
 * Ground and solve a typed ASP program (or rule list / `{ rules, show }` spec)
 * in one call. `maxAtoms` and `maxSteps` go to `ground`; `models`, `onModel`, and `maxVars` go to `solve`.
 */
export function answerSets(input: ProgramInput, options: AnswerSetOptions = {}): SolveResult {
  const gp = ground(input, { maxAtoms: options.maxAtoms, maxSteps: options.maxSteps });
  return solve(gp, { models: options.models, onModel: options.onModel, maxVars: options.maxVars });
}
