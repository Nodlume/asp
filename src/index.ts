import { ground, type GroundOptions } from './ground.js';
import { parse } from './parser.js';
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
  Program,
  Rule,
  ShowSignature,
  Term,
} from './types.js';

export { parse, parseTerm } from './parser.js';
export { tokenize, ParseError, type Token, type TokenType } from './lexer.js';
export {
  EvalError,
  termToString,
  groundKey,
  compareGround,
  groundEquals,
  evalTerm,
  expandTerm,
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
export { solve, type Model, type SolveOptions, type SolveResult } from './solver.js';
export { SatSolver } from './sat.js';

export interface AnswerSetOptions extends GroundOptions, SolveOptions {}

/** Parse, ground and solve a program in one call. */
export function answerSets(source: string, options: AnswerSetOptions = {}): SolveResult {
  const program = parse(source);
  const gp = ground(program, { consts: options.consts, maxAtoms: options.maxAtoms });
  return solve(gp, { models: options.models, onModel: options.onModel });
}
