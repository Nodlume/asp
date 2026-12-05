/**
 * Syntax tree for answer set programs: terms, literals, rule heads, rules,
 * and programs with optional `#show` signatures.
 */

/** Arithmetic operators. `\` is modulo, `**` is power, `/` is integer division. */
export type BinOp = '+' | '-' | '*' | '/' | '\\' | '**';
/** Comparison operators usable in comparison literals. */
export type CmpOp = '=' | '!=' | '<' | '<=' | '>' | '>=';

/** A logic variable term; `name` uniquely identifies the variable during grounding, while `label` is its human-readable name. */
export interface VarTerm {
  kind: 'var';
  name: string;
  label?: string;
}

/** A (possibly non-ground) term in a rule. */
export type Term =
  | { kind: 'num'; value: number }
  | { kind: 'sym'; name: string }
  | { kind: 'str'; value: string }
  | VarTerm
  | { kind: 'fn'; name: string; args: Term[] }
  | { kind: 'binop'; op: BinOp; left: Term; right: Term }
  | { kind: 'neg'; term: Term }
  | { kind: 'abs'; term: Term }
  | { kind: 'range'; from: Term; to: Term }
  /** Pooling `p(a;b)`: expands to one instance per alternative in rule heads and `=` assignments. */
  | { kind: 'pool'; terms: Term[] };

/** A fully evaluated term. Tuples are functions with the empty name `""`. */
export type GroundTerm =
  | { kind: 'num'; value: number }
  | { kind: 'sym'; name: string }
  | { kind: 'str'; value: string }
  | { kind: 'fn'; name: string; args: GroundTerm[] };

/** Predicate application. Classical negation `-p(X)` is stored as the name `-p`. */
export interface Atom {
  name: string;
  args: Term[];
}

/** An atom without default negation, usable as a rule head, fact, choice element, or positive body literal. */
export interface PosAtomLiteral {
  kind: 'atom';
  atom: Atom;
  negated: false;
}

/** An atom under default negation (`not p`), usable in rule bodies and conditions. */
export interface NegAtomLiteral {
  kind: 'atom';
  atom: Atom;
  negated: true;
}

/** An atom in a body or condition, optionally under default negation. */
export type AtomLiteral = PosAtomLiteral | NegAtomLiteral;

/** A built-in comparison `left op right` between two terms. */
export interface CmpLiteral {
  kind: 'cmp';
  op: CmpOp;
  left: Term;
  right: Term;
}

/** Literals allowed inside conditions (choice elements, aggregate elements). */
export type ConditionLiteral = AtomLiteral | CmpLiteral;

/** One `t1,..,tn : cond` entry of an aggregate: the term tuple and the literals that condition it. */
export interface AggregateElement {
  terms: Term[];
  condition: ConditionLiteral[];
}

/** A non-negated `#count` aggregate literal, normalised to inclusive bounds. */
export interface PosAggregateLiteral {
  kind: 'aggregate';
  fn: 'count';
  negated: false;
  lower?: Term;
  upper?: Term;
  elements: AggregateElement[];
}

/** A default-negated `#count` aggregate literal (`not #count{...}` or `!=` bound). */
export interface NegAggregateLiteral {
  kind: 'aggregate';
  fn: 'count';
  negated: true;
  lower?: Term;
  upper?: Term;
  elements: AggregateElement[];
}

/** `[not] [L <=] #count { t1,..,tn : cond ; ... } [<= U]`, normalised to inclusive bounds. */
export type AggregateLiteral = PosAggregateLiteral | NegAggregateLiteral;

/** Any literal allowed in a rule body; unlike `ConditionLiteral`, this includes aggregates. */
export type Literal = AtomLiteral | CmpLiteral | AggregateLiteral;

/** One `atom : cond` entry of a choice head; the atom may be chosen when the condition holds. */
export interface ChoiceElement {
  atom: Atom;
  condition: ConditionLiteral[];
}

/**
 * Rule head: a single atom, a choice `[L] { ... } [U]` with optional
 * cardinality bounds, or `none` for a headless rule (integrity constraint).
 */
export type Head =
  | { kind: 'atom'; atom: Atom }
  | { kind: 'choice'; elements: ChoiceElement[]; lower?: Term; upper?: Term }
  | { kind: 'none' };

/** A single `head :- body.` statement. */
export interface Rule {
  head: Head;
  body: Literal[];
  /** Rendered text, used in error messages. */
  text?: string;
}

/** A predicate selected for output (`#show name/arity`). */
export interface ShowSignature {
  name: string;
  arity: number;
}

/** A complete logic program: its rules and optional output filter. */
export interface Program {
  rules: Rule[];
  /** `null` = show everything; `[]` = show nothing. */
  shows: ShowSignature[] | null;
}
