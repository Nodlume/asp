/** Arithmetic operators. `\` is modulo, `**` is power, `/` is integer division. */
export type BinOp = '+' | '-' | '*' | '/' | '\\' | '**';
export type CmpOp = '=' | '!=' | '<' | '<=' | '>' | '>=';

/** A (possibly non-ground) term as written in the program. */
export type Term =
  | { kind: 'num'; value: number }
  | { kind: 'sym'; name: string }
  | { kind: 'str'; value: string }
  | { kind: 'var'; name: string }
  | { kind: 'fn'; name: string; args: Term[] }
  | { kind: 'binop'; op: BinOp; left: Term; right: Term }
  | { kind: 'neg'; term: Term }
  | { kind: 'abs'; term: Term }
  | { kind: 'range'; from: Term; to: Term }
  /** Pooling `p(a;b)`: expands to one instance per alternative (heads and facts only). */
  | { kind: 'pool'; terms: Term[] };

/** A fully evaluated term. Tuples are functions with the empty name. */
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

export interface AtomLiteral {
  kind: 'atom';
  atom: Atom;
  /** Default negation `not p`. */
  negated: boolean;
}

export interface CmpLiteral {
  kind: 'cmp';
  op: CmpOp;
  left: Term;
  right: Term;
}

/** Literals allowed inside conditions (choice elements, aggregate elements). */
export type ConditionLiteral = AtomLiteral | CmpLiteral;

export interface AggregateElement {
  terms: Term[];
  condition: ConditionLiteral[];
}

/** `[not] [L op] #count { t1,..,tn : cond ; ... } [op U]`, normalised to inclusive bounds. */
export interface AggregateLiteral {
  kind: 'aggregate';
  fn: 'count';
  negated: boolean;
  lower?: Term;
  upper?: Term;
  elements: AggregateElement[];
}

export type Literal = AtomLiteral | CmpLiteral | AggregateLiteral;

export interface ChoiceElement {
  atom: Atom;
  condition: ConditionLiteral[];
}

export type Head =
  | { kind: 'atom'; atom: Atom }
  | { kind: 'choice'; elements: ChoiceElement[]; lower?: Term; upper?: Term }
  | { kind: 'none' };

export interface Rule {
  head: Head;
  body: Literal[];
  /** Source text, for error messages. */
  text?: string;
}

export interface ShowSignature {
  name: string;
  arity: number;
}

export interface Program {
  rules: Rule[];
  /** `null` = show everything (no `#show` statements). */
  shows: ShowSignature[] | null;
  consts: Record<string, Term>;
}
