/**
 * Term-level operations for grounding: rendering in Clingo syntax, the total
 * order on ground terms, evaluation and range/pool expansion under a
 * substitution, variable collection, and trail-based unification.
 */
import type { BinOp, CmpOp, GroundTerm, Term } from './types.js';

/** Thrown when encoding an invalid JS value into a term or decoding an incompatible `GroundTerm`. */
export class CodecError extends TypeError {}

/** Thrown when a term cannot be evaluated under the current substitution (for example an unbound variable, arithmetic on non-integers, division or modulo by zero, or a range/pool where it cannot be expanded). */
export class EvalError extends Error {}

/** Variable bindings keyed by variable ID; values are always ground. */
export type Substitution = Map<string, GroundTerm>;

/** Budget tracking remaining expansion steps during `expandTerm`. */
export interface ExpansionBudget {
  remaining: number;
  onExceed: () => never;
}

const IDENT_RE = /^[a-z][A-Za-z0-9_']*$/;
const NEG_IDENT_RE = /^-?[a-z][A-Za-z0-9_']*$/;
const VAR_IDENT_RE = /^[A-Z_][A-Za-z0-9_']*$/;
const BIN_OPS = new Set<BinOp>(['+', '-', '*', '/', '\\', '**']);

/** Validate a Clingo lowercase identifier (predicate, function, or symbol name). */
export function assertIdent(name: string, what: string, allowNeg = false): void {
  const ok =
    typeof name === 'string' &&
    (allowNeg ? NEG_IDENT_RE : IDENT_RE).test(name) &&
    name !== 'not' &&
    name !== '-not';
  if (!ok) {
    throw new CodecError(
      `invalid ${what} "${String(name)}": expected a lowercase identifier matching ${allowNeg ? '[-][a-z][A-Za-z0-9_\']*' : '[a-z][A-Za-z0-9_\']*'} (and not "not")`,
    );
  }
}

/**
 * Validate a Clingo variable name (uppercase letter or `_` first); throws
 * `CodecError` naming `what` when it does not match.
 */
export function assertVarIdent(name: string, what = 'variable label'): void {
  if (typeof name !== 'string' || !VAR_IDENT_RE.test(name)) {
    throw new CodecError(`invalid ${what} "${String(name)}": must start with an uppercase letter or "_"`);
  }
}

function quote(s: string): string {
  if (typeof s !== 'string') throw new CodecError(`expected string term value, got ${String(s)}`);
  let out = '"';
  for (let i = 0; i < s.length; i++) {
    const ch = s[i];
    const code = s.charCodeAt(i);
    if (ch === '\\') out += '\\\\';
    else if (ch === '"') out += '\\"';
    else if (ch === '\n') out += '\\n';
    else if (ch === '\r') out += '\\r';
    else if (ch === '\t') out += '\\t';
    else if (code < 0x20 || code === 0x7f || code === 0x2028 || code === 0x2029) {
      out += `\\u${code.toString(16).padStart(4, '0')}`;
    } else {
      out += ch;
    }
  }
  return out + '"';
}

/**
 * Render a term (ground or not) in Clingo syntax. Variables print their
 * `label` when present. A 0-arg `fn` prints as a bare name, so unlike
 * `groundKey` the output is not injective. Throws `CodecError` on malformed
 * terms (unsafe integers, invalid identifiers, unknown kinds, empty pools).
 */
export function termToString(t: Term | GroundTerm): string {
  if (!t || typeof t !== 'object') throw new CodecError('expected term object');
  switch (t.kind) {
    case 'num':
      if (typeof t.value !== 'number' || !Number.isSafeInteger(t.value)) {
        throw new CodecError(`expected safe integer in numeric term, got ${String(t.value)}`);
      }
      return String(t.value === 0 ? 0 : t.value);
    case 'sym':
      assertIdent(t.name, 'symbol', true);
      return t.name;
    case 'str':
      return quote(t.value);
    case 'var': {
      const display = t.label ?? t.name;
      assertVarIdent(display, 'variable');
      return display;
    }
    case 'fn':
      if (!Array.isArray(t.args)) throw new CodecError('expected function term args array');
      if (t.name === '') return `(${t.args.map(termToString).join(',')}${t.args.length === 1 ? ',' : ''})`;
      assertIdent(t.name, 'function name', true);
      return t.args.length === 0 ? t.name : `${t.name}(${t.args.map(termToString).join(',')})`;
    case 'binop':
      if (!BIN_OPS.has(t.op)) throw new CodecError(`invalid binary operator "${String(t.op)}"`);
      return `(${termToString(t.left)}${t.op}${termToString(t.right)})`;
    case 'neg':
      return `-${termToString(t.term)}`;
    case 'abs':
      return `|${termToString(t.term)}|`;
    case 'range':
      return `${termToString(t.from)}..${termToString(t.to)}`;
    case 'pool':
      if (!Array.isArray(t.terms) || t.terms.length === 0) {
        throw new CodecError('pool term requires at least one alternative');
      }
      return `(${t.terms.map(termToString).join(';')})`;
    default:
      throw new CodecError(`unknown term kind "${String((t as { kind?: unknown }).kind)}"`);
  }
}

/** Canonical injective key of a ground term (distinguishes 0-arg `fn` `a()` from `sym` `a`). */
export function groundKey(g: GroundTerm): string {
  if (!g || typeof g !== 'object') throw new CodecError('expected ground term object');
  switch (g.kind) {
    case 'num':
      if (typeof g.value !== 'number' || !Number.isSafeInteger(g.value)) {
        throw new CodecError(`expected safe integer in ground term, got ${String(g.value)}`);
      }
      return String(g.value === 0 ? 0 : g.value);
    case 'sym':
      assertIdent(g.name, 'symbol', true);
      return g.name;
    case 'str':
      return quote(g.value);
    case 'fn':
      if (!Array.isArray(g.args)) throw new CodecError('expected ground function args array');
      if (g.name === '') return `(${g.args.map(groundKey).join(',')}${g.args.length === 1 ? ',' : ''})`;
      assertIdent(g.name, 'function name', true);
      return g.args.length === 0 ? `${g.name}()` : `${g.name}(${g.args.map(groundKey).join(',')})`;
    default:
      throw new CodecError(`unknown ground term kind "${String((g as { kind?: unknown }).kind)}"`);
  }
}

const RANK: Record<GroundTerm['kind'], number> = { num: 0, sym: 1, str: 2, fn: 3 };

/**
 * Total order on ground terms: integers < symbols < strings < functions (Clingo's order).
 * Functions compare by arity, then name, then arguments via `compareTuple`.
 */
export function compareGround(a: GroundTerm, b: GroundTerm): number {
  if (a.kind !== b.kind) return RANK[a.kind] - RANK[b.kind];
  switch (a.kind) {
    case 'num':
      return a.value - (b as typeof a).value;
    case 'sym':
      return a.name < (b as typeof a).name ? -1 : a.name > (b as typeof a).name ? 1 : 0;
    case 'str':
      return a.value < (b as typeof a).value ? -1 : a.value > (b as typeof a).value ? 1 : 0;
    case 'fn': {
      const bf = b as typeof a;
      if (a.args.length !== bf.args.length) return a.args.length - bf.args.length;
      if (a.name !== bf.name) return a.name < bf.name ? -1 : 1;
      return compareTuple(a.args, bf.args);
    }
  }
}

/** Lexicographic comparison over tuples of ground terms using `compareGround`. */
export function compareTuple(a: readonly GroundTerm[], b: readonly GroundTerm[]): number {
  const len = Math.min(a.length, b.length);
  for (let i = 0; i < len; i++) {
    const c = compareGround(a[i], b[i]);
    if (c !== 0) return c;
  }
  return a.length - b.length;
}

/** Structural equality of ground terms, defined as `compareGround(a, b) === 0`. */
export function groundEquals(a: GroundTerm, b: GroundTerm): boolean {
  return compareGround(a, b) === 0;
}

/**
 * Applies a comparison operator using the `compareGround` total order, so
 * terms of different kinds have a deterministic order (`num < sym < str < fn`).
 */
export function compareOp(op: CmpOp, a: GroundTerm, b: GroundTerm): boolean {
  const c = compareGround(a, b);
  switch (op) {
    case '=':
      return c === 0;
    case '!=':
      return c !== 0;
    case '<':
      return c < 0;
    case '<=':
      return c <= 0;
    case '>':
      return c > 0;
    case '>=':
      return c >= 0;
  }
}

const domainEvalErrors = new WeakSet<EvalError>();

function domainEvalError(message: string): EvalError {
  const err = new EvalError(message);
  domainEvalErrors.add(err);
  return err;
}

function num(g: GroundTerm, what: string): number {
  if (g.kind !== 'num') throw domainEvalError(`${what} requires integers, got ${termToString(g)}`);
  if (typeof g.value !== 'number' || !Number.isSafeInteger(g.value)) {
    throw domainEvalError(`${what} requires safe integers, got ${String(g.value)}`);
  }
  return g.value === 0 ? 0 : g.value;
}

function safeInt(value: number, what: string): GroundTerm {
  if (typeof value !== 'number' || !Number.isSafeInteger(value)) {
    throw domainEvalError(`integer overflow in ${what}`);
  }
  return { kind: 'num', value: value === 0 ? 0 : value };
}

function evalPow(base: number, exp: number): GroundTerm {
  if (exp < 0) {
    if (base === 0) throw domainEvalError('zero to negative power');
    if (base === 1) return { kind: 'num', value: 1 };
    if (base === -1) return { kind: 'num', value: exp % 2 === 0 ? 1 : -1 };
    return { kind: 'num', value: 0 };
  }
  if (exp === 0) return { kind: 'num', value: 1 };
  if (base === 0) return { kind: 'num', value: 0 };
  if (base === 1) return { kind: 'num', value: 1 };
  if (base === -1) return { kind: 'num', value: exp % 2 === 0 ? 1 : -1 };
  if (exp >= 53) throw domainEvalError('integer overflow in operator **');
  let result = 1;
  let cur = base;
  let e = exp;
  while (e > 0) {
    if (e & 1) {
      result *= cur;
      if (!Number.isSafeInteger(result)) throw domainEvalError('integer overflow in operator **');
    }
    e = Math.floor(e / 2);
    if (e > 0) {
      cur *= cur;
      if (!Number.isSafeInteger(cur)) throw domainEvalError('integer overflow in operator **');
    }
  }
  return safeInt(result, 'operator **');
}

/**
 * Evaluate a term under a substitution. Ranges and pools are not allowed here
 * (use `expandTerm`). Integer division truncates toward zero, `\` is
 * JavaScript `%`, and `**` is truncated (a negative exponent gives 0 unless the
 * base is 1 or -1). Negation also applies to non-negated symbols and named
 * functions by prefixing `-` to the name. Throws `EvalError` on failure,
 * including results outside the safe-integer range.
 */
export function evalTerm(t: Term, sub: Substitution): GroundTerm {
  switch (t.kind) {
    case 'num':
      return safeInt(t.value, 'integer literal');
    case 'sym':
      if (typeof t.name !== 'string' || !NEG_IDENT_RE.test(t.name) || t.name === 'not' || t.name === '-not') {
        throw new EvalError(`invalid symbol "${String(t.name)}"`);
      }
      return t;
    case 'str':
      if (typeof t.value !== 'string') throw new EvalError(`expected string, got ${String(t.value)}`);
      return t;
    case 'var': {
      const v = sub.get(t.name);
      if (!v) throw new EvalError(`unbound variable ${t.label ?? t.name}`);
      return v;
    }
    case 'fn':
      if (t.name !== '' && (!NEG_IDENT_RE.test(t.name) || t.name === 'not' || t.name === '-not')) {
        throw new EvalError(`invalid function name "${String(t.name)}"`);
      }
      return { kind: 'fn', name: t.name, args: t.args.map((a) => evalTerm(a, sub)) };
    case 'binop': {
      const l = num(evalTerm(t.left, sub), `operator ${t.op}`);
      const r = num(evalTerm(t.right, sub), `operator ${t.op}`);
      switch (t.op) {
        case '+':
          return safeInt(l + r, 'operator +');
        case '-':
          return safeInt(l - r, 'operator -');
        case '*':
          return safeInt(l * r, 'operator *');
        case '/':
          if (r === 0) throw domainEvalError('division by zero');
          return safeInt(Math.trunc(l / r), 'operator /');
        case '\\':
          if (r === 0) throw domainEvalError('modulo by zero');
          return safeInt(l % r, 'operator \\');
        case '**':
          return evalPow(l, r);
      }
      break;
    }
    case 'neg': {
      const v = evalTerm(t.term, sub);
      if (v.kind === 'num') return safeInt(-v.value, 'unary -');
      if (v.kind === 'sym' && IDENT_RE.test(v.name) && v.name !== 'not') {
        return { kind: 'sym', name: `-${v.name}` };
      }
      if (v.kind === 'fn' && v.name !== '' && IDENT_RE.test(v.name) && v.name !== 'not') {
        return { kind: 'fn', name: `-${v.name}`, args: v.args };
      }
      throw domainEvalError(`cannot negate ${termToString(v)}`);
    }
    case 'abs':
      return safeInt(Math.abs(num(evalTerm(t.term, sub), 'absolute value')), 'absolute value');
    case 'range':
      throw new EvalError('range term in a position where it cannot be expanded');
    case 'pool':
      throw new EvalError('pool term in a position where it cannot be expanded');
  }
  throw new EvalError('unreachable');
}

const DEFAULT_MAX_TERM_EXPANSION = 1_000_000;

/**
 * Evaluate a term, expanding `L..U` ranges and `(a;b)` pools (including inside
 * function arguments, as a cross product) into every instance. An empty range
 * (`L > U`) yields no instances. Ranges or pools nested inside arithmetic,
 * negation or absolute value are not expanded and throw `EvalError`.
 *
 * `budget` is charged for each range size, pool alternative and intermediate
 * argument cross product; `onExceed` is called when a charge would exceed
 * `remaining`. Without a budget, a default of 1,000,000 is used and exceeding
 * it throws `EvalError`.
 */
export function expandTerm(t: Term, sub: Substitution, budget?: ExpansionBudget): GroundTerm[] {
  const activeBudget: ExpansionBudget =
    budget ?? {
      remaining: DEFAULT_MAX_TERM_EXPANSION,
      onExceed: () => {
        throw new EvalError(`term expansion exceeded ${DEFAULT_MAX_TERM_EXPANSION} instances`);
      },
    };
  return expandTermWithBudget(t, sub, activeBudget);
}

function expandTermWithBudget(t: Term, sub: Substitution, budget: ExpansionBudget): GroundTerm[] {
  switch (t.kind) {
    case 'range': {
      const from = num(evalTerm(t.from, sub), 'range');
      const to = num(evalTerm(t.to, sub), 'range');
      if (from > to) return [];
      const count = to - from + 1;
      if (!Number.isSafeInteger(count) || count > budget.remaining) {
        budget.onExceed();
      }
      budget.remaining -= count;
      const out: GroundTerm[] = [];
      for (let i = from; ; i++) {
        out.push({ kind: 'num', value: i === 0 ? 0 : i });
        if (i === to) break;
      }
      return out;
    }
    case 'fn': {
      if (t.name !== '' && (!NEG_IDENT_RE.test(t.name) || t.name === 'not' || t.name === '-not')) {
        throw new EvalError(`invalid function name "${String(t.name)}"`);
      }
      let combos: GroundTerm[][] = [[]];
      for (const arg of t.args) {
        const values = expandTermWithBudget(arg, sub, budget);
        if (values.length === 0) {
          combos = [];
          continue;
        }
        const prod = combos.length * values.length;
        if (!Number.isSafeInteger(prod) || prod > budget.remaining) {
          budget.onExceed();
        }
        budget.remaining -= prod;
        const next: GroundTerm[][] = [];
        for (const c of combos) for (const v of values) next.push([...c, v]);
        combos = next;
      }
      return combos.map((args) => ({ kind: 'fn', name: t.name, args }));
    }
    case 'pool': {
      const out: GroundTerm[] = [];
      for (const alt of t.terms) {
        let expanded: GroundTerm[];
        try {
          expanded = expandTermWithBudget(alt, sub, budget);
        } catch (err) {
          if (err instanceof EvalError && domainEvalErrors.has(err)) {
            continue;
          }
          throw err;
        }
        if (expanded.length > budget.remaining) {
          budget.onExceed();
        }
        budget.remaining -= expanded.length;
        for (const item of expanded) out.push(item);
      }
      return out;
    }
    default:
      return [evalTerm(t, sub)];
  }
}

/** True when `t` contains a `range` or `pool` sub-term. */
export function hasExpandableTerm(t: Term): boolean {
  switch (t.kind) {
    case 'range':
    case 'pool':
      return true;
    case 'fn':
      return t.args.some(hasExpandableTerm);
    case 'binop':
      return hasExpandableTerm(t.left) || hasExpandableTerm(t.right);
    case 'neg':
    case 'abs':
      return hasExpandableTerm(t.term);
    default:
      return false;
  }
}

/** Collect variable IDs occurring in a term. */
export function termVars(t: Term, out: Set<string> = new Set()): Set<string> {
  switch (t.kind) {
    case 'var':
      out.add(t.name);
      break;
    case 'fn':
      for (const a of t.args) termVars(a, out);
      break;
    case 'binop':
      termVars(t.left, out);
      termVars(t.right, out);
      break;
    case 'neg':
    case 'abs':
      termVars(t.term, out);
      break;
    case 'range':
      termVars(t.from, out);
      termVars(t.to, out);
      break;
    case 'pool':
      for (const a of t.terms) termVars(a, out);
      break;
  }
  return out;
}

/** Variables that occur inside arithmetic (they must be bound before the term can be matched). */
export function arithmeticVars(t: Term, out: Set<string> = new Set()): Set<string> {
  switch (t.kind) {
    case 'fn':
      for (const a of t.args) arithmeticVars(a, out);
      break;
    case 'pool':
      for (const a of t.terms) arithmeticVars(a, out);
      break;
    case 'binop':
    case 'neg':
    case 'abs':
    case 'range':
      termVars(t, out);
      break;
  }
  return out;
}

/** True when every variable occurring in `t` has a binding in `sub`. */
export function isBound(t: Term, sub: Substitution): boolean {
  for (const v of termVars(t)) if (!sub.has(v)) return false;
  return true;
}

/**
 * Unify a pattern with a ground term, binding variables into `sub` and recording
 * new bindings in `trail` so the caller can undo them. Arithmetic sub-terms are
 * evaluated (their variables must already be bound).
 */
export function unify(p: Term, g: GroundTerm, sub: Substitution, trail: string[]): boolean {
  switch (p.kind) {
    case 'var': {
      const bound = sub.get(p.name);
      if (bound) return groundEquals(bound, g);
      sub.set(p.name, g);
      trail.push(p.name);
      return true;
    }
    case 'num':
      return g.kind === 'num' && g.value === p.value;
    case 'sym':
      return g.kind === 'sym' && g.name === p.name;
    case 'str':
      return g.kind === 'str' && g.value === p.value;
    case 'fn':
      if (g.kind !== 'fn' || g.name !== p.name || g.args.length !== p.args.length) return false;
      for (let i = 0; i < p.args.length; i++) if (!unify(p.args[i], g.args[i], sub, trail)) return false;
      return true;
    case 'binop':
    case 'neg':
    case 'abs':
      try {
        return groundEquals(evalTerm(p, sub), g);
      } catch {
        return false;
      }
    case 'range':
    case 'pool':
      return false;
  }
}

/**
 * Backtracks `unify`: removes bindings recorded in `trail` after position
 * `mark` (a prior `trail.length`), truncating the trail back to `mark`.
 */
export function undo(sub: Substitution, trail: string[], mark: number): void {
  while (trail.length > mark) sub.delete(trail.pop()!);
}
