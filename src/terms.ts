import type { CmpOp, GroundTerm, Term } from './types.js';

/** Thrown when a term cannot be evaluated under the current substitution (unbound variable, arithmetic on symbols, division by zero). */
export class EvalError extends Error {}

export type Substitution = Map<string, GroundTerm>;

function quote(s: string): string {
  return `"${s.replace(/\\/g, '\\\\').replace(/"/g, '\\"')}"`;
}

/** Render a term (ground or not) in Clingo syntax. */
export function termToString(t: Term | GroundTerm): string {
  switch (t.kind) {
    case 'num':
      return String(t.value);
    case 'sym':
      return t.name;
    case 'str':
      return quote(t.value);
    case 'var':
      return t.name;
    case 'fn':
      if (t.name === '') return `(${t.args.map(termToString).join(',')}${t.args.length === 1 ? ',' : ''})`;
      return t.args.length === 0 ? t.name : `${t.name}(${t.args.map(termToString).join(',')})`;
    case 'binop':
      return `(${termToString(t.left)}${t.op}${termToString(t.right)})`;
    case 'neg':
      return `-${termToString(t.term)}`;
    case 'abs':
      return `|${termToString(t.term)}|`;
    case 'range':
      return `${termToString(t.from)}..${termToString(t.to)}`;
    case 'pool':
      return `(${t.terms.map(termToString).join(';')})`;
  }
}

/** Canonical key of a ground term. */
export const groundKey = (g: GroundTerm): string => termToString(g);

const RANK: Record<GroundTerm['kind'], number> = { num: 0, sym: 1, str: 2, fn: 3 };

/** Total order on ground terms: integers < symbols < strings < functions (Clingo's order). */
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
      for (let i = 0; i < a.args.length; i++) {
        const c = compareGround(a.args[i], bf.args[i]);
        if (c !== 0) return c;
      }
      return 0;
    }
  }
}

export function groundEquals(a: GroundTerm, b: GroundTerm): boolean {
  return compareGround(a, b) === 0;
}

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

function num(g: GroundTerm, what: string): number {
  if (g.kind !== 'num') throw new EvalError(`${what} requires integers, got ${termToString(g)}`);
  return g.value;
}

/** Evaluate a term under a substitution. Ranges are not allowed here (use `expandTerm`). */
export function evalTerm(t: Term, sub: Substitution): GroundTerm {
  switch (t.kind) {
    case 'num':
    case 'sym':
    case 'str':
      return t;
    case 'var': {
      const v = sub.get(t.name);
      if (!v) throw new EvalError(`unbound variable ${t.name}`);
      return v;
    }
    case 'fn':
      return { kind: 'fn', name: t.name, args: t.args.map((a) => evalTerm(a, sub)) };
    case 'binop': {
      const l = num(evalTerm(t.left, sub), `operator ${t.op}`);
      const r = num(evalTerm(t.right, sub), `operator ${t.op}`);
      switch (t.op) {
        case '+':
          return { kind: 'num', value: l + r };
        case '-':
          return { kind: 'num', value: l - r };
        case '*':
          return { kind: 'num', value: l * r };
        case '/':
          if (r === 0) throw new EvalError('division by zero');
          return { kind: 'num', value: Math.trunc(l / r) };
        case '\\':
          if (r === 0) throw new EvalError('modulo by zero');
          return { kind: 'num', value: l % r };
        case '**':
          return { kind: 'num', value: Math.trunc(Math.pow(l, r)) };
      }
      break;
    }
    case 'neg': {
      const v = evalTerm(t.term, sub);
      if (v.kind === 'num') return { kind: 'num', value: -v.value };
      if (v.kind === 'sym') return { kind: 'sym', name: `-${v.name}` };
      if (v.kind === 'fn' && v.name !== '') return { kind: 'fn', name: `-${v.name}`, args: v.args };
      throw new EvalError(`cannot negate ${termToString(v)}`);
    }
    case 'abs':
      return { kind: 'num', value: Math.abs(num(evalTerm(t.term, sub), 'absolute value')) };
    case 'range':
      throw new EvalError('range term in a position where it cannot be expanded');
    case 'pool':
      throw new EvalError('pool term in a position where it cannot be expanded');
  }
  throw new EvalError('unreachable');
}

/** Evaluate a term, expanding `L..U` ranges (including inside function arguments) into every instance. */
export function expandTerm(t: Term, sub: Substitution): GroundTerm[] {
  switch (t.kind) {
    case 'range': {
      const from = num(evalTerm(t.from, sub), 'range');
      const to = num(evalTerm(t.to, sub), 'range');
      const out: GroundTerm[] = [];
      for (let i = from; i <= to; i++) out.push({ kind: 'num', value: i });
      return out;
    }
    case 'fn': {
      let combos: GroundTerm[][] = [[]];
      for (const arg of t.args) {
        const values = expandTerm(arg, sub);
        const next: GroundTerm[][] = [];
        for (const c of combos) for (const v of values) next.push([...c, v]);
        combos = next;
      }
      return combos.map((args) => ({ kind: 'fn', name: t.name, args }));
    }
    case 'pool':
      return t.terms.flatMap((alt) => expandTerm(alt, sub));
    default:
      return [evalTerm(t, sub)];
  }
}

/** Collect variable names occurring in a term. */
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

export function undo(sub: Substitution, trail: string[], mark: number): void {
  while (trail.length > mark) sub.delete(trail.pop()!);
}

/** Replace symbolic constants by their `#const` definitions. */
export function substituteConsts(t: Term, consts: Record<string, Term>): Term {
  switch (t.kind) {
    case 'sym':
      return consts[t.name] ?? t;
    case 'fn':
      return { ...t, args: t.args.map((a) => substituteConsts(a, consts)) };
    case 'binop':
      return { ...t, left: substituteConsts(t.left, consts), right: substituteConsts(t.right, consts) };
    case 'neg':
    case 'abs':
      return { ...t, term: substituteConsts(t.term, consts) };
    case 'range':
      return { ...t, from: substituteConsts(t.from, consts), to: substituteConsts(t.to, consts) };
    case 'pool':
      return { ...t, terms: t.terms.map((a) => substituteConsts(a, consts)) };
    default:
      return t;
  }
}
