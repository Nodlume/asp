import { ParseError, tokenize, type Token } from './lexer.js';
import type {
  AggregateElement,
  AggregateLiteral,
  Atom,
  AtomLiteral,
  ChoiceElement,
  CmpOp,
  ConditionLiteral,
  Head,
  Literal,
  Program,
  Rule,
  Term,
} from './types.js';

const CMP_OPS: ReadonlySet<string> = new Set(['=', '!=', '<', '<=', '>', '>=']);

class Parser {
  private pos = 0;
  private anon = 0;

  constructor(
    private readonly tokens: Token[],
    private readonly src: string,
  ) {}

  // ----------------------------------------------------------- token helpers

  private peek(offset = 0): Token {
    return this.tokens[Math.min(this.pos + offset, this.tokens.length - 1)];
  }
  private next(): Token {
    return this.tokens[this.pos++];
  }
  private isPunct(value: string, offset = 0): boolean {
    const t = this.peek(offset);
    return t.type === 'punct' && t.value === value;
  }
  private isDirective(value: string, offset = 0): boolean {
    const t = this.peek(offset);
    return t.type === 'directive' && t.value === value;
  }
  private isCmp(offset = 0): boolean {
    const t = this.peek(offset);
    return t.type === 'punct' && CMP_OPS.has(t.value);
  }
  private expect(value: string): Token {
    const t = this.peek();
    if (t.type !== 'punct' || t.value !== value) this.fail(`expected "${value}" but found "${t.value || 'end of input'}"`, t);
    return this.next();
  }
  private fail(message: string, t: Token = this.peek()): never {
    throw new ParseError(message, t.line, t.col);
  }

  // ----------------------------------------------------------- program

  parseProgram(): Program {
    const program: Program = { rules: [], shows: null, consts: {} };
    while (this.peek().type !== 'eof') this.parseStatement(program);
    return program;
  }

  private parseStatement(program: Program): void {
    const start = this.peek();
    if (start.type === 'directive') {
      switch (start.value) {
        case '#show': {
          this.next();
          if (this.isPunct('.')) {
            this.next();
            program.shows ??= [];
            return;
          }
          const t = this.next();
          if (t.type !== 'ident' && !(t.type === 'punct' && t.value === '-')) this.fail('expected predicate name after #show', t);
          const name = t.type === 'punct' ? `-${this.next().value}` : t.value;
          this.expect('/');
          const arity = this.next();
          if (arity.type !== 'num') this.fail('expected arity', arity);
          this.expect('.');
          (program.shows ??= []).push({ name, arity: Number(arity.value) });
          return;
        }
        case '#const': {
          this.next();
          const name = this.next();
          if (name.type !== 'ident') this.fail('expected constant name after #const', name);
          this.expect('=');
          const value = this.parseTerm();
          this.expect('.');
          program.consts[name.value] = value;
          return;
        }
        default:
          this.fail(`unsupported statement ${start.value}`, start);
      }
    }
    const rule = this.parseRule();
    const end = this.tokens[this.pos - 1];
    rule.text = this.src.slice(start.pos, end.pos + end.value.length).replace(/\s+/g, ' ');
    program.rules.push(rule);
  }

  private parseRule(): Rule {
    let head: Head;
    if (this.isPunct(':-')) head = { kind: 'none' };
    else head = this.parseHead();
    let body: Literal[] = [];
    if (this.isPunct(':-')) {
      this.next();
      if (!this.isPunct('.')) body = this.parseBody();
    }
    this.expect('.');
    return { head, body };
  }

  private parseHead(): Head {
    if (this.isPunct('{')) return this.parseChoice(undefined);
    const t = this.parseTerm();
    if (this.isPunct('{')) return this.parseChoice(t);
    return { kind: 'atom', atom: this.termToAtom(t) };
  }

  private parseChoice(lower: Term | undefined): Head {
    this.expect('{');
    const elements: ChoiceElement[] = [];
    while (!this.isPunct('}')) {
      const atom = this.termToAtom(this.parseTerm());
      const condition: ConditionLiteral[] = [];
      if (this.isPunct(':')) {
        this.next();
        condition.push(this.parseConditionLiteral());
        while (this.isPunct(',')) {
          this.next();
          condition.push(this.parseConditionLiteral());
        }
      }
      elements.push({ atom, condition });
      if (this.isPunct(';')) this.next();
      else if (!this.isPunct('}')) this.fail('expected ";" or "}" in choice rule');
    }
    this.expect('}');
    let upper: Term | undefined;
    if (this.isCmp()) {
      const op = this.next().value as CmpOp;
      const bound = this.parseTerm();
      const b = this.rightBound(op, bound);
      if (b.negate) this.fail('"!=" is not allowed on choice rule bounds');
      lower = b.lower ?? lower;
      upper = b.upper;
    } else if (!this.isPunct('.') && !this.isPunct(':-')) {
      upper = this.parseTerm();
    }
    return { kind: 'choice', elements, lower, upper };
  }

  /** `{...} op t`: normalise to inclusive bounds. `!=` becomes a negated `=`. */
  private rightBound(op: CmpOp, t: Term): { lower?: Term; upper?: Term; negate?: boolean } {
    const plus = (n: number): Term => ({ kind: 'binop', op: '+', left: t, right: { kind: 'num', value: n } });
    switch (op) {
      case '=':
        return { lower: t, upper: t };
      case '!=':
        return { lower: t, upper: t, negate: true };
      case '<=':
        return { upper: t };
      case '<':
        return { upper: plus(-1) };
      case '>=':
        return { lower: t };
      case '>':
        return { lower: plus(1) };
    }
  }

  /** `t op {...}`: normalise to inclusive bounds. */
  private leftBound(t: Term, op: CmpOp): { lower?: Term; upper?: Term; negate?: boolean } {
    const flipped: Record<CmpOp, CmpOp> = { '=': '=', '!=': '!=', '<': '>', '<=': '>=', '>': '<', '>=': '<=' };
    return this.rightBound(flipped[op], t);
  }

  private parseBody(): Literal[] {
    const body: Literal[] = [this.parseLiteral()];
    while (this.isPunct(',')) {
      this.next();
      body.push(this.parseLiteral());
    }
    return body;
  }

  private parseLiteral(): Literal {
    let negated = false;
    if (this.peek().type === 'ident' && this.peek().value === 'not') {
      this.next();
      negated = true;
      if (this.peek().type === 'ident' && this.peek().value === 'not') this.fail('"not not" is not supported');
    }
    if (this.peek().type === 'directive') return this.parseAggregate(negated, undefined);
    const t = this.parseTerm();
    if (this.isCmp()) {
      const op = this.next().value as CmpOp;
      if (this.peek().type === 'directive') return this.parseAggregate(negated, this.leftBound(t, op));
      if (negated) this.fail('"not" before a comparison is not supported; negate the operator instead');
      return { kind: 'cmp', op, left: t, right: this.parseTerm() };
    }
    return { kind: 'atom', atom: this.termToAtom(t), negated };
  }

  private parseConditionLiteral(): ConditionLiteral {
    const lit = this.parseLiteral();
    if (lit.kind === 'aggregate') this.fail('aggregates are not allowed inside conditions');
    return lit;
  }

  private parseAggregate(negated: boolean, left: { lower?: Term; upper?: Term; negate?: boolean } | undefined): AggregateLiteral {
    if (left?.negate) negated = !negated;
    const d = this.next();
    if (d.value !== '#count') this.fail(`unsupported aggregate ${d.value} (only #count is supported)`, d);
    this.expect('{');
    const elements: AggregateElement[] = [];
    while (!this.isPunct('}')) {
      const terms: Term[] = [this.parseTerm()];
      while (this.isPunct(',')) {
        this.next();
        terms.push(this.parseTerm());
      }
      const condition: ConditionLiteral[] = [];
      if (this.isPunct(':')) {
        this.next();
        if (!this.isPunct(';') && !this.isPunct('}')) {
          condition.push(this.parseConditionLiteral());
          while (this.isPunct(',')) {
            this.next();
            condition.push(this.parseConditionLiteral());
          }
        }
      }
      elements.push({ terms, condition });
      if (this.isPunct(';')) this.next();
      else if (!this.isPunct('}')) this.fail('expected ";" or "}" in aggregate');
    }
    this.expect('}');
    let lower = left?.lower;
    let upper = left?.upper;
    if (this.isCmp()) {
      const op = this.next().value as CmpOp;
      const b = this.rightBound(op, this.parseTerm());
      if (b.negate) {
        if (left) this.fail('"!=" cannot be combined with a left bound');
        negated = !negated;
      }
      lower = b.lower ?? lower;
      upper = b.upper ?? upper;
    }
    return { kind: 'aggregate', fn: 'count', negated, lower, upper, elements };
  }

  // ----------------------------------------------------------- terms

  private termToAtom(t: Term): Atom {
    if (t.kind === 'sym') return { name: t.name, args: [] };
    if (t.kind === 'fn' && t.name !== '') return { name: t.name, args: t.args };
    if (t.kind === 'neg') {
      const inner = this.termToAtom(t.term);
      return { name: `-${inner.name}`, args: inner.args };
    }
    return this.fail(`expected an atom, got ${JSON.stringify(t)}`, this.tokens[this.pos - 1]);
  }

  /** An argument that may be a pool: `a;b;c`. */
  private parsePoolArg(): Term {
    const alternatives = [this.parseTerm()];
    while (this.isPunct(';')) {
      this.next();
      alternatives.push(this.parseTerm());
    }
    return alternatives.length === 1 ? alternatives[0] : { kind: 'pool', terms: alternatives };
  }

  parseTerm(): Term {
    const from = this.parseAdd();
    if (this.isPunct('..')) {
      this.next();
      return { kind: 'range', from, to: this.parseAdd() };
    }
    return from;
  }

  private parseAdd(): Term {
    let left = this.parseMul();
    while (this.isPunct('+') || this.isPunct('-')) {
      const op = this.next().value as '+' | '-';
      left = { kind: 'binop', op, left, right: this.parseMul() };
    }
    return left;
  }

  private parseMul(): Term {
    let left = this.parsePow();
    while (this.isPunct('*') || this.isPunct('/') || this.isPunct('\\')) {
      const op = this.next().value as '*' | '/' | '\\';
      left = { kind: 'binop', op, left, right: this.parsePow() };
    }
    return left;
  }

  private parsePow(): Term {
    const base = this.parseUnary();
    if (this.isPunct('**')) {
      this.next();
      return { kind: 'binop', op: '**', left: base, right: this.parsePow() };
    }
    return base;
  }

  private parseUnary(): Term {
    if (this.isPunct('-')) {
      this.next();
      const t = this.parseUnary();
      if (t.kind === 'num') return { kind: 'num', value: -t.value };
      return { kind: 'neg', term: t };
    }
    if (this.isPunct('|')) {
      this.next();
      const t = this.parseTerm();
      this.expect('|');
      return { kind: 'abs', term: t };
    }
    return this.parsePrimary();
  }

  private parsePrimary(): Term {
    const t = this.next();
    switch (t.type) {
      case 'num':
        return { kind: 'num', value: Number(t.value) };
      case 'str':
        return { kind: 'str', value: t.value };
      case 'var':
        return { kind: 'var', name: t.value === '_' ? `_${++this.anon}` : t.value };
      case 'ident': {
        if (t.value === 'not') this.fail('unexpected "not"', t);
        if (this.isPunct('(')) {
          this.next();
          const args: Term[] = [];
          if (!this.isPunct(')')) {
            args.push(this.parsePoolArg());
            while (this.isPunct(',')) {
              this.next();
              args.push(this.parsePoolArg());
            }
          }
          this.expect(')');
          return { kind: 'fn', name: t.value, args };
        }
        return { kind: 'sym', name: t.value };
      }
      case 'punct':
        if (t.value === '(') {
          const first = this.parsePoolArg();
          if (this.isPunct(',')) {
            const args = [first];
            while (this.isPunct(',')) {
              this.next();
              if (this.isPunct(')')) break;
              args.push(this.parsePoolArg());
            }
            this.expect(')');
            return { kind: 'fn', name: '', args };
          }
          this.expect(')');
          return first;
        }
        break;
    }
    return this.fail(`unexpected "${t.value || 'end of input'}"`, t);
  }
}

/** Parse a Clingo-style program. Throws `ParseError` with line/column on bad input. */
export function parse(src: string): Program {
  return new Parser(tokenize(src), src).parseProgram();
}

/** Parse a single term, e.g. for `#const` overrides. */
export function parseTerm(src: string): Term {
  const tokens = tokenize(src);
  const p = new Parser(tokens, src);
  const t = p.parseTerm();
  if (tokens[tokens.length - 1].type !== 'eof' || (p as unknown as { pos: number }).pos !== tokens.length - 1) {
    throw new ParseError('unexpected trailing input', 1, 1);
  }
  return t;
}

export type { AtomLiteral };
