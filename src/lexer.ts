export type TokenType = 'ident' | 'var' | 'num' | 'str' | 'punct' | 'directive' | 'eof';

export interface Token {
  type: TokenType;
  value: string;
  /** Character offset in the source. */
  pos: number;
  line: number;
  col: number;
}

export class ParseError extends Error {
  constructor(
    message: string,
    readonly line: number,
    readonly col: number,
  ) {
    super(`line ${line}:${col}: ${message}`);
  }
}

const PUNCTS = [':-', '..', '!=', '<=', '>=', '<>', '**', '.', ',', ';', ':', '(', ')', '{', '}', '=', '<', '>', '+', '-', '*', '/', '\\', '|'];

export function tokenize(src: string): Token[] {
  const out: Token[] = [];
  let i = 0;
  let line = 1;
  let lineStart = 0;
  const push = (type: TokenType, value: string, pos: number) => out.push({ type, value, pos, line, col: pos - lineStart + 1 });

  while (i < src.length) {
    const c = src[i];
    if (c === '\n') {
      line++;
      i++;
      lineStart = i;
      continue;
    }
    if (c === ' ' || c === '\t' || c === '\r') {
      i++;
      continue;
    }
    if (c === '%') {
      if (src[i + 1] === '*') {
        const end = src.indexOf('*%', i + 2);
        const stop = end < 0 ? src.length : end + 2;
        for (let k = i; k < stop; k++)
          if (src[k] === '\n') {
            line++;
            lineStart = k + 1;
          }
        i = stop;
      } else {
        while (i < src.length && src[i] !== '\n') i++;
      }
      continue;
    }
    if (c === '"') {
      const start = i;
      let j = i + 1;
      let value = '';
      while (j < src.length && src[j] !== '"') {
        if (src[j] === '\\' && j + 1 < src.length) {
          const n = src[j + 1];
          value += n === 'n' ? '\n' : n === 't' ? '\t' : n;
          j += 2;
        } else {
          value += src[j++];
        }
      }
      if (j >= src.length) throw new ParseError('unterminated string', line, start - lineStart + 1);
      push('str', value, start);
      i = j + 1;
      continue;
    }
    if (c >= '0' && c <= '9') {
      const m = /^\d+/.exec(src.slice(i))!;
      push('num', m[0], i);
      i += m[0].length;
      continue;
    }
    if (c === '#') {
      const m = /^#[a-z_]+/.exec(src.slice(i));
      if (!m) throw new ParseError('bad directive', line, i - lineStart + 1);
      push('directive', m[0], i);
      i += m[0].length;
      continue;
    }
    if (/[A-Za-z_]/.test(c)) {
      const m = /^[A-Za-z_][A-Za-z0-9_']*/.exec(src.slice(i))!;
      const word = m[0];
      const isVar = word === '_' || /^[A-Z_]/.test(word);
      push(isVar ? 'var' : 'ident', word, i);
      i += word.length;
      continue;
    }
    const p = PUNCTS.find((q) => src.startsWith(q, i));
    if (!p) throw new ParseError(`unexpected character "${c}"`, line, i - lineStart + 1);
    push('punct', p === '<>' ? '!=' : p, i);
    i += p.length;
  }
  push('eof', '', src.length);
  return out;
}
