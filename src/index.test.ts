import { describe, expect, it, vi } from 'vitest';
import {
  GroundError,
  answerSets,
  choice,
  fact,
  forbid,
  ground,
  not,
  predicate,
  range,
  rule,
  solve,
  t,
  v,
  type AnswerSetOptions,
  type Model,
} from './index.js';

describe('answerSets', () => {
  const a = predicate('a');
  const b = predicate('b');
  const p = predicate('p', t.int);
  const q = predicate('q', t.int);
  const X = v.int('X');

  it('grounds and solves a deterministic program into a single model', () => {
    const res = answerSets([fact(p(range(1, 3))), rule(q(X), p(X))], { models: 0 });

    expect(res.satisfiable).toBe(true);
    expect(res.exhausted).toBe(true);
    expect(res.models).toHaveLength(1);
    expect(res.models[0]!.get(q)).toEqual([[1], [2], [3]]);
  });

  it('matches running ground then solve by hand', () => {
    const input = [choice([a(), b()]), forbid(a(), b())];
    const viaPipeline = answerSets(input, { models: 0 });
    const manual = solve(ground(input), { models: 0 });

    expect(viaPipeline.models.map((m) => m.symbols)).toEqual(manual.models.map((m) => m.symbols));
    expect(viaPipeline.exhausted).toBe(manual.exhausted);
  });

  it('returns only the first model by default and all of them with models: 0', () => {
    const input = [choice([a(), b()])];

    const first = answerSets(input);
    expect(first.models).toHaveLength(1);
    expect(first.exhausted).toBe(false);

    const all = answerSets(input, { models: 0 });
    expect(all.models.map((m) => m.symbols.join(' ')).sort()).toEqual(['', 'a', 'a b', 'b']);
    expect(all.exhausted).toBe(true);
  });

  it('honours a models limit', () => {
    const res = answerSets([choice([a(), b()])], { models: 2 });
    expect(res.models).toHaveLength(2);
  });

  it('forwards onModel to the solver and stops when it returns false', () => {
    const seen: Model[] = [];
    const onModel = vi.fn((m: Model) => {
      seen.push(m);
      return false;
    });

    const res = answerSets([choice([a(), b()])], { models: 0, onModel });

    expect(onModel).toHaveBeenCalledTimes(1);
    expect(seen).toHaveLength(1);
    expect(res.models).toHaveLength(1);
    expect(res.exhausted).toBe(false);
  });

  it('reports an unsatisfiable program with no models', () => {
    const res = answerSets([fact(a()), forbid(a())]);

    expect(res.satisfiable).toBe(false);
    expect(res.models).toEqual([]);
    expect(res.exhausted).toBe(true);
  });

  it('accepts a { rules, show } spec and restricts the shown symbols', () => {
    const res = answerSets({ rules: [fact(a()), fact(b())], show: [a] });
    expect(res.models[0]!.symbols).toEqual(['a']);
  });

  it('applies negation as failure through the full pipeline', () => {
    const res = answerSets([fact(a()), rule(b(), not(a()))]);
    expect(res.models[0]!.symbols).toEqual(['a']);
  });

  it('passes maxAtoms to the grounder, which rejects programs that exceed it', () => {
    const input = [fact(p(range(1, 20)))];

    expect(() => answerSets(input, { maxAtoms: 5 })).toThrow(GroundError);
    expect(answerSets(input, { maxAtoms: 100 }).satisfiable).toBe(true);
  });

  it('exposes AnswerSetOptions as the union of ground and solve options', () => {
    const opts: AnswerSetOptions = { maxAtoms: 10, models: 1, onModel: () => undefined };
    expect(answerSets([fact(a())], opts).models).toHaveLength(1);
  });
});
