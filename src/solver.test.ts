import { describe, expect, it } from 'vitest';
import { CodecError, choice, fact, facts, forbid, ground, not, predicate, range, rule, solve, t, type Model, type ProgramInput } from './index.js';

const run = (input: ProgramInput, options: Parameters<typeof solve>[1] = {}) => solve(ground(input), options);
const symbolSets = (input: ProgramInput) =>
  run(input, { models: 0 })
    .models.map((m) => m.toString())
    .sort();

describe('solve', () => {
  it('finds both stable models of an even negative loop', () => {
    const p = predicate('p');
    const q = predicate('q');
    const res = run([rule(p(), not(q())), rule(q(), not(p()))], { models: 0 });

    expect(res.satisfiable).toBe(true);
    expect(res.exhausted).toBe(true);
    expect(res.models.map((m) => m.symbols).sort()).toEqual([['p'], ['q']]);
  });

  it('rejects self-supporting positive loops via loop formulas', () => {
    const a = predicate('a');
    const b = predicate('b');
    const res = run([choice([a()]), rule(b(), a()), rule(a(), b())], { models: 0 });

    // a is supported by the choice, so {} and {a, b} are stable; {b} alone is not.
    expect(res.models.map((m) => m.toString()).sort()).toEqual(['', 'a b']);

    const loop = run([rule(a(), b()), rule(b(), a()), rule(a(), not(predicate('c')()))], { models: 0 });
    expect(loop.models.map((m) => m.toString())).toEqual(['a b']);
  });

  it('reports unsatisfiable programs as exhausted with no models', () => {
    const a = predicate('a');
    const res = run([choice([a()]), forbid(a()), forbid(not(a()))]);

    expect(res.satisfiable).toBe(false);
    expect(res.exhausted).toBe(true);
    expect(res.models).toEqual([]);
  });

  it('returns a single, non-exhausted model by default and enumerates all with models: 0', () => {
    const a = predicate('a');
    const b = predicate('b');
    const program = [choice([a(), b()])];

    const first = run(program);
    expect(first.models).toHaveLength(1);
    expect(first.exhausted).toBe(false);

    const two = run(program, { models: 2 });
    expect(two.models).toHaveLength(2);
    expect(two.exhausted).toBe(false);

    const all = run(program, { models: 0 });
    expect(all.models).toHaveLength(4);
    expect(all.exhausted).toBe(true);

    expect(run(program, { models: -1 }).models).toHaveLength(4);
    expect(run(program, { models: 10 }).exhausted).toBe(true);
  });

  it('stops enumerating when onModel returns false and passes each model through', () => {
    const a = predicate('a');
    const b = predicate('b');
    const seen: Model[] = [];
    const res = run([choice([a(), b()])], {
      models: 0,
      onModel: (m) => {
        seen.push(m);
        return seen.length < 2;
      },
    });

    expect(seen).toHaveLength(2);
    expect(res.models).toEqual(seen);
    expect(res.exhausted).toBe(false);

    // Returning undefined keeps going.
    let calls = 0;
    const full = run([choice([a(), b()])], { models: 0, onModel: () => void calls++ });
    expect(calls).toBe(4);
    expect(full.exhausted).toBe(true);
  });

  it('applies choice bounds and #count constraints', () => {
    const p = predicate('p', t.int);
    const sets = symbolSets([choice([p(range(1, 3))], { exact: 2 })]);
    expect(sets).toEqual(['p(1) p(2)', 'p(1) p(3)', 'p(2) p(3)']);
  });

  it('decodes typed atoms with get (sorted) and checks membership with has', () => {
    const p = predicate('p', t.int);
    const q = predicate('q', t.int, t.sym('a', 'b'));
    const none = predicate('none', t.int);
    const [m] = run([facts(p(3), p(1), p(2)), fact(q(2, 'b')), fact(q(2, 'a'))]).models;

    expect(m.get(p)).toEqual([[1], [2], [3]]);
    expect(m.get(q)).toEqual([
      [2, 'a'],
      [2, 'b'],
    ]);
    expect(m.get(none)).toEqual([]);
    expect(m.has(p, 2)).toBe(true);
    expect(m.has(p, 4)).toBe(false);
    expect(m.has(q, 2, 'b')).toBe(true);
    expect(m.has(q, 2, 'a')).toBe(true);
  });

  it('throws CodecError from has when the argument count differs from the arity', () => {
    const pair = predicate('pair', t.int, t.int);
    const [m] = run([fact(pair(1, 2))]).models;
    const has = m.has as unknown as (pred: unknown, ...args: unknown[]) => boolean;

    expect(() => has(pair, 1)).toThrow(CodecError);
    expect(() => has(pair, 1)).toThrow(/expects 2 arguments, got 1/);
    expect(() => has(pair, 1, 2, 3)).toThrow(/got 3/);
  });

  it('handles zero-arity predicates in has', () => {
    const flag = predicate('flag');
    const other = predicate('other');
    const [m] = run([fact(flag())]).models;
    expect(m.has(flag)).toBe(true);
    expect(m.has(other)).toBe(false);
  });

  it('projects atoms/symbols through show while get, has, and all see hidden atoms', () => {
    const a = predicate('a');
    const b = predicate('b');
    const res = run({ rules: [choice([a()]), choice([b()])], show: [a] }, { models: 0 });

    // Models differing only in the hidden atom `b` are reported separately.
    expect(res.models).toHaveLength(4);
    expect(res.models.map((m) => m.toString()).sort()).toEqual(['', '', 'a', 'a']);

    const both = res.models.find((m) => m.has(a) && m.has(b));
    expect(both).toBeDefined();
    const model = both!;
    expect(model.symbols).toEqual(['a']);
    expect(model.atoms.map((x) => x.key)).toEqual(['a']);
    expect(model.all.map((x) => x.key)).toEqual(['a', 'b']);
    expect(model.get(b)).toEqual([[]]);
  });

  it('sorts symbols by key and joins them with single spaces', () => {
    const p = predicate('p', t.int);
    const [m] = run([facts(p(2), p(1))]).models;

    expect(m.symbols).toEqual(['p(1)', 'p(2)']);
    expect(m.toString()).toBe('p(1) p(2)');
  });

  it('exposes SAT stats, counting auxiliary variables and loop formulas', () => {
    const a = predicate('a');
    const b = predicate('b');
    const gp = ground([rule(a(), b()), rule(b(), a()), choice([a()])]);
    const res = solve(gp, { models: 0 });

    expect(res.stats.variables).toBeGreaterThanOrEqual(gp.atoms.length);
    expect(res.stats.conflicts).toBeGreaterThanOrEqual(0);
    expect(res.stats.decisions).toBeGreaterThanOrEqual(0);
    expect(res.stats.loopFormulas).toBeGreaterThanOrEqual(0);

    const loopy = solve(ground([rule(a(), b()), rule(b(), a()), choice([b()]), rule(a(), not(predicate('c')()))]), { models: 0 });
    expect(loopy.satisfiable).toBe(true);
  });
});
