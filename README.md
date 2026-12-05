# @quokkaquery/asp

> Built and maintained by [QuokkaQuery](https://quokkaquery.com). Source on [GitHub](https://github.com/Nodlume/asp).

**Strongly typed Answer Set Programming** in TypeScript. Declare typed predicates and logic variables directly in TypeScript, ground safe logic programs, and enumerate their stable models as typed tuples. No string parsing, no native code, no WebAssembly, and no runtime dependencies — runs anywhere JavaScript does: browsers, Node, workers, edge functions.

- **Compile-time type safety**: bidirectional term codecs (`t.int`, `t.str`, `t.bool`, `t.sym`, `t.tuple`, `t.fn`), arity- and sort-checked predicates, typed logic variables (`v`), integer-only arithmetic and ranges, same-sort comparisons, and typed `model.get(pred)` / `model.has(pred, ...args)` queries.
- **Expressive ASP fragment**: facts, bulk tuple `facts`, normal rules, integrity constraints (`forbid`), choice rules with bounds and conditions (`choice`, `given`), `#count` aggregates (`count`, `countElements`), default (`not`) and classical (`.neg`) negation, ranges `a..b`, pools `(a;b)`, compound terms, and `#show` projections.
- **Safe-rule grounder** with static safety checking and a guard against infinite programs.
- **CDCL + ASSAT solver**: CDCL SAT core over Clark's completion with lazy loop formulas, handling non-tight programs (reachability, Hamiltonian cycles, transitive closure over chosen edges). Enumerate one, N, or all models.
- **Clingo export**: `programToString` and `groundToString` render programs in standard Clingo `.lp` syntax for inspection or handing off to Clingo.

## When to use this (and when to use Clingo)

This is a **small, zero-dependency** solver (under 2,000 lines of TypeScript, no WebAssembly, no native binaries, nothing to download at runtime). It exists for embedding declarative search and rule logic directly in TypeScript applications:

- **End-to-end TypeScript types.** Pass application data straight into `facts(edge, pairs)` without string concatenation or escaping, catch predicate arity/sort mistakes with `tsc`, and read `model.get(queen)` back as `[number, number][]`.
- **Zero integration steps.** `npm install`, import, build rules, get typed models back. No native toolchain, WASM loader, worker setup, or `.wasm` bundler config.
- **Browser and edge runtimes.** Plain ES modules that run unchanged in browsers, web workers, Deno, Bun, and edge functions.
- **Embedded rule logic.** Configuration validation, scheduling and assignment with a few hundred variables, puzzle and game logic, dependency resolution, access-control evaluation, and test fixtures that enumerate valid combinations.

Reach for [Clingo](https://potassco.org/clingo/) (natively or via `clingo-wasm`) when you need:

- the full language: `#sum`, `#min`/`#max`, optimisation (`#minimize`), disjunctive heads, Python/Lua scripting, multi-shot solving;
- industrial scale: millions of ground rules or hard combinatorial instances where a native CDCL solver with clause deletion and preprocessing is one to two orders of magnitude faster.

Because `programToString(prog)` emits standard Clingo syntax, any program built here can be exported directly to Clingo if you outgrow the embedded solver.

## Install

```bash
npm install @quokkaquery/asp
```

## Quick start

N-Queens with typed predicates and tuple results:

```ts
import {
  answerSets, predicate, t, v, range,
  fact, choice, given, forbid, lt, eq, abs, sub,
} from '@quokkaquery/asp';

const n = 8;
const row   = predicate('row', t.int);
const col   = predicate('col', t.int);
const queen = predicate('queen', t.int, t.int);

const [R, C, R1, R2, C1, C2] = v.ints('R', 'C', 'R1', 'R2', 'C1', 'C2');

const result = answerSets({
  rules: [
    fact(row(range(1, n))),
    fact(col(range(1, n))),
    choice([given(queen(R, C), col(C))], { exact: 1 }).when(row(R)),
    forbid(queen(R1, C), queen(R2, C), lt(R1, R2)),
    forbid(queen(R1, C1), queen(R2, C2), lt(R1, R2), eq(abs(sub(R1, R2)), abs(sub(C1, C2)))),
  ],
  show: [queen],
}, { models: 0 });

console.log(result.models.length);        // 92
const board = result.models[0].get(queen); // [number, number][], e.g. [[1, 1], [2, 5], ...]
result.models[0].has(queen, 1, 1);        // boolean (compile-time checked)
```

Graph 3-colouring with finite symbolic sorts and bulk tuple facts:

```ts
import { answerSets, predicate, t, v, range, fact, facts, choice, given, forbid } from '@quokkaquery/asp';

const Color = t.sym('r', 'g', 'b');        // Codec<'r' | 'g' | 'b'>

const node  = predicate('node', t.int);
const color = predicate('color', Color);
const edge  = predicate('edge', t.int, t.int);
const col   = predicate('col', t.int, Color);

const [N, X, Y] = v.ints('N', 'X', 'Y');
const C = v(Color, 'C');                   // Var<'r' | 'g' | 'b'>

const res = answerSets({
  rules: [
    fact(node(range(1, 3))),
    fact(color(Color.pool())),             // expands to color(r;g;b).
    facts(edge, [[1, 2], [2, 3], [1, 3]]),
    choice([given(col(N, C), color(C))], { exact: 1 }).when(node(N)),
    forbid(edge(X, Y), col(X, C), col(Y, C)),
  ],
  show: [col],
}, { models: 0 });

res.models[0].get(col);                    // [number, 'r' | 'g' | 'b'][]
```

Strongly connected directed graphs with chosen edges and `#count` (a non-tight program requiring loop formulas):

```ts
import { answerSets, predicate, t, v, range, fact, choice, rule, forbid, neq, not, count } from '@quokkaquery/asp';

const node  = predicate('node', t.int);
const edge  = predicate('edge', t.int, t.int);
const reach = predicate('reach', t.int, t.int);
const [X, Y, Z] = v.ints('X', 'Y', 'Z');

const r = answerSets({
  rules: [
    fact(node(range(1, 3))),
    choice([edge(X, Y)]).when(node(X), node(Y), neq(X, Y)),
    rule(reach(X, Y), edge(X, Y)),
    rule(reach(X, Z), reach(X, Y), edge(Y, Z)),
    forbid(node(X), node(Y), neq(X, Y), not(reach(X, Y))),
    forbid(count([X, Y], edge(X, Y)).gt(3)),
  ],
  show: [edge],
}, { models: 0 });

r.models.map((m) => m.get(edge));
// [[[1,2],[2,3],[3,1]], [[1,3],[2,1],[3,2]]]
```

## Pipeline API

```ts
import { program, programToString, ground, groundToString, solve } from '@quokkaquery/asp';

const prog = program({ rules, show: [queen] });
console.log(programToString(prog));        // standard Clingo .lp text
const gp = ground(prog, { maxAtoms: 1e6 });
console.log(groundToString(gp));           // inspect ground rules
const res = solve(gp, {
  models: 0,
  onModel: (m) => m.has(queen, 1, 1),      // return false to stop early
});
```

`answerSets(input, options)` chains `program` → `ground` → `solve`. `input` may be a `Program`, a `{ rules, show? }` object, or a plain array of rules.

## Typed Building Blocks

| Construct | Builder API | Clingo equivalent |
|---|---|---|
| Codecs | `t.int`, `t.str`, `t.bool`, `t.sym('r','g','b')`, `t.tuple(...)`, `t.fn('f', ...)` | integers, strings, symbols, tuples, functions |
| Predicates | `const col = predicate('col', t.int, Color)` | `col/2` (plus `col.neg` for `-col/2`) |
| Variables | `const X = v.int('X')`, `const C = v(Color, 'C')`, wildcard `_` | `X`, `C`, `_` (isolated by object identity) |
| Ranges & pools | `range(1, n)`, `Color.pool()`, `pool(1, 2, 3)` | `1..n`, `(r;g;b)`, `(1;2;3)` |
| Arithmetic | `add`, `sub`, `mul`, `div`, `mod`, `pow`, `neg`, `abs` | `+`, `-`, `*`, `/`, `\`, `**`, `-x`, `\|x\|` |
| Comparisons | `eq`, `neq`, `lt`, `lte`, `gt`, `gte` | `=`, `!=`, `<`, `<=`, `>`, `>=` (same-sort enforced) |
| Default negation | `not(r(X))`, `not(count(...).eq(1))` | `not r(X)`, `not #count{...} = 1` |
| Facts & rules | `fact(p(1))`, `facts(edge, pairs)`, `rule(h, ...body)`, `forbid(...body)` | `p(1).`, `h :- body.`, `:- body.` |
| Choice rules | `choice([given(col(N, C), color(C))], { exact: 1 }).when(node(N))` | `1 { col(N,C) : color(C) } 1 :- node(N).` |
| Aggregates | `count([X], col(X, 'r')).gte(2)` | `#count{ X : col(X,r) } >= 2` |

Rules must be **safe**: every variable in a rule head, negated literal, comparison, or aggregate tuple must be bound by a positive body literal (or `eq(V, expr)` from bound variables). Unbound variables throw `GroundError` before grounding runs.

## How it works

1. **Grounding** runs bottom-up to a fixpoint over derivable atoms, expanding ranges and pools in heads and `=` assignments. Negative literals on underivable atoms are dropped as trivially true.
2. **Encoding** builds Clark's completion in CNF: each atom and rule body maps to a SAT variable, choice elements act as non-forcing supports, and `#count` / choice bounds use a unary counter network.
3. **Solving** runs a CDCL SAT solver over the completion and checks each candidate model for unfounded sets. Any unfounded set adds loop formulas for itself and its strongly connected components (the ASSAT approach) until the model is stable. Blocking clauses enumerate further models.

## License

MIT © [QuokkaQuery](https://quokkaquery.com)

---

Part of the open-source tooling behind [QuokkaQuery](https://quokkaquery.com).
