# disjoint-pair-residue-cover

Exact maximum coverage by residue classes chosen with quotas from any number of disjoint normalized overlap pairs, on a complete uniform period. Returns the optimum and a compact witness without enumerating that period. Dependency-free CommonJS, Node.js 18+.

```js
const {
  maxDisjointPairCoverage,
  expandDisjointPairWitness
} = require('disjoint-pair-residue-cover');

const pairs = [[4, 4], [6, 6], [10, 10], [14, 14]];
const quotas = [[1, 0], [1, 0], [1, 0], [1, 0]];

const result = maxDisjointPairCoverage(pairs, quotas);
console.log(result.covered, result.uncovered, result.period);
// 219n 201n 420n

const selectedPhases = expandDisjointPairWitness(pairs, quotas);
// Each entry is a pair of distinct-phase lists, one per indexed modulus.
```

## Model and API

Let `g` be the gcd of all moduli. In pair `i`, after division by `g`,
write the two moduli as `h[i]*A[i]` and `h[i]*B[i]`, where `A[i],B[i]`
are coprime. The normalized pair periods `h[i]*A[i]*B[i]` must be
pairwise coprime across the supplied pairs. The least common period
is `g` times their product. Coverage is uniform over every residue of
that period, not weighted and not truncated. Two indexed requests may
use the same modulus; their phase choices are independent.

Inputs are positive moduli and nonnegative quotas, as BigInts or safe
integers. Quotas above a modulus are clipped to its capacity. At-most
quotas give the same optimum as taking their effective distinct quota.
For exact quotas with repetition allowed, an optimum can be padded
with repeats; this library returns only the distinct choices. Exact
distinct quotas above capacity would instead be infeasible. Counts
and selected phase values are BigInts.

- `maxDisjointPairCoverage(pairs, quotas, { maxSteps })` returns
  `{g, period, covered, uncovered, steps, plan}`, plus search stats on
  the nonsaturated route. The plan is a compact constructive witness.
  Its internals describe placements, not extra opaque search results.
- `expandDisjointPairWitness(pairs, quotas, { maxSteps, maxPhases })`
  recomputes the canonical compact plan and returns lists of residue
  phases, bounded by output size and the same search guard.
- `maxSteps` defaults to 1,000,000 guarded search steps and
  `maxPhases` to 100,000 returned phases. A limit or an unsupported
  structure throws; no unproved lower bound is returned as optimal.
  The implementation accepts 1 to 14 pairs.

## How the algorithm works

CRT makes each outer class's uncovered cardinality a product of
independent pair residuals. Separate linearity lets each individual
phase family be filled into whole blocks plus at most one partial.
There are at most two partials per pair, so only finitely many outer
coincidence patterns need to be marked. For a given pattern, aggregate
full counts can be extremized again; any exceptional marked count is
uniquely a remainder modulo that pair's inner width.

Anonymous full outer covers can be made disjoint. Live classes then
only need to allocate the proper remaining fractions; their exact
cost is a subset-partition DP, with direct formulas when all fractions can be
separated, or exactly two must share one class. With two live groups the code uses a
meet-in-the-middle bounded comparison of integer-scaled products.
It never loops over the total number of outer classes or over the
moduli, except that optional explicit witness expansion visits chosen
phases. The marked enumeration can nevertheless grow very quickly
with the number of pairs; this is an exact parameterized method, not
a general closed form or a polynomial-time guarantee. Worst-case
anonymous DP is `O(k 3^k)` for `k` active fractional pairs;
the two-group case uses `O(k 2^ceil(k/2))` exact arithmetic and
comparisons. BigInt operation costs depend on input size.

Run `npm test` or `node --test`. The suite includes independent
natural-period subset enumeration, an unrestricted small occupancy
oracle, witness cardinality checks, limits, and a large BigInt case.
