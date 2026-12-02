# Green's Open Problem 24: gamma >= 1/12 (Palomar layout)

Lean 4 proof of the known lower bound `gamma ≥ 1/12` ([Aa19] J. Aaronson, Bull. LMS 51 (2019), eq. (1.2))
for Green's open problem 24 (affine translates of {0,1,3}), with the statement of
`Green24.variants.lower_HL` from google-deepmind/formal-conjectures
`FormalConjectures/GreensOpenProblems/24.lean`, verbatim. Formal proof of a known result, not a new result.

Idea: for `n = 12m`, `A = {0, ..., 12m-1}` contains the `12m²` translates `(x, x+d)`, `x < 6m`, `1 ≤ d ≤ 2m`;
with the trivial bound `M(n) ≤ n²` the limsup is at least `1/12`.

Lean v4.37.0-rc1, Mathlib `6ebcce37335bcb6bca64596e5d57bb3035648030`.

```
lake build
scripts/verify-comparator.sh
```

`Challenge.lean`: upstream definitions and statement (`sorry`). `Solution.lean`: the proof
(lemmas in `Green24LowerHL/`). Axioms: `propext`, `Classical.choice`, `Quot.sound`.

Palomar submissions go through <https://submit.palomar-registry.org/>.
