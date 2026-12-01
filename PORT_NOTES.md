# Port of the Lean sources to Lean 4.35.0-rc2

The 98 proof modules under `SparseComponent/` are the version-1.0.0 sources (paper repository [sparse-projective-plane-determinants](https://github.com/jjtripodo-lgtm/sparse-projective-plane-determinants), commit `4b6c73baa4fb6afdaac83d114cea82987a39c6ec`, directory `companion/SparseComponent/`, Lean 4.31.0-rc1, Mathlib `0ed37c9258f123a2c76a2175596f75c2bd50f941`) ported to Lean 4.35.0-rc2 with Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`.

## What changed in every file

1. A `module` header was added.
2. Each `import` became `public import`.
3. `@[expose] public section` and `set_option backward.isDefEq.respectTransparency false` were inserted after the imports. The option restores the unifier behaviour the proofs were written against. Mathlib itself uses the same option in several thousand places at this revision. It affects elaboration only; the kernel checks the resulting terms as usual.

No definition or theorem statement was changed.

## The three proof-script edits

| File | Change | Reason |
|---|---|---|
| `SparseComponent/MatchingBlocks.lean` | Added `public import Mathlib.Algebra.Order.BigOperators.Ring.Finset` | `Finset.abs_prod` is no longer imported transitively |
| `SparseComponent/TotalOnes/FanoEquality.lean` | `hg j k` became `by convert hg j k` | Two propositionally equal `DecidableEq` instances no longer unify automatically |
| `SparseComponent/TotalOnes/FanoEquality.lean` | Final `exact_mod_cast he` became a `have` with the instance written out, followed by `convert` | Same reason |

`python3 scripts/check_port.py /path/to/paper-repository` re-derives the port from that commit and checks that this repository matches it exactly, with these three edits and no others.

## New files

`Challenge.lean`, `SparseDeterminantStatement.lean` and `Solution.lean` are new. `Solution.lean` derives the seven Challenge statements from `determinant_real_total_family`, `literal_real_total_family`, `literal_total_family_strict_of_order_not_dvd`, `slope_pos`, `determinant_real_total_family_equality_iff` and `literal_real_total_family_equality_iff` in `SparseComponent.TotalFamily`. The three constants of the Challenge are identified with those of the development by unfolding; the four definitions used in the equality statements unfold to the development's `binaryLift`, `gram`, `component` and `PlaneRows`.
