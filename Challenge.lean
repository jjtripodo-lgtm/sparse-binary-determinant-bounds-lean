module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Relation

/-!
# Projective-plane determinant bounds for sparse zero-one matrices

How large can the determinant of an `n × n` matrix with entries in `{0, 1}` be
when the matrix has at most `r n` ones in total? No bound is placed on any
individual row or column.

For an integer `r ≥ 2` put `v = r² - r + 1` and `D_r = r (r-1)^((v-1)/2)`. If a
projective plane of order `r - 1` exists, its `v × v` point-line incidence
matrix has `r` ones in every row and determinant `± D_r`, and direct sums of
such matrices give `|det| = D_r^(n/v)` with exactly `r n` ones. The theorems
below say that for `3 ≤ r ≤ 14` nothing does better:

* `SparseDeterminant.det_le_all_count`: for every zero-one matrix with `e` ones,
  `|det A| ≤ exp (n ℓ_r + α_r (e - r n))`, where `ℓ_r = (log D_r) / v` and
  `α_r > 0` is the explicit constant `slope r` (positivity is `slope_pos`).
* `SparseDeterminant.det_le_budget`: if `e ≤ r n` then `|det A| ≤ D_r^(n/v)`.
* `SparseDeterminant.det_lt_budget_of_not_dvd`: the last bound is strict when
  `v` does not divide `n`.
* `SparseDeterminant.bruhn_rautenbach`: the case `r = 3`, `|det A| ≤ 24^(n/7)`
  for at most `3 n` ones. This is the conjecture of Bruhn and Rautenbach
  (Linear Algebra Appl. 553 (2018)), recorded as Conjecture 1 by Araujo, Balogh
  and Wang (Linear Algebra Appl. 645 (2022)).

Matrices are real with every entry literally `0` or `1`; `∑ i, ∑ j, A i j` is
the number of ones. All powers with real exponents are `Real.rpow`. The matrix
order `n` is arbitrary, including `n = 0`, where the determinant is `1`.

* `SparseDeterminant.det_eq_all_count_iff` and
  `SparseDeterminant.det_eq_budget_iff`: equality holds in either bound exactly
  when every class of rows connected by sharing a column has `v` rows, each
  with `r` ones, any two sharing exactly one column (`PlaneComponents`). Such
  a class is the set of lines of a projective plane of order `r - 1`.

Not stated in this file: the rearrangement of the equality cases into
block-diagonal form, the existence or nonexistence of projective planes of
any order, and anything for `r = 2` or `r ≥ 15`.

This file is the audited statement surface. Its deliberate proof holes are
matched by Comparator against the proofs in `Solution`. It is not a proof.
-/

@[expose] public section

open Finset Matrix

namespace SparseDeterminant

/-- The constant `γ_r = (v/t - log (R/t)) / v²` with `t = r - 1`, `R = r²` and
`v = R - t = r² - r + 1`. It is the leading coefficient of the quadratic that
agrees with `log` to first order at `t` and to zeroth order at `R`. For `r > 1`
the logarithm of the quotient is written as a difference of logarithms. -/
noncomputable def gamma (r : ℝ) : ℝ :=
  ((r ^ 2 - (r - 1)) / (r - 1) - (Real.log (r ^ 2) - Real.log (r - 1))) / (r ^ 2 - (r - 1)) ^ 2

/-- The constant `α_r = 1/r - 1/(2(r-1)) + (r - 1/2) γ_r`: the exponential price
of one additional one in the all-count bound. -/
noncomputable def slope (r : ℝ) : ℝ :=
  1 / r - 1 / (2 * (r - 1)) + (r - 1 / 2) * gamma r

/-- The exponential rate `ℓ_r = (log r + ((v-1)/2) log (r-1)) / v` with
`v = r² - r + 1`; that is, `ℓ_r = (log D_r) / v` for `D_r = r (r-1)^((v-1)/2)`. -/
noncomputable def rate (r : ℝ) : ℝ :=
  (Real.log r + (r ^ 2 - r) / 2 * Real.log (r - 1)) / (r ^ 2 - r + 1)

/-- The integer matrix with the same zero pattern as `A`: entry `0` where `A`
has `0`, and `1` elsewhere. For a zero-one matrix it is `A` itself, read over
the integers. -/
noncomputable def binaryLift {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℤ := by
  classical
  exact fun i j => if A i j = 0 then 0 else 1

/-- The entry `(i, j)` of `A Aᵀ`. For a zero-one matrix it is the number of
columns in which rows `i` and `j` both have a one. -/
def rowGram {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) : ℤ :=
  ∑ k, A i k * A j k

/-- The set of rows connected to row `i` by a chain of rows in which
consecutive rows have a nonzero row-Gram entry (for a zero-one matrix: share
a column). -/
noncomputable def overlapComponent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (i : Fin n) : Finset (Fin n) :=
  @Finset.filter (Fin n) (Relation.ReflTransGen (fun a b => rowGram A a b ≠ 0) i)
    (Classical.decPred _) Finset.univ

/-- Every connected class of rows has exactly `r² - r + 1` rows, every row in
it has `r` ones, and any two distinct rows in it share exactly one column.
This is the formal counterpart of the statement that the matrix is, up to
row and column permutations, a direct sum of point-line incidence matrices of
projective planes of order `r - 1`. The rearrangement into block-diagonal
form is not formalized. -/
def PlaneComponents {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (r : ℤ) : Prop :=
  ∀ i, let C := overlapComponent A i
    (C.card : ℤ) = r ^ 2 - r + 1 ∧
      ∀ j ∈ C, ∀ k ∈ C, rowGram A j k = if j = k then r else 1

/-- The constant `α_r` is positive for every real `r > 2`. Hence the all-count
bound below is increasing in the number of ones. -/
theorem slope_pos (r : ℝ) (hr : 2 < r) : 0 < slope r := by
  sorry

/-- **All-count bound.** For `3 ≤ r ≤ 14`, every `n × n` zero-one matrix `A`
with `e = ∑ i, ∑ j, A i j` ones satisfies
`|det A| ≤ exp (n ℓ_r + α_r (e - r n))`. No hypothesis is made on `e` or on any
row or column sum. -/
theorem det_le_all_count (r : ℕ) (hr3 : 3 ≤ r) (hr14 : r ≤ 14) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, A i j = 0 ∨ A i j = 1) :
    |A.det| ≤
      Real.exp ((n : ℝ) * rate r + slope r * ((∑ i, ∑ j, A i j) - (r : ℝ) * (n : ℝ))) := by
  sorry

/-- **Total-budget bound.** For `3 ≤ r ≤ 14`, an `n × n` zero-one matrix with
at most `r n` ones has `|det A| ≤ D_r^(n/v)`, where `v = r² - r + 1` and
`D_r = r (r-1)^((r² - r)/2)`. -/
theorem det_le_budget (r : ℕ) (hr3 : 3 ≤ r) (hr14 : r ≤ 14) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (he : (∑ i, ∑ j, A i j) ≤ (r : ℝ) * (n : ℝ)) :
    |A.det| ≤
      ((r : ℝ) * ((r : ℝ) - 1) ^ (((r : ℝ) ^ 2 - r) / 2)) ^ ((n : ℝ) / ((r : ℝ) ^ 2 - r + 1)) := by
  sorry

/-- **Strictness off the plane orders.** In the total-budget bound the
inequality is strict whenever `v = r² - r + 1` does not divide `n`. -/
theorem det_lt_budget_of_not_dvd (r : ℕ) (hr3 : 3 ≤ r) (hr14 : r ≤ 14) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (he : (∑ i, ∑ j, A i j) ≤ (r : ℝ) * (n : ℝ))
    (hn : ¬ ((r : ℤ) ^ 2 - r + 1) ∣ (n : ℤ)) :
    |A.det| <
      ((r : ℝ) * ((r : ℝ) - 1) ^ (((r : ℝ) ^ 2 - r) / 2)) ^ ((n : ℝ) / ((r : ℝ) ^ 2 - r + 1)) := by
  sorry

/-- **The Bruhn–Rautenbach conjecture.** An `n × n` zero-one matrix with at most
`3 n` ones has `|det A| ≤ 24^(n/7)`. The value `24` is the determinant of the
incidence matrix of the Fano plane, which has seven rows and three ones per
row. -/
theorem bruhn_rautenbach (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (he : (∑ i, ∑ j, A i j) ≤ 3 * (n : ℝ)) :
    |A.det| ≤ (24 : ℝ) ^ ((n : ℝ) / 7) := by
  sorry

/-- **Equality in the all-count bound.** Equality holds exactly when the rows
fall into classes that are projective planes of order `r - 1`, in the sense
of `PlaneComponents`. -/
theorem det_eq_all_count_iff (r : ℕ) (hr3 : 3 ≤ r) (hr14 : r ≤ 14) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, A i j = 0 ∨ A i j = 1) :
    |A.det| =
        Real.exp ((n : ℝ) * rate r + slope r * ((∑ i, ∑ j, A i j) - (r : ℝ) * (n : ℝ))) ↔
      PlaneComponents (binaryLift A) r := by
  sorry

/-- **Equality in the total-budget bound.** With at most `r n` ones,
`|det A| = D_r^(n/v)` exactly when the rows fall into classes that are
projective planes of order `r - 1`, in the sense of `PlaneComponents`. -/
theorem det_eq_budget_iff (r : ℕ) (hr3 : 3 ≤ r) (hr14 : r ≤ 14) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (he : (∑ i, ∑ j, A i j) ≤ (r : ℝ) * (n : ℝ)) :
    |A.det| =
        ((r : ℝ) * ((r : ℝ) - 1) ^ (((r : ℝ) ^ 2 - r) / 2)) ^ ((n : ℝ) / ((r : ℝ) ^ 2 - r + 1)) ↔
      PlaneComponents (binaryLift A) r := by
  sorry

end SparseDeterminant
