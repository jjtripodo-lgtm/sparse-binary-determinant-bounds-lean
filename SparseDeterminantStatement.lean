module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Relation

/-!
Solution-side copy of the definitions used by the Challenge statements.
The definitions are identical to those in `Challenge.lean`; Comparator checks
that they agree.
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

end SparseDeterminant
