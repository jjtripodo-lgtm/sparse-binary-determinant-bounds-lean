# Projective-plane determinant bounds for sparse zero-one matrices

A Lean 4 formalization of sharp determinant bounds for `n x n` matrices with entries in `{0, 1}` and a bounded total number of ones, for densities 3 through 14. The case of density 3 is the sparse determinant conjecture of Bruhn and Rautenbach.

**Status (1 December 2026):** not yet registered with Palomar. The package builds from source and passes `lake comparator` locally; see "Verify" below.

## Result

How large can the determinant of an `n x n` zero-one matrix be if the matrix has at most `r n` ones in total? Nothing is assumed about individual rows or columns.

For an integer `r >= 3` put `v = r^2 - r + 1` and `D_r = r (r-1)^((v-1)/2)`. If a projective plane of order `r - 1` exists, its `v x v` point-line incidence matrix has `r` ones in every row and determinant `± D_r`; direct sums of such matrices have exactly `r n` ones and `|det| = D_r^(n/v)`.

`Challenge.lean` states seven theorems in the namespace `SparseDeterminant`, for real matrices each of whose entries is `0` or `1`. It imports only Mathlib.

| Theorem | Statement, for `3 <= r <= 14` and every `n` |
|---|---|
| `det_le_all_count` | `abs (det A) <= exp (n l_r + a_r (e - r n))`, where `e` is the number of ones, `l_r = log(D_r)/v`, and `a_r` is an explicit constant |
| `slope_pos` | `a_r > 0` (for every real `r > 2`) |
| `det_le_budget` | if `e <= r n` then `abs (det A) <= D_r^(n/v)` |
| `det_lt_budget_of_not_dvd` | the budget bound is strict when `v` does not divide `n` |
| `bruhn_rautenbach` | if `e <= 3 n` then `abs (det A) <= 24^(n/7)` |
| `det_eq_all_count_iff` | equality in the all-count bound holds exactly when `PlaneComponents` holds |
| `det_eq_budget_iff` | with `e <= r n`, equality in the budget bound holds exactly when `PlaneComponents` holds |

`PlaneComponents` says: every class of rows connected by sharing a column has exactly `v` rows, every row in it has `r` ones, and any two distinct rows in it share exactly one column. Such a class is the set of lines of a projective plane of order `r - 1`. The definition and the three auxiliary definitions it uses are written out in `Challenge.lean` with Mathlib only.

`Solution.lean` proves the seven statements from the development in `SparseComponent/` (98 modules).

## Verify

Requirements: elan. The toolchain is `leanprover/lean4:v4.35.0-rc2`; Mathlib is pinned in `lake-manifest.json`. Do not run `lake update`.

```sh
lake exe cache get
lake build
scripts/run_comparator.sh        # Linux; needs bubblewrap
```

`lake build` compiles everything; the only `sorry` warnings are the seven deliberate statement holes in `Challenge.lean`. `scripts/run_comparator.sh` runs the toolchain's `lake comparator` with the two bundled independent kernels. `comparator.json` compares the seven theorems and permits only `propext`, `Quot.sound` and `Classical.choice`.

On 1 December 2026 both commands passed on a clean Linux container: the Lean kernel, NanoDa and con-ron each accepted the Solution. That is a local run, not a registry verification.

## Relation to the problem and to the literature

**The question.** Bruhn and Rautenbach [BR18] proved that an `n x n` zero-one matrix with at most `2n` ones has determinant at most `6^(n/6)` in absolute value, and proposed that with at most `3n` ones the right bound is `24^(n/7)`, the rate of the Fano plane. Araujo, Balogh and Wang [ABW22] proved the bound `2^((e-n)/3)`, which gives `2^(2n/3)` for `e <= 3n`, and recorded the `24^(n/7)` statement as Conjecture 1 of their paper. Note `2^(2/3) ≈ 1.5874` and `24^(1/7) ≈ 1.5746`.

**What is proved.** `bruhn_rautenbach` is that conjecture, for every `n`. The other theorems are its analogue for `r = 4, ..., 14`, the stronger all-count inequality from which the budget bounds follow, strictness, and the equality cases.

**Prior work.**
- H. Bruhn and D. Rautenbach, *Maximal determinants of combinatorial matrices* [BR18]: the `2n` case and the conjecture.
- Y. Shitov, *On the determinant of a sparse 0-1 matrix*, Linear Algebra Appl. 554 (2018): the bound `3^((e-n)/4)`.
- I. Araujo, J. Balogh and Y. Wang [ABW22]: the bound `2^((e-n)/3)`; Conjecture 1.
- D. Scheinerman, *Maximal determinants of sparse zero-one matrices*, [arXiv:1902.09644](https://arxiv.org/abs/1902.09644): bounds `c_k^n` for at most `kn` ones.
- H. J. Ryser, *Maximal determinants in combinatorial investigations*, Canad. J. Math. 8 (1956): for a fixed order and a fixed number of ones, with symmetric designs as equality cases. At the plane parameters it gives `D_r`. The plane examples and their determinants are classical and are not claimed here.
- J. Tripodo, *Projective-plane determinant bounds for sparse binary matrices*, [hexagon:2610.00457](https://hexagonmath.org/2610.00457v1): the written source of the theorems formalized here (Theorem 1 and Corollary 2).

**Novelty.** We know of no proof of the `24^(n/7)` bound by other authors. A bounded literature search in November 2026 found the conjecture still listed as open. Novelty and priority have not been independently established.

**Gaps and limitations.**
- Densities 3 through 14 only. Nothing is proved for density 2 (treated in [BR18]), for density 15, or for all densities. A separate proof for density 16 is not part of this package.
- The existence and nonexistence of projective planes are not formalized. In particular the package does not prove that the bounds are attained; that is the classical determinant of a plane incidence matrix, and for `r = 7` and `r = 11` no plane exists.
- Equality is characterized by `PlaneComponents`. The rearrangement of such a matrix into block-diagonal form with plane incidence blocks, which the paper carries out, is not formalized.
- The Lean proof of the scalar edge inequality uses exact rational checks for degrees up to `3r` and an analytic bound for larger degrees. The paper proves the same inequality by a different finite certificate.
- Permitted axioms: `propext`, `Quot.sound`, `Classical.choice`.

**What is original and what is reused.** The proof and the formalization are original to this project. No earlier formalization of these statements is known to us.

[BR18] H. Bruhn and D. Rautenbach, *Maximal determinants of combinatorial matrices*, Linear Algebra Appl. 553 (2018), 37–57, [arXiv:1711.09935](https://arxiv.org/abs/1711.09935).

[ABW22] I. Araujo, J. Balogh and Y. Wang, *Maximum determinant and permanent of sparse 0-1 matrices*, Linear Algebra Appl. 645 (2022), 194–228, [doi:10.1016/j.laa.2022.03.020](https://doi.org/10.1016/j.laa.2022.03.020).

## Provenance

- Paper: J. Tripodo, *Projective-plane determinant bounds for sparse binary matrices*, [hexagon:2610.00457](https://hexagonmath.org/2610.00457v1); manuscript and scalar certificate in the paper repository [sparse-projective-plane-determinants](https://github.com/jjtripodo-lgtm/sparse-projective-plane-determinants).
- The 98 modules under `SparseComponent/` are a port of the Lean sources published with the paper (Lean 4.31.0-rc1, commit `4b6c73baa4fb6afdaac83d114cea82987a39c6ec` of the paper repository, directory `companion/SparseComponent`) to Lean 4.35.0-rc2 and the Lean module system. The port adds module headers and one compatibility option to every file and changes three proof scripts; no definition or theorem statement changes. See [PORT_NOTES.md](PORT_NOTES.md). `python3 scripts/check_port.py /path/to/paper-repository` checks this.
- The original sources were also rebuilt from source on their own pin on 1 December 2026.
- AI use: the proofs and this formalization were developed with AI assistance (ChatGPT/Codex and Claude), directed by John Tripodo. No independent human mathematical review has taken place. John Tripodo is the responsible maintainer for reported issues and corrections.

## Licence

MIT. See `LICENSE`.
