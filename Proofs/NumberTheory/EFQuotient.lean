import Proofs.NumberTheory.SubspaceTheorem
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Order.Hom.Lattice
import Proofs.NumberTheory.EFFiltrations
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Proofs.NumberTheory.EFAuxiliary
import Mathlib.Data.Nat.Choose.Central

/-!
Adapted for Lean 4.36 from rwst/Subspace-Theorems at commit
30cdebcd87e4d990b3f08e1b3828b3bda7883c06. See Subspace-LICENSE.txt.
The original copyright and authorship are recorded at each source
boundary. The port reuses the local qualitative development, groups
imports and encloses the source files in individual Lean sections.
-/

-- Upstream file ArithmeticHeights/Submodular.lean
section IntervalSource28
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






-- Used only inside proofs: the finiteness of a pointwise product's multiplicative support and the
-- restriction of a supremum to the nonzero coordinates.



/-!
# Submodularity of the height of a subspace

The height of a subspace is submodular on the subspace lattice:
`h_Ar(V + W) + h_Ar(V ∩ W) ≤ h_Ar(V) + h_Ar(W)`. Bombieri–Gubler state this as Theorem 2.8.13
without proof and make no use of it; Schmidt's Lemma 8A and Struppeck–Vaaler prove it
independently. It is nonetheless the structural theorem about subspace heights, and the two
product bounds `H(V ∩ W) ≤ H(V) · H(W)` and `H(V + W) ≤ H(V) · H(W)` are all that replaces the
monotonicity a height on a lattice does *not* have.

**The milestone is proved.** `Submodule.arakelovMulHeight_sup_mul_arakelovMulHeight_inf_le` is the
inequality itself, with the two product bounds `Submodule.arakelovMulHeight_inf_le_mul` and
`Submodule.arakelovMulHeight_sup_le_mul` and the logarithmic form
`Submodule.arakelovLogHeight_sup_add_arakelovLogHeight_inf_le` beside it. Four things go into it.

**The normalization is part of the statement.** The inequality is about the *Arakelov* height, the
ℓ² norm at the archimedean places, and it is **false** for `Submodule.mulHeight`, the sup-norm
height that Mathlib's `Height.mulHeight` and the rest of this library default to. The lines
`ℚ · (1, 1, 1)` and `ℚ · (1, -1, 0)` in `ℚ³` have sup-norm height `1` each, meet in `0`, and span
a plane of sup-norm height `2`; so `H(V + W) · H(V ∩ W) = 2 > 1 = H(V) · H(W)`, which refutes the
submodularity and the product bound for the sum at once, and — transported through the duality
theorem of Layer 3.5 — the product bound for the intersection as well. All of this is
machine-checked among the worked examples. In the ℓ² normalization the same pair gives an
*equality*: the two rows are orthogonal, and `6 = 3 · 2`.

**The archimedean half is proved here,** as `Matrix.det_mul_transpose_self_fromRows_mul_le` over an
ordered field and `Matrix.det_mul_conjTranspose_self_fromRows_mul_le` over `ℝ` or `ℂ`. Cut the
rows of a matrix into three blocks `A`, `B`, `C`: then

`det (M Mᵀ) · det (A Aᵀ) ≤ det ((A;B) (A;B)ᵀ) · det ((A;C) (A;C)ᵀ)`,

which is **Koteljanskii's inequality** for the Gram matrix — the submodular generalization of the
Fischer inequality of Layer 3.4, which is the case of an empty first block. Through Cauchy–Binet
this says that the archimedean local factor `∑ₛ v(pₛ)²` of the tuple of Plücker coordinates is
submodular, which is `NumberField.InfinitePlace.sum_sq_plucker_append_mul_le`.

**The finite half is proved in `ArithmeticHeights/Nonarchimedean.lean`,** as
`NumberField.FinitePlace.iSup_plucker_append_mul_le`: the same inequality for the Gauss norms
`‖p(·)‖ᵥ = maxₛ |det(·)ₛ|ᵥ`. Its proof has nothing in common with the archimedean one — there is no
orthogonal projection at a finite place — and instead normalizes `A` to an integral basis of its
saturated lattice `span A ∩ Oᵥⁿ`, after which `‖p(A)‖ᵥ = 1` and the inequality collapses to
submultiplicativity applied twice. `ArithmeticHeights/Laplace.lean` reaches that
submultiplicativity a second way, through the Grassmann–Plücker comultiplication
`p(B;C) = ∑ ± p(B) ⊗ p(C)` and the ultrametric inequality.

**The reduction is proved:** `Submodule.exists_append_span_eq` produces one triple of families
`u`, `b`, `c` whose four appendings span `V ⊓ W`, `V`, `W` and `V ⊔ W`, so that the four heights of
the milestone are the heights of four Plücker vectors built from the *same* three families — the
only way a place-by-place comparison of them can get started. The comparison itself is
`NumberField.arakelovMulHeight_mul_le_of_forall_le`, which turns a bound at every place into a
bound on the heights.

## Main results

* `Matrix.det_mul_transpose_self_fromRows_mul_le`: **Koteljanskii's inequality** for Gram
  determinants over an ordered field, and
  `Matrix.det_mul_conjTranspose_self_fromRows_mul_le` over `ℝ` or `ℂ`, which is the form an
  infinite place of a number field needs.
* `Matrix.det_mul_conjTranspose_self_fromRows_le`: the **Hermitian generalized Hadamard
  inequality**, the companion of Layer 3.4's `Matrix.det_mul_transpose_self_fromRows_le` at a
  complex place. It is proved here because Layer 3.6 is what first needs it.
* `NumberField.InfinitePlace.sum_sq_plucker_append_mul_le`: the archimedean local factor of the
  height of a subspace is submodular, in the Plücker coordinates of three appended families.
* `Submodule.exists_append_span_eq`: **adapted families** for a pair of subspaces, the reduction
  of the milestone to a statement about four Plücker vectors of one triple of families. With it,
  `Submodule.span_range_append` and `LinearIndependent.append`, which are about `Fin.append` and
  hold over any ring.
* `Submodule.arakelovMulHeight_sup_mul_arakelovMulHeight_inf_le`: **the milestone**, with
  `Submodule.arakelovMulHeight_inf_le_mul`, `Submodule.arakelovMulHeight_sup_le_mul` and
  `Submodule.arakelovLogHeight_sup_add_arakelovLogHeight_inf_le`.
* `NumberField.arakelovMulHeight_mul_le_of_forall_le`: a comparison of local factors at every
  place, archimedean and finite, is a comparison of Arakelov heights. The four tuples may be
  indexed by four different types, which is what the milestone needs.

## Implementation notes

Koteljanskii's inequality is usually derived from Fischer's by way of the Schur complement and the
monotonicity of the determinant on the positive semidefinite order — neither of which is in
Mathlib, as Layer 3.4 already recorded. The route here is the geometric one: project the second
and third blocks orthogonally to the first, which is a row operation of determinant `1`, so it
changes no Gram determinant, and makes the Gram matrix block diagonal. The Gram determinant of the
first block then factors out of all four terms and the inequality is Fischer's for the two
projected blocks. This is the argument `Matrix.det_mul_transpose_self_fromRows_le` already runs
for two blocks, so the file's private splitting lemma is shared with it in spirit and proved once
for an arbitrary second row index, since the second block here is itself a stack.

The Hermitian half is a parallel development rather than a specialization: `ℂ` is not an ordered
field, and `Matrix.det_mul_transpose_self_eq_sum_sq` becomes
`Matrix.det_mul_conjTranspose_self_eq_sum`, a sum of `p * star p`. The order comes from
`open scoped ComplexOrder`, whose `RCLike.toIsStrictOrderedRing` makes every step of the ordered
proof available verbatim; the four Gram determinants in the statement are real and nonnegative,
so the inequality in `K` says exactly what the inequality in `ℝ` would.

`Fin.append` rather than `Matrix.fromRows` is what the Plücker coordinates need, since
`exteriorPower.plucker` indexes a family by `Fin k`; the two are the same stack up to
`finSumFinEquiv`, which the Gram determinant does not see, and the conversion is the only index
bookkeeping in the file.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Theorem 2.8.13, and Remark 2.8.9 for the Fischer inequality it generalizes. W. M. Schmidt,
*Diophantine Approximation*, LNM 785, Ch. I, Lemma 8A. T. Struppeck and J. D. Vaaler,
"Inequalities for heights of algebraic subspaces and the Thue–Siegel principle", in *Analytic
Number Theory* (Allerton Park, 1989), Birkhäuser (1990). D. M. Koteljanskii, "A property of
sign-symmetric matrices", *Uspekhi Mat. Nauk* **8** (1953), 163–167, for the determinant
inequality.

This is Layer 3.6 of the `ArithmeticHeights` roadmap, the submodularity that Layer 3.5's duality
and Layer 3.4's Fischer inequality make possible; its finite-place half is
`ArithmeticHeights/Nonarchimedean.lean` and the second route to that half is
`ArithmeticHeights/Laplace.lean`.
-/



namespace Matrix

open Module exteriorPower

/-!
### Splitting off a block of rows
-/

section Gram

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {p : ℕ}

omit [Fintype ι] in
private theorem fromRows_sub {m₁ m₂ : Type*} (A₁ B₁ : Matrix m₁ ι R) (A₂ B₂ : Matrix m₂ ι R) :
    fromRows A₁ A₂ - fromRows B₁ B₂ = fromRows (A₁ - B₁) (A₂ - B₂) := by
  ext (i | i) j <;> simp

/-- **Splitting off a block of rows orthogonal to the rest.** If `D'` differs from `D` by a
multiple of `A` and is orthogonal to `A`, the Gram determinant of `A` stacked on `D` factors: the
passage from `D` to `D'` is a row operation of determinant `1`, and the Gram matrix of `A` stacked
on `D'` is block diagonal. -/
private theorem det_gram_fromRows_eq {A : Matrix (Fin p) ι R} {ρ : Type*} [Fintype ρ]
    [DecidableEq ρ] {D D' : Matrix ρ ι R} {X : Matrix ρ (Fin p) R} (hD' : D' = D - X * A)
    (hD'A : D' * Aᵀ = 0) :
    ((fromRows A D) * (fromRows A D)ᵀ).det = (A * Aᵀ).det * (D' * D'ᵀ).det := by
  have hAD' : A * D'ᵀ = 0 := by
    have h := congrArg Matrix.transpose hD'A
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h
  have hUdet : (fromBlocks (1 : Matrix (Fin p) (Fin p) R) 0 (-X) 1).det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂]
    simp
  have hUM : (fromBlocks (1 : Matrix (Fin p) (Fin p) R) 0 (-X) 1) * fromRows A D
      = fromRows A D' := by
    rw [Matrix.fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero,
      Matrix.one_mul, Matrix.neg_mul, hD']
    congr 1
    abel
  have key : ((fromRows A D') * (fromRows A D')ᵀ).det = (A * Aᵀ).det * (D' * D'ᵀ).det := by
    rw [Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols, hAD',
      Matrix.det_fromBlocks_zero₁₂]
  rw [← key, ← hUM, Matrix.transpose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (fromRows A D) _, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    hUdet, one_mul, mul_one]

end Gram

/-!
### Koteljanskii's inequality
-/

section Nonneg

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- `Matrix.det_mul_transpose_self_nonneg` for an arbitrary finite row index: the Gram determinant
of a matrix over an ordered field is nonnegative. Reindexing the rows by an equivalence conjugates
the Gram matrix, so its determinant does not change. -/
private theorem det_mul_transpose_self_nonneg' {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (M : Matrix ρ ι K) : 0 ≤ (M * Mᵀ).det := by
  classical
  let e : ρ ≃ Fin (Fintype.card ρ) := Fintype.equivFin ρ
  have hre : ((M.submatrix e.symm id) * (M.submatrix e.symm id)ᵀ)
      = (M * Mᵀ).submatrix e.symm e.symm := by
    ext i j
    simp [Matrix.mul_apply]
  have h := det_mul_transpose_self_nonneg (M.submatrix e.symm id)
  rwa [hre, Matrix.det_submatrix_equiv_self] at h

end Nonneg

section Koteljanskii

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {ι : Type*} [Fintype ι] [LinearOrder ι] {p q r : ℕ}

/-- **Koteljanskii's inequality for Gram determinants** — the archimedean local form of the
submodularity of the height of a subspace. Cut the rows of a matrix into three blocks: the Gram
determinant of all three blocks, times the Gram determinant of the first, is at most the product
of the Gram determinants of the first block taken with each of the other two.

With an empty first block this is the generalized Hadamard inequality
`Matrix.det_mul_transpose_self_fromRows_le`, which is what the proof reduces it to, after
projecting the second and third blocks orthogonally to the first. -/
theorem det_mul_transpose_self_fromRows_mul_le (A : Matrix (Fin p) ι K) (B : Matrix (Fin q) ι K)
    (C : Matrix (Fin r) ι K) :
    ((fromRows A (fromRows B C)) * (fromRows A (fromRows B C))ᵀ).det * (A * Aᵀ).det ≤
      ((fromRows A B) * (fromRows A B)ᵀ).det * ((fromRows A C) * (fromRows A C)ᵀ).det := by
  rcases eq_or_ne (A * Aᵀ).det 0 with hA | hA
  · rw [hA, mul_zero]
    exact mul_nonneg (det_mul_transpose_self_nonneg' _) (det_mul_transpose_self_nonneg' _)
  have hAu : IsUnit (A * Aᵀ).det := isUnit_iff_ne_zero.2 hA
  -- The orthogonal projections of the second and third blocks onto the row space of the first.
  have hproj : ∀ {s : ℕ} (D : Matrix (Fin s) ι K),
      (D - D * Aᵀ * (A * Aᵀ)⁻¹ * A) * Aᵀ = 0 := fun D ↦ by
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAu,
      Matrix.mul_one, sub_self]
  have hsub : fromRows (B - B * Aᵀ * (A * Aᵀ)⁻¹ * A) (C - C * Aᵀ * (A * Aᵀ)⁻¹ * A)
      = fromRows B C - fromRows (B * Aᵀ * (A * Aᵀ)⁻¹) (C * Aᵀ * (A * Aᵀ)⁻¹) * A := by
    rw [Matrix.fromRows_mul, fromRows_sub]
  have hperp : (fromRows (B - B * Aᵀ * (A * Aᵀ)⁻¹ * A) (C - C * Aᵀ * (A * Aᵀ)⁻¹ * A)) * Aᵀ = 0 := by
    rw [Matrix.fromRows_mul, hproj B, hproj C, Matrix.fromRows_zero]
  have h1 := det_gram_fromRows_eq (A := A) (D := B) rfl (hproj B)
  have h2 := det_gram_fromRows_eq (A := A) (D := C) rfl (hproj C)
  have h3 := det_gram_fromRows_eq (A := A) (D := fromRows B C) hsub hperp
  have h4 := det_mul_transpose_self_fromRows_le (B - B * Aᵀ * (A * Aᵀ)⁻¹ * A)
    (C - C * Aᵀ * (A * Aᵀ)⁻¹ * A)
  have hnn : 0 ≤ (A * Aᵀ).det * (A * Aᵀ).det := mul_self_nonneg _
  rw [h1, h2, h3]
  calc (A * Aᵀ).det *
        ((fromRows (B - B * Aᵀ * (A * Aᵀ)⁻¹ * A) (C - C * Aᵀ * (A * Aᵀ)⁻¹ * A)) *
          (fromRows (B - B * Aᵀ * (A * Aᵀ)⁻¹ * A) (C - C * Aᵀ * (A * Aᵀ)⁻¹ * A))ᵀ).det *
          (A * Aᵀ).det
      = (A * Aᵀ).det * (A * Aᵀ).det *
          ((fromRows (B - B * Aᵀ * (A * Aᵀ)⁻¹ * A) (C - C * Aᵀ * (A * Aᵀ)⁻¹ * A)) *
            (fromRows (B - B * Aᵀ * (A * Aᵀ)⁻¹ * A) (C - C * Aᵀ * (A * Aᵀ)⁻¹ * A))ᵀ).det := by
        ring
    _ ≤ (A * Aᵀ).det * (A * Aᵀ).det *
          (((B - B * Aᵀ * (A * Aᵀ)⁻¹ * A) * (B - B * Aᵀ * (A * Aᵀ)⁻¹ * A)ᵀ).det *
            ((C - C * Aᵀ * (A * Aᵀ)⁻¹ * A) * (C - C * Aᵀ * (A * Aᵀ)⁻¹ * A)ᵀ).det) :=
        mul_le_mul_of_nonneg_left h4 hnn
    _ = (A * Aᵀ).det * ((B - B * Aᵀ * (A * Aᵀ)⁻¹ * A) * (B - B * Aᵀ * (A * Aᵀ)⁻¹ * A)ᵀ).det *
          ((A * Aᵀ).det * ((C - C * Aᵀ * (A * Aᵀ)⁻¹ * A) *
            (C - C * Aᵀ * (A * Aᵀ)⁻¹ * A)ᵀ).det) := by ring

end Koteljanskii

/-!
### The Hermitian companion, for a complex place
-/

section Hermitian

open scoped ComplexOrder

variable {R : Type*} [CommRing R] [StarRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {p : ℕ}

omit [LinearOrder ι] in
/-- The Hermitian form of the splitting lemma above. -/
private theorem det_gram_conjTranspose_fromRows_eq {A : Matrix (Fin p) ι R} {ρ : Type*}
    [Fintype ρ] [DecidableEq ρ] {D D' : Matrix ρ ι R} {X : Matrix ρ (Fin p) R}
    (hD' : D' = D - X * A) (hD'A : D' * Aᴴ = 0) :
    ((fromRows A D) * (fromRows A D)ᴴ).det = (A * Aᴴ).det * (D' * D'ᴴ).det := by
  have hAD' : A * D'ᴴ = 0 := by
    have h := congrArg Matrix.conjTranspose hD'A
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] at h
  have hUdet : (fromBlocks (1 : Matrix (Fin p) (Fin p) R) 0 (-X) 1).det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂]
    simp
  have hUM : (fromBlocks (1 : Matrix (Fin p) (Fin p) R) 0 (-X) 1) * fromRows A D
      = fromRows A D' := by
    rw [Matrix.fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero,
      Matrix.one_mul, Matrix.neg_mul, hD']
    congr 1
    abel
  have key : ((fromRows A D') * (fromRows A D')ᴴ).det = (A * Aᴴ).det * (D' * D'ᴴ).det := by
    rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromRows_mul_fromCols,
      hAD', Matrix.det_fromBlocks_zero₁₂]
  rw [← key, ← hUM, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (fromRows A D) _, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_conjTranspose, hUdet, one_mul, star_one, mul_one]

variable {K : Type*} [RCLike K] {q r : ℕ}

/-- The Gram determinant of a matrix over `ℝ` or `ℂ`, paired against its conjugate transpose, is
nonnegative — for an arbitrary finite row index, since the blocks below are stacked. -/
private theorem det_mul_conjTranspose_self_nonneg' {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (M : Matrix ρ ι K) : 0 ≤ (M * Mᴴ).det := by
  classical
  let e : ρ ≃ Fin (Fintype.card ρ) := Fintype.equivFin ρ
  have hre : ((M.submatrix e.symm id) * (M.submatrix e.symm id)ᴴ)
      = (M * Mᴴ).submatrix e.symm e.symm := by
    ext i j
    simp [Matrix.mul_apply]
  have h : 0 ≤ ((M.submatrix e.symm id) * (M.submatrix e.symm id)ᴴ).det := by
    rw [det_mul_conjTranspose_self_eq_sum]
    exact Finset.sum_nonneg fun s _ ↦ mul_star_self_nonneg _
  rwa [hre, Matrix.det_submatrix_equiv_self] at h

/-- **Deleting columns does not increase the Gram determinant**, at a complex place: the Hermitian
form of `Matrix.det_mul_transpose_self_submatrix_le`. -/
private theorem det_mul_conjTranspose_self_submatrix_le {κ : Type*} [Fintype κ] [LinearOrder κ]
    (B : Matrix (Fin q) κ K) (f : ι ↪o κ) :
    ((B.submatrix id f) * (B.submatrix id f)ᴴ).det ≤ (B * Bᴴ).det := by
  classical
  rw [det_mul_conjTranspose_self_eq_sum, det_mul_conjTranspose_self_eq_sum]
  set F : Set.powersetCard ι q → Set.powersetCard κ q := fun s ↦
    ⟨(s : Finset ι).map f.toEmbedding, Set.powersetCard.mem_iff.2 (by
      simp [Set.powersetCard.card_eq s])⟩ with hFdef
  have hF : Function.Injective F := fun s t h ↦
    Subtype.ext (Finset.map_injective _ (congrArg Subtype.val h))
  calc ∑ s : Set.powersetCard ι q, plucker q (B.submatrix id f).row s *
        star (plucker q (B.submatrix id f).row s)
      = ∑ s : Set.powersetCard ι q, plucker q B.row (F s) * star (plucker q B.row (F s)) :=
        Finset.sum_congr rfl fun s _ ↦ by rw [plucker_row_submatrix]
    _ = ∑ t ∈ Finset.image F Finset.univ, plucker q B.row t * star (plucker q B.row t) :=
        (Finset.sum_image (f := fun t ↦ plucker q B.row t * star (plucker q B.row t))
          fun x _ y _ h ↦ hF h).symm
    _ ≤ ∑ t : Set.powersetCard κ q, plucker q B.row t * star (plucker q B.row t) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ mul_star_self_nonneg _

/-- Adding a Gram matrix to a Gram matrix does not decrease the determinant, at a complex place:
the Hermitian form of `Matrix.det_mul_transpose_self_le_det_add`. -/
private theorem det_mul_conjTranspose_self_le_det_add (V W : Matrix (Fin q) ι K) :
    (V * Vᴴ).det ≤ (V * Vᴴ + W * Wᴴ).det := by
  set B : Matrix (Fin q) (ι ⊕ₗ ι) K := Matrix.of fun i j ↦ Sum.elim (V i) (W i) (ofLex j) with hB
  have h1 : B.submatrix id (OrderEmbedding.ofStrictMono (⇑toLex ∘ Sum.inl)
      Sum.Lex.inl_strictMono) = V := rfl
  have h2 : B * Bᴴ = V * Vᴴ + W * Wᴴ := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
      show (∑ c : ι ⊕ₗ ι, B i c * Bᴴ c j) = ∑ c : ι ⊕ ι, B i (toLex c) * Bᴴ (toLex c) j from
        Fintype.sum_equiv (toLex (α := ι ⊕ ι)) _ _ fun c ↦ rfl, Fintype.sum_sum_type]
    rfl
  have h := det_mul_conjTranspose_self_submatrix_le B
    (OrderEmbedding.ofStrictMono (⇑toLex ∘ Sum.inl) Sum.Lex.inl_strictMono)
  rwa [h1, h2] at h

/-- **The generalized Hadamard inequality at a complex place**: the Hermitian form of
`Matrix.det_mul_transpose_self_fromRows_le`. -/
theorem det_mul_conjTranspose_self_fromRows_le (A : Matrix (Fin p) ι K)
    (B : Matrix (Fin q) ι K) :
    ((fromRows A B) * (fromRows A B)ᴴ).det ≤ (A * Aᴴ).det * (B * Bᴴ).det := by
  rcases eq_or_ne (A * Aᴴ).det 0 with hA | hA
  · rw [hA, zero_mul]
    refine le_of_eq ?_
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hA
    have hx : (c ᵥ* A) ᵥ* Aᴴ = 0 := by rw [Matrix.vecMul_vecMul]; exact hc
    have h2 : (c ᵥ* A) ⬝ᵥ star (c ᵥ* A) = 0 := by
      rw [Matrix.star_vecMul, Matrix.dotProduct_mulVec, hx, zero_dotProduct]
    have hcA : c ᵥ* A = 0 := dotProduct_self_star_eq_zero.1 h2
    refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨Sum.elim c 0, ?_, ?_⟩
    · exact fun h ↦ hc0 (funext fun i ↦ congrFun h (Sum.inl i))
    · rw [← Matrix.vecMul_vecMul, Matrix.vecMul_fromRows]
      simp [hcA]
  · have hAu : IsUnit (A * Aᴴ).det := isUnit_iff_ne_zero.2 hA
    have hXA : B * Aᴴ * (A * Aᴴ)⁻¹ * (A * Aᴴ) = B * Aᴴ := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAu, Matrix.mul_one]
    have hB'A : (B - B * Aᴴ * (A * Aᴴ)⁻¹ * A) * Aᴴ = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_assoc, hXA, sub_self]
    have hsplit : B * Bᴴ = (B - B * Aᴴ * (A * Aᴴ)⁻¹ * A) * (B - B * Aᴴ * (A * Aᴴ)⁻¹ * A)ᴴ +
        (B * Aᴴ * (A * Aᴴ)⁻¹ * A) * (B * Aᴴ * (A * Aᴴ)⁻¹ * A)ᴴ := by
      have hY1 : (B - B * Aᴴ * (A * Aᴴ)⁻¹ * A) * (B * Aᴴ * (A * Aᴴ)⁻¹ * A)ᴴ = 0 := by
        rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, hB'A, Matrix.zero_mul]
      have hY2 : (B * Aᴴ * (A * Aᴴ)⁻¹ * A) * (B - B * Aᴴ * (A * Aᴴ)⁻¹ * A)ᴴ = 0 := by
        have h := congrArg Matrix.conjTranspose hY1
        rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_zero] at h
      conv_lhs => rw [show B = (B - B * Aᴴ * (A * Aᴴ)⁻¹ * A) + B * Aᴴ * (A * Aᴴ)⁻¹ * A by abel]
      rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hY1, hY2]
      abel
    calc ((fromRows A B) * (fromRows A B)ᴴ).det
        = (A * Aᴴ).det * ((B - B * Aᴴ * (A * Aᴴ)⁻¹ * A) *
            (B - B * Aᴴ * (A * Aᴴ)⁻¹ * A)ᴴ).det :=
          det_gram_conjTranspose_fromRows_eq rfl hB'A
      _ ≤ (A * Aᴴ).det * (B * Bᴴ).det := by
          refine mul_le_mul_of_nonneg_left ?_ (det_mul_conjTranspose_self_nonneg' A)
          rw [hsplit]
          exact det_mul_conjTranspose_self_le_det_add _ _

/-- **Koteljanskii's inequality at a complex place**: the Hermitian form of
`Matrix.det_mul_transpose_self_fromRows_mul_le`. -/
theorem det_mul_conjTranspose_self_fromRows_mul_le (A : Matrix (Fin p) ι K)
    (B : Matrix (Fin q) ι K) (C : Matrix (Fin r) ι K) :
    ((fromRows A (fromRows B C)) * (fromRows A (fromRows B C))ᴴ).det * (A * Aᴴ).det ≤
      ((fromRows A B) * (fromRows A B)ᴴ).det * ((fromRows A C) * (fromRows A C)ᴴ).det := by
  rcases eq_or_ne (A * Aᴴ).det 0 with hA | hA
  · rw [hA, mul_zero]
    exact mul_nonneg (det_mul_conjTranspose_self_nonneg' _) (det_mul_conjTranspose_self_nonneg' _)
  have hAu : IsUnit (A * Aᴴ).det := isUnit_iff_ne_zero.2 hA
  have hproj : ∀ {s : ℕ} (D : Matrix (Fin s) ι K),
      (D - D * Aᴴ * (A * Aᴴ)⁻¹ * A) * Aᴴ = 0 := fun D ↦ by
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAu,
      Matrix.mul_one, sub_self]
  have hsub : fromRows (B - B * Aᴴ * (A * Aᴴ)⁻¹ * A) (C - C * Aᴴ * (A * Aᴴ)⁻¹ * A)
      = fromRows B C - fromRows (B * Aᴴ * (A * Aᴴ)⁻¹) (C * Aᴴ * (A * Aᴴ)⁻¹) * A := by
    rw [Matrix.fromRows_mul, fromRows_sub]
  have hperp : (fromRows (B - B * Aᴴ * (A * Aᴴ)⁻¹ * A) (C - C * Aᴴ * (A * Aᴴ)⁻¹ * A)) * Aᴴ = 0 := by
    rw [Matrix.fromRows_mul, hproj B, hproj C, Matrix.fromRows_zero]
  have h1 := det_gram_conjTranspose_fromRows_eq (A := A) (D := B) rfl (hproj B)
  have h2 := det_gram_conjTranspose_fromRows_eq (A := A) (D := C) rfl (hproj C)
  have h3 := det_gram_conjTranspose_fromRows_eq (A := A) (D := fromRows B C) hsub hperp
  have h4 := det_mul_conjTranspose_self_fromRows_le (B - B * Aᴴ * (A * Aᴴ)⁻¹ * A)
    (C - C * Aᴴ * (A * Aᴴ)⁻¹ * A)
  have hnn : 0 ≤ (A * Aᴴ).det * (A * Aᴴ).det :=
    mul_nonneg (det_mul_conjTranspose_self_nonneg' A) (det_mul_conjTranspose_self_nonneg' A)
  rw [h1, h2, h3]
  calc (A * Aᴴ).det *
        ((fromRows (B - B * Aᴴ * (A * Aᴴ)⁻¹ * A) (C - C * Aᴴ * (A * Aᴴ)⁻¹ * A)) *
          (fromRows (B - B * Aᴴ * (A * Aᴴ)⁻¹ * A) (C - C * Aᴴ * (A * Aᴴ)⁻¹ * A))ᴴ).det *
          (A * Aᴴ).det
      = (A * Aᴴ).det * (A * Aᴴ).det *
          ((fromRows (B - B * Aᴴ * (A * Aᴴ)⁻¹ * A) (C - C * Aᴴ * (A * Aᴴ)⁻¹ * A)) *
            (fromRows (B - B * Aᴴ * (A * Aᴴ)⁻¹ * A) (C - C * Aᴴ * (A * Aᴴ)⁻¹ * A))ᴴ).det := by
        ring
    _ ≤ (A * Aᴴ).det * (A * Aᴴ).det *
          (((B - B * Aᴴ * (A * Aᴴ)⁻¹ * A) * (B - B * Aᴴ * (A * Aᴴ)⁻¹ * A)ᴴ).det *
            ((C - C * Aᴴ * (A * Aᴴ)⁻¹ * A) * (C - C * Aᴴ * (A * Aᴴ)⁻¹ * A)ᴴ).det) :=
        mul_le_mul_of_nonneg_left h4 hnn
    _ = (A * Aᴴ).det * ((B - B * Aᴴ * (A * Aᴴ)⁻¹ * A) * (B - B * Aᴴ * (A * Aᴴ)⁻¹ * A)ᴴ).det *
          ((A * Aᴴ).det * ((C - C * Aᴴ * (A * Aᴴ)⁻¹ * A) *
            (C - C * Aᴴ * (A * Aᴴ)⁻¹ * A)ᴴ).det) := by ring

end Hermitian

end Matrix

/-!
### Adapted families for a pair of subspaces
-/

section Adapted

private theorem Fin.append_eq_elim_comp {M : Type*} {k m : ℕ} (u : Fin k → M) (b : Fin m → M) :
    Fin.append u b = Sum.elim u b ∘ finSumFinEquiv.symm := by
  funext i
  induction i using Fin.addCases with
  | left i => simp
  | right i => simp

/-- The span of two families appended is the sum of their spans. -/
theorem Submodule.span_range_append {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {k m : ℕ} (u : Fin k → M) (b : Fin m → M) :
    Submodule.span R (Set.range (Fin.append u b))
      = Submodule.span R (Set.range u) ⊔ Submodule.span R (Set.range b) := by
  rw [Fin.append_eq_elim_comp, Set.range_comp, Equiv.range_eq_univ, Set.image_univ,
    Set.Sum.elim_range, Submodule.span_union]

/-- Two linearly independent families with disjoint spans stay independent when appended. -/
theorem LinearIndependent.append {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {k m : ℕ}
    {u : Fin k → M} {b : Fin m → M} (hu : LinearIndependent R u) (hb : LinearIndependent R b)
    (h : Disjoint (Submodule.span R (Set.range u)) (Submodule.span R (Set.range b))) :
    LinearIndependent R (Fin.append u b) := by
  rw [Fin.append_eq_elim_comp]
  exact (hu.sum_type hb h).comp _ finSumFinEquiv.symm.injective

namespace Submodule

variable {K : Type*} [Field K] {ι : Type*} [Finite ι]

/-- **Adapted families for a pair of subspaces.** Given `V` and `W`, there are three linearly
independent families — `u` spanning `V ⊓ W`, and `b`, `c` extending it to `V` and to `W` — whose
four appendings are linearly independent and span the four subspaces of the milestone:
`V ⊓ W`, `V`, `W` and `V ⊔ W`.

This is the reduction the submodularity of the height runs through: with
`Submodule.mulHeight_span_range` and its Arakelov and absolute companions, the four heights of the
milestone become the heights of the four Plücker vectors `plucker k u`,
`plucker (k + m) (Fin.append u b)`, `plucker (k + n) (Fin.append u c)` and
`plucker (k + (m + n)) (Fin.append u (Fin.append b c))` — four tuples built from *one* triple of
families, which is what makes a place-by-place comparison of them possible at all, and the shape
`NumberField.InfinitePlace.sum_sq_plucker_append_mul_le` above is stated in.

The construction is lattice-theoretic: a complement `C` of `V ⊓ W` in the whole space cuts `V` and
`W` into `V ⊓ W` and the pieces `C ⊓ V`, `C ⊓ W`, which are independent because they lie in `C`.
The modular law is what makes `(V ⊓ W) ⊔ (C ⊓ V) = V`. -/
theorem exists_append_span_eq (V W : Submodule K (ι → K)) :
    ∃ (k m n : ℕ) (u : Fin k → (ι → K)) (b : Fin m → (ι → K)) (c : Fin n → (ι → K)),
      LinearIndependent K u ∧ LinearIndependent K (Fin.append u b) ∧
        LinearIndependent K (Fin.append u c) ∧
        LinearIndependent K (Fin.append u (Fin.append b c)) ∧
        span K (Set.range u) = V ⊓ W ∧ span K (Set.range (Fin.append u b)) = V ∧
        span K (Set.range (Fin.append u c)) = W ∧
        span K (Set.range (Fin.append u (Fin.append b c))) = V ⊔ W := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨C, hC⟩ := (V ⊓ W).exists_isCompl
  -- The two pieces cut off by the complement, and the lattice identities they satisfy.
  have hV : (V ⊓ W) ⊔ (C ⊓ V) = V := by
    rw [← sup_inf_assoc_of_le C (inf_le_left : V ⊓ W ≤ V), hC.sup_eq_top, top_inf_eq]
  have hW : (V ⊓ W) ⊔ (C ⊓ W) = W := by
    rw [← sup_inf_assoc_of_le C (inf_le_right : V ⊓ W ≤ W), hC.sup_eq_top, top_inf_eq]
  have hdV : Disjoint (V ⊓ W) (C ⊓ V) := hC.disjoint.mono_right inf_le_left
  have hdW : Disjoint (V ⊓ W) (C ⊓ W) := hC.disjoint.mono_right inf_le_left
  have hdVW : Disjoint (C ⊓ V) (C ⊓ W) := by
    refine disjoint_iff.2 (le_bot_iff.1 ?_)
    calc (C ⊓ V) ⊓ (C ⊓ W)
        ≤ (V ⊓ W) ⊓ C :=
          le_inf (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
            (inf_le_left.trans inf_le_left)
      _ ≤ ⊥ := hC.disjoint.le_bot
  have hdsup : Disjoint (V ⊓ W) ((C ⊓ V) ⊔ (C ⊓ W)) :=
    hC.disjoint.mono_right (sup_le inf_le_left inf_le_left)
  -- Bases of the three pieces.
  set bU := Module.finBasis K (V ⊓ W : Submodule K (ι → K)) with hbU
  set bV := Module.finBasis K (C ⊓ V : Submodule K (ι → K)) with hbV
  set bW := Module.finBasis K (C ⊓ W : Submodule K (ι → K)) with hbW
  have hu : LinearIndependent K fun i ↦ ((bU i : ι → K)) := linearIndependent_coe_basis bU
  have hb : LinearIndependent K fun i ↦ ((bV i : ι → K)) := linearIndependent_coe_basis bV
  have hc : LinearIndependent K fun i ↦ ((bW i : ι → K)) := linearIndependent_coe_basis bW
  have hsu : span K (Set.range fun i ↦ ((bU i : ι → K))) = V ⊓ W := span_range_coe_basis bU
  have hsb : span K (Set.range fun i ↦ ((bV i : ι → K))) = C ⊓ V := span_range_coe_basis bV
  have hsc : span K (Set.range fun i ↦ ((bW i : ι → K))) = C ⊓ W := span_range_coe_basis bW
  have hbc : LinearIndependent K (Fin.append (fun i ↦ ((bV i : ι → K)))
      fun i ↦ ((bW i : ι → K))) := hb.append hc (by rw [hsb, hsc]; exact hdVW)
  have hsbc : span K (Set.range (Fin.append (fun i ↦ ((bV i : ι → K)))
      fun i ↦ ((bW i : ι → K)))) = (C ⊓ V) ⊔ (C ⊓ W) := by
    rw [span_range_append, hsb, hsc]
  refine ⟨_, _, _, _, _, _, hu, hu.append hb (by rw [hsu, hsb]; exact hdV),
    hu.append hc (by rw [hsu, hsc]; exact hdW),
    hu.append hbc (by rw [hsu, hsbc]; exact hdsup), hsu, ?_, ?_, ?_⟩
  · rw [span_range_append, hsu, hsb, hV]
  · rw [span_range_append, hsu, hsc, hW]
  · rw [span_range_append, hsu, hsbc, sup_sup_distrib_left, hV, hW]

end Submodule

end Adapted


namespace NumberField.InfinitePlace

open Matrix exteriorPower

open scoped ComplexOrder

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {p q r : ℕ}

omit [LinearOrder ι] in
/-- Reindexing the rows by an equivalence conjugates the Gram matrix, so it leaves the Gram
determinant alone. This is what makes `Fin.append` and `Matrix.fromRows` interchangeable below. -/
private theorem det_gram_eq_of_rowEquiv {S : Type*} [CommRing S] [StarRing S] {ρ ρ' : Type*}
    [Fintype ρ] [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] (M : Matrix ρ ι S)
    (N : Matrix ρ' ι S) (e : ρ' ≃ ρ) (h : ∀ i, N i = M (e i)) :
    (N * Nᴴ).det = (M * Mᴴ).det := by
  have hN : N = M.submatrix e id := by
    ext i j
    rw [h i]
    rfl
  have hG : (M.submatrix e id) * (M.submatrix e id)ᴴ = (M * Mᴴ).submatrix e e := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hN, hG, Matrix.det_submatrix_equiv_self]

/-- The archimedean local factor of a family of vectors, read as a Gram determinant. -/
private theorem det_map_embedding_gram_append (v : InfinitePlace K) (a : Fin p → (ι → K))
    (b : Fin q → (ι → K)) :
    ((fromRows ((Matrix.of a).map v.embedding) ((Matrix.of b).map v.embedding)) *
        (fromRows ((Matrix.of a).map v.embedding) ((Matrix.of b).map v.embedding))ᴴ).det
      = ((∑ s : Set.powersetCard ι (p + q),
          v (plucker (p + q) (Fin.append a b) s) ^ 2 : ℝ) : ℂ) := by
  refine Eq.trans (det_gram_eq_of_rowEquiv _ _ finSumFinEquiv fun i ↦ ?_)
    (det_map_embedding_mul_conjTranspose_self v (Matrix.of (Fin.append a b)))
  cases i with
  | inl i => funext j; simp
  | inr i => funext j; simp

/-- **The archimedean local factor of the height of a subspace is submodular.** At an infinite
place `v` of a number field, the local factor `∑ₛ v(pₛ)²` of the tuple of Plücker coordinates —
the quantity the ℓ² normalization of Layer 0.1 raises to the power `mult v / 2` — obeys the
inequality of the milestone for three families of vectors stacked in the three ways that matter:
all three, the first, the first with the second, the first with the third.

This is Koteljanskii's inequality, transported to an infinite place through Cauchy–Binet: at a
real place the conjugate transpose is the transpose, so the statement covers both kinds of place.
It is the archimedean half of the submodularity of the Arakelov height of a subspace; the
finite places are not settled here. -/
theorem sum_sq_plucker_append_mul_le (v : InfinitePlace K) (a : Fin p → (ι → K))
    (b : Fin q → (ι → K)) (c : Fin r → (ι → K)) :
    (∑ s : Set.powersetCard ι (p + (q + r)),
          v (plucker (p + (q + r)) (Fin.append a (Fin.append b c)) s) ^ 2) *
        (∑ s : Set.powersetCard ι p, v (plucker p a s) ^ 2)
      ≤ (∑ s : Set.powersetCard ι (p + q), v (plucker (p + q) (Fin.append a b) s) ^ 2) *
          (∑ s : Set.powersetCard ι (p + r), v (plucker (p + r) (Fin.append a c) s) ^ 2) := by
  have key := Matrix.det_mul_conjTranspose_self_fromRows_mul_le ((Matrix.of a).map v.embedding)
    ((Matrix.of b).map v.embedding) ((Matrix.of c).map v.embedding)
  have hA := det_map_embedding_mul_conjTranspose_self v (Matrix.of a)
  have hAB := det_map_embedding_gram_append v a b
  have hAC := det_map_embedding_gram_append v a c
  have hABC : ((fromRows ((Matrix.of a).map v.embedding)
        (fromRows ((Matrix.of b).map v.embedding) ((Matrix.of c).map v.embedding))) *
      (fromRows ((Matrix.of a).map v.embedding)
        (fromRows ((Matrix.of b).map v.embedding) ((Matrix.of c).map v.embedding)))ᴴ).det
      = ((∑ s : Set.powersetCard ι (p + (q + r)),
          v (plucker (p + (q + r)) (Fin.append a (Fin.append b c)) s) ^ 2 : ℝ) : ℂ) := by
    refine Eq.trans (det_gram_eq_of_rowEquiv _ _
        ((Equiv.sumCongr (Equiv.refl (Fin p)) finSumFinEquiv).trans finSumFinEquiv) fun i ↦ ?_)
      (det_map_embedding_mul_conjTranspose_self v (Matrix.of (Fin.append a (Fin.append b c))))
    cases i with
    | inl i => funext j; simp
    | inr i =>
        cases i with
        | inl i => funext j; simp
        | inr i => funext j; simp
  rw [hABC, hA, hAB, hAC] at key
  exact_mod_cast key

end NumberField.InfinitePlace


/-!
### The milestone

The two halves meet. At an infinite place the local factor is the ℓ² norm of the Plücker vector
and its submodularity is Koteljanskii's inequality, proved above; at a finite place it is the
Gauss norm and its submodularity is proved in `ArithmeticHeights/Nonarchimedean.lean` by
normalizing the common block to an integral basis of its saturated lattice. The Arakelov height is
the product of the local factors over all places, so it is submodular too.
-/

namespace NumberField

open Finset

variable {K : Type*} [Field K] [NumberField K]

/-- The finite places at which the local factor of a nonzero tuple differs from `1` are finitely
many: Mathlib has this one coordinate at a time, and the largest of finitely many coordinates is
`1` wherever all the nonzero ones are. -/
private lemma hasFiniteMulSupport_iSup {κ : Type*} [Finite κ] {x : κ → K} (hx : x ≠ 0) :
    (fun v : FinitePlace K ↦ ⨆ i, v (x i)).HasFiniteMulSupport := by
  have : Nonempty {j // x j ≠ 0} := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    exact ⟨⟨i₀, hi₀⟩⟩
  simp_rw [Finite.iSup_eq_iSup_subtype hx]
  exact Function.HasFiniteMulSupport.iSup fun i ↦ FinitePlace.hasFiniteMulSupport i.prop

private lemma iSup_apply_nonneg {κ : Type*} (v : FinitePlace K) (x : κ → K) :
    0 ≤ ⨆ i, v (x i) :=
  Real.iSup_nonneg_of_nonnegHomClass v x

/-- **A comparison at every place is a comparison of Arakelov heights.** If the archimedean local
factors of `x₁, x₂` are dominated by those of `y₁, y₂` at every infinite place, and the finite
local factors at every finite place, then the same holds for the heights. The four tuples may be
indexed by four different types, which is what the milestone needs: its four Plücker vectors are
indexed by the `k`-element subsets for four different `k`.

This is the Arakelov-height counterpart of the product formula argument, and belongs with the
definition in Layer 0.1; it is stated here because Layer 3.6 is the first consumer. -/
theorem arakelovMulHeight_mul_le_of_forall_le {κ₁ κ₂ κ₃ κ₄ : Type*} [Fintype κ₁] [Fintype κ₂]
    [Fintype κ₃] [Fintype κ₄] {x₁ : κ₁ → K} {x₂ : κ₂ → K} {y₁ : κ₃ → K} {y₂ : κ₄ → K}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (harch : ∀ v : InfinitePlace K,
      (∑ i, v (x₁ i) ^ 2) * (∑ i, v (x₂ i) ^ 2) ≤ (∑ i, v (y₁ i) ^ 2) * (∑ i, v (y₂ i) ^ 2))
    (hfin : ∀ v : FinitePlace K,
      (⨆ i, v (x₁ i)) * (⨆ i, v (x₂ i)) ≤ (⨆ i, v (y₁ i)) * (⨆ i, v (y₂ i))) :
    arakelovMulHeight x₁ * arakelovMulHeight x₂
      ≤ arakelovMulHeight y₁ * arakelovMulHeight y₂ := by
  have harchprod : (∏ v : InfinitePlace K, (∑ i, v (x₁ i) ^ 2) ^ (v.mult / 2 : ℝ)) *
      (∏ v : InfinitePlace K, (∑ i, v (x₂ i) ^ 2) ^ (v.mult / 2 : ℝ))
      ≤ (∏ v : InfinitePlace K, (∑ i, v (y₁ i) ^ 2) ^ (v.mult / 2 : ℝ)) *
        (∏ v : InfinitePlace K, (∑ i, v (y₂ i) ^ 2) ^ (v.mult / 2 : ℝ)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ ?_
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (harch v) (by positivity)
  have hfinprod : (∏ᶠ v : FinitePlace K, ⨆ i, v (x₁ i)) *
      (∏ᶠ v : FinitePlace K, ⨆ i, v (x₂ i))
      ≤ (∏ᶠ v : FinitePlace K, ⨆ i, v (y₁ i)) * ∏ᶠ v : FinitePlace K, ⨆ i, v (y₂ i) := by
    rw [← finprod_mul_distrib (hasFiniteMulSupport_iSup hx₁) (hasFiniteMulSupport_iSup hx₂),
      ← finprod_mul_distrib (hasFiniteMulSupport_iSup hy₁) (hasFiniteMulSupport_iSup hy₂)]
    exact finprod_le_finprod₀
      (Function.HasFiniteMulSupport.mul (hasFiniteMulSupport_iSup hx₁)
        (hasFiniteMulSupport_iSup hx₂))
      (fun v ↦ mul_nonneg (iSup_apply_nonneg v x₁) (iSup_apply_nonneg v x₂))
      (Function.HasFiniteMulSupport.mul (hasFiniteMulSupport_iSup hy₁)
        (hasFiniteMulSupport_iSup hy₂)) hfin
  rw [arakelovMulHeight_eq hx₁, arakelovMulHeight_eq hx₂, arakelovMulHeight_eq hy₁,
    arakelovMulHeight_eq hy₂]
  calc (∏ v : InfinitePlace K, (∑ i, v (x₁ i) ^ 2) ^ (v.mult / 2 : ℝ)) *
        (∏ᶠ v : FinitePlace K, ⨆ i, v (x₁ i)) *
        ((∏ v : InfinitePlace K, (∑ i, v (x₂ i) ^ 2) ^ (v.mult / 2 : ℝ)) *
          ∏ᶠ v : FinitePlace K, ⨆ i, v (x₂ i))
      = ((∏ v : InfinitePlace K, (∑ i, v (x₁ i) ^ 2) ^ (v.mult / 2 : ℝ)) *
          ∏ v : InfinitePlace K, (∑ i, v (x₂ i) ^ 2) ^ (v.mult / 2 : ℝ)) *
          ((∏ᶠ v : FinitePlace K, ⨆ i, v (x₁ i)) * ∏ᶠ v : FinitePlace K, ⨆ i, v (x₂ i)) := by
        ring
    _ ≤ ((∏ v : InfinitePlace K, (∑ i, v (y₁ i) ^ 2) ^ (v.mult / 2 : ℝ)) *
          ∏ v : InfinitePlace K, (∑ i, v (y₂ i) ^ 2) ^ (v.mult / 2 : ℝ)) *
          ((∏ᶠ v : FinitePlace K, ⨆ i, v (y₁ i)) * ∏ᶠ v : FinitePlace K, ⨆ i, v (y₂ i)) :=
        mul_le_mul harchprod hfinprod
          (mul_nonneg (finprod_nonneg fun v ↦ iSup_apply_nonneg v x₁)
            (finprod_nonneg fun v ↦ iSup_apply_nonneg v x₂))
          (by positivity)
    _ = (∏ v : InfinitePlace K, (∑ i, v (y₁ i) ^ 2) ^ (v.mult / 2 : ℝ)) *
          (∏ᶠ v : FinitePlace K, ⨆ i, v (y₁ i)) *
          ((∏ v : InfinitePlace K, (∑ i, v (y₂ i) ^ 2) ^ (v.mult / 2 : ℝ)) *
            ∏ᶠ v : FinitePlace K, ⨆ i, v (y₂ i)) := by ring

end NumberField

namespace Submodule

open exteriorPower

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **Submodularity of the height of a subspace** — Bombieri–Gubler, Theorem 2.8.13; Schmidt,
Lemma 8A; Struppeck–Vaaler. In the Arakelov normalization,

`H_Ar(V + W) · H_Ar(V ∩ W) ≤ H_Ar(V) · H_Ar(W)`,

equivalently `h_Ar(V + W) + h_Ar(V ∩ W) ≤ h_Ar(V) + h_Ar(W)` in logarithmic form.

⚠ The statement is **false** for `Submodule.mulHeight`: see the refutation at the end of this
file. Submodularity is a property of the ℓ² normalization. -/
theorem arakelovMulHeight_sup_mul_arakelovMulHeight_inf_le (V W : Submodule K (ι → K)) :
    (V ⊔ W).arakelovMulHeight * (V ⊓ W).arakelovMulHeight
      ≤ V.arakelovMulHeight * W.arakelovMulHeight := by
  obtain ⟨k, m, n, u, b, c, hu, hub, huc, hubc, hsu, hsub, hsuc, hsubc⟩ :=
    Submodule.exists_append_span_eq V W
  rw [← hsubc, ← hsu, ← hsub, ← hsuc, arakelovMulHeight_span_range hu,
    arakelovMulHeight_span_range hub, arakelovMulHeight_span_range huc,
    arakelovMulHeight_span_range hubc]
  exact NumberField.arakelovMulHeight_mul_le_of_forall_le (plucker_ne_zero hubc)
    (plucker_ne_zero hu) (plucker_ne_zero hub) (plucker_ne_zero huc)
    (fun v ↦ NumberField.InfinitePlace.sum_sq_plucker_append_mul_le v u b c)
    (fun v ↦ NumberField.FinitePlace.iSup_plucker_append_mul_le v u b c)

/-- **The product bound for the intersection**, `H_Ar(V ∩ W) ≤ H_Ar(V) · H_Ar(W)`: submodularity
together with `1 ≤ H_Ar`. -/
theorem arakelovMulHeight_inf_le_mul (V W : Submodule K (ι → K)) :
    (V ⊓ W).arakelovMulHeight ≤ V.arakelovMulHeight * W.arakelovMulHeight :=
  le_trans (le_mul_of_one_le_left (arakelovMulHeight_pos _).le
    (one_le_arakelovMulHeight (V ⊔ W))) (arakelovMulHeight_sup_mul_arakelovMulHeight_inf_le V W)

/-- **The product bound for the sum**, `H_Ar(V + W) ≤ H_Ar(V) · H_Ar(W)`. -/
theorem arakelovMulHeight_sup_le_mul (V W : Submodule K (ι → K)) :
    (V ⊔ W).arakelovMulHeight ≤ V.arakelovMulHeight * W.arakelovMulHeight :=
  le_trans (le_mul_of_one_le_right (arakelovMulHeight_pos _).le
    (one_le_arakelovMulHeight (V ⊓ W))) (arakelovMulHeight_sup_mul_arakelovMulHeight_inf_le V W)

/-- The logarithmic form of submodularity: `h_Ar` is a submodular function on the subspace
lattice. -/
theorem arakelovLogHeight_sup_add_arakelovLogHeight_inf_le (V W : Submodule K (ι → K)) :
    (V ⊔ W).arakelovLogHeight + (V ⊓ W).arakelovLogHeight
      ≤ V.arakelovLogHeight + W.arakelovLogHeight := by
  simp only [arakelovLogHeight_eq_log_arakelovMulHeight,
    ← Real.log_mul (arakelovMulHeight_ne_zero _) (arakelovMulHeight_ne_zero _)]
  exact Real.log_le_log (mul_pos (arakelovMulHeight_pos _) (arakelovMulHeight_pos _))
    (arakelovMulHeight_sup_mul_arakelovMulHeight_inf_le V W)

end Submodule

section Examples

open Matrix Submodule exteriorPower

/-- The two lines of the refutation: `ℚ · (1, 1, 1)` and `ℚ · (1, -1, 0)` in `ℚ³`, as the rows of
one matrix. -/
private def refutingMatrix : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![1, 1, 1], ![1, -1, 0]]

private theorem ne_zero_one_one_one : ![(1 : ℚ), 1, 1] ≠ 0 :=
  fun h ↦ by simpa using congrFun h 0

private theorem ne_zero_one_neg_one_zero : ![(1 : ℚ), -1, 0] ≠ 0 :=
  fun h ↦ by simpa using congrFun h 0

private theorem ne_zero_one_one_neg_two : ![(1 : ℚ), 1, -2] ≠ 0 :=
  fun h ↦ by simpa using congrFun h 0

private theorem mulHeight_one_one_one : Height.mulHeight ![(1 : ℚ), 1, 1] = 1 := by
  have hx : ![(1 : ℚ), 1, 1] = ((↑) : ℤ → ℚ) ∘ ![(1 : ℤ), 1, 1] := by
    funext i
    fin_cases i <;> simp
  have hs : (⨆ i, |![(1 : ℤ), 1, 1] i|) = 1 :=
    le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp) (Finite.le_ciSup_of_le 0 (by simp))
  rw [hx, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hs]
  norm_num

private theorem mulHeight_one_neg_one_zero : Height.mulHeight ![(1 : ℚ), -1, 0] = 1 := by
  have hx : ![(1 : ℚ), -1, 0] = ((↑) : ℤ → ℚ) ∘ ![(1 : ℤ), -1, 0] := by
    funext i
    fin_cases i <;> simp
  have hs : (⨆ i, |![(1 : ℤ), -1, 0] i|) = 1 :=
    le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp) (Finite.le_ciSup_of_le 0 (by simp))
  rw [hx, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hs]
  norm_num

private theorem mulHeight_one_one_neg_two : Height.mulHeight ![(1 : ℚ), 1, -2] = 2 := by
  have hx : ![(1 : ℚ), 1, -2] = ((↑) : ℤ → ℚ) ∘ ![(1 : ℤ), 1, -2] := by
    funext i
    fin_cases i <;> simp
  have hs : (⨆ i, |![(1 : ℤ), 1, -2] i|) = 2 :=
    le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp) (Finite.le_ciSup_of_le 2 (by simp))
  rw [hx, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hs]
  norm_num

/-- The kernel of the refuting matrix is the line `ℚ · (1, 1, -2)`. -/
private theorem ker_refutingMatrix :
    LinearMap.ker refutingMatrix.mulVecLin = span ℚ {![(1 : ℚ), 1, -2]} := by
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    have h0 : x 0 + (x 1 + x 2) = 0 := by
      have := congrFun hx 0
      simpa [refutingMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using this
    have h1 : x 0 + -x 1 = 0 := by
      have := congrFun hx 1
      simpa [refutingMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using this
    refine mem_span_singleton.2 ⟨x 0, ?_⟩
    funext i
    fin_cases i
    · simp
    · simp
      linarith
    · simp
      linarith
  · rw [span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker,
      Matrix.mulVecLin_apply]
    funext i
    fin_cases i <;>
      norm_num [refutingMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The row space of the refuting matrix is the sum of the two lines. -/
private theorem span_range_row_refutingMatrix :
    span ℚ (Set.range refutingMatrix.row) =
      span ℚ {![(1 : ℚ), 1, 1]} ⊔ span ℚ {![(1 : ℚ), -1, 0]} := by
  have hrange : Set.range refutingMatrix.row = {![(1 : ℚ), 1, 1], ![(1 : ℚ), -1, 0]} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [hrange, Set.insert_eq, Submodule.span_union]

/-- The two lines meet in `⊥`. -/
private theorem inf_refuting :
    span ℚ {![(1 : ℚ), 1, 1]} ⊓ span ℚ {![(1 : ℚ), -1, 0]} = ⊥ := by
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  obtain ⟨hxa, hxb⟩ := hx
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hxa
  obtain ⟨d, hd⟩ := mem_span_singleton.1 hxb
  have h2 : c = 0 := by
    have := congrFun hd 2
    simpa using this.symm
  simp [h2]

/-- **Rejection test: the height of a subspace is not submodular.** The lines `ℚ · (1, 1, 1)` and
`ℚ · (1, -1, 0)` in `ℚ³` both have height `1`, they meet in `0`, and they span a plane of height
`2` — the height of the line `ℚ · (1, 1, -2)` that the plane annihilates, by Corollary 2.8.12 of
Layer 3.5. So `H(V + W) · H(V ∩ W) = 2 > 1 = H(V) · H(W)`: the milestone's inequality is **false**
in the sup-norm normalization of `Submodule.mulHeight`, and so is its corollary for the sum. -/
example :
    ¬ ((span ℚ {![(1 : ℚ), 1, 1]} ⊔ span ℚ {![(1 : ℚ), -1, 0]}).mulHeight *
          (span ℚ {![(1 : ℚ), 1, 1]} ⊓ span ℚ {![(1 : ℚ), -1, 0]}).mulHeight ≤
        (span ℚ {![(1 : ℚ), 1, 1]}).mulHeight * (span ℚ {![(1 : ℚ), -1, 0]}).mulHeight) ∧
      ¬ ((span ℚ {![(1 : ℚ), 1, 1]} ⊔ span ℚ {![(1 : ℚ), -1, 0]}).mulHeight ≤
        (span ℚ {![(1 : ℚ), 1, 1]}).mulHeight * (span ℚ {![(1 : ℚ), -1, 0]}).mulHeight) := by
  have hsup : (span ℚ {![(1 : ℚ), 1, 1]} ⊔ span ℚ {![(1 : ℚ), -1, 0]}).mulHeight = 2 := by
    rw [← span_range_row_refutingMatrix, ← Matrix.mulHeight_ker_mulVecLin, ker_refutingMatrix,
      Submodule.mulHeight_span_singleton ne_zero_one_one_neg_two, mulHeight_one_one_neg_two]
  have hprod : (span ℚ {![(1 : ℚ), 1, 1]}).mulHeight *
      (span ℚ {![(1 : ℚ), -1, 0]}).mulHeight = 1 := by
    rw [Submodule.mulHeight_span_singleton ne_zero_one_one_one,
      Submodule.mulHeight_span_singleton ne_zero_one_neg_one_zero, mulHeight_one_one_one,
      mulHeight_one_neg_one_zero]
    norm_num
  rw [hsup, hprod, inf_refuting, Submodule.mulHeight_bot]
  norm_num

/-- **Rejection test: the corollary for the intersection fails too.** Transporting the pair above
through the duality theorem of Layer 3.5 turns the two lines into two planes of height `1` whose
intersection is the transported annihilator of their span, of height `2`. So
`H(V ∩ W) = 2 > 1 = H(V) · H(W)`. -/
example :
    ¬ (((span ℚ {![(1 : ℚ), 1, 1]}).dualAnnihilator.comap
            (Module.piEquiv (Fin 3) ℚ ℚ).toLinearMap ⊓
          (span ℚ {![(1 : ℚ), -1, 0]}).dualAnnihilator.comap
            (Module.piEquiv (Fin 3) ℚ ℚ).toLinearMap).mulHeight ≤
        ((span ℚ {![(1 : ℚ), 1, 1]}).dualAnnihilator.comap
              (Module.piEquiv (Fin 3) ℚ ℚ).toLinearMap).mulHeight *
            ((span ℚ {![(1 : ℚ), -1, 0]}).dualAnnihilator.comap
              (Module.piEquiv (Fin 3) ℚ ℚ).toLinearMap).mulHeight) := by
  have hinf : ((span ℚ {![(1 : ℚ), 1, 1]}).dualAnnihilator.comap
        (Module.piEquiv (Fin 3) ℚ ℚ).toLinearMap ⊓
      (span ℚ {![(1 : ℚ), -1, 0]}).dualAnnihilator.comap
        (Module.piEquiv (Fin 3) ℚ ℚ).toLinearMap).mulHeight = 2 := by
    rw [← Submodule.comap_inf, ← Submodule.dualAnnihilator_sup_eq,
      Submodule.mulHeight_comap_piEquiv_dualAnnihilator, ← span_range_row_refutingMatrix,
      ← Matrix.mulHeight_ker_mulVecLin, ker_refutingMatrix,
      Submodule.mulHeight_span_singleton ne_zero_one_one_neg_two, mulHeight_one_one_neg_two]
  have hprod : ((span ℚ {![(1 : ℚ), 1, 1]}).dualAnnihilator.comap
        (Module.piEquiv (Fin 3) ℚ ℚ).toLinearMap).mulHeight *
      ((span ℚ {![(1 : ℚ), -1, 0]}).dualAnnihilator.comap
        (Module.piEquiv (Fin 3) ℚ ℚ).toLinearMap).mulHeight = 1 := by
    rw [Submodule.mulHeight_comap_piEquiv_dualAnnihilator,
      Submodule.mulHeight_comap_piEquiv_dualAnnihilator,
      Submodule.mulHeight_span_singleton ne_zero_one_one_one,
      Submodule.mulHeight_span_singleton ne_zero_one_neg_one_zero, mulHeight_one_one_one,
      mulHeight_one_neg_one_zero]
    norm_num
  rw [hinf, hprod]
  norm_num

/-- **Acceptance test: the same pair satisfies the inequality in the ℓ² normalization, with
equality.** The two rows are orthogonal, so the Gram determinant of the pair is the product of
their squared lengths, `6 = 3 · 2`; by Cauchy–Binet the left side is the sum of the squares of the
three maximal minors, `4 + 1 + 1`. The archimedean local factor of the Arakelov height therefore
obeys the inequality here — it is the sup norm that fails, and the failure is a failure of the
normalization and not of the mathematics. -/
example : (refutingMatrix * refutingMatrixᵀ).det = 6 ∧
    ∏ i, refutingMatrix.row i ⬝ᵥ refutingMatrix.row i = 6 := by
  constructor
  · rw [Matrix.det_fin_two]
    norm_num [refutingMatrix, Matrix.mul_apply, Fin.sum_univ_succ]
  · norm_num [refutingMatrix, Matrix.row, dotProduct, Fin.sum_univ_succ, Fin.prod_univ_succ]

/-- **Conformance: the milestone unwound.** For any pair of subspaces of a number field there is
one adapted triple of families whose four Plücker vectors carry the four Arakelov heights of the
milestone, and at every place — infinite and finite — those four tuples satisfy the local form of
the inequality. Taking the product over all places is
`NumberField.arakelovMulHeight_mul_le_of_forall_le`, and the result is
`Submodule.arakelovMulHeight_sup_mul_arakelovMulHeight_inf_le`. -/
example {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]
    (V W : Submodule K (ι → K)) :
    ∃ (k m n : ℕ) (u : Fin k → (ι → K)) (b : Fin m → (ι → K)) (c : Fin n → (ι → K)),
      (V ⊓ W).arakelovMulHeight = NumberField.arakelovMulHeight (plucker k u) ∧
        V.arakelovMulHeight = NumberField.arakelovMulHeight (plucker (k + m) (Fin.append u b)) ∧
        W.arakelovMulHeight = NumberField.arakelovMulHeight (plucker (k + n) (Fin.append u c)) ∧
        (V ⊔ W).arakelovMulHeight = NumberField.arakelovMulHeight
            (plucker (k + (m + n)) (Fin.append u (Fin.append b c))) ∧
        (∀ v : NumberField.InfinitePlace K,
          (∑ s : Set.powersetCard ι (k + (m + n)),
                v (plucker (k + (m + n)) (Fin.append u (Fin.append b c)) s) ^ 2) *
              (∑ s : Set.powersetCard ι k, v (plucker k u s) ^ 2)
            ≤ (∑ s : Set.powersetCard ι (k + m), v (plucker (k + m) (Fin.append u b) s) ^ 2) *
              (∑ s : Set.powersetCard ι (k + n), v (plucker (k + n) (Fin.append u c) s) ^ 2)) ∧
        ∀ v : NumberField.FinitePlace K,
          (⨆ s : Set.powersetCard ι (k + (m + n)),
                v (plucker (k + (m + n)) (Fin.append u (Fin.append b c)) s)) *
              (⨆ s : Set.powersetCard ι k, v (plucker k u s))
            ≤ (⨆ s : Set.powersetCard ι (k + m), v (plucker (k + m) (Fin.append u b) s)) *
              ⨆ s : Set.powersetCard ι (k + n), v (plucker (k + n) (Fin.append u c) s) := by
  obtain ⟨k, m, n, u, b, c, hu, hub, huc, hubc, hsu, hsub, hsuc, hsubc⟩ :=
    Submodule.exists_append_span_eq V W
  exact ⟨k, m, n, u, b, c, by rw [← hsu, Submodule.arakelovMulHeight_span_range hu],
    by rw [← hsub, Submodule.arakelovMulHeight_span_range hub],
    by rw [← hsuc, Submodule.arakelovMulHeight_span_range huc],
    by rw [← hsubc, Submodule.arakelovMulHeight_span_range hubc],
    fun v ↦ NumberField.InfinitePlace.sum_sq_plucker_append_mul_le v u b c,
    fun v ↦ NumberField.FinitePlace.iSup_plucker_append_mul_le v u b c⟩

end Examples

end

end IntervalSource28

-- Upstream file QuantitativeSubspace/FormHyperplaneHeight.lean
section IntervalSource29
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.






/-!
# The height of a destabilizing hyperplane

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, Lemma 17.4.

Let `(L, c)` be a system on `Ω^N` whose destabilizing subspace `T` (the space preceding `Ω^N` in
its filtration) is a hyperplane, and `H₂` the largest Arakelov height of a form of `L`. Then
`H₂(T) ≤ H₂^{(N-1)²}`. EF13's proof: `T` is the unique hyperplane of largest weight; at each place
`v` the space `U_v` cut out by the forms with `c_{iv}` at most the weight-relevant exponent lies in
`T`, and any hyperplane containing all `U_v` has weight at least `w(T)`, so `T = Σ_v U_v`. Each
`U_v` has height at most `H₂^{N-1}`, and the height is submultiplicative on sums.

Here the weight of a hyperplane `ker φ` at a place comes from the coordinates of `φ` in the basis
`L_1^{(v)}, …, L_N^{(v)}` of the dual: `univ \ {j}` is a basis of `ker φ` in the sense of (2.19)
exactly when the `j`-th coordinate is nonzero (`Submodule.isFormBasis_ker_erase`,
`Submodule.exists_eq_erase_of_isFormBasis_ker`). EF13's ordering of the `c_{iv}` is not needed.

Heights of subspaces are those of `ArithmeticHeights` for subspaces of `K^N`, relative to `K` and
with the ℓ² norm at the infinite places (EF13's `H₂` raised to `[K:ℚ]`). A subspace `T ⊆ Ω^N`
defined over `K` is `V.extendPi Ω` for a subspace `V ⊆ K^N` determined by `T`
(`Submodule.extendPi_injective`).

## Main definitions

* `Submodule.extendPi Ω V`: the subspace of `Ωⁿ` spanned by a subspace `V ⊆ Kⁿ`.
* `NumberField.FormSystem.arakelovFormHeight L`: the largest Arakelov height of a form of `L`.

## Main results

* `Submodule.finrank_extendPi`, `Submodule.extendPi_injective`, `Submodule.exists_extendPi_eq`.
* `Submodule.formWeight_ker_le`, `Submodule.le_formWeight_ker`: the weight of a hyperplane.
* `Submodule.arakelovMulHeight_finset_sup_le`: `H(U_1 + ⋯ + U_s) ≤ B^{dim}` if all `H(U_i) ≤ B`.
* `NumberField.FormSystem.arakelovMulHeight_le_of_isDestabilizing`: EF13 Lemma 17.4.

This is part of milestone Q3.6 of `QuantitativeSubspace/README.md`.
-/



open Module Finset Submodule

namespace Submodule

/-! ### Subspaces of `Kⁿ` read in `Ωⁿ` -/

section Extend

variable (Ω : Type*) {K ι : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- The coordinatewise inclusion `Kⁿ → Ωⁿ`, as a `K`-linear map. -/
def extendLin : (ι → K) →ₗ[K] (ι → Ω) :=
  LinearMap.compLeft (Algebra.linearMap K Ω) ι

/-- **The subspace of `Ωⁿ` spanned by a subspace `V ⊆ Kⁿ`.** -/
def extendPi (V : Submodule K (ι → K)) : Submodule Ω (ι → Ω) :=
  span Ω (extendLin Ω '' (V : Set (ι → K)))

variable {Ω}

omit [Field K] [Field Ω] [Algebra K Ω] in
theorem extendLin_apply [Field K] [Field Ω] [Algebra K Ω] (y : ι → K) :
    extendLin Ω y = algebraMap K Ω ∘ y :=
  rfl

theorem extendLin_mem_extendPi {V : Submodule K (ι → K)} {y : ι → K} (hy : y ∈ V) :
    extendLin Ω y ∈ V.extendPi Ω :=
  subset_span ⟨y, hy, rfl⟩

theorem extendPi_mono {V W : Submodule K (ι → K)} (h : V ≤ W) : V.extendPi Ω ≤ W.extendPi Ω :=
  span_mono (Set.image_mono h)

theorem extendPi_span (s : Set (ι → K)) :
    (span K s).extendPi Ω = span Ω (extendLin Ω '' s) := by
  refine le_antisymm (span_le.2 ?_) (span_mono (Set.image_mono subset_span))
  have h : (extendLin Ω '' (span K s : Set (ι → K))) = (span K (extendLin Ω '' s) : Set _) := by
    rw [← map_coe, map_span]
  rw [h]
  exact span_le_restrictScalars K Ω _

/-- A subspace defined over `K` is the extension of a subspace of `Kⁿ`. -/
theorem exists_extendPi_eq {T : Submodule Ω (ι → Ω)} (hT : T.IsDefinedOver K) :
    ∃ V : Submodule K (ι → K), V.extendPi Ω = T := by
  obtain ⟨s, hs⟩ := hT
  exact ⟨span K s, by rw [extendPi_span]; exact hs⟩

theorem isDefinedOver_extendPi (V : Submodule K (ι → K)) : (V.extendPi Ω).IsDefinedOver K :=
  ⟨V, rfl⟩

theorem extendPi_sup (V W : Submodule K (ι → K)) :
    (V ⊔ W).extendPi Ω = V.extendPi Ω ⊔ W.extendPi Ω := by
  have h : V ⊔ W = span K ((V : Set (ι → K)) ∪ W) := by rw [span_union, span_eq, span_eq]
  rw [h, extendPi_span, Set.image_union, span_union]
  rfl

theorem extendPi_bot : (⊥ : Submodule K (ι → K)).extendPi Ω = ⊥ := by
  rw [← span_empty, extendPi_span, Set.image_empty, span_empty]

theorem extendPi_finset_sup {α : Type*} (s : Finset α) (U : α → Submodule K (ι → K)) :
    (s.sup U).extendPi Ω = s.sup fun a ↦ (U a).extendPi Ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [extendPi_bot]
  | insert a s _ ih => rw [sup_insert, sup_insert, extendPi_sup, ih]

variable [Finite ι]

/-- **Extending scalars preserves dimensions.** -/
theorem finrank_extendPi (V : Submodule K (ι → K)) : finrank Ω (V.extendPi Ω) = finrank K V := by
  set b := Module.finBasis K V
  set v : Fin (finrank K V) → ι → K := fun i ↦ b i
  have hv : LinearIndependent K v := b.linearIndependent.map' V.subtype V.ker_subtype
  have hspan : span K (Set.range v) = V := by
    rw [show Set.range v = V.subtype '' Set.range b from Set.range_comp _ _, ← map_span,
      b.span_eq, map_subtype_top]
  have hv' : LinearIndependent Ω (fun i ↦ algebraMap K Ω ∘ v i) :=
    linearIndependent_algebraMap_comp_iff.2 hv
  have hext : V.extendPi Ω = span Ω (Set.range fun i ↦ algebraMap K Ω ∘ v i) := by
    conv_lhs => rw [← hspan]
    rw [extendPi_span, ← Set.range_comp]
    rfl
  rw [hext, finrank_span_eq_card hv', Fintype.card_fin]

/-- **Extending scalars is injective on subspaces**: it reflects inclusions. -/
theorem extendPi_le_extendPi_iff {V W : Submodule K (ι → K)} :
    V.extendPi Ω ≤ W.extendPi Ω ↔ V ≤ W := by
  refine ⟨fun h ↦ ?_, extendPi_mono⟩
  have hsup : (V ⊔ W).extendPi Ω = W.extendPi Ω := by rw [extendPi_sup, sup_eq_right.2 h]
  have hrank : finrank K ↥(V ⊔ W) = finrank K W := by
    rw [← finrank_extendPi (Ω := Ω), hsup, finrank_extendPi]
  exact sup_eq_right.1 (eq_of_le_of_finrank_eq le_sup_right hrank.symm).symm

theorem extendPi_injective : Function.Injective (extendPi (K := K) (ι := ι) Ω) :=
  fun _ _ h ↦ le_antisymm (extendPi_le_extendPi_iff.1 h.le) (extendPi_le_extendPi_iff.1 h.ge)

end Extend

/-! ### The weight of a hyperplane -/

section Hyperplane

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [Fintype ι] [DecidableEq ι] (b : Basis ι k (Module.Dual k V))

omit [FiniteDimensional k V] [DecidableEq ι] in
include b in
theorem card_eq_finrank_of_basis_dual : Fintype.card ι = finrank k V := by
  rw [← finrank_eq_card_basis b, Subspace.dual_finrank_eq]

omit [FiniteDimensional k V] [Fintype ι] [DecidableEq ι] in
/-- A form vanishing on `ker φ` is a multiple of `φ`. -/
theorem exists_eq_smul_of_ker_le {φ f : Module.Dual k V} (h : LinearMap.ker φ ≤ LinearMap.ker f) :
    ∃ t : k, f = t • φ := by
  have h' : ⨅ _i : Unit, LinearMap.ker φ ≤ LinearMap.ker f := by rwa [iInf_const]
  have hf := mem_span_of_iInf_ker_le_ker h'
  rw [Set.range_const, mem_span_singleton] at hf
  obtain ⟨t, ht⟩ := hf
  exact ⟨t, ht.symm⟩

omit [FiniteDimensional k V] [Fintype ι] [DecidableEq ι] in
theorem ne_zero_of_repr_ne_zero {φ : Module.Dual k V} {j : ι} (hj : b.repr φ j ≠ 0) : φ ≠ 0 := by
  rintro rfl
  simp at hj

omit [FiniteDimensional k V] [Fintype ι] [DecidableEq ι] in
theorem exists_repr_ne_zero {φ : Module.Dual k V} (hφ : φ ≠ 0) : ∃ j, b.repr φ j ≠ 0 := by
  by_contra h
  push Not at h
  exact hφ (b.repr.injective (Finsupp.ext fun j ↦ by simpa using h j))

/-- **`univ \ {j}` is a basis of `ker φ` in the sense of (2.19)** when the `j`-th coordinate of
`φ` is nonzero. -/
theorem isFormBasis_ker_erase {φ : Module.Dual k V} {j : ι} (hj : b.repr φ j ≠ 0) :
    IsFormBasis b (LinearMap.ker φ) (univ.erase j) := by
  have hφ := ne_zero_of_repr_ne_zero b hj
  refine ⟨?_, ?_⟩
  · have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero hφ
    have h2 := card_eq_finrank_of_basis_dual b
    rw [card_erase_of_mem (mem_univ j), card_univ]
    omega
  rw [linearIndepOn_finset_iff]
  intro g hg i hi
  set f : Module.Dual k V := ∑ i ∈ univ.erase j, g i • b i
  have hker : LinearMap.ker φ ≤ LinearMap.ker f := fun x hx ↦ by
    have := LinearMap.congr_fun hg ⟨x, hx⟩
    simpa [f, LinearMap.sum_apply] using this
  obtain ⟨t, ht⟩ := exists_eq_smul_of_ker_le hker
  have hrepr : b.repr f j = 0 := by
    simp only [f, map_sum, map_smul, Basis.repr_self, Finsupp.coe_finsetSum,
      Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_eq_zero fun i hi ↦ by
      rw [Finsupp.single_apply, ite_eq_right (ne_of_mem_erase hi), mul_zero]
  have ht0 : t = 0 := by
    rw [ht, map_smul, Finsupp.smul_apply, smul_eq_mul] at hrepr
    exact (mul_eq_zero.1 hrepr).resolve_right hj
  have hf0 : f = 0 := by rw [ht, ht0, zero_smul]
  exact linearIndepOn_finset_iff.1 (b.linearIndependent.linearIndepOn (s := (univ.erase j : Set ι)))
    g hf0 i hi

/-- **A basis of `ker φ` in the sense of (2.19) is `univ \ {j}`** with the `j`-th coordinate of `φ`
nonzero. -/
theorem exists_eq_erase_of_isFormBasis_ker {φ : Module.Dual k V} (hφ : φ ≠ 0) {I : Finset ι}
    (hI : IsFormBasis b (LinearMap.ker φ) I) : ∃ j, I = univ.erase j ∧ b.repr φ j ≠ 0 := by
  have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero hφ
  have h2 := card_eq_finrank_of_basis_dual b
  have hIc : #I + 1 = Fintype.card ι := by have := hI.1; omega
  obtain ⟨j, -, hjI⟩ := exists_mem_notMem_of_card_lt_card (s := I) (t := univ)
    (by rw [card_univ]; omega)
  have hIe : I = univ.erase j := eq_of_subset_of_card_le
    (fun i hi ↦ mem_erase.2 ⟨fun h ↦ hjI (h ▸ hi), mem_univ i⟩)
    (by rw [card_erase_of_mem (mem_univ j), card_univ]; omega)
  refine ⟨j, hIe, fun hj ↦ hφ ?_⟩
  have hsum : ∑ i ∈ I, b.repr φ i • b i = φ := by
    conv_rhs => rw [← b.sum_repr φ]
    rw [hIe, ← sum_erase_add _ _ (mem_univ j), hj, zero_smul, add_zero]
  have hres : ∑ i ∈ I, b.repr φ i • (b i).domRestrict (LinearMap.ker φ) = 0 := by
    refine LinearMap.ext fun x ↦ ?_
    have := LinearMap.congr_fun hsum x
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at this
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.domRestrict_apply, smul_eq_mul,
      LinearMap.zero_apply]
    rw [this]
    exact x.2
  have hzero := linearIndepOn_finset_iff.1 hI.2 _ hres
  rw [← hsum]
  exact sum_eq_zero fun i hi ↦ by rw [hzero i hi, zero_smul]

variable (c : ι → ℝ)

omit [DecidableEq ι] in
/-- **The weight of `ker φ` is at most `Σ c - c_j`** for every `j` with `φ_j ≠ 0`. -/
theorem formWeight_ker_le {φ : Module.Dual k V} {j : ι} (hj : b.repr φ j ≠ 0) :
    formWeight b c (LinearMap.ker φ) ≤ ∑ i, c i - c j := by
  classical
  have h := formWeight_le_sum b c (isFormBasis_ker_erase b hj)
  rwa [sum_erase_eq_sub (mem_univ j)] at h

omit [DecidableEq ι] in
/-- **The weight of `ker φ` is at least `Σ c - t`** if `c_j ≤ t` whenever `φ_j ≠ 0`. -/
theorem le_formWeight_ker {φ : Module.Dual k V} (hφ : φ ≠ 0) {t : ℝ}
    (ht : ∀ j, b.repr φ j ≠ 0 → c j ≤ t) : ∑ i, c i - t ≤ formWeight b c (LinearMap.ker φ) := by
  classical
  obtain ⟨j, hj⟩ := exists_repr_ne_zero b hφ
  refine le_formWeight b c ⟨_, isFormBasis_ker_erase b hj⟩ fun I hI ↦ ?_
  obtain ⟨j', rfl, hj'⟩ := exists_eq_erase_of_isFormBasis_ker b hφ hI
  rw [sum_erase_eq_sub (mem_univ j')]
  linarith [ht j' hj']

end Hyperplane

/-! ### Heights of sums of subspaces -/

section Height

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **A sum of subspaces of height at most `B ≥ 1` has height at most `B^{dim}`**: by
`H(U + W) ≤ H(U) H(W)`, counting only the summands that raise the dimension. -/
theorem arakelovMulHeight_finset_sup_le (s : Finset (Submodule K (ι → K))) {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ U ∈ s, U.arakelovMulHeight ≤ B) :
    (s.sup id).arakelovMulHeight ≤ B ^ finrank K ↥(s.sup id) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_le_pow₀ hB
  | insert U s _ ih =>
    have ih := ih fun W hW ↦ h W (mem_insert_of_mem hW)
    rw [sup_insert, id]
    set W := s.sup id
    by_cases hUW : U ≤ W
    · rwa [sup_eq_right.2 hUW]
    have hlt : finrank K W < finrank K ↥(U ⊔ W) :=
      finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_right fun h' ↦ hUW (h' ▸ le_sup_left))
    calc (U ⊔ W).arakelovMulHeight ≤ U.arakelovMulHeight * W.arakelovMulHeight :=
          arakelovMulHeight_sup_le_mul U W
      _ ≤ B * B ^ finrank K W :=
          mul_le_mul (h U (mem_insert_self U s)) ih (arakelovMulHeight_pos _).le
            (zero_le_one.trans hB)
      _ = B ^ (finrank K W + 1) := by rw [pow_succ, mul_comm]
      _ ≤ B ^ finrank K ↥(U ⊔ W) := pow_le_pow_right₀ hB hlt

end Height

end Submodule

namespace NumberField.FormSystem

/-! ### Forms over `K` read over `Ω` -/

section DualExtend

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] {Ω : Type*} [Field Ω]
  [Algebra K Ω]

/-- A linear form on `Kⁿ` read as a linear form on `Ωⁿ`. -/
noncomputable def dualExtend (f : Module.Dual K (ι → K)) : Module.Dual Ω (ι → Ω) :=
  ∑ j, algebraMap K Ω (f (Pi.single j 1)) • LinearMap.proj j

theorem dualExtend_apply (f : Module.Dual K (ι → K)) (x : ι → Ω) :
    dualExtend f x = ∑ j, algebraMap K Ω (f (Pi.single j 1)) * x j := by
  simp [dualExtend, LinearMap.sum_apply, Algebra.smul_def]

theorem apply_eq_sum_single (f : Module.Dual K (ι → K)) (y : ι → K) :
    f y = ∑ j, y j * f (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single y]
  rw [map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [show Pi.single j (y j) = y j • (Pi.single j 1 : ι → K) by ext k; simp [Pi.single_apply],
    map_smul, smul_eq_mul]

theorem dualExtend_extendLin (f : Module.Dual K (ι → K)) (y : ι → K) :
    dualExtend (Ω := Ω) f (extendLin Ω y) = algebraMap K Ω (f y) := by
  rw [dualExtend_apply, apply_eq_sum_single f y, map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [extendLin_apply, Function.comp_apply, map_mul, mul_comm]

theorem dualExtend_matrixForms (A : Matrix ι ι K) (i : ι) :
    dualExtend (Ω := Ω) (matrixForms (Ω := K) A i) = matrixForms A i := by
  refine LinearMap.ext fun x ↦ ?_
  rw [dualExtend_apply]
  simp only [matrixForms_apply, Matrix.mulVec_single_one, Algebra.algebraMap_self]
  simp [Matrix.mulVec, dotProduct]

theorem dualExtend_sum_smul {κ : Type*} [Fintype κ] (t : κ → K)
    (g : κ → Module.Dual K (ι → K)) :
    dualExtend (Ω := Ω) (∑ a, t a • g a) = ∑ a, algebraMap K Ω (t a) • dualExtend (g a) := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [dualExtend_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

end DualExtend

/-! ### EF13 Lemma 17.4 -/

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **EF13's `H₂`** for a system: the largest Arakelov height of one of its forms, relative to
`K`. -/
noncomputable def arakelovFormHeight (L : FormSystem K ι) : ℝ :=
  ⨆ f : L.forms, NumberField.arakelovMulHeight (f : ι → K)

theorem arakelovMulHeight_le_arakelovFormHeight (L : FormSystem K ι) {f : ι → K}
    (hf : f ∈ L.forms) : NumberField.arakelovMulHeight f ≤ L.arakelovFormHeight :=
  le_ciSup (f := fun g : L.forms ↦ NumberField.arakelovMulHeight (g : ι → K))
    (Finite.bddAbove_range _) ⟨f, hf⟩

theorem one_le_arakelovFormHeight [Nonempty ι] (L : FormSystem K ι) :
    1 ≤ L.arakelovFormHeight := by
  obtain ⟨v⟩ : Nonempty (InfinitePlace K) := inferInstance
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  exact (NumberField.one_le_arakelovMulHeight _).trans
    (L.arakelovMulHeight_le_arakelovFormHeight (L.arch_mem_forms v i))

variable {N : ℕ} {Ω : Type*} [Field Ω] [Algebra K Ω]

/-- The common kernel in `K^N` of the forms of `A` indexed by `S`. -/
noncomputable def kerForms (A : Matrix (Fin N) (Fin N) K) (S : Finset (Fin N)) :
    Submodule K (Fin N → K) :=
  ⨅ i ∈ S, LinearMap.ker (matrixForms (Ω := K) A i)

omit [NumberField K] in
/-- **The local step of EF13 Lemma 17.4.** For `T = ker φ`, the forms `L_i^{(v)}` with `c_{iv}`
at most the largest `c_{jv}` with `φ_j ≠ 0` cut out a subspace `U_v ⊆ T` (EF13 (17.9)), and every
hyperplane `ker ψ ⊇ U_v` has local weight at least that of `T`. -/
theorem exists_kerForms (A : Matrix (Fin N) (Fin N) K) (hA : A.det ≠ 0) (e : Fin N → ℝ)
    {φ : Module.Dual Ω (Fin N → Ω)} (hφ : φ ≠ 0) :
    ∃ S : Finset (Fin N), (kerForms A S).extendPi Ω ≤ LinearMap.ker φ ∧
      ∀ f : Module.Dual K (Fin N → K), kerForms A S ≤ LinearMap.ker f →
        dualExtend (Ω := Ω) f ≠ 0 →
        formWeight (matrixForms A) e (LinearMap.ker φ) ≤
          formWeight (matrixForms A) e (LinearMap.ker (dualExtend (Ω := Ω) f)) := by
  classical
  have : Nonempty (Fin N) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hφ (LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply])
  have hli := Splitting.linearIndependent_matrixForms (Ω := Ω) hA
  have hcard : Fintype.card (Fin N) = finrank Ω (Module.Dual Ω (Fin N → Ω)) := by
    rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun, Fintype.card_fin]
  set b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb : ⇑b = matrixForms A := coe_basisOfLinearIndependentOfCardEqFinrank hli hcard
  obtain ⟨j₀, hj₀⟩ := exists_repr_ne_zero b hφ
  set J := univ.filter fun j ↦ b.repr φ j ≠ 0
  obtain ⟨jm, hjmJ, hjm⟩ := J.exists_max_image e ⟨j₀, by simp [J, hj₀]⟩
  have hjm0 : b.repr φ jm ≠ 0 := (mem_filter.1 hjmJ).2
  set S := univ.filter fun i ↦ e i ≤ e jm
  have hsupp : ∀ ψ : Module.Dual Ω (Fin N → Ω), ψ ∈ span Ω (matrixForms A '' (S : Set _)) →
      ∀ j, b.repr ψ j ≠ 0 → e j ≤ e jm := by
    intro ψ hψ j hj
    rw [← hb, Basis.mem_span_image] at hψ
    have := hψ (Finsupp.mem_support_iff.2 hj)
    simpa [S] using this
  refine ⟨S, ?_, fun f hf hψ ↦ ?_⟩
  · rw [extendPi, span_le]
    rintro _ ⟨y, hy, rfl⟩
    have hy' : ∀ i ∈ S, matrixForms (Ω := K) A i y = 0 := fun i hi ↦ by
      have := (mem_iInf _).1 ((mem_iInf _).1 hy i) hi
      simpa using this
    have hφS : φ ∈ span Ω (matrixForms A '' (S : Set _)) := by
      rw [← hb, Basis.mem_span_image]
      intro j hj
      have hjJ : j ∈ J := by simpa [J] using hj
      simpa [S] using hjm j hjJ
    refine apply_eq_zero_of_mem_span hφS ?_
    rintro _ ⟨i, hi, rfl⟩
    rw [← dualExtend_matrixForms, dualExtend_extendLin, hy' i hi, map_zero]
  · have hf' : ⨅ i : (S : Set (Fin N)), LinearMap.ker (matrixForms (Ω := K) A i) ≤
        LinearMap.ker f := by
      refine le_trans (le_of_eq ?_) hf
      rw [kerForms, iInf_subtype']
      rfl
    obtain ⟨t, ht⟩ := (mem_span_range_iff_exists_fun K).1 (mem_span_of_iInf_ker_le_ker hf')
    have hψS : dualExtend (Ω := Ω) f ∈ span Ω (matrixForms A '' (S : Set _)) := by
      rw [← ht, dualExtend_sum_smul]
      refine sum_mem fun i _ ↦ smul_mem _ _ (subset_span ⟨i, i.2, ?_⟩)
      rw [dualExtend_matrixForms]
    rw [← hb]
    exact (formWeight_ker_le b e hjm0).trans (le_formWeight_ker b e hψ (hsupp _ hψS))

/-- **EF13 (6.11), (6.13) for `U_v`**: the common kernel of forms of `L` has height at most
`H₂^{N-1}`. -/
theorem arakelovMulHeight_kerForms_le (L : FormSystem K (Fin N)) {A : Matrix (Fin N) (Fin N) K}
    (hA : A.det ≠ 0) (hAL : ∀ i, A i ∈ L.forms) (S : Finset (Fin N)) :
    (kerForms A S).arakelovMulHeight ≤ L.arakelovFormHeight ^ (N - 1) := by
  classical
  by_cases hS : S = univ
  · have hbot : kerForms A S = ⊥ := by
      have h := iInf_ker_matrixForms (Ω := K) hA
      rw [kerForms, hS]
      simpa using h
    rw [hbot, arakelovMulHeight_bot]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    exact one_le_pow₀ L.one_le_arakelovFormHeight
  have hcard : #S ≤ N - 1 := by
    have := card_lt_card (ssubset_univ_iff.2 hS)
    rw [card_univ, Fintype.card_fin] at this
    omega
  set B : Matrix S (Fin N) K := A.submatrix Subtype.val id
  have hker : kerForms A S = LinearMap.ker B.mulVecLin := by
    ext x
    simp [kerForms, mem_iInf, matrixForms_apply, B, Matrix.mulVec, dotProduct, funext_iff]
  have hH1 : 1 ≤ L.arakelovFormHeight := by
    have : Nonempty (Fin N) := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hS (eq_univ_of_forall fun i ↦ (IsEmpty.false i).elim)
    exact L.one_le_arakelovFormHeight
  rw [hker, Matrix.arakelovMulHeight_ker_mulVecLin]
  calc (span K (Set.range B.row)).arakelovMulHeight
        ≤ ∏ i : S, NumberField.arakelovMulHeight (B i) :=
        arakelovMulHeight_span_range_le_prod _
    _ ≤ ∏ _i : S, L.arakelovFormHeight :=
        prod_le_prod₀ (fun i _ ↦ (NumberField.arakelovMulHeight_pos _).le) fun i _ ↦
          L.arakelovMulHeight_le_arakelovFormHeight (hAL i)
    _ = L.arakelovFormHeight ^ #S := by rw [prod_const, card_univ, Fintype.card_coe]
    _ ≤ L.arakelovFormHeight ^ (N - 1) := pow_le_pow_right₀ hH1 hcard

/-- **EF13 Lemma 17.4.** Let `T`, the destabilizing subspace of `Ω^N` for `(L, c)`, be a hyperplane,
and `T = V ⊗ Ω` with `V ⊆ K^N`. Then `H₂(V) ≤ H₂^{(N-1)²}`, `H₂` the largest Arakelov height of a
form of `L`. -/
theorem arakelovMulHeight_le_of_isDestabilizing (L : FormSystem K (Fin N))
    (c : FormExponent K (Fin N)) {T : Submodule Ω (Fin N → Ω)}
    (hT : IsDestabilizing (L.subspaceWeight c) ⊤ T) (hdim : finrank Ω T + 1 = N)
    {V : Submodule K (Fin N → K)} (hV : V.extendPi Ω = T) :
    V.arakelovMulHeight ≤ L.arakelovFormHeight ^ ((N - 1) * (N - 1)) := by
  classical
  have hN : finrank Ω (Fin N → Ω) = N := by rw [Module.finrank_fin_fun]
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨φ, hφ0, hφT⟩ := exists_dual_map_eq_bot_of_lt_top hT.lt inferInstance
  have hTφ : T = LinearMap.ker φ := by
    refine eq_of_le_of_finrank_eq (fun x hx ↦ ?_) ?_
    · have : φ x ∈ T.map φ := mem_map_of_mem hx
      rw [hφT] at this
      exact LinearMap.mem_ker.2 ((mem_bot Ω).1 this)
    · have := Module.Dual.finrank_ker_add_one_of_ne_zero hφ0
      omega
  choose Sa hSa₁ hSa₂ using fun v : InfinitePlace K ↦
    exists_kerForms (Ω := Ω) (L.arch v) (L.arch_det_ne_zero v) (c.arch v) hφ0
  choose Sf hSf₁ hSf₂ using fun v : FinitePlace K ↦
    exists_kerForms (Ω := Ω) (L.fin v) (L.fin_det_ne_zero v) (c.fin v) hφ0
  set 𝒰 : Set (Submodule K (Fin N → K)) := Set.range (fun v ↦ kerForms (L.arch v) (Sa v)) ∪
    Set.range (fun v ↦ kerForms (L.fin v) (Sf v))
  have h𝒰 : 𝒰.Finite := by
    refine (Set.finite_range _).union (((L.finite_range_fin.prod
      (Set.finite_univ (α := Finset (Fin N)))).image fun p ↦ kerForms p.1 p.2).subset ?_)
    rintro _ ⟨v, rfl⟩
    exact ⟨(L.fin v, Sf v), ⟨⟨v, rfl⟩, trivial⟩, rfl⟩
  have hmem : ∀ U ∈ 𝒰, U.extendPi Ω ≤ T ∧
      U.arakelovMulHeight ≤ L.arakelovFormHeight ^ (N - 1) := by
    rintro U (⟨v, rfl⟩ | ⟨v, rfl⟩)
    · exact ⟨hTφ ▸ hSa₁ v, L.arakelovMulHeight_kerForms_le (L.arch_det_ne_zero v)
        (fun i ↦ L.arch_mem_forms v i) _⟩
    · exact ⟨hTφ ▸ hSf₁ v, L.arakelovMulHeight_kerForms_le (L.fin_det_ne_zero v)
        (fun i ↦ L.fin_mem_forms v i) _⟩
  set W := h𝒰.toFinset.sup id
  have hWV : W = V := by
    have hle : W ≤ V := by
      rw [← extendPi_le_extendPi_iff (Ω := Ω), hV, extendPi_finset_sup]
      exact Finset.sup_le fun U hU ↦ (hmem U (h𝒰.mem_toFinset.1 hU)).1
    by_contra hne
    obtain ⟨y, hyV, hyW⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hle hne)
    obtain ⟨f, hfy, hfW⟩ := exists_dual_map_eq_bot_of_notMem hyW inferInstance
    have hWf : W ≤ LinearMap.ker f := fun x hx ↦ by
      have : f x ∈ W.map f := mem_map_of_mem hx
      rw [hfW] at this
      exact LinearMap.mem_ker.2 ((mem_bot K).1 this)
    set ψ := dualExtend (Ω := Ω) f
    have hψy : ψ (extendLin Ω y) ≠ 0 := by
      rw [dualExtend_extendLin]
      exact (map_ne_zero _).2 hfy
    have hψ0 : ψ ≠ 0 := fun h ↦ hψy (by rw [h, LinearMap.zero_apply])
    have hUf : ∀ U ∈ 𝒰, U ≤ LinearMap.ker f := fun U hU ↦
      (Finset.le_sup (f := id) (h𝒰.mem_toFinset.2 hU)).trans hWf
    have hw : L.subspaceWeight c T ≤ L.subspaceWeight c (LinearMap.ker ψ) := by
      rw [subspaceWeight_eq_sum, subspaceWeight_eq_sum]
      refine add_le_add (sum_le_sum fun v _ ↦ ?_) (sum_le_sum fun v _ ↦ ?_)
      · rw [hTφ]
        exact hSa₂ v f (hUf _ (Or.inl ⟨v, rfl⟩)) hψ0
      · rw [hTφ]
        exact hSf₂ v f (hUf _ (Or.inr ⟨v, rfl⟩)) hψ0
    have hψlt : LinearMap.ker ψ < ⊤ :=
      lt_top_iff_ne_top.2 fun h ↦ hψ0 (LinearMap.ker_eq_top.1 h)
    have hfrψ := Module.Dual.finrank_ker_add_one_of_ne_zero hψ0
    have hslope : ∀ U : Submodule Ω (Fin N → Ω), finrank Ω U + 1 = N →
        weightSlope (L.subspaceWeight c) U ⊤ =
          L.subspaceWeight (Ω := Ω) c ⊤ - L.subspaceWeight c U := by
      intro U hU
      have h1 : ((finrank Ω ↥(⊤ : Submodule Ω (Fin N → Ω)) : ℝ) - finrank Ω U) = 1 := by
        rw [finrank_top, hN]
        have : (N : ℝ) = finrank Ω U + 1 := by exact_mod_cast hU.symm
        rw [this]
        ring
      rw [weightSlope, h1, div_one]
    have h1 := hT.le _ hψlt
    have heq : weightSlope (L.subspaceWeight c) (LinearMap.ker ψ) ⊤ =
        weightSlope (L.subspaceWeight c) T ⊤ := by
      rw [hslope T hdim, hslope _ (by omega)] at h1 ⊢
      linarith
    exact hψy (hT.least _ hψlt heq (hV ▸ extendLin_mem_extendPi hyV))
  have hdimW : finrank K W = N - 1 := by
    rw [hWV, ← finrank_extendPi (Ω := Ω), hV]
    omega
  rw [← hWV]
  calc W.arakelovMulHeight ≤ (L.arakelovFormHeight ^ (N - 1)) ^ finrank K W :=
        arakelovMulHeight_finset_sup_le _ (one_le_pow₀ L.one_le_arakelovFormHeight)
          fun U hU ↦ (hmem U (h𝒰.mem_toFinset.1 hU)).2
    _ = L.arakelovFormHeight ^ ((N - 1) * (N - 1)) := by rw [hdimW, ← pow_mul]

end NumberField.FormSystem

end
end IntervalSource29

-- Upstream file QuantitativeSubspace/FormWedgeHeight.lean
section IntervalSource30
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.





/-!
# Exterior powers of a twisted height

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, Lemmas 6.1, 17.1 and the estimates behind Lemmas 17.2,
17.3 and (17.10).

The proof of Prop. 17.5 runs Theorem 16.1 on the `p`-th exterior power `(L̂, ĉ)` of `(L, c)`.
Theorem 16.1 is stated on `Ω^N` with `N` a natural number, while `L̂` (`FormSystem.exteriorPower`)
is indexed by the `p`-element subsets; `FormSystem.reindex` moves a system along an equivalence of
index types, carrying heights, forms and exponent sums along.

* Lemma 17.1: `H_{L̂,ĉ,Q}(x_1 ∧ ⋯ ∧ x_p) ≤ p! ∏_r H_{L,c,Q}(x_r)` (EF13 have `p^{p/2}` from
  Hadamard's inequality; the factor plays no role).
* (17.10): the forms of `L̂` have Arakelov height at most `H₂^p`.
* Lemma 6.1: for `g_1, …, g_n` independent with `g_1, …, g_k` spanning `T = V ⊗ Ω`, the span `T̂`
  of the wedges `ĝ_I`, `I ≠ {k+1, …, n}`, is the extension of a subspace of `K^N` of the same
  height as `V`: `T̂` is cut out by `φ_1 ∧ ⋯ ∧ φ_p` for a basis `φ` of `V^⊥` (Cauchy–Binet), and
  duality does the rest.
* The successive infima: `λ_1 ⋯ λ_m ≤ ∏ h(x_b)` for `m` independent points (the products of
  Lemma 17.2), and points `g_j` with `h(g_j) ≤ C λ_j`.
* `Nat.mul_choose_sq_le`: `p C(n, p)² ≤ 4ⁿ`, EF13's last step in the proof of Prop. 17.5.

## Main definitions

* `NumberField.FormSystem.reindex`, `NumberField.FormWeight.reindex`,
  `NumberField.FormExponent.reindex`: systems moved along `ι ≃ κ`.

## Main results

* `NumberField.FormSystem.absMulHeight_exteriorPower_plucker_le`: EF13 Lemma 17.1.
* `NumberField.FormSystem.arakelovFormHeight_exteriorPower_le`: EF13 (17.10).
* `NumberField.exists_extendPi_span_compound_eq`: EF13 Lemma 6.1.
* `NumberField.prod_heightInf_le_prod`, `NumberField.exists_linearIndependent_le_mul`.
* `NumberField.FormExponent.sum_exteriorPower`: `α̂ = C(n-1, p-1) α`.

This is part of milestone Q3.6 of `QuantitativeSubspace/README.md`.
-/



open Module Finset Matrix Submodule
open exteriorPower (plucker plucker_apply)

namespace Nat

/-- `C(2m, m)² (3m + 1) ≤ 16^m`: the central binomial coefficient is at most `4^m / √(3m+1)`. -/
theorem centralBinom_sq_mul_le (m : ℕ) : m.centralBinom ^ 2 * (3 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := succ_mul_centralBinom_succ m
    have key : (2 * m + 1) ^ 2 * (3 * m + 4) + m = 4 * (m + 1) ^ 2 * (3 * m + 1) := by ring
    refine Nat.le_of_mul_le_mul_left (c := (m + 1) ^ 2) ?_ (by positivity)
    calc (m + 1) ^ 2 * ((m + 1).centralBinom ^ 2 * (3 * (m + 1) + 1))
        = ((m + 1) * (m + 1).centralBinom) ^ 2 * (3 * m + 4) := by ring
      _ = 4 * m.centralBinom ^ 2 * ((2 * m + 1) ^ 2 * (3 * m + 4)) := by rw [h]; ring
      _ ≤ 4 * m.centralBinom ^ 2 * (4 * (m + 1) ^ 2 * (3 * m + 1)) :=
          Nat.mul_le_mul_left _ (key ▸ Nat.le_add_right _ _)
      _ = 16 * (m + 1) ^ 2 * (m.centralBinom ^ 2 * (3 * m + 1)) := by ring
      _ ≤ 16 * (m + 1) ^ 2 * 16 ^ m := Nat.mul_le_mul_left _ ih
      _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by ring

/-- **`p C(n, p)² ≤ 4ⁿ`** (EF13, end of the proof of Prop. 17.5). -/
theorem mul_choose_sq_le {n p : ℕ} (hp : p ≤ n) : p * n.choose p ^ 2 ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · simp
  by_cases hpn : p = n
  · subst hpn
    rw [choose_self, one_pow, mul_one]
    exact (Nat.lt_pow_self (by norm_num)).le
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_cases h2 : 2 * p ≤ m + 1
  · have ih' := ih m (by omega) (p := p) (by omega)
    have hid := choose_mul_succ_eq m p
    refine Nat.le_of_mul_le_mul_right (c := (m + 1) ^ 2) ?_ (by positivity)
    calc p * (m + 1).choose p ^ 2 * (m + 1) ^ 2
        ≤ p * (m + 1).choose p ^ 2 * (2 * (m + 1 - p)) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      _ = 4 * (p * ((m + 1).choose p * (m + 1 - p)) ^ 2) := by ring
      _ = 4 * (m + 1) ^ 2 * (p * m.choose p ^ 2) := by rw [← hid]; ring
      _ ≤ 4 * (m + 1) ^ 2 * 4 ^ m := Nat.mul_le_mul_left _ ih'
      _ = 4 ^ (m + 1) * (m + 1) ^ 2 := by ring
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hid := add_one_mul_choose_eq m q
  by_cases h3 : m + 1 ≤ 2 * q
  · have ih' := ih m (by omega) (p := q) (by omega)
    have hsq : (m + 1) ^ 2 ≤ 4 * q * (q + 1) := by
      calc (m + 1) ^ 2 ≤ (2 * q) ^ 2 := Nat.pow_le_pow_left h3 2
        _ ≤ 4 * q * (q + 1) := by ring_nf; omega
    refine Nat.le_of_mul_le_mul_right (c := (m + 1) ^ 2) ?_ (by positivity)
    calc (q + 1) * (m + 1).choose (q + 1) ^ 2 * (m + 1) ^ 2
        ≤ (q + 1) * (m + 1).choose (q + 1) ^ 2 * (4 * q * (q + 1)) := Nat.mul_le_mul_left _ hsq
      _ = 4 * q * ((m + 1).choose (q + 1) * (q + 1)) ^ 2 := by ring
      _ = 4 * (m + 1) ^ 2 * (q * m.choose q ^ 2) := by rw [← hid]; ring
      _ ≤ 4 * (m + 1) ^ 2 * 4 ^ m := Nat.mul_le_mul_left _ ih'
      _ = 4 ^ (m + 1) * (m + 1) ^ 2 := by ring
  · have hm : m = 2 * q := by omega
    subst hm
    have hc : (q + 1).centralBinom = 2 * (2 * q + 1).choose (q + 1) := by
      rw [centralBinom_eq_two_mul_choose, show 2 * (q + 1) = 2 * q + 1 + 1 by ring,
        choose_succ_succ, ← choose_symm_half]
      ring
    have hcb := centralBinom_sq_mul_le (q + 1)
    refine Nat.le_of_mul_le_mul_left (c := 4) ?_ (by norm_num)
    calc 4 * ((q + 1) * (2 * q + 1).choose (q + 1) ^ 2)
        = (q + 1).centralBinom ^ 2 * (q + 1) := by rw [hc]; ring
      _ ≤ (q + 1).centralBinom ^ 2 * (3 * (q + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 16 ^ (q + 1) := hcb
      _ = 4 * 4 ^ (2 * q + 1) := by rw [show (16 : ℕ) = 4 ^ 2 by norm_num, ← pow_mul]; ring

end Nat

namespace NumberField

/-! ### Successive infima of a height function -/

section Generic

variable {ι : Type*} (Ω : Type*) [Field Ω] (h : (ι → Ω) → ℝ)

/-- **The product of the first `m` successive infima is at most the product of the heights of
`m` independent points.** -/
theorem prod_heightInf_le_prod [Finite ι] {β : Type*} (x : β → ι → Ω)
    (hh : ∀ b, 0 ≤ h (x b)) (s : Finset β) (hs : LinearIndepOn Ω x (s : Set β)) :
    ∏ j ∈ range #s, heightInf Ω h (j + 1) ≤ ∏ b ∈ s, h (x b) := by
  classical
  revert hs
  refine Finset.induction_on_max_value (fun b ↦ h (x b))
    (motive := fun s ↦ LinearIndepOn Ω x (s : Set β) →
      ∏ j ∈ range #s, heightInf Ω h (j + 1) ≤ ∏ b ∈ s, h (x b)) s (fun _ ↦ by simp) ?_
  intro a s ha hmax ih hs
  have hs' : LinearIndepOn Ω x (s : Set β) := hs.mono (by simp)
  rw [card_insert_of_notMem ha, prod_range_succ, prod_insert ha, mul_comm (h (x a))]
  refine mul_le_mul (ih hs') ?_ (heightInf_nonneg _) (prod_nonneg fun b _ ↦ hh b)
  set t := insert a s
  have h1 : LinearIndependent Ω (fun b : t ↦ x b) := hs
  have hli : LinearIndependent Ω (fun j : Fin #t ↦ x (t.equivFin.symm j)) :=
    h1.comp _ t.equivFin.symm.injective
  have hle := heightInf_le_of_linearIndependent (h := h) hli (hh a) fun j ↦ by
    rcases mem_insert.1 (t.equivFin.symm j).2 with hb | hb
    · rw [hb]
    · exact hmax _ hb
  rwa [card_insert_of_notMem ha] at hle

/-- **Points close to the successive infima**: for `C > 1` there are independent `g_1, …, g_n`
with `h(g_j) ≤ C λ_j`, if the `λ_j` are positive. -/
theorem exists_linearIndependent_le_mul [Fintype ι] {C : ℝ} (hC : 1 < C)
    (hpos : ∀ i : Fin (Fintype.card ι), 0 < heightInf Ω h (i + 1)) :
    ∃ g : Fin (Fintype.card ι) → ι → Ω, LinearIndependent Ω g ∧
      ∀ j, h (g j) ≤ C * heightInf Ω h (j + 1) := by
  suffices H : ∀ m ≤ Fintype.card ι, ∃ g : Fin m → ι → Ω, LinearIndependent Ω g ∧
      ∀ j : Fin m, h (g j) ≤ C * heightInf Ω h (j + 1) from H _ le_rfl
  intro m hm
  induction m with
  | zero => exact ⟨Fin.elim0, linearIndependent_empty_type, fun j ↦ j.elim0⟩
  | succ m ih =>
    obtain ⟨g, hg, hgb⟩ := ih (by omega)
    have hlam := hpos ⟨m, by omega⟩
    have hlt : heightInf Ω h (m + 1) < C * heightInf Ω h (m + 1) := by
      simp only at hlam
      nlinarith
    obtain ⟨x, hx, hxg⟩ : ∃ x, h x ≤ C * heightInf Ω h (m + 1) ∧
        x ∉ span Ω (Set.range g) := by
      by_contra hcon
      push Not at hcon
      have hle : heightSpace Ω h (C * heightInf Ω h (m + 1)) ≤ span Ω (Set.range g) :=
        span_le.2 fun x hx ↦ hcon x hx
      have h1 := le_finrank_heightSpace (h := h) hm hlt
      have h2 := Submodule.finrank_mono hle
      rw [finrank_span_eq_card hg, Fintype.card_fin] at h2
      omega
    refine ⟨Fin.snoc g x, linearIndependent_finSnoc.2 ⟨hg, hxg⟩, Fin.lastCases ?_ fun j ↦ ?_⟩
    · simpa using hx
    · simpa using hgb j

end Generic

/-! ### Reindexing a system -/

section Reindex

variable {K : Type*} [Field K] [NumberField K] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

namespace FormSystem

/-- The system `L` with forms and coordinates moved along `e : ι ≃ κ`. -/
noncomputable def reindex (L : FormSystem K ι) (e : ι ≃ κ) : FormSystem K κ where
  arch v := (L.arch v).reindex e e
  arch_det_ne_zero v := by rw [det_reindex_self]; exact L.arch_det_ne_zero v
  fin v := (L.fin v).reindex e e
  fin_det_ne_zero v := by rw [det_reindex_self]; exact L.fin_det_ne_zero v
  finite_range_fin := (L.finite_range_fin.image fun M ↦ M.reindex e e).subset <| by
    rintro _ ⟨v, rfl⟩
    exact ⟨L.fin v, ⟨v, rfl⟩, rfl⟩

end FormSystem

namespace FormWeight

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Weights moved along `e : ι ≃ κ`. -/
noncomputable def reindex (a : FormWeight K ι) (e : ι ≃ κ) : FormWeight K κ where
  arch v k := a.arch v (e.symm k)
  arch_pos v _ := a.arch_pos v _
  fin v k := a.fin v (e.symm k)
  fin_pos v _ := a.fin_pos v _
  finite_setOf_fin_ne_one := a.finite_setOf_fin_ne_one.subset fun v hv h ↦ hv <| by
    funext k
    simp [h]

end FormWeight

namespace FormExponent

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Exponents moved along `e : ι ≃ κ`. -/
noncomputable def reindex (c : FormExponent K ι) (e : ι ≃ κ) : FormExponent K κ where
  arch v k := c.arch v (e.symm k)
  fin v k := c.fin v (e.symm k)
  finite_setOf_fin_ne_zero := c.finite_setOf_fin_ne_zero.subset fun v hv h ↦ hv <| by
    funext k
    simp [h]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem weight_reindex (c : FormExponent K ι) (e : ι ≃ κ) {Q : ℝ} (hQ : 0 < Q) :
    (c.reindex e).weight hQ = (c.weight hQ).reindex e :=
  rfl

omit [DecidableEq ι] [DecidableEq κ] in
theorem sum_reindex (c : FormExponent K ι) (e : ι ≃ κ) : (c.reindex e).sum = c.sum := by
  simp only [sum, reindex]
  congr 1
  · exact sum_congr rfl fun v _ ↦ e.symm.sum_comp (c.arch v)
  · exact finsum_congr fun v ↦ e.symm.sum_comp (c.fin v)

end FormExponent

namespace FormSystem

variable (L : FormSystem K ι) (a : FormWeight K ι) (e : ι ≃ κ)

omit [DecidableEq ι] [DecidableEq κ] in
theorem _root_.Matrix.reindex_mulVec_apply {R : Type*} [CommSemiring R] (M : Matrix ι ι R)
    (x : κ → R) (k : κ) : (M.reindex e e *ᵥ x) k = (M *ᵥ (x ∘ e)) (e.symm k) := by
  simp only [mulVec, dotProduct, reindex_apply, submatrix_apply, Function.comp_apply]
  rw [← e.sum_comp]
  simp

variable {E : Type*} [Field E] [NumberField E] [Algebra K E]

omit [NumberField E] in
theorem archFactor_reindex (w : InfinitePlace E) (x : κ → E) :
    (L.reindex e).archFactor (a.reindex e) w x = L.archFactor a w (x ∘ e) := by
  simp only [archFactor]
  have hmap : ((L.reindex e).arch (w.comap (algebraMap K E))).map (algebraMap K E) =
      ((L.arch (w.comap (algebraMap K E))).map (algebraMap K E)).reindex e e := rfl
  simp_rw [hmap, reindex_mulVec_apply]
  exact e.symm.iSup_comp (g := fun i ↦ w ((((L.arch (w.comap (algebraMap K E))).map
    (algebraMap K E)) *ᵥ (x ∘ e)) i) / a.arch (w.comap (algebraMap K E)) i)

theorem finFactor_reindex (w : FinitePlace E) (x : κ → E) :
    (L.reindex e).finFactor (a.reindex e) w x = L.finFactor a w (x ∘ e) := by
  simp only [finFactor]
  have hmap : ((L.reindex e).fin (w.under K)).map (algebraMap K E) =
      ((L.fin (w.under K)).map (algebraMap K E)).reindex e e := rfl
  simp_rw [hmap, reindex_mulVec_apply]
  exact e.symm.iSup_comp (g := fun i ↦ w ((((L.fin (w.under K)).map (algebraMap K E)) *ᵥ
    (x ∘ e)) i) / a.fin (w.under K) i ^ w.localDegree K)

theorem mulHeight_reindex (x : κ → E) :
    (L.reindex e).mulHeight (a.reindex e) x = L.mulHeight a (x ∘ e) := by
  simp only [mulHeight, archFactor_reindex, finFactor_reindex]

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- **Reindexing preserves heights**: `H_{L ∘ e}(x) = H_L(x ∘ e)`. -/
theorem absMulHeight_reindex (x : κ → Ω) :
    (L.reindex e).absMulHeight (a.reindex e) x = L.absMulHeight a (x ∘ e) := by
  have := Twist.numberField_adjoin_range (K := K) x
  have hx : ∀ k, x k ∈ IntermediateField.adjoin K (Set.range x) :=
    fun k ↦ IntermediateField.subset_adjoin K _ ⟨k, rfl⟩
  rw [absMulHeight_eq_of_mem _ _ hx, absMulHeight_eq_of_mem (x := x ∘ e) _ _ (fun i ↦ hx (e i)),
    mulHeight_reindex]
  rfl

/-- The forms of the reindexed system are those of `L`, reindexed. -/
theorem arakelovFormHeight_reindex_le : (L.reindex e).arakelovFormHeight ≤ L.arakelovFormHeight :=
  by
  have h0 : 0 ≤ L.arakelovFormHeight :=
    Real.iSup_nonneg fun _ ↦ (NumberField.arakelovMulHeight_pos _).le
  refine Real.iSup_le (fun f ↦ ?_) h0
  obtain ⟨f, hf⟩ := f
  simp only [forms, Set.Finite.mem_toFinset, formSet, Set.mem_union, Set.mem_ofPred_eq] at hf
  rcases hf with ⟨v, k, rfl⟩ | ⟨v, k, rfl⟩
  · change NumberField.arakelovMulHeight ((L.reindex e).arch v k) ≤ _
    have hrow : (L.reindex e).arch v k = L.arch v (e.symm k) ∘ e.symm := rfl
    rw [hrow, NumberField.arakelovMulHeight_comp_equiv]
    exact L.arakelovMulHeight_le_arakelovFormHeight (L.arch_mem_forms v _)
  · change NumberField.arakelovMulHeight ((L.reindex e).fin v k) ≤ _
    have hrow : (L.reindex e).fin v k = L.fin v (e.symm k) ∘ e.symm := rfl
    rw [hrow, NumberField.arakelovMulHeight_comp_equiv]
    exact L.arakelovMulHeight_le_arakelovFormHeight (L.fin_mem_forms v _)

end FormSystem

end Reindex

/-! ### EF13 Lemma 17.1 -/

section Lemma171

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem _root_.Matrix.abv_det_le_of_le_mul {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [IsDomain R] (f : AbsoluteValue R ℝ) (M : Matrix n n R) {α β : n → ℝ}
    (h : ∀ i j, f (M i j) ≤ α i * β j) :
    f M.det ≤ (Fintype.card n).factorial * ((∏ i, α i) * ∏ j, β j) := by
  refine (abv_det_le_sum f M).trans ?_
  calc ∑ σ : Equiv.Perm n, ∏ i, f (M (σ i) i) ≤ ∑ σ : Equiv.Perm n, ∏ i, α (σ i) * β i :=
        sum_le_sum fun σ _ ↦ prod_le_prod₀ (fun i _ ↦ apply_nonneg _ _) fun i _ ↦ h _ _
    _ = ∑ _σ : Equiv.Perm n, (∏ i, α i) * ∏ j, β j :=
        sum_congr rfl fun σ _ ↦ by rw [prod_mul_distrib, Equiv.prod_comp σ α]
    _ = _ := by rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]

theorem FinitePlace.apply_det_le_of_le_mul {E : Type*} [Field E] [NumberField E] {n : Type*}
    [Fintype n] [DecidableEq n] (w : FinitePlace E) (M : Matrix n n E) {α β : n → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j) (h : ∀ i j, w (M i j) ≤ α i * β j) :
    w M.det ≤ (∏ i, α i) * ∏ j, β j :=
  FinitePlace.apply_det_le w M (mul_nonneg (prod_nonneg fun i _ ↦ hα i)
    (prod_nonneg fun j _ ↦ hβ j)) fun σ ↦ by
    calc ∏ i, w (M (σ i) i) ≤ ∏ i, α (σ i) * β i :=
          prod_le_prod₀ (fun _ _ ↦ apply_nonneg _ _) fun i _ ↦ h _ _
      _ = (∏ i, α i) * ∏ j, β j := by rw [prod_mul_distrib, Equiv.prod_comp σ α]

theorem _root_.Matrix.compound_row {ι' R : Type*} [Fintype ι'] [LinearOrder ι'] [CommRing R]
    (M : Matrix ι' ι' R) (p : ℕ) (s : Set.powersetCard ι' p) :
    M.compound p s = plucker p fun r ↦ M (Set.powersetCard.ofFinEmbEquiv.symm s r) := by
  funext t
  rw [compound_apply, plucker_apply, plucker_apply, ← det_transpose]
  rfl

namespace FormSystem

variable (L : FormSystem K ι) (a : FormWeight K ι)
variable {E : Type*} [Field E] [NumberField E] [Algebra K E]

omit [NumberField E] in
/-- **EF13 Lemma 17.1, infinite places**: the local factor of `x_1 ∧ ⋯ ∧ x_p` for `L̂` is at most
`p!` times the product of the local factors of the `x_r`. -/
theorem archFactor_exteriorPower_plucker_le_prod {p : ℕ} (w : InfinitePlace E)
    (x : Fin p → ι → E) :
    (L.exteriorPower p).archFactor (a.exteriorPower p) w (plucker p x) ≤
      p.factorial * ∏ r, L.archFactor a w (x r) := by
  set v := w.comap (algebraMap K E)
  have hy (r : Fin p) (i : ι) : w (((L.arch v).map (algebraMap K E) *ᵥ x r) i) ≤
      L.archFactor a w (x r) * a.arch v i := by
    have h1 : w (((L.arch v).map (algebraMap K E) *ᵥ x r) i) / a.arch v i ≤
        L.archFactor a w (x r) :=
      le_ciSup (f := fun i ↦ w (((L.arch v).map (algebraMap K E) *ᵥ x r) i) / a.arch v i)
        (Finite.bddAbove_range _) i
    rwa [div_le_iff₀ (a.arch_pos v i)] at h1
  refine Real.iSup_le (fun s ↦ ?_) (mul_nonneg (Nat.cast_nonneg _)
    (prod_nonneg fun r _ ↦ L.archFactor_nonneg a w _))
  have hpos : 0 < ∏ i ∈ s.val, a.arch v i := prod_pos fun i _ ↦ a.arch_pos v i
  change w ((((L.arch v).compound p).map (algebraMap K E) *ᵥ plucker p x) s) /
    ∏ i ∈ s.val, a.arch v i ≤ _
  rw [compound_map_mulVec_plucker, plucker_apply, div_le_iff₀ hpos]
  calc w (Matrix.of fun r q ↦ ((L.arch v).map (algebraMap K E) *ᵥ x r)
        (Set.powersetCard.ofFinEmbEquiv.symm s q)).det
      ≤ (Fintype.card (Fin p)).factorial * ((∏ r, L.archFactor a w (x r)) *
          ∏ q, a.arch v (Set.powersetCard.ofFinEmbEquiv.symm s q)) :=
        abv_det_le_of_le_mul w.1 _ fun r q ↦ hy r _
    _ = _ := by rw [Fintype.card_fin, Set.powersetCard.prod_ofFinEmbEquiv_symm]; ring

/-- **EF13 Lemma 17.1, finite places**. -/
theorem finFactor_exteriorPower_plucker_le_prod {p : ℕ} (w : FinitePlace E) (x : Fin p → ι → E) :
    (L.exteriorPower p).finFactor (a.exteriorPower p) w (plucker p x) ≤
      ∏ r, L.finFactor a w (x r) := by
  set v := w.under K
  set e := w.localDegree K
  have hy (r : Fin p) (i : ι) : w (((L.fin v).map (algebraMap K E) *ᵥ x r) i) ≤
      L.finFactor a w (x r) * a.fin v i ^ e := by
    have h1 : w (((L.fin v).map (algebraMap K E) *ᵥ x r) i) / a.fin v i ^ e ≤
        L.finFactor a w (x r) :=
      le_ciSup (f := fun i ↦ w (((L.fin v).map (algebraMap K E) *ᵥ x r) i) / a.fin v i ^ e)
        (Finite.bddAbove_range _) i
    rwa [div_le_iff₀ (pow_pos (a.fin_pos v i) _)] at h1
  refine Real.iSup_le (fun s ↦ ?_) (prod_nonneg fun r _ ↦ L.finFactor_nonneg a w _)
  have hpos : 0 < (∏ i ∈ s.val, a.fin v i) ^ e := pow_pos (prod_pos fun i _ ↦ a.fin_pos v i) _
  change w ((((L.fin v).compound p).map (algebraMap K E) *ᵥ plucker p x) s) /
    (∏ i ∈ s.val, a.fin v i) ^ e ≤ _
  rw [compound_map_mulVec_plucker, plucker_apply, div_le_iff₀ hpos, ← prod_pow,
    ← Set.powersetCard.prod_ofFinEmbEquiv_symm]
  exact FinitePlace.apply_det_le_of_le_mul w _ (fun r ↦ L.finFactor_nonneg a w _)
    (fun q ↦ pow_nonneg (a.fin_pos v _).le _) fun r q ↦ hy r _

/-- **EF13 Lemma 17.1, relative form**: `H(x_1 ∧ ⋯ ∧ x_p) ≤ p!^{[E:ℚ]} ∏_r H(x_r)`. -/
theorem mulHeight_exteriorPower_plucker_le {p : ℕ} {x : Fin p → ι → E}
    (hx : LinearIndependent E x) :
    (L.exteriorPower p).mulHeight (a.exteriorPower p) (plucker p x) ≤
      (p.factorial : ℝ) ^ finrank ℚ E * ∏ r, L.mulHeight a (x r) := by
  have hx0 : ∀ r, x r ≠ 0 := hx.ne_zero
  have hpx : plucker p x ≠ 0 := exteriorPower.plucker_ne_zero hx
  have harch : ∏ w : InfinitePlace E,
      (L.exteriorPower p).archFactor (a.exteriorPower p) w (plucker p x) ^ w.mult ≤
        (p.factorial : ℝ) ^ finrank ℚ E * ∏ r, ∏ w : InfinitePlace E,
          L.archFactor a w (x r) ^ w.mult := by
    calc _ ≤ ∏ w : InfinitePlace E, ((p.factorial : ℝ) * ∏ r, L.archFactor a w (x r)) ^ w.mult :=
          prod_le_prod₀ (fun w _ ↦ pow_nonneg ((L.exteriorPower p).archFactor_nonneg _ w _) _)
            fun w _ ↦ pow_le_pow_left₀ ((L.exteriorPower p).archFactor_nonneg _ w _)
              (L.archFactor_exteriorPower_plucker_le_prod a w x) _
      _ = _ := by
          simp_rw [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
            ← prod_pow]
          rw [prod_comm]
  have hfin : ∏ᶠ w : FinitePlace E,
      (L.exteriorPower p).finFactor (a.exteriorPower p) w (plucker p x) ≤
        ∏ r, ∏ᶠ w : FinitePlace E, L.finFactor a w (x r) := by
    rw [← finprod_prod_comm univ (fun w r ↦ L.finFactor a w (x r))
      (fun r _ ↦ L.hasFiniteMulSupport_finFactor a (hx0 r))]
    exact finprod_le_finprod₀ ((L.exteriorPower p).hasFiniteMulSupport_finFactor _ hpx)
      (fun w ↦ (L.exteriorPower p).finFactor_nonneg _ w _)
      (Function.hasFiniteMulSupport_prod _ _ fun r _ ↦ L.hasFiniteMulSupport_finFactor a (hx0 r))
      fun w ↦ L.finFactor_exteriorPower_plucker_le_prod a w x
  calc (L.exteriorPower p).mulHeight (a.exteriorPower p) (plucker p x)
      ≤ ((p.factorial : ℝ) ^ finrank ℚ E * ∏ r, ∏ w : InfinitePlace E,
          L.archFactor a w (x r) ^ w.mult) * ∏ r, ∏ᶠ w : FinitePlace E, L.finFactor a w (x r) :=
        mul_le_mul harch hfin (finprod_nonneg fun w ↦ (L.exteriorPower p).finFactor_nonneg _ w _)
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (prod_nonneg fun r _ ↦
            prod_nonneg fun w _ ↦ pow_nonneg (L.archFactor_nonneg a w _) _))
    _ = _ := by simp only [mulHeight, prod_mul_distrib]; ring

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- **EF13 Lemma 17.1**: `H_{L̂,â}(x_1 ∧ ⋯ ∧ x_p) ≤ p! ∏_r H_{L,a}(x_r)` for independent
`x_1, …, x_p ∈ Ωⁿ`. -/
theorem absMulHeight_exteriorPower_plucker_le {p : ℕ} {x : Fin p → ι → Ω}
    (hx : LinearIndependent Ω x) :
    (L.exteriorPower p).absMulHeight (a.exteriorPower p) (plucker p x) ≤
      p.factorial * ∏ r, L.absMulHeight a (x r) := by
  set z : Fin p × ι → Ω := fun q ↦ x q.1 q.2
  set F := IntermediateField.adjoin K (Set.range z)
  have := Twist.numberField_adjoin_range (K := K) z
  have hmem : ∀ r i, x r i ∈ F := fun r i ↦ IntermediateField.subset_adjoin K _ ⟨(r, i), rfl⟩
  set y : Fin p → ι → F := fun r i ↦ ⟨x r i, hmem r i⟩
  have hxy : (fun r ↦ algebraMap F Ω ∘ y r) = x := rfl
  have hy : LinearIndependent F y := by
    have h1 : LinearIndependent F x := hx.restrict_scalars' F
    exact LinearIndependent.of_comp ((Algebra.linearMap F Ω).compLeft ι) h1
  have hpl : ∀ s, plucker p x s = algebraMap F Ω (plucker p y s) := fun s ↦ by
    rw [← hxy, exteriorPower.plucker_map]
  have hplm : ∀ s, plucker p x s ∈ F := fun s ↦ by rw [hpl s]; exact (plucker p y s).2
  have hd : finrank ℚ F ≠ 0 := finrank_pos.ne'
  rw [absMulHeight_eq_of_mem _ _ hplm]
  simp_rw [fun r ↦ absMulHeight_eq_of_mem (x := x r) L a (hmem r)]
  have hvec : (fun s ↦ (⟨plucker p x s, hplm s⟩ : F)) = plucker p y :=
    funext fun s ↦ Subtype.ext (hpl s)
  have hvec' : ∀ r, (fun i ↦ (⟨x r i, hmem r i⟩ : F)) = y r := fun r ↦ rfl
  rw [hvec]
  simp_rw [hvec']
  have h0 : ∀ r, 0 ≤ L.mulHeight a (y r) := fun r ↦ L.mulHeight_nonneg a _
  calc (L.exteriorPower p).mulHeight (a.exteriorPower p) (plucker p y) ^ ((finrank ℚ F : ℝ))⁻¹
      ≤ ((p.factorial : ℝ) ^ finrank ℚ F * ∏ r, L.mulHeight a (y r)) ^ ((finrank ℚ F : ℝ))⁻¹ :=
        Real.rpow_le_rpow ((L.exteriorPower p).mulHeight_nonneg _ _)
          (L.mulHeight_exteriorPower_plucker_le a hy) (by positivity)
    _ = p.factorial * ∏ r, L.mulHeight a (y r) ^ ((finrank ℚ F : ℝ))⁻¹ := by
        rw [Real.mul_rpow (by positivity) (prod_nonneg fun r _ ↦ h0 r),
          Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hd,
          Real.finsetProd_rpow _ _ fun r _ ↦ h0 r]

/-- **EF13 (17.10)**: the forms of `L̂` have Arakelov height at most `H₂^p`. -/
theorem arakelovFormHeight_exteriorPower_le (p : ℕ) :
    (L.exteriorPower p).arakelovFormHeight ≤ L.arakelovFormHeight ^ p := by
  have h0 : 0 ≤ L.arakelovFormHeight :=
    Real.iSup_nonneg fun _ ↦ (NumberField.arakelovMulHeight_pos _).le
  have key : ∀ (M : Matrix ι ι K), (∀ i, M i ∈ L.forms) → ∀ s,
      NumberField.arakelovMulHeight ((M.compound p) s) ≤ L.arakelovFormHeight ^ p := by
    intro M hM s
    set A : Matrix (Fin p) ι K := Matrix.of fun r ↦ M (Set.powersetCard.ofFinEmbEquiv.symm s r)
    rw [compound_row]
    calc NumberField.arakelovMulHeight (plucker p A.row)
        ≤ ∏ r, NumberField.arakelovMulHeight (A r) :=
          Matrix.arakelovMulHeight_plucker_row_le_prod A
      _ ≤ ∏ _r : Fin p, L.arakelovFormHeight :=
          prod_le_prod₀ (fun r _ ↦ (NumberField.arakelovMulHeight_pos _).le) fun r _ ↦
            L.arakelovMulHeight_le_arakelovFormHeight (hM _)
      _ = L.arakelovFormHeight ^ p := by rw [prod_const, card_univ, Fintype.card_fin]
  refine Real.iSup_le (fun f ↦ ?_) (pow_nonneg h0 p)
  obtain ⟨f, hf⟩ := f
  simp only [forms, Set.Finite.mem_toFinset, formSet, Set.mem_union, Set.mem_ofPred_eq] at hf
  rcases hf with ⟨v, s, rfl⟩ | ⟨v, s, rfl⟩
  · exact key (L.arch v) (L.arch_mem_forms v) s
  · exact key (L.fin v) (L.fin_mem_forms v) s

end FormSystem

end Lemma171

/-! ### The exponent sum of the exterior power -/

section ExponentSum

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

/-- **`α̂ = C(n-1, p-1) α`** (EF13, proof of Lemma 17.2). -/
theorem FormExponent.sum_exteriorPower (c : FormExponent K ι) {p : ℕ} (hp : 1 ≤ p) :
    (c.exteriorPower p).sum = (Fintype.card ι - 1).choose (p - 1) * c.sum := by
  classical
  simp only [FormExponent.sum, c.sum_exteriorPower_arch hp, c.sum_exteriorPower_fin hp, mul_add]
  rw [mul_sum, mul_finsum]

end ExponentSum

/-! ### EF13 Lemma 6.1 -/

section Lemma61

variable {K : Type*} [Field K] [NumberField K]

theorem _root_.Set.powersetCard.exists_ofFinEmbEquiv_symm_eq {α : Type*} [LinearOrder α] {p : ℕ}
    (s : Set.powersetCard α p) {i : α} (hi : i ∈ s.val) :
    ∃ b, Set.powersetCard.ofFinEmbEquiv.symm s b = i :=
  (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).2 hi

/-- The wedges `ĝ_I` of independent `g_1, …, g_n`, moved to `Ω^N` along `e`, are independent. -/
theorem linearIndependent_compound_comp {n N p : ℕ} {Ω : Type*} [Field Ω]
    {G : Matrix (Fin n) (Fin n) Ω} (hG : G.det ≠ 0) (e : Set.powersetCard (Fin n) p ≃ Fin N) :
    LinearIndependent Ω fun s ↦ G.compound p s ∘ e.symm := by
  have hrows : LinearIndependent Ω (G.compound p).row :=
    linearIndependent_row_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2
      (det_compound_ne_zero p hG).isUnit)
  exact hrows.map' (LinearMap.funLeft Ω Ω e.symm)
    (LinearMap.ker_eq_bot.2 (LinearMap.funLeft_injective_of_surjective _ _ _ e.symm.surjective))

/-- **EF13 Lemma 6.1.** Let `G` have independent rows `g_0, …, g_{n-1}` with `g_i ∈ V ⊗ Ω` for
`i < k = dim V`, and `p = n - k`. The span of the wedges `ĝ_I`, `I ≠ {k, …, n-1}`, moved to `Ω^N`
along `e`, is the extension of a subspace of `K^N` with the Arakelov height of `V`. -/
theorem exists_extendPi_span_compound_eq {n N : ℕ} {Ω : Type*} [Field Ω] [Algebra K Ω]
    (G : Matrix (Fin n) (Fin n) Ω) (hG : G.det ≠ 0) (k : Fin n)
    (e : Set.powersetCard (Fin n) (n - k) ≃ Fin N) {V : Submodule K (Fin n → K)}
    (hVk : finrank K V = k) (hGV : ∀ i : Fin n, (i : ℕ) < k → G i ∈ V.extendPi Ω) :
    ∃ W : Submodule K (Fin N → K),
      W.extendPi Ω = span Ω ((fun s ↦ G.compound (n - k) s ∘ e.symm) '' {s | s ≠ topSet k}) ∧
      finrank K W + 1 = N ∧ W.arakelovMulHeight = V.arakelovMulHeight := by
  classical
  set Vp := V.dualAnnihilator.comap (Module.piEquiv (Fin n) K K).toLinearMap
  have hVp : finrank K Vp = (n - k) := by
    have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq V
    have h2 : finrank K Vp = finrank K V.dualAnnihilator := by
      have : Vp = V.dualAnnihilator.map (Module.piEquiv (Fin n) K K).symm.toLinearMap :=
        Submodule.comap_piEquiv_dualAnnihilator_eq_map V
      rw [this]
      exact LinearEquiv.finrank_map_eq _ _
    rw [Module.finrank_fin_fun] at h1
    omega
  set bφ := Module.finBasisOfFinrankEq K Vp hVp
  set φ : Fin (n - k) → Fin n → K := fun a ↦ bφ a
  have hφ : LinearIndependent K φ := bφ.linearIndependent.map' Vp.subtype Vp.ker_subtype
  have hspanφ : span K (Set.range φ) = Vp := by
    rw [show Set.range φ = Vp.subtype '' Set.range bφ from Set.range_comp _ _, ← map_span,
      bφ.span_eq, map_subtype_top]
  have hφV : ∀ a, ∀ y ∈ V, y ⬝ᵥ φ a = 0 := fun a ↦
    Submodule.mem_comap_piEquiv_dualAnnihilator.1 (bφ a).2
  set Φ := plucker (n - k) φ
  have hΦ : Φ ≠ 0 := exteriorPower.plucker_ne_zero hφ
  -- the hyperplane `W = Φ̂^⊥` of `K^N`
  set ψ : Module.Dual K (Fin N → K) := ∑ m, Φ (e.symm m) • LinearMap.proj m
  have hψapp : ∀ x : Fin N → K, ψ x = ∑ m, Φ (e.symm m) * x m := fun x ↦ by
    simp [ψ, LinearMap.sum_apply]
  have hψsingle : ∀ m, ψ (Pi.single m 1) = Φ (e.symm m) := fun m ↦ by
    rw [hψapp]
    simp [Pi.single_apply]
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, Φ s₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hΦ (funext h)
  have hψ0 : ψ ≠ 0 := fun h ↦ hs₀ (by
    have := hψsingle (e s₀)
    rw [h, LinearMap.zero_apply, e.symm_apply_apply] at this
    exact this.symm)
  set W := LinearMap.ker ψ
  have hW := Module.Dual.finrank_ker_add_one_of_ne_zero hψ0
  rw [Module.finrank_fin_fun] at hW
  refine ⟨W, ?_, hW, ?_⟩
  · set ψΩ := FormSystem.dualExtend (Ω := Ω) ψ
    have hψΩ0 : ψΩ ≠ 0 := fun h ↦ hs₀ (by
      have h2 : ψΩ (extendLin Ω (Pi.single (e s₀) 1 : Fin N → K)) =
          algebraMap K Ω (ψ (Pi.single (e s₀) 1)) :=
        FormSystem.dualExtend_extendLin (Ω := Ω) ψ _
      rw [h, LinearMap.zero_apply, hψsingle, e.symm_apply_apply] at h2
      exact (map_eq_zero_iff _ (algebraMap K Ω).injective).1 h2.symm)
    have hZ := Module.Dual.finrank_ker_add_one_of_ne_zero hψΩ0
    rw [Module.finrank_fin_fun] at hZ
    -- `W ⊗ Ω = ker ψ̂`
    have hWZ : W.extendPi Ω = LinearMap.ker ψΩ := by
      refine eq_of_le_of_finrank_eq (span_le.2 ?_) ?_
      · rintro _ ⟨y, hy, rfl⟩
        change ψΩ (extendLin Ω y) = 0
        rw [FormSystem.dualExtend_extendLin, LinearMap.mem_ker.1 hy, map_zero]
      · rw [finrank_extendPi]
        change finrank K (LinearMap.ker ψ) = _
        omega
    -- the wedges lie in `ker ψ̂`
    have hcol : ∀ a, ∀ i : Fin n, (i : ℕ) < k → (algebraMap K Ω ∘ φ a) ⬝ᵥ G i = 0 := by
      intro a i hi
      have hmem := hGV i hi
      refine Submodule.span_induction (p := fun z _ ↦ (algebraMap K Ω ∘ φ a) ⬝ᵥ z = 0)
        ?_ (by simp) (fun x y _ _ hx hy ↦ by rw [dotProduct_add, hx, hy, add_zero])
        (fun t x _ hx ↦ by rw [dotProduct_smul, hx, smul_zero]) hmem
      rintro _ ⟨y, hy, rfl⟩
      rw [extendLin_apply, ← RingHom.map_dotProduct, dotProduct_comm, hφV a y hy, map_zero]
    have hwedge : ∀ s ≠ topSet k, ψΩ (G.compound (n - k) s ∘ e.symm) = 0 := by
      intro s hs
      obtain ⟨i, his, hik⟩ : ∃ i ∈ s.val, (i : ℕ) < k := by
        by_contra h
        push Not at h
        exact hs ((Set.powersetCard.eq_iff_subset).2 fun i hi ↦ (mem_topSet k).2 (h i hi))
      obtain ⟨b₀, hb₀⟩ := Set.powersetCard.exists_ofFinEmbEquiv_symm_eq s his
      rw [FormSystem.dualExtend_apply]
      simp_rw [hψsingle]
      have hsum : ∑ m, algebraMap K Ω (Φ (e.symm m)) * (G.compound (n - k) s ∘ e.symm) m =
          ∑ t, plucker (n - k) (fun a ↦ algebraMap K Ω ∘ φ a) t *
            plucker (n - k) (fun r ↦ G (Set.powersetCard.ofFinEmbEquiv.symm s r)) t := by
        rw [← e.symm.sum_comp]
        refine sum_congr rfl fun t _ ↦ ?_
        rw [Function.comp_apply, compound_row, exteriorPower.plucker_map]
      rw [hsum, exteriorPower.sum_plucker_mul_plucker]
      exact det_eq_zero_of_column_eq_zero b₀ fun a ↦ by
        simp only [of_apply, hb₀]
        exact hcol a i hik
    -- the wedges span a space of dimension `N - 1`
    set T := {s : Set.powersetCard (Fin n) (n - k) | s ≠ topSet k}
    set f : Set.powersetCard (Fin n) (n - k) → Fin N → Ω := fun s ↦ G.compound (n - k) s ∘ e.symm
    have hf : LinearIndependent Ω f := linearIndependent_compound_comp hG e
    have hfT : LinearIndependent Ω (fun s : T ↦ f s) := hf.comp _ Subtype.val_injective
    have hcardT : Fintype.card T = N - 1 := by
      have h1 := Fintype.card_subtype_compl
        (fun s : Set.powersetCard (Fin n) (n - k) ↦ s = topSet k)
      rw [Fintype.card_subtype_eq, Fintype.card_congr e, Fintype.card_fin] at h1
      exact h1
    have hspan : span Ω (f '' T) = LinearMap.ker ψΩ := by
      refine eq_of_le_of_finrank_eq (span_le.2 ?_) ?_
      · rintro _ ⟨s, hs, rfl⟩
        exact hwedge s hs
      · rw [Set.image_eq_range, finrank_span_eq_card hfT, hcardT]
        omega
    rw [hWZ, ← hspan]
  · -- `H(W) = H(span Φ̂) = H(Φ) = H(span φ) = H(V^⊥) = H(V)`
    set B : Matrix (Fin 1) (Fin N) K := Matrix.of fun _ ↦ Φ ∘ e.symm
    have hker : W = LinearMap.ker B.mulVecLin := by
      ext x
      simp only [W, LinearMap.mem_ker, hψapp, Matrix.mulVecLin_apply, funext_iff,
        Fin.forall_fin_one, Matrix.mulVec, dotProduct, B, of_apply, Function.comp_apply,
        Pi.zero_apply]
    have hΦe : Φ ∘ e.symm ≠ 0 := fun h ↦ hs₀ (by simpa using congrFun h (e s₀))
    rw [hker, Matrix.arakelovMulHeight_ker_mulVecLin,
      show Set.range B.row = {Φ ∘ e.symm} from Set.range_const,
      arakelovMulHeight_span_singleton hΦe, NumberField.arakelovMulHeight_comp_equiv,
      ← arakelovMulHeight_span_range hφ, hspanφ,
      Submodule.arakelovMulHeight_comap_piEquiv_dualAnnihilator]

end Lemma61

end NumberField

end
end IntervalSource30

-- Upstream file QuantitativeSubspace/FormFiltrationHeight.lean
section IntervalSource31
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# A height bound for the filtration subspaces

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, Lemmas 17.2, 17.3 and Proposition 17.5.

Let `0 = T_0 < ⋯ < T_r = Ωⁿ` be the filtration of `(L, c)` and `H₂` the largest Arakelov height of
a form of `L`. Prop. 17.5: `H₂(T_l) ≤ H₂^{4ⁿ}` for `0 < l < r`. EF13's proof, followed here: with
`k = dim T_l` and `p = n - k`, Theorem 16.1 gives `T_k(Q) = T_l` and `λ_k(Q)/λ_{k+1}(Q) ≤ Q^{-θ}`
for large `Q`. Take independent `g_1, …, g_n` with `H(g_j) ≤ 2λ_j`. By Lemma 17.1 the `N - 1`
wedges `ĝ_I`, `I ≠ {k+1, …, n}`, have height at most `C ν_top Q^{-θ}` for the exterior power
`(L̂, ĉ)`, `ν_top = λ_{k+1} ⋯ λ_n`, while `λ̂_N ≥ c ν_top` by Prop. 9.2 for `L` and `L̂` (the
products of Lemma 17.2). So the `N - 1`-st infimum of `L̂` is separated from the `N`-th, and
`T̂_{N-1}(Q)` is the span `T̂` of the wedges. Theorem 16.1 for `(L̂, ĉ)` makes `T̂` the member of
dimension `N - 1` of the filtration of `(L̂, ĉ)`, i.e. its destabilizing subspace, and Lemma 17.4
bounds its height by `(H₂^p)^{(N-1)²}`. Lemma 6.1 gives `H₂(T̂) = H₂(T_l)`.

Like Theorem 16.1, the result is conditional on `NumberField.SemistableGap K Ω`, the qualitative
EF13 Theorem 8.1. Heights are relative to `K` (`Submodule.arakelovMulHeight` of the subspace of
`Kⁿ` underlying `T_l`, and `FormSystem.arakelovFormHeight`); the inequality is the same as EF13's
absolute one raised to `[K:ℚ]`.

## Main results

* `NumberField.FormSystem.qHeight_compound_le`: Lemma 17.1 for the reindexed exterior power.
* `NumberField.FormSystem.eventually_isDestabilizing`: a subspace of dimension `N - 1` cut out
  by a gap at the last successive infimum is the destabilizing subspace.
* `NumberField.FormSystem.arakelovMulHeight_le_of_isWeightFiltration`: EF13 Prop. 17.5.

This is milestone Q3.6 of `QuantitativeSubspace/README.md`.
-/



open Module Finset Matrix Filter Submodule
open exteriorPower (plucker)

namespace NumberField.FormSystem

variable {K : Type*} [Field K] [NumberField K] {Ω : Type*} [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω]

/-- **EF13 Lemma 17.1 for the wedges of the rows of `G`**, read in the exterior power moved to
`Ω^N`: `Ĥ(ĝ_s) ≤ p! ∏_{i ∈ s} H(g_i)`. -/
theorem qHeight_compound_le {n N p : ℕ} (L : FormSystem K (Fin n)) (c : FormExponent K (Fin n))
    (e : Set.powersetCard (Fin n) p ≃ Fin N) {Q : ℝ} (hQ : 1 ≤ Q)
    {G : Matrix (Fin n) (Fin n) Ω} (hG : G.det ≠ 0) (s : Set.powersetCard (Fin n) p) :
    ((L.exteriorPower p).reindex e).qHeight ((c.exteriorPower p).reindex e) Q
        (G.compound p s ∘ e.symm) ≤ p.factorial * ∏ i ∈ s.val, L.qHeight c Q (G i) := by
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  rw [qHeight_of_one_le _ _ hQ, qHeight_of_one_le _ _ hQ, FormExponent.weight_reindex,
    absMulHeight_reindex, Function.comp_assoc, e.symm_comp_self, Function.comp_id,
    FormExponent.weight_exteriorPower, compound_row]
  have hrows : LinearIndependent Ω G.row :=
    linearIndependent_row_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hG.isUnit)
  have hx : LinearIndependent Ω fun r ↦ G (Set.powersetCard.ofFinEmbEquiv.symm s r) :=
    hrows.comp _ (Set.powersetCard.ofFinEmbEquiv.symm s).injective
  refine (L.absMulHeight_exteriorPower_plucker_le _ hx).trans (le_of_eq ?_)
  rw [Set.powersetCard.prod_ofFinEmbEquiv_symm s (fun i ↦ L.absMulHeight (c.weight hQ0) (G i))]

/-- `C(n, p) ≥ 2` for `0 < p < n`. -/
theorem _root_.Nat.two_le_choose {n p : ℕ} (hp : 0 < p) (hpn : p < n) : 2 ≤ n.choose p := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.choose_succ_succ']
  have h1 := Nat.choose_pos (n := m) (k := q) (by omega)
  have h2 := Nat.choose_pos (n := m) (k := q + 1) (by omega)
  omega

/-- The member of a filtration of `Ω^N` containing the index `N`: `d_l < N ≤ d_{l+1}`. -/
theorem _root_.Submodule.IsWeightFiltration.exists_finrank_lt_le {N : ℕ}
    {w : Submodule Ω (Fin N → Ω) → ℝ} {r : ℕ} {T : ℕ → Submodule Ω (Fin N → Ω)}
    (hT : IsWeightFiltration w ⊤ r T) (hN : 0 < N) :
    ∃ l < r, finrank Ω (T l) < N ∧ N ≤ finrank Ω (T (l + 1)) := by
  classical
  have hex : ∃ l, N ≤ finrank Ω (T l) :=
    ⟨r, by rw [hT.top, finrank_top, Module.finrank_fin_fun]⟩
  have h0 : Nat.find hex ≠ 0 := fun h ↦ by
    have := Nat.find_spec hex
    rw [h, hT.zero, finrank_bot] at this
    omega
  obtain ⟨l, hl⟩ : ∃ l, Nat.find hex = l + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hlr : l + 1 ≤ r := hl ▸ Nat.find_min' hex (by rw [hT.top, finrank_top,
    Module.finrank_fin_fun])
  refine ⟨l, by omega, not_le.1 (Nat.find_min hex (by omega)), hl ▸ Nat.find_spec hex⟩

variable [IsAlgClosed Ω]

/-- **The destabilizing subspace from a gap in the last infimum** (the end of EF13's proof of
Prop. 17.5): for all large `Q`, a subspace `S ⊆ Ω^N` of dimension `N - 1` spanned by points of
height `≤ β` with `β Q^ε ≤ λ_N(Q)` is the destabilizing subspace of `(L, c)`. Indeed
`T_{N-1}(Q) = S`, and Theorem 16.1 puts `λ_{N-1}` and `λ_N` in different blocks, so `S` is the
member of dimension `N - 1` of the filtration. -/
theorem eventually_isDestabilizing (hgap : SemistableGap K Ω) {N : ℕ} (hN : 2 ≤ N)
    (L : FormSystem K (Fin N)) (c : FormExponent K (Fin N)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q₀, ∀ Q, 1 ≤ Q → Q₀ ≤ Q → ∀ S : Submodule Ω (Fin N → Ω), finrank Ω S + 1 = N →
      ∀ β, 0 < β → S ≤ heightSpace Ω (L.qHeight c Q) β →
        β * Q ^ ε ≤ heightInf Ω (L.qHeight c Q) N →
        IsDestabilizing (L.subspaceWeight (Ω := Ω) c) ⊤ S := by
  classical
  obtain ⟨r, T, hT, -⟩ := L.exists_isWeightFiltration_top (Ω := Ω) c
  obtain ⟨Q₁, hQ₁⟩ := L.eventually_successiveInf c hgap hT (δ := ε / 4) (by positivity)
  obtain ⟨Q₂, hQ₂⟩ := eventually_atTop.1 ((tendsto_rpow_atTop hε).eventually_gt_atTop 2)
  refine ⟨max Q₁ (max Q₂ 2), fun Q hQ1 hQQ S hS β hβ hSβ hβN ↦ ?_⟩
  have hQQ₁ : Q₁ ≤ Q := le_of_max_le_left hQQ
  have hQ2 : 2 < Q ^ ε := hQ₂ Q ((le_max_left _ _).trans ((le_max_right _ _).trans hQQ))
  have hQgt : 1 < Q := by linarith [(le_max_right Q₂ 2).trans ((le_max_right _ _).trans hQQ)]
  have hQ0 : 0 < Q := by linarith
  set h := L.qHeight (Ω := Ω) c Q
  have hh : h = L.absMulHeight (c.weight hQ0) := qHeight_of_one_le L c hQ1
  have hlamN1 : heightInf Ω h (N - 1) ≤ β :=
    heightInf_le hβ.le ((show N - 1 = finrank Ω S by omega) ▸ Submodule.finrank_mono hSβ)
  have h2β : 2 * β < heightInf Ω h N :=
    lt_of_lt_of_le (by rw [mul_comm]; exact mul_lt_mul_of_pos_left hQ2 hβ) hβN
  have hlt : N - 1 < Fintype.card (Fin N) := by rw [Fintype.card_fin]; omega
  have hN1 : N - 1 + 1 = N := by omega
  have h₁ : heightInf Ω h (N - 1) < 2 * β := by linarith
  have h₂ : 2 * β < heightInf Ω h (N - 1 + 1) := by rwa [hN1]
  have hflag : heightFlag Ω h (N - 1) = S := by
    rw [← heightSpace_eq_heightFlag hlt h₁ h₂]
    refine (eq_of_le_of_finrank_eq (hSβ.trans (heightSpace_mono (by linarith))) ?_).symm
    rw [finrank_heightSpace_of_lt hlt h₁ h₂]
    omega
  obtain ⟨l, hlr, hllt, hlle⟩ := hT.exists_finrank_lt_le (by omega)
  have hTn : ∀ j, finrank Ω (T j) ≤ N := fun j ↦ by
    simpa using Submodule.finrank_le (T j)
  have hdim : finrank Ω (T l) = N - 1 := by
    by_contra hne
    have hlt' : finrank Ω (T l) < N - 1 := by omega
    obtain ⟨hb, -⟩ := hQ₁ Q hQ1 hQQ₁ l hlr
    simp only [successiveInf, ← hh] at hb
    set μ := weightSlope (L.subspaceWeight (Ω := Ω) c) (T l) (T (l + 1))
    have hA := (hb (N - 1) hlt' (by omega)).1
    have hB := (hb N (by omega) hlle).2
    have hQe : Q ^ (-μ + ε / 4) = Q ^ (-μ - ε / 4) * Q ^ (ε / 2) := by
      rw [← Real.rpow_add hQ0]
      ring_nf
    have h1 : β * Q ^ ε ≤ β * Q ^ (ε / 2) := by
      calc β * Q ^ ε ≤ heightInf Ω h N := hβN
        _ ≤ Q ^ (-μ - ε / 4) * Q ^ (ε / 2) := hQe ▸ hB
        _ ≤ β * Q ^ (ε / 2) := by gcongr; exact hA.trans hlamN1
    have h2 : Q ^ (ε / 2) < Q ^ ε := Real.rpow_lt_rpow_of_exponent_lt hQgt (by linarith)
    exact (not_le.2 h2) (le_of_mul_le_mul_left h1 hβ)
  have hl0 : l ≠ 0 := fun h0 ↦ by
    rw [h0, hT.zero, finrank_bot] at hdim
    omega
  have hltop : l + 1 = r := by
    by_contra hne
    have hlt := hT.lt (l + 1) (by omega)
    have heq : T (l + 1) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (le_antisymm (by simpa using hTn _) (by simpa using hlle))
    exact (hlt.trans_le (hT.le_top (by omega))).ne (by rw [heq])
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
  obtain ⟨-, hflag₁⟩ := hQ₁ Q hQ1 hQQ₁ j (by omega)
  simp only [infFlag, ← hh] at hflag₁
  rw [hdim, hflag] at hflag₁
  subst hltop
  rw [hflag₁]
  exact hT.isDestabilizing (L.isSupermodularWeight_subspaceWeight c)

/-- **EF13 Proposition 17.5.** Let `0 = T_0 < ⋯ < T_r = Ωⁿ` be the filtration of `(L, c)` and
`0 < l < r`. If `T_l = V ⊗ Ω` with `V ⊆ Kⁿ`, then `H₂(V) ≤ H₂^{4ⁿ}`, `H₂` the largest Arakelov
height of a form of `L` (both relative to `K`). The hypothesis `SemistableGap K Ω` is the
qualitative EF13 Theorem 8.1. -/
theorem arakelovMulHeight_le_of_isWeightFiltration (hgap : SemistableGap K Ω) {n : ℕ}
    (L : FormSystem K (Fin n)) (c : FormExponent K (Fin n)) {r : ℕ}
    {T : ℕ → Submodule Ω (Fin n → Ω)} (hT : IsWeightFiltration (L.subspaceWeight c) ⊤ r T)
    {l : ℕ} (hl0 : 0 < l) (hlr : l < r) {V : Submodule K (Fin n → K)}
    (hV : V.extendPi Ω = T l) : V.arakelovMulHeight ≤ L.arakelovFormHeight ^ (4 ^ n) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  -- dimensions
  set k := finrank Ω (T (m + 1)) with hk_def
  have hTn : ∀ j ≤ r, finrank Ω (T j) ≤ n := fun j _ ↦ by
    have := Submodule.finrank_le (T j)
    rwa [Module.finrank_fin_fun] at this
  have hprev : finrank Ω (T m) < k := Submodule.finrank_lt_finrank_of_lt (hT.lt m (by omega))
  have hnext : k < finrank Ω (T (m + 2)) :=
    Submodule.finrank_lt_finrank_of_lt (hT.lt (m + 1) hlr)
  have hkn : k < n := hnext.trans_le (hTn _ (by omega))
  have hk0 : 0 < k := (Nat.zero_le _).trans_lt hprev
  have hk1 : k + 1 ≤ finrank Ω (T (m + 2)) := hnext
  set kF : Fin n := ⟨k, hkn⟩
  set p := n - k with hp_def
  have hp1 : 1 ≤ p := by omega
  set N := Fintype.card (Set.powersetCard (Fin n) p) with hN_def
  set e : Set.powersetCard (Fin n) p ≃ Fin N := Fintype.equivFin _
  have hNchoose : N = n.choose p := by
    rw [hN_def, ← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hN2 : 2 ≤ N := hNchoose ▸ Nat.two_le_choose (by omega) (by omega)
  -- the exterior power, moved to `Ω^N`
  set L' := (L.exteriorPower p).reindex e
  set c' := (c.exteriorPower p).reindex e
  set N' := (n - 1).choose (p - 1)
  have hsum' : c'.sum = N' * c.sum := by
    rw [FormExponent.sum_reindex, FormExponent.sum_exteriorPower c hp1, Fintype.card_fin]
  -- the slopes of `L` around `T_l`
  set w := L.subspaceWeight (Ω := Ω) c
  set μ₁ := weightSlope w (T m) (T (m + 1))
  set μ₂ := weightSlope w (T (m + 1)) (T (m + 2))
  have hμ : μ₂ < μ₁ := hT.slope_lt m (by omega)
  set g := μ₁ - μ₂
  have hg : 0 < g := by simp only [g]; linarith
  -- Theorem 16.1 for `L` and for `L'`
  obtain ⟨Q₀, hQ₀⟩ := L.eventually_successiveInf c hgap hT (δ := g / 4) (by positivity)
  obtain ⟨B, hB, hBQ⟩ := L'.exists_le_prod_heightInf (Ω := Ω) c'
  obtain ⟨Q₁, hQ₁⟩ := L'.eventually_isDestabilizing hgap hN2 c' (ε := g / 4) (by positivity)
  set C₀ := √2 ^ (n * (n - 1)) * L.absDet
  have hC₀ : 0 < C₀ := mul_pos (pow_pos (by positivity) _) L.absDet_pos
  set C₁ : ℝ := p.factorial * 2 ^ p
  have hC₁ : 0 < C₁ := by positivity
  set c₂ := B / (C₁ ^ (N - 1) * C₀ ^ N')
  have hc₂ : 0 < c₂ := by positivity
  obtain ⟨Q, hQ1, hQQ₀, hQQ₁, hQa, hQc⟩ : ∃ Q : ℝ, 1 ≤ Q ∧ Q₀ ≤ Q ∧ Q₁ ≤ Q ∧
      2 < Q ^ (g / 2) ∧ C₁ / c₂ < Q ^ (g / 4) := by
    have h2 := (tendsto_rpow_atTop (by positivity : 0 < g / 2)).eventually_gt_atTop
    have h4 := (tendsto_rpow_atTop (by positivity : 0 < g / 4)).eventually_gt_atTop
    exact ((eventually_ge_atTop 1).and ((eventually_ge_atTop Q₀).and
      ((eventually_ge_atTop Q₁).and ((h2 2).and (h4 (C₁ / c₂)))))).exists
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ1
  set h := L.qHeight (Ω := Ω) c Q
  set h' := L'.qHeight (Ω := Ω) c' Q
  have hh : h = L.absMulHeight (c.weight hQ0) := qHeight_of_one_le L c hQ1
  have hh' : h' = L'.absMulHeight (c'.weight hQ0) := qHeight_of_one_le L' c' hQ1
  -- the bounds of Theorem 16.1 for `L` at `Q`
  obtain ⟨hb₁, hflag⟩ := hQ₀ Q hQ1 hQQ₀ m (by omega)
  obtain ⟨hb₂, -⟩ := hQ₀ Q hQ1 hQQ₀ (m + 1) hlr
  simp only [successiveInf, infFlag, ← hh] at hb₁ hb₂ hflag
  have hlamk : heightInf Ω h k ≤ Q ^ (-μ₁ + g / 4) := (hb₁ k hprev le_rfl).2
  have hlamk1 : Q ^ (-μ₂ - g / 4) ≤ heightInf Ω h (k + 1) := (hb₂ (k + 1) (by omega) hk1).1
  have hexp : Q ^ (-μ₂ - g / 4) = Q ^ (-μ₁ + g / 4) * Q ^ (g / 2) := by
    rw [← Real.rpow_add hQ0]
    congr 1
    simp only [g]
    ring
  set lam : Fin n → ℝ := fun i ↦ heightInf Ω h (i + 1)
  have hpos : ∀ i, 0 < lam i := fun i ↦ by
    have := L.successiveInf_pos (Ω := Ω) (c.weight hQ0) i
    simpa [lam, hh] using this
  have hmono : Monotone lam := fun i j hij ↦
    heightInf_mono (by simpa using hij) (by simp)
  have hlamk0 : 0 < heightInf Ω h k := by
    have := hpos ⟨k - 1, by omega⟩
    simpa [lam, Nat.sub_add_cancel hk0] using this
  have hgapL : 2 * heightInf Ω h k < heightInf Ω h (k + 1) := by
    calc 2 * heightInf Ω h k ≤ 2 * Q ^ (-μ₁ + g / 4) := by gcongr
      _ < Q ^ (g / 2) * Q ^ (-μ₁ + g / 4) :=
          mul_lt_mul_of_pos_right hQa (Real.rpow_pos_of_pos hQ0 _)
      _ = Q ^ (-μ₂ - g / 4) := by rw [hexp, mul_comm]
      _ ≤ heightInf Ω h (k + 1) := hlamk1
  have hratio : lam ⟨k - 1, by omega⟩ / lam kF ≤ Q ^ (-(g / 2)) := by
    have h1 : lam ⟨k - 1, by omega⟩ = heightInf Ω h k := by
      simp [lam, Nat.sub_add_cancel hk0]
    have h2 : lam kF = heightInf Ω h (k + 1) := rfl
    rw [h1, h2, div_le_iff₀ ((hpos kF).trans_eq h2), Real.rpow_neg hQ0.le]
    calc heightInf Ω h k ≤ Q ^ (-μ₁ + g / 4) := hlamk
      _ = (Q ^ (g / 2))⁻¹ * Q ^ (-μ₂ - g / 4) := by
          have := (Real.rpow_pos_of_pos hQ0 (g / 2)).ne'
          rw [hexp]
          field_simp
      _ ≤ (Q ^ (g / 2))⁻¹ * heightInf Ω h (k + 1) := by gcongr
  -- points `g_j` with `H(g_j) ≤ 2 λ_j`
  obtain ⟨g₀, hg₀, hgb₀⟩ := exists_linearIndependent_le_mul Ω h one_lt_two
    (fun i ↦ by simpa [lam] using hpos (Fin.cast (Fintype.card_fin n) i))
  set G : Matrix (Fin n) (Fin n) Ω := Matrix.of fun i ↦ g₀ (Fin.cast (Fintype.card_fin n).symm i)
  have hGli : LinearIndependent Ω G.row := hg₀.comp _ (Fin.cast_injective _)
  have hGdet : G.det ≠ 0 :=
    ((isUnit_iff_isUnit_det G).1 (linearIndependent_row_iff_isUnit.1 hGli)).ne_zero
  have hGb : ∀ i, h (G i) ≤ 2 * lam i := fun i ↦ by
    change h (g₀ (Fin.cast (Fintype.card_fin n).symm i)) ≤ _
    simpa [lam] using hgb₀ (Fin.cast (Fintype.card_fin n).symm i)
  have hGh0 : ∀ i, 0 ≤ h (G i) := fun i ↦ by
    rw [hh]
    exact L.absMulHeight_nonneg _ _
  -- `g_1, …, g_k` lie in `T_l`
  have hspaceT : heightSpace Ω h (2 * heightInf Ω h k) = T (m + 1) := by
    rw [heightSpace_eq_heightFlag (by simpa using hkn) (by linarith) hgapL]
    exact hflag
  have hGV : ∀ i : Fin n, (i : ℕ) < k → G i ∈ V.extendPi Ω := fun i hi ↦ by
    rw [hV, ← hspaceT]
    refine mem_heightSpace ((hGb i).trans ?_)
    have : lam i ≤ heightInf Ω h k :=
      heightInf_mono (by omega) (by simpa using hkn.le)
    linarith
  have hVk : finrank K V = k := by rw [← finrank_extendPi (Ω := Ω), hV]
  -- Lemma 6.1
  obtain ⟨W, hWspan, hWdim, hWH⟩ := exists_extendPi_span_compound_eq G hGdet kF e hVk hGV
  -- the wedges
  set f : Set.powersetCard (Fin n) p → Fin N → Ω := fun s ↦ G.compound p s ∘ e.symm
  have hf : LinearIndependent Ω f := linearIndependent_compound_comp hGdet e
  set ν : Set.powersetCard (Fin n) p → ℝ := fun s ↦ ∏ i ∈ s.val, lam i
  have hνpos : ∀ s, 0 < ν s := fun s ↦ prod_pos fun i _ ↦ hpos i
  have hwedge : ∀ s, h' (f s) ≤ C₁ * ν s := fun s ↦ by
    refine (qHeight_compound_le L c e hQ1 hGdet s).trans ?_
    calc (p.factorial : ℝ) * ∏ i ∈ s.val, h (G i) ≤ p.factorial * ∏ i ∈ s.val, (2 * lam i) :=
          mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ ↦ hGh0 i) fun i _ ↦ hGb i)
            (Nat.cast_nonneg _)
      _ = C₁ * ν s := by
          rw [prod_mul_distrib, prod_const, Set.powersetCard.card_eq s]
          simp only [C₁, ν]
          ring
  have hh'0 : ∀ y, 0 ≤ h' y := fun y ↦ by
    rw [hh']
    exact L'.absMulHeight_nonneg _ _
  set top := topSet kF
  set β := C₁ * ν top * Q ^ (-(g / 2))
  have hβ : 0 < β := mul_pos (mul_pos hC₁ (hνpos top)) (Real.rpow_pos_of_pos hQ0 _)
  have hwedge' : ∀ s ≠ top, h' (f s) ≤ β := fun s hs ↦ by
    refine (hwedge s).trans ?_
    have h1 := prod_le_prod_topSet_mul (k := kF) hk0 hpos hmono hs
    calc C₁ * ν s ≤ C₁ * (ν top * (lam ⟨k - 1, by omega⟩ / lam kF)) :=
          mul_le_mul_of_nonneg_left h1 hC₁.le
      _ ≤ C₁ * (ν top * Q ^ (-(g / 2))) := by gcongr; exact (hνpos top).le
      _ = β := by simp only [β]; ring
  -- `λ̂_N ≥ c₂ ν_top`, from Prop. 9.2 for `L` and `L'` (the products of Lemma 17.2)
  set S' := univ.filter fun s : Set.powersetCard (Fin n) p ↦ s ≠ top
  have hS'e : S' = univ.erase top := filter_ne' univ top
  have hS' : #S' = N - 1 := by
    rw [hS'e, card_erase_of_mem (mem_univ _), card_univ]
  have hprod_ν : (∏ s ∈ S', ν s) * ν top = (∏ i, lam i) ^ N' := by
    rw [hS'e, prod_erase_mul _ _ (mem_univ _),
      Set.powersetCard.prod_eq_prod_powersetCard (f := fun t ↦ ∏ i ∈ t, lam i),
      Finset.prod_powersetCard_prod hp1, Fintype.card_fin, prod_pow]
  have hsplit : ∀ j : ℕ, 1 ≤ j → ∀ F : ℕ → ℝ,
      ∏ i ∈ range j, F i = (∏ i ∈ range (j - 1), F i) * F (j - 1) := by
    intro j hj F
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp [prod_range_succ]
  have hPiL : ∏ i, lam i ≤ C₀ * Q ^ (-c.sum) := by
    have h1 := prod_heightInf_le' (Ω := Ω) (by omega : n = n - 1 + 1) L c hQ1
    have h2 : ∏ i, lam i = (∏ i ∈ range (n - 1), heightInf Ω h (i + 1)) * heightInf Ω h n := by
      rw [Fin.prod_univ_eq_prod_range (fun i ↦ heightInf Ω h (i + 1)) n,
        hsplit n (by omega), Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [h2]
    simpa [C₀, mul_assoc] using h1
  have hsort := prod_heightInf_le_prod Ω h' f (fun s ↦ hh'0 _) S'
    (hf.linearIndepOn (s := (S' : Set _)))
  rw [hS'] at hsort
  have hB' := hBQ Q hQ1
  have hNsplit : ∏ j ∈ range N, heightInf Ω h' (j + 1) =
      (∏ j ∈ range (N - 1), heightInf Ω h' (j + 1)) * heightInf Ω h' N := by
    rw [hsplit N (by omega), Nat.sub_add_cancel (by omega : 1 ≤ N)]
  have hlamN : c₂ * ν top ≤ heightInf Ω h' N := by
    have hS'b : ∏ s ∈ S', h' (f s) ≤ C₁ ^ (N - 1) * ∏ s ∈ S', ν s := by
      rw [← hS', ← prod_const, ← prod_mul_distrib]
      exact prod_le_prod₀ (fun s _ ↦ hh'0 _) fun s _ ↦ hwedge s
    have hQpow : Q ^ (-c'.sum) = (Q ^ (-c.sum)) ^ N' := by
      rw [hsum', ← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]
      ring_nf
    have hlamN0 : 0 ≤ heightInf Ω h' N := heightInf_nonneg _
    have hlow : B * Q ^ (-c'.sum) * ν top ≤
        C₁ ^ (N - 1) * (C₀ * Q ^ (-c.sum)) ^ N' * heightInf Ω h' N := by
      calc B * Q ^ (-c'.sum) * ν top
          ≤ (∏ j ∈ range (N - 1), heightInf Ω h' (j + 1)) * heightInf Ω h' N * ν top := by
            rw [← hNsplit]
            exact mul_le_mul_of_nonneg_right hB' (hνpos top).le
        _ ≤ (C₁ ^ (N - 1) * ∏ s ∈ S', ν s) * heightInf Ω h' N * ν top := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hsort.trans hS'b)
              (heightInf_nonneg _)) (hνpos top).le
        _ = C₁ ^ (N - 1) * (∏ i, lam i) ^ N' * heightInf Ω h' N := by
            rw [← hprod_ν]
            ring
        _ ≤ C₁ ^ (N - 1) * (C₀ * Q ^ (-c.sum)) ^ N' * heightInf Ω h' N := by
            gcongr
            exact prod_nonneg fun i _ ↦ (hpos i).le
    rw [hQpow, mul_pow] at hlow
    have hq : 0 < (Q ^ (-c.sum)) ^ N' := pow_pos (Real.rpow_pos_of_pos hQ0 _) _
    have hden : 0 < C₁ ^ (N - 1) * C₀ ^ N' := by positivity
    rw [show c₂ * ν top = B * ν top / (C₁ ^ (N - 1) * C₀ ^ N') by simp only [c₂]; ring,
      div_le_iff₀ hden]
    refine le_of_mul_le_mul_right ?_ hq
    calc B * ν top * (Q ^ (-c.sum)) ^ N' = B * (Q ^ (-c.sum)) ^ N' * ν top := by ring
      _ ≤ _ := hlow
      _ = _ := by ring
  -- Theorem 16.1 for `L'`: the span of the wedges is the destabilizing subspace of `(L', c')`
  have hTw_le : W.extendPi Ω ≤ heightSpace Ω h' β := by
    rw [hWspan]
    refine span_le.2 ?_
    rintro _ ⟨s, hs, rfl⟩
    exact mem_heightSpace (hwedge' s hs)
  have hβN : β * Q ^ (g / 4) ≤ heightInf Ω h' N := by
    refine le_trans ?_ hlamN
    have hQg : Q ^ (-(g / 2)) * Q ^ (g / 4) = (Q ^ (g / 4))⁻¹ := by
      rw [← Real.rpow_add hQ0, ← Real.rpow_neg hQ0.le]
      ring_nf
    have hQ4 : 0 < Q ^ (g / 4) := Real.rpow_pos_of_pos hQ0 _
    have hC : C₁ * (Q ^ (g / 4))⁻¹ ≤ c₂ := by
      rw [← div_eq_mul_inv, div_le_iff₀ hQ4]
      rw [div_lt_iff₀ hc₂] at hQc
      linarith
    calc β * Q ^ (g / 4) = C₁ * (Q ^ (g / 4))⁻¹ * ν top := by
          simp only [β]
          rw [mul_assoc, hQg]
          ring
      _ ≤ c₂ * ν top := mul_le_mul_of_nonneg_right hC (hνpos top).le
  have hdimW : finrank Ω (W.extendPi Ω) + 1 = N := by rw [finrank_extendPi]; omega
  have hdest := hQ₁ Q hQ1 hQQ₁ (W.extendPi Ω) hdimW β hβ hTw_le hβN
  have h174 := L'.arakelovMulHeight_le_of_isDestabilizing c' hdest hdimW rfl
  -- the constants
  have hHL : 1 ≤ L.arakelovFormHeight := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact L.one_le_arakelovFormHeight
  have hH' : L'.arakelovFormHeight ≤ L.arakelovFormHeight ^ p :=
    (L.exteriorPower p).arakelovFormHeight_reindex_le e |>.trans
      (L.arakelovFormHeight_exteriorPower_le p)
  have hH'0 : 0 ≤ L'.arakelovFormHeight :=
    Real.iSup_nonneg fun _ ↦ (NumberField.arakelovMulHeight_pos _).le
  have hexp4 : p * ((N - 1) * (N - 1)) ≤ 4 ^ n := by
    have h1 := Nat.mul_choose_sq_le (n := n) (p := p) (by omega)
    rw [← hNchoose] at h1
    calc p * ((N - 1) * (N - 1)) ≤ p * N ^ 2 := by
          rw [sq]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
      _ ≤ 4 ^ n := h1
  rw [← hWH]
  calc W.arakelovMulHeight ≤ L'.arakelovFormHeight ^ ((N - 1) * (N - 1)) := h174
    _ ≤ (L.arakelovFormHeight ^ p) ^ ((N - 1) * (N - 1)) := pow_le_pow_left₀ hH'0 hH' _
    _ = L.arakelovFormHeight ^ (p * ((N - 1) * (N - 1))) := by rw [← pow_mul]
    _ ≤ L.arakelovFormHeight ^ (4 ^ n) := pow_le_pow_right₀ hHL hexp4

end NumberField.FormSystem

end
end IntervalSource31

-- Upstream file QuantitativeSubspace/FormMinorRatio.lean
section IntervalSource32
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.



/-!
# The ratio of the largest to the smallest minor

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, Lemmas 10.1, 10.2 and 18.1.

Let `T ⊆ Ωⁿ` be spanned by the independent columns `g_1, …, g_k ∈ Kⁿ` of `G`, and let `θ` run
through the nonzero minors `det(L_{i_l}(g_j))_{l,j}` of `k` forms of `L` (EF13 (18.1)). Lemma 18.1
bounds `∏_v M_v / m_v`, `M_v` and `m_v` the largest and the smallest `‖θ‖_v`: these are the bounds
for the coefficients `α_ijv` of the induced system on `Ωⁿ / T` (Cramer's rule, EF13 (18.7)).

EF13's proof, followed here: change coordinates so that `L` contains `X_1, …, X_n` (the minors do
not change). Then every maximal minor of `k` forms is a determinant of `n` forms (Lemma 10.1), so
by Cauchy–Binet `∏_v M_v ≤ C(n,k) H_L H₂(T)` (Lemma 10.2), and `∏_v m_v ≥ (∏_v M_v)^{1 - #θ}` by
the product formula. Prop. 17.5 bounds `H₂(T)` by `(√n H_L)^{4ⁿ}`.

Heights are relative to `K` unless named `abs…`. Lemma 18.1 is stated for any member `T_l`,
`0 < l < r`, of the filtration of `(L, c)` (EF13: `T = T(L, c) = T_{r-1}`); it is conditional on
`NumberField.SemistableGap K Ω`, through Prop. 17.5.

## Main results

* `NumberField.mulRatioProd_le`: `∏_v M_v / m_v ≤ (∏_v M_v)^{#θ}` (from EF13 (10.2)).
* `NumberField.FormSystem.plucker_mem_detSet`, `apply_mem_detSet`: EF13 Lemma 10.1.
* `NumberField.FormSystem.mulSupProd_minorSet_le`: EF13 Lemma 10.2, (10.1).
* `NumberField.FormSystem.arakelovFormHeight_le`: `H₂(L_i) ≤ √n H_L` when `L` contains
  `X_1, …, X_n`.
* `NumberField.FormSystem.mulFormHeight_comp_le`, `minorSet_comp`, `isWeightFiltration_comp`:
  the change of coordinates.
* `NumberField.FormSystem.mulRatioProd_minorSet_le`, `mulRatioProd_minorSet_rpow_le`: EF13
  Lemma 18.1, `∏_v M_v / m_v ≤ (2 H_L)^{(4R)ⁿ}`.

This is milestone Q3.7 of `QuantitativeSubspace/README.md`.
-/



open Module Finset Matrix
open exteriorPower (plucker)

namespace NumberField

section Finset

variable {α : Type*} {s : Finset α}

theorem le_iSup_finset (f : α → ℝ) {a : α} (ha : a ∈ s) : f a ≤ ⨆ e : s, f e :=
  Finite.le_ciSup_of_le (f := fun e : s ↦ f e) ⟨a, ha⟩ le_rfl

theorem iInf_finset_le (f : α → ℝ) {a : α} (ha : a ∈ s) : ⨅ e : s, f e ≤ f a :=
  ciInf_le (Finite.bddBelow_range _) (⟨a, ha⟩ : s)

theorem exists_eq_iInf_finset (hs : s.Nonempty) (f : α → ℝ) : ∃ b ∈ s, f b = ⨅ e : s, f e := by
  have : Nonempty s := hs.coe_sort
  obtain ⟨b, hb⟩ := exists_eq_ciInf_of_finite (f := fun e : s ↦ f e)
  exact ⟨b, b.2, hb⟩

theorem iSup_finset_eq_one (hs : s.Nonempty) {f : α → ℝ} (h : ∀ e ∈ s, f e = 1) :
    ⨆ e : s, f e = 1 := by
  have : Nonempty s := hs.coe_sort
  rw [show (fun e : s ↦ f e) = fun _ ↦ 1 from funext fun e ↦ h e e.2, ciSup_const]

theorem iInf_finset_eq_one (hs : s.Nonempty) {f : α → ℝ} (h : ∀ e ∈ s, f e = 1) :
    ⨅ e : s, f e = 1 := by
  have : Nonempty s := hs.coe_sort
  rw [show (fun e : s ↦ f e) = fun _ ↦ 1 from funext fun e ↦ h e e.2, ciInf_const]

end Finset

variable {K : Type*} [Field K] [NumberField K]

/-! ### The ratio `max / min` of a finite set of numbers -/

section Ratio

/-- `max_{θ ∈ s} f(θ) / min_{θ ∈ s} f(θ)`. -/
noncomputable def localRatio (s : Finset K) (f : K → ℝ) : ℝ := (⨆ e : s, f e) / ⨅ e : s, f e

/-- `∏_v max_{θ ∈ s} ‖θ‖_v`, relative to `K`. -/
noncomputable def mulSupProd (s : Finset K) : ℝ :=
  (∏ v : InfinitePlace K, (⨆ e : s, v e) ^ v.mult) * ∏ᶠ v : FinitePlace K, ⨆ e : s, v e

/-- `∏_v M_v / m_v`, `M_v` and `m_v` the largest and the smallest `‖θ‖_v`, `θ ∈ s`, relative to
`K`. -/
noncomputable def mulRatioProd (s : Finset K) : ℝ :=
  (∏ v : InfinitePlace K, localRatio s (fun x ↦ v x) ^ v.mult) *
    ∏ᶠ v : FinitePlace K, localRatio s fun x ↦ v x

variable {s : Finset K}

omit [NumberField K] in
theorem iSup_finset_nonneg (f : AbsoluteValue K ℝ) : 0 ≤ ⨆ e : s, f e :=
  Real.iSup_nonneg fun _ ↦ apply_nonneg _ _

omit [NumberField K] in
theorem iInf_finset_pos (hs : s.Nonempty) (h0 : 0 ∉ s) (f : AbsoluteValue K ℝ) :
    0 < ⨅ e : s, f e := by
  obtain ⟨b, hb, hbe⟩ := exists_eq_iInf_finset hs f
  rw [← hbe]
  exact f.pos fun h ↦ h0 (h ▸ hb)

omit [NumberField K] in
theorem div_le_localRatio (h0 : 0 ∉ s) (f : AbsoluteValue K ℝ) {a b : K} (ha : a ∈ s)
    (hb : b ∈ s) : f a / f b ≤ localRatio s f :=
  div_le_div₀ (iSup_finset_nonneg f) (le_iSup_finset f ha) (iInf_finset_pos ⟨b, hb⟩ h0 f)
    (iInf_finset_le f hb)

omit [NumberField K] in
theorem one_le_localRatio (hs : s.Nonempty) (h0 : 0 ∉ s) (f : AbsoluteValue K ℝ) :
    1 ≤ localRatio s f := by
  obtain ⟨b, hb⟩ := hs
  have := div_le_localRatio h0 f hb hb
  rwa [div_self (f.pos fun h ↦ h0 (h ▸ hb)).ne'] at this

omit [NumberField K] in
theorem localRatio_nonneg (f : AbsoluteValue K ℝ) : 0 ≤ localRatio s f :=
  div_nonneg (iSup_finset_nonneg f) (Real.iInf_nonneg fun _ ↦ apply_nonneg _ _)

omit [NumberField K] in
/-- **The local bound behind EF13 (10.2)**: `M / m ≤ M^{#s} / ‖∏_{θ ∈ s} θ‖`, since
`‖∏ θ‖ ≤ m M^{#s - 1}`. -/
theorem localRatio_le (hs : s.Nonempty) (h0 : 0 ∉ s) (f : AbsoluteValue K ℝ) :
    localRatio s f ≤ (⨆ e : s, f e) ^ #s * f (∏ e ∈ s, e)⁻¹ := by
  classical
  obtain ⟨b, hb, hbe⟩ := exists_eq_iInf_finset hs f
  set M := ⨆ e : s, f e
  have hM : 0 ≤ M := iSup_finset_nonneg f
  have hb0 : 0 < f b := f.pos fun h ↦ h0 (h ▸ hb)
  have hP : (∏ e ∈ s, e) ≠ 0 := prod_ne_zero_iff.2 fun e he h ↦ h0 (h ▸ he)
  have hprod : f (∏ e ∈ s, e) ≤ f b * M ^ (#s - 1) := by
    rw [map_prod, ← mul_prod_erase s _ hb]
    refine mul_le_mul_of_nonneg_left ?_ hb0.le
    rw [← card_erase_of_mem hb, ← prod_const]
    exact prod_le_prod₀ (fun _ _ ↦ apply_nonneg _ _) fun e he ↦
      le_iSup_finset f (mem_of_mem_erase he)
  have hs1 : #s = #s - 1 + 1 := (Nat.sub_add_cancel (card_pos.2 hs)).symm
  rw [localRatio, ← hbe, map_inv₀, ← div_eq_mul_inv, div_le_div_iff₀ hb0 (f.pos hP)]
  calc M * f (∏ e ∈ s, e) ≤ M * (f b * M ^ (#s - 1)) := mul_le_mul_of_nonneg_left hprod hM
    _ = M ^ #s * f b := by
      conv_rhs => rw [hs1, pow_succ']
      ring

/-- At almost all finite places every `θ ∈ s` has absolute value `1`. -/
theorem finite_setOf_exists_ne_one (h0 : 0 ∉ s) :
    {v : FinitePlace K | ∃ e ∈ s, v e ≠ 1}.Finite := by
  refine (s.finite_toSet.biUnion fun e he ↦ FinitePlace.hasFiniteMulSupport
    (fun h ↦ h0 (h ▸ he))).subset fun v ⟨e, he, hv⟩ ↦ Set.mem_biUnion he hv

theorem hasFiniteMulSupport_iSup_finset (hs : s.Nonempty) (h0 : 0 ∉ s) :
    (fun v : FinitePlace K ↦ ⨆ e : s, v e).HasFiniteMulSupport :=
  (finite_setOf_exists_ne_one h0).subset fun v hv ↦ by
    by_contra h
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_not] at h
    exact hv (iSup_finset_eq_one hs h)

theorem hasFiniteMulSupport_localRatio (hs : s.Nonempty) (h0 : 0 ∉ s) :
    (fun v : FinitePlace K ↦ localRatio s fun x ↦ v x).HasFiniteMulSupport :=
  (finite_setOf_exists_ne_one h0).subset fun v hv ↦ by
    by_contra h
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_not] at h
    refine hv ?_
    change localRatio s (fun x ↦ v x) = 1
    rw [localRatio, iSup_finset_eq_one hs h, iInf_finset_eq_one hs h, div_one]

/-- A product over all places of local bounds `f_v ≤ g_v`. -/
theorem prod_places_le {f g : InfinitePlace K → ℝ} {f' g' : FinitePlace K → ℝ}
    (hf : ∀ v, 0 ≤ f v) (hf' : ∀ v, 0 ≤ f' v) (hfs : f'.HasFiniteMulSupport)
    (hgs : g'.HasFiniteMulSupport) (h : ∀ v, f v ≤ g v) (h' : ∀ v, f' v ≤ g' v) :
    (∏ v, f v ^ v.mult) * ∏ᶠ v, f' v ≤ (∏ v, g v ^ v.mult) * ∏ᶠ v, g' v :=
  mul_le_mul (Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (hf v) _)
      fun v _ ↦ pow_le_pow_left₀ (hf v) (h v) _)
    (Twist.finprod_le_finprod_of_nonneg hfs hgs hf' h')
    (finprod_nonneg hf') (Finset.prod_nonneg fun v _ ↦ pow_nonneg ((hf v).trans (h v)) _)

theorem one_le_mulRatioProd (hs : s.Nonempty) (h0 : 0 ∉ s) : 1 ≤ mulRatioProd s := by
  have h := prod_places_le (f := fun _ ↦ 1) (f' := fun _ ↦ 1)
    (g := fun v : InfinitePlace K ↦ localRatio s fun x ↦ v x)
    (g' := fun v : FinitePlace K ↦ localRatio s fun x ↦ v x) (fun _ ↦ zero_le_one)
    (fun _ ↦ zero_le_one) (by simp [Function.HasFiniteMulSupport])
    (hasFiniteMulSupport_localRatio hs h0) (fun v ↦ one_le_localRatio hs h0 v.1)
    (fun v ↦ one_le_localRatio hs h0 v.1)
  rw [mulRatioProd]
  simpa using h

/-- **EF13 (10.2)**, in the form used for Lemma 18.1: `∏_v M_v / m_v ≤ (∏_v M_v)^{#s}`, by the
product formula for `∏_{θ ∈ s} θ`. -/
theorem mulRatioProd_le (hs : s.Nonempty) (h0 : 0 ∉ s) :
    mulRatioProd s ≤ mulSupProd s ^ #s := by
  set P := ∏ e ∈ s, e
  have hP : P ≠ 0 := prod_ne_zero_iff.2 fun e he h ↦ h0 (h ▸ he)
  have hprod := prod_abs_eq_one (inv_ne_zero hP)
  have hM := hasFiniteMulSupport_iSup_finset hs h0
  have hPs := FinitePlace.hasFiniteMulSupport (inv_ne_zero hP)
  have hMp : (fun v : FinitePlace K ↦ (⨆ e : s, v e) ^ #s).HasFiniteMulSupport :=
    hM.subset fun v hv h ↦ hv (by simp only [h, one_pow])
  have hMP : (fun v : FinitePlace K ↦ (⨆ e : s, v e) ^ #s * v P⁻¹).HasFiniteMulSupport :=
    (hMp.union hPs).subset (Function.mulSupport_mul _ _)
  calc mulRatioProd s
      ≤ (∏ v : InfinitePlace K, ((⨆ e : s, v e) ^ #s * v P⁻¹) ^ v.mult) *
          ∏ᶠ v : FinitePlace K, (⨆ e : s, v e) ^ #s * v P⁻¹ :=
        prod_places_le (fun v ↦ localRatio_nonneg v.1) (fun v ↦ localRatio_nonneg v.1)
          (hasFiniteMulSupport_localRatio hs h0)
          hMP (fun v ↦ localRatio_le hs h0 v.1)
          (fun v ↦ localRatio_le hs h0 v.1)
    _ = mulSupProd s ^ #s * ((∏ w : InfinitePlace K, w P⁻¹ ^ w.mult) *
          ∏ᶠ w : FinitePlace K, w P⁻¹) := by
        have h1 : ∏ v : InfinitePlace K, ((⨆ e : s, v e) ^ #s * v P⁻¹) ^ v.mult =
            (∏ v : InfinitePlace K, (⨆ e : s, v e) ^ v.mult) ^ #s *
              ∏ v : InfinitePlace K, v P⁻¹ ^ v.mult := by
          rw [← prod_pow, ← prod_mul_distrib]
          refine prod_congr rfl fun v _ ↦ ?_
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm #s]
        rw [mulSupProd, h1, finprod_mul_distrib hMp hPs,
          ← finprod_pow hM]
        ring
    _ = mulSupProd s ^ #s := by rw [hprod, mul_one]

/-- `v ↦ max_t ‖c_t‖_v` is `1` at almost all finite places. -/
theorem hasFiniteMulSupport_iSup_apply {τ : Type*} [Finite τ] {c : τ → K} (hc : c ≠ 0) :
    (fun v : FinitePlace K ↦ ⨆ t, v (c t)).HasFiniteMulSupport := by
  refine (Set.finite_iUnion fun j : {j // c j ≠ 0} ↦
    FinitePlace.hasFiniteMulSupport j.2).subset fun v hv ↦ ?_
  by_contra hni
  simp only [Set.mem_iUnion, not_exists, Function.mem_mulSupport, not_not] at hni
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
  have : Nonempty τ := ⟨i⟩
  refine hv (le_antisymm (ciSup_le fun j ↦ ?_) ?_)
  · rcases eq_or_ne (c j) 0 with h | h
    · rw [h, map_zero]
      exact zero_le_one
    · exact (hni ⟨j, h⟩).le
  · exact (hni ⟨i, hi⟩).symm.le.trans (Finite.le_ciSup_of_le (f := fun t ↦ v (c t)) i le_rfl)

end Ratio

/-! ### The minors `θ` (EF13 Lemmas 10.1, 10.2) -/

namespace FormSystem

variable {n : ℕ} (L : FormSystem K (Fin n))

/-- **`L` contains `X_1, …, X_n`** (EF13 §10): every coordinate form is a form of `L`. -/
def HasUnitForms : Prop := ∀ i, (Pi.single i 1 : Fin n → K) ∈ L.forms

open scoped Classical in
/-- **The nonzero minors `θ` of EF13 (18.1)**: `det(L_{i_l}(g_j))_{l,j}` over the `k`-tuples
`L_{i_1}, …, L_{i_k}` of forms of `L`, `g_1, …, g_k` the columns of `G`. -/
noncomputable def minorSet {k : ℕ} (G : Matrix (Fin n) (Fin k) K) : Finset K :=
  ((Fintype.piFinset fun _ : Fin k ↦ L.forms).image fun B ↦ (Matrix.of B * G).det).filter (· ≠ 0)

variable {k : ℕ} {G : Matrix (Fin n) (Fin k) K}

theorem zero_notMem_minorSet : 0 ∉ L.minorSet G := by
  classical
  intro h
  exact (mem_filter.1 h).2 rfl

theorem det_mem_minorSet {B : Fin k → Fin n → K} (hB : ∀ s, B s ∈ L.forms)
    (h : (Matrix.of B * G).det ≠ 0) : (Matrix.of B * G).det ∈ L.minorSet G := by
  classical
  exact mem_filter.2 ⟨mem_image.2 ⟨B, Fintype.mem_piFinset.2 hB, rfl⟩, h⟩

theorem exists_of_mem_minorSet {θ : K} (h : θ ∈ L.minorSet G) :
    ∃ B : Fin k → Fin n → K, (∀ s, B s ∈ L.forms) ∧ (Matrix.of B * G).det = θ := by
  classical
  obtain ⟨B, hB, rfl⟩ := mem_image.1 (mem_filter.1 h).1
  exact ⟨B, Fintype.mem_piFinset.1 hB, rfl⟩

theorem minorSet_nonempty (hG : LinearIndependent K G.col) : (L.minorSet G).Nonempty := by
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace K) := inferInstance
  have hA : Function.Injective (L.arch v₀).mulVec := Matrix.mulVec_injective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit (L.arch_det_ne_zero v₀)))
  have hM : Function.Injective (L.arch v₀ * G).mulVec := fun x y hxy ↦ by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hxy
    exact Matrix.mulVec_injective_iff.2 hG (hA hxy)
  obtain ⟨σ, hσ⟩ := Matrix.exists_submatrix_det_ne_zero _ hM
  rw [Splitting.submatrix_mul_left] at hσ
  exact ⟨_, L.det_mem_minorSet (B := fun s ↦ L.arch v₀ (σ s)) (fun s ↦ L.arch_mem_forms v₀ _) hσ⟩

/-- **EF13 Lemma 10.1**: if `L` contains `X_1, …, X_n`, every maximal minor of `k` forms of `L`
is a determinant of `n` forms of `L`. -/
theorem plucker_mem_detSet (hL : L.HasUnitForms) {B : Fin k → Fin n → K}
    (hB : ∀ s, B s ∈ L.forms) (J : Set.powersetCard (Fin n) k) : plucker k B J ∈ L.detSet := by
  classical
  have hJ := Set.powersetCard.card_eq J
  have hc : #(J : Finset (Fin n))ᶜ = n - k := by rw [card_compl, Fintype.card_fin, hJ]
  set σ := finSumEquivOfFinset hJ hc
  set N : Fin n → Fin n → K := fun i ↦ Sum.elim B (fun t ↦ Pi.single (σ (Sum.inr t)) 1) (σ.symm i)
  have hN : N ∈ Fintype.piFinset fun _ ↦ L.forms := Fintype.mem_piFinset.2 fun i ↦ by
    simp only [N]
    rcases σ.symm i with s | t
    · exact hB s
    · exact hL _
  have hblk : (Matrix.of N).submatrix σ σ = fromBlocks
      ((Matrix.of B).submatrix id ((J : Finset (Fin n)).orderEmbOfFin hJ))
      (Matrix.of fun s t ↦ B s (σ (Sum.inr t))) 0 1 := by
    ext (s | t) (s' | t')
    · simp only [N, submatrix_apply, of_apply, Equiv.symm_apply_apply, Sum.elim_inl,
        fromBlocks_apply₁₁, id]
      rfl
    · simp [N]
    · simp only [submatrix_apply, of_apply, N, Equiv.symm_apply_apply, Sum.elim_inr,
        fromBlocks_apply₂₁, Matrix.zero_apply]
      exact Pi.single_eq_of_ne (fun h ↦ by simpa using σ.injective h) _
    · simp only [submatrix_apply, of_apply, N, Equiv.symm_apply_apply, Sum.elim_inr,
        fromBlocks_apply₂₂, Matrix.one_apply, Pi.single_apply, σ.injective.eq_iff, Sum.inr.injEq,
        eq_comm (a := t)]
  have hdet : (Matrix.of N).det = plucker k B J := by
    rw [← det_submatrix_equiv_self σ, hblk, det_fromBlocks_zero₂₁, det_one, mul_one,
      ← Matrix.plucker_row_eq_det_submatrix]
    rfl
  exact hdet ▸ mem_image.2 ⟨N, hN, rfl⟩

/-- **EF13 Lemma 10.1** for the coefficients: if `L` contains `X_1, …, X_n`, every coefficient of
a form of `L` is a determinant of `n` forms of `L`. -/
theorem apply_mem_detSet (hL : L.HasUnitForms) {f : Fin n → K} (hf : f ∈ L.forms) (j : Fin n) :
    f j ∈ L.detSet := by
  have h := L.plucker_mem_detSet hL (B := ![f]) (fun _ ↦ by simpa using hf)
    (Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono (fun _ : Fin 1 ↦ j)
      fun a b h ↦ absurd h (by rw [Subsingleton.elim a b]; exact lt_irrefl b)))
  rw [exteriorPower.plucker_apply] at h
  simp only [Equiv.symm_apply_apply, det_unique, Fin.default_eq_zero] at h
  exact h

theorem rpow_mult_div_two {x : ℝ} (hx : 0 ≤ x) (m : ℕ) : x ^ ((m : ℝ) / 2) = √x ^ m := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  ring_nf

/-- The Arakelov height of a form of a system containing `X_1, …, X_n` is at most
`√n^{[K:ℚ]} H_L`, relative to `K` (EF13 §18: `H₂(L_i) ≤ √n H_L`). -/
theorem arakelovFormHeight_le (hn : 0 < n) (hL : L.HasUnitForms) :
    L.arakelovFormHeight ≤ √n ^ finrank ℚ K * L.mulFormHeight := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hH := L.one_le_mulFormHeight
  have hsn : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hR : 1 ≤ √n ^ finrank ℚ K * L.mulFormHeight :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hsn) hH
  refine Real.iSup_le (fun f ↦ ?_) (zero_le_one.trans hR)
  by_cases hf : (f : Fin n → K) = 0
  · rw [hf, NumberField.arakelovMulHeight_zero]
    exact hR
  rw [NumberField.arakelovMulHeight_eq hf]
  have hmem : ∀ j, (f : Fin n → K) j ∈ L.detSet := L.apply_mem_detSet hL f.2
  have harch : ∀ v : InfinitePlace K,
      √(∑ i, v ((f : Fin n → K) i) ^ 2) ≤ √n * ⨆ e : L.detSet, v e := fun v ↦ by
    have hD : 0 ≤ ⨆ e : L.detSet, v e := L.iSup_detSet_nonneg v.1
    rw [← Real.sqrt_sq hD, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i, v ((f : Fin n → K) i) ^ 2 ≤ ∑ _i : Fin n, (⨆ e : L.detSet, v e) ^ 2 :=
          sum_le_sum fun i _ ↦ pow_le_pow_left₀ (apply_nonneg _ _)
            (L.le_iSup_detSet _ (hmem i)) 2
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfin : ∀ v : FinitePlace K, (⨆ i, v ((f : Fin n → K) i)) ≤ ⨆ e : L.detSet, v e :=
    fun v ↦ ciSup_le fun i ↦ L.le_iSup_detSet _ (hmem i)
  have h := prod_places_le (fun v ↦ Real.sqrt_nonneg _)
    (fun v ↦ Real.iSup_nonneg fun i ↦ apply_nonneg _ _)
    (hasFiniteMulSupport_iSup_apply hf) L.hasFiniteMulSupport_iSup_detSet harch hfin
  simp only [← rpow_mult_div_two (sum_nonneg fun i _ ↦ sq_nonneg _)] at h
  refine h.trans_eq ?_
  rw [mulFormHeight]
  simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  ring

open scoped Classical in
/-- **EF13 Lemma 10.2, (10.1)**, relative to `K`: if `L` contains `X_1, …, X_n` and the columns
of `G` are independent, `∏_v max_θ ‖θ‖_v ≤ C(n,k)^{[K:ℚ]} H_L H₂(V)`, `V` the span of the
columns. -/
theorem mulSupProd_minorSet_le (hL : L.HasUnitForms) (hk : k ≤ n)
    (hG : LinearIndependent K G.col) :
    mulSupProd (L.minorSet G) ≤ (n.choose k : ℝ) ^ finrank ℚ K * L.mulFormHeight *
      (Submodule.span K (Set.range G.col)).arakelovMulHeight := by
  set p := plucker k G.col
  have hp : p ≠ 0 := exteriorPower.plucker_ne_zero hG
  have hJ : Fintype.card (Set.powersetCard (Fin n) k) = n.choose k := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hJne : Nonempty (Set.powersetCard (Fin n) k) :=
    Fintype.card_pos_iff.1 (hJ ▸ Nat.choose_pos hk)
  have hθ : ∀ θ ∈ L.minorSet G, ∃ B : Fin k → Fin n → K, (∀ s, B s ∈ L.forms) ∧
      θ = ∑ J, plucker k B J * p J := fun θ hθ ↦ by
    obtain ⟨B, hB, rfl⟩ := L.exists_of_mem_minorSet hθ
    exact ⟨B, hB, Matrix.det_mul_eq_sum_plucker _ _⟩
  have harch : ∀ v : InfinitePlace K, (⨆ e : L.minorSet G, v e) ≤
      n.choose k * (⨆ e : L.detSet, v e) * √(∑ J, v (p J) ^ 2) := fun v ↦ by
    have hD : 0 ≤ ⨆ e : L.detSet, v e := L.iSup_detSet_nonneg v.1
    refine Real.iSup_le (fun θ ↦ ?_) (by positivity)
    obtain ⟨B, hB, hθB⟩ := hθ θ θ.2
    rw [hθB]
    have hle : ∀ J, v (p J) ≤ √(∑ J, v (p J) ^ 2) := fun J ↦
      Real.le_sqrt_of_sq_le (single_le_sum (f := fun J ↦ v (p J) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (mem_univ J))
    calc v (∑ J, plucker k B J * p J) ≤ ∑ J, v (plucker k B J * p J) := AbsoluteValue.sum_le _ _ _
      _ ≤ ∑ _J : Set.powersetCard (Fin n) k, (⨆ e : L.detSet, v e) * √(∑ J, v (p J) ^ 2) :=
          sum_le_sum fun J _ ↦ by
            rw [map_mul]
            exact mul_le_mul (L.le_iSup_detSet _ (L.plucker_mem_detSet hL hB J)) (hle J)
              (apply_nonneg _ _) hD
      _ = _ := by rw [sum_const, card_univ, hJ, nsmul_eq_mul, mul_assoc]
  have hfin : ∀ v : FinitePlace K, (⨆ e : L.minorSet G, v e) ≤
      (⨆ e : L.detSet, v e) * ⨆ J, v (p J) := fun v ↦ by
    have hD : 0 ≤ ⨆ e : L.detSet, v e := L.iSup_detSet_nonneg v.1
    refine Real.iSup_le (fun θ ↦ ?_)
      (mul_nonneg hD (Real.iSup_nonneg fun _ ↦ apply_nonneg _ _))
    obtain ⟨B, hB, hθB⟩ := hθ θ θ.2
    rw [hθB]
    have hna : IsNonarchimedean (v ·) := FinitePlace.add_le v
    obtain ⟨J, -, hJ'⟩ := hna.finset_image_add_of_nonempty
      (fun J ↦ plucker k B J * p J) univ_nonempty
    refine hJ'.trans ?_
    rw [map_mul]
    exact mul_le_mul (L.le_iSup_detSet _ (L.plucker_mem_detSet hL hB J))
      (Finite.le_ciSup_of_le (f := fun J ↦ v (p J)) J le_rfl) (apply_nonneg _ _) hD
  have hMf := hasFiniteMulSupport_iSup_apply hp
  have hDf := L.hasFiniteMulSupport_iSup_detSet
  have h := prod_places_le (fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
    (fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
    (hasFiniteMulSupport_iSup_finset (L.minorSet_nonempty hG) L.zero_notMem_minorSet)
    ((hDf.union hMf).subset (Function.mulSupport_mul _ _)) harch hfin
  refine h.trans_eq ?_
  rw [Submodule.arakelovMulHeight_span_range hG, NumberField.arakelovMulHeight_eq hp,
    mulFormHeight, finprod_mul_distrib hDf hMf]
  simp only [← rpow_mult_div_two (sum_nonneg fun i _ ↦ sq_nonneg _), mul_pow, prod_mul_distrib,
    prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  ring

/-! ### Change of coordinates -/

section Comp

variable (P : Matrix (Fin n) (Fin n) K) (hP : P.det ≠ 0)

omit [NumberField K] in
theorem row_mul_apply (A : Matrix (Fin n) (Fin n) K) (i : Fin n) : (A * P) i = A i ᵥ* P := by
  funext j
  simp [Matrix.mul_apply, vecMul, dotProduct]

theorem exists_of_mem_forms_comp {f : Fin n → K} (hf : f ∈ (L.comp P hP).forms) :
    ∃ g ∈ L.forms, f = g ᵥ* P := by
  rcases (L.comp P hP).finite_formSet.mem_toFinset.1 hf with ⟨v, i, rfl⟩ | ⟨v, i, rfl⟩
  · exact ⟨_, L.arch_mem_forms v i, row_mul_apply P (L.arch v) i⟩
  · exact ⟨_, L.fin_mem_forms v i, row_mul_apply P (L.fin v) i⟩

theorem vecMul_mem_forms_comp {g : Fin n → K} (hg : g ∈ L.forms) :
    g ᵥ* P ∈ (L.comp P hP).forms := by
  rcases L.finite_formSet.mem_toFinset.1 hg with ⟨v, i, rfl⟩ | ⟨v, i, rfl⟩
  · rw [← row_mul_apply]
    exact (L.comp P hP).arch_mem_forms v i
  · rw [← row_mul_apply]
    exact (L.comp P hP).fin_mem_forms v i

omit [NumberField K] in
theorem of_vecMul {k : ℕ} (B : Fin k → Fin n → K) :
    Matrix.of (fun s ↦ B s ᵥ* P) = Matrix.of B * P := by
  ext s j
  simp [Matrix.mul_apply, vecMul, dotProduct]

/-- `H_{L ∘ P} ≤ H_L` (in fact `=`, EF13 Lemma 7.3 (iv)), by the product formula for `det P`. -/
theorem mulFormHeight_comp_le : (L.comp P hP).mulFormHeight ≤ L.mulFormHeight := by
  classical
  have hdet : ∀ e ∈ (L.comp P hP).detSet, ∃ d ∈ L.detSet, e = d * P.det := fun e he ↦ by
    obtain ⟨M, hM, rfl⟩ := mem_image.1 he
    have hM' : ∀ i, ∃ g ∈ L.forms, M i = g ᵥ* P := fun i ↦
      L.exists_of_mem_forms_comp P hP (Fintype.mem_piFinset.1 hM i)
    choose g hg hgM using hM'
    refine ⟨(Matrix.of g).det, mem_image.2 ⟨g, Fintype.mem_piFinset.2 hg, rfl⟩, ?_⟩
    rw [show M = fun i ↦ g i ᵥ* P from funext hgM, of_vecMul, det_mul]
  have hloc : ∀ f : AbsoluteValue K ℝ, (⨆ e : (L.comp P hP).detSet, f e) ≤
      (⨆ e : L.detSet, f e) * f P.det := fun f ↦ by
    refine Real.iSup_le (fun e ↦ ?_) (mul_nonneg (L.iSup_detSet_nonneg f) (apply_nonneg _ _))
    obtain ⟨d, hd, hde⟩ := hdet e e.2
    rw [hde, map_mul]
    exact mul_le_mul_of_nonneg_right (L.le_iSup_detSet _ hd) (apply_nonneg _ _)
  have hDf := L.hasFiniteMulSupport_iSup_detSet
  have hPf := FinitePlace.hasFiniteMulSupport hP
  have h := prod_places_le (f := fun v : InfinitePlace K ↦ ⨆ e : (L.comp P hP).detSet, v e)
    (g := fun v : InfinitePlace K ↦ (⨆ e : L.detSet, v e) * v P.det)
    (f' := fun v : FinitePlace K ↦ ⨆ e : (L.comp P hP).detSet, v e)
    (g' := fun v : FinitePlace K ↦ (⨆ e : L.detSet, v e) * v P.det)
    (fun v ↦ (L.comp P hP).iSup_detSet_nonneg v.1)
    (fun v ↦ (L.comp P hP).iSup_detSet_nonneg v.1)
    (L.comp P hP).hasFiniteMulSupport_iSup_detSet
    ((hDf.union hPf).subset (Function.mulSupport_mul _ _)) (fun v ↦ hloc v.1) fun v ↦ hloc v.1
  refine h.trans_eq ?_
  rw [mulFormHeight, finprod_mul_distrib hDf hPf]
  simp only [mul_pow, prod_mul_distrib]
  have := prod_abs_eq_one hP
  calc _ = ((∏ v : InfinitePlace K, (⨆ e : L.detSet, v e) ^ v.mult) *
        ∏ᶠ v : FinitePlace K, ⨆ e : L.detSet, v e) *
        ((∏ w : InfinitePlace K, w P.det ^ w.mult) * ∏ᶠ w : FinitePlace K, w P.det) := by ring
    _ = _ := by rw [this, mul_one]

theorem minorSet_comp {k : ℕ} (G : Matrix (Fin n) (Fin k) K) :
    (L.comp P hP).minorSet (P⁻¹ * G) = L.minorSet G := by
  have hPP : P * P⁻¹ = 1 := mul_nonsing_inv P (Ne.isUnit hP)
  have hmul : ∀ B : Fin k → Fin n → K,
      Matrix.of (fun s ↦ B s ᵥ* P) * (P⁻¹ * G) = Matrix.of B * G := fun B ↦ by
    rw [of_vecMul, Matrix.mul_assoc, ← Matrix.mul_assoc P, hPP, Matrix.one_mul]
  ext θ
  constructor
  · intro h
    obtain ⟨B', hB', hθ⟩ := (L.comp P hP).exists_of_mem_minorSet h
    have hB'' : ∀ s, ∃ g ∈ L.forms, B' s = g ᵥ* P := fun s ↦
      L.exists_of_mem_forms_comp P hP (hB' s)
    choose g hg hgB using hB''
    rw [show B' = fun s ↦ g s ᵥ* P from funext hgB, hmul] at hθ
    have hθ0 : θ ≠ 0 := fun h0 ↦ (L.comp P hP).zero_notMem_minorSet (h0 ▸ h)
    rw [← hθ]
    exact L.det_mem_minorSet hg (hθ ▸ hθ0)
  · intro h
    obtain ⟨B, hB, hθ⟩ := L.exists_of_mem_minorSet h
    have := (L.comp P hP).det_mem_minorSet (G := P⁻¹ * G) (B := fun s ↦ B s ᵥ* P)
      (fun s ↦ L.vecMul_mem_forms_comp P hP (hB s))
      (by rw [hmul, hθ]; exact fun h0 ↦ L.zero_notMem_minorSet (h0 ▸ h))
    rwa [hmul, hθ] at this

section Filtration

variable {Ω : Type*} [Field Ω] [Algebra K Ω]

omit [NumberField K] in
theorem map_mulVec_extendLin (M : Matrix (Fin n) (Fin n) K) (y : Fin n → K) :
    M.map (algebraMap K Ω) *ᵥ Submodule.extendLin Ω y = Submodule.extendLin Ω (M *ᵥ y) := by
  funext i
  simp [Submodule.extendLin_apply, mulVec, dotProduct]

omit [NumberField K] in
theorem symm_compEquiv_extendLin (y : Fin n → K) :
    (compEquiv (Ω := Ω) P hP).symm (Submodule.extendLin Ω y) =
      Submodule.extendLin Ω (P⁻¹ *ᵥ y) := by
  rw [LinearEquiv.symm_apply_eq, compEquiv_apply, map_mulVec_extendLin, mulVec_mulVec,
    mul_nonsing_inv P (Ne.isUnit hP), one_mulVec]

omit [NumberField K] in
theorem col_mul_eq {k : ℕ} (M : Matrix (Fin n) (Fin n) K) (G : Matrix (Fin n) (Fin k) K)
    (j : Fin k) : (M * G).col j = M *ᵥ G.col j := by
  funext i
  simp [Matrix.mul_apply, mulVec, dotProduct]

omit [NumberField K] in
/-- The columns of `P⁻¹ G` span `P⁻¹ (V ⊗ Ω)`. -/
theorem extendPi_span_col_inv_mul {k : ℕ} (G : Matrix (Fin n) (Fin k) K) :
    (Submodule.span K (Set.range (P⁻¹ * G).col)).extendPi Ω =
      ((Submodule.span K (Set.range G.col)).extendPi Ω).map
        (compEquiv (Ω := Ω) P hP).symm.toLinearMap := by
  rw [Submodule.extendPi_span, Submodule.extendPi_span, Submodule.map_span]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, LinearEquiv.coe_coe,
    symm_compEquiv_extendLin, col_mul_eq]

omit [NumberField K] in
include hP in
theorem linearIndependent_col_inv_mul {k : ℕ} {G : Matrix (Fin n) (Fin k) K}
    (hG : LinearIndependent K G.col) : LinearIndependent K (P⁻¹ * G).col := by
  rw [← Matrix.mulVec_injective_iff] at hG ⊢
  have hP' : Function.Injective P⁻¹.mulVec := Matrix.mulVec_injective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2
      (by rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact (Ne.isUnit hP).inv))
  intro x y hxy
  rw [← mulVec_mulVec, ← mulVec_mulVec] at hxy
  exact hG (hP' hxy)

/-- The filtration of `L ∘ P` is `P⁻¹` applied to that of `L` (EF13 Lemma 7.3 (iii)). -/
theorem isWeightFiltration_comp (c : FormExponent K (Fin n)) {r : ℕ}
    {T : ℕ → Submodule Ω (Fin n → Ω)}
    (hT : Submodule.IsWeightFiltration (L.subspaceWeight c) ⊤ r T) :
    Submodule.IsWeightFiltration ((L.comp P hP).subspaceWeight c) ⊤ r
      fun l ↦ (T l).map (compEquiv (Ω := Ω) P hP).symm.toLinearMap := by
  set E := Submodule.orderIsoMapComap (compEquiv (Ω := Ω) P hP).symm
  have hE : ∀ U, finrank Ω ↥(E U) = finrank Ω U := fun U ↦
    (compEquiv P hP).symm.finrank_map_eq U
  have hw : ∀ U, (L.comp P hP).subspaceWeight c (E U) = L.subspaceWeight c U := fun U ↦ by
    rw [subspaceWeight_comp]
    congr 1
    ext x
    simp [E]
  have htop : E ⊤ = ⊤ := by simp [E]
  have := hT.orderIso E hE hw
  rw [htop] at this
  exact this

end Filtration

theorem card_minorSet_le {k : ℕ} (G : Matrix (Fin n) (Fin k) K) :
    #(L.minorSet G) ≤ #L.forms ^ k := by
  classical
  refine (card_filter_le _ _).trans (card_image_le.trans ?_)
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]

theorem le_card_forms : n ≤ #L.forms := by
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace K) := inferInstance
  have hinj : Function.Injective (L.arch v₀) :=
    (linearIndependent_row_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2
      (Ne.isUnit (L.arch_det_ne_zero v₀)))).injective
  have := card_le_card_of_injOn (s := univ) (L.arch v₀) (fun i _ ↦ L.arch_mem_forms v₀ i)
    hinj.injOn
  simpa using this

theorem hasUnitForms_comp_inv (v₀ : InfinitePlace K) (hP : (L.arch v₀)⁻¹.det ≠ 0) :
    (L.comp (L.arch v₀)⁻¹ hP).HasUnitForms := fun i ↦ by
  have h := (L.comp (L.arch v₀)⁻¹ hP).arch_mem_forms v₀ i
  have h1 : (L.comp (L.arch v₀)⁻¹ hP).arch v₀ = 1 :=
    mul_nonsing_inv _ (Ne.isUnit (L.arch_det_ne_zero v₀))
  rw [h1] at h
  convert h using 1
  funext j
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

end Comp

/-! ### EF13 Lemma 18.1 -/

section Lemma181

/-- The exponent count of EF13 Lemma 18.1:
`(C(n,k)^d H (√n^d H)^{4ⁿ})^{R^k} ≤ (2^d H)^{(4R)ⁿ}` for `0 < k < n ≤ R` and `H ≥ 1`. -/
theorem minorRatio_pow_le {d n k R : ℕ} {H : ℝ} (hH : 1 ≤ H) (hk0 : 0 < k) (hkn : k < n)
    (hnR : n ≤ R) :
    ((n.choose k : ℝ) ^ d * H * (√n ^ d * H) ^ (4 ^ n)) ^ (R ^ k) ≤
      (2 ^ d * H) ^ ((4 * R) ^ n) := by
  set Y : ℝ := 2 ^ d * H
  have hY : 1 ≤ Y := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hH
  set m := 2 * 4 ^ (n - 1)
  have hm : 1 ≤ m := by
    have := Nat.one_le_pow (n - 1) 4 (by norm_num)
    omega
  have h4 : 4 ^ n = 2 * m := by
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    simp only [m, Nat.add_sub_cancel, pow_succ]
    ring
  have hc : (n.choose k : ℝ) ^ d ≤ (2 ^ d) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.choose_le_two_pow n k) d
  have hs : (√(n : ℝ) ^ d) ^ (4 ^ n) ≤ (2 ^ d) ^ (n * m) := by
    rw [← pow_mul, h4, mul_comm d, pow_mul, pow_mul √(n : ℝ), Real.sq_sqrt (Nat.cast_nonneg _),
      show ((2 : ℝ) ^ d) ^ (n * m) = (((2 : ℝ) ^ n) ^ m) ^ d by ring]
    gcongr
    exact_mod_cast n.lt_two_pow_self.le
  have hH4 : H ^ (4 ^ n + 1) ≤ H ^ (n * 4 ^ n) := pow_le_pow_right₀ hH (by
    have : 2 * 4 ^ n ≤ n * 4 ^ n := Nat.mul_le_mul_right _ (by omega)
    have : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by norm_num)
    omega)
  have h2 : ((2 : ℝ) ^ d) ^ n * (2 ^ d) ^ (n * m) ≤ (2 ^ d) ^ (n * 4 ^ n) := by
    rw [← pow_add]
    refine pow_le_pow_right₀ (one_le_pow₀ one_le_two) ?_
    rw [h4]
    nlinarith
  have hX : (n.choose k : ℝ) ^ d * H * (√n ^ d * H) ^ (4 ^ n) ≤ Y ^ (n * 4 ^ n) := by
    calc (n.choose k : ℝ) ^ d * H * (√n ^ d * H) ^ (4 ^ n)
        = (n.choose k : ℝ) ^ d * (√n ^ d) ^ (4 ^ n) * H ^ (4 ^ n + 1) := by ring
      _ ≤ (2 ^ d) ^ n * (2 ^ d) ^ (n * m) * H ^ (n * 4 ^ n) := by
          gcongr
      _ ≤ (2 ^ d) ^ (n * 4 ^ n) * H ^ (n * 4 ^ n) :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg (zero_le_one.trans hH) _)
      _ = Y ^ (n * 4 ^ n) := by rw [mul_pow]
  have hR1 : 1 ≤ R := by omega
  have hexp : n * 4 ^ n * R ^ k ≤ (4 * R) ^ n := by
    have h1 : n * R ^ k ≤ R ^ n :=
      calc n * R ^ k ≤ R * R ^ k := Nat.mul_le_mul_right _ hnR
        _ = R ^ (k + 1) := by ring
        _ ≤ R ^ n := Nat.pow_le_pow_right hR1 (by omega)
    calc n * 4 ^ n * R ^ k = 4 ^ n * (n * R ^ k) := by ring
      _ ≤ 4 ^ n * R ^ n := Nat.mul_le_mul_left _ h1
      _ = (4 * R) ^ n := by ring
  calc _ ≤ (Y ^ (n * 4 ^ n)) ^ (R ^ k) := pow_le_pow_left₀ (by positivity) hX _
    _ = Y ^ (n * 4 ^ n * R ^ k) := (pow_mul _ _ _).symm
    _ ≤ Y ^ ((4 * R) ^ n) := pow_le_pow_right₀ hY hexp

theorem mulSupProd_nonneg (s : Finset K) : 0 ≤ mulSupProd s :=
  mul_nonneg (prod_nonneg fun v _ ↦ pow_nonneg (iSup_finset_nonneg v.1) _)
    (finprod_nonneg fun v ↦ iSup_finset_nonneg v.1)

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]

/-- **EF13 Lemma 18.1**, relative to `K`: let `T_l`, `0 < l < r`, be a member of the filtration of
`(L, c)`, spanned by the independent columns `g_1, …, g_k ∈ Kⁿ` of `G`, and `M_v`, `m_v` the
largest and the smallest `‖θ‖_v` of the nonzero minors `θ = det(L_{i_l}(g_j))`. Then
`∏_v M_v / m_v ≤ (2^{[K:ℚ]} H_L)^{(4R)ⁿ}`, `R` the number of forms of `L` (EF13 states it for
`T = T(L, c)`, the member `T_{r-1}`). The hypothesis `SemistableGap K Ω` (EF13 Theorem 8.1) comes
from Prop. 17.5. -/
theorem mulRatioProd_minorSet_le (hgap : SemistableGap K Ω) (c : FormExponent K (Fin n))
    {r : ℕ} {T : ℕ → Submodule Ω (Fin n → Ω)}
    (hT : Submodule.IsWeightFiltration (L.subspaceWeight c) ⊤ r T) {l : ℕ} (hl0 : 0 < l)
    (hlr : l < r) (hG : LinearIndependent K G.col)
    (hGT : (Submodule.span K (Set.range G.col)).extendPi Ω = T l) :
    mulRatioProd (L.minorSet G) ≤ (2 ^ finrank ℚ K * L.mulFormHeight) ^ ((4 * #L.forms) ^ n) := by
  classical
  -- the dimensions
  have hk : finrank Ω (T l) = k := by
    rw [← hGT, Submodule.finrank_extendPi, finrank_span_eq_card hG, Fintype.card_fin]
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
  have hk0 : 0 < k := hk ▸ (Nat.zero_le _).trans_lt
    (Submodule.finrank_lt_finrank_of_lt (hT.lt j (by omega)))
  have hkn : k < n := by
    have h1 := Submodule.finrank_lt_finrank_of_lt (hT.lt (j + 1) hlr)
    have h2 := Submodule.finrank_le (T (j + 1 + 1))
    rw [Module.finrank_fin_fun] at h2
    omega
  -- the change of coordinates making `L` contain `X_1, …, X_n`
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace K) := inferInstance
  set P := (L.arch v₀)⁻¹
  have hP : P.det ≠ 0 := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero (L.arch_det_ne_zero v₀)
  set L' := L.comp P hP
  have hL' : L'.HasUnitForms := L.hasUnitForms_comp_inv v₀ hP
  have hT' := L.isWeightFiltration_comp P hP c hT
  have hV' : (Submodule.span K (Set.range (P⁻¹ * G).col)).extendPi Ω =
      ((T (j + 1)).map (compEquiv (Ω := Ω) P hP).symm.toLinearMap) := by
    rw [extendPi_span_col_inv_mul, hGT]
  have h175 := L'.arakelovMulHeight_le_of_isWeightFiltration hgap c hT' hl0 hlr hV'
  have h102 := L'.mulSupProd_minorSet_le hL' hkn.le (linearIndependent_col_inv_mul P hP hG)
  rw [minorSet_comp] at h102
  -- the heights
  have hH := L.one_le_mulFormHeight
  have hH' : L'.mulFormHeight ≤ L.mulFormHeight := L.mulFormHeight_comp_le P hP
  have hH'0 : 0 ≤ L'.mulFormHeight := zero_le_one.trans L'.one_le_mulFormHeight
  have hF : L'.arakelovFormHeight ≤ √n ^ finrank ℚ K * L.mulFormHeight :=
    (L'.arakelovFormHeight_le (by omega) hL').trans
      (mul_le_mul_of_nonneg_left hH' (by positivity))
  have hF0 : 0 ≤ L'.arakelovFormHeight :=
    Real.iSup_nonneg fun _ ↦ (NumberField.arakelovMulHeight_pos _).le
  have hV0 : 0 ≤ (Submodule.span K (Set.range (P⁻¹ * G).col)).arakelovMulHeight :=
    (Submodule.arakelovMulHeight_pos _).le
  set X : ℝ := (n.choose k : ℝ) ^ finrank ℚ K * L.mulFormHeight *
    (√n ^ finrank ℚ K * L.mulFormHeight) ^ (4 ^ n)
  have hsup : mulSupProd (L.minorSet G) ≤ X := by
    refine h102.trans (mul_le_mul (mul_le_mul_of_nonneg_left hH' (by positivity))
      (h175.trans (pow_le_pow_left₀ hF0 hF _)) hV0 (by positivity))
  have hX : 1 ≤ X := by
    have h1 : (1 : ℝ) ≤ n.choose k := by exact_mod_cast Nat.choose_pos hkn.le
    have h2 : (1 : ℝ) ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ n))
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) hH)
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h2) hH))
  calc mulRatioProd (L.minorSet G)
      ≤ mulSupProd (L.minorSet G) ^ #(L.minorSet G) :=
        mulRatioProd_le (L.minorSet_nonempty hG) L.zero_notMem_minorSet
    _ ≤ X ^ #(L.minorSet G) := pow_le_pow_left₀ (mulSupProd_nonneg _) hsup _
    _ ≤ X ^ (#L.forms ^ k) := pow_le_pow_right₀ hX (L.card_minorSet_le G)
    _ ≤ _ := minorRatio_pow_le hH hk0 hkn L.le_card_forms

/-- **EF13 Lemma 18.1**, absolute form: `(∏_v M_v / m_v)^{1/[K:ℚ]} ≤ (2 H_L)^{(4R)ⁿ}`. -/
theorem mulRatioProd_minorSet_rpow_le (hgap : SemistableGap K Ω) (c : FormExponent K (Fin n))
    {r : ℕ} {T : ℕ → Submodule Ω (Fin n → Ω)}
    (hT : Submodule.IsWeightFiltration (L.subspaceWeight c) ⊤ r T) {l : ℕ} (hl0 : 0 < l)
    (hlr : l < r) (hG : LinearIndependent K G.col)
    (hGT : (Submodule.span K (Set.range G.col)).extendPi Ω = T l) :
    mulRatioProd (L.minorSet G) ^ ((finrank ℚ K : ℝ))⁻¹ ≤
      (2 * L.absFormHeight) ^ ((4 * #L.forms) ^ n) := by
  have hd : finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have hH0 : 0 ≤ L.mulFormHeight := zero_le_one.trans L.one_le_mulFormHeight
  have h0 : 0 ≤ mulRatioProd (L.minorSet G) :=
    zero_le_one.trans (one_le_mulRatioProd (L.minorSet_nonempty hG) L.zero_notMem_minorSet)
  refine (Real.rpow_le_rpow h0 (L.mulRatioProd_minorSet_le hgap c hT hl0 hlr hG hGT)
    (by positivity)).trans_eq ?_
  have hY : (0 : ℝ) ≤ 2 ^ finrank ℚ K * L.mulFormHeight := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hY, mul_comm (((4 * #L.forms) ^ n : ℕ) : ℝ),
    Real.rpow_mul hY, Real.rpow_natCast, Real.mul_rpow (by positivity) hH0,
    Real.pow_rpow_inv_natCast zero_le_two hd, absFormHeight]

end Lemma181

end FormSystem

end NumberField

end
end IntervalSource32

-- Upstream file QuantitativeSubspace/FormQuotientHeight.lean
section IntervalSource33
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# The system induced on the quotient by the exceptional subspace

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, Lemmas 18.2–18.4.

The system `L''` induced on `Ωⁿ / T` (`FormSystem.quotSystem`, Q3.5) has the forms
`L_i - Σ_{j ∈ I_v} α_ijv L_j`, `i ∉ I_v(T)`. By Cramer's rule each `α_ijv` is a quotient of two
minors `θ` of EF13 (18.1), so `‖α_ijv‖_v ≤ M_v / m_v` (EF13 (18.7)), and Lemma 18.1 makes the
constants of EF13 Lemma 16.3 (ii) explicit.

EF13 normalizes coordinates (18.8), (18.9) and passes through the full system of forms (18.4). Here
the splitting `P` of Q3.5 is arbitrary, and Lemma 18.4 comes from a block determinant instead:
for `m` forms `ℓ'_t` vanishing on `T` and a fixed `k`-tuple `B₀` of forms independent on `T`,
`det(ℓ' φ'') det(B₀ φ') = det(ℓ', B₀) det P'` (`det_mul_det_eq`), and `det(ℓ', B₀)` expands into
`(k + 1)^n` determinants of `n` forms of `L` with coefficients at most `(M_v / m_v)^n`. The factor
`det P' / det(B₀ φ')` disappears by the product formula.

## Main results

* `NumberField.FormSystem.apply_quotCoeff_le`: EF13 (18.7).
* `NumberField.FormSystem.absMulHeight_quotSystem_le`,
  `absMulHeight_quotSystem_le_of_isWeightFiltration`: EF13 (18.5),
  `H_{L'',c'',Q}(φ'' x) ≤ n (2 H_L)^{(4R)ⁿ} H_{L,c,Q}(x)`.
* `NumberField.FormSystem.card_forms_quotSystem_le`: EF13 (18.15), `L''` has at most
  `R^{k+1}` forms.
* `NumberField.FormSystem.sum_iSup_quotNormExp_le`, `subspaceWeight_quotNormExp_nonpos`: EF13
  (18.14) and (18.16) for the normalized exponents `d` of (18.12) (`quotNormExp`).
* `NumberField.FormSystem.mulFormHeight_quotSystem_le`, `absFormHeight_quotSystem_le_of_ratio`,
  `absFormHeight_quotSystem_le`: EF13 Lemma 18.4, `H_{L''} ≤ (2 H_L)^{(8R)ⁿ}`.

This is milestone Q3.7 of `QuantitativeSubspace/README.md`.
-/



open Module Finset Matrix

namespace NumberField.FormSystem

variable {K : Type*} [Field K] [NumberField K] {n k m : ℕ} (L : FormSystem K (Fin n))

/-! ### The coefficients `α_ij` by Cramer's rule (EF13 (18.7)) -/

section Cramer

variable {G : Matrix (Fin n) (Fin k) K}

/-- The coordinates `β` of `ℓ|_T` in the basis `B_1|_T, …, B_k|_T`, `T` spanned by the columns of
`G`: `ℓ G = β (B G)`. -/
noncomputable def cramerCoeff (G : Matrix (Fin n) (Fin k) K) (ℓ : Fin n → K)
    (B : Fin k → Fin n → K) : Fin k → K :=
  (ℓ ᵥ* G) ᵥ* (Matrix.of B * G)⁻¹

omit [NumberField K] in
theorem vecMul_cramerCoeff {ℓ : Fin n → K} {B : Fin k → Fin n → K}
    (hB : (Matrix.of B * G).det ≠ 0) : cramerCoeff G ℓ B ᵥ* (Matrix.of B * G) = ℓ ᵥ* G := by
  rw [cramerCoeff, vecMul_vecMul, nonsing_inv_mul _ (Ne.isUnit hB), vecMul_one]

omit [NumberField K] in
/-- **Cramer's rule**: `β_s det(B G) = det(B' G)`, `B'` the tuple `B` with `ℓ` in place `s`. -/
theorem det_update_eq {ℓ : Fin n → K} {B : Fin k → Fin n → K} (hB : (Matrix.of B * G).det ≠ 0)
    (s : Fin k) :
    (Matrix.of (Function.update B s ℓ) * G).det = cramerCoeff G ℓ B s * (Matrix.of B * G).det := by
  set M := Matrix.of B * G
  have hrow : Matrix.of (Function.update B s ℓ) * G =
      M.updateRow s (∑ t, cramerCoeff G ℓ B t • M t) := by
    ext i j
    by_cases hi : i = s
    · subst hi
      have h := congrFun (vecMul_cramerCoeff (ℓ := ℓ) hB) j
      simp only [vecMul, dotProduct] at h
      simp only [updateRow_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M]
      rw [h]
      simp [Matrix.mul_apply]
    · simp [updateRow_ne hi, Function.update_of_ne hi, M, Matrix.mul_apply]
  rw [hrow, det_updateRow_sum, smul_eq_mul]

theorem apply_cramerCoeff_le (f : AbsoluteValue K ℝ) {ℓ : Fin n → K} (hℓ : ℓ ∈ L.forms)
    {B : Fin k → Fin n → K} (hB : ∀ s, B s ∈ L.forms) (hdet : (Matrix.of B * G).det ≠ 0)
    (s : Fin k) : f (cramerCoeff G ℓ B s) ≤ localRatio (L.minorSet G) f := by
  classical
  have hB' : ∀ t, Function.update B s ℓ t ∈ L.forms := fun t ↦ by
    by_cases ht : t = s
    · subst ht
      simpa using hℓ
    · simpa [Function.update_of_ne ht] using hB t
  have hcoef : cramerCoeff G ℓ B s =
      (Matrix.of (Function.update B s ℓ) * G).det / (Matrix.of B * G).det := by
    rw [det_update_eq hdet, mul_div_cancel_right₀ _ hdet]
  rw [hcoef, map_div₀]
  by_cases h0 : (Matrix.of (Function.update B s ℓ) * G).det = 0
  · rw [h0, map_zero, zero_div]
    exact localRatio_nonneg f
  · exact div_le_localRatio L.zero_notMem_minorSet f (L.det_mem_minorSet hB' h0)
      (L.det_mem_minorSet hB hdet)

end Cramer

/-! ### The matrices `M_v` of `L'' φ'' = M_v L` (EF13 (18.4), (18.7)) -/

section Splitting

variable (S : Splitting K n k m) {A : Matrix (Fin n) (Fin n) K} (c : Fin n → ℝ)

omit [NumberField K] in
theorem linearIndependent_incl : LinearIndependent K S.incl.col := by
  rw [← Matrix.mulVec_injective_iff]
  intro x y h
  have := congrArg (S.coproj *ᵥ ·) h
  simpa [mulVec_mulVec, S.coproj_mul_incl] using this

omit [NumberField K] in
theorem restrictMat_eq : S.restrictMat A c = Matrix.of (fun s ↦ A (S.sel A c s)) * S.incl := by
  rw [Splitting.restrictMat, Splitting.submatrix_mul_left]
  rfl

omit [NumberField K] in
theorem coeffMat_row (i : Fin n) :
    S.coeffMat A c i = cramerCoeff S.incl (A i) fun s ↦ A (S.sel A c s) := by
  rw [cramerCoeff, ← restrictMat_eq]
  rfl

theorem apply_coeffMat_le (hA : A.det ≠ 0) (hAf : ∀ i, A i ∈ L.forms) (f : AbsoluteValue K ℝ)
    (i : Fin n) (s : Fin k) : f (S.coeffMat A c i s) ≤ localRatio (L.minorSet S.incl) f := by
  rw [coeffMat_row]
  exact L.apply_cramerCoeff_le f (hAf i) (fun _ ↦ hAf _)
    (restrictMat_eq S c ▸ S.restrictMat_det_ne_zero c hA) s

/-- The entries of `M_v` are at most `M_v / m_v` (EF13 (18.7)). -/
theorem apply_quotCoeff_le (hA : A.det ≠ 0) (hAf : ∀ i, A i ∈ L.forms) (f : AbsoluteValue K ℝ)
    (t : Fin m) (i : Fin n) : f (S.quotCoeff A c t i) ≤ localRatio (L.minorSet S.incl) f := by
  classical
  have h1 : 1 ≤ localRatio (L.minorSet S.incl) f :=
    one_le_localRatio (L.minorSet_nonempty (linearIndependent_incl S)) L.zero_notMem_minorSet f
  have hsel : ∀ {p : ℕ} (σ : Fin p ↪ Fin n) (s : Fin p) (i : Fin n),
      Splitting.selMat (K := K) σ s i = (1 : Matrix (Fin n) (Fin n) K) (σ s) i :=
    fun _ _ _ ↦ rfl
  simp only [Splitting.quotCoeff, Matrix.sub_apply, Matrix.mul_apply, submatrix_apply, id_eq,
    hsel]
  by_cases hi : i ∈ Set.range (S.sel A c)
  · obtain ⟨s₀, rfl⟩ := hi
    have hsum : ∑ s, S.coeffMat A c (S.compSel A c t) s *
        (1 : Matrix (Fin n) (Fin n) K) (S.sel A c s) (S.sel A c s₀) =
          S.coeffMat A c (S.compSel A c t) s₀ := by
      rw [sum_eq_single s₀ (fun s _ hs ↦ by
        rw [one_apply_ne ((S.sel A c).injective.ne hs), mul_zero]) (by simp), one_apply_eq,
        mul_one]
    rw [hsum, one_apply_ne (S.sel_ne_compSel A c s₀ t).symm, zero_sub, AbsoluteValue.map_neg]
    exact L.apply_coeffMat_le S c hA hAf f _ _
  · have hsum : ∑ s, S.coeffMat A c (S.compSel A c t) s *
        (1 : Matrix (Fin n) (Fin n) K) (S.sel A c s) i = 0 :=
      sum_eq_zero fun s _ ↦ by rw [one_apply_ne fun h ↦ hi ⟨s, h⟩, mul_zero]
    rw [hsum, sub_zero]
    refine le_trans ?_ h1
    by_cases h : S.compSel A c t = i
    · rw [h, one_apply_eq, map_one]
    · rw [one_apply_ne h, map_zero]
      exact zero_le_one

end Splitting

/-! ### EF13 Lemma 18.2: the height on the quotient -/

section Lemma182

variable (S : Splitting K n k m) (c : FormExponent K (Fin n))

theorem hasFiniteMulSupport_localRatio_minorSet :
    (fun v : FinitePlace K ↦ localRatio (L.minorSet S.incl) fun x ↦ v x).HasFiniteMulSupport :=
  hasFiniteMulSupport_localRatio (L.minorSet_nonempty (linearIndependent_incl S))
    L.zero_notMem_minorSet

/-- **EF13 (18.5)**, with the explicit constant of Lemma 18.2:
`H_{L'',c'',Q}(φ'' x) ≤ n (∏_v M_v / m_v)^{1/[K:ℚ]} H_{L,c,Q}(x)` for `Q ≥ 1`. With Lemma 18.1
the constant is at most `n (2 H_L)^{(4R)ⁿ}`. -/
theorem absMulHeight_quotSystem_le {Ω : Type*} [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] {Q : ℝ} (hQ : 1 ≤ Q) (x : Fin n → Ω) :
    (L.quotSystem S c).absMulHeight ((L.quotExp S c).weight (zero_lt_one.trans_le hQ))
        (S.projLin Ω x) ≤
      n * mulRatioProd (L.minorSet S.incl) ^ ((finrank ℚ K : ℝ))⁻¹ *
        L.absMulHeight (c.weight (zero_lt_one.trans_le hQ)) x := by
  have hne := L.minorSet_nonempty (linearIndependent_incl S)
  have h := absMulHeight_le_of_mul_eq (L₂ := L.quotSystem S c) (L₁ := L)
    (a₂ := (L.quotExp S c).weight (zero_lt_one.trans_le hQ))
    (a₁ := c.weight (zero_lt_one.trans_le hQ)) (Φ₂ := S.proj) (Φ₁ := 1)
    (Ma := fun v ↦ S.quotCoeff (L.arch v) (c.arch v))
    (Mf := fun v ↦ S.quotCoeff (L.fin v) (c.fin v))
    (B := fun v ↦ localRatio (L.minorSet S.incl) fun x ↦ v x)
    (B' := fun v ↦ localRatio (L.minorSet S.incl) fun x ↦ v x)
    (fun v ↦ by rw [Matrix.mul_one]; exact (S.quotCoeff_mul _ (L.arch_det_ne_zero v)).symm)
    (fun v ↦ by rw [Matrix.mul_one]; exact (S.quotCoeff_mul _ (L.fin_det_ne_zero v)).symm)
    (fun v i j hij ↦ weight_arch_le hQ (S.le_of_quotCoeff_ne_zero _ (L.arch_det_ne_zero v) hij))
    (fun v i j hij ↦ weight_fin_le hQ (S.le_of_quotCoeff_ne_zero _ (L.fin_det_ne_zero v) hij))
    (fun v ↦ zero_lt_one.trans_le (one_le_localRatio hne L.zero_notMem_minorSet v.1))
    (fun v ↦ zero_lt_one.trans_le (one_le_localRatio hne L.zero_notMem_minorSet v.1))
    (fun v i j ↦ L.apply_quotCoeff_le S _ (L.arch_det_ne_zero v) (L.arch_mem_forms v) v.1 i j)
    (fun v i j ↦ L.apply_quotCoeff_le S _ (L.fin_det_ne_zero v) (L.fin_mem_forms v) v.1 i j)
    (L.hasFiniteMulSupport_localRatio_minorSet S) x
  rwa [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec, Fintype.card_fin] at h

end Lemma182

/-! ### EF13 (18.15): the forms of `L''` -/

section Count

variable (S : Splitting K n k m)

/-- The form `L''` coming from the form `ℓ` and the basis `B` of the forms on `T`:
`(ℓ - Σ_s β_s B_s) φ'`, `β = cramerCoeff`, read on `Ωⁿ / T` through the complement. -/
noncomputable def quotRow (ℓ : Fin n → K) (B : Fin k → Fin n → K) : Fin m → K :=
  (ℓ - cramerCoeff S.incl ℓ B ᵥ* Matrix.of B) ᵥ* S.compl

omit [NumberField K] in
theorem quotMat_row (A : Matrix (Fin n) (Fin n) K) (c : Fin n → ℝ) (t : Fin m) :
    S.quotMat A c t = quotRow S (A (S.compSel A c t)) fun s ↦ A (S.sel A c s) := by
  rw [quotRow, sub_vecMul, vecMul_vecMul, ← coeffMat_row]
  rfl

theorem exists_of_mem_forms_quotSystem (c : FormExponent K (Fin n)) {f : Fin m → K}
    (hf : f ∈ (L.quotSystem S c).forms) :
    ∃ ℓ ∈ L.forms, ∃ B : Fin k → Fin n → K, (∀ s, B s ∈ L.forms) ∧
      (Matrix.of B * S.incl).det ≠ 0 ∧ f = quotRow S ℓ B := by
  rcases (L.quotSystem S c).finite_formSet.mem_toFinset.1 hf with ⟨v, t, rfl⟩ | ⟨v, t, rfl⟩
  · refine ⟨_, L.arch_mem_forms v _, _, fun s ↦ L.arch_mem_forms v _, ?_, quotMat_row S _ _ t⟩
    rw [← restrictMat_eq]
    exact S.restrictMat_det_ne_zero _ (L.arch_det_ne_zero v)
  · refine ⟨_, L.fin_mem_forms v _, _, fun s ↦ L.fin_mem_forms v _, ?_, quotMat_row S _ _ t⟩
    rw [← restrictMat_eq]
    exact S.restrictMat_det_ne_zero _ (L.fin_det_ne_zero v)

/-- **EF13 (18.15)**, sharpened: `L''` has at most `R^{k+1} ≤ Rⁿ` distinct forms (EF13: `n Rⁿ`),
`R` the number of forms of `L`. A form of `L''` is determined by a form of `L` and a `k`-tuple of
forms of `L`. -/
theorem card_forms_quotSystem_le (c : FormExponent K (Fin n)) :
    #(L.quotSystem S c).forms ≤ #L.forms ^ (k + 1) := by
  classical
  have hsub : (L.quotSystem S c).forms ⊆ (L.forms ×ˢ Fintype.piFinset fun _ : Fin k ↦ L.forms).image
      fun p ↦ quotRow S p.1 p.2 := fun f hf ↦ by
    obtain ⟨ℓ, hℓ, B, hB, -, rfl⟩ := L.exists_of_mem_forms_quotSystem S c hf
    exact mem_image.2 ⟨(ℓ, B), mem_product.2 ⟨hℓ, Fintype.mem_piFinset.2 hB⟩, rfl⟩
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_product, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, pow_succ']

end Count

/-! ### EF13 Lemma 18.4: the height of `L''` -/

section Lemma184

variable (S : Splitting K n k m)

omit [NumberField K] in
/-- The form `ℓ - Σ_s β_s B_s` vanishes on `T`. -/
theorem vecMul_incl_eq_zero {ℓ : Fin n → K} {B : Fin k → Fin n → K}
    (hB : (Matrix.of B * S.incl).det ≠ 0) :
    (ℓ - cramerCoeff S.incl ℓ B ᵥ* Matrix.of B) ᵥ* S.incl = 0 := by
  rw [sub_vecMul, vecMul_vecMul, vecMul_cramerCoeff hB, sub_self]

/-- The index equivalence `Fin m ⊕ Fin k ≃ Fin n`. -/
def sumEquiv : Fin m ⊕ Fin k ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (by have := S.card_eq; omega))

omit [NumberField K] in
theorem det_submatrix_P_ne_zero :
    (S.P.submatrix (sumEquiv S) (Equiv.sumComm (Fin m) (Fin k))).det ≠ 0 := by
  have h : S.P.submatrix (sumEquiv S) (Equiv.sumComm (Fin m) (Fin k)) *
      S.Q.submatrix (Equiv.sumComm (Fin m) (Fin k)) (sumEquiv S) = 1 := by
    rw [submatrix_mul_equiv, S.P_mul_Q, submatrix_one_equiv]
  intro h0
  have := congrArg det h
  rw [det_mul, h0, zero_mul, det_one] at this
  exact zero_ne_one this

omit [NumberField K] in
/-- **The block determinant behind EF13 Lemma 18.4**: for forms `ℓ'_t` vanishing on `T` and `k`
forms `B₀`, `det(ℓ' φ'') det(B₀ φ') = det(ℓ', B₀) det P'`, `P'` the matrix `P` with permuted rows
and columns. -/
theorem det_mul_det_eq (ℓ' : Fin m → Fin n → K) (h : ∀ t, ℓ' t ᵥ* S.incl = 0)
    (B₀ : Fin k → Fin n → K) :
    (Matrix.of fun t ↦ ℓ' t ᵥ* S.compl).det * (Matrix.of B₀ * S.incl).det =
      (Matrix.of fun i ↦ Sum.elim ℓ' B₀ ((sumEquiv S).symm i)).det *
        (S.P.submatrix (sumEquiv S) (Equiv.sumComm (Fin m) (Fin k))).det := by
  set e := sumEquiv S
  set N₀ : Matrix (Fin m ⊕ Fin k) (Fin n) K := Matrix.of (Sum.elim ℓ' B₀)
  set P₁ := S.P.submatrix id (Equiv.sumComm (Fin m) (Fin k))
  have hX : N₀ * P₁ = fromBlocks (Matrix.of fun t ↦ ℓ' t ᵥ* S.compl) 0
      (Matrix.of B₀ * S.compl) (Matrix.of B₀ * S.incl) := by
    ext (t | s) (t' | s')
    · simp [N₀, P₁, Matrix.mul_apply, vecMul, dotProduct, Splitting.compl]
    · have := congrFun (h t) s'
      simpa [N₀, P₁, Matrix.mul_apply, vecMul, dotProduct, Splitting.incl] using this
    · simp [N₀, P₁, Matrix.mul_apply, Splitting.compl]
    · simp [N₀, P₁, Matrix.mul_apply, Splitting.incl]
  have hsplit : N₀ * P₁ = N₀.submatrix id e * P₁.submatrix e id := by
    rw [submatrix_mul_equiv, submatrix_id_id]
  have hN : N₀.submatrix id e = (Matrix.of fun i ↦ Sum.elim ℓ' B₀ (e.symm i)).submatrix e e := by
    ext a b
    simp [N₀]
  rw [← det_fromBlocks_zero₁₂, ← hX, hsplit, det_mul, hN, det_submatrix_equiv_self]
  rfl

omit [NumberField K] in
/-- The multilinear expansion of a determinant whose rows are combinations of other rows. -/
theorem det_sum_smul {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] (γ : ι → α → K)
    (ψ : ι → α → ι → K) :
    (Matrix.of fun i ↦ ∑ a, γ i a • ψ i a).det =
      ∑ r : ι → α, (∏ i, γ i (r i)) * (Matrix.of fun i ↦ ψ i (r i)).det := by
  have h := (Matrix.detRowAlternating (n := ι) (R := K)).toMultilinearMap.map_sum
    (fun i a ↦ γ i a • ψ i a)
  refine h.trans (sum_congr rfl fun r _ ↦ ?_)
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

open scoped Classical in
/-- **The determinants of `L''`** (proof of EF13 Lemma 18.4): with `κ = det P' / det(B₀ φ')` for a
fixed `k`-tuple `B₀` of forms independent on `T`, every determinant of `m` forms of `L''` is
`κ Σ_r x_r d_r` with `d_r` determinants of `n` forms of `L` and `‖x_r‖ ≤ (M/m)^n` at every place,
over `(k + 1)^n` indices `r`. -/
theorem exists_detSet_quotSystem (c : FormExponent K (Fin n)) :
    ∃ κ : K, κ ≠ 0 ∧ ∀ e ∈ (L.quotSystem S c).detSet,
      ∃ x d : (Fin n → Option (Fin k)) → K, (∀ r, d r ∈ L.detSet) ∧
        (∀ (f : AbsoluteValue K ℝ) r, f (x r) ≤ localRatio (L.minorSet S.incl) f ^ n) ∧
        e = (∑ r, x r * d r) * κ := by
  obtain ⟨θ₀, hθ₀⟩ := L.minorSet_nonempty (linearIndependent_incl S)
  obtain ⟨B₀, hB₀, hθB⟩ := L.exists_of_mem_minorSet hθ₀
  have hθ0 : θ₀ ≠ 0 := fun h ↦ L.zero_notMem_minorSet (h ▸ hθ₀)
  set D := (S.P.submatrix (sumEquiv S) (Equiv.sumComm (Fin m) (Fin k))).det
  refine ⟨D / θ₀, div_ne_zero (det_submatrix_P_ne_zero S) hθ0, fun e he ↦ ?_⟩
  obtain ⟨F, hF, rfl⟩ := mem_image.1 he
  have hF' : ∀ t, ∃ ℓ ∈ L.forms, ∃ B : Fin k → Fin n → K, (∀ s, B s ∈ L.forms) ∧
      (Matrix.of B * S.incl).det ≠ 0 ∧ F t = quotRow S ℓ B := fun t ↦
    L.exists_of_mem_forms_quotSystem S c (Fintype.mem_piFinset.1 hF t)
  choose ℓ hℓ B hB hBdet hFt using hF'
  set β : Fin m → Fin k → K := fun t ↦ cramerCoeff S.incl (ℓ t) (B t)
  set ℓ' : Fin m → Fin n → K := fun t ↦ ℓ t - β t ᵥ* Matrix.of (B t)
  have hF'' : Matrix.of F = Matrix.of fun t ↦ ℓ' t ᵥ* S.compl := by
    ext t j
    rw [of_apply, hFt t]
    rfl
  have hkey := det_mul_det_eq S ℓ' (fun t ↦ vecMul_incl_eq_zero S (hBdet t)) B₀
  rw [hθB, ← hF''] at hkey
  set ε := (sumEquiv S).symm
  set γ : Fin m ⊕ Fin k → Option (Fin k) → K := Sum.elim
    (fun t a ↦ Option.elim a 1 fun s ↦ -β t s) (fun _ a ↦ Option.elim a 1 fun _ ↦ 0)
  set ψ : Fin m ⊕ Fin k → Option (Fin k) → Fin n → K := Sum.elim
    (fun t a ↦ Option.elim a (ℓ t) fun s ↦ B t s) (fun s₀ _ ↦ B₀ s₀)
  have hsum : ∀ x, Sum.elim ℓ' B₀ x = ∑ a, γ x a • ψ x a := by
    rintro (t | s₀)
    · simp only [γ, ψ, ℓ', Sum.elim_inl, Fintype.sum_option, Option.elim, one_smul, neg_smul,
        sum_neg_distrib, vecMul_eq_sum, sub_eq_add_neg]
      rfl
    · simp [γ, ψ]
  have hdet : (Matrix.of fun i ↦ Sum.elim ℓ' B₀ (ε i)).det =
      ∑ r : Fin n → Option (Fin k), (∏ i, γ (ε i) (r i)) *
        (Matrix.of fun i ↦ ψ (ε i) (r i)).det := by
    rw [show (fun i ↦ Sum.elim ℓ' B₀ (ε i)) = fun i ↦ ∑ a, γ (ε i) a • ψ (ε i) a from
      funext fun i ↦ hsum _]
    exact det_sum_smul _ _
  have hψ : ∀ x a, ψ x a ∈ L.forms := by
    rintro (t | s₀) (_ | s)
    · exact hℓ t
    · exact hB t s
    · exact hB₀ s₀
    · exact hB₀ s₀
  have hγ : ∀ (f : AbsoluteValue K ℝ) x a, f (γ x a) ≤ localRatio (L.minorSet S.incl) f := by
    intro f x a
    have h1 : 1 ≤ localRatio (L.minorSet S.incl) f :=
      one_le_localRatio ⟨θ₀, hθ₀⟩ L.zero_notMem_minorSet f
    rcases x with t | s₀ <;> rcases a with _ | s
    · simpa [γ] using h1
    · simp only [γ, Sum.elim_inl, Option.elim, AbsoluteValue.map_neg]
      exact L.apply_cramerCoeff_le f (hℓ t) (hB t) (hBdet t) s
    · simpa [γ] using h1
    · simpa [γ] using zero_le_one.trans h1
  refine ⟨fun r ↦ ∏ i, γ (ε i) (r i), fun r ↦ (Matrix.of fun i ↦ ψ (ε i) (r i)).det,
    fun r ↦ mem_image.2 ⟨_, Fintype.mem_piFinset.2 fun i ↦ hψ _ _, rfl⟩, fun f r ↦ ?_, ?_⟩
  · rw [map_prod]
    calc ∏ i, f (γ (ε i) (r i)) ≤ ∏ _i : Fin n, localRatio (L.minorSet S.incl) f :=
          prod_le_prod₀ (fun _ _ ↦ apply_nonneg _ _) fun i _ ↦ hγ f _ _
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]
  · rw [← hdet, mul_div_assoc', eq_div_iff hθ0, hkey]

/-- **EF13 Lemma 18.4**, relative to `K`:
`H_{L''} ≤ (k + 1)^{n [K:ℚ]} (∏_v M_v / m_v)^n H_L`. With Lemma 18.1 this is at most
`(2 H_L)^{(8R)ⁿ}` after the `[K:ℚ]`-th root (`absFormHeight_quotSystem_le`). -/
theorem mulFormHeight_quotSystem_le (c : FormExponent K (Fin n)) :
    (L.quotSystem S c).mulFormHeight ≤
      (((k + 1) ^ n : ℕ) : ℝ) ^ finrank ℚ K * mulRatioProd (L.minorSet S.incl) ^ n *
        L.mulFormHeight := by
  classical
  obtain ⟨κ, hκ, hdet⟩ := L.exists_detSet_quotSystem S c
  have hne := L.minorSet_nonempty (linearIndependent_incl S)
  set N : ℝ := (((k + 1) ^ n : ℕ) : ℝ)
  have hN : Fintype.card (Fin n → Option (Fin k)) = (k + 1) ^ n := by simp
  have harch : ∀ f : AbsoluteValue K ℝ, (⨆ e : (L.quotSystem S c).detSet, f e) ≤
      N * localRatio (L.minorSet S.incl) f ^ n * (⨆ e : L.detSet, f e) * f κ := fun f ↦ by
    have hρ := localRatio_nonneg (s := L.minorSet S.incl) f
    have hD := L.iSup_detSet_nonneg f
    refine Real.iSup_le (fun e ↦ ?_) (by positivity)
    obtain ⟨x, d, hd, hx, he⟩ := hdet e e.2
    rw [he, map_mul]
    refine mul_le_mul_of_nonneg_right ?_ (apply_nonneg _ _)
    calc f (∑ r, x r * d r) ≤ ∑ r, f (x r * d r) := AbsoluteValue.sum_le _ _ _
      _ ≤ ∑ _r : Fin n → Option (Fin k),
            localRatio (L.minorSet S.incl) f ^ n * ⨆ e : L.detSet, f e :=
          sum_le_sum fun r _ ↦ by
            rw [map_mul]
            exact mul_le_mul (hx f r) (L.le_iSup_detSet _ (hd r)) (apply_nonneg _ _)
              (pow_nonneg hρ _)
      _ = _ := by rw [sum_const, card_univ, hN, nsmul_eq_mul, mul_assoc]
  have hfin : ∀ v : FinitePlace K, (⨆ e : (L.quotSystem S c).detSet, v e) ≤
      localRatio (L.minorSet S.incl) (fun x ↦ v x) ^ n * (⨆ e : L.detSet, v e) * v κ :=
    fun v ↦ by
    have hρ := localRatio_nonneg (s := L.minorSet S.incl) v.1
    have hD : 0 ≤ ⨆ e : L.detSet, v e := L.iSup_detSet_nonneg v.1
    refine Real.iSup_le (fun e ↦ ?_) (mul_nonneg (mul_nonneg (pow_nonneg hρ _) hD) (v.1.nonneg κ))
    obtain ⟨x, d, hd, hx, he⟩ := hdet e e.2
    rw [he, map_mul]
    refine mul_le_mul_of_nonneg_right ?_ (apply_nonneg _ _)
    have hna : IsNonarchimedean (v ·) := FinitePlace.add_le v
    obtain ⟨r, -, hr⟩ := hna.finset_image_add_of_nonempty (fun r ↦ x r * d r) univ_nonempty
    refine hr.trans ?_
    rw [map_mul]
    exact mul_le_mul (hx v.1 r) (L.le_iSup_detSet _ (hd r)) (apply_nonneg _ _) (pow_nonneg hρ _)
  have hρf := L.hasFiniteMulSupport_localRatio_minorSet S
  have hρnf : (fun v : FinitePlace K ↦
      localRatio (L.minorSet S.incl) (fun x ↦ v x) ^ n).HasFiniteMulSupport :=
    hρf.subset fun v hv h ↦ hv (by simp only [h, one_pow])
  have hDf := L.hasFiniteMulSupport_iSup_detSet
  have hκf := FinitePlace.hasFiniteMulSupport hκ
  have hρD := (hρnf.union hDf).subset (Function.mulSupport_mul _ _)
  have h := prod_places_le
    (f := fun v : InfinitePlace K ↦ ⨆ e : (L.quotSystem S c).detSet, v e)
    (g := fun v : InfinitePlace K ↦
      N * localRatio (L.minorSet S.incl) (fun x ↦ v x) ^ n * (⨆ e : L.detSet, v e) * v κ)
    (f' := fun v : FinitePlace K ↦ ⨆ e : (L.quotSystem S c).detSet, v e)
    (g' := fun v : FinitePlace K ↦
      localRatio (L.minorSet S.incl) (fun x ↦ v x) ^ n * (⨆ e : L.detSet, v e) * v κ)
    (fun v ↦ (L.quotSystem S c).iSup_detSet_nonneg v.1)
    (fun v ↦ (L.quotSystem S c).iSup_detSet_nonneg v.1)
    (L.quotSystem S c).hasFiniteMulSupport_iSup_detSet
    ((hρD.union hκf).subset (Function.mulSupport_mul _ _)) (fun v ↦ harch v.1) hfin
  refine h.trans_eq ?_
  have hprod := prod_abs_eq_one hκ
  rw [finprod_mul_distrib hρD hκf, finprod_mul_distrib hρnf hDf, ← finprod_pow hρf,
    mulFormHeight, mulRatioProd]
  have hpow : ∏ v : InfinitePlace K,
      (localRatio (L.minorSet S.incl) (fun x ↦ v x) ^ n) ^ v.mult =
        (∏ v : InfinitePlace K, localRatio (L.minorSet S.incl) (fun x ↦ v x) ^ v.mult) ^ n := by
    rw [← prod_pow]
    exact prod_congr rfl fun v _ ↦ by ring
  simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, hpow]
  calc _ = N ^ finrank ℚ K * ((∏ v : InfinitePlace K,
        localRatio (L.minorSet S.incl) (fun x ↦ v x) ^ v.mult) *
          ∏ᶠ v : FinitePlace K, localRatio (L.minorSet S.incl) (fun x ↦ v x)) ^ n *
        ((∏ v : InfinitePlace K, (⨆ e : L.detSet, v e) ^ v.mult) *
          ∏ᶠ v : FinitePlace K, ⨆ e : L.detSet, v e) *
        ((∏ w : InfinitePlace K, w κ ^ w.mult) * ∏ᶠ w : FinitePlace K, w κ) := by ring
    _ = _ := by rw [hprod, mul_one, mul_pow]

end Lemma184

/-! ### The bounds in terms of `H_L` -/

section Bounds

variable (S : Splitting K n k m) (c : FormExponent K (Fin n))

/-- The exponent count of EF13 Lemma 18.4: `(k+1)^n ((2H)^{(4R)ⁿ})^n H ≤ (2H)^{(8R)ⁿ}`. -/
theorem quot_pow_le {n k R : ℕ} {H : ℝ} (hH : 1 ≤ H) (hkn : k < n) (hnR : n ≤ R) :
    (((k + 1) ^ n : ℕ) : ℝ) * ((2 * H) ^ ((4 * R) ^ n)) ^ n * H ≤ (2 * H) ^ ((8 * R) ^ n) := by
  set Y := 2 * H
  have hY : 2 ≤ Y := by simp only [Y]; linarith
  have hY1 : 1 ≤ Y := one_le_two.trans hY
  have h1 : (((k + 1) ^ n : ℕ) : ℝ) ≤ Y ^ (n * n) := by
    calc (((k + 1) ^ n : ℕ) : ℝ) ≤ ((2 ^ n) ^ n : ℕ) := by
          exact_mod_cast Nat.pow_le_pow_left ((by omega : k + 1 ≤ n).trans
            n.lt_two_pow_self.le) n
      _ = (2 : ℝ) ^ (n * n) := by push_cast; rw [← pow_mul]
      _ ≤ Y ^ (n * n) := pow_le_pow_left₀ zero_le_two hY _
  have h2 : H ≤ Y ^ 1 := by simp only [Y, pow_one]; linarith
  have hR : 1 ≤ R := by omega
  have hexp : n * n + (4 * R) ^ n * n + 1 ≤ (8 * R) ^ n := by
    have hsq : n * n + 1 ≤ 4 ^ n := by
      have := n.lt_two_pow_self
      have : n * n < 2 ^ n * 2 ^ n := Nat.mul_lt_mul'' this this
      rw [← mul_pow, show (2 : ℕ) * 2 = 4 by norm_num] at this
      omega
    have h4 : 4 ^ n ≤ (4 * R) ^ n := Nat.pow_le_pow_left (by omega) n
    have h8 : (8 * R) ^ n = 2 ^ n * (4 * R) ^ n := by rw [← mul_pow]; ring_nf
    have h2n : n + 1 ≤ 2 ^ n := n.lt_two_pow_self
    have : (n + 1) * (4 * R) ^ n ≤ 2 ^ n * (4 * R) ^ n := Nat.mul_le_mul_right _ h2n
    rw [h8]
    nlinarith
  calc (((k + 1) ^ n : ℕ) : ℝ) * (Y ^ ((4 * R) ^ n)) ^ n * H
      ≤ Y ^ (n * n) * (Y ^ ((4 * R) ^ n)) ^ n * Y ^ 1 := by gcongr
    _ = Y ^ (n * n + (4 * R) ^ n * n + 1) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ Y ^ ((8 * R) ^ n) := pow_le_pow_right₀ hY1 hexp

/-- **EF13 Lemma 18.4** from Lemma 18.1: `H_{L''} ≤ (2 H_L)^{(8R)ⁿ}`, `R` the number of forms of
`L`, once `(∏_v M_v / m_v)^{1/[K:ℚ]} ≤ (2 H_L)^{(4R)ⁿ}`. -/
theorem absFormHeight_quotSystem_le_of_ratio (hkn : k < n)
    (h181 : mulRatioProd (L.minorSet S.incl) ^ ((finrank ℚ K : ℝ))⁻¹ ≤
      (2 * L.absFormHeight) ^ ((4 * #L.forms) ^ n)) :
    (L.quotSystem S c).absFormHeight ≤ (2 * L.absFormHeight) ^ ((8 * #L.forms) ^ n) := by
  have hd : finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have hdi : (0 : ℝ) ≤ ((finrank ℚ K : ℝ))⁻¹ := by positivity
  have hne := L.minorSet_nonempty (linearIndependent_incl S)
  have hρ0 : 0 ≤ mulRatioProd (L.minorSet S.incl) :=
    zero_le_one.trans (one_le_mulRatioProd hne L.zero_notMem_minorSet)
  have hH0 : 0 ≤ L.mulFormHeight := zero_le_one.trans L.one_le_mulFormHeight
  have hHa : 1 ≤ L.absFormHeight := Real.one_le_rpow L.one_le_mulFormHeight hdi
  have h := Real.rpow_le_rpow ((L.quotSystem S c).one_le_mulFormHeight.trans' zero_le_one)
    (L.mulFormHeight_quotSystem_le S c) hdi
  refine h.trans ?_
  rw [Real.mul_rpow (by positivity) hH0, Real.mul_rpow (by positivity) (pow_nonneg hρ0 _),
    Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hd, ← Real.rpow_natCast
      (mulRatioProd (L.minorSet S.incl)), ← Real.rpow_mul hρ0, mul_comm (n : ℝ),
    Real.rpow_mul hρ0, Real.rpow_natCast, ← absFormHeight]
  calc (((k + 1) ^ n : ℕ) : ℝ) * (mulRatioProd (L.minorSet S.incl) ^ ((finrank ℚ K : ℝ))⁻¹) ^ n *
        L.absFormHeight
      ≤ (((k + 1) ^ n : ℕ) : ℝ) * ((2 * L.absFormHeight) ^ ((4 * #L.forms) ^ n)) ^ n *
          L.absFormHeight := by gcongr
    _ ≤ _ := quot_pow_le hHa hkn L.le_card_forms

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]

/-- **EF13 Lemma 18.4**: `H_{L''} ≤ (2 H_L)^{(8R)ⁿ}`, `R` the number of forms of `L`, when `T` is
a member `T_l`, `0 < l < r`, of the filtration of `(L, c)` (EF13: `T = T(L, c)`, the member
`T_{r-1}`). Conditional on `SemistableGap K Ω` through Lemma 18.1. -/
theorem absFormHeight_quotSystem_le (hgap : SemistableGap K Ω) {r : ℕ}
    {T : ℕ → Submodule Ω (Fin n → Ω)}
    (hT : Submodule.IsWeightFiltration (L.subspaceWeight c) ⊤ r T) {l : ℕ} (hl0 : 0 < l)
    (hlr : l < r) (hST : (Submodule.span K (Set.range S.incl.col)).extendPi Ω = T l) :
    (L.quotSystem S c).absFormHeight ≤ (2 * L.absFormHeight) ^ ((8 * #L.forms) ^ n) := by
  -- `k < n` from the dimensions
  have hk : finrank Ω (T l) = k := by
    rw [← hST, Submodule.finrank_extendPi, finrank_span_eq_card (linearIndependent_incl S),
      Fintype.card_fin]
  have hkn : k < n := by
    have h1 := Submodule.finrank_lt_finrank_of_lt (hT.lt l hlr)
    have h2 := Submodule.finrank_le (T (l + 1))
    rw [Module.finrank_fin_fun] at h2
    omega
  exact L.absFormHeight_quotSystem_le_of_ratio S c hkn
    (L.mulRatioProd_minorSet_rpow_le hgap c hT hl0 hlr (linearIndependent_incl S) hST)

/-- **EF13 (18.5)** in terms of `H_L`: `H_{L'',c'',Q}(φ'' x) ≤ n (2 H_L)^{(4R)ⁿ} H_{L,c,Q}(x)`
for `Q ≥ 1`, under the hypotheses of `absFormHeight_quotSystem_le`. -/
theorem absMulHeight_quotSystem_le_of_isWeightFiltration (hgap : SemistableGap K Ω) {r : ℕ}
    {T : ℕ → Submodule Ω (Fin n → Ω)}
    (hT : Submodule.IsWeightFiltration (L.subspaceWeight c) ⊤ r T) {l : ℕ} (hl0 : 0 < l)
    (hlr : l < r) (hST : (Submodule.span K (Set.range S.incl.col)).extendPi Ω = T l) {Q : ℝ}
    (hQ : 1 ≤ Q) (x : Fin n → Ω) :
    (L.quotSystem S c).absMulHeight ((L.quotExp S c).weight (zero_lt_one.trans_le hQ))
        (S.projLin Ω x) ≤
      n * (2 * L.absFormHeight) ^ ((4 * #L.forms) ^ n) *
        L.absMulHeight (c.weight (zero_lt_one.trans_le hQ)) x := by
  refine (L.absMulHeight_quotSystem_le S c hQ x).trans ?_
  gcongr
  · exact L.absMulHeight_nonneg _ _
  · exact L.mulRatioProd_minorSet_rpow_le hgap c hT hl0 hlr (linearIndependent_incl S) hST

end Bounds

/-! ### EF13 Lemma 18.3: the normalized exponents on the quotient -/

section Lemma183

variable (S : Splitting K n k m) (c : FormExponent K (Fin n))

/-- **The exponents `d` of EF13 (18.12)**: `d_iv = ((n - k) / n) (c_iv - θ_v)`, `i ∉ I_v(T)`, with
`θ_v` the mean of these `c_iv`. -/
noncomputable def quotNormExp : FormExponent K (Fin m) :=
  (L.quotExp S c).center.divConst ((n : ℝ) / m)

omit [NumberField K] in
/-- The local inequality behind (18.14): `(m/n)(x_t - mean_{t'} x_{t'}) ≤ max x - mean x`. -/
theorem le_iSup_sub_mean (x : Fin n → ℝ) (τ : Fin m → Fin n) (σ : Fin k → Fin n) (hm : 0 < m)
    (hkmn : k + m = n) (hsum : ∑ i, x i = ∑ s, x (σ s) + ∑ t, x (τ t)) (t : Fin m) :
    (x (τ t) - (∑ t', x (τ t')) / m) / ((n : ℝ) / m) ≤ (⨆ i, x i) - (∑ i, x i) / n := by
  have hle : ∀ i, x i ≤ ⨆ i, x i := fun i ↦ le_ciSup (Finite.bddAbove_range _) i
  have hσ : ∑ s, x (σ s) ≤ k * ⨆ i, x i := by
    calc ∑ s, x (σ s) ≤ ∑ _s : Fin k, ⨆ i, x i := sum_le_sum fun s _ ↦ hle _
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hkmn' : (k : ℝ) + m = n := by exact_mod_cast hkmn
  have ht := hle (τ t)
  rw [div_div_eq_mul_div, div_le_iff₀ hn', hsum]
  field_simp
  have := mul_le_mul_of_nonneg_left ht hm'.le
  rw [← hkmn']
  linarith

theorem quotNormExp_arch (v : InfinitePlace K) (t : Fin m) :
    (L.quotNormExp S c).arch v t =
      (c.arch v (S.compSel (L.arch v) (c.arch v) t) -
        (∑ t', c.arch v (S.compSel (L.arch v) (c.arch v) t')) / m) / ((n : ℝ) / m) := by
  simp [quotNormExp, FormExponent.divConst, FormExponent.center, quotExp]

theorem quotNormExp_fin (v : FinitePlace K) (t : Fin m) :
    (L.quotNormExp S c).fin v t =
      (c.fin v (S.compSel (L.fin v) (c.fin v) t) -
        (∑ t', c.fin v (S.compSel (L.fin v) (c.fin v) t')) / m) / ((n : ℝ) / m) := by
  simp [quotNormExp, FormExponent.divConst, FormExponent.center, quotExp]

omit [NumberField K] in
theorem sum_selEquiv (A : Matrix (Fin n) (Fin n) K) (c : Fin n → ℝ) :
    ∑ i, c i = ∑ s, c (S.sel A c s) + ∑ t, c (S.compSel A c t) := by
  rw [← (S.selEquiv A c).sum_comp, Fintype.sum_sum_type]
  rfl

/-- **EF13 (18.14)**: `Σ_v max_i d_iv ≤ Σ_v max_i c_iv - α / n`, `α = Σ_v Σ_i c_iv`; so `≤ 1`
under (2.8) `α = 0` and (2.9) `Σ_v max_i c_iv ≤ 1`. -/
theorem sum_iSup_quotNormExp_le (hm : 0 < m) :
    (∑ v, ⨆ t, (L.quotNormExp S c).arch v t) + ∑ᶠ v, ⨆ t, (L.quotNormExp S c).fin v t ≤
      (∑ v, ⨆ i, c.arch v i) + (∑ᶠ v, ⨆ i, c.fin v i) - c.sum / n := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hkmn := S.card_eq
  have hs' : ∀ v, (L.quotNormExp S c).fin v ≠ 0 → v ∈ c.finSupport := fun v hv ↦
    c.mem_finSupport fun h ↦ hv (by funext t; rw [quotNormExp_fin]; simp [h])
  rw [(L.quotNormExp S c).finsum_eq_sum (fun f ↦ ⨆ t, f t) (by simp) hs',
    c.finsum_eq_sum (fun f ↦ ⨆ i, f i) (by simp) fun v hv ↦ c.mem_finSupport hv,
    FormExponent.sum, c.finsum_eq_sum (fun f ↦ ∑ i, f i) (by simp)
      fun v hv ↦ c.mem_finSupport hv]
  have ha : ∀ v, ⨆ t, (L.quotNormExp S c).arch v t ≤
      (⨆ i, c.arch v i) - (∑ i, c.arch v i) / n := fun v ↦ ciSup_le fun t ↦ by
    rw [quotNormExp_arch]
    exact le_iSup_sub_mean _ _ _ hm hkmn (sum_selEquiv S (L.arch v) (c.arch v)) t
  have hf : ∀ v, ⨆ t, (L.quotNormExp S c).fin v t ≤
      (⨆ i, c.fin v i) - (∑ i, c.fin v i) / n := fun v ↦ ciSup_le fun t ↦ by
    rw [quotNormExp_fin]
    exact le_iSup_sub_mean _ _ _ hm hkmn (sum_selEquiv S (L.fin v) (c.fin v)) t
  have h1 := sum_le_sum fun v (_ : v ∈ univ) ↦ ha v
  have h2 := sum_le_sum fun v (_ : v ∈ c.finSupport) ↦ hf v
  rw [sum_sub_distrib, ← sum_div] at h1 h2
  rw [add_div]
  linarith

variable {Ω : Type*} [Field Ω] [Algebra K Ω]

/-- **EF13 (18.16)**: if `T = ker φ''` is the destabilizing subspace of `Ωⁿ` with respect to
`(L, c)` (EF13 (2.21)), then `w_{L'',d}(U) ≤ 0` for every proper subspace `U` of `Ω^m`. -/
theorem subspaceWeight_quotNormExp_nonpos (hm : 0 < m)
    (hT : Submodule.IsDestabilizing (L.subspaceWeight (Ω := Ω) c) ⊤
      (LinearMap.ker (S.projLin Ω)))
    {U : Submodule Ω (Fin m → Ω)} (hU : U ≠ ⊤) :
    (L.quotSystem S c).subspaceWeight (L.quotNormExp S c) U ≤ 0 := by
  set T := LinearMap.ker (S.projLin Ω)
  set w := L.subspaceWeight (Ω := Ω) c
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := S.card_eq; omega)
  rw [quotNormExp, subspaceWeight_divConst _ _ (by positivity), subspaceWeight_center,
    subspaceWeight_quotSystem]
  have hsum : (L.quotExp S c).sum = w ⊤ - w T := by
    rw [← subspaceWeight_top (L.quotSystem S c) (L.quotExp S c) (Ω := Ω),
      subspaceWeight_quotSystem, Submodule.comap_top]
  rw [hsum]
  set W := U.comap (S.projLin Ω)
  have hW : W < ⊤ := lt_top_iff_ne_top.2 fun h ↦ hU <| by
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := S.projLin_surjective Ω y
    have : x ∈ W := h ▸ Submodule.mem_top
    exact this
  have hdimW : (finrank Ω W : ℝ) = finrank Ω U + k := by
    rw [Submodule.finrank_comap_eq _ U (S.projLin_surjective Ω), S.finrank_ker_projLin]
    push_cast
    ring
  have hdimT : (finrank Ω T : ℝ) = k := by rw [S.finrank_ker_projLin]
  have hdimtop : (finrank Ω (⊤ : Submodule Ω (Fin n → Ω)) : ℝ) = k + m := by
    rw [finrank_top, Module.finrank_fin_fun]
    exact_mod_cast S.card_eq.symm
  have hle := hT.le W hW
  rw [Submodule.weightSlope_le_iff hT.lt, hdimtop, hdimT] at hle
  have hmul := Submodule.weightSlope_mul (w := w) hW
  rw [hdimtop, hdimW] at hmul
  -- `μ(T, ⊤) (m - dim U) ≤ w ⊤ - w W`
  have hμ := Submodule.weightSlope_mul (w := w) hT.lt
  rw [hdimtop, hdimT] at hμ
  have hUm : (finrank Ω U : ℝ) ≤ m := by
    have := Submodule.finrank_le U
    rw [Module.finrank_fin_fun] at this
    exact_mod_cast this
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  have key : w W - w T ≤ (finrank Ω U : ℝ) * ((w ⊤ - w T) / m) := by
    rw [mul_div_assoc', le_div_iff₀ hm']
    nlinarith
  linarith

end Lemma183

end NumberField.FormSystem

end
end IntervalSource33

-- Upstream file QuantitativeSubspace/FormInfimaGap.lean
section IntervalSource34
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# The gap among the successive infima and the height of `T_k(Q)`

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, Lemmas 9.3, 9.4 and 10.3.

Let `(L, c)` satisfy EF13's conditions (8.3), (8.4), (8.8), (8.9) (`IsNormalSemistable`), and
let `λ_1 ≤ ⋯ ≤ λ_n` be the successive infima of `H_{L,c,Q}` with `λ_1 ≤ Q^{-δ}`. For `Q` large
against `H_L`:

* Lemma 9.3: `Q^{-p-1/2} ≤ λ_{i_1} ⋯ λ_{i_p} ≤ Q^{n-p+1/2}` for distinct indices.
* Lemma 9.4: there is `0 < k < n` with `λ_k ≤ Q^{-δ/(n-1)} λ_{k+1}`.
* Lemma 10.3: `H₂(T_k(Q)) ≥ Q^{δ/3Rⁿ}`.

The proof of Lemma 10.3 differs from EF13's. EF13 bound the determinants `θ_w` of the forms of
weight `w(T)` at near-minimal points `g_1, …, g_k ∈ T = T_k(Q)` over a field `E` containing them.
Here the work stays over `K`: the system `L'` that `L` induces on `T` (Q3.5's `restrictSystem`,
through a splitting with `φ'(Ω^k) = T`) has the same infima `λ_1, …, λ_k` up to a factor `n`, and
`w(T)` as its total exponent. Prop. 9.2 for `L'` and `w(T) ≤ 0` give `Δ_{L'} ≪ λ_1 ⋯ λ_k`, and
`Δ_{L'}` is a product of the minors `θ` of Q3.7, bounded below by EF13 (10.2).

## Main results

* `NumberField.FormSystem.IsNormalSemistable`: EF13 (8.3), (8.4), (8.8), (8.9).
* `NumberField.FormSystem.rpow_le_successiveInf_one`: the lower bound for `λ_1` (Lemma 7.1).
* `NumberField.FormSystem.rpow_le_prod_successiveInf`, `prod_successiveInf_le_rpow`: Lemma 9.3.
* `NumberField.FormSystem.exists_successiveInf_le`: Lemma 9.4.
* `NumberField.FormSystem.one_le_mulDet_restrictSystem_mul`: `Δ_{L'}` against the minors (10.2).
* `NumberField.FormSystem.rpow_le_mul_arakelovMulHeight`: the main inequality of Lemma 10.3,
  `Q^δ ≤ (k^{k/2} nᵏ 2^{n(n-1)/2} H_L)ⁿ (C(n,k) H_L H₂(V)^{1/[K:ℚ]})^{n Rᵏ}`.
* `NumberField.FormSystem.rpow_le_arakelovMulHeight_infFlag`: Lemma 10.3, relative to `K`.

This is milestone Q4.1a of `QuantitativeSubspace/README.md`.
-/



open Module Finset Matrix Submodule

namespace NumberField

/-! ### The infimum over a finite set of absolute values -/

section Inf

variable {K : Type*} [Field K] [NumberField K] {s : Finset K}

theorem hasFiniteMulSupport_apply_of_mem {θ : FinitePlace K → K} (h0 : 0 ∉ s)
    (hθ : ∀ v, θ v ∈ s) : (fun v : FinitePlace K ↦ v (θ v)).HasFiniteMulSupport :=
  (finite_setOf_exists_ne_one h0).subset fun v hv ↦ ⟨θ v, hθ v, hv⟩

/-- **The lower half of EF13 (10.2)** at chosen elements: if `θ_v ∈ s` at every place, then
`∏_v M_v / ∏_v (M_v / m_v) ≤ ∏_v ‖θ_v‖_v`. -/
theorem mulSupProd_div_mulRatioProd_le (hs : s.Nonempty) (h0 : 0 ∉ s)
    {θa : InfinitePlace K → K} {θf : FinitePlace K → K} (ha : ∀ v, θa v ∈ s)
    (hf : ∀ v, θf v ∈ s) :
    mulSupProd s / mulRatioProd s ≤
      (∏ v : InfinitePlace K, v (θa v) ^ v.mult) * ∏ᶠ v : FinitePlace K, v (θf v) := by
  have : Nonempty s := hs.coe_sort
  have hM := hasFiniteMulSupport_iSup_finset hs h0
  have hR := hasFiniteMulSupport_localRatio hs h0
  have hle : ∀ f : AbsoluteValue K ℝ, ∀ x ∈ s,
      (⨆ e : s, f e) / localRatio s (fun x ↦ f x) ≤ f x := fun f x hx ↦ by
    have hm := iInf_finset_pos hs h0 f
    have hM0 : 0 < ⨆ e : s, f e := hm.trans_le
      ((ciInf_le_ciSup (Finite.bddBelow_range _) (Finite.bddAbove_range _) :
        (⨅ e : s, f e) ≤ ⨆ e : s, f e))
    rw [localRatio, div_div_cancel₀ hM0.ne']
    exact iInf_finset_le _ hx
  have hdiv : mulSupProd s / mulRatioProd s =
      (∏ v : InfinitePlace K, ((⨆ e : s, v e) / localRatio s (fun x ↦ v x)) ^ v.mult) *
        ∏ᶠ v : FinitePlace K, (⨆ e : s, v e) / localRatio s (fun x ↦ v x) := by
    rw [mulSupProd, mulRatioProd, finprod_div_distrib hM hR, mul_div_mul_comm,
      ← prod_div_distrib]
    simp only [div_pow]
  rw [hdiv]
  refine prod_places_le (fun v ↦ div_nonneg (iSup_finset_nonneg v.1) (localRatio_nonneg v.1))
    (fun v ↦ div_nonneg (iSup_finset_nonneg v.1) (localRatio_nonneg v.1))
    ((hM.union hR).subset (Function.mulSupport_div _ _))
    (hasFiniteMulSupport_apply_of_mem h0 hf) (fun v ↦ hle v.1 _ (ha v)) (fun v ↦ hle v.1 _ (hf v))

end Inf

namespace FormSystem

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- **EF13's standing assumptions (8.3), (8.4), (8.8), (8.9)** on `(L, c)`: the exponents sum to
`0` at every place, `Σ_v max_i c_iv ≤ 1`, there is a finite place `v₀` with `L^{(v₀)} = (X_i)`
and `c_{v₀} = 0`, and `w(U) ≤ 0` for every proper subspace `U` of `Ωⁿ`. -/
structure IsNormalSemistable (L : FormSystem K (Fin n)) (c : FormExponent K (Fin n))
    (Ω : Type*) [Field Ω] [Algebra K Ω] : Prop where
  sum_arch : ∀ v, ∑ i, c.arch v i = 0
  sum_fin : ∀ v, ∑ i, c.fin v i = 0
  sum_iSup_le : (∑ v, ⨆ i, c.arch v i) + ∑ᶠ v, ⨆ i, c.fin v i ≤ 1
  exists_v₀ : ∃ v₀ : FinitePlace K, L.fin v₀ = 1 ∧ c.fin v₀ = 0
  subspaceWeight_le : ∀ U : Submodule Ω (Fin n → Ω), U ≠ ⊤ → L.subspaceWeight c U ≤ 0

namespace IsNormalSemistable

variable {L : FormSystem K (Fin n)} {c : FormExponent K (Fin n)} {Ω : Type*} [Field Ω]
  [Algebra K Ω]

theorem sum_eq_zero (h : L.IsNormalSemistable c Ω) : c.sum = 0 := by
  simp [FormExponent.sum, h.sum_arch, h.sum_fin]

/-- (8.8) puts `X_1, …, X_n` among the forms. -/
theorem hasUnitForms (h : L.IsNormalSemistable c Ω) : L.HasUnitForms := fun i ↦ by
  obtain ⟨v₀, hv₀, -⟩ := h.exists_v₀
  have := L.fin_mem_forms v₀ i
  rw [hv₀] at this
  convert this using 1
  funext j
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

end IsNormalSemistable

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]
  (L : FormSystem K (Fin n)) (c : FormExponent K (Fin n))

/-! ### EF13 Lemmas 9.3 and 9.4 -/

omit [IsAlgClosed Ω] in
/-- **The lower bound for `λ_1`** (EF13 Lemma 7.1, proof of Lemma 9.3): under (8.4),
`λ_1 ≥ n⁻¹ H_L^{-C(r,n)} Q^{-1}`, `r` the number of forms of `L`. -/
theorem rpow_le_successiveInf_one (hn : 0 < n)
    (hc : (∑ v, ⨆ i, c.arch v i) + ∑ᶠ v, ⨆ i, c.fin v i ≤ 1) {Q : ℝ} (hQ : 1 ≤ Q) :
    (n : ℝ)⁻¹ * L.absFormHeight ^ (-((L.forms.card.choose n : ℕ) : ℝ)) * Q⁻¹ ≤
      L.successiveInf (c.weight (zero_lt_one.trans_le hQ)) Ω 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine le_heightInf_of_forall_notMem (W := ⊥) (fun x hx ↦ ?_) (by simp) hn
  have h := L.le_absMulHeight_weight c hQ (Ω := Ω) (x := x) (by simpa using hx)
  simp only [Fintype.card_fin] at h
  have hH : 0 ≤ L.absFormHeight := Real.rpow_nonneg (zero_le_one.trans L.one_le_mulFormHeight) _
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hQ (neg_le_neg hc)

omit [IsAlgClosed Ω] in
/-- `λ_1 ≥ Q^{-1-1/3n}` once `n H_L^{C(r,n)} ≤ Q^{1/3n}` (EF13, proof of Lemma 9.3). -/
theorem rpow_le_successiveInf_one' (hn : 0 < n)
    (hc : (∑ v, ⨆ i, c.arch v i) + ∑ᶠ v, ⨆ i, c.fin v i ≤ 1) {Q : ℝ} (hQ : 1 ≤ Q)
    (hQ₁ : n * L.absFormHeight ^ ((L.forms.card.choose n : ℕ) : ℝ) ≤ Q ^ (1 / (3 * n) : ℝ)) :
    Q ^ (-(1 + 1 / (3 * n)) : ℝ) ≤ L.successiveInf (c.weight (zero_lt_one.trans_le hQ)) Ω 1 := by
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hH : 0 < L.absFormHeight :=
    Real.rpow_pos_of_pos (zero_lt_one.trans_le L.one_le_mulFormHeight) _
  refine le_trans ?_ (L.rpow_le_successiveInf_one c hn hc hQ (Ω := Ω))
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [Real.rpow_neg hH.le, ← mul_inv, ← mul_inv, Real.rpow_neg hQ0.le, Real.rpow_add hQ0,
    Real.rpow_one, mul_comm Q]
  gcongr

omit [IsAlgClosed Ω] in
/-- The product of the successive infima from `1` to `n`, as `Fin n`-indexed. -/
theorem prod_successiveInf_le_mul_pow {a : FormWeight K (Fin n)} {m : ℕ} (hm : n = m + 1) :
    ∏ i : Fin n, L.successiveInf a Ω (i + 1) ≤
      L.successiveInf a Ω 1 * L.successiveInf a Ω n ^ m := by
  subst hm
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, zero_add, Fin.val_succ]
  refine mul_le_mul_of_nonneg_left ?_ (heightInf_nonneg _)
  calc ∏ i : Fin m, L.successiveInf a Ω (i + 1 + 1)
      ≤ ∏ _i : Fin m, L.successiveInf a Ω (m + 1) :=
        prod_le_prod₀ (fun i _ ↦ heightInf_nonneg _) fun i _ ↦
          heightInf_mono (by omega) (by simp)
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

/-- **EF13 Lemma 9.4**: under (8.3), if `λ_1 ≤ Q^{-δ}` and `n^{n/2} ≤ Δ_L Q^δ`, there is
`0 < k < n` with `λ_k ≤ Q^{-δ/(n-1)} λ_{k+1}`. -/
theorem exists_successiveInf_le (hn : 2 ≤ n) (hc : c.sum = 0) {Q δ : ℝ} (hQ : 1 ≤ Q)
    (h1 : L.successiveInf (c.weight (zero_lt_one.trans_le hQ)) Ω 1 ≤ Q ^ (-δ))
    (hΔ : √n ^ n ≤ L.absDet * Q ^ δ) :
    ∃ k, 0 < k ∧ k < n ∧ L.successiveInf (c.weight (zero_lt_one.trans_le hQ)) Ω k ≤
      Q ^ (-(δ / (n - 1))) * L.successiveInf (c.weight (zero_lt_one.trans_le hQ)) Ω (k + 1) := by
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  set a := c.weight hQ0
  set lam := fun i ↦ L.successiveInf a Ω i with hlam
  have hpos : ∀ i, 0 < i → i ≤ n → 0 < lam i := fun i hi hin ↦ by
    have := L.successiveInf_pos a (Ω := Ω) ⟨i - 1, by omega⟩
    simpa [Nat.sub_add_cancel hi] using this
  -- `λ_n ≥ 1`
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hlow := L.le_prod_successiveInf_weight (Ω := Ω) (by omega) c hQ0
  rw [hc, neg_zero, Real.rpow_zero, mul_one] at hlow
  have hprod := L.prod_successiveInf_le_mul_pow (Ω := Ω) (a := a) hm
  have hn1 : 1 ≤ lam n ^ m := by
    have hs : 0 < √(n : ℝ) ^ n := pow_pos (Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))) _
    have h2 : (√n ^ n)⁻¹ * L.absDet ≤ Q ^ (-δ) * lam n ^ m :=
      hlow.trans (hprod.trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg (heightInf_nonneg _) _)))
    rw [inv_mul_le_iff₀ hs] at h2
    have h3 : √(n : ℝ) ^ n ≤ √n ^ n * (Q ^ (-δ) * lam n ^ m) * Q ^ δ := by
      calc √(n : ℝ) ^ n ≤ L.absDet * Q ^ δ := hΔ
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hQ0.le _)
    have h4 : √(n : ℝ) ^ n * (Q ^ (-δ) * lam n ^ m) * Q ^ δ = √n ^ n * lam n ^ m := by
      rw [Real.rpow_neg hQ0.le]
      field_simp
    rw [h4] at h3
    by_contra hlt
    push Not at hlt
    nlinarith
  have hln : 1 ≤ lam n := by
    by_contra hlt
    push Not at hlt
    have := pow_lt_one₀ (hpos n (by omega) le_rfl).le hlt (by omega : m ≠ 0)
    linarith
  -- the telescoping product
  by_contra H
  push Not at H
  set θ := δ / (n - 1) with hθ
  have key : ∀ j, 1 ≤ j → j < n → Q ^ (-(j * θ)) * lam (j + 1) < lam 1 := by
    intro j hj1 hjn
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simpa using H 1 one_pos hjn
      have h' := ih hj (by omega)
      have hH := H (j + 1) (by omega) hjn
      calc Q ^ (-(((j + 1 : ℕ) : ℝ) * θ)) * lam (j + 1 + 1)
          = Q ^ (-(j * θ)) * (Q ^ (-θ) * lam (j + 1 + 1)) := by
            rw [← mul_assoc, ← Real.rpow_add hQ0]
            push_cast
            ring_nf
        _ < Q ^ (-(j * θ)) * lam (j + 1) :=
            mul_lt_mul_of_pos_left hH (Real.rpow_pos_of_pos hQ0 _)
        _ < lam 1 := h'
  have hk := key m (by omega) (by omega)
  have hmθ : (m : ℝ) * θ = δ := by
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    rw [hθ, hm]
    push_cast
    rw [add_sub_cancel_right]
    field_simp
  rw [hmθ, ← hm] at hk
  have : Q ^ (-δ) ≤ Q ^ (-δ) * lam n := le_mul_of_one_le_right (Real.rpow_nonneg hQ0.le _) hln
  linarith

omit [IsAlgClosed Ω] in
theorem rpow_mul_card_le_prod_successiveInf (hn : 0 < n)
    (hc : (∑ v, ⨆ i, c.arch v i) + ∑ᶠ v, ⨆ i, c.fin v i ≤ 1) {Q : ℝ} (hQ : 1 ≤ Q)
    (hQ₁ : n * L.absFormHeight ^ ((L.forms.card.choose n : ℕ) : ℝ) ≤ Q ^ (1 / (3 * n) : ℝ))
    (s : Finset (Fin n)) :
    Q ^ (-(1 + 1 / (3 * n)) * #s : ℝ) ≤
      ∏ i ∈ s, L.successiveInf (c.weight (zero_lt_one.trans_le hQ)) Ω (i + 1) := by
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have h1 := L.rpow_le_successiveInf_one' c hn hc hQ hQ₁ (Ω := Ω)
  calc Q ^ (-(1 + 1 / (3 * n)) * #s : ℝ) = ∏ _i ∈ s, Q ^ (-(1 + 1 / (3 * n)) : ℝ) := by
        rw [prod_const, ← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]
    _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg hQ0.le _) fun i _ ↦
        h1.trans (heightInf_mono (by omega) (by simp))

omit [IsAlgClosed Ω] in
/-- **EF13 Lemma 9.3, lower bound**: `Q^{-p-1/2} ≤ ∏_{i ∈ s} λ_i`, `p = #s`, under (8.4) and
`n H_L^{C(r,n)} ≤ Q^{1/3n}`. -/
theorem rpow_le_prod_successiveInf (hn : 0 < n)
    (hc : (∑ v, ⨆ i, c.arch v i) + ∑ᶠ v, ⨆ i, c.fin v i ≤ 1) {Q : ℝ} (hQ : 1 ≤ Q)
    (hQ₁ : n * L.absFormHeight ^ ((L.forms.card.choose n : ℕ) : ℝ) ≤ Q ^ (1 / (3 * n) : ℝ))
    (s : Finset (Fin n)) :
    Q ^ (-(#s + 1 / 2) : ℝ) ≤
      ∏ i ∈ s, L.successiveInf (c.weight (zero_lt_one.trans_le hQ)) Ω (i + 1) := by
  refine le_trans (Real.rpow_le_rpow_of_exponent_le hQ ?_)
    (L.rpow_mul_card_le_prod_successiveInf c hn hc hQ hQ₁ s (Ω := Ω))
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsn : (#s : ℝ) ≤ n := by exact_mod_cast (card_le_univ s).trans (by simp)
  have : (#s : ℝ) / (3 * n) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have e : (1 + 1 / (3 * n)) * (#s : ℝ) = #s + #s / (3 * n) := by ring
  linarith

/-- **EF13 Lemma 9.3, upper bound**: `∏_{i ∈ s} λ_i ≤ Q^{n-p+1/2}`, `p = #s`, under (8.3),
(8.4), `n H_L^{C(r,n)} ≤ Q^{1/3n}` and `2^{n(n-1)/2} Δ_L ≤ Q^{1/6}`. -/
theorem prod_successiveInf_le_rpow (hn : 0 < n) (hc₀ : c.sum = 0)
    (hc : (∑ v, ⨆ i, c.arch v i) + ∑ᶠ v, ⨆ i, c.fin v i ≤ 1) {Q : ℝ} (hQ : 1 ≤ Q)
    (hQ₁ : n * L.absFormHeight ^ ((L.forms.card.choose n : ℕ) : ℝ) ≤ Q ^ (1 / (3 * n) : ℝ))
    (hQ₂ : √2 ^ (n * (n - 1)) * L.absDet ≤ Q ^ (1 / 6 : ℝ)) (s : Finset (Fin n)) :
    ∏ i ∈ s, L.successiveInf (c.weight (zero_lt_one.trans_le hQ)) Ω (i + 1) ≤
      Q ^ ((n - #s + 1 / 2) : ℝ) := by
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  set lam := fun i : Fin n ↦ L.successiveInf (c.weight hQ0) Ω (i + 1)
  have hup := L.prod_successiveInf_weight_le (Ω := Ω) hn c hQ0
  rw [hc₀, neg_zero, Real.rpow_zero, mul_one] at hup
  have hlow := L.rpow_mul_card_le_prod_successiveInf c hn hc hQ hQ₁ sᶜ (Ω := Ω)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsc : (#sᶜ : ℝ) = n - #s := by
    rw [card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using card_le_univ s)]
  rw [hsc] at hlow
  have hP := prod_mul_prod_compl s lam
  set e : ℝ := -(1 + 1 / (3 * n)) * (n - #s)
  have hpos : 0 < Q ^ e := Real.rpow_pos_of_pos hQ0 _
  have hmain : (∏ i ∈ s, lam i) * Q ^ e ≤ Q ^ (1 / 6 : ℝ) :=
    calc (∏ i ∈ s, lam i) * Q ^ e
        ≤ (∏ i ∈ s, lam i) * ∏ i ∈ sᶜ, lam i :=
          mul_le_mul_of_nonneg_left hlow (prod_nonneg fun _ _ ↦ heightInf_nonneg _)
      _ ≤ Q ^ (1 / 6 : ℝ) := by rw [hP]; exact hup.trans hQ₂
  rw [← le_div_iff₀ hpos, div_eq_mul_inv, ← Real.rpow_neg hQ0.le, ← Real.rpow_add hQ0] at hmain
  refine hmain.trans (Real.rpow_le_rpow_of_exponent_le hQ ?_)
  have hsn : (#s : ℝ) ≤ n := by exact_mod_cast (card_le_univ s).trans (by simp)
  have : ((n : ℝ) - #s) / (3 * n) ≤ 1 / 3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(Nat.cast_nonneg #s : (0 : ℝ) ≤ #s)]
  have e' : -e = (n - #s) + (n - #s) / (3 * n) := by simp only [e]; ring
  linarith

/-! ### EF13 Lemma 10.3 -/

section Lemma103

variable {k m : ℕ} (S : Splitting K n k m) {Q : ℝ} (hQ : 1 ≤ Q)

omit [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω] in
/-- A point off `T_k = ⋂_{λ > λ_k} T(λ)` has height at least `λ_{k+1}`, at a jump
`λ_k < λ_{k+1}`. -/
theorem le_of_notMem_heightFlag {h : (Fin n → Ω) → ℝ} {k : ℕ} (hkn : k < n)
    (hgap : heightInf Ω h k < heightInf Ω h (k + 1)) {x : Fin n → Ω}
    (hx : x ∉ heightFlag Ω h k) : heightInf Ω h (k + 1) ≤ h x := by
  by_contra hlt
  push Not at hlt
  obtain ⟨μ, h₁, h₂⟩ := exists_between (max_lt hlt hgap)
  refine hx ?_
  rw [← heightSpace_eq_heightFlag (by simpa using hkn) ((le_max_right _ _).trans_lt h₁) h₂]
  exact mem_heightSpace ((le_max_left _ _).trans h₁.le)

omit [IsAlgClosed Ω] in
include hQ in
/-- **`H_{L',c',Q}(y) ≤ n H_{L,c,Q}(φ' y)`**: the forms of `L'` are forms of `L` composed with
`φ'`, with the same exponents. -/
theorem absMulHeight_restrictSystem_le (y : Fin k → Ω) :
    (L.restrictSystem S c).absMulHeight ((L.restrictExp S c).weight (zero_lt_one.trans_le hQ))
      y ≤ n * L.absMulHeight (c.weight (zero_lt_one.trans_le hQ)) (S.inclLin Ω y) := by
  have hsel : ∀ {p : ℕ} (σ : Fin p ↪ Fin n) (f : AbsoluteValue K ℝ) i j,
      f (Splitting.selMat (K := K) σ i j) ≤ 1 := fun σ f i j ↦ by
    simp only [Splitting.selMat, submatrix_apply, id_eq, Matrix.one_apply]
    split_ifs <;> simp
  have h := absMulHeight_le_of_mul_eq (L₂ := L.restrictSystem S c) (L₁ := L) (Φ₂ := 1)
    (Φ₁ := S.incl) (a₂ := (L.restrictExp S c).weight (zero_lt_one.trans_le hQ))
    (a₁ := c.weight (zero_lt_one.trans_le hQ))
    (Ma := fun v ↦ Splitting.selMat (S.sel (L.arch v) (c.arch v)))
    (Mf := fun v ↦ Splitting.selMat (S.sel (L.fin v) (c.fin v))) (B := fun _ ↦ 1)
    (B' := fun _ ↦ 1)
    (fun v ↦ by rw [Matrix.mul_one, Splitting.selMat_mul]; rfl)
    (fun v ↦ by rw [Matrix.mul_one, Splitting.selMat_mul]; rfl)
    (fun v i j hij ↦ by rw [← Splitting.le_of_selMat_ne_zero hij]; rfl)
    (fun v i j hij ↦ by rw [← Splitting.le_of_selMat_ne_zero hij]; rfl)
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) (fun v i j ↦ hsel _ v.1 i j)
    (fun v i j ↦ hsel _ v.1 i j) (by simp [Function.HasFiniteMulSupport]) (Ω := Ω) y
  simpa [Matrix.map_one _ (map_zero _) (map_one _), Splitting.inclLin_apply] using h

omit [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω] in
/-- `w(T) = Σ c'`: the total exponent of the induced system is the weight of `T = φ'(Ω^k)`. -/
theorem sum_restrictExp {T : Submodule Ω (Fin n → Ω)} (hS : LinearMap.range (S.inclLin Ω) = T) :
    (L.restrictExp S c).sum = L.subspaceWeight c T := by
  rw [← subspaceWeight_top (L.restrictSystem S c) (L.restrictExp S c) (Ω := Ω),
    subspaceWeight_restrictSystem, Submodule.map_top, hS]

/-- The determinant of `L'` at every place is one of the minors `θ` of EF13 (18.1) for the
columns of `φ'`. -/
theorem det_restrictMat_mem_minorSet (A : Matrix (Fin n) (Fin n) K) (hA : A.det ≠ 0)
    (hAf : ∀ i, A i ∈ L.forms) (c' : Fin n → ℝ) :
    (S.restrictMat A c').det ∈ L.minorSet S.incl := by
  have h := S.restrictMat_det_ne_zero c' hA
  rw [restrictMat_eq S c'] at h ⊢
  exact L.det_mem_minorSet (fun s ↦ hAf _) h

omit [NumberField K] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω] in
/-- `φ'(Ω^k)` is the extension of the span of the columns of `φ'`. -/
theorem range_inclLin_eq_extendPi :
    LinearMap.range (S.inclLin Ω) = (span K (Set.range S.incl.col)).extendPi Ω := by
  rw [Splitting.inclLin, Matrix.range_mulVecLin, Submodule.extendPi_span, ← Set.range_comp]
  rfl

omit [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω] in
/-- **The determinant of `L'` against the minors** (EF13 (10.2)):
`1 ≤ Δ_{L'} (C(n,k)^{[K:ℚ]} H_L H₂(V))^{#θ - 1}`, relative to `K`, `V` the span of the columns
of `φ'`, when `L` contains `X_1, …, X_n`. -/
theorem one_le_mulDet_restrictSystem_mul (hL : L.HasUnitForms) (hkn : k ≤ n) :
    1 ≤ (L.restrictSystem S c).mulDet * ((n.choose k : ℝ) ^ finrank ℚ K * L.mulFormHeight *
      (span K (Set.range S.incl.col)).arakelovMulHeight) ^ (#(L.minorSet S.incl) - 1) := by
  set s := L.minorSet S.incl
  have hs := L.minorSet_nonempty (linearIndependent_incl S)
  have h0 := L.zero_notMem_minorSet (G := S.incl)
  have : Nonempty s := hs.coe_sort
  have hsup : ∀ f : AbsoluteValue K ℝ, 0 < ⨆ e : s, f e := fun f ↦
    (iInf_finset_pos hs h0 f).trans_le
      (ciInf_le_ciSup (Finite.bddBelow_range _) (Finite.bddAbove_range _))
  have hMpos : 0 < mulSupProd s := by
    refine mul_pos (prod_pos fun v _ ↦ pow_pos (hsup v.1) _) ?_
    rw [finprod_eq_prod _ (hasFiniteMulSupport_iSup_finset hs h0)]
    exact prod_pos fun v _ ↦ hsup v.1
  have h1 : mulSupProd s / mulRatioProd s ≤ (L.restrictSystem S c).mulDet :=
    mulSupProd_div_mulRatioProd_le hs h0
      (fun v ↦ L.det_restrictMat_mem_minorSet S _ (L.arch_det_ne_zero v) (L.arch_mem_forms v) _)
      (fun v ↦ L.det_restrictMat_mem_minorSet S _ (L.fin_det_ne_zero v) (L.fin_mem_forms v) _)
  have h2 := mulRatioProd_le hs h0
  have h3 := L.mulSupProd_minorSet_le hL hkn (linearIndependent_incl S)
  have hR := one_le_mulRatioProd hs h0
  have hs1 : #s = #s - 1 + 1 := (Nat.sub_add_cancel (card_pos.2 hs)).symm
  have h4 : (mulSupProd s ^ (#s - 1))⁻¹ ≤ (L.restrictSystem S c).mulDet := by
    refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_left hMpos.le
      (zero_lt_one.trans_le hR) h2).trans h1)
    conv_rhs => rw [hs1, pow_succ', ← div_div, div_self hMpos.ne', one_div]
  have hD := (L.restrictSystem S c).mulDet_pos
  rw [inv_le_iff_one_le_mul₀ (pow_pos hMpos _)] at h4
  refine h4.trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hMpos.le h3 _) hD.le

end Lemma103

/-- **The product of the first `k` infima** (EF13, proof of Lemma 10.3): if
`λ_1 ≤ ⋯ ≤ λ_n`, `λ_k ≤ q λ_{k+1}` with `0 ≤ q` and `λ_1 ⋯ λ_n ≤ C` with `C ≥ 1`, then
`(λ_1 ⋯ λ_k)^n ≤ q^{k(n-k)} Cⁿ`. -/
theorem prod_range_pow_le {lam : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n) (h0 : ∀ i, 0 ≤ lam i)
    (hmono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ n → lam i ≤ lam j) {q C : ℝ} (hq : 0 ≤ q)
    (hgap : lam k ≤ q * lam (k + 1)) (hC : 1 ≤ C) (hprod : ∏ i ∈ range n, lam (i + 1) ≤ C) :
    (∏ i ∈ range k, lam (i + 1)) ^ n ≤ q ^ (k * (n - k)) * C ^ n := by
  set P := ∏ i ∈ range k, lam (i + 1)
  set U := ∏ i ∈ Ico k n, lam (i + 1)
  have hP0 : 0 ≤ P := prod_nonneg fun i _ ↦ h0 _
  have hPU : P * U ≤ C := by rwa [prod_range_mul_prod_Ico _ hkn]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [P, range_zero, prod_empty, one_pow, zero_mul, pow_zero, one_mul]
    exact one_le_pow₀ hC
  have hPk : P ≤ lam k ^ k := by
    calc P ≤ ∏ _i ∈ range k, lam k :=
          prod_le_prod₀ (fun i _ ↦ h0 _) fun i hi ↦ hmono _ _ (by omega)
            (by have := mem_range.1 hi; omega) hkn
      _ = lam k ^ k := by rw [prod_const, card_range]
  have hU : lam (k + 1) ^ (n - k) ≤ U := by
    calc lam (k + 1) ^ (n - k) = ∏ _i ∈ Ico k n, lam (k + 1) := by rw [prod_const, Nat.card_Ico]
      _ ≤ U := prod_le_prod₀ (fun i _ ↦ h0 _) fun i hi ↦ by
          have := mem_Ico.1 hi
          exact hmono _ _ (by omega) (by omega) (by omega)
  have hn : n = k + (n - k) := by omega
  calc P ^ n = P ^ k * P ^ (n - k) := by rw [← pow_add, ← hn]
    _ ≤ P ^ k * ((q * lam (k + 1)) ^ k) ^ (n - k) := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP0 ?_ _) (pow_nonneg hP0 _)
        exact hPk.trans (pow_le_pow_left₀ (h0 _) hgap _)
    _ = q ^ (k * (n - k)) * (P * lam (k + 1) ^ (n - k)) ^ k := by ring
    _ ≤ q ^ (k * (n - k)) * (P * U) ^ k := by
        gcongr
        exact mul_nonneg hP0 (pow_nonneg (h0 _) _)
    _ ≤ q ^ (k * (n - k)) * C ^ k := by
        gcongr
        exact mul_nonneg hP0 (prod_nonneg fun i _ ↦ h0 _)
    _ ≤ q ^ (k * (n - k)) * C ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC hkn) (pow_nonneg hq _)

/-- `k (n - k) ≥ n - 1` for `0 < k < n`. -/
theorem sub_one_le_mul_sub {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    (n : ℝ) - 1 ≤ k * (n - k) := by
  have : (n - 1 : ℕ) ≤ k * (n - k) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l, n = j + 1 + l + 1 := ⟨n - (j + 1) - 1, by omega⟩
    simp only [show j + 1 + l + 1 - (j + 1) = l + 1 by omega, show j + 1 + l + 1 - 1 = j + l + 1
      by omega]
    nlinarith
  have h := (Nat.cast_le (α := ℝ)).2 this
  push_cast [Nat.cast_sub hkn.le, Nat.cast_sub (by omega : 1 ≤ n)] at h
  exact h

omit [IsAlgClosed Ω] in
/-- A gap `λ_k ≤ Q^{-δ/(n-1)} λ_{k+1}` with `Q > 1`, `δ > 0` is strict. -/
theorem successiveInf_lt_of_le {a : FormWeight K (Fin n)} {k : ℕ} (hk0 : 0 < k) (hkn : k < n)
    {Q δ : ℝ} (hQ : 1 < Q) (hδ : 0 < δ) (hpos : 0 < L.successiveInf a Ω (k + 1))
    (hgap : L.successiveInf a Ω k ≤ Q ^ (-(δ / (n - 1))) * L.successiveInf a Ω (k + 1)) :
    L.successiveInf a Ω k < L.successiveInf a Ω (k + 1) := by
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    linarith
  have hq1 : Q ^ (-(δ / (n - 1))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hQ (neg_lt_zero.2 (div_pos hδ hn1))
  exact hgap.trans_lt (by nlinarith)

/-- **EF13 Lemma 10.3, the main inequality**: let `(L, c)` satisfy (8.3), (8.4), (8.8), (8.9),
`r ≤ R` forms, `Q > 1`, `δ > 0`, `0 < k < n` with `λ_k ≤ Q^{-δ/(n-1)} λ_{k+1}`, and let `φ'` map
onto `T = T_k(Q)`. With `V` the span of the columns of `φ'` and `h = H₂(V)^{1/[K:ℚ]}`,
`Q^δ ≤ (k^{k/2} nᵏ 2^{n(n-1)/2} H_L)ⁿ (C(n,k) H_L h)^{n Rᵏ}`. -/
theorem rpow_le_mul_arakelovMulHeight (hLs : L.IsNormalSemistable c Ω) {R : ℕ}
    (hR : #L.forms ≤ R) {k m : ℕ} (S : Splitting K n k m) (hk0 : 0 < k) (hkn : k < n)
    {Q δ : ℝ} (hQ : 1 < Q) (hδ : 0 < δ)
    (hgap : L.successiveInf (c.weight (zero_lt_one.trans hQ)) Ω k ≤
      Q ^ (-(δ / (n - 1))) * L.successiveInf (c.weight (zero_lt_one.trans hQ)) Ω (k + 1))
    (hS : LinearMap.range (S.inclLin Ω) = L.infFlag (c.weight (zero_lt_one.trans hQ)) Ω k) :
    Q ^ δ ≤ (√k ^ k * n ^ k * (√2 ^ (n * (n - 1)) * L.absFormHeight)) ^ n *
      (n.choose k * L.absFormHeight *
        (span K (Set.range S.incl.col)).arakelovMulHeight ^ ((finrank ℚ K : ℝ)⁻¹)) ^
          (n * R ^ k) := by
  have hQ1 : 1 ≤ Q := hQ.le
  have hQ0 : 0 < Q := zero_lt_one.trans hQ
  set a := c.weight hQ0
  set lam : ℕ → ℝ := fun i ↦ L.successiveInf a Ω i with hlam
  have hn : 0 < n := by omega
  have hpos : ∀ i, 0 < i → i ≤ n → 0 < lam i := fun i hi hin ↦ by
    have := L.successiveInf_pos a (Ω := Ω) ⟨i - 1, by omega⟩
    simpa [Nat.sub_add_cancel hi] using this
  set θ := δ / (n - 1) with hθdef
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    linarith
  have hlt : lam k < lam (k + 1) :=
    L.successiveInf_lt_of_le hk0 hkn hQ hδ (hpos (k + 1) (by omega) (by omega)) hgap
  set T := L.infFlag a Ω k
  have hTk : finrank Ω T = k := finrank_heightFlag (by simpa using hkn) hlt
  have hTne : T ≠ ⊤ := fun h ↦ by
    rw [h, finrank_top, Module.finrank_fin_fun] at hTk
    omega
  set L' := L.restrictSystem S c
  set c' := L.restrictExp S c
  set a' := c'.weight hQ0
  have hc' : c'.sum ≤ 0 := by
    rw [L.sum_restrictExp c S hS]
    exact hLs.subspaceWeight_le T hTne
  -- the infima of `L'`
  have hle : ∀ y, L'.absMulHeight a' y ≤ n * L.absMulHeight a (S.inclLin Ω y) :=
    L.absMulHeight_restrictSystem_le c S hQ1
  have hθoff : ∀ x ∉ T, lam (k + 1) ≤ L.absMulHeight a x := fun x hx ↦
    le_of_notMem_heightFlag hkn hlt hx
  have hinf : ∀ i : Fin k, L'.successiveInf a' Ω (i + 1) ≤ n * lam (i + 1) := fun i ↦
    heightInf_le_mul_of_lt (S.inclLin Ω) hS (Nat.cast_pos.2 hn) hle hθoff (by omega)
      ((heightInf_mono (by omega) (by simp; omega)).trans_lt hlt)
  have hP' := L'.le_prod_successiveInf_weight (Ω := Ω) hk0 c' hQ0
  set P := ∏ i : Fin k, lam (i + 1)
  have hprod' : ∏ i : Fin k, L'.successiveInf a' Ω (i + 1) ≤ (n : ℝ) ^ k * P := by
    calc _ ≤ ∏ i : Fin k, ((n : ℝ) * lam (i + 1)) :=
          prod_le_prod₀ (fun i _ ↦ heightInf_nonneg _) fun i _ ↦ hinf i
      _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have hsk : 0 < √(k : ℝ) ^ k := pow_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 hk0)) _
  have hΔ' : L'.absDet ≤ √k ^ k * n ^ k * P := by
    have h1 : L'.absDet ≤ L'.absDet * Q ^ (-c'.sum) :=
      le_mul_of_one_le_right L'.absDet_pos.le (Real.one_le_rpow hQ1 (neg_nonneg.2 hc'))
    have h2 := hP'.trans hprod'
    rw [inv_mul_le_iff₀ hsk] at h2
    exact h1.trans (h2.trans_eq (by ring))
  -- `P^n ≤ Q^{-δ} (2^{n(n-1)/2} H_L)^n`
  have hH1 : 1 ≤ L.absFormHeight := Real.one_le_rpow L.one_le_mulFormHeight (by positivity)
  set C₁ := √2 ^ (n * (n - 1)) * L.absFormHeight
  have hC₁ : 1 ≤ C₁ :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (Real.one_le_sqrt.2 one_le_two)) hH1
  have hup := L.prod_successiveInf_weight_le (Ω := Ω) hn c hQ0
  rw [hLs.sum_eq_zero, neg_zero, Real.rpow_zero, mul_one] at hup
  have hup' : ∏ i ∈ range n, lam (i + 1) ≤ C₁ := by
    rw [← Fin.prod_univ_eq_prod_range (fun i ↦ lam (i + 1))]
    exact hup.trans (mul_le_mul_of_nonneg_left L.absDet_le_absFormHeight (by positivity))
  have hPn := prod_range_pow_le (lam := lam) hkn.le (fun i ↦ heightInf_nonneg _)
    (fun i j _ hij hj ↦ heightInf_mono hij (by simpa using hj)) (Real.rpow_nonneg hQ0.le _)
    hgap hC₁ hup'
  rw [← Fin.prod_univ_eq_prod_range (fun i ↦ lam (i + 1))] at hPn
  have hqpow : (Q ^ (-θ)) ^ (k * (n - k)) ≤ Q ^ (-δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]
    refine Real.rpow_le_rpow_of_exponent_le hQ1 ?_
    have h1 := sub_one_le_mul_sub hk0 hkn
    have h2 : θ * (n - 1) = δ := by rw [hθdef]; field_simp
    push_cast [Nat.cast_sub hkn.le]
    nlinarith
  set A := √(k : ℝ) ^ k * n ^ k * C₁
  have hA : L'.absDet ^ n ≤ A ^ n * Q ^ (-δ) :=
    calc L'.absDet ^ n ≤ (√k ^ k * n ^ k * P) ^ n := pow_le_pow_left₀ L'.absDet_pos.le hΔ' n
      _ = (√k ^ k * n ^ k) ^ n * P ^ n := by ring
      _ ≤ (√k ^ k * n ^ k) ^ n * ((Q ^ (-θ)) ^ (k * (n - k)) * C₁ ^ n) := by gcongr
      _ ≤ (√k ^ k * n ^ k) ^ n * (Q ^ (-δ) * C₁ ^ n) := by gcongr
      _ = A ^ n * Q ^ (-δ) := by ring
  -- the minors
  have hone := L.one_le_mulDet_restrictSystem_mul c S hLs.hasUnitForms hkn.le
  set V' := span K (Set.range S.incl.col)
  set d := finrank ℚ K
  have hd0 : d ≠ 0 := finrank_pos.ne'
  set h := V'.arakelovMulHeight ^ ((d : ℝ)⁻¹)
  have hh1 : 1 ≤ h := Real.one_le_rpow V'.one_le_arakelovMulHeight (by positivity)
  set B := (n.choose k : ℝ) * L.absFormHeight * h
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.choose_pos hkn.le) hH1) hh1
  have hMeq : (n.choose k : ℝ) ^ d * L.mulFormHeight * V'.arakelovMulHeight = B ^ d := by
    rw [mul_pow, mul_pow, absFormHeight, Real.rpow_inv_natCast_pow
      (zero_le_one.trans L.one_le_mulFormHeight) hd0, Real.rpow_inv_natCast_pow
      (zero_le_one.trans V'.one_le_arakelovMulHeight) hd0]
  have hDeq : L'.mulDet = L'.absDet ^ d := by
    rw [absDet, Real.rpow_inv_natCast_pow L'.mulDet_pos.le hd0]
  rw [hMeq, hDeq, ← pow_mul, mul_comm d, pow_mul, ← mul_pow] at hone
  have hone' : 1 ≤ L'.absDet * B ^ (#(L.minorSet S.incl) - 1) := by
    by_contra hlt'
    push Not at hlt'
    exact (pow_lt_one₀ (mul_nonneg L'.absDet_pos.le (pow_nonneg (zero_le_one.trans hB1) _))
      hlt' hd0).not_ge hone
  have hcard : #(L.minorSet S.incl) - 1 ≤ R ^ k :=
    (Nat.sub_le _ _).trans ((L.card_minorSet_le _).trans (Nat.pow_le_pow_left hR k))
  have hQδ : 0 < Q ^ δ := Real.rpow_pos_of_pos hQ0 _
  calc Q ^ δ = Q ^ δ * 1 ^ n := by rw [one_pow, mul_one]
    _ ≤ Q ^ δ * (L'.absDet * B ^ (#(L.minorSet S.incl) - 1)) ^ n := by gcongr
    _ = Q ^ δ * L'.absDet ^ n * B ^ (n * (#(L.minorSet S.incl) - 1)) := by
        rw [mul_pow, ← pow_mul, mul_comm (#(L.minorSet S.incl) - 1)]
        ring
    _ ≤ Q ^ δ * (A ^ n * Q ^ (-δ)) * B ^ (n * R ^ k) := by
        gcongr
    _ = A ^ n * B ^ (n * R ^ k) := by
        rw [Real.rpow_neg hQ0.le]
        field_simp

/-- The constant of EF13 Lemma 10.3: `k^{k/2} nᵏ 2^{n(n-1)/2} H ≤ 2^{3n²} H`. -/
theorem sqrt_pow_mul_pow_mul_le {n k : ℕ} (hkn : k ≤ n) {H : ℝ} (hH : 0 ≤ H) :
    √(k : ℝ) ^ k * n ^ k * (√2 ^ (n * (n - 1)) * H) ≤ 2 ^ (3 * n ^ 2) * H := by
  have h2n : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self.le
  have hpow : ∀ x : ℝ, 0 ≤ x → x ≤ n → x ^ k ≤ 2 ^ (n ^ 2) := fun x hx0 hx ↦
    calc x ^ k ≤ (2 ^ n : ℝ) ^ k := pow_le_pow_left₀ hx0 (hx.trans h2n) _
      _ ≤ (2 ^ n : ℝ) ^ n := pow_le_pow_right₀ (one_le_pow₀ one_le_two) hkn
      _ = 2 ^ (n ^ 2) := by rw [← pow_mul, sq]
  have hk : √(k : ℝ) ≤ n := by
    refine (Real.sqrt_le_sqrt (by exact_mod_cast hkn : (k : ℝ) ≤ n)).trans ?_
    exact Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_self_pow two_ne_zero n⟩
  have hs : √(2 : ℝ) ^ (n * (n - 1)) ≤ 2 ^ (n ^ 2) :=
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩) _).trans
      (pow_le_pow_right₀ one_le_two (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  calc √(k : ℝ) ^ k * n ^ k * (√2 ^ (n * (n - 1)) * H)
      ≤ 2 ^ (n ^ 2) * 2 ^ (n ^ 2) * (2 ^ (n ^ 2) * H) := by
        gcongr
        · exact hpow _ (Real.sqrt_nonneg _) hk
        · exact hpow _ (Nat.cast_nonneg _) le_rfl
    _ = 2 ^ (3 * n ^ 2) * H := by ring

/-- **EF13 Lemma 10.3**, relative to `K`: under (8.3), (8.4), (8.8), (8.9), with `r ≤ R` forms,
`n ≤ R`, `Q > 1`, `δ > 0`, a gap `λ_k ≤ Q^{-δ/(n-1)} λ_{k+1}` at `0 < k < n`, and `Q` large,
`(2^{3n²} H_L)^{3nRⁿ} ≤ Q^δ`, the subspace `V ⊆ Kⁿ` with `V ⊗ Ω = T_k(Q)` has
`H₂(V)^{1/[K:ℚ]} ≥ Q^{δ/3Rⁿ}`. EF13's `λ_1 ≤ Q^{-δ}` is only used to find the gap. -/
theorem rpow_le_arakelovMulHeight_infFlag (hLs : L.IsNormalSemistable c Ω) {R : ℕ}
    (hR : #L.forms ≤ R) (hnR : n ≤ R) {k : ℕ} (hk0 : 0 < k) (hkn : k < n) {Q δ : ℝ}
    (hQ : 1 < Q) (hδ : 0 < δ)
    (hgap : L.successiveInf (c.weight (zero_lt_one.trans hQ)) Ω k ≤
      Q ^ (-(δ / (n - 1))) * L.successiveInf (c.weight (zero_lt_one.trans hQ)) Ω (k + 1))
    (hbig : (2 ^ (3 * n ^ 2) * L.absFormHeight) ^ (3 * n * R ^ n) ≤ Q ^ δ)
    {V : Submodule K (Fin n → K)}
    (hV : V.extendPi Ω = L.infFlag (c.weight (zero_lt_one.trans hQ)) Ω k) :
    Q ^ (δ / (3 * R ^ n)) ≤ V.arakelovMulHeight ^ ((finrank ℚ K : ℝ)⁻¹) := by
  have hQ0 : 0 < Q := zero_lt_one.trans hQ
  set a := c.weight hQ0
  set T := L.infFlag a Ω k
  have hpos : 0 < L.successiveInf a Ω (k + 1) := by
    have := L.successiveInf_pos a (Ω := Ω) ⟨k, hkn⟩
    simpa using this
  have hlt := L.successiveInf_lt_of_le hk0 hkn hQ hδ hpos hgap
  have hTk : finrank Ω T = k := finrank_heightFlag (by simpa using hkn) hlt
  have hTK : T.IsDefinedOver K := hV ▸ Submodule.isDefinedOver_extendPi V
  obtain ⟨S, hS⟩ := Splitting.exists_range_inclLin hTK
  revert S
  rw [hTk]
  intro S hS
  have hVS : span K (Set.range S.incl.col) = V :=
    Submodule.extendPi_injective (Ω := Ω) (by rw [← range_inclLin_eq_extendPi, hS, hV])
  have hmain := L.rpow_le_mul_arakelovMulHeight c hLs hR S hk0 hkn hQ hδ hgap hS
  rw [hVS] at hmain
  set d := finrank ℚ K
  set h := V.arakelovMulHeight ^ ((d : ℝ)⁻¹)
  have hh1 : 1 ≤ h := Real.one_le_rpow V.one_le_arakelovMulHeight (by positivity)
  have hH1 : 1 ≤ L.absFormHeight := Real.one_le_rpow L.one_le_mulFormHeight (by positivity)
  set X : ℝ := 2 ^ (3 * n ^ 2) * L.absFormHeight
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hH1
  have hR2 : 2 ≤ R := by omega
  have hRk : n * R ^ k ≤ R ^ n :=
    calc n * R ^ k ≤ R * R ^ k := Nat.mul_le_mul_right _ hnR
      _ = R ^ (k + 1) := by ring
      _ ≤ R ^ n := Nat.pow_le_pow_right (by omega) hkn
  have hexp : n + n * R ^ k ≤ n * R ^ n := by
    have : 1 + R ^ k ≤ R ^ n := by
      have h1 : 2 * R ^ k ≤ R ^ (k + 1) := by
        rw [pow_succ, mul_comm]
        exact Nat.mul_le_mul_left _ hR2
      have h2 : R ^ (k + 1) ≤ R ^ n := Nat.pow_le_pow_right (by omega) hkn
      have h3 : 1 ≤ R ^ k := Nat.one_le_pow _ _ (by omega)
      omega
    nlinarith
  have hA : √(k : ℝ) ^ k * n ^ k * (√2 ^ (n * (n - 1)) * L.absFormHeight) ≤ X :=
    sqrt_pow_mul_pow_mul_le hkn.le (zero_le_one.trans hH1)
  have hC : (n.choose k : ℝ) * L.absFormHeight ≤ X := by
    refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hH1)
    calc (n.choose k : ℝ) ≤ 2 ^ n := by exact_mod_cast n.choose_le_two_pow k
      _ ≤ 2 ^ (3 * n ^ 2) := pow_le_pow_right₀ one_le_two (by nlinarith)
  by_contra hcon
  push Not at hcon
  -- `h^{n Rᵏ} ≤ Q^{δ/3}`
  have hh : h ^ (n * R ^ k) ≤ Q ^ (δ / 3) := by
    calc h ^ (n * R ^ k) ≤ (Q ^ (δ / (3 * R ^ n))) ^ (n * R ^ k) :=
          pow_le_pow_left₀ (zero_le_one.trans hh1) hcon.le _
      _ = Q ^ (δ / (3 * R ^ n) * (n * R ^ k : ℕ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]
      _ ≤ Q ^ (δ / 3) := by
          refine Real.rpow_le_rpow_of_exponent_le hQ.le ?_
          have hRn : (0 : ℝ) < R ^ n := by positivity
          have hRk' : ((n * R ^ k : ℕ) : ℝ) ≤ R ^ n := by exact_mod_cast hRk
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have hXn : X ^ (n * R ^ n) ≤ Q ^ (δ / 3) := by
    have h1 : (X ^ (n * R ^ n)) ^ 3 ≤ (Q ^ (δ / 3)) ^ 3 := by
      rw [← pow_mul, ← Real.rpow_natCast (Q ^ (δ / 3)), ← Real.rpow_mul hQ0.le]
      convert hbig using 2
      · ring
      · push_cast; ring
    exact (pow_le_pow_iff_left₀ (pow_nonneg (zero_le_one.trans hX1) _)
      (Real.rpow_nonneg hQ0.le _) (by norm_num)).1 h1
  have hbound : Q ^ δ ≤ X ^ (n * R ^ n) * Q ^ (δ / 3) :=
    calc Q ^ δ ≤ _ := hmain
      _ ≤ X ^ n * (X * h) ^ (n * R ^ k) := by
          gcongr
      _ = X ^ (n + n * R ^ k) * h ^ (n * R ^ k) := by rw [mul_pow, pow_add]; ring
      _ ≤ X ^ (n * R ^ n) * Q ^ (δ / 3) := by
          gcongr
  have : Q ^ δ ≤ Q ^ (δ / 3) * Q ^ (δ / 3) :=
    hbound.trans (mul_le_mul_of_nonneg_right hXn (Real.rpow_nonneg hQ0.le _))
  rw [← Real.rpow_add hQ0] at this
  have := (Real.rpow_le_rpow_left_iff hQ).1 this
  linarith

end FormSystem

end NumberField

end
end IntervalSource34

-- Upstream file QuantitativeSubspace/FormWedgePoints.lean
section IntervalSource35
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.


/-!
# The points `ĥ_j(Q)` and the exponents `ĉ_{i,v₀}(Q)`

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, (11.8)–(11.17), Lemma 11.4 (11.21), (11.22) and
Lemma 11.6.

Let `(L, c)` satisfy (8.3), (8.4), (8.8), (8.9) and let `Q` satisfy (9.3), (9.4). Lemma 9.4 gives
`0 < k < n` with `λ_k ≤ Q^{-δ/(n-1)} λ_{k+1}`. Davenport's lemma (EF13 Lemma 11.3) gives a basis
`h_1, …, h_n` of `Ωⁿ` with local bounds `Q^{c_iw}` off `v₀` and `3^{n²} min(λ_i, λ_j)` above
`v₀`, with `h_1, …, h_k` spanning `T_k(Q)`. In the exterior power `Λ^{n-k}`, the wedges
`ĥ_J = h_{j_1} ∧ ⋯ ∧ h_{j_{n-k}}`, `J ≠ I_N = {k+1, …, n}`, span a hyperplane `T̂` with
`H₂(T̂) = H₂(T_k(Q)) ≥ Q^{δ/3Rⁿ}` (Lemmas 6.1, 10.3, i.e. Lemma 11.6), and they satisfy the bounds
(11.17): the local factors of `(L̂, ĉ)` are at most `1` off `v₀`, and above `v₀` the Plücker
coordinate at `I` is at most `Q^{ĉ_{I,v₀}(Q)}`, where `Q^{ĉ_{I,v₀}(Q)} = 3^{n³} topBound λ π I`
(11.15). Lemma 11.4: `Σ_I ĉ_{I,v₀}(Q) ≤ -δ/n` and `|ĉ_{I,v₀}(Q)| ≤ n`, the hypotheses of
Prop. 13.6.

The subsets are indexed by `Set.powersetCard (Fin n) (n - k)` with `k : Fin n` 0-based, as in
`FormExteriorPower.lean`: `topSet k = {k, …, n-1}` is EF13's `I_N`.

## Main results

* `NumberField.topBound_eq_prod`: `topBound` is a product of `n - k` distinct infima.
* `NumberField.FormSystem.abs_logb_topBound_le`: EF13 (11.22).
* `NumberField.FormSystem.sum_logb_topBound_le`: EF13 (11.21).
* `NumberField.FormSystem.exists_wedgePoints`: the points `ĥ_J` and exponents `ĉ_{I,v₀}(Q)` with
  (11.17), (11.21), (11.22) and Lemma 11.6.

This is milestone Q4.1b of `QuantitativeSubspace/README.md`.
-/



open Module Finset Matrix Submodule Filter Topology
open exteriorPower (plucker)

namespace NumberField

/-- `n 2^{n²} < 3^{n²}` for `n ≥ 1`, the room in Davenport's constant `3^{n²}`. -/
theorem mul_two_pow_sq_lt_three_pow_sq {n : ℕ} (hn : 1 ≤ n) : n * 2 ^ (n ^ 2) < 3 ^ (n ^ 2) := by
  have h4 : ∀ m : ℕ, 1 ≤ m → 2 * 2 ^ (2 * m + 1) ≤ 3 ^ (2 * m + 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m _ ih =>
      have e1 : 2 * 2 ^ (2 * (m + 1) + 1) = 4 * (2 * 2 ^ (2 * m + 1)) := by ring
      have e2 : 3 ^ (2 * (m + 1) + 1) = 9 * 3 ^ (2 * m + 1) := by ring
      omega
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have e1 : 2 ^ ((m + 1) ^ 2) = 2 ^ (m ^ 2) * 2 ^ (2 * m + 1) := by rw [← pow_add]; ring_nf
    have e2 : 3 ^ ((m + 1) ^ 2) = 3 ^ (m ^ 2) * 3 ^ (2 * m + 1) := by rw [← pow_add]; ring_nf
    rw [e1, e2]
    have := h4 m hm
    have hp : 0 < 2 ^ (2 * m + 1) := by positivity
    calc (m + 1) * (2 ^ (m ^ 2) * 2 ^ (2 * m + 1))
        ≤ 2 * m * (2 ^ (m ^ 2) * 2 ^ (2 * m + 1)) := Nat.mul_le_mul_right _ (by omega)
      _ = (m * 2 ^ (m ^ 2)) * (2 * 2 ^ (2 * m + 1)) := by ring
      _ < 3 ^ (m ^ 2) * (2 * 2 ^ (2 * m + 1)) := Nat.mul_lt_mul_of_pos_right ih (by positivity)
      _ ≤ 3 ^ (m ^ 2) * 3 ^ (2 * m + 1) := Nat.mul_le_mul_left _ this

/-! ### `topBound` as a product of `n - k` infima -/

section TopBound

variable {n : ℕ} {k : Fin n} {lam : Fin n → ℝ} {π : Equiv.Perm (Fin n)}

/-- **`topBound λ π I` is a product of `n - k` distinct `λ_i`** (EF13, proof of (11.22)): `ν_J`
for `J = π⁻¹(I)`, or `λ_{k-1} ∏_{i > k} λ_i` for `J = I_N`. -/
theorem topBound_eq_prod (hk : 0 < (k : ℕ)) (hpos : ∀ i, 0 < lam i)
    (I : Set.powersetCard (Fin n) (n - k)) :
    ∃ s : Finset (Fin n), #s = n - k ∧ topBound lam π I = ∏ i ∈ s, lam i := by
  classical
  unfold topBound
  split_ifs with h
  · set k' : Fin n := ⟨k - 1, by omega⟩
    have hkT : k ∈ (topSet k).val := (mem_topSet k).2 le_rfl
    have hk'T : k' ∉ (topSet k).val := fun h ↦ by
      have := (mem_topSet k).1 h
      simp only [k'] at this
      omega
    have hk'e : k' ∉ (topSet k).val.erase k := fun h ↦ hk'T (mem_of_mem_erase h)
    refine ⟨insert k' ((topSet k).val.erase k), ?_, ?_⟩
    · rw [card_insert_of_notMem hk'e, card_erase_of_mem hkT, (topSet k).prop]
      omega
    · have hI := (forall_le_symm_iff I).1 h
      have hprod : ∏ i ∈ I.val, lam (π.symm i) = ∏ i ∈ (topSet k).val, lam i := by
        rw [hI]
        simp [prod_map]
      rw [hprod, prod_insert hk'e, ← mul_prod_erase _ _ hkT]
      field_simp [(hpos k).ne']
  · refine ⟨I.val.map π.symm.toEmbedding, ?_, ?_⟩
    · rw [card_map, I.prop]
    · rw [prod_map]
      rfl

end TopBound

namespace FormSystem

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {Ω : Type*} [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω] (L : FormSystem K (Fin n)) (c : FormExponent K (Fin n))

/-! ### EF13 Lemma 11.4, (11.21) and (11.22) -/

/-- **EF13 (11.22)**: `|ĉ_{I,v₀}(Q)| ≤ n` for `Q^{ĉ_{I,v₀}(Q)} = 3^{n³} topBound λ π I`, from
Lemma 9.3 and `3^{n³} ≤ Q^{1/2}`. -/
theorem abs_logb_topBound_le (hn : 0 < n) (hc₀ : c.sum = 0)
    (hc : (∑ v, ⨆ i, c.arch v i) + ∑ᶠ v, ⨆ i, c.fin v i ≤ 1) {Q : ℝ} (hQ : 1 < Q)
    (hQ₁ : n * L.absFormHeight ^ ((L.forms.card.choose n : ℕ) : ℝ) ≤ Q ^ (1 / (3 * n) : ℝ))
    (hQ₂ : √2 ^ (n * (n - 1)) * L.absDet ≤ Q ^ (1 / 6 : ℝ))
    (hQ₃ : (3 : ℝ) ^ (n ^ 3) ≤ Q ^ (1 / 2 : ℝ)) {k : Fin n} (hk : 0 < (k : ℕ))
    (π : Equiv.Perm (Fin n)) (I : Set.powersetCard (Fin n) (n - k)) :
    |Real.logb Q (3 ^ (n ^ 3) * topBound
      (fun i : Fin n ↦ L.successiveInf (c.weight (zero_lt_one.trans hQ)) Ω (i + 1)) π I)| ≤ n := by
  have hQ0 : 0 < Q := zero_lt_one.trans hQ
  set lam : Fin n → ℝ := fun i ↦ L.successiveInf (c.weight hQ0) Ω (i + 1)
  have hpos : ∀ i, 0 < lam i := L.successiveInf_pos _
  obtain ⟨s, hs, hst⟩ := topBound_eq_prod (π := π) hk hpos I
  have hlow := L.rpow_le_prod_successiveInf c hn hc hQ.le hQ₁ s (Ω := Ω)
  have hup := L.prod_successiveInf_le_rpow c hn hc₀ hc hQ.le hQ₁ hQ₂ s (Ω := Ω)
  have hP : 0 < topBound lam π I := topBound_pos hpos I
  have hD : (1 : ℝ) ≤ 3 ^ (n ^ 3) := one_le_pow₀ (by norm_num)
  have hsn : (#s : ℝ) = n - k := by rw [hs, Nat.cast_sub (by omega)]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn : (k : ℝ) ≤ n - 1 := by
    have : (k : ℕ) + 1 ≤ n := k.2
    have h' : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast this
    linarith
  rw [abs_le]
  constructor
  · -- `Q^{-n} ≤ 3^{n³} topBound`
    rw [Real.le_logb_iff_rpow_le hQ (by positivity)]
    calc Q ^ (-(n : ℝ)) ≤ Q ^ (-(#s + 1 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hQ.le (by rw [hsn]; linarith)
      _ ≤ topBound lam π I := by rw [hst]; exact hlow
      _ ≤ 3 ^ (n ^ 3) * topBound lam π I := le_mul_of_one_le_left hP.le hD
  · -- `3^{n³} topBound ≤ Q^n`
    rw [Real.logb_le_iff_le_rpow hQ (by positivity)]
    calc 3 ^ (n ^ 3) * topBound lam π I ≤ Q ^ (1 / 2 : ℝ) * Q ^ ((n - #s + 1 / 2) : ℝ) := by
          rw [hst]
          exact mul_le_mul hQ₃ hup (prod_nonneg fun i _ ↦ (hpos i).le)
            (Real.rpow_nonneg hQ0.le _)
      _ = Q ^ ((n - #s + 1) : ℝ) := by rw [← Real.rpow_add hQ0]; ring_nf
      _ ≤ Q ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ.le (by rw [hsn]; linarith)

/-- **EF13 (11.21)**: `Σ_I ĉ_{I,v₀}(Q) ≤ -δ/n`, from (9.2), the gap `λ_k ≤ Q^{-δ/(n-1)} λ_{k+1}`
and `(3^{n³} 2^{n(n-1)/2} H_L)^{2ⁿ} ≤ Q^{δ/n(n-1)}`. -/
theorem sum_logb_topBound_le (hn : 2 ≤ n) (hc₀ : c.sum = 0) {Q δ : ℝ}
    (hQ : 1 < Q)
    (hQ₄ : (3 ^ (n ^ 3) * (√2 ^ (n * (n - 1)) * L.absFormHeight)) ^ (2 ^ n) ≤
      Q ^ (δ / (n * (n - 1))))
    {k : Fin n} (hk : 0 < (k : ℕ))
    (hgap : L.successiveInf (c.weight (zero_lt_one.trans hQ)) Ω k ≤
      Q ^ (-(δ / (n - 1))) * L.successiveInf (c.weight (zero_lt_one.trans hQ)) Ω (k + 1))
    (π : Equiv.Perm (Fin n)) :
    ∑ I : Set.powersetCard (Fin n) (n - k), Real.logb Q (3 ^ (n ^ 3) * topBound
      (fun i : Fin n ↦ L.successiveInf (c.weight (zero_lt_one.trans hQ)) Ω (i + 1)) π I) ≤
        -δ / n := by
  have hQ0 : 0 < Q := zero_lt_one.trans hQ
  set lam : Fin n → ℝ := fun i ↦ L.successiveInf (c.weight hQ0) Ω (i + 1)
  have hpos : ∀ i, 0 < lam i := L.successiveInf_pos _
  rw [sum_logb_topBound hk hpos (by positivity) Q]
  set D : ℝ := 3 ^ (n ^ 3)
  set C : ℝ := √2 ^ (n * (n - 1)) * L.absFormHeight
  set N := n.choose (n - k)
  set N' := (n - 1).choose (n - k - 1)
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hH1 : 1 ≤ L.absFormHeight := Real.one_le_rpow L.one_le_mulFormHeight (by positivity)
  have hC : 1 ≤ C :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (Real.one_le_sqrt.2 one_le_two)) hH1
  have hup := L.prod_successiveInf_weight_le (Ω := Ω) (by omega) c hQ0
  rw [hc₀, neg_zero, Real.rpow_zero, mul_one] at hup
  have hprodC : ∏ i, lam i ≤ C := hup.trans (mul_le_mul_of_nonneg_left L.absDet_le_absFormHeight
    (by positivity))
  have hratio : lam ⟨k - 1, by omega⟩ / lam k ≤ Q ^ (-(δ / (n - 1))) := by
    rw [div_le_iff₀ (hpos k)]
    have e1 : lam ⟨k - 1, by omega⟩ = L.successiveInf (c.weight hQ0) Ω k := by
      simp only [lam]
      congr 1
      omega
    have e2 : lam k = L.successiveInf (c.weight hQ0) Ω (k + 1) := rfl
    rw [e1, e2]
    exact hgap
  have hN : N ≤ 2 ^ n := Nat.choose_le_two_pow n _
  have hN' : N' ≤ 2 ^ n := (Nat.choose_le_two_pow _ _).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n 1))
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hprod0 : 0 ≤ ∏ i, lam i := prod_nonneg fun i _ ↦ (hpos i).le
  have hbound : D ^ N * ((∏ i, lam i) ^ N' * (lam ⟨k - 1, by omega⟩ / lam k)) ≤
      Q ^ (-δ / n) := by
    calc D ^ N * ((∏ i, lam i) ^ N' * (lam ⟨k - 1, by omega⟩ / lam k))
        ≤ D ^ (2 ^ n) * (C ^ (2 ^ n) * Q ^ (-(δ / (n - 1)))) :=
          mul_le_mul (pow_le_pow_right₀ hD hN)
            (mul_le_mul ((pow_le_pow_left₀ hprod0 hprodC _).trans (pow_le_pow_right₀ hC hN'))
              hratio (div_nonneg (hpos _).le (hpos _).le) (pow_nonneg (zero_le_one.trans hC) _))
            (mul_nonneg (pow_nonneg hprod0 _) (div_nonneg (hpos _).le (hpos _).le))
            (pow_nonneg (zero_le_one.trans hD) _)
      _ = (D * C) ^ (2 ^ n) * Q ^ (-(δ / (n - 1))) := by ring
      _ ≤ Q ^ (δ / (n * (n - 1))) * Q ^ (-(δ / (n - 1))) := by gcongr
      _ = Q ^ (-δ / n) := by
          rw [← Real.rpow_add hQ0]
          congr 1
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          field_simp
          ring
  have hpos' : 0 < D ^ N * ((∏ i, lam i) ^ N' * (lam ⟨k - 1, by omega⟩ / lam k)) :=
    mul_pos (pow_pos (zero_lt_one.trans_le hD) _) (mul_pos (pow_pos (prod_pos fun i _ ↦ hpos i) _)
      (div_pos (hpos _) (hpos _)))
  rw [Real.logb_le_iff_le_rpow hQ hpos']
  exact hbound

/-! ### Davenport's points and their wedges -/

omit [IsAlgClosed Ω] in
/-- **EF13 (11.1)**: an `ε > 0` with `(1+ε)² λ_i < λ_{i+1}` at every jump and
`(1+ε)^{n+1} n 2^{n²} ≤ 3^{n²}`. -/
theorem exists_eps_davenport (hn : 0 < n) (a : FormWeight K (Fin n)) :
    ∃ ε > 0, (∀ i : ℕ, i + 1 < n → L.successiveInf a Ω (i + 1) < L.successiveInf a Ω (i + 2) →
      (1 + ε) ^ 2 * L.successiveInf a Ω (i + 1) < L.successiveInf a Ω (i + 2)) ∧
      (1 + ε) ^ (n + 1) * n * 2 ^ (n ^ 2) ≤ 3 ^ (n ^ 2) := by
  set lam := fun i ↦ L.successiveInf a Ω i
  have h1 : ∀ i : Fin n, ∀ᶠ ε in 𝓝 (0 : ℝ), (i : ℕ) + 1 < n → lam (i + 1) < lam (i + 2) →
      (1 + ε) ^ 2 * lam (i + 1) < lam (i + 2) := by
    intro i
    by_cases h : (i : ℕ) + 1 < n ∧ lam (i + 1) < lam (i + 2)
    · have ht : Tendsto (fun ε : ℝ ↦ (1 + ε) ^ 2 * lam (i + 1)) (𝓝 0)
          (𝓝 ((1 + 0) ^ 2 * lam (i + 1))) :=
        ((continuous_const.add continuous_id).pow 2 |>.mul continuous_const).tendsto 0
      rw [add_zero, one_pow, one_mul] at ht
      exact (ht.eventually (gt_mem_nhds h.2)).mono fun ε hε _ _ ↦ hε
    · exact Eventually.of_forall fun ε h1 h2 ↦ absurd ⟨h1, h2⟩ h
  have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), (1 + ε) ^ (n + 1) * n * 2 ^ (n ^ 2) ≤ (3 : ℝ) ^ (n ^ 2) := by
    have ht : Tendsto (fun ε : ℝ ↦ (1 + ε) ^ (n + 1) * n * 2 ^ (n ^ 2)) (𝓝 0)
        (𝓝 ((1 + 0) ^ (n + 1) * n * 2 ^ (n ^ 2))) :=
      ((((continuous_const.add continuous_id).pow (n + 1)).mul continuous_const).mul
        continuous_const).tendsto 0
    rw [add_zero, one_pow, one_mul] at ht
    have hlt : (n : ℝ) * 2 ^ (n ^ 2) < 3 ^ (n ^ 2) := by
      exact_mod_cast mul_two_pow_sq_lt_three_pow_sq hn
    exact (ht.eventually (gt_mem_nhds hlt)).mono fun ε hε ↦ hε.le
  have h3 := ((eventually_all.2 h1).and h2).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨ε, ⟨hε1, hε2⟩, hε⟩ := (h3.and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  exact ⟨ε, hε, fun i hi ↦ hε1 ⟨i, by omega⟩ hi, hε2⟩

/-- **The points `ĥ_J(Q)` and the exponents `ĉ_{I,v₀}(Q)`** (EF13 (11.8)–(11.17), Lemma 11.4
(11.21), (11.22), Lemma 11.6). Let `(L, c)` satisfy (8.3), (8.4), (8.8) at `v₀`, (8.9), with
`r ≤ R` forms and `n ≤ R`, and let `Q > 1` satisfy the size conditions of Lemmas 9.3, 10.3,
(11.21), (11.22), with Lemma 9.4's gap `λ_k ≤ Q^{-δ/(n-1)} λ_{k+1}` at `0 < k < n` (as
`k : Fin n`). Then there are a number field `E ⊆ Ω`, exponents `e = ĉ_{·,v₀}(Q)` and points
`x_J ∈ E^{C(n,n-k)}` such that:
* `|e_I| ≤ n` and `Σ_I e_I ≤ -δ/n`;
* for `J ≠ I_N`, the local factors of `x_J` for `(L̂, ĉ)` are at most `1` at the infinite places
  and at the finite places off `v₀`, and `‖x_J(I)‖_w ≤ Q^{e_I}` above `v₀`, in the relative
  normalization;
* the `x_J`, `J ≠ I_N`, are linearly independent and span the extension of a subspace `W` of
  `K^N`, `N = C(n, n-k)`, of dimension `N - 1` with `H₂(W)^{1/[K:ℚ]} ≥ Q^{δ/3Rⁿ}`. -/
theorem exists_wedgePoints (hLs : L.IsNormalSemistable c Ω) {v₀ : FinitePlace K}
    (hL₀ : L.fin v₀ = 1) (hc₀ : c.fin v₀ = 0) (hn : 2 ≤ n) {R : ℕ} (hR : #L.forms ≤ R)
    (hnR : n ≤ R) {Q δ : ℝ} (hQ : 1 < Q) (hδ : 0 < δ) (k : Fin n) (hk : 0 < (k : ℕ))
    (hgap' : L.successiveInf (c.weight (zero_lt_one.trans hQ)) Ω k ≤
      Q ^ (-(δ / (n - 1))) * L.successiveInf (c.weight (zero_lt_one.trans hQ)) Ω (k + 1))
    (hQ₁ : n * L.absFormHeight ^ ((L.forms.card.choose n : ℕ) : ℝ) ≤ Q ^ (1 / (3 * n) : ℝ))
    (hQ₂ : √2 ^ (n * (n - 1)) * L.absDet ≤ Q ^ (1 / 6 : ℝ))
    (hQ₃ : (3 : ℝ) ^ (n ^ 3) ≤ Q ^ (1 / 2 : ℝ))
    (hQ₄ : (3 ^ (n ^ 3) * (√2 ^ (n * (n - 1)) * L.absFormHeight)) ^ (2 ^ n) ≤
      Q ^ (δ / (n * (n - 1))))
    (hbig : (2 ^ (3 * n ^ 2) * L.absFormHeight) ^ (3 * n * R ^ n) ≤ Q ^ δ) :
    ∃ (E : IntermediateField K Ω) (_ : NumberField E) (e : Set.powersetCard (Fin n) (n - k) → ℝ)
      (x : Set.powersetCard (Fin n) (n - k) → Set.powersetCard (Fin n) (n - k) → E),
      (∀ I, |e I| ≤ n) ∧ ∑ I, e I ≤ -δ / n ∧
      (∀ J ≠ topSet k, ∀ w : InfinitePlace E, (L.exteriorPower (n - k)).archFactor
        ((c.weight (zero_lt_one.trans hQ)).exteriorPower (n - k)) w (x J) ≤ 1) ∧
      (∀ J ≠ topSet k, ∀ w : FinitePlace E, w.under K ≠ v₀ → (L.exteriorPower (n - k)).finFactor
        ((c.weight (zero_lt_one.trans hQ)).exteriorPower (n - k)) w (x J) ≤ 1) ∧
      (∀ J ≠ topSet k, ∀ I, ∀ w : FinitePlace E, w.under K = v₀ →
        w (x J I) ≤ ((Q ^ e I) ^ finrank ℚ K) ^ w.localDegree K) ∧
      LinearIndepOn Ω (fun J I ↦ (x J I : Ω)) {J | J ≠ topSet k} ∧
      ∃ W : Submodule K (Fin (Fintype.card (Set.powersetCard (Fin n) (n - k))) → K),
        W.extendPi Ω = span Ω ((fun J ↦ (fun I ↦ (x J I : Ω)) ∘
          (Fintype.equivFin (Set.powersetCard (Fin n) (n - k))).symm) '' {J | J ≠ topSet k}) ∧
        finrank K W + 1 = Fintype.card (Set.powersetCard (Fin n) (n - k)) ∧
        Q ^ (δ / (3 * R ^ n)) ≤ W.arakelovMulHeight ^ ((finrank ℚ K : ℝ)⁻¹) := by
  classical
  have hQ0 : 0 < Q := zero_lt_one.trans hQ
  have hn0 : 0 < n := by omega
  set a := c.weight hQ0
  set lam : Fin n → ℝ := fun i ↦ L.successiveInf a Ω (i + 1) with hlam
  have hpos : ∀ i, 0 < lam i := L.successiveInf_pos a
  have hmono : Monotone lam := fun i j hij ↦
    heightInf_mono (by simpa using hij) (by simp [Nat.succ_le_of_lt j.2])
  -- Lemma 9.4's gap
  obtain ⟨k₀, hkn⟩ := k
  have hk0 : 0 < k₀ := hk
  have hgap : L.successiveInf a Ω k₀ ≤ Q ^ (-(δ / (n - 1))) * L.successiveInf a Ω (k₀ + 1) :=
    hgap'
  set k : Fin n := ⟨k₀, hkn⟩
  have hposk1 : 0 < L.successiveInf a Ω (k₀ + 1) := by simpa using hpos k
  have hlt := L.successiveInf_lt_of_le hk0 hkn hQ hδ hposk1 hgap
  -- Davenport's lemma
  obtain ⟨ε, hε, hεgap, hε3⟩ := L.exists_eps_davenport (Ω := Ω) hn0 a
  have hC : 1 < 1 + ε / 2 := by linarith
  obtain ⟨g₀, hg₀li, hg₀⟩ := exists_linearIndependent_le_mul Ω (L.absMulHeight a) hC
    (fun i ↦ by simpa using hpos ⟨i, by simpa using i.2⟩)
  set g : Fin n → Fin n → Ω := g₀ ∘ Fin.cast (Fintype.card_fin n).symm
  have hgli : LinearIndependent Ω g := hg₀li.comp _ (Fin.cast_injective _)
  have hg : ∀ j : Fin n, L.absMulHeight a (g j) ≤ (1 + ε / 2) * L.successiveInf a Ω (j + 1) :=
    fun j ↦ hg₀ _
  have ha : a.fin v₀ = 1 := by
    funext i
    simp [a, FormExponent.weight, hc₀]
  obtain ⟨E, hE, π, h, hspan, harch, hfin, hv0⟩ :=
    L.exists_davenport a hL₀ ha hn0 hε hεgap hε3 hgli hg
  set D : ℝ := 3 ^ (n ^ 3)
  set e : Set.powersetCard (Fin n) (n - (k : ℕ)) → ℝ :=
    fun I ↦ Real.logb Q (D * topBound (k := k) lam π I)
  set x : Set.powersetCard (Fin n) (n - (k : ℕ)) → Set.powersetCard (Fin n) (n - (k : ℕ)) → E :=
    fun J ↦ plucker (n - (k : ℕ)) fun r ↦ h (Set.powersetCard.ofFinEmbEquiv.symm J r)
  -- the matrix of the `h_j`
  set G : Matrix (Fin n) (Fin n) Ω := Matrix.of fun j i ↦ (h j i : Ω)
  have hGtop : ⊤ ≤ span Ω (Set.range G) := by
    have h1 := hspan n le_rfl
    have hu : {j : Fin n | (j : ℕ) < n} = Set.univ := Set.eq_univ_of_forall fun j ↦ j.2
    rw [hu, Set.image_univ, Set.image_univ] at h1
    rw [show Set.range G = Set.range fun j i ↦ (h j i : Ω) from rfl, h1,
      hgli.span_eq_top_of_card_eq_finrank' (by simp)]
  have hGli : LinearIndependent Ω G.row :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hGtop (by simp)
  have hGdet : G.det ≠ 0 :=
    ((Matrix.linearIndependent_row_iff_isUnit.1 hGli).map Matrix.detMonoidHom).ne_zero
  have hxG : ∀ J, (fun I ↦ (x J I : Ω)) = G.compound (n - (k : ℕ)) J := fun J ↦ by
    funext I
    rw [compound_row]
    exact (_root_.exteriorPower.plucker_map (algebraMap E Ω) (n - (k : ℕ)) _ I).symm
  refine ⟨E, hE, e, x, fun I ↦ ?_, ?_, fun J _ w ↦ ?_, fun J _ w hw ↦ ?_,
    fun J hJ I w hw ↦ ?_, ?_, ?_⟩
  · exact L.abs_logb_topBound_le c hn0 hLs.sum_eq_zero hLs.sum_iSup_le hQ hQ₁ hQ₂ hQ₃ hk π I
  · exact L.sum_logb_topBound_le c hn hLs.sum_eq_zero hQ hQ₄ hk hgap π
  · refine L.archFactor_exteriorPower_plucker_le a (by simp) w fun r ↦ ?_
    simpa using harch _ w
  · exact L.finFactor_exteriorPower_plucker_le a w fun r ↦ hfin _ w hw
  · -- above `v₀`
    set m := finrank ℚ K * w.localDegree K
    have hb : ∀ i j, w (h j (π i)) ≤ (3 ^ (n ^ 2) * min (lam i) (lam j)) ^ m := fun i j ↦ by
      rw [pow_mul]
      exact hv0 i j w hw
    have h2 := FinitePlace.apply_plucker_le_topBound w hk hpos hmono (by positivity) m hb hJ I
    have hP := topBound_pos (π := π) hpos I
    have hpow : ((3 : ℝ) ^ (n ^ 2)) ^ (n - (k : ℕ)) ≤ D := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by
        have : n - (k : ℕ) ≤ n := Nat.sub_le _ _
        calc n ^ 2 * (n - (k : ℕ)) ≤ n ^ 2 * n := Nat.mul_le_mul_left _ this
          _ = n ^ 3 := by ring)
    have hQe : Q ^ e I = D * topBound (k := k) lam π I :=
      Real.rpow_logb hQ0 hQ.ne' (mul_pos (by positivity) hP)
    rw [hQe, ← pow_mul]
    exact h2.trans (pow_le_pow_left₀ (mul_nonneg (by positivity) hP.le)
      (mul_le_mul_of_nonneg_right hpow hP.le) _)
  · -- linear independence
    have hrows : LinearIndependent Ω (G.compound (n - (k : ℕ))).row :=
      linearIndependent_row_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2
        (det_compound_ne_zero (n - (k : ℕ)) hGdet).isUnit)
    have : (fun J I ↦ (x J I : Ω)) = (G.compound (n - (k : ℕ))).row := funext hxG
    rw [this]
    exact hrows.linearIndepOn _
  · -- Lemma 11.6
    set T := L.infFlag a Ω k₀
    obtain ⟨V, hV⟩ := Submodule.exists_extendPi_eq (L.infFlag_isDefinedOver a k₀ (Ω := Ω))
    have hTk : finrank Ω T = k₀ := finrank_heightFlag (by simpa using hkn) hlt
    have hVk : finrank K V = k := by
      rw [← Submodule.finrank_extendPi (Ω := Ω), hV, hTk]
    have hH := L.rpow_le_arakelovMulHeight_infFlag c hLs hR hnR hk0 hkn hQ hδ hgap hbig hV
    -- `h_1, …, h_k` lie in `T_k(Q)`
    have hεk : (1 + ε / 2) * L.successiveInf a Ω k₀ < L.successiveInf a Ω (k₀ + 1) := by
      have hj := hεgap (k₀ - 1) (by omega) (by
        rw [show k₀ - 1 + 1 = k₀ by omega, show k₀ - 1 + 2 = k₀ + 1 by omega]
        exact hlt)
      rw [show k₀ - 1 + 1 = k₀ by omega, show k₀ - 1 + 2 = k₀ + 1 by omega] at hj
      have hk0' : 0 ≤ L.successiveInf a Ω k₀ := heightInf_nonneg _
      have : (1 + ε / 2) ≤ (1 + ε) ^ 2 := by nlinarith
      exact (mul_le_mul_of_nonneg_right this hk0').trans_lt hj
    have hgT : ∀ j : Fin n, (j : ℕ) < k₀ → g j ∈ T := fun j hj ↦ by
      by_contra hjT
      have h1 := le_of_notMem_heightFlag hkn hlt hjT
      have h2 : L.absMulHeight a (g j) ≤ (1 + ε / 2) * L.successiveInf a Ω k₀ :=
        (hg j).trans (mul_le_mul_of_nonneg_left (heightInf_mono (by omega) (by simp; omega))
          (by linarith))
      linarith
    have hGV : ∀ i : Fin n, (i : ℕ) < k → G i ∈ V.extendPi Ω := fun i hi ↦ by
      rw [hV]
      have hmem : G i ∈ span Ω ((fun j i ↦ (h j i : Ω)) '' {j | (j : ℕ) < k₀}) :=
        subset_span ⟨i, hi, rfl⟩
      rw [hspan k₀ hkn.le] at hmem
      exact span_le.2 (by rintro _ ⟨j, hj, rfl⟩; exact hgT j hj) hmem
    obtain ⟨W, hWspan, hWdim, hWH⟩ :=
      exists_extendPi_span_compound_eq G hGdet k (Fintype.equivFin _) hVk hGV
    refine ⟨W, ?_, hWdim, ?_⟩
    · rw [hWspan]
      congr 1
      refine Set.image_congr fun J _ ↦ ?_
      simp only [Function.comp_def]
      rw [← hxG J]
    · rw [hWH]
      exact hH

end FormSystem

end NumberField

end
end IntervalSource35
