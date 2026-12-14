import Proofs.NumberTheory.EFTwists
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Pi
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure

/-!
Adapted for Lean 4.36 from rwst/Subspace-Theorems at commit
30cdebcd87e4d990b3f08e1b3828b3bda7883c06. See Subspace-LICENSE.txt.
The original copyright and authorship are recorded at each source
boundary. The port groups imports and uses individual Lean sections.
Only the approximation-domain part of FormSystemFamily is needed.
-/

-- Upstream file DiophantineApproximation/ThresholdHeights.lean
section IntervalSource119
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






/-!
# The thresholds of the parametric Subspace Theorem, bounded by heights

The threshold `NumberField.parametricThreshold` of the interval form of Layer 6.1 is a formula in
local invariants of the forms: determinants and inverse matrices at the places of `S`, maximal
minors, and least heights of vectors in pattern spaces. This file bounds them by the heights of
the entries of the matrices of the forms.

## Main results

* `NumberField.logHeight₁_det_le`: the height of a determinant against the heights of the
  entries.
* `NumberField.logHeight₁_inv_apply_le`: the same for the entries of the inverse matrix
  (Cramer's rule).
* `NumberField.apply_le_exp_logHeight₁` and `NumberField.exp_neg_logHeight₁_le_apply`: the value
  of a nonzero element at one place of `S` lies between `H(x) ^ (-1)` and `H(x)`.
* `NumberField.formLogHeight`: the sum of the logarithmic heights of the entries of the matrices
  of the forms at the places of `S`. Everything below is bounded in terms of it, through
  `detLogBound` (the height of a determinant) and `invSizeBound` (the local size of an inverse).
* `NumberField.approxConst_le` and `NumberField.inv_le_approxConst`: the comparison constant of
  Layer 4.1 from both sides.
* `NumberField.pointHeightConst_le`, `NumberField.minimaThreshold_le`,
  `NumberField.rankThreshold_le` and `NumberField.wedgeWeightConst_le`: the constants of the
  minima bounds, of Lemma 7.5.12 and of the wedge weight.
* `NumberField.auxHeightConst_le` and `NumberField.sum_log_mulHeight₁_refFamily_le`: the constant
  of the auxiliary polynomial and the heights of the reference family of Layer 5.6.
* `NumberField.formLogHeight_wedgeForms_le`: the entries of the wedge forms are minors, so their
  height is bounded by that of the forms.
* `NumberField.kappaFactor_pow_le_normalKappa`: the constant `κ` of Lemma 7.5.21 from below.
* `NumberField.patternConst_le` and `NumberField.patternHeightBound_le`: the constants of the
  pattern vectors. A pattern space is the kernel of `patternMatrix` (`mem_patternSpace_iff`),
  built from the columns of the inverse matrices, so Siegel's lemma over `K`
  (`exists_ne_zero_mem_ker_absMulHeight_le`) bounds its least height (`patternHeight_le`).

This is part of Q0.2e of the `QuantitativeSubspace` roadmap.
-/



open Finset Module Height

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The height of a determinant**: if every entry of an `N × N` matrix has logarithmic height at
most `h`, the determinant has logarithmic height at most `d log N! + N! N h`. -/
theorem logHeight₁_det_le (M : Matrix n n K) {h : ℝ} (hM : ∀ i j, logHeight₁ (M i j) ≤ h) :
    logHeight₁ M.det ≤ totalWeight K * Real.log (Fintype.card n).factorial
      + (Fintype.card n).factorial * (Fintype.card n * h) := by
  rw [Matrix.det_apply]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [Finset.card_univ, Fintype.card_perm]
  refine add_le_add le_rfl ?_
  have hσ : ∀ σ : Equiv.Perm n,
      logHeight₁ (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ Fintype.card n * h := by
    intro σ
    have hsign : logHeight₁ (Equiv.Perm.sign σ • ∏ i, M (σ i) i)
        = logHeight₁ (∏ i, M (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> rw [h1] <;> simp
    rw [hsign]
    refine (logHeight₁_prod_le _ _).trans ?_
    calc ∑ i, logHeight₁ (M (σ i) i) ≤ ∑ _i : n, h := Finset.sum_le_sum fun i _ ↦ hM _ _
      _ = Fintype.card n * h := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc ∑ σ : Equiv.Perm n, logHeight₁ (Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ _σ : Equiv.Perm n, (Fintype.card n * h : ℝ) := Finset.sum_le_sum fun σ _ ↦ hσ σ
    _ = (Fintype.card n).factorial * (Fintype.card n * h) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- **Cramer's rule, in heights**: if every entry of an `N × N` matrix has logarithmic height at
most `h ≥ 0`, every entry of its inverse has logarithmic height at most
`2 (d log N! + N! N h)`. -/
theorem logHeight₁_inv_apply_le (M : Matrix n n K) {h : ℝ} (h0 : 0 ≤ h)
    (hM : ∀ i j, logHeight₁ (M i j) ≤ h) (i j : n) :
    logHeight₁ (M⁻¹ i j) ≤ 2 * (totalWeight K * Real.log (Fintype.card n).factorial
      + (Fintype.card n).factorial * (Fintype.card n * h)) := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_inv, two_mul]
  refine add_le_add (logHeight₁_det_le M hM) ?_
  rw [Matrix.adjugate_apply]
  refine logHeight₁_det_le _ fun a b ↦ ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · rw [logHeight₁_one]; exact h0
    · rw [logHeight₁_zero]; exact h0
  · exact hM a b

end Matrix

/-- **The value at an infinite place is at most the height.** -/
theorem InfinitePlace.apply_le_exp_logHeight₁ (w : InfinitePlace K) (x : K) :
    w x ≤ Real.exp (logHeight₁ x) := by
  rw [logHeight₁_eq_log_mulHeight₁, Real.exp_log (mulHeight₁_pos x)]
  exact (le_max_left _ _).trans (InfinitePlace.max_apply_one_le_mulHeight₁ w x)

/-- **The value at a finite place is at most the height.** -/
theorem FinitePlace.apply_le_exp_logHeight₁ (v : FinitePlace K) (x : K) :
    v x ≤ Real.exp (logHeight₁ x) := by
  rw [logHeight₁_eq_log_mulHeight₁, Real.exp_log (mulHeight₁_pos x)]
  exact (le_max_left _ _).trans (FinitePlace.max_apply_one_le_mulHeight₁ v x)

/-- **Liouville's inequality at an infinite place**: a nonzero element is at least the inverse of
its height there. -/
theorem InfinitePlace.exp_neg_logHeight₁_le_apply (w : InfinitePlace K) {x : K} (hx : x ≠ 0) :
    Real.exp (-logHeight₁ x) ≤ w x := by
  rw [Real.exp_neg, logHeight₁_eq_log_mulHeight₁, Real.exp_log (mulHeight₁_pos x)]
  have h := inv_mulHeight₁_le_prod_min_one_apply {w} (∅ : Finset (FinitePlace K)) hx
  rw [Finset.prod_singleton, Finset.prod_empty, mul_one] at h
  refine h.trans ((pow_le_of_le_one (le_min zero_le_one (w.1.nonneg x)) (min_le_left _ _)
    w.mult_ne_zero).trans (min_le_right _ _))

/-- **Liouville's inequality at a finite place**: a nonzero element is at least the inverse of its
height there. -/
theorem FinitePlace.exp_neg_logHeight₁_le_apply (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    Real.exp (-logHeight₁ x) ≤ v x := by
  rw [Real.exp_neg, logHeight₁_eq_log_mulHeight₁, Real.exp_log (mulHeight₁_pos x)]
  have h := inv_mulHeight₁_le_prod_min_one_apply (∅ : Finset (InfinitePlace K)) {v} hx
  rw [Finset.prod_singleton, Finset.prod_empty, one_mul] at h
  exact h.trans (min_le_right _ _)

/-- **The value at a place of `S` is at most the height.** -/
theorem sPlace_apply_le_exp_logHeight₁ {Sfin : Finset (FinitePlace K)}
    (t : InfinitePlace K ⊕ ↥Sfin) (x : K) : sPlace Sfin t x ≤ Real.exp (logHeight₁ x) := by
  rcases t with w | v
  · exact w.apply_le_exp_logHeight₁ x
  · exact (v : FinitePlace K).apply_le_exp_logHeight₁ x

/-- **Liouville's inequality at a place of `S`.** -/
theorem exp_neg_logHeight₁_le_sPlace_apply {Sfin : Finset (FinitePlace K)}
    (t : InfinitePlace K ⊕ ↥Sfin) {x : K} (hx : x ≠ 0) :
    Real.exp (-logHeight₁ x) ≤ sPlace Sfin t x := by
  rcases t with w | v
  · exact w.exp_neg_logHeight₁_le_apply hx
  · exact (v : FinitePlace K).exp_neg_logHeight₁_le_apply hx

/-- **The height of a tuple completed by `1`** is at most the product of the heights of its
entries. -/
theorem log_mulHeight_sum_elim_one_le {α : Type*} [Fintype α] (x : α → K) :
    Real.log (mulHeight (Sum.elim x fun _ : Unit ↦ (1 : K))) ≤ ∑ a, logHeight₁ (x a) := by
  classical
  have h := mulHeight_le_prod_mulHeight₁_div (Sum.elim x fun _ : Unit ↦ (1 : K)) (.inr ())
    one_ne_zero
  rw [Finset.prod_erase _ (by simp [mulHeight₁_one]), Fintype.prod_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr, div_one, mulHeight₁_one, Finset.prod_const_one,
    mul_one] at h
  simp_rw [logHeight₁_eq_log_mulHeight₁]
  rw [← Real.log_prod (fun a _ ↦ (mulHeight₁_pos _).ne')]
  exact Real.log_le_log (mulHeight_pos _) h

/-- The logarithmic height of a natural number is at most `d log n`. -/
theorem logHeight₁_natCast_le (n : ℕ) : logHeight₁ (n : K) ≤ totalWeight K * Real.log n := by
  have h := logHeight₁_sum_le (Finset.range n) fun _ ↦ (1 : K)
  simpa [logHeight₁_one] using h

/-- The logarithmic height of an integer is at most `d log |k|`. -/
theorem logHeight₁_intCast_le (k : ℤ) :
    logHeight₁ (k : K) ≤ totalWeight K * Real.log |(k : ℝ)| := by
  have h : logHeight₁ (k : K) = logHeight₁ ((k.natAbs : ℕ) : K) := by
    rcases Int.natAbs_eq k with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp
  have hk : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
  rw [h, ← hk]
  exact logHeight₁_natCast_le k.natAbs

section Forms

open NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The bound of Cramer's rule** for `N × N` matrices with entries of logarithmic height at
most `h`: `d log N! + N! N h`, the bound on the logarithmic height of the determinant. -/
noncomputable def detLogBound (K : Type*) [Field K] [NumberField K] (N : ℕ) (h : ℝ) : ℝ :=
  totalWeight K * Real.log N.factorial + N.factorial * (N * h)

theorem detLogBound_nonneg (N : ℕ) {h : ℝ} (h0 : 0 ≤ h) : 0 ≤ detLogBound K N h :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (Nat.one_le_cast.2 (Nat.factorial_pos N)))) (by positivity)

variable (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))

/-- **The logarithmic height of a system of forms at the places of `S`**: the sum of the
logarithmic heights of the entries of its matrices at the places of `S`. -/
noncomputable def formLogHeight : ℝ :=
  ∑ t : (InfinitePlace K ⊕ ↥Sfin) × ι × ι,
    logHeight₁ (formMatrix L (sPlace Sfin t.1) t.2.1 t.2.2)

theorem formLogHeight_nonneg : 0 ≤ formLogHeight Sfin L :=
  Finset.sum_nonneg fun _ _ ↦ zero_le_logHeight₁ _

variable {Sfin L}

theorem logHeight₁_formMatrix_le (t : InfinitePlace K ⊕ ↥Sfin) (j i : ι) :
    logHeight₁ (formMatrix L (sPlace Sfin t) j i) ≤ formLogHeight Sfin L := by
  have h := Finset.single_le_sum (f := fun t : (InfinitePlace K ⊕ ↥Sfin) × ι × ι ↦
    logHeight₁ (formMatrix L (sPlace Sfin t.1) t.2.1 t.2.2))
    (fun _ _ ↦ zero_le_logHeight₁ _) (Finset.mem_univ (t, j, i))
  exact h

theorem logHeight₁_det_formMatrix_le (t : InfinitePlace K ⊕ ↥Sfin) :
    logHeight₁ (formMatrix L (sPlace Sfin t)).det
      ≤ detLogBound K (Fintype.card ι) (formLogHeight Sfin L) :=
  logHeight₁_det_le _ (logHeight₁_formMatrix_le t)

theorem logHeight₁_inv_formMatrix_le (t : InfinitePlace K ⊕ ↥Sfin) (j i : ι) :
    logHeight₁ ((formMatrix L (sPlace Sfin t))⁻¹ j i)
      ≤ 2 * detLogBound K (Fintype.card ι) (formLogHeight Sfin L) :=
  logHeight₁_inv_apply_le _ (formLogHeight_nonneg Sfin L) (logHeight₁_formMatrix_le t) j i

/-- **The determinant of the forms at a place of `S`, from above.** -/
theorem sPlace_det_le (t : InfinitePlace K ⊕ ↥Sfin) :
    sPlace Sfin t (LinearMap.det (LinearMap.pi (L (sPlace Sfin t))))
      ≤ Real.exp (detLogBound K (Fintype.card ι) (formLogHeight Sfin L)) := by
  rw [← LinearMap.det_toMatrix']
  exact (sPlace_apply_le_exp_logHeight₁ t _).trans
    (Real.exp_le_exp.2 (logHeight₁_det_formMatrix_le t))

/-- **The determinant of independent forms at a place of `S`, from below.** -/
theorem exp_neg_le_sPlace_det (t : InfinitePlace K ⊕ ↥Sfin)
    (hL : LinearIndependent K (L (sPlace Sfin t))) :
    Real.exp (-detLogBound K (Fintype.card ι) (formLogHeight Sfin L))
      ≤ sPlace Sfin t (LinearMap.det (LinearMap.pi (L (sPlace Sfin t)))) := by
  have h0 := LinearMap.det_pi_ne_zero hL
  rw [← LinearMap.det_toMatrix'] at h0 ⊢
  exact (Real.exp_le_exp.2 (neg_le_neg (logHeight₁_det_formMatrix_le t))).trans
    (exp_neg_logHeight₁_le_sPlace_apply t h0)

omit [DecidableEq ι] in
/-- **The local size of the inverse of the forms at a place of `S`**:
`invFormBound ≤ N (1 + N ^ 2 exp (2 detLogBound))`. -/
theorem invFormBound_le [DecidableEq ι] (t : InfinitePlace K ⊕ ↥Sfin) :
    invFormBound (sPlace Sfin t) (L (sPlace Sfin t)) ≤ Fintype.card ι *
      (1 + Fintype.card ι ^ 2 *
        Real.exp (2 * detLogBound K (Fintype.card ι) (formLogHeight Sfin L))) := by
  obtain rfl : ‹DecidableEq ι› = fun a b ↦ Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  classical
  rw [invFormBound]
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (Nat.cast_nonneg _)
  have hb : ∀ p : ι × ι, sPlace Sfin t
      ((LinearMap.toMatrix' (LinearMap.pi (L (sPlace Sfin t))))⁻¹ p.1 p.2)
        ≤ Real.exp (2 * detLogBound K (Fintype.card ι) (formLogHeight Sfin L)) := fun p ↦
    (sPlace_apply_le_exp_logHeight₁ t _).trans
      (Real.exp_le_exp.2 (logHeight₁_inv_formMatrix_le t p.1 p.2))
  refine (Finset.sum_le_sum fun p _ ↦ hb p).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, sq, Nat.cast_mul]

/-- **The determinants of independent forms at the infinite places, from below.** -/
theorem exp_neg_pow_le_prod_det (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1)) :
    Real.exp (-detLogBound K (Fintype.card ι) (formLogHeight Sfin L)) ^ finrank ℚ K
      ≤ ∏ w : InfinitePlace K, w (LinearMap.det (LinearMap.pi (L w.1))) ^ w.mult := by
  rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun w _ ↦
    pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_le_sPlace_det (Sfin := Sfin) (.inl w) (hLInf w)) _

/-- **The determinants of the forms at the infinite places, from above.** -/
theorem prod_det_le_exp_pow :
    ∏ w : InfinitePlace K, w (LinearMap.det (LinearMap.pi (L w.1))) ^ w.mult
      ≤ Real.exp (detLogBound K (Fintype.card ι) (formLogHeight Sfin L)) ^ finrank ℚ K := by
  rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (w.1.nonneg _) _) fun w _ ↦
    pow_le_pow_left₀ (w.1.nonneg _) (sPlace_det_le (Sfin := Sfin) (.inl w)) _

/-- **The determinants of independent forms at the finite places of `S`, from below.** -/
theorem exp_neg_pow_le_prod_det_finite (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) :
    Real.exp (-detLogBound K (Fintype.card ι) (formLogHeight Sfin L)) ^ #Sfin
      ≤ ∏ v ∈ Sfin, v (LinearMap.det (LinearMap.pi (L v.1))) := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun v hv ↦
    exp_neg_le_sPlace_det (.inr ⟨v, hv⟩) (hLFin v hv)

/-- **The determinants of the forms at the finite places of `S`, from above.** -/
theorem prod_det_finite_le_exp_pow :
    ∏ v ∈ Sfin, v (LinearMap.det (LinearMap.pi (L v.1)))
      ≤ Real.exp (detLogBound K (Fintype.card ι) (formLogHeight Sfin L)) ^ #Sfin := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun v _ ↦ v.1.nonneg _) fun v hv ↦ sPlace_det_le (.inr ⟨v, hv⟩)

open scoped Classical in
omit [DecidableEq ι] in
/-- The covolume of `𝓞 K` is at least `2 ^ (-r₂)`. -/
theorem inv_two_pow_le_covolume :
    (2⁻¹ : ℝ) ^ nrComplexPlaces K ≤ ZLattice.covolume (mixedEmbedding.integerLattice K) := by
  rw [mixedEmbedding.covolume_integerLattice]
  refine le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.2 ?_)
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

open scoped Classical in
omit [DecidableEq ι] in
/-- The covolume of `𝓞 K` is at most `√|D_K|`. -/
theorem covolume_le_sqrt :
    ZLattice.covolume (mixedEmbedding.integerLattice K) ≤ √|(discr K : ℝ)| := by
  rw [mixedEmbedding.covolume_integerLattice]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))

open scoped Classical in
/-- **The comparison constant from above**: `approxConst ≤ (2 π) ^ (d N) exp (D) ^ (d + |Sfin|)`
with `D = detLogBound`. -/
theorem approxConst_le (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) :
    approxConst Sfin L ≤ (2 * Real.pi) ^ (finrank ℚ K * Fintype.card ι) *
      Real.exp (detLogBound K (Fintype.card ι) (formLogHeight Sfin L)) ^ (finrank ℚ K + #Sfin) := by
  set E := Real.exp (detLogBound K (Fintype.card ι) (formLogHeight Sfin L)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have h1 := exp_neg_pow_le_prod_det (Sfin := Sfin) hLInf
  have h2 := exp_neg_pow_le_prod_det_finite hLFin
  rw [Real.exp_neg, ← hE] at h1 h2
  have hden : (2⁻¹ : ℝ) ^ (nrComplexPlaces K * Fintype.card ι) * (E⁻¹ ^ finrank ℚ K * E⁻¹ ^ #Sfin)
      ≤ ZLattice.covolume (mixedEmbedding.integerLattice K) ^ Fintype.card ι *
        (∏ w : InfinitePlace K, w (LinearMap.det (LinearMap.pi (L w.1))) ^ w.mult) *
          ∏ v ∈ Sfin, v (LinearMap.det (LinearMap.pi (L v.1))) := by
    rw [pow_mul, mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) inv_two_pow_le_covolume _)
      (mul_le_mul h1 h2 (by positivity) ((pow_pos (inv_pos.2 hE0) _).le.trans h1))
      (by positivity) (pow_nonneg (ZLattice.covolume_pos _ _).le _)
  rw [approxConst]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans ?_
  have hr := card_add_two_mul_card_eq_rank K
  have hle : (nrRealPlaces K + nrComplexPlaces K) * Fintype.card ι
      ≤ finrank ℚ K * Fintype.card ι := Nat.mul_le_mul_right _ (by omega)
  have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  calc 2 ^ (nrRealPlaces K * Fintype.card ι) * Real.pi ^ (nrComplexPlaces K * Fintype.card ι) /
        ((2⁻¹ : ℝ) ^ (nrComplexPlaces K * Fintype.card ι) * (E⁻¹ ^ finrank ℚ K * E⁻¹ ^ #Sfin))
      = 2 ^ ((nrRealPlaces K + nrComplexPlaces K) * Fintype.card ι) *
          Real.pi ^ (nrComplexPlaces K * Fintype.card ι) * E ^ (finrank ℚ K + #Sfin) := by
        rw [inv_pow, inv_pow, inv_pow, pow_add, add_mul, pow_add]
        field_simp
    _ ≤ 2 ^ (finrank ℚ K * Fintype.card ι) * Real.pi ^ (finrank ℚ K * Fintype.card ι) *
          E ^ (finrank ℚ K + #Sfin) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ one_le_two hle)
          (pow_le_pow_right₀ hpi (Nat.mul_le_mul_right _ (by omega))) (by positivity)
          (by positivity)) (by positivity)
    _ = _ := by rw [mul_pow]

open scoped Classical in
/-- **The comparison constant from below**: `approxConst ≥ (√|D_K| ^ N exp (D) ^ (d + |Sfin|))⁻¹`
with `D = detLogBound`. -/
theorem inv_le_approxConst (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) :
    (√|(discr K : ℝ)| ^ Fintype.card ι *
      Real.exp (detLogBound K (Fintype.card ι) (formLogHeight Sfin L)) ^ (finrank ℚ K + #Sfin))⁻¹
        ≤ approxConst Sfin L := by
  set E := Real.exp (detLogBound K (Fintype.card ι) (formLogHeight Sfin L)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hden : ZLattice.covolume (mixedEmbedding.integerLattice K) ^ Fintype.card ι *
        (∏ w : InfinitePlace K, w (LinearMap.det (LinearMap.pi (L w.1))) ^ w.mult) *
          ∏ v ∈ Sfin, v (LinearMap.det (LinearMap.pi (L v.1)))
      ≤ √|(discr K : ℝ)| ^ Fintype.card ι * E ^ (finrank ℚ K + #Sfin) := by
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (ZLattice.covolume_pos _ _).le
      covolume_le_sqrt _) prod_det_le_exp_pow
        (Finset.prod_nonneg fun w _ ↦ pow_nonneg (w.1.nonneg _) _) (by positivity))
      prod_det_finite_le_exp_pow (Finset.prod_nonneg fun v _ ↦ v.1.nonneg _) (by positivity)
  have hden0 : 0 < ZLattice.covolume (mixedEmbedding.integerLattice K) ^ Fintype.card ι *
        (∏ w : InfinitePlace K, w (LinearMap.det (LinearMap.pi (L w.1))) ^ w.mult) *
          ∏ v ∈ Sfin, v (LinearMap.det (LinearMap.pi (L v.1))) :=
    mul_pos (mul_pos (pow_pos (ZLattice.covolume_pos _ _) _) (Finset.prod_pos fun w _ ↦
      pow_pos (w.pos_iff.2 (LinearMap.det_pi_ne_zero (hLInf w))) _))
      (Finset.prod_pos fun v hv ↦ FinitePlace.pos_iff.2 (LinearMap.det_pi_ne_zero (hLFin v hv)))
  rw [approxConst, inv_eq_one_div]
  refine (div_le_div_of_nonneg_left zero_le_one hden0 hden).trans
    (div_le_div_of_nonneg_right ?_ hden0.le)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_pow₀ (by linarith [Real.pi_gt_three]))

/-- **The bound on the local size of the inverse of the forms**:
`N (1 + N ^ 2 exp (2 detLogBound K N h))`. -/
noncomputable def invSizeBound (K : Type*) [Field K] [NumberField K] (N : ℕ) (h : ℝ) : ℝ :=
  N * (1 + N ^ 2 * Real.exp (2 * detLogBound K N h))

theorem invSizeBound_nonneg (N : ℕ) (h : ℝ) : 0 ≤ invSizeBound K N h := by
  unfold invSizeBound
  positivity

omit [DecidableEq ι] [NumberField K] in
theorem invFormBound_nonneg (v : AbsoluteValue K ℝ) (l : ι → Dual K (ι → K)) :
    0 ≤ invFormBound v l :=
  mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ v.nonneg _))

/-- **The constant of the height of a point of a dilated domain, bounded by heights**. -/
theorem pointHeightConst_le :
    pointHeightConst Sfin L ≤
      ((1 + Fintype.card (InfinitePlace K) * invSizeBound K (Fintype.card ι) (formLogHeight Sfin L))
        * (1 + #Sfin * invSizeBound K (Fintype.card ι) (formLogHeight Sfin L)))
          ^ (finrank ℚ K + #Sfin) := by
  set B := invSizeBound K (Fintype.card ι) (formLogHeight Sfin L)
  have hInf : ∑ w : InfinitePlace K, invFormBound w.1 (L w.1)
      ≤ Fintype.card (InfinitePlace K) * B := by
    refine (Finset.sum_le_sum fun w _ ↦
      invFormBound_le (L := L) (Sfin := Sfin) (.inl w)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  have hFin : ∑ v : {v : FinitePlace K // v ∈ Sfin}, invFormBound v.1.1 (L v.1.1)
      ≤ #Sfin * B := by
    refine (Finset.sum_le_sum fun v _ ↦ invFormBound_le (L := L) (.inr v)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    rfl
  have h0 : ∀ a : AbsoluteValue K ℝ, 0 ≤ invFormBound a (L a) := fun a ↦ invFormBound_nonneg _ _
  refine pow_le_pow_left₀ (mul_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ h0 _))
    (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ h0 _))) ?_ _
  exact mul_le_mul (add_le_add_right hInf _) (add_le_add_right hFin _)
    (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ h0 _))
    (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (invSizeBound_nonneg _ _)))

open scoped Classical in
/-- The inverse of the comparison constant, bounded by heights. -/
theorem inv_approxConst_le (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) :
    (approxConst Sfin L)⁻¹ ≤ √|(discr K : ℝ)| ^ Fintype.card ι *
      Real.exp (detLogBound K (Fintype.card ι) (formLogHeight Sfin L)) ^ (finrank ℚ K + #Sfin) :=
  inv_le_of_inv_le₀ (mul_pos (pow_pos (Real.sqrt_pos.2 (abs_pos.2
    (by exact_mod_cast discr_ne_zero K))) _) (pow_pos (Real.exp_pos _) _))
    (inv_le_approxConst hLInf hLFin)

open scoped Classical in
/-- **The level of the minima bounds, bounded by heights.** -/
theorem minimaThreshold_le (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) :
    minimaThreshold Sfin L ≤ max (max 1
      (((1 + Fintype.card (InfinitePlace K) *
          invSizeBound K (Fintype.card ι) (formLogHeight Sfin L))
        * (1 + #Sfin * invSizeBound K (Fintype.card ι) (formLogHeight Sfin L)))
          ^ (finrank ℚ K + #Sfin)))
      (max (2 ^ (finrank ℚ K * Fintype.card ι) *
        (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι) *
          (√|(discr K : ℝ)| ^ Fintype.card ι *
            Real.exp (detLogBound K (Fintype.card ι) (formLogHeight Sfin L))
              ^ (finrank ℚ K + #Sfin))) 1) := by
  refine max_le_max (max_le_max le_rfl pointHeightConst_le) (max_le_max ?_ le_rfl)
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_approxConst_le hLInf hLFin) (by positivity)

open scoped Classical in
/-- The numerator of the rank threshold, `(d N)! c_K ^ (d N) approxConst`, bounded by heights. -/
theorem factorial_mul_pow_mul_approxConst_le
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) :
    (finrank ℚ K * Fintype.card ι).factorial *
      integralBasisHouse K ^ (finrank ℚ K * Fintype.card ι) * approxConst Sfin L
    ≤ (finrank ℚ K * Fintype.card ι).factorial *
      reducedBasisBound K ^ (finrank ℚ K * Fintype.card ι) *
        ((2 * Real.pi) ^ (finrank ℚ K * Fintype.card ι) *
          Real.exp (detLogBound K (Fintype.card ι) (formLogHeight Sfin L))
            ^ (finrank ℚ K + #Sfin)) := by
  have hc := one_le_integralBasisHouse (K := K)
  have hR : 0 ≤ reducedBasisBound K := by unfold reducedBasisBound; positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith)
    (integralBasisHouse_le K) _) (by positivity)) (approxConst_le hLInf hLFin)
    (approxConst_pos hLInf hLFin).le (mul_nonneg (by positivity) (pow_nonneg hR _))

open scoped Classical in
/-- **The rank threshold, bounded by heights.** -/
theorem rankThreshold_le (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {η : ℝ} (hη : 0 < η) :
    rankThreshold Sfin L η ≤ 2 * max 1 (((finrank ℚ K * Fintype.card ι).factorial *
      reducedBasisBound K ^ (finrank ℚ K * Fintype.card ι) *
        ((2 * Real.pi) ^ (finrank ℚ K * Fintype.card ι) *
          Real.exp (detLogBound K (Fintype.card ι) (formLogHeight Sfin L))
            ^ (finrank ℚ K + #Sfin)) / 2 ^ (finrank ℚ K * Fintype.card ι)) ^ η⁻¹) := by
  have hc := one_le_integralBasisHouse (K := K)
  refine mul_le_mul_of_nonneg_left (max_le_max le_rfl ?_) zero_le_two
  refine Real.rpow_le_rpow (div_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (pow_nonneg (by linarith) _)) (approxConst_pos hLInf hLFin).le) (by positivity)) ?_
    (inv_nonneg.2 hη.le)
  exact div_le_div_of_nonneg_right (factorial_mul_pow_mul_approxConst_le hLInf hLFin)
    (by positivity)

open scoped Classical in
/-- **The constant of the wedge weight, bounded by heights.** -/
theorem wedgeWeightConst_le (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {C : ℝ} (hC : 0 ≤ C) (p : ℕ) :
    wedgeWeightConst Sfin L C p ≤
      max (max (C ^ (Fintype.card (Set.powersetCard ι p) * finrank ℚ K) *
        (2 ^ (finrank ℚ K * Fintype.card ι) *
          (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι) *
            (√|(discr K : ℝ)| ^ Fintype.card ι *
              Real.exp (detLogBound K (Fintype.card ι) (formLogHeight Sfin L))
                ^ (finrank ℚ K + #Sfin))) ^ ((Fintype.card ι - 1).choose (p - 1))) 1 ^
        (Fintype.card ι ^ 2) *
      ((finrank ℚ K * Fintype.card ι).factorial *
        reducedBasisBound K ^ (finrank ℚ K * Fintype.card ι) *
          ((2 * Real.pi) ^ (finrank ℚ K * Fintype.card ι) *
            Real.exp (detLogBound K (Fintype.card ι) (formLogHeight Sfin L))
              ^ (finrank ℚ K + #Sfin)) / 2 ^ (finrank ℚ K * Fintype.card ι))) 1 := by
  have hc := one_le_integralBasisHouse (K := K)
  have hA := approxConst_pos hLInf hLFin
  have hX : 2 ^ (finrank ℚ K * Fintype.card ι) *
        (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι) /
          approxConst Sfin L
      ≤ 2 ^ (finrank ℚ K * Fintype.card ι) *
        (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι) *
          (√|(discr K : ℝ)| ^ Fintype.card ι *
            Real.exp (detLogBound K (Fintype.card ι) (formLogHeight Sfin L))
              ^ (finrank ℚ K + #Sfin)) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_approxConst_le hLInf hLFin) (by positivity)
  rw [wedgeWeightConst, inv_div]
  refine max_le_max (mul_le_mul ?_ ?_ ?_ ?_) le_rfl
  · exact pow_le_pow_left₀ (zero_le_one.trans (le_max_right _ _)) (max_le_max
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (by positivity) hA.le) hX _)
        (pow_nonneg hC _)) le_rfl) _
  · exact div_le_div_of_nonneg_right (factorial_mul_pow_mul_approxConst_le hLInf hLFin)
      (by positivity)
  · exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))
      hA.le) (by positivity)
  · exact pow_nonneg (zero_le_one.trans (le_max_right _ _)) _

/-- The sum of the logarithmic heights of the entries of the inverse matrices at `S`. -/
theorem sum_logHeight₁_inv_formMatrix_le :
    ∑ q : (InfinitePlace K ⊕ ↥Sfin) × ι × ι,
        logHeight₁ ((formMatrix L (sPlace Sfin q.1))⁻¹ q.2.1 q.2.2)
      ≤ (Fintype.card (InfinitePlace K) + #Sfin) * Fintype.card ι ^ 2 *
          (2 * detLogBound K (Fintype.card ι) (formLogHeight Sfin L)) := by
  refine (Finset.sum_le_sum fun q _ ↦ logHeight₁_inv_formMatrix_le q.1 q.2.1 q.2.2).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_sum, Fintype.card_coe]
  push_cast
  ring

/-- **The constant of the auxiliary polynomial, bounded by heights.** -/
theorem auxHeightConst_le :
    auxHeightConst Sfin L ≤ 2⁻¹ * Real.log |(discr K : ℝ)|
      + ((finrank ℚ K : ℝ) / 2 * Fintype.card ι + totalWeight K * Real.log (Fintype.card ι)
        + (Fintype.card (InfinitePlace K) + #Sfin) * Fintype.card ι ^ 2 *
          (2 * detLogBound K (Fintype.card ι) (formLogHeight Sfin L))) := by
  rw [auxHeightConst]
  gcongr
  exact (log_mulHeight_sum_elim_one_le _).trans sum_logHeight₁_inv_formMatrix_le

/-- **The heights of the reference family, bounded by heights**: the entries of the inverse
matrices, and the integers up to `B`. -/
theorem sum_log_mulHeight₁_refFamily_le (B : ℕ) :
    ∑ θ, Real.log (mulHeight₁ (refFamily L Sfin B θ))
      ≤ (Fintype.card (InfinitePlace K) + #Sfin) * Fintype.card ι ^ 2 *
          (2 * detLogBound K (Fintype.card ι) (formLogHeight Sfin L))
        + (2 * B + 1) * (totalWeight K * Real.log B) := by
  rw [Fintype.sum_sum_type]
  refine add_le_add sum_logHeight₁_inv_formMatrix_le ?_
  have hk : ∀ k : ↥(Finset.Icc (-(B : ℤ)) (B : ℤ)),
      Real.log (mulHeight₁ (refFamily L Sfin B (.inr k))) ≤ totalWeight K * Real.log B := by
    rintro ⟨k, hk⟩
    rw [Finset.mem_Icc] at hk
    refine (logHeight₁_intCast_le k).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rcases eq_or_ne k 0 with rfl | h0
    · simpa using Real.log_natCast_nonneg B
    · refine Real.log_le_log (abs_pos.2 (by exact_mod_cast h0)) ?_
      rw [abs_le]
      constructor <;> exact_mod_cast (by omega)
  refine (Finset.sum_le_sum fun k _ ↦ hk k).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe, Int.card_Icc]
  congr 1
  have : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
  rw [this]
  push_cast
  ring

/-- **The constant of the pattern vectors, bounded by heights.** -/
theorem patternConst_le :
    patternConst Sfin L ≤ Fintype.card ι * (1 + (Fintype.card (InfinitePlace K) + #Sfin) *
      invSizeBound K (Fintype.card ι) (formLogHeight Sfin L)) := by
  set B := invSizeBound K (Fintype.card ι) (formLogHeight Sfin L)
  have hInf : ∑ w : InfinitePlace K, invFormBound w.1 (L w.1)
      ≤ Fintype.card (InfinitePlace K) * B := by
    refine (Finset.sum_le_sum fun w _ ↦
      invFormBound_le (L := L) (Sfin := Sfin) (.inl w)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  have hFin : ∑ v : {v : FinitePlace K // v ∈ Sfin}, invFormBound v.1.1 (L v.1.1)
      ≤ #Sfin * B := by
    refine (Finset.sum_le_sum fun v _ ↦ invFormBound_le (L := L) (.inr v)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    rfl
  rw [patternConst]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  linarith

end Forms

section Wedge

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [NumberField K] in
/-- **The matrix of the wedge forms consists of the `p`-minors** of the matrix of the forms. -/
theorem formMatrix_wedgeForms_apply (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (v : AbsoluteValue K ℝ) (p : ℕ) [DecidableEq (Set.powersetCard ι p)]
    (T U : Set.powersetCard ι p) :
    formMatrix (fun v ↦ exteriorPower.wedgeForms (L v) p) v T U =
      (Matrix.of fun a b ↦ formMatrix L v (Set.powersetCard.ofFinEmbEquiv.symm T a)
        (Set.powersetCard.ofFinEmbEquiv.symm U b)).det := by
  rw [formMatrix_apply, exteriorPower.wedgeForms_eq_sum, Finset.sum_eq_single U
    (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb, mul_zero]) (fun h ↦ (h (Finset.mem_univ _)).elim),
    Pi.single_eq_same, mul_one, exteriorPower.wedgeFormCoeff, exteriorPower.plucker_apply]
  simp [formMatrix_apply]

/-- **The height of the wedge forms**: the entries of their matrices are `p`-minors, so their
logarithmic height is at most `|S| binom(N, p) ^ 2 detLogBound K p h` for the height `h` of the
forms. -/
theorem formLogHeight_wedgeForms_le (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (p : ℕ)
    [DecidableEq (Set.powersetCard ι p)] :
    formLogHeight Sfin (fun v ↦ exteriorPower.wedgeForms (L v) p) ≤
      (Fintype.card (InfinitePlace K) + #Sfin) * Fintype.card (Set.powersetCard ι p) ^ 2 *
        detLogBound K p (formLogHeight Sfin L) := by
  rw [formLogHeight]
  have hb : ∀ t : (InfinitePlace K ⊕ ↥Sfin) × Set.powersetCard ι p × Set.powersetCard ι p,
      logHeight₁ (formMatrix (fun v ↦ exteriorPower.wedgeForms (L v) p) (sPlace Sfin t.1)
        t.2.1 t.2.2) ≤ detLogBound K p (formLogHeight Sfin L) := fun t ↦ by
    rw [formMatrix_wedgeForms_apply]
    have h := logHeight₁_det_le (Matrix.of fun a b ↦
      formMatrix L (sPlace Sfin t.1) (Set.powersetCard.ofFinEmbEquiv.symm t.2.1 a)
        (Set.powersetCard.ofFinEmbEquiv.symm t.2.2 b)) fun a b ↦ logHeight₁_formMatrix_le t.1 _ _
    rwa [Fintype.card_fin] at h
  refine (Finset.sum_le_sum fun t _ ↦ hb t).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_sum, Fintype.card_coe]
  push_cast
  ring

/-- The coefficients of the wedges of the forms are `n`-minors of their matrices. -/
theorem logHeight₁_wedgeFormCoeff_le {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (t : InfinitePlace K ⊕ ↥Sfin) (n : ℕ)
    (s u : Set.powersetCard ι n) :
    logHeight₁ (exteriorPower.wedgeFormCoeff (L (sPlace Sfin t)) n s u)
      ≤ detLogBound K n (formLogHeight Sfin L) := by
  have h := logHeight₁_det_le (Matrix.of fun a b ↦
    formMatrix L (sPlace Sfin t) (Set.powersetCard.ofFinEmbEquiv.symm s a)
      (Set.powersetCard.ofFinEmbEquiv.symm u b)) fun a b ↦ logHeight₁_formMatrix_le t _ _
  rw [Fintype.card_fin, ← detLogBound] at h
  rw [exteriorPower.wedgeFormCoeff, exteriorPower.plucker_apply]
  convert h using 4
  ext a b
  simp [formMatrix_apply]

/-- The height of the coefficient tuple of a wedge of the forms. -/
theorem mulHeight_wedgeFormCoeff_le {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (t : InfinitePlace K ⊕ ↥Sfin) (n : ℕ)
    (s : Set.powersetCard ι n) :
    mulHeight (exteriorPower.wedgeFormCoeff (L (sPlace Sfin t)) n s)
      ≤ Real.exp (detLogBound K n (formLogHeight Sfin L))
          ^ Fintype.card (Set.powersetCard ι n) := by
  set a := exteriorPower.wedgeFormCoeff (L (sPlace Sfin t)) n s
  have h1 : mulHeight a ≤ mulHeight (Sum.elim a fun _ : Unit ↦ (1 : K)) :=
    mulHeight_comp_le Sum.inl (Sum.elim a fun _ : Unit ↦ (1 : K))
  have h2 := log_mulHeight_sum_elim_one_le a
  rw [← Real.exp_nat_mul, mul_comm]
  refine h1.trans ?_
  rw [← Real.exp_log (mulHeight_pos _)]
  refine Real.exp_le_exp.2 (h2.trans ?_)
  refine (Finset.sum_le_sum fun u _ ↦ logHeight₁_wedgeFormCoeff_le t n s u).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- **The factor of the lower bound for `normalKappa`**:
`min 1 (exp (-E) ^ d / (M ^ d exp (E) ^ M))`. -/
noncomputable def kappaFactor (K : Type*) [Field K] [NumberField K] (M : ℕ) (E : ℝ) : ℝ :=
  min 1 (Real.exp (-E) ^ totalWeight K / ((M : ℝ) ^ totalWeight K * Real.exp E ^ M))

theorem kappaFactor_nonneg (M : ℕ) (E : ℝ) : 0 ≤ kappaFactor K M E :=
  le_min zero_le_one (by positivity)

theorem kappaFactor_le_one (M : ℕ) (E : ℝ) : kappaFactor K M E ≤ 1 := min_le_left _ _

/-- One factor of `normalKappa`, bounded below. -/
theorem kappaFactor_le_min {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (t : InfinitePlace K ⊕ ↥Sfin)
    (hL : LinearIndependent K (L (sPlace Sfin t))) {n : ℕ} (s : Set.powersetCard ι n) {m : ℕ}
    (hm : m ≤ totalWeight K) :
    kappaFactor K (Fintype.card (Set.powersetCard ι n)) (detLogBound K n (formLogHeight Sfin L))
      ≤ min 1 ((⨆ u, sPlace Sfin t (exteriorPower.wedgeFormCoeff (L (sPlace Sfin t)) n s u)) ^ m
        / ((Fintype.card (Set.powersetCard ι n) : ℝ) ^ totalWeight K
          * mulHeight (exteriorPower.wedgeFormCoeff (L (sPlace Sfin t)) n s))) := by
  set a := exteriorPower.wedgeFormCoeff (L (sPlace Sfin t)) n s
  set E := detLogBound K n (formLogHeight Sfin L)
  have hM : 0 < Fintype.card (Set.powersetCard ι n) := Fintype.card_pos_iff.2 ⟨s⟩
  obtain ⟨u, hu⟩ := Function.ne_iff.mp (exteriorPower.wedgeCoeff_ne_zero hL s)
  have hlow : Real.exp (-E) ≤ ⨆ u, sPlace Sfin t (a u) :=
    ((Real.exp_le_exp.2 (neg_le_neg (logHeight₁_wedgeFormCoeff_le t n s u))).trans
      (exp_neg_logHeight₁_le_sPlace_apply t hu)).trans (Finite.le_ciSup_of_le u le_rfl)
  have he1 : Real.exp (-E) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2
    ((zero_le_logHeight₁ _).trans (logHeight₁_wedgeFormCoeff_le t n s u)))
  refine min_le_min le_rfl (div_le_div₀ (pow_nonneg ((Real.exp_pos _).le.trans hlow) _) ?_
    (mul_pos (pow_pos (by exact_mod_cast hM) _) (mulHeight_pos _)) ?_)
  · exact (pow_le_pow_of_le_one (Real.exp_pos _).le he1 hm).trans
      (pow_le_pow_left₀ (Real.exp_pos _).le hlow _)
  · exact mul_le_mul_of_nonneg_left (mulHeight_wedgeFormCoeff_le t n s) (by positivity)

open scoped Classical in
/-- **The constant `κ` of Lemma 7.5.21, bounded below by heights**:
`κ ≥ kappaFactor ^ (|S| M)` with `M = binom(N, n)` and `E = detLogBound K n h`. -/
theorem kappaFactor_pow_le_normalKappa {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (n : ℕ)
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) :
    kappaFactor K (Fintype.card (Set.powersetCard ι n)) (detLogBound K n (formLogHeight Sfin L))
        ^ ((Fintype.card (InfinitePlace K) + #Sfin) * Fintype.card (Set.powersetCard ι n))
      ≤ normalKappa n Sfin L := by
  set y := kappaFactor K (Fintype.card (Set.powersetCard ι n))
    (detLogBound K n (formLogHeight Sfin L))
  set M := Fintype.card (Set.powersetCard ι n)
  have hy0 : 0 ≤ y := kappaFactor_nonneg _ _
  have hy1 : y ≤ 1 := kappaFactor_le_one _ _
  have hmult : ∀ w : InfinitePlace K, w.mult ≤ totalWeight K := fun w ↦ by
    rw [totalWeight_eq_sum_mult]
    exact Finset.single_le_sum (f := fun w : InfinitePlace K ↦ w.mult)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w)
  have hone : 1 ≤ totalWeight K := by
    rw [totalWeight_eq_finrank]
    exact finrank_pos
  have hInf : y ^ (Fintype.card (InfinitePlace K) * M) ≤
      ∏ p : InfinitePlace K × Set.powersetCard ι n,
        min 1 ((⨆ t, p.1 (exteriorPower.wedgeFormCoeff (L p.1.1) n p.2 t)) ^ p.1.mult
          / ((M : ℝ) ^ totalWeight K
            * mulHeight (exteriorPower.wedgeFormCoeff (L p.1.1) n p.2))) := by
    have h := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (InfinitePlace K ×
      Set.powersetCard ι n))) (fun _ _ ↦ hy0) fun p _ ↦
        kappaFactor_le_min (Sfin := Sfin) (.inl p.1) (hLInf p.1) p.2 (hmult p.1)
    rwa [Finset.prod_const, Finset.card_univ, Fintype.card_prod] at h
  have hFin : y ^ (#Sfin * M) ≤
      ∏ p ∈ Sfin ×ˢ (Finset.univ : Finset (Set.powersetCard ι n)),
        min 1 ((⨆ t, p.1 (exteriorPower.wedgeFormCoeff (L p.1.1) n p.2 t))
          / ((M : ℝ) ^ totalWeight K
            * mulHeight (exteriorPower.wedgeFormCoeff (L p.1.1) n p.2))) := by
    have hc : #Sfin * M = #(Sfin ×ˢ (Finset.univ : Finset (Set.powersetCard ι n))) := by
      rw [Finset.card_product, Finset.card_univ]
    rw [hc, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ hy0) fun p hp ↦ ?_
    have h := kappaFactor_le_min (Sfin := Sfin) (L := L)
      (.inr ⟨p.1, (Finset.mem_product.1 hp).1⟩) (hLFin p.1 (Finset.mem_product.1 hp).1) p.2 hone
    rw [pow_one] at h
    exact h
  rw [normalKappa]
  refine le_min ((pow_le_pow_of_le_one hy0 hy1 ?_).trans hInf)
    ((pow_le_pow_of_le_one hy0 hy1 ?_).trans hFin)
  · exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

end Wedge

section Pattern

open scoped Matrix

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [NumberField K] in
/-- **The span of some of the forms, as a kernel**: `ζ` is a combination of the coefficient
vectors of the forms `l i`, `i ∈ T`, exactly when `ζ M⁻¹` vanishes outside `T`, for the matrix
`M` of the forms. -/
theorem mem_span_vec_iff {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l) (T : Finset ι)
    (ζ : ι → K) :
    ζ ∈ Submodule.span K (Set.range fun i : {i : ι // i ∈ T} ↦ (l i.1).vec) ↔
      ∀ j ∉ T, (ζ ᵥ* (LinearMap.toMatrix' (LinearMap.pi l))⁻¹) j = 0 := by
  set M := LinearMap.toMatrix' (LinearMap.pi l)
  have hdet : IsUnit M.det := by
    rw [LinearMap.det_toMatrix']
    exact isUnit_iff_ne_zero.mpr (LinearMap.det_pi_ne_zero hl)
  have hrow : ∀ i, (l i).vec = M i := fun i ↦ by
    funext k
    simp [M, Module.Dual.vec, LinearMap.toMatrix'_apply]
  constructor
  · intro hζ
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hζ
    set β' : ι → K := fun i ↦ if h : i ∈ T then β ⟨i, h⟩ else 0 with hβ'
    have hζ' : ζ = β' ᵥ* M := by
      rw [← hβ, Matrix.vecMul_eq_sum, ← Finset.sum_subset (Finset.subset_univ T)
        (fun i _ hi ↦ by simp [β', hi]), ← Finset.sum_coe_sort T]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [β', i.2, hrow]
    intro j hj
    rw [hζ', Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M hdet, Matrix.vecMul_one]
    simp [β', hj]
  · intro h
    have hζ : ζ = (ζ ᵥ* M⁻¹) ᵥ* M := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul M hdet, Matrix.vecMul_one]
    refine (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨fun i ↦ (ζ ᵥ* M⁻¹) i.1, ?_⟩
    conv_rhs => rw [hζ, Matrix.vecMul_eq_sum]
    simp_rw [hrow]
    rw [Finset.sum_coe_sort T (fun i ↦ (ζ ᵥ* M⁻¹) i • M i)]
    exact Finset.sum_subset (Finset.subset_univ T) fun i _ hi ↦ by rw [h i hi, zero_smul]

variable (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))

/-- **The matrix whose kernel is a pattern space**: its row `(v, j)` is the `j`-th column of the
inverse of the matrix of the forms at `v` when `j` is not in the pattern at `v`, and zero
otherwise. -/
noncomputable def patternMatrix
    (p : (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ Sfin} → Finset ι)) :
    Matrix ((InfinitePlace K ⊕ ↥Sfin) × ι) ι K :=
  Matrix.of fun q k ↦
    if q.2 ∈ Sum.elim p.1 p.2 q.1 then 0 else (formMatrix L (sPlace Sfin q.1))⁻¹ k q.2

variable {Sfin L}

theorem patternMatrix_mulVec_apply
    (p : (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ Sfin} → Finset ι))
    (ζ : ι → K) (t : InfinitePlace K ⊕ ↥Sfin) (j : ι) :
    (patternMatrix Sfin L p *ᵥ ζ) (t, j) =
      if j ∈ Sum.elim p.1 p.2 t then 0 else (ζ ᵥ* (formMatrix L (sPlace Sfin t))⁻¹) j := by
  simp only [Matrix.mulVec, dotProduct, patternMatrix, Matrix.of_apply, Matrix.vecMul]
  split_ifs <;> simp [mul_comm]

/-- **A pattern space is the kernel of its matrix.** -/
theorem mem_patternSpace_iff
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    (p : (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ Sfin} → Finset ι))
    (ζ : ι → K) : ζ ∈ patternSpace Sfin L p ↔ patternMatrix Sfin L p *ᵥ ζ = 0 := by
  simp only [patternSpace, Submodule.mem_inf, Submodule.mem_iInf]
  constructor
  · rintro ⟨h1, h2⟩
    funext ⟨t, j⟩
    rw [patternMatrix_mulVec_apply, Pi.zero_apply]
    split_ifs with hj
    · rfl
    rcases t with w | v
    · exact (mem_span_vec_iff (hLInf w) (p.1 w) ζ).1 (h1 w) j hj
    · exact (mem_span_vec_iff (hLFin v.1 v.2) (p.2 v) ζ).1 (h2 v) j hj
  · intro h
    refine ⟨fun w ↦ (mem_span_vec_iff (hLInf w) _ ζ).2 fun j hj ↦ ?_,
      fun v ↦ (mem_span_vec_iff (hLFin v.1 v.2) _ ζ).2 fun j hj ↦ ?_⟩
    · have := congrFun h (.inl w, j)
      simpa [patternMatrix_mulVec_apply, hj, formMatrix, sPlace] using this
    · have := congrFun h (.inr v, j)
      simpa [patternMatrix_mulVec_apply, hj, formMatrix, sPlace] using this

/-- The entries of the matrix of a pattern have logarithmic height at most `2 detLogBound`. -/
theorem logHeight₁_patternMatrix_le
    (p : (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ Sfin} → Finset ι))
    (q : (InfinitePlace K ⊕ ↥Sfin) × ι) (k : ι) :
    logHeight₁ (patternMatrix Sfin L p q k)
      ≤ 2 * detLogBound K (Fintype.card ι) (formLogHeight Sfin L) := by
  simp only [patternMatrix, Matrix.of_apply]
  split_ifs
  · rw [logHeight₁_zero]
    exact mul_nonneg zero_le_two
      (detLogBound_nonneg _ (formLogHeight_nonneg Sfin L))
  · exact logHeight₁_inv_formMatrix_le q.1 k q.2

variable (Sfin L) in
/-- **The logarithmic bound on the least height of a pattern vector**:
`log |D_K| / 2 + N (d log N / 2 + |S| N ^ 2 · 2 detLogBound)`. -/
noncomputable def patternLogBound : ℝ :=
  2⁻¹ * Real.log |(discr K : ℝ)| + Fintype.card ι *
    ((finrank ℚ K : ℝ) / 2 * Real.log (Fintype.card ι)
      + (Fintype.card (InfinitePlace K) + #Sfin) * Fintype.card ι ^ 2 *
        (2 * detLogBound K (Fintype.card ι) (formLogHeight Sfin L)))

theorem patternLogBound_nonneg : 0 ≤ patternLogBound Sfin L := by
  have hD : 0 ≤ detLogBound K (Fintype.card ι) (formLogHeight Sfin L) :=
    detLogBound_nonneg _ (formLogHeight_nonneg Sfin L)
  have hDK : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (by
    exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  have hN : 0 ≤ Real.log (Fintype.card ι) := Real.log_natCast_nonneg _
  unfold patternLogBound
  positivity

/-- **The height of a pattern space**: its least nonzero vector has logarithmic height at most
`patternLogBound`, by Siegel's lemma over `K` on the kernel description. -/
theorem patternHeight_le [Nonempty ι]
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    (p : (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ Sfin} → Finset ι)) :
    patternHeight Sfin L p ≤ Real.exp (patternLogBound Sfin L) := by
  rw [patternLogBound]
  set D := detLogBound K (Fintype.card ι) (formLogHeight Sfin L)
  set N := Fintype.card ι
  set d := finrank ℚ K
  rcases eq_or_ne (patternSpace Sfin L p) ⊥ with hbot | hbot
  · have hempty : {ζ : ι → K | ζ ∈ patternSpace Sfin L p ∧ ζ ≠ 0} = ∅ := by
      ext ζ
      simp only [hbot, Submodule.mem_bot, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_and]
      exact fun h h' ↦ h' h
    rw [patternHeight, hempty, Set.image_empty, Real.sInf_empty]
    exact (Real.exp_pos _).le
  obtain ⟨ζ, hζ, hζ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  set e := Fintype.equivFin ((InfinitePlace K ⊕ ↥Sfin) × ι)
  set B : Matrix (Fin (Fintype.card ((InfinitePlace K ⊕ ↥Sfin) × ι))) ι K :=
    (patternMatrix Sfin L p).submatrix e.symm id with hB
  have hBker : ∀ x : ι → K, B *ᵥ x = 0 ↔ patternMatrix Sfin L p *ᵥ x = 0 := fun x ↦ by
    constructor
    · intro h
      funext q
      have := congrFun h (e q)
      simpa [hB, Matrix.mulVec, dotProduct] using this
    · intro h
      funext i
      have := congrFun h (e.symm i)
      simpa [hB, Matrix.mulVec, dotProduct] using this
  have hrank : B.rank < N := by
    have hpos : 0 < finrank K (LinearMap.ker B.mulVecLin) := by
      refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨ζ, ?_⟩, fun h ↦ hζ0 (congrArg Subtype.val h)⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hBker]
      exact (mem_patternSpace_iff hLInf hLFin p ζ).1 hζ
    rw [Matrix.finrank_ker_mulVecLin] at hpos
    omega
  obtain ⟨x, hx0, hxker, -, hxle⟩ := exists_ne_zero_mem_ker_absMulHeight_le B hrank
  have hxmem : x ∈ patternSpace Sfin L p :=
    (mem_patternSpace_iff hLInf hLFin p x).2 ((hBker x).1 hxker)
  have hle : patternHeight Sfin L p ≤ mulHeight x :=
    csInf_le ⟨0, by rintro _ ⟨y, -, rfl⟩; exact (mulHeight_pos y).le⟩ ⟨x, ⟨hxmem, hx0⟩, rfl⟩
  refine hle.trans ?_
  rw [← Real.exp_log (mulHeight_pos x)]
  refine Real.exp_le_exp.2 ?_
  -- the height of the matrix
  set R := Matrix.mulHeight B with hR
  have hHB : Real.log R ≤
      (Fintype.card (InfinitePlace K) + #Sfin) * N ^ 2 * (2 * D) := by
    have h1 : R ≤ mulHeight (Sum.elim (fun q : Fin (Fintype.card ((InfinitePlace K ⊕ ↥Sfin) × ι))
        × ι ↦ B q.1 q.2) fun _ : Unit ↦ (1 : K)) :=
      mulHeight_comp_le Sum.inl (Sum.elim (fun q : Fin (Fintype.card ((InfinitePlace K ⊕ ↥Sfin)
        × ι)) × ι ↦ B q.1 q.2) fun _ : Unit ↦ (1 : K))
    refine (Real.log_le_log (mulHeight_pos _) h1).trans
      ((log_mulHeight_sum_elim_one_le _).trans ?_)
    refine (Finset.sum_le_sum fun q _ ↦ logHeight₁_patternMatrix_le p (e.symm q.1) q.2).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_prod, Fintype.card_sum, Fintype.card_coe]
    push_cast
    ring
  have hR1 : 1 ≤ R := one_le_mulHeight _
  have hd : (0 : ℝ) < d := by exact_mod_cast finrank_pos
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Fintype.card_pos
  have hDK : (0 : ℝ) < |(discr K : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero K)
  -- Siegel's bound, in logarithms
  have hlogabs : Real.log (absMulHeight x) = (d : ℝ)⁻¹ * Real.log (mulHeight x) := by
    rw [absMulHeight_eq x, Real.log_rpow (mulHeight_pos x)]
  have hb : 0 < √(N : ℝ) * R ^ (d : ℝ)⁻¹ :=
    mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.rpow_pos_of_pos (by linarith) _)
  have hlogb : Real.log (√(N : ℝ) * R ^ (d : ℝ)⁻¹)
      = Real.log N / 2 + (d : ℝ)⁻¹ * Real.log R := by
    rw [Real.log_mul (Real.sqrt_pos.2 (by linarith)).ne' (Real.rpow_pos_of_pos (by linarith) _).ne',
      Real.log_sqrt (by linarith), Real.log_rpow (by linarith)]
  have hlogb0 : 0 ≤ Real.log N / 2 + (d : ℝ)⁻¹ * Real.log R :=
    add_nonneg (div_nonneg (Real.log_nonneg hN) zero_le_two)
      (mul_nonneg (inv_nonneg.2 hd.le) (Real.log_nonneg hR1))
  have habs0 : 0 < absMulHeight x := by
    rw [absMulHeight_eq x]
    exact Real.rpow_pos_of_pos (mulHeight_pos x) _
  have hsieg := Real.log_le_log habs0 hxle
  rw [hlogabs, Real.log_mul (Real.rpow_pos_of_pos hDK _).ne' (Real.rpow_pos_of_pos hb _).ne',
    Real.log_rpow hDK, Real.log_rpow hb, hlogb] at hsieg
  -- the exponent `rank / (N - rank)` is at most `N`
  have hrk : (B.rank : ℝ) < N := by exact_mod_cast hrank
  have he : (B.rank : ℝ) / (N - B.rank) ≤ N := by
    have h1 : (1 : ℝ) ≤ N - B.rank := by
      have : B.rank + 1 ≤ N := hrank
      have : (B.rank : ℝ) + 1 ≤ N := by exact_mod_cast this
      linarith
    exact (div_le_self (Nat.cast_nonneg _) h1).trans hrk.le
  have he0 : 0 ≤ (B.rank : ℝ) / (N - B.rank) :=
    div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hmain : Real.log (mulHeight x) ≤ 2⁻¹ * Real.log |(discr K : ℝ)|
      + d * (N * (Real.log N / 2 + (d : ℝ)⁻¹ * Real.log R)) := by
    have h2 := mul_le_mul_of_nonneg_left hsieg hd.le
    rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul] at h2
    refine h2.trans_eq' ?_ |>.trans ?_
    · rfl
    rw [mul_add, ← mul_assoc, mul_inv, ← mul_assoc, mul_comm (d : ℝ) 2⁻¹, mul_assoc 2⁻¹,
      mul_inv_cancel₀ hd.ne', mul_one]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right he hlogb0) hd.le)
  refine hmain.trans (add_le_add le_rfl ?_)
  have : (d : ℝ) * (N * (Real.log N / 2 + (d : ℝ)⁻¹ * Real.log R))
      = N * ((d : ℝ) / 2 * Real.log N + Real.log R) := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hHB) (by linarith)

open scoped Classical in
/-- **The bound on the heights of the pattern vectors, by heights**: at most the number of
patterns times `exp patternLogBound`. -/
theorem patternHeightBound_le [Nonempty ι]
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) :
    patternHeightBound Sfin L ≤ Fintype.card ((InfinitePlace K → Finset ι) ×
      ({w : FinitePlace K // w ∈ Sfin} → Finset ι)) * Real.exp (patternLogBound Sfin L) := by
  rw [patternHeightBound]
  refine (Finset.sum_le_sum fun p _ ↦ max_le (Real.one_le_exp patternLogBound_nonneg)
    (patternHeight_le hLInf hLFin p)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Pattern

end NumberField

end
end IntervalSource119

-- Upstream file DiophantineApproximation/FormBaseChange.lean
section IntervalSource120
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.



/-!
# Linear forms carried along a ring homomorphism

A linear form on `Fⁱ` is determined by its `#ι` coefficients `M (Pi.single j 1)`, so a ring
homomorphism `f : F →+* E` carries it to a linear form on `Eⁱ`: `Module.Dual.compRingHom M f` is
the form with the coefficients `f (M (Pi.single j 1))`. Two operations the Subspace Theorem with
algebraic coefficients needs are this one map:

* the **base change** of a system of forms along `algebraMap F E`, which is how forms with
  coefficients in `F` become forms over a larger field;
* the **conjugation** of a system of forms by a field automorphism `σ`, which is how the forms at
  one place above `v` produce forms at every other place above `v`.

That both are the same construction is what makes the composite `σ ∘ algebraMap F E` — the only
homomorphism that actually appears downstream — a single application of it.

## Main results

* `Module.Dual.compRingHom` and `Module.Dual.compRingHom_apply`: the construction.
* `Module.Dual.compRingHom_comp`: the evaluation identity `(M.compRingHom f) (f ∘ x) = f (M x)`,
  which is the only property of it a local factor sees.
* `Module.Dual.compRingHom_compRingHom`: it is functorial, so a conjugated base change is a single
  `compRingHom`.
* `Module.Dual.linearIndependent_compRingHom`: a linearly independent system stays linearly
  independent, over the larger field.
* `Module.Dual.linearIndependent_iff_isUnit_coeffMatrix`: what that rests on — a system of `#ι`
  forms on `Fⁱ` is independent exactly when its coefficient matrix is invertible.

## Implementation notes

⚠ **Independence over the larger field is a determinant statement, not a formal one.** That a
family stays independent under base change is false for a general ring map and for a family that
is not square; here the family has exactly `#ι` members and `Dual F (ι → F)` has dimension `#ι`,
so independence is invertibility of the coefficient matrix, and `RingHom.map_det` carries
invertibility along any homomorphism of fields. The direct argument — pull a dependence back
along `f` — works for an automorphism but not for an extension, so both cases are routed through
the matrix.

This is part of Layer 6.3 of the `DiophantineApproximation` roadmap.
-/



open Matrix Module

namespace Module.Dual

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F E : Type*} [CommRing F] [CommRing E]

/-- **A linear form is its vector of coefficients**: `M x = ∑ j, M (Pi.single j 1) * x j`. -/
theorem eq_sum_coeff (M : Dual F (ι → F)) (x : ι → F) :
    M x = ∑ j, M (Pi.single j 1) * x j := by
  rw [LinearMap.pi_apply_eq_sum_univ M x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, mul_comm]
  congr 2
  funext k
  simp [Pi.single_apply, eq_comm]

/-- **A linear form on `Fⁱ` carried along a ring homomorphism `f : F →+* E`**: the form on `Eⁱ`
whose coefficients are the images of the coefficients of `M`. -/
def compRingHom (M : Dual F (ι → F)) (f : F →+* E) : Dual E (ι → E) :=
  ∑ j, f (M (Pi.single j 1)) • (LinearMap.proj j : Dual E (ι → E))

theorem compRingHom_apply (M : Dual F (ι → F)) (f : F →+* E) (z : ι → E) :
    M.compRingHom f z = ∑ j, f (M (Pi.single j 1)) * z j := by
  simp [compRingHom]

@[simp] theorem compRingHom_single (M : Dual F (ι → F)) (f : F →+* E) (j : ι) :
    M.compRingHom f (Pi.single j 1) = f (M (Pi.single j 1)) := by
  rw [compRingHom_apply, Finset.sum_eq_single j (fun b _ hb ↦ by
    rw [Pi.single_eq_of_ne hb, mul_zero]) (fun h ↦ absurd (Finset.mem_univ j) h),
    Pi.single_eq_same, mul_one]

/-- **The evaluation identity.** On a point of `Fⁱ` carried along `f`, the carried form takes the
carried value. This is the whole of what a local factor of the Subspace Theorem uses. -/
theorem compRingHom_comp (M : Dual F (ι → F)) (f : F →+* E) (x : ι → F) :
    M.compRingHom f (fun i ↦ f (x i)) = f (M x) := by
  rw [compRingHom_apply, eq_sum_coeff M x, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]

/-- **Functoriality**: a base change followed by a conjugation is a single `compRingHom`. -/
theorem compRingHom_compRingHom {E' : Type*} [CommRing E'] (M : Dual F (ι → F)) (f : F →+* E)
    (g : E →+* E') : (M.compRingHom f).compRingHom g = M.compRingHom (g.comp f) := by
  refine LinearMap.ext fun z ↦ ?_
  rw [compRingHom_apply, compRingHom_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [compRingHom_single]; rfl

section Field

variable {F E : Type*} [Field F] [Field E]

/-- **The coefficient matrix of a family of linear forms on `Fⁱ`**, the `i`-th row being the
coefficients of the `i`-th form. -/
def coeffMatrix (L : ι → Dual F (ι → F)) : Matrix ι ι F :=
  Matrix.of fun i j ↦ L i (Pi.single j 1)

/-- A linear combination of forms vanishes exactly when the same combination of the rows of the
coefficient matrix does. -/
theorem sum_smul_eq_zero_iff (L : ι → Dual F (ι → F)) (c : ι → F) :
    ∑ i, c i • L i = 0 ↔ ∑ i, c i • coeffMatrix L i = 0 := by
  constructor
  · intro h
    funext j
    have := congrFun (congrArg (fun (M : Dual F (ι → F)) ↦ (M : (ι → F) → F)) h) (Pi.single j 1)
    simpa [coeffMatrix, Finset.sum_apply] using this
  · intro h
    refine LinearMap.ext fun z ↦ ?_
    have hz : ∀ j, ∑ i, c i * L i (Pi.single j 1) = 0 := fun j ↦ by
      have := congrFun h j
      simpa [coeffMatrix, Finset.sum_apply] using this
    simp only [LinearMap.zero_apply]
    calc (∑ i, c i • L i) z = ∑ i, c i * L i z := by simp [Finset.sum_apply]
      _ = ∑ i, c i * ∑ j, L i (Pi.single j 1) * z j := by
          exact Finset.sum_congr rfl fun i _ ↦ by rw [eq_sum_coeff (L i) z]
      _ = ∑ j, (∑ i, c i * L i (Pi.single j 1)) * z j := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
          exact Finset.sum_comm
      _ = 0 := by simp [hz]

/-- **A square system of linear forms is independent exactly when its coefficient matrix is
invertible.** -/
theorem linearIndependent_iff_isUnit_coeffMatrix (L : ι → Dual F (ι → F)) :
    LinearIndependent F L ↔ IsUnit (coeffMatrix L) := by
  rw [← Matrix.linearIndependent_row_iff_isUnit, Fintype.linearIndependent_iff,
    Fintype.linearIndependent_iff]
  exact forall_congr' fun c ↦ imp_congr_left (sum_smul_eq_zero_iff L c)

/-- **Independence survives a homomorphism of fields.** A system of `#ι` linearly independent
forms on `Fⁱ` carries to a linearly independent system on `Eⁱ`, for the base change and for a
conjugation alike. -/
theorem linearIndependent_compRingHom {L : ι → Dual F (ι → F)} (hL : LinearIndependent F L)
    (f : F →+* E) : LinearIndependent E fun i ↦ (L i).compRingHom f := by
  rw [linearIndependent_iff_isUnit_coeffMatrix] at hL ⊢
  have hmap : coeffMatrix (fun i ↦ (L i).compRingHom f) = (coeffMatrix L).map f := by
    ext i j
    simp [coeffMatrix, compRingHom_single]
  have hdet : ((coeffMatrix L).map f).det = f (coeffMatrix L).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rw [hmap, Matrix.isUnit_iff_isUnit_det, hdet]
  rw [Matrix.isUnit_iff_isUnit_det] at hL
  exact hL.map f

end Field

end Module.Dual

end
end IntervalSource120

-- Upstream file DiophantineApproximation/ConjugatePlaces.lean
section IntervalSource121
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.


/-!
# Conjugate absolute values

Let `F / K` be a Galois extension of number fields. The Galois group acts on the absolute values
of `F` by `σ • w = w ∘ σ⁻¹`, and the action preserves the fibre over a place `v` of `K`, because
`σ` fixes `K` pointwise. The theorem of this file is that the action on that fibre is
**transitive**: any two absolute values of `F` restricting to `v` are conjugate.

## Main results

* `NumberField.exists_smul_eq_of_liesOver`: the milestone — for `F / K` Galois and `v` a place of
  `K`, any two absolute values of `F` over `v` differ by an element of `Gal(F/K)`.
* `NumberField.exists_smul_eq_of_liesOver_infinitePlace` and
  `NumberField.exists_smul_eq_of_liesOver_finitePlace`: the two halves.
* `NumberField.setOf_liesOver_eq_range_smul`: the same as a set identity — the fibre over `v` is
  one orbit — which is the form Layer 6.3 uses.
* `AbsoluteValue.instMulActionAlgEquiv`: the action itself, `σ • w = w ∘ σ⁻¹`, on all absolute
  values of `F`, matching Mathlib's action on `NumberField.InfinitePlace`.
* `AbsoluteValue.liesOver_smul`: the action preserves each fibre.

## Implementation notes

The infinite half is Mathlib's `NumberField.InfinitePlace.exists_smul_eq_of_comap_eq` read through
Layer 0.1: `w` and `w'` *are* infinite places of `F`, and their restrictions agree.

⚠ The finite half needs **no equivariance statement about finite places**, and in particular
neither `Ideal.absNorm (σ 𝔓) = Ideal.absNorm 𝔓` nor invariance of the adic valuation, none of
which Mathlib has. Layer 0.1 classifies `w ∘ σ` on its own, as an absolute value over `v`, and
Layer 0.1's uniqueness clause identifies the prime it produces: `{y ∈ 𝓞 F | w (σ y) < 1}` is the
contraction of `{y | w y < 1}` along `σ`. Mathlib's `Ideal.exists_comap_galRestrict_eq` supplies
a `σ` carrying one prime above `𝔭` to another, and that is the whole proof. The exponents need
not be compared either: each side carries the exponent its own prime dictates.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Corollary 1.3.5.

This is the first half of Layer 0.2 of the `DiophantineApproximation` roadmap.
-/



open IsDedekindDomain NumberField

namespace AbsoluteValue

section Action

variable {K F S : Type*} [CommSemiring K] [Semiring F] [Algebra K F] [Semiring S] [PartialOrder S]

/-- The Galois group of `F / K` acts on the absolute values of `F` by `σ • w = w ∘ σ⁻¹`. This is
the action Mathlib defines on `NumberField.InfinitePlace`, on all absolute values at once. -/
instance instMulActionAlgEquiv : MulAction (F ≃ₐ[K] F) (AbsoluteValue F S) where
  smul σ w := w.comp (f := (σ.symm : F →+* F)) (EquivLike.injective σ.symm)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem smul_apply (σ : F ≃ₐ[K] F) (w : AbsoluteValue F S) (x : F) :
    (σ • w) x = w (σ.symm x) := rfl

end Action

/-- **Conjugation preserves the fibre.** An element of `Gal(F/K)` fixes `K` pointwise, so it
carries absolute values over `v` to absolute values over `v`. -/
theorem liesOver_smul {K F : Type*} [Field K] [Field F] [Algebra K F] {v : AbsoluteValue K ℝ}
    (w : AbsoluteValue F ℝ) [w.LiesOver v] (σ : F ≃ₐ[K] F) : (σ • w).LiesOver v :=
  ⟨AbsoluteValue.ext fun u => by
    change w (σ.symm (algebraMap K F u)) = v u
    rw [AlgEquiv.commutes, apply_algebraMap_of_liesOver (v := v) w u]⟩

end AbsoluteValue

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

omit [NumberField K] [NumberField F] in
/-- **Conjugate absolute values above an infinite place.** -/
theorem exists_smul_eq_of_liesOver_infinitePlace [IsGalois K F] (v : InfinitePlace K)
    (w w' : AbsoluteValue F ℝ) [w.LiesOver v.1] [w'.LiesOver v.1] :
    ∃ σ : F ≃ₐ[K] F, σ • w = w' := by
  obtain ⟨w₁, hw₁⟩ := exists_infinitePlace_eq_of_liesOver v w
  obtain ⟨w₁', hw₁'⟩ := exists_infinitePlace_eq_of_liesOver v w'
  have h₁ : w₁.LiesOver v := ⟨by rw [hw₁]; exact AbsoluteValue.LiesOver.under_eq w v.1⟩
  have h₁' : w₁'.LiesOver v := ⟨by rw [hw₁']; exact AbsoluteValue.LiesOver.under_eq w' v.1⟩
  obtain ⟨σ, hσ⟩ := InfinitePlace.exists_smul_eq_of_comap_eq
    ((InfinitePlace.LiesOver.comap_eq w₁ v).trans (InfinitePlace.LiesOver.comap_eq w₁' v).symm)
  refine ⟨σ, AbsoluteValue.ext fun x => ?_⟩
  have hx : w₁ (σ.symm x) = w₁' x := by rw [← hσ]; rfl
  rw [AbsoluteValue.smul_apply, ← hw₁, ← hw₁']
  exact hx

/-- **Conjugate absolute values above a finite place.** -/
theorem exists_smul_eq_of_liesOver_finitePlace [IsGalois K F] (v : FinitePlace K)
    (w w' : AbsoluteValue F ℝ) [w.LiesOver v.1] [w'.LiesOver v.1] :
    ∃ σ : F ≃ₐ[K] F, σ • w = w' := by
  obtain ⟨P, hP, hPw⟩ := exists_finitePlace_rpow_inv_eq_of_liesOver v w
  obtain ⟨Q, hQ, hQw⟩ := exists_finitePlace_rpow_inv_eq_of_liesOver v w'
  obtain ⟨τ, hτ⟩ := Ideal.exists_comap_galRestrict_eq (𝓞 K) K F (𝓞 F)
    (p := v.maximalIdeal.asIdeal) (P₁ := P.asIdeal) (P₂ := Q.asIdeal)
    ⟨P.isPrime, hP⟩ ⟨Q.isPrime, hQ⟩
  have hpos : ∀ R : HeightOneSpectrum (𝓞 F),
      (0 : ℝ) < (((R.asIdeal.ramificationIdx (𝓞 K) * R.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ))⁻¹ :=
    fun R => inv_pos.mpr (by
      exact_mod_cast Nat.mul_pos (R.asIdeal.ramificationIdx_pos (𝓞 K))
        (R.asIdeal.inertiaDeg_pos (𝓞 K)))
  have hlo : (τ.symm • w).LiesOver v.1 := AbsoluteValue.liesOver_smul w τ.symm
  obtain ⟨R, -, hRw⟩ := exists_finitePlace_rpow_inv_eq_of_liesOver v (τ.symm • w)
  have hgal : ∀ y : 𝓞 F,
      τ.symm.symm ((y : F)) = ((galRestrict (𝓞 K) K F (𝓞 F) τ y : 𝓞 F) : F) := by
    intro y
    rw [AlgEquiv.symm_symm, RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap]
    exact (algebraMap_galRestrict_apply (𝓞 K) τ y).symm
  have hRQ : R = Q := by
    refine HeightOneSpectrum.ext (SetLike.ext fun y => ?_)
    rw [AbsoluteValue.mem_iff_apply_lt_one_of_rpow_eq (hpos R) hRw y, ← hτ, Ideal.mem_comap,
      AbsoluteValue.mem_iff_apply_lt_one_of_rpow_eq (hpos P) hPw]
    rw [AbsoluteValue.smul_apply, hgal y]
  refine ⟨τ.symm, AbsoluteValue.ext fun x => ?_⟩
  rw [hQw x, ← hRQ, ← hRw x]

/-- **Layer 0.2, conjugate absolute values.** For `F / K` Galois, the Galois group acts
transitively on the absolute values of `F` lying over a place of `K`. -/
theorem exists_smul_eq_of_liesOver [IsGalois K F] (v : AbsoluteValue K ℝ)
    (hv : IsInfinitePlace v ∨ IsFinitePlace v) (w w' : AbsoluteValue F ℝ)
    [w.LiesOver v] [w'.LiesOver v] : ∃ σ : F ≃ₐ[K] F, σ • w = w' := by
  rcases hv with h | h
  · obtain ⟨v', rfl⟩ := (isInfinitePlace_iff v).mp h
    exact exists_smul_eq_of_liesOver_infinitePlace v' w w'
  · obtain ⟨v', rfl⟩ := (isFinitePlace_iff v).mp h
    exact exists_smul_eq_of_liesOver_finitePlace v' w w'

/-- **The fibre over `v` is a single orbit**, the form of Layer 0.2 that Layer 6.3 uses: every
absolute value of `F` over `v` is `σ • w` for one fixed `w` over `v`, and conversely. -/
theorem setOf_liesOver_eq_range_smul [IsGalois K F] (v : AbsoluteValue K ℝ)
    (hv : IsInfinitePlace v ∨ IsFinitePlace v) (w : AbsoluteValue F ℝ) [w.LiesOver v] :
    {w' : AbsoluteValue F ℝ | w'.LiesOver v} = Set.range fun σ : F ≃ₐ[K] F => σ • w := by
  ext w'
  constructor
  · intro hw'
    have : w'.LiesOver v := hw'
    exact exists_smul_eq_of_liesOver v hv w w'
  · rintro ⟨σ, rfl⟩
    exact AbsoluteValue.liesOver_smul w σ

end NumberField

section Examples

/-! ### Acceptance criteria -/

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

/-- **In the trivial extension the action is trivial**, because `Gal(K/K)` is. Together with the
fibre computation of Layer 0.1 this is the degenerate case of transitivity. -/
example (w : AbsoluteValue K ℝ) (σ : K ≃ₐ[K] K) : σ • w = w :=
  AbsoluteValue.ext fun x => by simpa using congrArg w (σ.symm.commutes x)

/-- **Conjugation preserves the archimedean/nonarchimedean split**, on the nose: it is a
relabelling of the field. -/
example (w : AbsoluteValue F ℝ) (σ : F ≃ₐ[K] F) (hna : IsNonarchimedean (w : F → ℝ)) :
    IsNonarchimedean (((σ • w : AbsoluteValue F ℝ)) : F → ℝ) := fun x y => by
  rw [AbsoluteValue.smul_apply, AbsoluteValue.smul_apply, AbsoluteValue.smul_apply, map_add]
  exact hna (σ.symm x) (σ.symm y)

/-- **Rejection test: the inverse in `σ • w = w ∘ σ⁻¹` is not decoration.** Composing with `σ`
instead reverses the order of a product, so `σ ↦ w ∘ σ` is an anti-action and cannot be a
`MulAction`; the two agree only on a commutative Galois group. -/
example (w : AbsoluteValue F ℝ) (σ τ : F ≃ₐ[K] F) (x : F) :
    ((σ * τ) • w) x = w (τ.symm (σ.symm x)) := rfl

/-- **Transitivity does need `F / K` Galois**, and this is where it enters: without it Mathlib's
`Ideal.exists_comap_galRestrict_eq` has no conclusion to offer, and the fibre over a finite place
genuinely splits into several orbits. The hypothesis is recorded here as the instance the
milestone takes. -/
example [IsGalois K F] (v : FinitePlace K) (w w' : AbsoluteValue F ℝ)
    [w.LiesOver v.1] [w'.LiesOver v.1] : ∃ σ : F ≃ₐ[K] F, σ • w = w' :=
  NumberField.exists_smul_eq_of_liesOver_finitePlace v w w'

end Examples

end
end IntervalSource121

-- Upstream file DiophantineApproximation/PlaceConjugation.lean
section IntervalSource122
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.


/-!
# The places of a Galois extension as conjugates of one of them

For `E / K` Galois and a place `v` of `K`, Layer 0.2 says that the absolute values of `E` over `v`
form one orbit of `Gal(E/K)`. The Subspace Theorem with algebraic coefficients needs that in a
shape Layer 0.2 does not state: for a **typed place** `V` of `E` above `v` — an
`InfinitePlace E` or a `FinitePlace E`, both normalized as Mathlib normalizes them — and a chosen
absolute value `w'` of `E` over `v`, an automorphism `σ` with

```text
V (σ z) = w' z ^ (local degree)      for every z in E,
```

the local degree being `1` at an infinite place and `e f` at a finite one. At an infinite place
this is Layer 0.2 verbatim, because an infinite place of `E` above `v` *is* an absolute value over
`v`; at a finite place it is not, because Mathlib's finite places are normalized so that the
product formula holds with exponent one and therefore restrict to `v ^ (e f)` and not to `v`. The
`(e f)`-th root of a finite place is the absolute value Layer 0.2 applies to.

## Main results

* `NumberField.InfinitePlace.exists_algEquiv_apply_eq` and
  `NumberField.FinitePlace.exists_algEquiv_apply_eq`: the two shapes.
* `Real.iSup_pow_eq`: a supremum of nonnegative reals over a finite nonempty index commutes with
  a power — the shape in which a finite place's normalization passes through the denominator of a
  local factor.

## Implementation notes

⚠ **The finite half needs the `(e f)`-th root, and that root is an absolute value only because
the place is nonarchimedean.** `AbsoluteValue.nonarchRpow` of Layer 0.1 is what supplies it; at an
archimedean place only the exponents `t ≤ 1` are available, which is one more reason the two
halves cannot be treated uniformly.

This is part of Layer 6.3 of the `DiophantineApproximation` roadmap.
-/



open NumberField

namespace Real

/-- **A supremum commutes with a power**, for nonnegative reals over a finite nonempty index. -/
theorem iSup_pow_eq {ι : Type*} [Finite ι] [Nonempty ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    ⨆ i, f i ^ n = (⨆ i, f i) ^ n := by
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max f
  have h1 : ⨆ i, f i = f i₀ :=
    le_antisymm (Real.iSup_le hi₀ (hf i₀)) (Finite.le_ciSup_of_le i₀ le_rfl)
  have h2 : ⨆ i, f i ^ n = f i₀ ^ n :=
    le_antisymm (Real.iSup_le (fun i ↦ pow_le_pow_left₀ (hf i) (hi₀ i) n) (pow_nonneg (hf i₀) n))
      (Finite.le_ciSup_of_le i₀ le_rfl)
  rw [h1, h2]

end Real

namespace NumberField

variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]

/-- **Every infinite place of `E` above `v` is a conjugate of the chosen absolute value over `v`**
(Bombieri–Gubler, Remark 7.2.3). At an infinite place the local degree is absorbed in `mult`, so
no exponent appears. -/
theorem InfinitePlace.exists_algEquiv_apply_eq [IsGalois K E] (v : InfinitePlace K)
    (w' : AbsoluteValue E ℝ) [w'.LiesOver v.1] (V : InfinitePlace E) (hV : V.LiesOver v) :
    ∃ σ : E ≃ₐ[K] E, ∀ z : E, V (σ z) = w' z := by
  have hmem : V.1 ∈ {w' : AbsoluteValue E ℝ | w'.LiesOver v.1} := hV
  rw [setOf_liesOver_eq_range_smul v.1 (Or.inl (isInfinitePlace v)) w'] at hmem
  obtain ⟨σ, hσ⟩ := hmem
  exact ⟨σ, fun z ↦ by rw [show V (σ z) = V.1 (σ z) from rfl, ← hσ]; simp⟩

/-- **Every finite place of `E` above `v` is a conjugate of the chosen absolute value over `v`,
raised to the local degree** (Bombieri–Gubler, Remark 7.2.3). The exponent is the price of
Mathlib's normalization of finite places; Layer 0.2 applies to the `(e f)`-th root. -/
theorem FinitePlace.exists_algEquiv_apply_eq [IsGalois K E] (v : FinitePlace K)
    (w' : AbsoluteValue E ℝ) [w'.LiesOver v.1] (V : FinitePlace E) (hV : V.LiesOver v) :
    ∃ σ : E ≃ₐ[K] E, ∀ z : E, V (σ z) = w' z ^ V.localDegree K := by
  have := hV
  have he : 0 < V.localDegree K := V.localDegree_pos
  have hna : IsNonarchimedean (V.1 : E → ℝ) := by
    rw [← V.mk_maximalIdeal]
    exact isNonarchimedean_mk _
  have hinv : (0 : ℝ) < ((V.localDegree K : ℝ))⁻¹ := by positivity
  set Vt := AbsoluteValue.nonarchRpow hna hinv with hVt
  have hpow : ∀ z : E, Vt z ^ V.localDegree K = V z := by
    intro z
    rw [hVt, AbsoluteValue.nonarchRpow_apply, ← Real.rpow_natCast (V.1 z ^ _) _,
      ← Real.rpow_mul (V.1.nonneg z), inv_mul_cancel₀ (by exact_mod_cast he.ne'),
      Real.rpow_one]
    rfl
  have hVtover : Vt.LiesOver v.1 := by
    refine ⟨AbsoluteValue.ext fun y ↦ ?_⟩
    change Vt (algebraMap K E y) = v y
    have hy : (0 : ℝ) ≤ v y := apply_nonneg _ _
    rw [hVt, AbsoluteValue.nonarchRpow_apply,
      show V.1 (algebraMap K E y) = v y ^ V.localDegree K from V.apply_algebraMap v y,
      ← Real.rpow_natCast (v y) (V.localDegree K), ← Real.rpow_mul hy,
      mul_inv_cancel₀ (by exact_mod_cast he.ne'), Real.rpow_one]
  have hmem : Vt ∈ {w' : AbsoluteValue E ℝ | w'.LiesOver v.1} := hVtover
  rw [setOf_liesOver_eq_range_smul v.1 (Or.inr (isFinitePlace v)) w'] at hmem
  obtain ⟨σ, hσ⟩ := hmem
  refine ⟨σ, fun z ↦ ?_⟩
  rw [← hpow (σ z), ← hσ]
  simp

end NumberField

end
end IntervalSource122

-- Upstream file DiophantineApproximation/ExtensionApproxProd.lean
section IntervalSource123
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






-- Used only inside proofs.


/-!
# The central quantity of the Subspace Theorem over a Galois extension

For `E / K` Galois and a point `x` of `Kⁱ`, the quantity `approxProd` measured over `K` with one
chosen absolute value of `E` above each place, and measured over `E` at **every** place above
those places with the conjugated systems of forms, differ by exactly the degree:

```text
approxProd_E (places above S) (conjugates of L) (x over E)  =  approxProd_K S w' L x ^ [E : K].
```

This is Bombieri–Gubler's Remark 7.2.3, and it is the whole of what carries the Subspace Theorem
from coefficients in `K` to coefficients in a finite extension. The reason it is an equality and
not an inequality is that a point of `Kⁱ` sees the same local factor at every place above `v`:
the conjugation that moves the chosen absolute value to another place above `v` moves the system
of forms with it, and the point is fixed by it.

## Main results

* `NumberField.conjSystem`: the system of forms on `Eⁱ`, defined at every absolute value of `E` at
  once, which carries a conjugate of the system at `v` to each place above `v`.
* `NumberField.exists_conjSystem_inf` and `NumberField.exists_conjSystem_fin`: it *is* a conjugate
  there, with the automorphism named.
* `NumberField.conjSystem_apply_inf` and `NumberField.conjSystem_apply_fin`: the local factors at
  a point of `Kⁱ`, which is where the conjugation disappears.
* `NumberField.linearIndependent_conjSystem_inf` and
  `NumberField.linearIndependent_conjSystem_fin`: the conjugated systems are independent, which is
  what the Subspace Theorem over `E` requires of them.
* `NumberField.approxProd_conjSystem`: the identity above.

## Implementation notes

⚠ **The system has to be a function of the absolute value, so the two kinds of place must be told
apart.** `approxProd` reads its forms at `V.1` for typed places `V`, infinite and finite alike, so
`conjSystem` is defined by cases on an absolute value of `E` and the cases must not overlap;
`NumberField.InfinitePlace.val_ne_finitePlace_val` is what makes them exclusive. The alternative —
two systems — is not available, because `approxProd` takes one.

⚠ **The place of `K` under a place of `E` is recovered from the *relation*, not from a
restriction map.** The definition chooses a triple `(v, V, σ)` for each absolute value; that the
`v` it chooses is the one wanted is proved, not built in, and the proof is that both restrict the
same absolute value of `E` to `K`. This avoids needing a contraction map on finite places, which
Mathlib does not have, and avoids needing that distinct places of `K` are inequivalent.

⚠ **At a finite place the exponent is the local degree, at an infinite place it is `1`.** Mathlib
normalizes finite places so that the product formula holds with exponent one, which makes a finite
place of `E` restrict to `v ^ (e f)` rather than to `v`; the `(e f)` cancels against
`NumberField.FinitePlace.sum_localDegree` exactly as `mult` cancels against
`NumberField.InfinitePlace.sum_mult` at the infinite places. That the two cancellations produce
the same exponent `[E : K]` is why the identity is uniform.

This is part of Layer 6.3 of the `DiophantineApproximation` roadmap.
-/



open Finset Module NumberField

namespace NumberField

variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Classical in
/-- The system of forms on `Eⁱ` that puts, at every place of `E` above a place `v` of the two
finsets, a conjugate of the system at `v`. -/
noncomputable def conjSystem (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w' : AbsoluteValue K ℝ → AbsoluteValue E ℝ) (L : AbsoluteValue K ℝ → ι → Dual E (ι → E))
    (U : AbsoluteValue E ℝ) : ι → Dual E (ι → E) :=
  if h : ∃ p : InfinitePlace K × InfinitePlace E × (E ≃ₐ[K] E),
      p.1 ∈ Sinf ∧ p.2.1.1 = U ∧ ∀ z : E, p.2.1 (p.2.2 z) = w' p.1.1 z then
    fun i ↦ (L h.choose.1.1 i).compRingHom (h.choose.2.2 : E →+* E)
  else if h' : ∃ p : FinitePlace K × FinitePlace E × (E ≃ₐ[K] E),
      p.1 ∈ Sfin ∧ p.2.1.1 = U ∧
        ∀ z : E, p.2.1 (p.2.2 z) = w' p.1.1 z ^ p.2.1.localDegree K then
    fun i ↦ (L h'.choose.1.1 i).compRingHom (h'.choose.2.2 : E →+* E)
  else fun i ↦ LinearMap.proj i

variable {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
  {w' : AbsoluteValue K ℝ → AbsoluteValue E ℝ} {L : AbsoluteValue K ℝ → ι → Dual E (ι → E)}

/-- At an infinite place above `v ∈ Sinf` the system is a conjugate of the one at `v`. -/
theorem exists_conjSystem_inf [IsGalois K E] (hw : ∀ v ∈ Sinf, (w' v.1).LiesOver v.1)
    {v : InfinitePlace K} (hv : v ∈ Sinf) {V : InfinitePlace E} (hV : V.LiesOver v) :
    ∃ σ : E ≃ₐ[K] E, (∀ z : E, V (σ z) = w' v.1 z) ∧
      conjSystem Sinf Sfin w' L V.1 = fun i ↦ (L v.1 i).compRingHom (σ : E →+* E) := by
  classical
  have hlo := hw v hv
  obtain ⟨σ₀, hσ₀⟩ := InfinitePlace.exists_algEquiv_apply_eq v (w' v.1) V hV
  have hex : ∃ p : InfinitePlace K × InfinitePlace E × (E ≃ₐ[K] E),
      p.1 ∈ Sinf ∧ p.2.1.1 = V.1 ∧ ∀ z : E, p.2.1 (p.2.2 z) = w' p.1.1 z :=
    ⟨(v, V, σ₀), hv, rfl, hσ₀⟩
  obtain ⟨hv', hVV, hrel⟩ := hex.choose_spec
  set p := hex.choose with hp
  have hlo' := hw p.1 hv'
  have hVeq : p.2.1 = V := Subtype.ext hVV
  have hveq : p.1 = v := by
    refine Subtype.ext (AbsoluteValue.ext fun y ↦ ?_)
    have h1 : p.2.1 (algebraMap K E y) = w' p.1.1 (algebraMap K E y) := by
      have := hrel (algebraMap K E y)
      rwa [AlgEquiv.commutes] at this
    rw [hVeq] at h1
    have h2 : w' p.1.1 (algebraMap K E y) = p.1 y :=
      congrFun (congrArg (fun (a : AbsoluteValue K ℝ) ↦ (a : K → ℝ))
        (AbsoluteValue.LiesOver.under_eq (w' p.1.1) p.1.1 (K := K))) y
    have h3 : V (algebraMap K E y) = v y :=
      congrFun (congrArg (fun (a : AbsoluteValue K ℝ) ↦ (a : K → ℝ))
        (AbsoluteValue.LiesOver.under_eq V.1 v.1 (K := K))) y
    rw [h2] at h1
    rw [← InfinitePlace.coe_apply, ← InfinitePlace.coe_apply, ← h1, h3]
  refine ⟨p.2.2, fun z ↦ ?_, ?_⟩
  · rw [← hVeq, ← hveq]; exact hrel z
  · rw [show conjSystem Sinf Sfin w' L V.1
        = fun i ↦ (L hex.choose.1.1 i).compRingHom (hex.choose.2.2 : E →+* E) by
      rw [conjSystem]
      split
      · rfl
      · exact absurd hex ‹_›, ← hp, hveq]


/-- At a finite place above `v ∈ Sfin` the system is a conjugate of the one at `v`. -/
theorem exists_conjSystem_fin [IsGalois K E] (hw : ∀ v ∈ Sfin, (w' v.1).LiesOver v.1)
    {v : FinitePlace K} (hv : v ∈ Sfin) {V : FinitePlace E} (hV : V.LiesOver v) :
    ∃ σ : E ≃ₐ[K] E, (∀ z : E, V (σ z) = w' v.1 z ^ V.localDegree K) ∧
      conjSystem Sinf Sfin w' L V.1 = fun i ↦ (L v.1 i).compRingHom (σ : E →+* E) := by
  classical
  have hVv := hV
  have hlo := hw v hv
  obtain ⟨σ₀, hσ₀⟩ := FinitePlace.exists_algEquiv_apply_eq v (w' v.1) V hV
  have hnoinf : ¬ ∃ p : InfinitePlace K × InfinitePlace E × (E ≃ₐ[K] E),
      p.1 ∈ Sinf ∧ p.2.1.1 = V.1 ∧ ∀ z : E, p.2.1 (p.2.2 z) = w' p.1.1 z := by
    rintro ⟨p, -, hpv, -⟩
    exact InfinitePlace.val_ne_finitePlace_val p.2.1 V hpv
  have hex : ∃ p : FinitePlace K × FinitePlace E × (E ≃ₐ[K] E),
      p.1 ∈ Sfin ∧ p.2.1.1 = V.1 ∧
        ∀ z : E, p.2.1 (p.2.2 z) = w' p.1.1 z ^ p.2.1.localDegree K :=
    ⟨(v, V, σ₀), hv, rfl, hσ₀⟩
  obtain ⟨hv', hVV, hrel⟩ := hex.choose_spec
  set p := hex.choose with hp
  have hlo' := hw p.1 hv'
  have hVeq : p.2.1 = V := Subtype.ext hVV
  have he : 0 < V.localDegree K := V.localDegree_pos
  have hveq : p.1 = v := by
    refine Subtype.ext (AbsoluteValue.ext fun y ↦ ?_)
    have h1 : V (algebraMap K E y) = w' p.1.1 (algebraMap K E y) ^ V.localDegree K := by
      have := hrel (algebraMap K E y)
      rwa [AlgEquiv.commutes, hVeq] at this
    have h2 : w' p.1.1 (algebraMap K E y) = p.1 y :=
      congrFun (congrArg (fun (a : AbsoluteValue K ℝ) ↦ (a : K → ℝ))
        (AbsoluteValue.LiesOver.under_eq (w' p.1.1) p.1.1 (K := K))) y
    have h3 : V (algebraMap K E y) = v y ^ V.localDegree K := V.apply_algebraMap v y
    rw [h2, h3] at h1
    exact (pow_left_inj₀ (apply_nonneg _ _) (apply_nonneg _ _) he.ne').1 h1.symm
  refine ⟨p.2.2, fun z ↦ ?_, ?_⟩
  · rw [← hVeq, ← hveq]; exact hrel z
  · rw [show conjSystem Sinf Sfin w' L V.1
        = fun i ↦ (L hex.choose.1.1 i).compRingHom (hex.choose.2.2 : E →+* E) by
      rw [conjSystem]
      split
      · exact absurd ‹_› hnoinf
      · rfl, ← hp, hveq]


/-- **The local factor at an infinite place above `v`, at a point of `Kⁱ`.** The conjugation
disappears: the point is fixed by it, so the value is the one the chosen absolute value over `v`
gives. -/
theorem conjSystem_apply_inf [IsGalois K E] (hw : ∀ v ∈ Sinf, (w' v.1).LiesOver v.1)
    {v : InfinitePlace K} (hv : v ∈ Sinf) {V : InfinitePlace E} (hV : V.LiesOver v)
    (i : ι) (x : ι → K) :
    V (conjSystem Sinf Sfin w' L V.1 i (fun j ↦ algebraMap K E (x j)))
      = w' v.1 (L v.1 i (fun j ↦ algebraMap K E (x j))) := by
  obtain ⟨σ, hσ, heq⟩ := exists_conjSystem_inf (Sfin := Sfin) (L := L) hw hv hV
  have hfix : (fun j ↦ algebraMap K E (x j)) = fun j ↦ (σ : E →+* E) (algebraMap K E (x j)) := by
    funext j
    exact (AlgEquiv.commutes σ (x j)).symm
  have hval : ((L v.1 i).compRingHom (σ : E →+* E)) (fun j ↦ algebraMap K E (x j))
      = σ (L v.1 i (fun j ↦ algebraMap K E (x j))) := by
    conv_lhs => rw [hfix]
    exact Module.Dual.compRingHom_comp (L v.1 i) (σ : E →+* E) _
  rw [heq, hval]
  exact hσ _

/-- **The local factor at a finite place above `v`, at a point of `Kⁱ`.** As at an infinite
place, except for the local degree that Mathlib's normalization of finite places carries. -/
theorem conjSystem_apply_fin [IsGalois K E] (hw : ∀ v ∈ Sfin, (w' v.1).LiesOver v.1)
    {v : FinitePlace K} (hv : v ∈ Sfin) {V : FinitePlace E} (hV : V.LiesOver v)
    (i : ι) (x : ι → K) :
    V (conjSystem Sinf Sfin w' L V.1 i (fun j ↦ algebraMap K E (x j)))
      = w' v.1 (L v.1 i (fun j ↦ algebraMap K E (x j))) ^ V.localDegree K := by
  obtain ⟨σ, hσ, heq⟩ := exists_conjSystem_fin (Sinf := Sinf) (L := L) hw hv hV
  have hfix : (fun j ↦ algebraMap K E (x j)) = fun j ↦ (σ : E →+* E) (algebraMap K E (x j)) := by
    funext j
    exact (AlgEquiv.commutes σ (x j)).symm
  have hval : ((L v.1 i).compRingHom (σ : E →+* E)) (fun j ↦ algebraMap K E (x j))
      = σ (L v.1 i (fun j ↦ algebraMap K E (x j))) := by
    conv_lhs => rw [hfix]
    exact Module.Dual.compRingHom_comp (L v.1 i) (σ : E →+* E) _
  rw [heq, hval]
  exact hσ _

/-- The conjugated system at an infinite place above `v ∈ Sinf` is linearly independent. -/
theorem linearIndependent_conjSystem_inf [IsGalois K E] (hw : ∀ v ∈ Sinf, (w' v.1).LiesOver v.1)
    (hL : ∀ v ∈ Sinf, LinearIndependent E (L v.1))
    {v : InfinitePlace K} (hv : v ∈ Sinf) {V : InfinitePlace E} (hV : V.LiesOver v) :
    LinearIndependent E (conjSystem Sinf Sfin w' L V.1) := by
  obtain ⟨σ, -, heq⟩ := exists_conjSystem_inf (Sfin := Sfin) (L := L) hw hv hV
  rw [heq]
  exact Module.Dual.linearIndependent_compRingHom (hL v hv) _

/-- The conjugated system at a finite place above `v ∈ Sfin` is linearly independent. -/
theorem linearIndependent_conjSystem_fin [IsGalois K E] (hw : ∀ v ∈ Sfin, (w' v.1).LiesOver v.1)
    (hL : ∀ v ∈ Sfin, LinearIndependent E (L v.1))
    {v : FinitePlace K} (hv : v ∈ Sfin) {V : FinitePlace E} (hV : V.LiesOver v) :
    LinearIndependent E (conjSystem Sinf Sfin w' L V.1) := by
  obtain ⟨σ, -, heq⟩ := exists_conjSystem_fin (Sinf := Sinf) (L := L) hw hv hV
  rw [heq]
  exact Module.Dual.linearIndependent_compRingHom (hL v hv) _


open scoped Classical in
/-- The fibres of the infinite places of `E` over distinct infinite places of `K` are disjoint:
an absolute value of `E` restricts to one absolute value of `K`. -/
theorem pairwiseDisjoint_placesOverFinset_inf (S : Finset (InfinitePlace K)) :
    (S : Set (InfinitePlace K)).PairwiseDisjoint (InfinitePlace.placesOverFinset E) := by
  intro v _ v' _ hne
  simp only [Function.onFun, Finset.disjoint_left]
  intro V hV hV'
  rw [InfinitePlace.mem_placesOverFinset] at hV hV'
  have h1 : V.1.under K = v.1 := by have := hV; exact AbsoluteValue.LiesOver.under_eq V.1 v.1
  have h2 : V.1.under K = v'.1 := by have := hV'; exact AbsoluteValue.LiesOver.under_eq V.1 v'.1
  exact hne (Subtype.ext (h1.symm.trans h2))

open scoped Classical in
/-- The fibres of the finite places of `E` over distinct finite places of `K` are disjoint: a
prime of `𝓞 E` contracts to one prime of `𝓞 K`. -/
theorem pairwiseDisjoint_placesOverFinset_fin (S : Finset (FinitePlace K)) :
    (S : Set (FinitePlace K)).PairwiseDisjoint (FinitePlace.placesOverFinset E) := by
  intro v _ v' _ hne
  simp only [Function.onFun, Finset.disjoint_left]
  intro V hV hV'
  rw [FinitePlace.mem_placesOverFinset] at hV hV'
  have h1 : v.maximalIdeal.asIdeal = V.maximalIdeal.asIdeal.under (𝓞 K) := hV.over
  have h2 : v'.maximalIdeal.asIdeal = V.maximalIdeal.asIdeal.under (𝓞 K) := hV'.over
  exact hne (FinitePlace.maximalIdeal_injective
    (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective (h1.trans h2.symm)))

open scoped Classical in
/-- **The central quantity over a Galois extension** (Bombieri–Gubler, Remark 7.2.3). At a point
of `Kⁱ`, the quantity measured over `E` at every place above the given ones, with the conjugated
systems, is the quantity measured over `K` raised to the degree. -/
theorem approxProd_conjSystem [IsGalois K E] [Nonempty ι]
    (hwI : ∀ v ∈ Sinf, (w' v.1).LiesOver v.1) (hwF : ∀ v ∈ Sfin, (w' v.1).LiesOver v.1)
    (x : ι → K) :
    approxProd (Sinf.biUnion (InfinitePlace.placesOverFinset E))
        (Sfin.biUnion (FinitePlace.placesOverFinset E)) (fun V ↦ V)
        (conjSystem Sinf Sfin w' L) (fun j ↦ algebraMap K E (x j))
      = approxProd Sinf Sfin w' L x ^ Module.finrank K E := by
  set y : ι → E := fun j ↦ algebraMap K E (x j) with hy
  have hyy : (fun j ↦ algebraMap E E (y j)) = y := by funext j; simp
  simp only [approxProd, hyy]
  rw [mul_pow]
  congr 1
  · rw [Finset.prod_biUnion (pairwiseDisjoint_placesOverFinset_inf (E := E) Sinf),
      ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hfac : ∀ V ∈ InfinitePlace.placesOverFinset E v,
        (∏ i, V.1 (conjSystem Sinf Sfin w' L V.1 i y) / ⨆ j, V (y j)) ^ V.mult
          = (∏ i, w' v.1 (L v.1 i y) / ⨆ j, v (x j)) ^ V.mult := by
      intro V hVmem
      rw [InfinitePlace.mem_placesOverFinset] at hVmem
      have hsup : (⨆ j, V (y j)) = ⨆ j, v (x j) := by
        have hfun : (fun j ↦ V (y j)) = fun j ↦ v (x j) := by
          funext j
          have := hVmem
          exact congrFun (congrArg (fun (a : AbsoluteValue K ℝ) ↦ (a : K → ℝ))
            (AbsoluteValue.LiesOver.under_eq V.1 v.1 (K := K))) (x j)
        rw [hfun]
      congr 1
      rw [hsup]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [show V.1 (conjSystem Sinf Sfin w' L V.1 i y) = V (conjSystem Sinf Sfin w' L V.1 i y)
          from rfl, conjSystem_apply_inf hwI hv hVmem i x]
    rw [Finset.prod_congr rfl hfac, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult, pow_mul]
  · rw [Finset.prod_biUnion (pairwiseDisjoint_placesOverFinset_fin (E := E) Sfin),
      ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hfac : ∀ W ∈ FinitePlace.placesOverFinset E v,
        (∏ i, W.1 (conjSystem Sinf Sfin w' L W.1 i y) / ⨆ j, W (y j))
          = (∏ i, w' v.1 (L v.1 i y) / ⨆ j, v (x j)) ^ W.localDegree K := by
      intro W hWmem
      rw [FinitePlace.mem_placesOverFinset] at hWmem
      have := hWmem
      have hsup : (⨆ j, W (y j)) = (⨆ j, v (x j)) ^ W.localDegree K := by
        have hfun : (fun j ↦ W (y j)) = fun j ↦ v (x j) ^ W.localDegree K := by
          funext j
          exact W.apply_algebraMap v (x j)
        rw [hfun, Real.iSup_pow_eq (fun j ↦ apply_nonneg _ _)]
      rw [hsup, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [show W.1 (conjSystem Sinf Sfin w' L W.1 i y) = W (conjSystem Sinf Sfin w' L W.1 i y)
          from rfl, conjSystem_apply_fin hwF hv hWmem i x, div_pow]
    rw [Finset.prod_congr rfl hfac, Finset.prod_pow_eq_pow_sum, FinitePlace.sum_localDegree]

end NumberField

end
end IntervalSource123

-- Upstream file DiophantineApproximation/AffineProd.lean
section IntervalSource124
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# The affine form of the central quantity, and its dictionary with the projective one

**Layer 6.4, first half.** Bombieri–Gubler's Corollary 7.2.5 measures an `S`-integral point `x`
of `Kⁿ⁺¹` by the *undivided* product

```text
affineProd S w L x = (∏_{v | ∞} (∏ᵢ ‖L_{v,i} x‖_v) ^ mult v) * ∏_{v ∈ S} ∏ᵢ ‖L_{v,i} x‖_v,
```

with no denominator `‖x‖_v` — the normalisation that the projective quantity `approxProd` divides
by is carried instead by the hypothesis that the coordinates are `S`-integers, which is what makes
the affine statement the one every application quotes. This file is the dictionary between the
two quantities. Writing

```text
Hs x = (∏_{v | ∞} ‖x‖_v ^ mult v) * ∏_{v ∈ S} ‖x‖_v
```

for the part of the height carried by the infinite places and `S` — at least the height for an
`S`-integral point and exactly the height for an `S`-primitive one, which is Layer 0.3 — the two
quantities differ by that part alone:

```text
affineProd S w L x = approxProd (all v | ∞) S w L x * Hs x ^ (n + 1).
```

So the affine inequality `affineProd ≤ H(x) ^ (-ε)` implies the projective inequality
`approxProd ≤ H(x) ^ (-(n+1) - ε)` for an `S`-integral point, and the two are *equivalent* for an
`S`-primitive one. That is the whole difference between Corollary 7.2.5 and Theorem 7.2.2, and
the exponent `-(n+1) - ε` of the Subspace Theorem is `-ε` plus the `n + 1` copies of the height
that the `n + 1` local denominators contribute.

## Main definitions

* `NumberField.affineProd`: the affine quantity.

## Main results

* `NumberField.affineProd_eq_approxProd_mul`: the factorisation above.
* `NumberField.approxProd_le_of_affineProd_le`: the affine inequality implies the projective one,
  for an `S`-integral point.
* `NumberField.affineProd_le_iff_of_isPrimitive`: for an `S`-primitive point the two inequalities
  are the same statement.
* `NumberField.FinitePlace.mk_injective`: distinct primes give distinct finite places.

## Implementation notes

⚠ **The height enters to the power `#ι`, not `#ι - 1`.** Each local factor of `approxProd`
divides by `‖x‖_v` once for every form, and there are `#ι = n + 1` forms; the exponent of the
Subspace Theorem is therefore `-#ι - ε` against the affine `-ε`, and no dimension count is
involved.

⚠ **`S`-integrality is used only through an inequality.** `mulHeight_le_prod_of_forall_mem_integer`
is all the forward direction needs, and it is one-sided: a tuple of `S`-integers can lose height
at a place of `S` it does not fill. The converse needs `S`-primitivity, where Layer 0.3 turns that
inequality into an equality, and this is the only place where the difference matters.

⚠ **The sets of places are not the same object on the two sides.** The affine statement indexes
its finite places by height-one primes of `𝓞 K`, which is Mathlib's carrier for `S`-integers and
`S`-units; the projective one indexes them by `NumberField.FinitePlace`. The translation is
`FinitePlace.mk`, and it is injective — Mathlib has `FinitePlace.maximalIdeal_injective` for the
other direction of the same equivalence, but not this one.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Corollary 7.2.5 and Theorem 7.2.6.

This is Layer 6.4 of the `DiophantineApproximation` roadmap.
-/



open Height IsDedekindDomain Module

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
variable {ι : Type*} [Fintype ι]

/-- **The affine central quantity of the Subspace Theorem.** For a finite set `S` of finite
places of `K`, carried as height-one primes of `𝓞 K`, an absolute value `w v` of `F` over each
place of `K`, and linear forms `L v i` over `F`, this is `∏_{v ∈ S∞ ∪ S} ∏ᵢ ‖L_{v,i}(x)‖_v` in
Mathlib's normalisation, for a point `x` of `Kⁿ⁺¹`. Unlike `NumberField.approxProd` it has no
local denominators, so it is not invariant under scaling; the hypothesis that the coordinates are
`S`-integers takes their place. -/
noncomputable def affineProd (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (x : ι → K) : ℝ :=
  (∏ v : InfinitePlace K, (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j))) ^ v.mult) *
    ∏ v ∈ S, ∏ i, w (FinitePlace.mk v).1
      (L (FinitePlace.mk v).1 i fun j ↦ algebraMap K F (x j))

omit [NumberField F] in
/-- The affine quantity is a product of nonnegative reals. -/
theorem affineProd_nonneg (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (x : ι → K) :
    0 ≤ affineProd S w L x :=
  mul_nonneg
    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Finset.prod_nonneg fun _ _ ↦ apply_nonneg _ _) _)
    (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ apply_nonneg _ _)

/-- **Distinct primes give distinct finite places.** Mathlib has the injectivity of
`NumberField.FinitePlace.maximalIdeal`, the other direction of the same equivalence. -/
theorem FinitePlace.mk_injective :
    Function.Injective (FinitePlace.mk : HeightOneSpectrum (𝓞 K) → FinitePlace K) :=
  Function.LeftInverse.injective FinitePlace.maximalIdeal_mk

omit [NumberField F] in
open scoped Classical in
/-- **The affine quantity is the projective one times the `S`-part of the height, `#ι` times
over.** The `#ι` local denominators of `approxProd` at a place are the same number `‖x‖_v`, and
their product over the infinite places and `S` is the `S`-part of the height. -/
theorem affineProd_eq_approxProd_mul (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) {x : ι → K} (hx : x ≠ 0) :
    affineProd S w L x = approxProd Finset.univ (S.image FinitePlace.mk) w L x *
      ((∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) *
        ∏ v ∈ S, ⨆ i, FinitePlace.mk v (x i)) ^ Fintype.card ι := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  have hpos : ∀ v : AbsoluteValue K ℝ, 0 < ⨆ i, v (x i) := fun v ↦
    lt_of_lt_of_le (v.pos hi₀) (le_ciSup_of_le (Finite.bddAbove_range _) i₀ le_rfl)
  have hloc : ∀ (d : ℝ) (W : AbsoluteValue F ℝ) (M : ι → Dual F (ι → F)),
      (∏ i, W (M i fun j ↦ algebraMap K F (x j)) / d)
        = (∏ i, W (M i fun j ↦ algebraMap K F (x j))) / d ^ Fintype.card ι := fun d W M ↦ by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  have himg : ∀ f : FinitePlace K → ℝ,
      ∏ v ∈ S.image FinitePlace.mk, f v = ∏ v ∈ S, f (FinitePlace.mk v) :=
    fun f ↦ Finset.prod_image fun a _ b _ h ↦ FinitePlace.mk_injective h
  have hApos : (0 : ℝ) < ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult :=
    Finset.prod_pos fun v _ ↦ pow_pos (hpos v.1) _
  have hBpos : (0 : ℝ) < ∏ v ∈ S, ⨆ i, FinitePlace.mk v (x i) :=
    Finset.prod_pos fun v _ ↦ hpos (FinitePlace.mk v).1
  have hinf : (∏ v : InfinitePlace K,
        (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j)) ^ v.mult)
      = (∏ v : InfinitePlace K, (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j))) ^ v.mult)
        / (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) ^ Fintype.card ι := by
    simp only [hloc, div_pow]
    rw [Finset.prod_div_distrib, ← Finset.prod_pow]
    congr 1
    exact Finset.prod_congr rfl fun v _ ↦ by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hfin : (∏ v ∈ S, ∏ i, w (FinitePlace.mk v).1
        (L (FinitePlace.mk v).1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, FinitePlace.mk v (x j))
      = (∏ v ∈ S, ∏ i, w (FinitePlace.mk v).1
          (L (FinitePlace.mk v).1 i fun j ↦ algebraMap K F (x j)))
        / (∏ v ∈ S, ⨆ i, FinitePlace.mk v (x i)) ^ Fintype.card ι := by
    simp only [hloc]
    rw [Finset.prod_div_distrib, ← Finset.prod_pow]
  rw [approxProd, himg, hinf, hfin, affineProd, div_mul_div_comm, mul_pow, div_mul_cancel₀]
  exact (mul_pos (pow_pos hApos _) (pow_pos hBpos _)).ne'

omit [NumberField F] in
omit [NumberField F] in
open scoped Classical in
/-- **The affine inequality implies the projective one, at an `S`-integral point.** This is the
forward half of the equivalence between Bombieri–Gubler's Corollary 7.2.5 and their Theorem 7.2.2,
and it uses `S`-integrality only through the inequality `H(x) ≤ Hs x` of Layer 0.3. -/
theorem approxProd_le_of_affineProd_le (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) {x : ι → K} (hx : x ≠ 0)
    (hxS : ∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) {ε : ℝ}
    (h : affineProd S w L x ≤ mulHeight x ^ (-ε)) :
    approxProd Finset.univ (S.image FinitePlace.mk) w L x
      ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) := by
  have hH0 : (0 : ℝ) < mulHeight x := lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight x)
  have hnn : 0 ≤ approxProd Finset.univ (S.image FinitePlace.mk) w L x :=
    approxProd_nonneg _ _ _ _ _
  have hstep : approxProd Finset.univ (S.image FinitePlace.mk) w L x * mulHeight x ^ Fintype.card ι
      ≤ mulHeight x ^ (-ε) := by
    refine le_trans ?_ (le_trans (le_of_eq (affineProd_eq_approxProd_mul S w L hx).symm) h)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hH0.le (mulHeight_le_prod_of_forall_mem_integer S hx hxS) _) hnn
  rwa [show -(Fintype.card ι : ℝ) - ε = -ε - (Fintype.card ι : ℝ) by ring, Real.rpow_sub hH0,
    Real.rpow_natCast, le_div_iff₀ (pow_pos hH0 _)]

omit [NumberField F] in
omit [NumberField F] in
open scoped Classical in
/-- **At an `S`-primitive point the affine and the projective inequality are the same statement.**
This is the converse half: Layer 0.3 makes the `S`-part of the height *equal* to the height there,
so nothing is lost in either direction, and Bombieri–Gubler's Corollary 7.2.5 is no weaker than
their Theorem 7.2.2. -/
theorem affineProd_le_iff_of_isPrimitive (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) {x : ι → K}
    (hprim : (S : Set (HeightOneSpectrum (𝓞 K))).IsPrimitive x) {ε : ℝ} :
    affineProd S w L x ≤ mulHeight x ^ (-ε) ↔
      approxProd Finset.univ (S.image FinitePlace.mk) w L x
        ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) := by
  have hH0 : (0 : ℝ) < mulHeight x := lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight x)
  have heq : affineProd S w L x
      = approxProd Finset.univ (S.image FinitePlace.mk) w L x * mulHeight x ^ Fintype.card ι := by
    rw [affineProd_eq_approxProd_mul S w L hprim.ne_zero,
      ← mulHeight_eq_prod_of_isPrimitive S hprim]
  rw [heq, show -(Fintype.card ι : ℝ) - ε = -ε - (Fintype.card ι : ℝ) by ring, Real.rpow_sub hH0,
    Real.rpow_natCast, le_div_iff₀ (pow_pos hH0 _)]

end NumberField

end
end IntervalSource124

-- Upstream file DiophantineApproximation/SubspaceAlgebraic.lean
section IntervalSource125
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.





/-!
# The Subspace Theorem, with algebraic coefficients

For number fields `K ⊆ F`, finite sets `Sinf` of infinite and `Sfin` of finite places of `K`,
an absolute value `w v` of `F` over each of them, forms `L v i : Module.Dual F (Fⁱ)` linearly
independent over `F`, and `ε > 0`, the points `x ≠ 0` of **`Kⁱ`** with

```text
approxProd Sinf Sfin w L x ≤ H(x) ^ (-#ι - ε)
```

lie in finitely many proper linear subspaces of `Kⁱ`. This is Bombieri–Gubler's Theorem 7.2.2
with Remark 7.2.3 — Schmidt's Subspace Theorem in the form its consumers apply, since the
coefficients of the forms are algebraic numbers and not elements of the field the solutions live
in.

The route is the book's. Pass to the Galois closure `E` of `F / K`; extend each `w v` to `E`; at
**every** place of `E` above `v` put the conjugate, under the automorphism that moves the chosen
absolute value to that place, of the system at `v`. A point of `Kⁱ` is fixed by every such
automorphism, so it sees the same local factor at every place above `v`, and the local degrees
above `v` sum to `[E : K]`; the same degree relates the height over `E` to the height over `K`.
So the inequality over `E` is the inequality over `K` raised to `[E : K]`, Layer 6.2 applies over
`E`, and the subspaces of `Eⁱ` it returns are intersected back with `Kⁱ`, where they stay proper.

## Main results

* `NumberField.exists_finset_submodule_of_approxProd_le_of_isGalois`: the theorem for `F / K`
  Galois, which is where all the work is.
* `NumberField.exists_finset_submodule_of_approxProd_le_extension`: **the milestone**, for any
  finite extension.
* `NumberField.exists_finset_submodule_setOf_approxProd_le_extension_subset`: the same read as an
  inclusion of the solution set in a finite union of proper subspaces.

## Implementation notes

⚠ **The conjugation is a ring homomorphism applied to the coefficients, and so is the base
change.** A form on `Fⁱ` is its vector of coefficients, so `Module.Dual.compRingHom` carries it
along any `f : F →+* E`; the base change is `f = algebraMap F E` and the conjugation is
`f = σ`, and a conjugated base change is the single homomorphism `σ ∘ algebraMap F E`
(`FormBaseChange.lean`). Nothing here needs a semilinear map or a tensor product.

⚠ **Intersecting a subspace of `Eⁱ` with `Kⁱ` is a `comap`, and properness is the standard
basis.** `W ∩ Kⁱ` is `(W.restrictScalars K).comap φ` for the `K`-linear `φ : Kⁱ → Eⁱ`; if that is
everything then `W` contains every `Pi.single j 1`, which span `Eⁱ` over `E`, so `W = ⊤`. The
degree of `E / K` plays no part in this step.

⚠ **The extension of `w v` to the Galois closure exists but is not canonical, and need not be.**
Layer 0.1's `NumberField.exists_liesOver_of_liesOver` supplies one; which one is chosen changes
the systems of forms at every place above `v` but not the value of any local factor at a point of
`Kⁱ`, which is why the identity of `ExtensionApproxProd.lean` is an identity.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Theorem 7.2.2 and Remark 7.2.3.

W. M. Schmidt, "Norm form equations", *Annals of Mathematics* **96** (1972), 526–551.

H. P. Schlickewei, "The `𝔭`-adic Thue–Siegel–Roth–Schmidt theorem", *Archiv der Mathematik* **29**
(1977), 267–270.

This is Layer 6.3 of the `DiophantineApproximation` roadmap.
-/



open Finset Height Module NumberField

namespace NumberField

variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
variable {ι : Type*} [Fintype ι]

section Galois

open scoped Classical in
/-- **The Subspace Theorem over a Galois extension** (Bombieri–Gubler, Theorem 7.2.2 with
Remark 7.2.3). For `E / K` Galois and forms with coefficients in `E`, the solutions in `Kⁱ` lie in
finitely many proper subspaces of `Kⁱ`. This is where the work is: the conjugated systems of
`ExtensionApproxProd.lean` turn the inequality over `K` into the inequality over `E` raised to the
degree, Layer 6.2 applies over `E`, and its subspaces are intersected back with `Kⁱ`. -/
theorem exists_finset_submodule_of_approxProd_le_of_isGalois [Nontrivial ι] [IsGalois K E]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w' : AbsoluteValue K ℝ → AbsoluteValue E ℝ)
    (hwI : ∀ v ∈ Sinf, (w' v.1).LiesOver v.1) (hwF : ∀ v ∈ Sfin, (w' v.1).LiesOver v.1)
    (L : AbsoluteValue K ℝ → ι → Dual E (ι → E))
    (hLI : ∀ v ∈ Sinf, LinearIndependent E (L v.1))
    (hLF : ∀ v ∈ Sfin, LinearIndependent E (L v.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 →
        approxProd Sinf Sfin w' L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W := by
  classical
  have hne : Nonempty ι := ⟨Classical.arbitrary ι⟩
  obtain ⟨T', hT', hcov⟩ := exists_finset_submodule_of_approxProd_le
    (K := E) (ι := ι) (Sinf.biUnion (InfinitePlace.placesOverFinset E))
    (Sfin.biUnion (FinitePlace.placesOverFinset E)) (conjSystem Sinf Sfin w' L)
    (fun V hV ↦ by
      obtain ⟨v, hv, hVv⟩ := Finset.mem_biUnion.1 hV
      exact linearIndependent_conjSystem_inf hwI hLI hv (InfinitePlace.mem_placesOverFinset.1 hVv))
    (fun V hV ↦ by
      obtain ⟨v, hv, hVv⟩ := Finset.mem_biUnion.1 hV
      exact linearIndependent_conjSystem_fin hwF hLF hv (FinitePlace.mem_placesOverFinset.1 hVv))
    hε
  set φ : (ι → K) →ₗ[K] (ι → E) :=
    LinearMap.pi fun j ↦ (Algebra.linearMap K E).comp (LinearMap.proj j) with hφ
  refine ⟨T'.image fun W ↦ (W.restrictScalars K).comap φ, ?_, ?_⟩
  · intro W hW
    obtain ⟨W', hW'T, rfl⟩ := Finset.mem_image.1 hW
    intro h
    refine hT' W' hW'T (top_le_iff.1 ?_)
    have hsingle : ∀ j : ι, (Pi.single j (1 : E)) ∈ W' := by
      intro j
      have hx : (Pi.single j (1 : K)) ∈ (W'.restrictScalars K).comap φ := by rw [h]; trivial
      have hval : φ (Pi.single j (1 : K)) = Pi.single j (1 : E) := by
        funext k
        by_cases hk : k = j
        · subst hk; simp [hφ]
        · simp [hφ, Pi.single_eq_of_ne hk]
      rw [Submodule.mem_comap, Submodule.restrictScalars_mem, hval] at hx
      exact hx
    rw [← (Pi.basisFun E ι).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simpa [Pi.basisFun_apply] using hsingle j
  · intro x hx hbound
    have hyne : (fun j ↦ algebraMap K E (x j)) ≠ 0 := by
      intro h
      refine hx (funext fun j ↦ ?_)
      have := congrFun h j
      exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K E)).1 this
    have hH : (1 : ℝ) ≤ mulHeight x := Height.one_le_mulHeight x
    have hnn : 0 ≤ approxProd Sinf Sfin w' L x := approxProd_nonneg _ _ _ _ _
    have hle : approxProd (Sinf.biUnion (InfinitePlace.placesOverFinset E))
        (Sfin.biUnion (FinitePlace.placesOverFinset E)) (fun V ↦ V)
        (conjSystem Sinf Sfin w' L) (fun j ↦ algebraMap K E (x j))
        ≤ mulHeight (fun j ↦ algebraMap K E (x j)) ^ (-(Fintype.card ι : ℝ) - ε) := by
      rw [approxProd_conjSystem hwI hwF x,
        show mulHeight (fun j ↦ algebraMap K E (x j)) = mulHeight x ^ finrank K E from
          (NumberField.mulHeight_pow_finrank (L := E) x).symm,
        ← Real.rpow_natCast (mulHeight x) (finrank K E), ← Real.rpow_mul (by linarith),
        mul_comm, Real.rpow_mul (by linarith), Real.rpow_natCast]
      exact pow_le_pow_left₀ hnn hbound _
    obtain ⟨W', hW'T, hmem⟩ := hcov _ hyne hle
    exact ⟨(W'.restrictScalars K).comap φ, Finset.mem_image.2 ⟨W', hW'T, rfl⟩, hmem⟩

end Galois

section Extension

variable {F : Type*} [Field F] [NumberField F] [Algebra K F]

open scoped Classical in
/-- **The Subspace Theorem with algebraic coefficients** (Schmidt 1972; Schlickewei 1977;
Bombieri–Gubler, Theorem 7.2.2 with Remark 7.2.3) — **the form consumers apply**. For any finite
extension `F / K`, an absolute value of `F` over each place of `Sinf` and `Sfin`, forms with
coefficients in `F` independent over `F`, and `ε > 0`, the points `x ≠ 0` of `Kⁱ` with
`approxProd Sinf Sfin w L x ≤ H(x) ^ (-#ι - ε)` lie in finitely many proper subspaces of `Kⁱ`.

Both forms in print are instances: `F = K` is Layer 6.2, and `K = ℚ` is Schmidt's theorem for
linear forms with algebraic coefficients in rational points. -/
theorem exists_finset_submodule_of_approxProd_le_extension [Nontrivial ι]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwI : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwF : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F))
    (hLI : ∀ v ∈ Sinf, LinearIndependent F (L v.1))
    (hLF : ∀ v ∈ Sfin, LinearIndependent F (L v.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 →
        approxProd Sinf Sfin w L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W := by
  classical
  set E := IntermediateField.normalClosure K F (AlgebraicClosure F) with hE
  have hfd : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ K E
  have hnf : NumberField E := ⟨⟩
  have hext : ∀ u : AbsoluteValue K ℝ, ∃ W : AbsoluteValue E ℝ,
      ((∃ v ∈ Sinf, u = v.1) ∨ (∃ v ∈ Sfin, u = v.1)) →
        W.LiesOver u ∧ ∀ z : F, W (algebraMap F E z) = w u z := by
    intro u
    by_cases h : (∃ v ∈ Sinf, u = v.1) ∨ (∃ v ∈ Sfin, u = v.1)
    · have hplace : IsInfinitePlace u ∨ IsFinitePlace u := by
        rcases h with ⟨v, -, rfl⟩ | ⟨v, -, rfl⟩
        · exact Or.inl v.isInfinitePlace
        · exact Or.inr v.isFinitePlace
      have hlo : (w u).LiesOver u := by
        rcases h with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
        · exact hwI v hv
        · exact hwF v hv
      obtain ⟨W, hW⟩ := exists_liesOver_of_liesOver (F' := E) u hplace (w u)
      have hWF : ∀ z : F, W (algebraMap F E z) = w u z := fun z ↦
        congrFun (congrArg (fun (a : AbsoluteValue F ℝ) ↦ (a : F → ℝ))
          (AbsoluteValue.LiesOver.under_eq W (w u) (K := F))) z
      have hwK : ∀ y : K, w u (algebraMap K F y) = u y := fun y ↦
        congrFun (congrArg (fun (a : AbsoluteValue K ℝ) ↦ (a : K → ℝ))
          (AbsoluteValue.LiesOver.under_eq (w u) u (K := K))) y
      refine ⟨W, fun _ ↦ ⟨⟨AbsoluteValue.ext fun y ↦ ?_⟩, hWF⟩⟩
      change W (algebraMap K E y) = u y
      rw [IsScalarTower.algebraMap_apply K F E y, hWF, hwK]
    · exact ⟨(Classical.arbitrary (InfinitePlace E)).1, fun h' ↦ absurd h' h⟩
  choose w' hw using hext
  set L' : AbsoluteValue K ℝ → ι → Dual E (ι → E) :=
    fun u i ↦ (L u i).compRingHom (algebraMap F E) with hL'
  have hval : ∀ u : AbsoluteValue K ℝ, ((∃ v ∈ Sinf, u = v.1) ∨ (∃ v ∈ Sfin, u = v.1)) →
      ∀ (i : ι) (x : ι → K), w' u (L' u i fun j ↦ algebraMap K E (x j))
        = w u (L u i fun j ↦ algebraMap K F (x j)) := by
    intro u hu i x
    have hcomp : (fun j ↦ algebraMap K E (x j))
        = fun j ↦ algebraMap F E (algebraMap K F (x j)) := by
      funext j
      rw [IsScalarTower.algebraMap_apply K F E]
    have hstep : L' u i (fun j ↦ algebraMap K E (x j))
        = algebraMap F E (L u i fun j ↦ algebraMap K F (x j)) := by
      rw [hL', hcomp]
      exact Module.Dual.compRingHom_comp (L u i) (algebraMap F E) _
    rw [hstep, (hw u hu).2]
  have hEq : ∀ x : ι → K, approxProd Sinf Sfin w' L' x = approxProd Sinf Sfin w L x := by
    intro x
    simp only [approxProd]
    congr 1
    · exact Finset.prod_congr rfl fun v hv ↦ by
        congr 1
        exact Finset.prod_congr rfl fun i _ ↦ by rw [hval v.1 (Or.inl ⟨v, hv, rfl⟩) i x]
    · exact Finset.prod_congr rfl fun v hv ↦
        Finset.prod_congr rfl fun i _ ↦ by rw [hval v.1 (Or.inr ⟨v, hv, rfl⟩) i x]
  obtain ⟨T, hT, hcov⟩ := exists_finset_submodule_of_approxProd_le_of_isGalois (E := E)
    Sinf Sfin w' (fun v hv ↦ (hw v.1 (Or.inl ⟨v, hv, rfl⟩)).1)
    (fun v hv ↦ (hw v.1 (Or.inr ⟨v, hv, rfl⟩)).1) L'
    (fun v hv ↦ Module.Dual.linearIndependent_compRingHom (hLI v hv) _)
    (fun v hv ↦ Module.Dual.linearIndependent_compRingHom (hLF v hv) _) hε
  exact ⟨T, hT, fun x hx hb ↦ hcov x hx (by rw [hEq x]; exact hb)⟩


/-- **The Subspace Theorem with algebraic coefficients, read as an inclusion**: the solution set
is contained in a finite union of proper subspaces. -/
theorem exists_finset_submodule_setOf_approxProd_le_extension_subset [Nontrivial ι]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwI : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwF : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F))
    (hLI : ∀ v ∈ Sinf, LinearIndependent F (L v.1))
    (hLF : ∀ v ∈ Sfin, LinearIndependent F (L v.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      {x : ι → K | x ≠ 0 ∧ approxProd Sinf Sfin w L x ≤
          mulHeight x ^ (-(Fintype.card ι : ℝ) - ε)} ⊆ ⋃ W ∈ T, (W : Set (ι → K)) := by
  classical
  obtain ⟨T, hT, hx⟩ := exists_finset_submodule_of_approxProd_le_extension Sinf Sfin w hwI hwF
    L hLI hLF hε
  refine ⟨T, hT, fun x hxmem ↦ ?_⟩
  obtain ⟨W, hWT, hxW⟩ := hx x hxmem.1 hxmem.2
  exact Set.mem_biUnion hWT hxW

end Extension

section Examples

/-! ### Acceptance criteria -/

/-- **Layer 6.2 is the case `F = K` of the milestone**, with the identity as the family of
absolute values: every absolute value of `K` lies over itself. The two statements in print are
instances of this one, and this is the first of them. -/
example [Nontrivial ι] (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (hLI : ∀ v ∈ Sinf, LinearIndependent K (L v.1))
    (hLF : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 →
        approxProd Sinf Sfin (fun v ↦ v) L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W :=
  exists_finset_submodule_of_approxProd_le_extension (F := K) Sinf Sfin (fun v ↦ v)
    (fun _ _ ↦ ⟨AbsoluteValue.ext fun _ ↦ rfl⟩) (fun _ _ ↦ ⟨AbsoluteValue.ext fun _ ↦ rfl⟩)
    L hLI hLF hε

end Examples

end NumberField

end
end IntervalSource125
