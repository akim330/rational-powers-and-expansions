import Proofs.NumberTheory.EFElimination
import Proofs.NumberTheory.EFIntersection
import Proofs.NumberTheory.EFResultants
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Proofs.NumberTheory.EFPolynomials
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
Adapted for Lean 4.36 from rwst/Subspace-Theorems at commit
30cdebcd87e4d990b3f08e1b3828b3bda7883c06. See Subspace-LICENSE.txt.
The original copyright and authorship are recorded at each source
boundary. The port reuses the local qualitative development, groups
imports and encloses the source files in individual Lean sections.
-/

-- Upstream file STForMathlib/Analysis/Polynomial/ResultantMahler.lean
section IntervalSource95
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/







-- Used only inside proofs.


/-!
# Mahler measures of resultant forms

Rémond's Theorem 2.2 (LNM 1752, Ch. 7) at an archimedean place, in two-factor form: after the
remodeling `α : u_m ↦ √C(δ, m) u_m` of the coefficients, the product specialization
`U₀ ↦ V W` of Prop. 3.5 does not change the Mahler measure of a resultant form.

The proof averages over the forms `U_l`, `l ∈ κ` (Lemma 2.1 (1)). After specializing them,
the resultant form is `c ∏_j U(x_j)` (Prop. 2.16), and `M(α U(x)) = ∏_i ‖x^{(i)}‖^{δ_i}` by the
block multinomial theorem, which is multiplicative in `δ`.

## Main definitions

* `MvPolynomial.scaleVars w`: `X_t ↦ w_t X_t`.
* `MvPolynomial.remodelWeight`: `√C(δ, m)` on the variable `u_m`.
-/



open MeasureTheory Real

namespace MvPolynomial

section Scale

variable {τ : Type*}

/-- Scaling the variables: `X_t ↦ w_t X_t`. -/
noncomputable def scaleVars (w : τ → ℂ) : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial τ ℂ :=
  aeval fun t ↦ C (w t) * X t

theorem eval_scaleVars (w z : τ → ℂ) (P : MvPolynomial τ ℂ) :
    eval z (scaleVars w P) = eval (fun t ↦ w t * z t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [scaleVars]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [scaleVars, hp] at *

end Scale

theorem scaleVars_monomial {τ : Type*} (w : τ → ℂ) (m : τ →₀ ℕ) (c : ℂ) :
    scaleVars w (monomial m c) = monomial m ((m.prod fun t k ↦ w t ^ k) * c) := by
  refine MvPolynomial.funext fun z ↦ ?_
  rw [eval_scaleVars, eval_monomial, eval_monomial]
  simp_rw [mul_pow]
  rw [Finsupp.prod_mul]
  ring

theorem coeff_scaleVars {τ : Type*} (w : τ → ℂ) (P : MvPolynomial τ ℂ) (m : τ →₀ ℕ) :
    (scaleVars w P).coeff m = (m.prod fun t k ↦ w t ^ k) * P.coeff m := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  simp_rw [scaleVars_monomial, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single m (fun n _ hn ↦ by simp [hn]) fun hm ↦ by
    simp [notMem_support_iff.1 hm]]
  simp

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι}

/-- The remodeling weight `√C(d_l, m)` of the variable `u^{(l)}_m`. -/
noncomputable def remodelWeight {κ : Type*} {d : κ → ι → ℕ} (v : GenericVar b d) : ℂ :=
  (√(blockMultinomial b (v.2 : σ →₀ ℕ) : ℝ) : ℂ)

/-- `‖x^{(i)}‖²`, the squared norm of the block `i` of `x`. -/
noncomputable def blockNormSq (b : σ → ι) (x : σ → ℂ) (i : ι) : ℝ :=
  ∑ s ∈ ({s | b s = i} : Finset σ), ‖x s‖ ^ 2

omit [Fintype ι] in
theorem blockNormSq_pos {x : σ → ℂ} {i : ι} (h : ∃ s, b s = i ∧ x s ≠ 0) :
    0 < blockNormSq b x i := by
  obtain ⟨s, hs, hx⟩ := h
  exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun s ↦ ‖x s‖ ^ 2)
    (fun _ _ ↦ by positivity) (by simpa using hs))

theorem scaleVars_pointForm (e : ι → ℕ) (x : σ → ℂ) :
    scaleVars remodelWeight (pointForm b e x) =
      ∑ v : GenericVar b (fun _ : Unit ↦ e),
        C (remodelWeight v * ∏ s, x s ^ (v.2 : σ →₀ ℕ) s) * X v := by
  rw [pointForm_eq, map_sum, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  simp only [Finset.univ_unique, Finset.sum_singleton, scaleVars, map_mul, aeval_C, aeval_X,
    algebraMap_eq]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [PUnit.default_eq_unit]
  ring

theorem sum_norm_sq_remodelWeight (e : ι → ℕ) (x : σ → ℂ) :
    ∑ v : GenericVar b (fun _ : Unit ↦ e),
      ‖remodelWeight v * ∏ s, x s ^ (v.2 : σ →₀ ℕ) s‖ ^ 2 = ∏ i, blockNormSq b x i ^ e i := by
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  simp_rw [blockNormSq]
  rw [← sum_blockMultinomial_mul_prod_pow b e fun s ↦ ‖x s‖ ^ 2,
    ← Finset.sum_coe_sort (blockMonomials b e)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [norm_mul, mul_pow, remodelWeight, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _),
    sq_sqrt (Nat.cast_nonneg _), norm_prod, ← Finset.prod_pow]
  simp only [norm_pow, ← pow_mul, mul_comm (2 : ℕ)]

theorem remodelWeight_mul_ne_zero (e : ι → ℕ) {x : σ → ℂ} (hx : ∀ i, ∃ s, b s = i ∧ x s ≠ 0) :
    (fun v : GenericVar b (fun _ : Unit ↦ e) ↦ remodelWeight v * ∏ s, x s ^ (v.2 : σ →₀ ℕ) s)
      ≠ 0 := by
  intro h0
  have hpos : 0 < ∏ i, blockNormSq b x i ^ e i :=
    Finset.prod_pos fun i _ ↦ pow_pos (blockNormSq_pos (hx i)) _
  rw [← sum_norm_sq_remodelWeight] at hpos
  have h0' : ∀ v : GenericVar b (fun _ : Unit ↦ e),
      remodelWeight v * ∏ s, x s ^ (v.2 : σ →₀ ℕ) s = 0 := fun v ↦ congrFun h0 v
  simp only [h0', norm_zero] at hpos
  simp at hpos

/-- **The Mahler measure of a remodeled point form**:
`M(α U(x)) = ∏_i ‖x^{(i)}‖^{e_i}` (block multinomial theorem). -/
theorem gaussLogMahler_scaleVars_pointForm (e : ι → ℕ) {x : σ → ℂ}
    (hx : ∀ i, ∃ s, b s = i ∧ x s ≠ 0) :
    gaussLogMahler (scaleVars remodelWeight (pointForm b e x)) =
      log √(∏ i, blockNormSq b x i ^ e i) := by
  rw [scaleVars_pointForm, gaussLogMahler_linear (remodelWeight_mul_ne_zero e hx),
    sum_norm_sq_remodelWeight]

theorem remodelWeight_ne_zero {κ : Type*} {d : κ → ι → ℕ} (v : GenericVar b d) :
    remodelWeight v ≠ 0 := by
  rw [remodelWeight, Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
  exact_mod_cast blockMultinomial_pos b _

theorem one_le_norm_remodelWeight {κ : Type*} {d : κ → ι → ℕ} (v : GenericVar b d) :
    1 ≤ ‖remodelWeight v‖ := by
  rw [remodelWeight, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.one_le_sqrt]
  exact_mod_cast blockMultinomial_pos b _

omit [Fintype σ] [Fintype ι] [DecidableEq ι] in
theorem scaleVars_ne_zero {τ : Type*} {w : τ → ℂ} (hw : ∀ t, w t ≠ 0) {P : MvPolynomial τ ℂ}
    (hP : P ≠ 0) : scaleVars w P ≠ 0 := by
  refine fun h ↦ hP (MvPolynomial.funext fun z ↦ ?_)
  have := congrArg (eval fun t ↦ (w t)⁻¹ * z t) h
  rw [eval_scaleVars] at this
  simpa [mul_inv_cancel_left₀ (hw _)] using this

theorem scaleVars_pointForm_ne_zero (e : ι → ℕ) {x : σ → ℂ}
    (hx : ∀ i, ∃ s, b s = i ∧ x s ≠ 0) : scaleVars remodelWeight (pointForm b e x) ≠ 0 := by
  rw [scaleVars_pointForm]
  exact linear_ne_zero (remodelWeight_mul_ne_zero e hx)

section Product

variable {K : Type*} [Field K] (φ : K →+* ℂ) {κ : Type*} {e e' : ι → ℕ} {d' : κ → ι → ℕ}

theorem log_sqrt_prod_add {x : σ → ℂ} (hx : ∀ i, ∃ s, b s = i ∧ x s ≠ 0) :
    log √(∏ i, blockNormSq b x i ^ (e + e') i) =
      log √(∏ i, blockNormSq b x i ^ e i) + log √(∏ i, blockNormSq b x i ^ e' i) := by
  have h : ∀ f : ι → ℕ, 0 < ∏ i, blockNormSq b x i ^ f i := fun f ↦
    Finset.prod_pos fun i _ ↦ pow_pos (blockNormSq_pos (hx i)) _
  simp_rw [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  rw [sqrt_mul (h e).le, Real.log_mul (sqrt_pos.2 (h e)).ne' (sqrt_pos.2 (h e')).ne']

/-- **Rémond's Theorem 2.2 at an archimedean place**, comparison step: if every specialization
of the forms `U_l` sends `F` to a product of point forms, the product specialization
`U₀ ↦ V W` does not change the remodeled Mahler measure. -/
theorem gaussLogMahler_scaleVars_map_productMap [Fintype κ]
    (F : MvPolynomial (GenericVar b (sumIndex e e' d')) K)
    (hF : ∀ y : GenericVar b d' → ℂ,
      specEval (d := sumIndex e e' d') b φ y F ∈ pointSubmonoid b ℂ (e + e')) :
    gaussLogMahler (scaleVars remodelWeight (map φ (productMap b K e e' d' F))) =
      gaussLogMahler (scaleVars remodelWeight (map φ F)) := by
  rw [gaussLogMahler_eq_integral_split (splitPair e e' d'),
    gaussLogMahler_eq_integral_split (splitSum e e' d')]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  set y' : GenericVar b d' → ℂ := fun v ↦ remodelWeight v * (gaussScale * y v) with hy'
  obtain ⟨c, Z, hZ, hG⟩ := hF y'
  obtain ⟨G, hGdef⟩ : ∃ G : MvPolynomial (GenericVar b fun _ : Unit ↦ e + e') ℂ,
      G = specEval (d := sumIndex e e' d') b φ y' F := ⟨_, rfl⟩
  have hG' : G = C c * (Z.map (pointForm b (e + e'))).prod := hGdef.trans hG
  set H : MvPolynomial (GenericVar b (fun _ : Unit ↦ e) ⊕ GenericVar b (fun _ : Unit ↦ e')) ℂ :=
    C c * (Z.map fun x ↦ rename Sum.inl (scaleVars remodelWeight (pointForm b e x)) *
      rename Sum.inr (scaleVars remodelWeight (pointForm b e' x))).prod with hH
  have hA : ∀ u, eval (gaussScale • (Sum.elim u y ∘ splitSum e e' d'))
      (scaleVars remodelWeight (map φ F)) = eval (gaussScale • u) (scaleVars remodelWeight G) := by
    intro u
    rw [eval_scaleVars, eval_map, eval_scaleVars, hGdef]
    exact (eval_specEval_eq (d := sumIndex e e' d') φ y' _
      (g := fun v ↦ remodelWeight v * (gaussScale • (Sum.elim u y ∘ splitSum e e' d')) v)
      (fun m ↦ rfl) (fun l m ↦ rfl) F).symm
  have hB : ∀ vw, eval (gaussScale • (Sum.elim vw y ∘ splitPair e e' d'))
      (scaleVars remodelWeight (map φ (productMap b K e e' d' F))) =
        eval (gaussScale • vw) H := by
    intro vw
    set gB := fun v ↦ remodelWeight v * (gaussScale • (Sum.elim vw y ∘ splitPair e e' d')) v
    set ψ : GenericVar b (fun _ : Unit ↦ e + e') → ℂ := fun v ↦
      eval₂ φ gB ((genericForm K b (pairIndex e e' d') (some none) *
        genericForm K b (pairIndex e e' d') none).coeff (v.2 : σ →₀ ℕ))
    set g0 : GenericVar b (sumIndex e e' d') → ℂ := fun v ↦
      (splitSum e e' d' v).elim ψ y'
    have hψ : eval₂ φ g0 F = eval ψ G := by
      rw [hGdef]
      exact (eval_specEval_eq (d := sumIndex e e' d') φ y' ψ (g := g0) (fun m ↦ rfl)
        (fun l m ↦ rfl) F).symm
    rw [eval_scaleVars, eval_map, eval₂_productMap_eq φ gB (g' := g0) (fun m ↦ rfl)
      (fun l m ↦ rfl), hψ, hG', hH, map_mul, map_mul, eval_C, eval_C, map_multiset_prod,
      map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun x _ ↦ ?_
    simp only [Function.comp_apply, map_mul, eval_rename, eval_scaleVars, eval_pointForm_eq]
    have h := sum_eval₂_coeff_mul φ gB x
    rw [← Finset.sum_coe_sort (blockMonomials b (e + e'))] at h
    exact h
  simp_rw [hA, hB]
  change gaussLogMahler H = gaussLogMahler (scaleVars remodelWeight G)
  by_cases hc : c = 0
  · simp [hH, hG', hc]
  have hne : ∀ f : ι → ℕ, ∀ x ∈ Z, scaleVars remodelWeight (pointForm b f x) ≠ 0 :=
    fun f x hx ↦ scaleVars_pointForm_ne_zero f (hZ x hx)
  rw [hG', map_mul, show scaleVars remodelWeight (C c) = C c from aeval_C _ _, map_multiset_prod,
    Multiset.map_map, hH, gaussLogMahler_C_mul hc, gaussLogMahler_C_mul hc,
    gaussLogMahler_multiset_prod, gaussLogMahler_multiset_prod, Multiset.map_map,
    Multiset.map_map]
  · congr 2
    refine Multiset.map_congr rfl fun x hx ↦ ?_
    simp only [Function.comp_apply]
    have hx' := hZ x hx
    rw [gaussLogMahler_mul ((rename_injective _ Sum.inl_injective).ne_iff.2 (hne e x hx))
        ((rename_injective _ Sum.inr_injective).ne_iff.2 (hne e' x hx)),
      gaussLogMahler_rename Sum.inl_injective, gaussLogMahler_rename Sum.inr_injective,
      gaussLogMahler_scaleVars_pointForm _ hx', gaussLogMahler_scaleVars_pointForm _ hx',
      gaussLogMahler_scaleVars_pointForm _ hx', log_sqrt_prod_add hx']
  · intro P hP
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hP
    exact hne _ x hx
  · intro P hP
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hP
    exact mul_ne_zero ((rename_injective _ Sum.inl_injective).ne_iff.2 (hne e x hx))
      ((rename_injective _ Sum.inr_injective).ne_iff.2 (hne e' x hx))
  · exact Multiset.prod_ne_zero fun h ↦ by
      obtain ⟨x, hx, h0⟩ := Multiset.mem_map.1 h
      exact hne _ x hx h0
  · refine Multiset.prod_ne_zero fun h ↦ ?_
    obtain ⟨x, hx, h0⟩ := Multiset.mem_map.1 h
    exact mul_ne_zero ((rename_injective _ Sum.inl_injective).ne_iff.2 (hne e x hx))
      ((rename_injective _ Sum.inr_injective).ne_iff.2 (hne e' x hx)) h0

end Product

section Theorem22

theorem scaleVars_map_rename {K : Type*} [Field K] (φ : K →+* ℂ) {τ υ : Type*} {f : τ → υ}
    {w : τ → ℂ} {w' : υ → ℂ} (hw : ∀ t, w' (f t) = w t) (P : MvPolynomial τ K) :
    scaleVars w' (map φ (rename f P)) = rename f (scaleVars w (map φ P)) := by
  refine MvPolynomial.funext fun z ↦ ?_
  rw [eval_scaleVars, eval_map, eval₂_rename, eval_rename, eval_scaleVars, eval_map]
  congr 1
  funext t
  simp [hw]

variable {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι} {K : Type} [Field K]
  {κ : Type} [Fintype κ] {e e' : ι → ℕ} {d' : κ → ι → ℕ}

/-- **Rémond's Theorem 2.2 at an archimedean place, two factors**: if
`ω(res_{(e + e', d')}(I)) = c res_{(e, d')}(I) res_{(e', d')}(I)`, then at every embedding
`φ : K → ℂ`, `log M(α res_{(e + e', d')}(I)) = log |φ c| + log M(α res_{(e, d')}(I)) +
log M(α res_{(e', d')}(I))`. -/
theorem gaussLogMahler_resForm_sumIndex_of_eq (hb : Function.Surjective b)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsWeightedHomogeneous (multiWeight b))
    (hdim : (hilbertPoly b I).totalDegree ≤ Fintype.card κ) {c : K} (hc0 : c ≠ 0)
    (hc : productMap b K e e' d' (resForm b K (sumIndex e e' d') I) =
      C c * (rename (leftVar (b := b) e e' d') (resForm b K (leftIndex e d') I) *
        rename (rightVar (b := b) e e' d') (resForm b K (leftIndex e' d') I)))
    (φ : K →+* ℂ) :
    gaussLogMahler (scaleVars remodelWeight (map φ (resForm b K (sumIndex e e' d') I))) =
      log ‖φ c‖ +
        gaussLogMahler (scaleVars remodelWeight (map φ (resForm b K (leftIndex e d') I))) +
        gaussLogMahler (scaleVars remodelWeight (map φ (resForm b K (leftIndex e' d') I))) := by
  classical
  have hcard : (hilbertPoly b I).totalDegree + 1 ≤ Nat.card (Option κ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option]
    omega
  have hne : ∀ f : Option κ → ι → ℕ, resForm b K f I ≠ 0 := fun f ↦
    resForm_ne_zero hb hI hcard
  have hX : ∀ {τ : Type} [Fintype τ] {w : τ → ℂ}, (∀ t, w t ≠ 0) → ∀ {P : MvPolynomial τ K},
      P ≠ 0 → scaleVars w (map φ P) ≠ 0 := fun hw P hP ↦
    scaleVars_ne_zero hw fun h ↦ hP (map_injective φ φ.injective (by rw [h, map_zero]))
  set F₁ := resForm b K (leftIndex e d') I
  set F₂ := resForm b K (leftIndex e' d') I
  have h₁ : scaleVars remodelWeight (map φ (rename (leftVar (b := b) e e' d') F₁)) =
      rename (leftVar (b := b) e e' d') (scaleVars remodelWeight (map φ F₁)) :=
    scaleVars_map_rename φ (fun _ ↦ rfl) F₁
  have h₂ : scaleVars remodelWeight (map φ (rename (rightVar (b := b) e e' d') F₂)) =
      rename (rightVar (b := b) e e' d') (scaleVars remodelWeight (map φ F₂)) :=
    scaleVars_map_rename φ (fun v ↦ by rcases v with ⟨_ | l, m⟩ <;> rfl) F₂
  have hA₁ := hX remodelWeight_ne_zero (hne (leftIndex e d'))
  have hA₂ := hX remodelWeight_ne_zero (hne (leftIndex e' d'))
  have hR₁ := (rename_injective _ (leftVar_injective (b := b) e e' d')).ne_iff.2 hA₁
  have hR₂ := (rename_injective _ (rightVar_injective (b := b) e e' d')).ne_iff.2 hA₂
  rw [map_zero] at hR₁ hR₂
  refine (gaussLogMahler_scaleVars_map_productMap (e := e) (e' := e') (d' := d') φ _ fun y ↦
      exists_specEval_resForm_eq (d := sumIndex e e' d') hb hI hcard φ y).symm.trans ?_
  rw [hc, map_mul, map_mul, map_mul, map_mul, map_C, show scaleVars remodelWeight (C (φ c)) =
      C (φ c) from aeval_C _ _, h₁, h₂,
    gaussLogMahler_C_mul ((map_ne_zero φ).2 hc0) (mul_ne_zero hR₁ hR₂),
    gaussLogMahler_mul hR₁ hR₂, gaussLogMahler_rename (leftVar_injective e e' d'),
    gaussLogMahler_rename (rightVar_injective e e' d'), add_assoc]

/-- **Rémond's Theorem 2.2 at the archimedean places, two factors**: for `deg H_I ≤ r - 1`
there is `λ ∈ Kˣ` such that at every embedding `φ : K → ℂ`,
`log M(α res_{(e + e', d')}(I)) = log |φ λ| + log M(α res_{(e, d')}(I)) +
log M(α res_{(e', d')}(I))`. -/
theorem exists_gaussLogMahler_resForm_sumIndex (hb : Function.Surjective b)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsWeightedHomogeneous (multiWeight b))
    (hdim : (hilbertPoly b I).totalDegree ≤ Fintype.card κ) :
    ∃ c : K, c ≠ 0 ∧ ∀ φ : K →+* ℂ,
      gaussLogMahler (scaleVars remodelWeight (map φ (resForm b K (sumIndex e e' d') I))) =
        log ‖φ c‖ +
          gaussLogMahler (scaleVars remodelWeight (map φ (resForm b K (leftIndex e d') I))) +
          gaussLogMahler (scaleVars remodelWeight (map φ (resForm b K (leftIndex e' d') I))) := by
  obtain ⟨c, hc0, hc⟩ := exists_productMap_resForm_eq (e := e) (e' := e') (d' := d') hb hI hdim
  exact ⟨c, hc0, gaussLogMahler_resForm_sumIndex_of_eq hb hI hdim hc0 hc⟩

end Theorem22

end MvPolynomial

end
end IntervalSource95

-- Upstream file STForMathlib/RingTheory/MvPolynomial/GaussNorm.lean
section IntervalSource96
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/







-- Used only inside proofs.




/-!
# The Gauss norm of multivariate polynomials

For a nonarchimedean absolute value `v` on a field `K`, the Gauss norm of `P ∈ K[X]` is the
maximum `max_m v(p_m)` of its coefficients (`MvPolynomial.maxNorm`). It is multiplicative
(**Gauss's lemma**, `MvPolynomial.maxNorm_mul`): normalize both factors to have coefficients in
the valuation ring `{v ≤ 1}`, one of them a unit, and reduce modulo its maximal ideal.

## Main definitions

* `AbsoluteValue.valuationSubring`: the valuation ring `{x | v x ≤ 1}` of a nonarchimedean `v`.
* `MvPolynomial.maxNorm`: `max_m v(p_m)`, and `0` for `P = 0`.

## Main results

* `MvPolynomial.maxNorm_mul`: Gauss's lemma.
* `MvPolynomial.maxNorm_C_mul`, `MvPolynomial.maxNorm_rename`, `MvPolynomial.maxNorm_add_le`.
* `MvPolynomial.maxNorm_aeval_le`: the Gauss norm of a substitution.
-/



namespace AbsoluteValue

variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ)

/-- The valuation ring `{x | v x ≤ 1}` of a nonarchimedean absolute value. -/
def valuationSubring (hv : IsNonarchimedean v) : ValuationSubring K where
  carrier := {x | v x ≤ 1}
  mul_mem' {a b} ha hb := by
    change v (a * b) ≤ 1
    rw [map_mul]
    nlinarith [v.nonneg a, v.nonneg b, (show v a ≤ 1 from ha), (show v b ≤ 1 from hb)]
  one_mem' := by
    change v 1 ≤ 1
    simp
  add_mem' {a b} ha hb := (hv a b).trans (max_le ha hb)
  zero_mem' := by
    change v 0 ≤ 1
    simp
  neg_mem' {a} ha := by
    change v (-a) ≤ 1
    rwa [map_neg_eq_map]
  mem_or_inv_mem' x := by
    rcases le_total (v x) 1 with h | h
    · exact Or.inl h
    · right
      change v x⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ h

variable {v}

theorem mem_valuationSubring (hv : IsNonarchimedean v) {x : K} :
    x ∈ v.valuationSubring hv ↔ v x ≤ 1 :=
  Iff.rfl

theorem isUnit_valuationSubring_iff (hv : IsNonarchimedean v) (x : v.valuationSubring hv) :
    IsUnit x ↔ v x = 1 := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun h ↦ ?_⟩
  · have h1 : v u * v ↑u⁻¹ = 1 := by
      rw [← map_mul]
      exact (congrArg (fun y : v.valuationSubring hv ↦ v (y : K)) u.mul_inv).trans (by simp)
    have h2 : v u ≤ 1 := u.1.2
    have h3 : v ↑u⁻¹ ≤ 1 := (↑u⁻¹ : v.valuationSubring hv).2
    rw [← hu]
    nlinarith [v.nonneg (u : K), v.nonneg ((↑u⁻¹ : v.valuationSubring hv) : K)]
  · have hx : (x : K) ≠ 0 := fun h0 ↦ by simp [h0] at h
    refine IsUnit.of_mul_eq_one ⟨(x : K)⁻¹, ?_⟩ (Subtype.ext ?_)
    · change v (x : K)⁻¹ ≤ 1
      rw [map_inv₀, h, inv_one]
    · simp [hx]

end AbsoluteValue

namespace MvPolynomial

section Residue

variable {τ R : Type*} [CommRing R] [IsLocalRing R]

theorem exists_isUnit_coeff_of_map_residue_ne_zero {P : MvPolynomial τ R}
    (h : map (IsLocalRing.residue R) P ≠ 0) : ∃ m, IsUnit (P.coeff m) := by
  by_contra! hc
  refine h (MvPolynomial.ext _ _ fun m ↦ ?_)
  rw [coeff_map]
  simpa [IsLocalRing.residue_eq_zero_iff] using hc m

theorem map_residue_ne_zero_of_isUnit_coeff {P : MvPolynomial τ R} {m : τ →₀ ℕ}
    (h : IsUnit (P.coeff m)) : map (IsLocalRing.residue R) P ≠ 0 := fun h0 ↦ by
  have := congrArg (fun Q ↦ Q.coeff m) h0
  simp only [coeff_map] at this
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 h (by simpa using this)

end Residue

variable {τ K : Type*} [Field K]

theorem exists_map_subtype_eq (O : ValuationSubring K) {F : MvPolynomial τ K}
    (h : ∀ m, F.coeff m ∈ O) : ∃ G : MvPolynomial τ O, map O.subtype G = F := by
  obtain ⟨G, hG⟩ := mem_range_map_iff_coeffs_subset (f := O.subtype).2 fun a ha ↦ by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 ha
    exact ⟨⟨_, h m⟩, rfl⟩
  exact ⟨G, hG⟩

/-- Gauss's lemma over a valuation ring: a product of polynomials with a unit coefficient has a
unit coefficient. -/
theorem exists_isUnit_coeff_mul {O : ValuationSubring K} {G H : MvPolynomial τ O}
    (hG : ∃ m, IsUnit (G.coeff m)) (hH : ∃ m, IsUnit (H.coeff m)) :
    ∃ m, IsUnit ((G * H).coeff m) := by
  obtain ⟨m, hm⟩ := hG
  obtain ⟨m', hm'⟩ := hH
  refine exists_isUnit_coeff_of_map_residue_ne_zero ?_
  rw [map_mul]
  exact mul_ne_zero (map_residue_ne_zero_of_isUnit_coeff hm)
    (map_residue_ne_zero_of_isUnit_coeff hm')

variable (v : AbsoluteValue K ℝ)

/-- The **Gauss norm** `max_m v(p_m)` (meaningful for nonarchimedean `v`), and `0` for `P = 0`. -/
noncomputable def maxNorm (P : MvPolynomial τ K) : ℝ :=
  ⨆ m : P.support, v (P.coeff m)

variable {v}

theorem maxNorm_nonneg (P : MvPolynomial τ K) : 0 ≤ maxNorm v P :=
  Real.iSup_nonneg fun _ ↦ v.nonneg _

@[simp]
theorem maxNorm_zero : maxNorm v (0 : MvPolynomial τ K) = 0 := by
  simp [maxNorm]

theorem le_maxNorm (P : MvPolynomial τ K) (m : τ →₀ ℕ) : v (P.coeff m) ≤ maxNorm v P := by
  by_cases hm : m ∈ P.support
  · exact le_ciSup (f := fun m : P.support ↦ v (P.coeff m)) (Set.finite_range _).bddAbove ⟨m, hm⟩
  · rw [notMem_support_iff.1 hm, map_zero]
    exact maxNorm_nonneg P

theorem maxNorm_le {P : MvPolynomial τ K} {a : ℝ} (ha : 0 ≤ a) (h : ∀ m, v (P.coeff m) ≤ a) :
    maxNorm v P ≤ a :=
  Real.iSup_le (fun m ↦ h m) ha

theorem exists_maxNorm_eq {P : MvPolynomial τ K} (hP : P ≠ 0) :
    ∃ m, P.coeff m ≠ 0 ∧ v (P.coeff m) = maxNorm v P := by
  obtain ⟨m, hm, hmax⟩ := P.support.exists_max_image (fun m ↦ v (P.coeff m))
    (support_nonempty.2 hP)
  exact ⟨m, mem_support_iff.1 hm, le_antisymm (le_maxNorm P m)
    (maxNorm_le (v.nonneg _) fun m' ↦ by
      by_cases hm' : m' ∈ P.support
      · exact hmax m' hm'
      · rw [notMem_support_iff.1 hm', map_zero]
        exact v.nonneg _)⟩

theorem maxNorm_pos {P : MvPolynomial τ K} (hP : P ≠ 0) : 0 < maxNorm v P := by
  obtain ⟨m, hm0, hm⟩ := exists_maxNorm_eq (v := v) hP
  rw [← hm]
  exact v.pos hm0

theorem maxNorm_eq_of {P : MvPolynomial τ K} {a : ℝ} (h1 : ∀ m, v (P.coeff m) ≤ a)
    (h2 : ∃ m, v (P.coeff m) = a) : maxNorm v P = a := by
  obtain ⟨m, hm⟩ := h2
  exact le_antisymm (maxNorm_le (hm ▸ v.nonneg _) h1) (hm ▸ le_maxNorm P m)

theorem maxNorm_C_mul (c : K) (P : MvPolynomial τ K) :
    maxNorm v (C c * P) = v c * maxNorm v P := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  obtain ⟨m, -, hm⟩ := exists_maxNorm_eq (v := v) hP
  refine maxNorm_eq_of (fun m' ↦ ?_) ⟨m, by rw [coeff_C_mul, map_mul, hm]⟩
  rw [coeff_C_mul, map_mul]
  exact mul_le_mul_of_nonneg_left (le_maxNorm P m') (v.nonneg c)

theorem maxNorm_rename {υ : Type*} {f : τ → υ} (hf : Function.Injective f)
    (P : MvPolynomial τ K) : maxNorm v (rename f P) = maxNorm v P := by
  classical
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  obtain ⟨m, -, hm⟩ := exists_maxNorm_eq (v := v) hP
  refine maxNorm_eq_of (fun m' ↦ ?_) ⟨m.mapDomain f, by rw [coeff_rename_mapDomain f hf, hm]⟩
  by_cases h : ∃ u : τ →₀ ℕ, u.mapDomain f = m'
  · obtain ⟨u, rfl⟩ := h
    rw [coeff_rename_mapDomain f hf]
    exact le_maxNorm P u
  · push Not at h
    rw [coeff_rename_eq_zero _ _ _ fun u hu ↦ absurd hu (h u), map_zero]
    exact maxNorm_nonneg P

variable (hv : IsNonarchimedean v)

include hv in
/-- A polynomial of Gauss norm `1` lifts to the valuation ring, with a unit coefficient. -/
theorem exists_lift_of_maxNorm_eq_one {P : MvPolynomial τ K} (hP : maxNorm v P = 1) :
    ∃ G : MvPolynomial τ (v.valuationSubring hv),
      map (v.valuationSubring hv).subtype G = P ∧ ∃ m, IsUnit (G.coeff m) := by
  obtain ⟨G, hG⟩ := exists_map_subtype_eq (v.valuationSubring hv) (F := P) fun m ↦
    (hP ▸ le_maxNorm P m : v (P.coeff m) ≤ 1)
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hP
  obtain ⟨m, -, hm⟩ := exists_maxNorm_eq (v := v) hP0
  refine ⟨G, hG, m, (AbsoluteValue.isUnit_valuationSubring_iff hv _).2 ?_⟩
  rw [← hP, ← hm, ← hG, coeff_map]
  rfl

include hv in
theorem maxNorm_map_eq_one {G : MvPolynomial τ (v.valuationSubring hv)}
    (hG : ∃ m, IsUnit (G.coeff m)) : maxNorm v (map (v.valuationSubring hv).subtype G) = 1 := by
  obtain ⟨m, hm⟩ := hG
  refine maxNorm_eq_of (fun m' ↦ (G.coeff m').2) ⟨m, ?_⟩
  rw [coeff_map]
  exact (AbsoluteValue.isUnit_valuationSubring_iff hv _).1 hm

/-- Normalizing a nonzero polynomial to Gauss norm `1`. -/
theorem exists_maxNorm_C_mul_eq_one {P : MvPolynomial τ K} (hP : P ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ v a = maxNorm v P ∧ maxNorm v (C a⁻¹ * P) = 1 := by
  obtain ⟨m, hm0, hm⟩ := exists_maxNorm_eq (v := v) hP
  refine ⟨P.coeff m, hm0, hm, ?_⟩
  rw [maxNorm_C_mul, map_inv₀, ← hm, inv_mul_cancel₀ ((v.pos hm0).ne')]

include hv in
/-- **Gauss's lemma**: the Gauss norm is multiplicative. -/
theorem maxNorm_mul (P Q : MvPolynomial τ K) : maxNorm v (P * Q) = maxNorm v P * maxNorm v Q := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  rcases eq_or_ne Q 0 with rfl | hQ
  · simp
  obtain ⟨a, ha, hva, hPa⟩ := exists_maxNorm_C_mul_eq_one hP
  obtain ⟨b, hb, hvb, hQb⟩ := exists_maxNorm_C_mul_eq_one hQ
  obtain ⟨G, hG, hGu⟩ := exists_lift_of_maxNorm_eq_one hv hPa
  obtain ⟨H, hH, hHu⟩ := exists_lift_of_maxNorm_eq_one hv hQb
  have h1 := maxNorm_map_eq_one hv (exists_isUnit_coeff_mul hGu hHu)
  rw [map_mul, hG, hH, show C a⁻¹ * P * (C b⁻¹ * Q) = C (a * b)⁻¹ * (P * Q) by
    rw [mul_inv, C_mul]; ring, maxNorm_C_mul, map_inv₀, map_mul] at h1
  rw [inv_mul_eq_one₀ (mul_pos (v.pos ha) (v.pos hb)).ne'] at h1
  rw [← hva, ← hvb, h1]

omit hv in
@[simp]
theorem maxNorm_C (c : K) : maxNorm v (C c : MvPolynomial τ K) = v c := by
  classical
  refine maxNorm_eq_of (fun m ↦ ?_) ⟨0, by simp⟩
  rw [coeff_C]
  split_ifs <;> simp

omit hv in
@[simp]
theorem maxNorm_one : maxNorm v (1 : MvPolynomial τ K) = 1 := by
  simpa using maxNorm_C (v := v) (τ := τ) (1 : K)

omit hv in
@[simp]
theorem maxNorm_X (s : τ) : maxNorm v (X s : MvPolynomial τ K) = 1 := by
  classical
  refine maxNorm_eq_of (fun m ↦ ?_) ⟨Finsupp.single s 1, by simp [coeff_X]⟩
  rw [coeff_X]
  split_ifs <;> simp

include hv in
theorem maxNorm_pow (P : MvPolynomial τ K) (n : ℕ) : maxNorm v (P ^ n) = maxNorm v P ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, maxNorm_mul hv, ih, pow_succ]

include hv in
theorem maxNorm_prod {α : Type*} (s : Finset α) (f : α → MvPolynomial τ K) :
    maxNorm v (∏ a ∈ s, f a) = ∏ a ∈ s, maxNorm v (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, maxNorm_mul hv, ih]

include hv in
/-- The ultrametric inequality for the Gauss norm. -/
theorem maxNorm_add_le (P Q : MvPolynomial τ K) :
    maxNorm v (P + Q) ≤ max (maxNorm v P) (maxNorm v Q) :=
  maxNorm_le (le_max_of_le_left (maxNorm_nonneg P)) fun m ↦ by
    rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp]
    exact (hv _ _).trans (max_le_max (le_maxNorm P m) (le_maxNorm Q m))

include hv in
theorem maxNorm_sum_le {α : Type*} (s : Finset α) (f : α → MvPolynomial τ K) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ a ∈ s, maxNorm v (f a) ≤ B) : maxNorm v (∑ a ∈ s, f a) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (maxNorm_add_le hv _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)))

include hv in
/-- **The Gauss norm of a substitution**: `‖P(g)‖ ≤ B` if every term `p_m g^m` has
`|p_m| ∏_x ‖g_x‖^{m_x} ≤ B`. -/
theorem maxNorm_aeval_le {υ : Type*} (g : υ → MvPolynomial τ K) (P : MvPolynomial υ K) {B : ℝ}
    (hB : 0 ≤ B)
    (h : ∀ m ∈ P.support, v (P.coeff m) * m.prod (fun x k ↦ maxNorm v (g x) ^ k) ≤ B) :
    maxNorm v (aeval g P) ≤ B := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine maxNorm_sum_le hv _ _ hB fun m hm ↦ ?_
  rw [aeval_monomial, algebraMap_eq, maxNorm_C_mul, Finsupp.prod, maxNorm_prod hv]
  simp_rw [maxNorm_pow hv]
  exact h m hm

end MvPolynomial

end
end IntervalSource96

-- Upstream file STForMathlib/RingTheory/MvPolynomial/ResultantGauss.lean
section IntervalSource97
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/







-- Used only inside proofs.



/-!
# Resultant forms at the nonarchimedean places

Rémond's Theorem 2.2 (LNM 1752, Ch. 7) at a nonarchimedean place, two-factor form: the
product specialization `ω : U₀ ↦ V W` of Prop. 3.5 does not change the maximum of the
coefficients of a resultant form. One inequality is the ultrametric inequality. For the other,
normalize `f` to have coefficients in the valuation ring `O`, one of them a unit; then `ω(f)` has
a unit coefficient too.

Rémond averages over specializations whose reductions avoid a hypersurface. Here we specialize
the forms `U_l` at the generic point instead, into an algebraic closure `L` of `K(u)`, and use a
valuation ring `W` of `L` dominating `O[u]_{𝔪 O[u]}` (Chevalley). By Prop. 2.16, `f` becomes
`c ∏_j U(x_j)` over `L`; normalizing the points into `W` and reducing modulo the maximal ideal of
`W` (Gauss's lemma) shows that `c` is a unit, and then that `ω(f) = c ∏_j V(x_j) W(x_j)` has a
unit coefficient.

## Main results

* `MvPolynomial.exists_isUnit_coeff_productMap`: the unit-coefficient statement, for any `F`
  whose specializations are products of point forms.
* `MvPolynomial.exists_map_eq_productMap`: `ω` preserves `O`-integrality.
* `MvPolynomial.valuation_coeff_productMap_resForm`: `max_m v(ω(f)_m) = max_m v(f_m)` for
  `f = res_{(e + e', d')}(I)` and every valuation `v` of `K`.
* `MvPolynomial.maxNorm_productMap_resForm`: the same for a nonarchimedean absolute value.
* `MvPolynomial.maxNorm_resForm_sumIndex_of_eq`: Thm 2.2, two factors, with Prop. 3.5 and Gauss's
  lemma.
-/



open Finset

namespace MvPolynomial

section Normalize

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι}

/-- Scaling each block of the point scales `U(x)` by `∏_i μ_i^{e_i}`. -/
theorem pointForm_mul_block {L : Type*} [Field L] (e : ι → ℕ) (μ : ι → L) (x : σ → L) :
    pointForm b e (fun s ↦ μ (b s) * x s) = C (∏ i, μ i ^ e i) * pointForm b e x := by
  classical
  rw [pointForm_eq, pointForm_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← mul_assoc, ← C_mul]
  congr 2
  have hm := mem_blockMonomials.1 m.2
  simp_rw [mul_pow, Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_fiberwise univ b]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_congr rfl fun s hs ↦ by rw [(mem_filter.1 hs).2], Finset.prod_pow_eq_pow_sum,
    ← congrFun hm i, weight_multiWeight_apply]

omit [Fintype σ] [Fintype ι] [DecidableEq ι] in
/-- **Normalizing a point into a valuation ring**: block by block, divide by a coordinate of
largest valuation. -/
theorem exists_normalize [Finite σ] {L : Type*} [Field L] (W : ValuationSubring L) {x : σ → L}
    (hx : ∀ i, ∃ s, b s = i ∧ x s ≠ 0) :
    ∃ (μ : ι → L) (x' : σ → W), (∀ i, μ i ≠ 0) ∧ (∀ i, ∃ s, b s = i ∧ x' s = 1) ∧
      ∀ s, x s = μ (b s) * x' s := by
  classical
  have := Fintype.ofFinite σ
  have hmax : ∀ i, ∃ s ∈ ({s | b s = i} : Finset σ), ∀ t ∈ ({s | b s = i} : Finset σ),
      W.valuation (x t) ≤ W.valuation (x s) := fun i ↦ by
    obtain ⟨s, hs, -⟩ := hx i
    exact Finset.exists_max_image _ _ ⟨s, by simpa using hs⟩
  choose t ht htmax using hmax
  have hne : ∀ i, x (t i) ≠ 0 := fun i ↦ by
    obtain ⟨s, hs, hxs⟩ := hx i
    have := htmax i s (by simpa using hs)
    intro h0
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact hxs this
  have hbt : ∀ i, b (t i) = i := fun i ↦ by simpa using ht i
  have hmem : ∀ s, x s / x (t (b s)) ∈ W := fun s ↦ by
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀,
      div_le_one₀ ((Valuation.pos_iff _).2 (hne _))]
    exact htmax (b s) s (by simp)
  refine ⟨fun i ↦ x (t i), fun s ↦ ⟨_, hmem s⟩, hne, fun i ↦ ⟨t i, hbt i, ?_⟩, fun s ↦ ?_⟩
  · ext
    simp [hbt, div_self (hne i)]
  · simp [mul_div_cancel₀ _ (hne _)]

variable (b) in
/-- The point form `U(x) = ∑_m x^m u_m` over a commutative ring. -/
noncomputable def pointFormR {R : Type*} [CommRing R] (e : ι → ℕ) (x : σ → R) :
    MvPolynomial (GenericVar b fun _ : Unit ↦ e) R :=
  ∑ m : blockMonomials b e, C (∏ s, x s ^ (m : σ →₀ ℕ) s) * X ⟨(), m⟩

theorem map_pointFormR {R L : Type*} [CommRing R] [Field L] (f : R →+* L) (e : ι → ℕ)
    (x : σ → R) : map f (pointFormR b e x) = pointForm b e (f ∘ x) := by
  simp [pointFormR, pointForm_eq, map_prod]

end Normalize

section Main

universe u

variable {σ ι : Type u} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι} {K : Type u}
  [Field K] {κ : Type u} {e e' : ι → ℕ} {d' : κ → ι → ℕ}

/-- **Rémond's Theorem 2.2 at a nonarchimedean place**, two factors: if every specialization of
the forms `U_l` sends `F` to a product of point forms, and `F` has coefficients in a valuation
ring `O`, one of them a unit, then so does its image under the product specialization `ω` of
Prop. 3.5. -/
theorem exists_isUnit_coeff_productMap {F : MvPolynomial (GenericVar b (sumIndex e e' d')) K}
    (hF : ∀ (L : Type u) [Field L] [IsAlgClosed L] (φ : K →+* L) (y : GenericVar b d' → L),
      specEval (d := sumIndex e e' d') b φ y F ∈ pointSubmonoid b L (e + e'))
    (O : ValuationSubring K) {G₀ : MvPolynomial (GenericVar b (sumIndex e e' d')) O}
    (hG₀ : map O.subtype G₀ = F) (hunit : ∃ m, IsUnit (G₀.coeff m))
    {H₀ : MvPolynomial (GenericVar b (pairIndex e e' d')) O}
    (hH₀ : map O.subtype H₀ = productMap b K e e' d' F) :
    ∃ m, IsUnit (H₀.coeff m) := by
  classical
  -- the local ring `R = O[u]_{𝔪 O[u]}`
  obtain ⟨P, hPdef⟩ : ∃ P : Ideal (MvPolynomial (GenericVar b d') O),
      P = RingHom.ker (map (IsLocalRing.residue O)) := ⟨_, rfl⟩
  have hP : P.IsPrime := hPdef ▸ RingHom.ker_isPrime _
  -- the field `L`, an algebraic closure of `K(u)`
  set Lf := FractionRing (MvPolynomial (GenericVar b d') K)
  set L := AlgebraicClosure Lf
  set κK : MvPolynomial (GenericVar b d') K →+* L := (algebraMap Lf L).comp (algebraMap _ Lf)
  have hκK : Function.Injective κK :=
    (algebraMap Lf L).injective.comp (IsFractionRing.injective _ _)
  set ι0 : MvPolynomial (GenericVar b d') O →+* L := κK.comp (map O.subtype)
  have hι0 : Function.Injective ι0 := hκK.comp (map_injective _ Subtype.val_injective)
  have hunitR : ∀ a : P.primeCompl, IsUnit (ι0 a) := fun a ↦ by
    refine isUnit_iff_ne_zero.2 fun h0 ↦ a.2 ?_
    rw [(map_eq_zero_iff ι0 hι0).1 h0]
    exact P.zero_mem
  obtain ⟨ιR, hιR⟩ : ∃ ιR : Localization.AtPrime P →+* L,
      ιR = IsLocalization.lift (M := P.primeCompl) hunitR := ⟨_, rfl⟩
  have hR : IsLocalRing (Localization.AtPrime P) := inferInstance
  obtain ⟨W, hW, hloc⟩ := IsLocalRing.exists_factor_valuationRing (R := Localization.AtPrime P) ιR
  obtain ⟨jW, hjWdef⟩ : ∃ jW : Localization.AtPrime P →+* W,
      jW = ιR.codRestrict W.toSubring hW := ⟨_, rfl⟩
  have hjW : IsLocalHom jW := hjWdef ▸ hloc
  have hjWv : ∀ r, (jW r : L) = ιR r := fun r ↦ by rw [hjWdef]; rfl
  have hιRv : ∀ a : MvPolynomial (GenericVar b d') O,
      ιR (algebraMap (MvPolynomial (GenericVar b d') O) (Localization.AtPrime P) a) = ι0 a :=
    fun a ↦ by rw [hιR, IsLocalization.lift_eq]
  -- the maps `O → W`, `K → L` and the generic point
  set jO : O →+* W :=
    jW.comp ((algebraMap (MvPolynomial (GenericVar b d') O) (Localization.AtPrime P)).comp C)
  have hjO : IsLocalHom jO := by
    refine ⟨fun a ha ↦ ?_⟩
    by_contra hna
    have hPa : C a ∈ P := by
      rw [hPdef, RingHom.mem_ker, map_C, (IsLocalRing.residue_eq_zero_iff a).2 hna, map_zero]
    have hR := (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P) P (C a)).not.2
      (by simpa [Ideal.primeCompl] using hPa)
    exact hR (hjW.map_nonunit _ ha)
  set φ : K →+* L := κK.comp C
  have hjOv : ∀ a : O, (jO a : L) = φ a := fun a ↦ by
    simp [jO, hjWv, hιRv, ι0, φ]
  set yW : GenericVar b d' → W := fun s ↦
    jW (algebraMap (MvPolynomial (GenericVar b d') O) (Localization.AtPrime P) (X s))
  set y : GenericVar b d' → L := fun s ↦ κK (X s)
  have hyW : ∀ s, (yW s : L) = y s := fun s ↦ by simp [yW, hjWv, hιRv, ι0, y]
  -- residue fields
  set ρW := IsLocalRing.residue W
  set τ0 := IsLocalRing.ResidueField.map jO
  set ρO := IsLocalRing.residue O
  -- the specialization of `G₀` at the generic point
  set θA : MvPolynomial (GenericVar b (sumIndex e e' d')) O →+*
      MvPolynomial (GenericVar b fun _ : Unit ↦ e + e') W :=
    eval₂Hom (C.comp jO) fun v ↦ (splitSum e e' d' v).elim X fun l ↦ C (yW l)
  have hθA : (map W.subtype).comp θA = (eval₂Hom (C.comp φ) fun v ↦
      (splitSum e e' d' v).elim X fun l ↦ C (y l)).comp (map O.subtype) := by
    refine ringHom_ext (fun a ↦ ?_) fun v ↦ ?_
    · simp [θA, hjOv]
    · rcases v with ⟨_ | l, m⟩
      · simp [θA, splitSum]
      · simp [θA, splitSum, hyW]
  obtain ⟨c, Z, hZ, hcZ⟩ := hF L φ y
  choose! μ x' hμ hx' hzx using fun z hz ↦ exists_normalize W (hZ z hz)
  set c'' : L := c * (Z.map fun z ↦ ∏ i, μ z i ^ (e + e') i).prod
  have hpf : ∀ f : ι → ℕ, ∀ z ∈ Z,
      pointForm b f z = C (∏ i, μ z i ^ f i) * map W.subtype (pointFormR b f (x' z)) := by
    intro f z hz
    rw [map_pointFormR, ← pointForm_mul_block]
    congr 1
    funext s
    exact hzx z hz s
  have hprod : ∀ {T : Type u} (F : (σ → L) → MvPolynomial T L) (Q : (σ → L) → MvPolynomial T W),
      (∀ z ∈ Z, F z = C (∏ i, μ z i ^ (e + e') i) * map W.subtype (Q z)) →
      C c * (Z.map F).prod = C c'' * map W.subtype (Z.map Q).prod := by
    intro T F Q hF
    rw [Multiset.map_congr rfl hF, Multiset.prod_map_mul, map_multiset_prod, Multiset.map_map]
    simp only [c'', C_mul, map_multiset_prod C, Multiset.map_map]
    rw [mul_assoc]
    rfl
  have hpfne : ∀ f : ι → ℕ, ∀ z ∈ Z, map ρW (pointFormR b f (x' z)) ≠ 0 := by
    intro f z hz
    rw [map_pointFormR]
    refine (irreducible_pointForm f fun i ↦ ?_).ne_zero
    obtain ⟨s, hs, h1⟩ := hx' z hz i
    exact ⟨s, hs, by simp [h1]⟩
  -- the `A` side: `θA G₀ = c'' ∏_j U(x'_j)` with `c''` a unit of `W`
  set QA := (Z.map fun z ↦ pointFormR b (e + e') (x' z)).prod
  have hA : map W.subtype (θA G₀) = C c'' * map W.subtype QA :=
    (RingHom.congr_fun hθA G₀).trans <| by
      rw [RingHom.comp_apply, hG₀]
      exact (RingHom.congr_fun (specEval_sumIndex (e := e) (e' := e') φ y) _).symm.trans
        (hcZ.trans (hprod _ _ (hpf (e + e'))))
  have hQA : map ρW QA ≠ 0 := by
    rw [map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_ne_zero fun h0 ↦ ?_
    obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h0
    exact hpfne _ z hz hz0
  obtain ⟨m₀, u, hu⟩ := exists_isUnit_coeff_of_map_residue_ne_zero hQA
  set cW : W := (θA G₀).coeff m₀ * ↑u⁻¹
  have hcW : (cW : L) = c'' := by
    have h := congrArg (fun Q ↦ Q.coeff m₀) hA
    simp only [coeff_map, coeff_C_mul] at h
    have h1 : ((QA.coeff m₀ * ↑u⁻¹ : W) : L) = 1 := by rw [← hu, Units.mul_inv]; rfl
    calc (cW : L) = ((θA G₀).coeff m₀ : L) * ((↑u⁻¹ : W) : L) := rfl
      _ = c'' * ((QA.coeff m₀ * ↑u⁻¹ : W) : L) := by
        rw [show ((θA G₀).coeff m₀ : L) = W.subtype ((θA G₀).coeff m₀) from rfl, h]
        simp [mul_assoc]
      _ = c'' := by rw [h1, mul_one]
  have hAW : θA G₀ = C cW * QA := by
    refine map_injective W.subtype Subtype.val_injective ?_
    rw [map_mul, map_C, hA]
    congr 2
    exact hcW.symm
  -- reduction modulo the maximal ideals: the `U_l` stay algebraically independent
  set τ : MvPolynomial (GenericVar b d') (IsLocalRing.ResidueField O) →+*
      IsLocalRing.ResidueField W := eval₂Hom τ0 fun s ↦ ρW (yW s)
  have hτρ : τ.comp (map ρO) =
      ρW.comp (jW.comp (algebraMap (MvPolynomial (GenericVar b d') O) _)) := by
    refine ringHom_ext (fun a ↦ ?_) fun s ↦ ?_
    · simp [τ, τ0, jO, ρO, ρW, IsLocalRing.ResidueField.map_residue]
    · simp [τ, yW]
  have hτ : Function.Injective τ := by
    refine (injective_iff_map_eq_zero τ).2 fun p hp ↦ ?_
    obtain ⟨q, rfl⟩ := map_surjective ρO IsLocalRing.residue_surjective p
    by_contra hq
    have hqP : q ∈ P.primeCompl := by
      change q ∉ P
      rw [hPdef]
      exact hq
    have hu := (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P) P q).2 hqP
    refine (IsLocalRing.residue_ne_zero_iff_isUnit _).2 (hu.map jW) ?_
    exact (RingHom.congr_fun hτρ q).symm.trans hp
  set ΘA : MvPolynomial (GenericVar b (sumIndex e e' d')) (IsLocalRing.ResidueField O) →+*
      MvPolynomial (GenericVar b fun _ : Unit ↦ e + e') (IsLocalRing.ResidueField W) :=
    (map τ).comp ((sumAlgEquiv (IsLocalRing.ResidueField O) (GenericVar b fun _ : Unit ↦ e + e')
      (GenericVar b d')).toRingEquiv.toRingHom.comp (rename (splitSum e e' d')).toRingHom)
  have hΘA : (map ρW).comp θA = ΘA.comp (map ρO) := by
    refine ringHom_ext (fun a ↦ ?_) fun v ↦ ?_
    · simp [θA, ΘA, τ, τ0, jO, ρO, ρW, IsLocalRing.ResidueField.map_residue]
    · rcases v with ⟨_ | l, m⟩
      · simp [θA, ΘA, splitSum]
      · simp [θA, ΘA, splitSum, τ]
  have hΘinj : Function.Injective ΘA :=
    (map_injective τ hτ).comp ((sumAlgEquiv _ _ _).injective.comp
      (rename_injective _ (splitSum e e' d').injective))
  have hcWres : ρW cW ≠ 0 := by
    intro h0
    have h1 : map ρW (θA G₀) = 0 := by rw [hAW, map_mul, map_C, h0, C_0, zero_mul]
    obtain ⟨m, hm⟩ := hunit
    refine map_residue_ne_zero_of_isUnit_coeff hm (hΘinj ?_)
    rw [map_zero, ← RingHom.comp_apply, ← hΘA, RingHom.comp_apply, h1]
  -- the `B` side: `θB H₀ = c'' ∏_j V(x'_j) W(x'_j)`
  set θB : MvPolynomial (GenericVar b (pairIndex e e' d')) O →+*
      MvPolynomial (GenericVar b (fun _ : Unit ↦ e) ⊕ GenericVar b (fun _ : Unit ↦ e')) W :=
    eval₂Hom (C.comp jO) fun v ↦ (splitPair e e' d' v).elim X fun l ↦ C (yW l)
  have hθB : (map W.subtype).comp θB = (specPair φ e e' d' y).comp (map O.subtype) := by
    refine ringHom_ext (fun a ↦ ?_) fun v ↦ ?_
    · simp [θB, specPair, hjOv]
    · rcases v with ⟨_ | _ | l, m⟩
      · simp [θB, specPair, splitPair]
      · simp [θB, specPair, splitPair]
      · simp [θB, specPair, splitPair, hyW]
  set QB := (Z.map fun z ↦ rename Sum.inl (pointFormR b e (x' z)) *
    rename Sum.inr (pointFormR b e' (x' z))).prod
  have hB : map W.subtype (θB H₀) = C c'' * map W.subtype QB :=
    (RingHom.congr_fun hθB H₀).trans <| by
      rw [RingHom.comp_apply, hH₀]
      refine (specPair_productMap φ y _ hcZ).trans (hprod _ _ fun z hz ↦ ?_)
      rw [hpf e z hz, hpf e' z hz]
      simp only [map_mul, map_rename, rename_C, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      ring
  have hQB : map ρW QB ≠ 0 := by
    rw [map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_ne_zero fun h0 ↦ ?_
    obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h0
    simp only [Function.comp_apply, map_mul, map_rename] at hz0
    rcases mul_eq_zero.1 hz0 with h | h
    · exact hpfne e z hz (rename_injective _ Sum.inl_injective (h.trans (map_zero _).symm))
    · exact hpfne e' z hz (rename_injective _ Sum.inr_injective (h.trans (map_zero _).symm))
  have hBW : θB H₀ = C cW * QB := by
    refine map_injective W.subtype Subtype.val_injective ?_
    rw [map_mul, map_C, hB]
    congr 2
    exact hcW.symm
  -- if `H₀` had no unit coefficient, it would vanish modulo `𝔪_O`
  refine exists_isUnit_coeff_of_map_residue_ne_zero fun h0 ↦ ?_
  set ΘB : MvPolynomial (GenericVar b (pairIndex e e' d')) (IsLocalRing.ResidueField O) →+*
      MvPolynomial (GenericVar b (fun _ : Unit ↦ e) ⊕ GenericVar b (fun _ : Unit ↦ e'))
        (IsLocalRing.ResidueField W) :=
    eval₂Hom (C.comp τ0) fun v ↦ (splitPair e e' d' v).elim X fun l ↦ C (ρW (yW l))
  have hΘB : (map ρW).comp θB = ΘB.comp (map ρO) := by
    refine ringHom_ext (fun a ↦ ?_) fun v ↦ ?_
    · simp [θB, ΘB, τ0, jO, ρO, ρW, IsLocalRing.ResidueField.map_residue]
    · rcases v with ⟨_ | _ | l, m⟩
      · simp [θB, ΘB, splitPair]
      · simp [θB, ΘB, splitPair]
      · simp [θB, ΘB, splitPair]
  have h1 : map ρW (θB H₀) = 0 := by
    rw [← RingHom.comp_apply, hΘB, RingHom.comp_apply, h0, map_zero]
  rw [hBW, map_mul, map_C] at h1
  exact mul_ne_zero (by simpa using hcWres) hQB h1

/-- `ω` sends polynomials with coefficients in `O` to polynomials with coefficients in `O`. -/
theorem exists_map_eq_productMap (O : ValuationSubring K)
    (G₀ : MvPolynomial (GenericVar b (sumIndex e e' d')) O) :
    ∃ H₀ : MvPolynomial (GenericVar b (pairIndex e e' d')) O,
      map O.subtype H₀ = productMap b K e e' d' (map O.subtype G₀) := by
  set ωO : MvPolynomial (GenericVar b (sumIndex e e' d')) O →+*
      MvPolynomial (GenericVar b (pairIndex e e' d')) O := eval₂Hom C fun v ↦ match v with
    | ⟨none, m⟩ => (genericForm O b (pairIndex e e' d') (some none) *
        genericForm O b (pairIndex e e' d') none).coeff (m : σ →₀ ℕ)
    | ⟨some l, m⟩ => X ⟨some (some l), m⟩
  have h : (map O.subtype).comp ωO = (productMap b K e e' d').comp (map O.subtype) := by
    refine ringHom_ext (fun a ↦ by simp [ωO, productMap]) fun v ↦ ?_
    rcases v with ⟨_ | l, m⟩
    · simp only [RingHom.comp_apply, ωO, coe_eval₂Hom, eval₂_X, map_X]
      rw [← coeff_map, map_mul, map_map_genericForm, map_map_genericForm]
      simp [productMap]
    · simp [ωO, productMap]
  exact ⟨ωO G₀, RingHom.congr_fun h G₀⟩

variable [Fintype κ]

/-- **Rémond's Theorem 2.2 at a nonarchimedean place**, two factors, for a valuation `v` of `K`:
if `c f` has `v`-integral coefficients, one of them a `v`-unit, where `f = res_{(e + e', d')}(I)`,
then so does `c ω(f)`. In other words, `max_m v(ω(f)_m) = max_m v(f_m)`. -/
theorem valuation_coeff_productMap_resForm (hb : Function.Surjective b)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsWeightedHomogeneous (multiWeight b))
    (hdim : (hilbertPoly b I).totalDegree ≤ Fintype.card κ) (O : ValuationSubring K) {c : K}
    (h1 : ∀ m, O.valuation (c * (resForm b K (sumIndex e e' d') I).coeff m) ≤ 1)
    (h2 : ∃ m, O.valuation (c * (resForm b K (sumIndex e e' d') I).coeff m) = 1) :
    (∀ m, O.valuation (c * (productMap b K e e' d' (resForm b K (sumIndex e e' d') I)).coeff m)
      ≤ 1) ∧
    ∃ m, O.valuation (c * (productMap b K e e' d' (resForm b K (sumIndex e e' d') I)).coeff m)
      = 1 := by
  set f := resForm b K (sumIndex e e' d') I
  have hcard : (hilbertPoly b I).totalDegree + 1 ≤ Nat.card (Option κ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option]
    omega
  have hF : ∀ (L : Type u) [Field L] [IsAlgClosed L] (φ : K →+* L) (y : GenericVar b d' → L),
      specEval (d := sumIndex e e' d') b φ y (C c * f) ∈ pointSubmonoid b L (e + e') := by
    intro L _ _ φ y
    have h := exists_specEval_resForm_eq (κ := κ) (d := sumIndex e e' d') hb hI hcard φ y
    have hC : specEval (d := sumIndex e e' d') b φ y (C c) = C (φ c) :=
      (RingHom.congr_fun (specEval_sumIndex (e := e) (e' := e') φ y) (C c)).trans
        (eval₂_C _ _ _)
    have hmul := map_mul (specEval (d := sumIndex e e' d') b φ y) (C c) f
    exact hmul ▸ Submonoid.mul_mem _ (hC ▸ C_mem_pointSubmonoid _) h
  obtain ⟨G₀, hG₀⟩ := exists_map_subtype_eq O (F := C c * f) fun m ↦ by
    rw [coeff_C_mul, ← O.valuation_le_one_iff]
    exact h1 m
  obtain ⟨H₀, hH₀⟩ := exists_map_eq_productMap O G₀
  have hH₀' : map O.subtype H₀ = productMap b K e e' d' (C c * f) := hH₀.trans (by rw [hG₀])
  have hωC : productMap b K e e' d' (C c * f) = C c * productMap b K e e' d' f := by
    rw [map_mul]
    simp [productMap]
  have hG : ∀ m, (G₀.coeff m : K) = c * f.coeff m := fun m ↦ by
    simpa [coeff_map, coeff_C_mul] using congrArg (fun P ↦ P.coeff m) hG₀
  have hH : ∀ m, (H₀.coeff m : K) = c * (productMap b K e e' d' f).coeff m := fun m ↦ by
    simpa [coeff_map, coeff_C_mul] using congrArg (fun P ↦ P.coeff m) (hH₀'.trans hωC)
  refine ⟨fun m ↦ ?_, ?_⟩
  · rw [← hH, O.valuation_le_one_iff]
    exact (H₀.coeff m).2
  · obtain ⟨m, hm⟩ := h2
    obtain ⟨m', hm'⟩ := exists_isUnit_coeff_productMap hF O hG₀
      ⟨m, (O.valuation_eq_one_iff _).2 (by rw [hG]; exact hm)⟩ hH₀'
    exact ⟨m', by rw [← hH]; exact (O.valuation_eq_one_iff _).1 hm'⟩

/-- **Rémond's Theorem 2.2 at a nonarchimedean place**, comparison step: `ω` does not change the
Gauss norm of `f = res_{(e + e', d')}(I)`. -/
theorem maxNorm_productMap_resForm (hb : Function.Surjective b)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsWeightedHomogeneous (multiWeight b))
    (hdim : (hilbertPoly b I).totalDegree ≤ Fintype.card κ) {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) :
    maxNorm v (productMap b K e e' d' (resForm b K (sumIndex e e' d') I)) =
      maxNorm v (resForm b K (sumIndex e e' d') I) := by
  set f := resForm b K (sumIndex e e' d') I
  rcases eq_or_ne f 0 with h0 | hf
  · rw [h0, map_zero, maxNorm_zero, maxNorm_zero]
  obtain ⟨a, ha, hva, hfa⟩ := exists_maxNorm_C_mul_eq_one (v := v) hf
  set O := v.valuationSubring hv
  have hle : ∀ x : K, O.valuation x ≤ 1 ↔ v x ≤ 1 := fun x ↦ O.valuation_le_one_iff x
  have heq : ∀ x : K, O.valuation x = 1 ↔ v x = 1 := fun x ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hx : x ∈ O := (O.valuation_le_one_iff x).1 h.le
      exact (AbsoluteValue.isUnit_valuationSubring_iff hv ⟨x, hx⟩).1
        ((O.valuation_eq_one_iff ⟨x, hx⟩).2 h)
    · have hx : x ∈ O := (AbsoluteValue.mem_valuationSubring hv).2 h.le
      exact (O.valuation_eq_one_iff ⟨x, hx⟩).1
        ((AbsoluteValue.isUnit_valuationSubring_iff hv ⟨x, hx⟩).2 h)
  have hfa0 : C a⁻¹ * f ≠ 0 := mul_ne_zero (by simpa using ha) hf
  obtain ⟨m₀, -, hm₀⟩ := exists_maxNorm_eq (v := v) hfa0
  obtain ⟨h1, m, h2⟩ := valuation_coeff_productMap_resForm (e := e) (e' := e') (d' := d') hb hI
    hdim O (c := a⁻¹)
    (fun m ↦ (hle _).2 (by rw [← coeff_C_mul, ← hfa]; exact le_maxNorm _ m))
    ⟨m₀, (heq _).2 (by rw [← coeff_C_mul, hm₀, hfa])⟩
  have hω : maxNorm v (C a⁻¹ * productMap b K e e' d' f) = 1 :=
    maxNorm_eq_of (fun m ↦ by rw [coeff_C_mul]; exact (hle _).1 (h1 m))
      ⟨m, by rw [coeff_C_mul]; exact (heq _).1 h2⟩
  rw [maxNorm_C_mul, map_inv₀, inv_mul_eq_one₀ (v.pos ha).ne'] at hω
  rw [← hω, hva]

/-- **Rémond's Theorem 2.2 at a nonarchimedean place**, two factors: if
`ω(res_{(e + e', d')}(I)) = c res_{(e, d')}(I) res_{(e', d')}(I)`, then the Gauss norms satisfy
`‖res_{(e + e', d')}(I)‖_v = |c|_v ‖res_{(e, d')}(I)‖_v ‖res_{(e', d')}(I)‖_v`. -/
theorem maxNorm_resForm_sumIndex_of_eq (hb : Function.Surjective b)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsWeightedHomogeneous (multiWeight b))
    (hdim : (hilbertPoly b I).totalDegree ≤ Fintype.card κ) {c : K}
    (hc : productMap b K e e' d' (resForm b K (sumIndex e e' d') I) =
      C c * (rename (leftVar (b := b) e e' d') (resForm b K (leftIndex e d') I) *
        rename (rightVar (b := b) e e' d') (resForm b K (leftIndex e' d') I)))
    {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) :
    maxNorm v (resForm b K (sumIndex e e' d') I) =
      v c * maxNorm v (resForm b K (leftIndex e d') I) *
        maxNorm v (resForm b K (leftIndex e' d') I) := by
  rw [← maxNorm_productMap_resForm hb hI hdim hv, hc, maxNorm_C_mul, maxNorm_mul hv,
    maxNorm_rename (leftVar_injective e e' d'), maxNorm_rename (rightVar_injective e e' d'),
    mul_assoc]

end Main

end MvPolynomial

end
end IntervalSource97

-- Upstream file STForMathlib/NumberTheory/Height/ResultantHeight.lean
section IntervalSource98
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/







-- Used only inside proofs.



/-!
# Heights of resultant forms

The height of a polynomial `F` over a field `K` with admissible absolute values
(`Height.AdmissibleAbsValues`), as in Rémond (LNM 1752, Ch. 7, §2.1): the Mahler measure at the
archimedean places and the Gauss norm (the maximum of the coefficients) at the nonarchimedean
ones,
`h(F) = ∑_{v | ∞} log M(φ_v(F)) + ∑_{v ∤ ∞} log max_m |f_m|_v`.
The Mahler measure is the Gaussian one (`MvPolynomial.gaussLogMahler`), after scaling the
variables by weights `w` (Rémond's remodeling `α_d`, with `w = MvPolynomial.remodelWeight`), and
`φ_v : K → ℂ` is an embedding with `v = |φ_v(·)|`. Rémond also applies `α_d` at the finite places,
over an extension of `K`; here it is not, which does not change his arguments.

Heights are relative to `K`, in Mathlib's normalization.

## Main definitions

* `MvPolynomial.ArchEmbedded`: every archimedean absolute value comes from an embedding into `ℂ`
  (`MvPolynomial.archEmbedded_of_numberField`).
* `MvPolynomial.archMahler`: the local Mahler measure `M(α φ_v(F))`.
* `MvPolynomial.gaussHeight`: the height `h(α F)`; it does not change under nonzero scalars
  (`MvPolynomial.gaussHeight_C_mul`) and is nonnegative (`MvPolynomial.gaussHeight_nonneg`).

## Main results

* `MvPolynomial.gaussHeight_resForm_sumIndex`: **Rémond's Theorem 2.2**, two factors:
  `h(α res_{(e + e', d')}(I)) = h(α res_{(e, d')}(I)) + h(α res_{(e', d')}(I))`.
* `MvPolynomial.gaussHeight_resForm_leftIndex`: **Rémond's Theorem 2.2**:
  `h(α res_{(δ, d')}(I)) = ∑_i δ_i h(α res_{(ε_i, d')}(I))`.
-/



open Height Height.AdmissibleAbsValues Real

namespace MvPolynomial

section Height

variable (K : Type*) [Field K] [AdmissibleAbsValues K]

/-- The archimedean absolute values of `K` come from embeddings `K → ℂ`. -/
def ArchEmbedded : Prop :=
  ∀ v ∈ archAbsVal (K := K), ∃ φ : K →+* ℂ, ∀ x, v x = ‖φ x‖

variable {K} {τ : Type*} [Fintype τ]

open Classical in
/-- The local Mahler measure `M(α φ_v(F))` at an absolute value `v = |φ_v(·)|`, with the variables
scaled by `w`, and `1` if `v` does not come from an embedding into `ℂ`. -/
noncomputable def archMahler (w : τ → ℂ) (v : AbsoluteValue K ℝ) (F : MvPolynomial τ K) : ℝ :=
  if h : ∃ φ : K →+* ℂ, ∀ x, v x = ‖φ x‖ then exp (gaussLogMahler (scaleVars w (map h.choose F)))
  else 1

omit [AdmissibleAbsValues K] in
theorem archMahler_of {w : τ → ℂ} {v : AbsoluteValue K ℝ} (h : ∃ φ : K →+* ℂ, ∀ x, v x = ‖φ x‖)
    (F : MvPolynomial τ K) :
    archMahler w v F = exp (gaussLogMahler (scaleVars w (map h.choose F))) := by
  unfold archMahler
  split_ifs
  rfl

omit [AdmissibleAbsValues K] in
theorem archMahler_pos (w : τ → ℂ) (v : AbsoluteValue K ℝ) (F : MvPolynomial τ K) :
    0 < archMahler w v F := by
  unfold archMahler
  split_ifs
  exacts [exp_pos _, one_pos]

open Classical in
/-- **The height** `h(α F)` of a polynomial: `∑_{v | ∞} log M(α φ_v(F)) +
∑_{v ∤ ∞} log max_m |f_m|_v`, and `0` for `F = 0`. -/
noncomputable def gaussHeight (w : τ → ℂ) (F : MvPolynomial τ K) : ℝ :=
  if F = 0 then 0 else
    log ((archAbsVal.map fun v ↦ archMahler w v F).prod *
      ∏ᶠ v : nonarchAbsVal, maxNorm v.val F)

omit [Fintype τ] in
theorem hasFiniteMulSupport_maxNorm {F : MvPolynomial τ K} (hF : F ≠ 0) :
    Function.HasFiniteMulSupport fun v : nonarchAbsVal (K := K) ↦ maxNorm v.val F := by
  refine Set.Finite.subset (Set.Finite.biUnion F.support.finite_toSet fun m hm ↦
    hasFiniteMulSupport (mem_support_iff.1 hm)) fun v hv ↦ ?_
  simp only [Set.mem_iUnion]
  by_contra! h
  refine hv (maxNorm_eq_of (fun m ↦ ?_) ?_)
  · by_cases hm : m ∈ F.support
    · exact (Function.notMem_mulSupport.1 (h m hm)).le
    · rw [notMem_support_iff.1 hm, map_zero]
      exact zero_le_one
  · obtain ⟨m, hm⟩ := support_nonempty.2 hF
    exact ⟨m, Function.notMem_mulSupport.1 (h m hm)⟩

omit [Fintype τ] in
theorem finprod_maxNorm_pos {F : MvPolynomial τ K} (hF : F ≠ 0) :
    0 < ∏ᶠ v : nonarchAbsVal (K := K), maxNorm v.val F := by
  classical
  rw [finprod_def]
  split_ifs
  · exact Finset.prod_pos fun v _ ↦ maxNorm_pos hF
  · exact one_pos

omit [Fintype τ] in
theorem finprod_maxNorm_C_mul {c : K} (hc : c ≠ 0) {F : MvPolynomial τ K} (hF : F ≠ 0) :
    ∏ᶠ v : nonarchAbsVal (K := K), maxNorm v.val (C c * F) =
      (∏ᶠ v : nonarchAbsVal (K := K), v.val c) *
        ∏ᶠ v : nonarchAbsVal (K := K), maxNorm v.val F := by
  simp_rw [maxNorm_C_mul]
  exact finprod_mul_distrib (hasFiniteMulSupport hc) (hasFiniteMulSupport_maxNorm hF)

/-- **Heights do not change under nonzero scalars** (the product formula). -/
theorem gaussHeight_C_mul (hK : ArchEmbedded K) {w : τ → ℂ} (hw : ∀ t, w t ≠ 0) {c : K}
    (hc : c ≠ 0) (F : MvPolynomial τ K) : gaussHeight w (C c * F) = gaussHeight w F := by
  rcases eq_or_ne F 0 with rfl | hF
  · simp
  have hcF : C c * F ≠ 0 := mul_ne_zero (C_ne_zero.2 hc) hF
  have harch : ∀ v ∈ archAbsVal (K := K), archMahler w v (C c * F) = v c * archMahler w v F :=
    fun v hv ↦ by
      have h := hK v hv
      have hne : scaleVars w (map h.choose F) ≠ 0 := scaleVars_ne_zero hw fun h0 ↦
        hF (map_injective _ h.choose.injective (by rw [h0, map_zero]))
      rw [archMahler_of h, archMahler_of h, map_mul, map_C, map_mul,
        show scaleVars w (C (h.choose c)) = C (h.choose c) from aeval_C _ _,
        gaussLogMahler_C_mul ((map_ne_zero _).2 hc) hne, exp_add,
        exp_log (norm_pos_iff.2 ((map_ne_zero _).2 hc)), ← h.choose_spec c]
  simp only [gaussHeight, hcF, hF, ↓reduceIte]
  rw [Multiset.map_congr rfl harch, Multiset.prod_map_mul, finprod_maxNorm_C_mul hc hF]
  congr 1
  linear_combination ((archAbsVal.map fun v ↦ archMahler w v F).prod *
    ∏ᶠ v : nonarchAbsVal (K := K), maxNorm v.val F) * product_formula (K := K) hc

omit [AdmissibleAbsValues K] in
theorem archMahler_mul {w : τ → ℂ} (hw : ∀ t, w t ≠ 0) {v : AbsoluteValue K ℝ}
    (h : ∃ φ : K →+* ℂ, ∀ x, v x = ‖φ x‖) {F G : MvPolynomial τ K} (hF : F ≠ 0) (hG : G ≠ 0) :
    archMahler w v (F * G) = archMahler w v F * archMahler w v G := by
  have hne : ∀ {P : MvPolynomial τ K}, P ≠ 0 → scaleVars w (map h.choose P) ≠ 0 :=
    fun {P} hP ↦ scaleVars_ne_zero hw fun h0 ↦
      hP (map_injective _ h.choose.injective (by rw [h0, map_zero]))
  rw [archMahler_of h, archMahler_of h, archMahler_of h, map_mul, map_mul,
    gaussLogMahler_mul (hne hF) (hne hG), exp_add]

omit [AdmissibleAbsValues K] in
theorem archMahler_one (w : τ → ℂ) (v : AbsoluteValue K ℝ) :
    archMahler w v (1 : MvPolynomial τ K) = 1 := by
  unfold archMahler
  split_ifs
  · rw [map_one, map_one, ← C_1, gaussLogMahler_C, norm_one, log_one, exp_zero]
  · rfl

theorem prod_archMahler_pos (w : τ → ℂ) (F : MvPolynomial τ K) :
    0 < (archAbsVal.map fun v ↦ archMahler w v F).prod :=
  Multiset.prod_pos fun _ hx ↦ by
    obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 hx
    exact archMahler_pos _ _ _

/-- **Heights are additive** on products. -/
theorem gaussHeight_mul (hK : ArchEmbedded K) {w : τ → ℂ} (hw : ∀ t, w t ≠ 0)
    {F G : MvPolynomial τ K} (hF : F ≠ 0) (hG : G ≠ 0) :
    gaussHeight w (F * G) = gaussHeight w F + gaussHeight w G := by
  simp only [gaussHeight, hF, hG, mul_ne_zero hF hG, ↓reduceIte]
  rw [← log_mul (mul_pos (prod_archMahler_pos w F) (finprod_maxNorm_pos hF)).ne'
      (mul_pos (prod_archMahler_pos w G) (finprod_maxNorm_pos hG)).ne',
    Multiset.map_congr rfl fun v hv ↦ archMahler_mul hw (hK v hv) hF hG, Multiset.prod_map_mul,
    finprod_congr fun v : nonarchAbsVal (K := K) ↦ maxNorm_mul (isNonarchimedean _ v.2) F G,
    finprod_mul_distrib (hasFiniteMulSupport_maxNorm hF) (hasFiniteMulSupport_maxNorm hG)]
  ring_nf

theorem gaussHeight_one (w : τ → ℂ) : gaussHeight w (1 : MvPolynomial τ K) = 0 := by
  simp [gaussHeight, archMahler_one, maxNorm_one]

theorem gaussHeight_C (hK : ArchEmbedded K) {w : τ → ℂ} (hw : ∀ t, w t ≠ 0) {c : K}
    (hc : c ≠ 0) : gaussHeight w (C c : MvPolynomial τ K) = 0 := by
  simpa [gaussHeight_one] using gaussHeight_C_mul hK hw hc (1 : MvPolynomial τ K)

/-- Heights only depend on polynomials up to units. -/
theorem gaussHeight_of_associated (hK : ArchEmbedded K) {w : τ → ℂ} (hw : ∀ t, w t ≠ 0)
    {F G : MvPolynomial τ K} (h : Associated F G) : gaussHeight w F = gaussHeight w G := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨c, hc, hu⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  rw [hu, mul_comm, gaussHeight_C_mul hK hw hc.ne_zero]

theorem gaussHeight_prod (hK : ArchEmbedded K) {w : τ → ℂ} (hw : ∀ t, w t ≠ 0) {α : Type*}
    (s : Finset α) {F : α → MvPolynomial τ K} (hF : ∀ a ∈ s, F a ≠ 0) :
    gaussHeight w (∏ a ∈ s, F a) = ∑ a ∈ s, gaussHeight w (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, gaussHeight_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, gaussHeight_mul hK hw
      (hF a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.2 fun b hb ↦ hF b
      (Finset.mem_insert_of_mem hb)), ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)]

theorem gaussHeight_pow (hK : ArchEmbedded K) {w : τ → ℂ} (hw : ∀ t, w t ≠ 0)
    {F : MvPolynomial τ K} (hF : F ≠ 0) (n : ℕ) : gaussHeight w (F ^ n) = n * gaussHeight w F := by
  simpa using gaussHeight_prod hK hw (Finset.range n) (F := fun _ ↦ F) fun _ _ ↦ hF

omit [AdmissibleAbsValues K] [Fintype τ] in
theorem scaleVars_rename {τ' : Type*} (e : τ → τ') {w : τ → ℂ} {w' : τ' → ℂ}
    (hw : ∀ t, w' (e t) = w t) (P : MvPolynomial τ ℂ) :
    scaleVars w' (rename e P) = rename e (scaleVars w P) := by
  have : (scaleVars w').comp (rename e) = (rename e).comp (scaleVars w) :=
    algHom_ext fun t ↦ by simp [scaleVars, hw]
  exact AlgHom.congr_fun this P

/-- Heights do not change under renaming the variables along an equivalence preserving the
weights. -/
theorem gaussHeight_rename {τ' : Type*} [Fintype τ'] (e : τ ≃ τ') {w : τ → ℂ} {w' : τ' → ℂ}
    (hw : ∀ t, w' (e t) = w t) (F : MvPolynomial τ K) :
    gaussHeight w' (rename e F) = gaussHeight w F := by
  rcases eq_or_ne F 0 with rfl | hF
  · simp [gaussHeight]
  have hF' : rename e F ≠ 0 := fun h ↦ hF (rename_injective _ e.injective (by rw [h, map_zero]))
  have harch : ∀ v : AbsoluteValue K ℝ, archMahler w' v (rename e F) = archMahler w v F := by
    intro v
    unfold archMahler
    split_ifs with h
    · rw [map_rename, scaleVars_rename e hw, gaussLogMahler_rename e.injective]
    · rfl
  simp only [gaussHeight, hF, hF', ↓reduceIte, harch, maxNorm_rename e.injective]

/-- **Heights are nonnegative** for weights of norm at least `1`: by the product formula
applied to a suitable coefficient `f_m`, using `|f_m| ≤ M(F)` at the archimedean places
(`MvPolynomial.exists_mem_log_norm_coeff_le`). -/
theorem gaussHeight_nonneg (hK : ArchEmbedded K) {w : τ → ℂ} (hw : ∀ t, 1 ≤ ‖w t‖)
    (F : MvPolynomial τ K) : 0 ≤ gaussHeight w F := by
  classical
  rcases eq_or_ne F 0 with rfl | hF
  · simp [gaussHeight]
  obtain ⟨m, hm, hmF⟩ := exists_mem_log_norm_coeff_le F.support (support_nonempty.2 hF)
  have hc : F.coeff m ≠ 0 := mem_support_iff.1 hm
  have hpow : ∀ n : τ →₀ ℕ, 1 ≤ ‖n.prod fun t k ↦ w t ^ k‖ := fun n ↦ by
    rw [Finsupp.prod, norm_prod]
    exact Finset.one_le_prod₀ fun t _ ↦ by rw [norm_pow]; exact one_le_pow₀ (hw t)
  have harch : ∀ v ∈ archAbsVal (K := K), v (F.coeff m) ≤ archMahler w v F := fun v hv ↦ by
    have h := hK v hv
    have hG : (scaleVars w (map h.choose F)).support = F.support := by
      ext n
      simp only [mem_support_iff, coeff_scaleVars, coeff_map, ne_eq, mul_eq_zero,
        map_eq_zero_iff _ h.choose.injective, not_or, and_iff_right_iff_imp]
      exact fun _ ↦ norm_ne_zero_iff.1 (zero_lt_one.trans_le (hpow n)).ne'
    have h1 := hmF _ hG
    rw [coeff_scaleVars, coeff_map] at h1
    rw [archMahler_of h, h.choose_spec]
    have hpos : 0 < ‖h.choose (F.coeff m)‖ := norm_pos_iff.2 ((map_ne_zero _).2 hc)
    calc ‖h.choose (F.coeff m)‖
        ≤ ‖(m.prod fun t k ↦ w t ^ k) * h.choose (F.coeff m)‖ := by
          rw [norm_mul]
          exact le_mul_of_one_le_left hpos.le (hpow m)
      _ ≤ _ := by
          rw [← exp_log (norm_pos_iff.2 (mul_ne_zero (norm_ne_zero_iff.1
            (zero_lt_one.trans_le (hpow m)).ne') (norm_ne_zero_iff.1 hpos.ne')))]
          exact exp_le_exp.2 h1
  have hnon : ∀ v : nonarchAbsVal (K := K), v.val (F.coeff m) ≤ maxNorm v.val F :=
    fun v ↦ le_maxNorm F m
  simp only [gaussHeight, hF, ↓reduceIte]
  refine log_nonneg ((product_formula (K := K) hc).symm.le.trans (mul_le_mul
    (Multiset.prod_map_le_prod_map₀ _ _ (fun v _ ↦ v.nonneg _) harch)
    (finprod_le_finprod₀ (hasFiniteMulSupport hc) (fun v ↦ v.val.nonneg _)
      (hasFiniteMulSupport_maxNorm hF) hnon)
    (finprod_nonneg fun v ↦ v.val.nonneg _) (Multiset.prod_nonneg fun x hx ↦ ?_)))
  obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 hx
  exact (archMahler_pos _ _ _).le

end Height

/-- The archimedean absolute values of a number field come from its complex embeddings. -/
theorem archEmbedded_of_numberField (K : Type*) [Field K] [NumberField K] : ArchEmbedded K :=
  fun v hv ↦ by
    obtain ⟨φ, rfl⟩ := NumberField.mem_multisetInfinitePlace.1 hv
    exact ⟨φ, fun x ↦ rfl⟩

section Theorem22

variable {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι} {K : Type} [Field K]
  [AdmissibleAbsValues K] {κ : Type} [Fintype κ] {e e' : ι → ℕ} {d' : κ → ι → ℕ}

/-- **Rémond's Theorem 2.2**, two factors (LNM 1752, Ch. 7): for `deg H_I ≤ r - 1`,
`h(α res_{(e + e', d')}(I)) = h(α res_{(e, d')}(I)) + h(α res_{(e', d')}(I))`. -/
theorem gaussHeight_resForm_sumIndex (hK : ArchEmbedded K) (hb : Function.Surjective b)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsWeightedHomogeneous (multiWeight b))
    (hdim : (hilbertPoly b I).totalDegree ≤ Fintype.card κ) :
    gaussHeight remodelWeight (resForm b K (sumIndex e e' d') I) =
      gaussHeight remodelWeight (resForm b K (leftIndex e d') I) +
        gaussHeight remodelWeight (resForm b K (leftIndex e' d') I) := by
  have hcard : (hilbertPoly b I).totalDegree + 1 ≤ Nat.card (Option κ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option]
    omega
  have hne : ∀ f : Option κ → ι → ℕ, resForm b K f I ≠ 0 := fun f ↦
    resForm_ne_zero hb hI hcard
  obtain ⟨c, hc0, hc⟩ := exists_productMap_resForm_eq (e := e) (e' := e') (d' := d') hb hI hdim
  set F := resForm b K (sumIndex e e' d') I
  set F₁ := resForm b K (leftIndex e d') I
  set F₂ := resForm b K (leftIndex e' d') I
  have harch : ∀ v ∈ archAbsVal (K := K), archMahler remodelWeight v F =
      v c * (archMahler remodelWeight v F₁ * archMahler remodelWeight v F₂) := fun v hv ↦ by
    have h := hK v hv
    rw [archMahler_of h, archMahler_of h, archMahler_of h,
      gaussLogMahler_resForm_sumIndex_of_eq hb hI hdim hc0 hc, exp_add, exp_add,
      exp_log (norm_pos_iff.2 ((map_ne_zero _).2 hc0)), ← h.choose_spec c, mul_assoc]
  have hnon : ∀ v : nonarchAbsVal (K := K), maxNorm v.val F =
      v.val c * (maxNorm v.val F₁ * maxNorm v.val F₂) := fun v ↦ by
    rw [maxNorm_resForm_sumIndex_of_eq hb hI hdim hc (isNonarchimedean _ v.2), mul_assoc]
  have hprod := product_formula (K := K) hc0
  have hF : F ≠ 0 := hne _
  have hF₁ : F₁ ≠ 0 := hne _
  have hF₂ : F₂ ≠ 0 := hne _
  simp only [gaussHeight, hF, hF₁, hF₂, ↓reduceIte]
  rw [← log_mul (mul_pos (Multiset.prod_pos fun _ hx ↦ by
      obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 hx; exact archMahler_pos _ _ _)
      (finprod_maxNorm_pos (hne _))).ne'
    (mul_pos (Multiset.prod_pos fun _ hx ↦ by
      obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 hx; exact archMahler_pos _ _ _)
      (finprod_maxNorm_pos (hne _))).ne',
    Multiset.map_congr rfl harch, Multiset.prod_map_mul, Multiset.prod_map_mul,
    finprod_congr hnon,
    finprod_mul_distrib (f := fun v : nonarchAbsVal (K := K) ↦ v.val c)
      (g := fun v ↦ maxNorm v.val F₁ * maxNorm v.val F₂) (hasFiniteMulSupport hc0)
      (Function.HasFiniteMulSupport.mul (hasFiniteMulSupport_maxNorm hF₁)
        (hasFiniteMulSupport_maxNorm hF₂)),
    finprod_mul_distrib (f := fun v : nonarchAbsVal (K := K) ↦ maxNorm v.val F₁)
      (g := fun v ↦ maxNorm v.val F₂) (hasFiniteMulSupport_maxNorm hF₁)
      (hasFiniteMulSupport_maxNorm hF₂)]
  congr 1
  linear_combination (((archAbsVal.map fun v ↦ archMahler remodelWeight v F₁).prod *
      (archAbsVal.map fun v ↦ archMahler remodelWeight v F₂).prod) *
    ((∏ᶠ v : nonarchAbsVal (K := K), maxNorm v.val F₁) *
      ∏ᶠ v : nonarchAbsVal (K := K), maxNorm v.val F₂)) * hprod

/-- Heights of resultant forms are nonnegative. -/
theorem gaussHeight_resForm_nonneg (hK : ArchEmbedded K) (d : κ → ι → ℕ)
    (I : Ideal (MvPolynomial σ K)) : 0 ≤ gaussHeight remodelWeight (resForm b K d I) :=
  gaussHeight_nonneg hK one_le_norm_remodelWeight _

omit [Fintype σ] [Fintype ι] [DecidableEq ι] [Fintype κ] in
theorem sumIndex_eq_leftIndex : sumIndex e e' d' = leftIndex (e + e') d' :=
  rfl

/-- **Rémond's Theorem 2.2** (LNM 1752, Ch. 7): for `deg H_I ≤ r - 1` and `δ ≠ 0`,
`h(α res_{(δ, d')}(I)) = ∑_i δ_i h(res_{(ε_i, d')}(I))`. -/
theorem gaussHeight_resForm_leftIndex (hK : ArchEmbedded K) (hb : Function.Surjective b)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsWeightedHomogeneous (multiWeight b))
    (hdim : (hilbertPoly b I).totalDegree ≤ Fintype.card κ) {δ : ι → ℕ} (hδ : δ ≠ 0) :
    gaussHeight remodelWeight (resForm b K (leftIndex δ d') I) =
      ∑ i, (δ i : ℝ) *
        gaussHeight remodelWeight (resForm b K (leftIndex (Pi.single i 1) d') I) := by
  obtain ⟨n, hn⟩ : ∃ n, ∑ i, δ i = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing δ with
  | _ n ih =>
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hδ
  by_cases h1 : δ = Pi.single i 1
  · subst h1
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  set δ' := δ - Pi.single i 1
  have hδδ' : δ = Pi.single i 1 + δ' := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [δ', Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
      have : δ j ≠ 0 := hi
      omega
    · simp [δ', hj]
  have hδ' : δ' ≠ 0 := fun h0 ↦ h1 (by rw [hδδ', h0, add_zero])
  have hsum : ∑ j, δ j = ∑ j, δ' j + 1 := by
    conv_lhs => rw [hδδ']
    simp [Finset.sum_add_distrib, add_comm]
  have key := gaussHeight_resForm_sumIndex (e := Pi.single i 1) (e' := δ') (d' := d') hK hb hI hdim
  rw [sumIndex_eq_leftIndex, ← hδδ'] at key
  rw [key, ih _ (by omega) hδ' rfl]
  conv_rhs => rw [hδδ']
  simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  have hs : ∀ H : ι → ℝ, ∑ x, (((Pi.single i 1 : ι → ℕ) x : ℕ) : ℝ) * H x = H i := fun H ↦ by
    simp [Pi.single_apply]
  rw [hs]

end Theorem22

end MvPolynomial

end
end IntervalSource98

-- Upstream file STForMathlib/LinearAlgebra/Matrix/IrreducibleDet.lean
section IntervalSource99
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






-- Used only inside proofs.




/-!
# The generic determinant is irreducible

Over a field `K`, the determinant of the matrix of indeterminates `(X_{ij})` is an irreducible,
hence prime, element of `K[X_{ij}]` (`Matrix.irreducible_det_mvPolynomialX`,
`Matrix.prime_det_mvPolynomialX`).

The proof: the determinant has degree exactly `1` in every variable, so in a factorization
`det = F G` every variable occurs in exactly one factor. No monomial of the determinant contains
two entries of one row or one column; identifying two such variables shows that they occur in
the same factor. Rows and columns connect all entries, so one factor is constant.
-/



open MvPolynomial

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

section CommRing

variable {R : Type*} [CommRing R]

/-- After renaming the variables of the generic determinant by `ρ`, the degree in `v` is at most
`1` if the entries renamed to `v` lie in one row or one column. -/
theorem degreeOf_rename_det_mvPolynomialX_le [Nontrivial R] {V : Type*} (ρ : n × n → V) (v : V)
    (hρ : ∀ p q, ρ p = v → ρ q = v → p.1 = q.1 ∨ p.2 = q.2) :
    degreeOf v (rename ρ (det (mvPolynomialX n n R))) ≤ 1 := by
  classical
  rw [AlgHom.map_det, det_apply']
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
  refine (degreeOf_mul_le _ _ _).trans ?_
  have h1 : ∀ z : ℤ, degreeOf v (z : MvPolynomial V R) = 0 := fun z ↦ by
    rw [← map_intCast (C : R →+* MvPolynomial V R), degreeOf_C]
  rw [h1, zero_add]
  refine (degreeOf_prod_le _ _ _).trans ?_
  simp only [AlgHom.mapMatrix_apply, map_apply, mvPolynomialX_apply, rename_X, degreeOf_X]
  rw [Finset.sum_boole, Nat.cast_id]
  refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  rcases hρ _ _ hi.symm hj.symm with h | h
  · exact σ.injective h
  · exact h

/-- Every entry is a variable of the generic determinant. -/
theorem mem_vars_det_mvPolynomialX [Nontrivial R] (p : n × n) :
    p ∈ vars (det (mvPolynomialX n n R)) := by
  classical
  by_contra hp
  obtain ⟨a, b⟩ := p
  let s : n × n → R := fun q ↦ (Equiv.swap a b).permMatrix R q.1 q.2
  have heq : eval s (det (mvPolynomialX n n R)) =
      eval (Function.update s (a, b) 0) (det (mvPolynomialX n n R)) := by
    refine hom_congr_vars (by ext; simp) (fun q hq _ ↦ ?_) rfl
    have : q ≠ (a, b) := fun h ↦ hp (h ▸ hq)
    simp [Function.update_of_ne this]
  rw [eval_det_mvPolynomialX, eval_det_mvPolynomialX] at heq
  have h1 : det (of fun i j ↦ s (i, j)) = det ((Equiv.swap a b).permMatrix R) := rfl
  rw [h1, det_permutation, det_eq_zero_of_column_eq_zero b fun i ↦ ?_] at heq
  · rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap a b)) with h | h <;>
      simp [h] at heq
  · by_cases hi : i = a
    · simp [hi]
    · have : (i, b) ≠ (a, b) := fun h ↦ hi (Prod.ext_iff.mp h).1
      simp only [of_apply, Function.update_of_ne this, s, Equiv.Perm.permMatrix,
        PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
      rw [ite_eq_right_iff]
      intro h
      exact absurd ((Equiv.swap_apply_eq_iff.mp h).trans (Equiv.swap_apply_right a b)) hi

/-- The generic determinant has degree `1` in every entry. -/
theorem degreeOf_det_mvPolynomialX [Nontrivial R] (p : n × n) :
    degreeOf p (det (mvPolynomialX n n R)) = 1 := by
  refine le_antisymm ?_ (Nat.one_le_iff_ne_zero.mpr
    (mem_vars_iff_degreeOf_ne_zero.mp (mem_vars_det_mvPolynomialX (R := R) p)))
  simpa [rename_id_apply] using degreeOf_rename_det_mvPolynomialX_le (R := R) id p
    (by rintro q r rfl rfl; simp)

end CommRing

variable {K : Type*} [Field K]

/-- In a factorization of the generic determinant, two entries of one row or one column occur
in the same factor. -/
theorem degreeOf_eq_one_of_mul_eq_det {F G : MvPolynomial (n × n) K}
    (hFG : det (mvPolynomialX n n K) = F * G) {v w : n × n} (hvw : v ≠ w)
    (hline : v.1 = w.1 ∨ v.2 = w.2) (hv : degreeOf v F = 1) : degreeOf w F = 1 := by
  classical
  have hP0 := det_mvPolynomialX_ne_zero n K
  have hF0 : F ≠ 0 := left_ne_zero_of_mul (hFG ▸ hP0)
  have hG0 : G ≠ 0 := right_ne_zero_of_mul (hFG ▸ hP0)
  have hsum : ∀ p, degreeOf p F + degreeOf p G = 1 := fun p ↦ by
    rw [← degreeOf_mul_eq hF0 hG0, ← hFG, degreeOf_det_mvPolynomialX]
  by_contra hw
  have hwF : degreeOf w F = 0 := by have := hsum w; omega
  have hvG : degreeOf v G = 0 := by have := hsum v; omega
  have hwG : degreeOf w G = 1 := by have := hsum w; omega
  let ρ : n × n → n × n := Function.update id w v
  have hρw : ρ w = v := by simp [ρ]
  have hρ : ∀ p, p ≠ w → ρ p = p := fun p hp ↦ by simp [ρ, Function.update_of_ne hp]
  -- Identifying `w` with `v` keeps the degree of the determinant in `v` at most `1`.
  have hle := degreeOf_rename_det_mvPolynomialX_le (R := K) ρ v fun p q hp hq ↦ by
    have hvw' : ∀ p, ρ p = v → p = v ∨ p = w := fun p hp ↦ by
      by_cases h : p = w
      · exact Or.inr h
      · exact Or.inl ((hρ p h).symm.trans hp)
    rcases hvw' p hp with rfl | rfl <;> rcases hvw' q hq with rfl | rfl
    · exact Or.inl rfl
    · exact hline
    · exact hline.imp Eq.symm Eq.symm
    · exact Or.inl rfl
  -- `F` does not involve `w`, so the renaming fixes it.
  have hρF : rename ρ F = F := by
    have := hom_congr_vars (f₁ := (rename ρ).toRingHom) (f₂ := RingHom.id _) (p₁ := F)
      (by ext; simp) (fun i hi _ ↦ ?_) rfl
    · simpa using this
    have : i ≠ w := fun h ↦ by
      rw [h, mem_vars_iff_degreeOf_ne_zero] at hi
      exact hi hwF
    simp [hρ i this]
  -- `G` does not involve `v`, so the renaming is injective on its variables.
  have hρG : degreeOf v (rename ρ G) = 1 := by
    obtain ⟨G', rfl⟩ := exists_rename_eq_of_vars_subset_range G (Subtype.val : {p // p ≠ v} → _)
      Subtype.val_injective fun p hp ↦ ⟨⟨p, fun h ↦ by
        rw [h, Finset.mem_coe, mem_vars_iff_degreeOf_ne_zero] at hp
        exact hp hvG⟩, rfl⟩
    have hinj : Function.Injective (ρ ∘ Subtype.val : {p // p ≠ v} → n × n) := by
      rintro ⟨p, hp⟩ ⟨q, hq⟩ h
      simp only [Function.comp_apply] at h
      refine Subtype.ext (show p = q from ?_)
      by_cases hpw : p = w <;> by_cases hqw : q = w
      · exact hpw.trans hqw.symm
      · rw [hpw, hρw, hρ q hqw] at h
        exact absurd h.symm hq
      · rw [hqw, hρw, hρ p hpw] at h
        exact absurd h hp
      · rwa [hρ p hpw, hρ q hqw] at h
    rw [rename_rename]
    have h1 := degreeOf_rename_of_injective (p := G') hinj ⟨w, hvw.symm⟩
    have h2 := degreeOf_rename_of_injective (p := G') Subtype.val_injective ⟨w, hvw.symm⟩
    simp only [Function.comp_apply, hρw] at h1 h2
    rw [h1, ← h2, hwG]
  have hρG0 : rename ρ G ≠ 0 := fun h ↦ by simp [h] at hρG
  rw [hFG, map_mul, degreeOf_mul_eq (by rw [hρF]; exact hF0) hρG0, hρF, hv, hρG] at hle
  omega

/-- **The generic determinant is irreducible** over a field. -/
theorem irreducible_det_mvPolynomialX [Nonempty n] : Irreducible (det (mvPolynomialX n n K)) := by
  classical
  have hP0 := det_mvPolynomialX_ne_zero n K
  obtain ⟨a₀⟩ := ‹Nonempty n›
  refine irreducible_iff.mpr ⟨fun hu ↦ ?_, fun F G hFG ↦ ?_⟩
  · obtain ⟨Q, hQ⟩ := hu.exists_right_inv
    have hQ0 : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ one_ne_zero)
    have h := congrArg totalDegree hQ
    rw [totalDegree_mul_of_isDomain hP0 hQ0, totalDegree_one] at h
    have := degreeOf_le_totalDegree (det (mvPolynomialX n n K)) (a₀, a₀)
    rw [degreeOf_det_mvPolynomialX] at this
    omega
  -- If `F` involves one entry, it involves all of them, and `G` is constant.
  have main : ∀ F G : MvPolynomial (n × n) K, det (mvPolynomialX n n K) = F * G →
      degreeOf (a₀, a₀) F = 1 → IsUnit G := by
    intro F G hFG h₀
    have hF0 : F ≠ 0 := left_ne_zero_of_mul (hFG ▸ hP0)
    have hG0 : G ≠ 0 := right_ne_zero_of_mul (hFG ▸ hP0)
    have hrow : ∀ b, degreeOf (a₀, b) F = 1 := fun b ↦ by
      by_cases hb : b = a₀
      · rwa [hb]
      · exact degreeOf_eq_one_of_mul_eq_det (v := (a₀, a₀)) (w := (a₀, b)) hFG
          (by simp [Ne.symm hb]) (Or.inl rfl) h₀
    have hall : ∀ p : n × n, degreeOf p G = 0 := fun ⟨a, b⟩ ↦ by
      have hF : degreeOf (a, b) F = 1 := by
        by_cases ha : a = a₀
        · rw [ha]
          exact hrow b
        · exact degreeOf_eq_one_of_mul_eq_det (v := (a₀, b)) (w := (a, b)) hFG
            (by simp [Ne.symm ha]) (Or.inr rfl) (hrow b)
      have := degreeOf_mul_eq hF0 hG0 (n := (a, b))
      rw [← hFG, degreeOf_det_mvPolynomialX, hF] at this
      omega
    have hdeg : G.totalDegree = 0 := (totalDegree_eq_zero_iff _ G).mpr fun m hm p ↦
      Nat.le_zero.mp ((monomial_le_degreeOf p hm).trans (hall p).le)
    rw [totalDegree_eq_zero_iff_eq_C] at hdeg
    rw [hdeg] at hG0 ⊢
    exact (Ne.isUnit fun h ↦ hG0 (by rw [h, map_zero])).map C
  have hF0 : F ≠ 0 := left_ne_zero_of_mul (hFG ▸ hP0)
  have hG0 : G ≠ 0 := right_ne_zero_of_mul (hFG ▸ hP0)
  have := degreeOf_mul_eq hF0 hG0 (n := (a₀, a₀))
  rw [← hFG, degreeOf_det_mvPolynomialX] at this
  by_cases h : degreeOf (a₀, a₀) F = 1
  · exact Or.inr (main F G hFG h)
  · exact Or.inl (main G F (hFG.trans (mul_comm F G)) (by omega))

/-- **The generic determinant is prime** over a field. -/
theorem prime_det_mvPolynomialX [Nonempty n] : Prime (det (mvPolynomialX n n K)) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp irreducible_det_mvPolynomialX

end Matrix

end
end IntervalSource99

-- Upstream file STForMathlib/RingTheory/MvPolynomial/ResultantSpace.lean
section IntervalSource100
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.






/-!
# The resultant forms of the whole space

G. Rémond's Lemma 3.7 (*Élimination multihomogène*, Chapter 5 of Nesterenko–Philippon (eds.),
*Introduction to algebraic independence theory*, LNM 1752 (2001)) for linear forms: the
resultant form of the zero ideal of `ℙ^{n_1} × ⋯ × ℙ^{n_q}` with `n_i` generic linear forms in
the block `i ≠ j` and `n_j + 1` in the block `j` is the determinant of the coefficients of the
forms of the block `j`. These are the resultant forms entering the height of `ℙ` (LNM 1752,
Ch. 7, §2.3).

Rémond compares zero sets over an algebraic closure. Here: the determinant `D` lies in the
eliminant ideal (Cramer's rule), so `res ∣ D^N` (`Module.exists_charForm_dvd_pow`); `D` is
prime (`Matrix.prime_det_mvPolynomialX`), and `res` has degree `1` in the coefficients of one
form of the block `j` (Prop. 3.4, with the iterated differences of the Hilbert polynomial
`∏_i C(T_i + n_i, n_i)` computed by Pascal's rule).

## Main statements

* `MvPolynomial.diffPoly_binomProd`: `Δ_{ε_{i_1}} ⋯ Δ_{ε_{i_s}} ∏_i C(T_i + c_i, c_i)`.
* `MvPolynomial.C_det_linMatrix_mul_X_mem`, `MvPolynomial.det_linMatrix_mem_elimIdeal`: Cramer's
  rule for generic linear forms.
* `MvPolynomial.associated_resForm_bot`: **Rémond's Lemma 3.7** for linear forms.
* `MvPolynomial.isUnit_resForm_bot`: the resultant form is a unit for all other distributions
  of the linear forms over the blocks.
-/



open scoped Finset Matrix

namespace MvPolynomial

section Binom

variable {ι : Type*}

theorem eval_binomPoly_eq (n : ℕ) (i : ι) (x : ι → ℚ) :
    eval x (binomPoly n i) = (n.factorial : ℚ)⁻¹ * (ascPochhammer ℚ n).eval (x i + 1) := by
  have hev : ∀ q : Polynomial ℚ, eval x (Polynomial.aeval (X i + 1) q) = q.eval (x i + 1) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n a => simp
  rw [binomPoly, map_mul, eval_C, hev]

@[simp]
theorem binomPoly_zero (i : ι) : binomPoly 0 i = 1 := by
  simp [binomPoly]

theorem shiftPoly_one (a : ι → ℕ) : shiftPoly a 1 = 1 :=
  map_one _

theorem shiftPoly_prod {τ : Type*} (a : ι → ℕ) (s : Finset τ) (P : τ → MvPolynomial ι ℚ) :
    shiftPoly a (∏ t ∈ s, P t) = ∏ t ∈ s, shiftPoly a (P t) :=
  map_prod (aeval fun i ↦ X i - C (a i : ℚ)) _ _

/-- **Pascal's rule** `C(T + n + 1, n + 1) - C(T + n, n + 1) = C(T + n, n)`. -/
theorem sub_shiftPoly_binomPoly_succ [DecidableEq ι] (n : ℕ) (i : ι) :
    binomPoly (n + 1) i - shiftPoly (Pi.single i 1) (binomPoly (n + 1) i) = binomPoly n i := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [map_sub, eval_shiftPoly, eval_binomPoly_eq, eval_binomPoly_eq, eval_binomPoly_eq]
  simp only [Pi.single_eq_same, Nat.cast_one, sub_add_cancel]
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem shiftPoly_binomPoly_of_ne [DecidableEq ι] {i j : ι} (h : j ≠ i) (n : ℕ) :
    shiftPoly (Pi.single i 1) (binomPoly n j) = binomPoly n j := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [eval_shiftPoly, eval_binomPoly_eq, eval_binomPoly_eq, Pi.single_eq_of_ne h]
  simp

variable [Fintype ι]

/-- The polynomial `∏_i C(T_i + c_i, c_i)`. -/
noncomputable def binomProd (c : ι → ℕ) : MvPolynomial ι ℚ :=
  ∏ i, binomPoly (c i) i

@[simp]
theorem binomProd_zero : binomProd (0 : ι → ℕ) = 1 := by
  simp [binomProd]

theorem sub_shiftPoly_binomProd [DecidableEq ι] (c : ι → ℕ) (i : ι) :
    binomProd c - shiftPoly (Pi.single i 1) (binomProd c) =
      if c i = 0 then 0 else binomProd (Function.update c i (c i - 1)) := by
  have hsplit : ∀ c' : ι → ℕ, binomProd c' =
      binomPoly (c' i) i * ∏ j ∈ Finset.univ.erase i, binomPoly (c' j) j :=
    fun c' ↦ (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hrest : shiftPoly (Pi.single i 1) (∏ j ∈ Finset.univ.erase i, binomPoly (c j) j) =
      ∏ j ∈ Finset.univ.erase i, binomPoly (c j) j := by
    rw [shiftPoly_prod]
    exact Finset.prod_congr rfl fun j hj ↦ shiftPoly_binomPoly_of_ne (Finset.ne_of_mem_erase hj) _
  rw [hsplit c, shiftPoly_mul, hrest, ← sub_mul]
  split_ifs with h
  · rw [h, binomPoly_zero, shiftPoly_one, sub_self, zero_mul]
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h
    rw [hsplit, Function.update_self, hn, sub_shiftPoly_binomPoly_succ, Nat.succ_sub_one]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- **Iterated differences of `∏_i C(T_i + c_i, c_i)`** along unit vectors: each `Δ_{ε_i}`
lowers `c_i` by one, and the result is `0` once some `c_i` would become negative. -/
theorem diffPoly_binomProd [DecidableEq ι] {κ : Type*} {d : κ → ι → ℕ} {τ : κ → ι}
    (hd : ∀ l, d l = Pi.single (τ l) 1) (s : Finset κ) (c : ι → ℕ) :
    diffPoly d s (binomProd c) =
      if ∀ i, #{l ∈ s | τ l = i} ≤ c i then binomProd (fun i ↦ c i - #{l ∈ s | τ l = i})
      else 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | insert a s ha ih =>
    have hcnt : ∀ i, #{l ∈ insert a s | τ l = i} =
        #{l ∈ s | τ l = i} + if τ a = i then 1 else 0 := by
      intro i
      rw [Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp [ha])]
      · rfl
    rw [diffPoly_insert d ha, hd, sub_shiftPoly_binomProd]
    split_ifs with h0 h1 h1
    · rw [diffPoly_zero]
      have := h1 (τ a)
      rw [hcnt, h0] at this
      simp at this
    · rw [diffPoly_zero]
    · rw [ih]
      have key : ∀ i, (#{l ∈ s | τ l = i} ≤ Function.update c (τ a) (c (τ a) - 1) i ↔
          #{l ∈ insert a s | τ l = i} ≤ c i) ∧
          Function.update c (τ a) (c (τ a) - 1) i - #{l ∈ s | τ l = i} =
            c i - #{l ∈ insert a s | τ l = i} := fun i ↦ by
        rw [hcnt]
        by_cases hi : i = τ a
        · subst hi
          simp only [Function.update_self, ↓reduceIte]
          omega
        · simp [Function.update_of_ne hi, Ne.symm hi]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (fun i ↦ (key i).1.mpr (h1 i)) h]
      exact congrArg binomProd (_root_.funext fun i ↦ (key i).2)
    · rw [ih, ite_eq_right_iff]
      intro h
      refine absurd (fun i ↦ ?_) h1
      have key : #{l ∈ s | τ l = i} ≤ Function.update c (τ a) (c (τ a) - 1) i := h i
      rw [hcnt]
      by_cases hi : i = τ a
      · subst hi
        simp only [Function.update_self] at key
        simp only [↓reduceIte]
        omega
      · simpa [Function.update_of_ne hi, Ne.symm hi] using key

end Binom

section Rename

variable {σ τ R : Type*} [CommRing R]

/-- Renaming the variables injectively preserves primality. -/
theorem prime_rename_of_injective {f : σ → τ} (hf : Function.Injective f)
    {p : MvPolynomial σ R} (hp : Prime p) : Prime (rename f p) := by
  let e := Equiv.ofInjective f hf
  have : rename f p = rename ((↑) : Set.range f → τ) (rename e p) := by
    rw [rename_rename]
    rfl
  rw [this, prime_rename_iff]
  exact (MulEquiv.prime_iff (renameEquiv R e).toMulEquiv).mpr hp

end Rename

section Weighted

variable {σ R : Type*} [CommRing R] {w : σ → ℕ}

/-- **A determinant whose `i`-th row consists of forms of degree `r i`** is a form of degree
`∑ i, r i`. -/
theorem _root_.Matrix.isWeightedHomogeneous_det_of_row {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ R)) (r : n → ℕ)
    (h : ∀ i j, IsWeightedHomogeneous w (M i j) (r i)) :
    IsWeightedHomogeneous w M.det (∑ i, r i) := by
  rw [Matrix.det_apply]
  refine IsWeightedHomogeneous.sum _ _ _ fun τ _ ↦ ?_
  have := IsWeightedHomogeneous.prod Finset.univ (fun i ↦ M (τ i) i) (fun i ↦ r (τ i))
    fun i _ ↦ h _ _
  rw [Equiv.sum_comp τ r] at this
  rw [Units.smul_def]
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).mp
    (zsmul_mem ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr this) _)

end Weighted

section Linear

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι}

/-- The monomials of multidegree `ε_j` are the variables of the `j`-th block. -/
theorem mem_blockMonomials_single {j : ι} {m : σ →₀ ℕ} :
    m ∈ blockMonomials b (Pi.single j 1) ↔ ∃ t, b t = j ∧ m = Finsupp.single t 1 := by
  classical
  rw [mem_blockMonomials]
  constructor
  · intro h
    have hsum : m.sum (fun _ n ↦ n) = 1 := by
      have h1 := congrArg (fun f ↦ ∑ i, f i) h
      simp only [weight_multiWeight_apply, Finset.sum_fiberwise, Finset.sum_pi_single',
        Finset.mem_univ, ↓reduceIte] at h1
      rwa [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    obtain ⟨t, rfl⟩ := (Finsupp.sum_eq_one_iff m).mp hsum
    refine ⟨t, ?_, rfl⟩
    have h2 := congrFun h (b t)
    rw [Finsupp.weight_single, one_smul, multiWeight, Pi.single_eq_same] at h2
    by_contra hne
    rw [Pi.single_eq_of_ne hne] at h2
    exact one_ne_zero h2
  · rintro ⟨t, rfl, rfl⟩
    rw [Finsupp.weight_single, one_smul, multiWeight]

variable {κ : Type*} {d : κ → ι → ℕ} {τ : κ → ι}

/-- The coefficient `u^{(l)}_s` of `X_s` in a generic linear form `U_l`. -/
noncomputable def linVar (hd : ∀ l, d l = Pi.single (τ l) 1) (l : κ) (s : σ) (hs : b s = τ l) :
    GenericVar b d :=
  ⟨l, ⟨Finsupp.single s 1, by rw [hd, mem_blockMonomials_single]; exact ⟨s, hs, rfl⟩⟩⟩

variable (K : Type*) [CommRing K]

/-- A generic linear form `U_l = ∑_t u^{(l)}_t X_t` in the variables of the `j`-th block. -/
theorem genericForm_eq_sum (hd : ∀ l, d l = Pi.single (τ l) 1) {j : ι} {l : κ} (hl : τ l = j) :
    genericForm K b d l =
      ∑ t : {s // b s = j}, C (X (linVar hd l (t : σ) (t.2.trans hl.symm))) * X (t : σ) := by
  rw [genericForm]
  symm
  refine Fintype.sum_bijective
    (fun t : {s // b s = j} ↦ (⟨Finsupp.single (t : σ) 1, by
      rw [hd, hl, mem_blockMonomials_single]; exact ⟨t, t.2, rfl⟩⟩ : blockMonomials b (d l)))
    ⟨fun t t' h ↦ ?_, fun m ↦ ?_⟩ _ _ fun t ↦ ?_
  · exact Subtype.ext (Finsupp.single_left_injective one_ne_zero (congrArg Subtype.val h))
  · have hm : (m : σ →₀ ℕ) ∈ blockMonomials b (Pi.single j 1) := by
      rw [← hl, ← hd]
      exact m.2
    rw [mem_blockMonomials_single] at hm
    obtain ⟨t, ht, hmt⟩ := hm
    exact ⟨⟨t, ht⟩, Subtype.ext hmt.symm⟩
  · rw [C_mul_X_eq_monomial]
    rfl

variable [DecidableEq σ]

/-- The matrix `(u^{(e s)}_t)_{s, t}` of the generic linear forms `U_l` with `τ l = j`, indexed
by the variables of the `j`-th block through `e`. -/
noncomputable def linMatrix (hd : ∀ l, d l = Pi.single (τ l) 1) {j : ι}
    (e : {s // b s = j} ≃ {l // τ l = j}) :
    Matrix {s // b s = j} {s // b s = j} (MvPolynomial (GenericVar b d) K) :=
  Matrix.of fun s t ↦ X (linVar hd (e s) (t : σ) (t.2.trans (e s).2.symm))

/-- **Cramer's rule**: `det (u^{(l)}_t) X_t` is a combination of the generic linear forms. -/
theorem C_det_linMatrix_mul_X_mem (hd : ∀ l, d l = Pi.single (τ l) 1) {j : ι}
    (e : {s // b s = j} ≃ {l // τ l = j}) (t : {s // b s = j}) :
    C (linMatrix K hd e).det * X (t : σ) ∈ Ideal.span (Set.range (genericForm K b d)) := by
  classical
  let A := (linMatrix K hd e).map
    (C : MvPolynomial (GenericVar b d) K →+* MvPolynomial σ (MvPolynomial (GenericVar b d) K))
  let x : {s // b s = j} → MvPolynomial σ (MvPolynomial (GenericVar b d) K) := fun t ↦ X t
  have hU : ∀ s, (A *ᵥ x) s = genericForm K b d (e s) := fun s ↦ by
    rw [genericForm_eq_sum K hd (e s).2]
    simp [A, x, Matrix.mulVec, dotProduct, linMatrix]
  have key : (A.adjugate *ᵥ (A *ᵥ x)) t = C (linMatrix K hd e).det * X (t : σ) := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul, RingHom.map_det]
    rfl
  rw [← key, show A *ᵥ x = fun s ↦ genericForm K b d (e s) from _root_.funext hU]
  simp only [Matrix.mulVec, dotProduct]
  exact Ideal.sum_mem _ fun s _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨e s, rfl⟩)

/-- `det (u^{(l)}_t)` lies in the eliminant ideal of every ideal. -/
theorem det_linMatrix_mem_elimIdeal (hd : ∀ l, d l = Pi.single (τ l) 1) {j : ι}
    (e : {s // b s = j} ≃ {l // τ l = j}) (I : Ideal (MvPolynomial σ K)) :
    (linMatrix K hd e).det ∈ elimIdeal K b d I := by
  classical
  set D := (linMatrix K hd e).det
  rw [mem_elimIdeal]
  refine ⟨1, fun g hg ↦ ?_⟩
  rw [pow_one] at hg
  have hmem : g * C D ∈ irrelevantIdeal _ b * Ideal.span {C D} :=
    Ideal.mul_mem_mul hg (Ideal.mem_span_singleton_self _)
  refine (?_ : irrelevantIdeal _ b * Ideal.span {C D} ≤ genericIdeal K b d I) hmem
  rw [irrelevantIdeal, Ideal.span_mul_span, Ideal.span_le]
  rintro _ ⟨_, ⟨c, hc, rfl⟩, _, hD, rfl⟩
  rw [Set.mem_singleton_iff] at hD
  subst hD
  have hw := congrFun (mem_blockMonomials.mp (Finset.mem_coe.mp hc)) j
  rw [weight_multiWeight_apply, Pi.one_apply] at hw
  obtain ⟨t, ht, hct⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by omega : ∑ s with b s = j, c s ≠ 0)
  have hle : Finsupp.single t 1 ≤ c := by
    rw [Finsupp.single_le_iff]
    omega
  have hc' : monomial c (1 : MvPolynomial (GenericVar b d) K) =
      monomial (c - Finsupp.single t 1) 1 * X t := by
    rw [X, monomial_mul_monomial, one_mul, tsub_add_cancel_of_le hle]
  change monomial c 1 * C D ∈ _
  rw [hc', mul_assoc, mul_comm (X t)]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_sup_right
    (C_det_linMatrix_mul_X_mem K hd e ⟨t, (Finset.mem_filter.mp ht).2⟩))

/-- `det (u^{(e s)}_t)` is a form of degree `1` in the coefficients of each `U_l`, `τ l = j`. -/
theorem isWeightedHomogeneous_det_linMatrix (hd : ∀ l, d l = Pi.single (τ l) 1) {j : ι}
    (e : {s // b s = j} ≃ {l // τ l = j}) (s₀ : {s // b s = j}) :
    IsWeightedHomogeneous (groupWeight b d (e s₀ : κ)) (linMatrix K hd e).det 1 := by
  classical
  have := Matrix.isWeightedHomogeneous_det_of_row (w := groupWeight b d (e s₀ : κ))
    (linMatrix K hd e) (fun s ↦ if s = s₀ then 1 else 0) fun s t ↦ ?_
  · simpa using this
  · rw [show linMatrix K hd e s t = X (linVar hd (e s) (t : σ) (t.2.trans (e s).2.symm)) from rfl]
    convert isWeightedHomogeneous_X K (groupWeight b d (e s₀ : κ)) _ using 1
    unfold groupWeight linVar
    simp only [Subtype.val_inj, e.injective.eq_iff]

end Linear

section Prime

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] [DecidableEq σ] {b : σ → ι}
  {κ : Type*} {d : κ → ι → ℕ} {τ : κ → ι} {K : Type*} [Field K]

/-- `det (u^{(e s)}_t)` is prime. -/
theorem prime_det_linMatrix (hd : ∀ l, d l = Pi.single (τ l) 1) {j : ι}
    (e : {s // b s = j} ≃ {l // τ l = j}) [Nonempty {s // b s = j}] :
    Prime (linMatrix K hd e).det := by
  let φ : {s // b s = j} × {s // b s = j} → GenericVar b d := fun p ↦
    linVar hd (e p.1) (p.2 : σ) (p.2.2.trans (e p.1).2.symm)
  have hφ : Function.Injective φ := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ h
    simp only [φ, linVar, Sigma.mk.inj_iff] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl : s = s' := e.injective (Subtype.ext h1)
    have := congrArg Subtype.val (eq_of_heq h2)
    exact Prod.ext rfl (Subtype.ext (Finsupp.single_left_injective one_ne_zero this))
  have : (linMatrix K hd e).det = rename φ (Matrix.mvPolynomialX _ _ K).det := by
    rw [AlgHom.map_det]
    congr 1
    ext s t
    simp [linMatrix, φ]
  rw [this]
  exact prime_rename_of_injective hφ Matrix.prime_det_mvPolynomialX

end Prime

section Main

universe u

variable {σ ι : Type u} [Fintype σ] [Fintype ι] [DecidableEq ι] [DecidableEq σ] {b : σ → ι}
  {K : Type u} [Field K] {κ : Type u} [Fintype κ] {d : κ → ι → ℕ} {τ : κ → ι}

/-- **Rémond's Lemma 3.7 for linear forms** (LNM 1752, Ch. 5): let all generic forms be
linear, `U_l` in the `τ l`-th block, with `n_i` forms in the block `i ≠ j` of `n_i + 1`
variables and `n_j + 1` forms in the block `j`. Then the resultant form of the whole space
`ℙ^{n_1} × ⋯ × ℙ^{n_q}` is the determinant of the coefficients of the forms of the block
`j`. -/
theorem associated_resForm_bot (hb : Function.Surjective b) (hd : ∀ l, d l = Pi.single (τ l) 1)
    {j : ι} (e : {s // b s = j} ≃ {l // τ l = j})
    (hcard : ∀ i ≠ j, #{l | τ l = i} + 1 = #{s | b s = i}) :
    Associated (resForm b K d ⊥) (linMatrix K hd e).det := by
  classical
  obtain ⟨s₀, hs₀⟩ := hb j
  let t₀ : {s // b s = j} := ⟨s₀, hs₀⟩
  have : Nonempty {s // b s = j} := ⟨t₀⟩
  set l₀ : κ := (e t₀ : κ)
  have hl₀ : τ l₀ = j := (e t₀).2
  have hcardj : #{l | τ l = j} = #{s | b s = j} := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact (Fintype.card_congr e).symm
  have hpos : 1 ≤ #{s | b s = j} := Finset.card_pos.mpr ⟨s₀, by simp [hs₀]⟩
  have hcnt : ∀ i, #{l ∈ Finset.univ.erase l₀ | τ l = i} = #{s | b s = i} - 1 := by
    intro i
    rw [Finset.filter_erase]
    by_cases hi : i = j
    · subst hi
      rw [Finset.card_erase_of_mem (by simp [hl₀]), hcardj]
    · rw [Finset.erase_eq_of_notMem (by simp [hl₀, Ne.symm hi]), ← hcard i hi]
      omega
  have hdeg : (hilbertPoly (K := K) b ⊥).totalDegree + 1 ≤ Fintype.card κ := by
    rw [hilbertPoly_bot hb]
    have h1 : (blockCountPoly b).totalDegree ≤ ∑ i, (#{s | b s = i} - 1) :=
      (totalDegree_finsetProd _ _).trans
        (Finset.sum_le_sum fun i _ ↦ totalDegree_binomPoly_le _ _)
    have h2 : Fintype.card κ = ∑ i, #{l | τ l = i} := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
    have h3 : ∑ i, #{l | τ l = i} = ∑ i, (#{s | b s = i} - 1) + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        Finset.sum_congr rfl fun i hi ↦ (show #{l | τ l = i} = #{s | b s = i} - 1 by
          have := hcard i (Finset.ne_of_mem_erase hi); omega), hcardj]
      omega
    omega
  -- The degree in the coefficients of `U_{l₀}` is `1` (Prop. 3.4).
  obtain ⟨n₀, hn₀, hhom⟩ := exists_isWeightedHomogeneous_resForm (K := K) (d := d) hb l₀
    (isWeightedHomogeneous_bot _) hdeg
  have hcond : ∀ i, #{l ∈ Finset.univ.erase l₀ | τ l = i} ≤ #{s | b s = i} - 1 :=
    fun i ↦ (hcnt i).le
  have hB : blockCountPoly b = binomProd (fun i ↦ #{s | b s = i} - 1) := rfl
  rw [hilbertPoly_bot hb, hB, diffPoly_binomProd hd,
    ite_eq_left_iff.mpr fun h ↦ absurd hcond h] at hn₀
  simp only [hcnt, Nat.sub_self] at hn₀
  rw [show (fun _ : ι ↦ (0 : ℕ)) = 0 from rfl, binomProd_zero,
    AddMonoidAlgebra.coeff_one_zero] at hn₀
  have hn1 : n₀ = 1 := by exact_mod_cast hn₀
  -- `res` divides a power of the prime `det`.
  obtain ⟨k₀, hk₀⟩ := exists_elimIdeal_le_annihilator (b := b) (K := K) (d := d)
    (⊥ : Ideal (MvPolynomial σ K))
  have hdim : (hilbertPoly (K := K) b ⊥).totalDegree + 1 ≤ Nat.card κ := by
    rwa [Nat.card_eq_fintype_card]
  obtain ⟨⟨k₁, hk₁⟩, -⟩ := associated_resForm_prod (d := d) hb (isWeightedHomogeneous_bot _) hdim
  obtain ⟨N, hN⟩ := Module.exists_charForm_dvd_pow
    (hk₀ (k₀ ⊔ k₁) le_sup_left (det_linMatrix_mem_elimIdeal K hd e ⊥))
  have hdvd := (hk₁ (k₀ ⊔ k₁) le_sup_right).symm.dvd.trans hN
  obtain ⟨m, -, hm⟩ := (dvd_prime_pow (prime_det_linMatrix hd e) N).mp hdvd
  -- Comparing degrees in `u^{(l₀)}` gives `m = 1`.
  have hres := hm.isWeightedHomogeneous ((isWeightedHomogeneous_det_linMatrix K hd e t₀).pow m)
  have h0 := resForm_ne_zero (d := d) (K := K) hb (isWeightedHomogeneous_bot _) hdim
  have := hhom.inj_right h0 hres
  rw [hn1, smul_eq_mul, mul_one] at this
  rwa [← this, pow_one] at hm

omit [DecidableEq σ] in
/-- **Rémond's Lemma 3.7, degenerate case**: with linear forms, if for every form `U_{l₀}` some
block `i` of `n_i + 1` variables still carries at least `n_i + 1` of the other forms, the
resultant form of the whole space is a unit. -/
theorem isUnit_resForm_bot [DecidableEq κ] (hb : Function.Surjective b)
    (hd : ∀ l, d l = Pi.single (τ l) 1)
    (hκ : ∑ i, (#{s | b s = i} - 1) + 1 ≤ Fintype.card κ)
    (h : ∀ l₀, ∃ i, #{s | b s = i} ≤ #{l ∈ Finset.univ.erase l₀ | τ l = i}) :
    IsUnit (resForm b K d ⊥) := by
  classical
  have hdeg : (hilbertPoly (K := K) b ⊥).totalDegree + 1 ≤ Fintype.card κ := by
    rw [hilbertPoly_bot hb]
    have := (totalDegree_finsetProd (Finset.univ : Finset ι) _).trans
      (Finset.sum_le_sum fun i _ ↦ totalDegree_binomPoly_le (#{s | b s = i} - 1) i)
    exact (Nat.add_le_add_right this 1).trans hκ
  have hzero : ∀ l₀, IsWeightedHomogeneous (groupWeight b d l₀) (resForm b K d ⊥) 0 := by
    intro l₀
    obtain ⟨n₀, hn₀, hhom⟩ := exists_isWeightedHomogeneous_resForm (K := K) (d := d) hb l₀
      (isWeightedHomogeneous_bot _) hdeg
    obtain ⟨i, hi⟩ := h l₀
    have hpos : 1 ≤ #{s | b s = i} := by
      obtain ⟨s, hs⟩ := hb i
      exact Finset.card_pos.mpr ⟨s, by simp [hs]⟩
    have hB : blockCountPoly b = binomProd (fun i ↦ #{s | b s = i} - 1) := rfl
    rw [hilbertPoly_bot hb, hB, diffPoly_binomProd hd,
      ite_eq_right_iff.mpr fun h ↦ absurd (h i) (by omega)] at hn₀
    have hn : (n₀ : ℚ) = 0 := by simpa using hn₀
    rwa [show n₀ = 0 by exact_mod_cast hn] at hhom
  have h0 : resForm b K d ⊥ ≠ 0 := resForm_ne_zero (d := d) (K := K) hb
    (isWeightedHomogeneous_bot _) (by rwa [Nat.card_eq_fintype_card])
  have hhom := isHomogeneous_of_forall_groupWeight hzero
  simp only [Finset.sum_const_zero] at hhom
  have hC := totalDegree_eq_zero_iff_eq_C.mp (hhom.totalDegree h0)
  rw [hC] at h0 ⊢
  exact (Ne.isUnit fun h ↦ h0 (by rw [h, map_zero])).map C

end Main

end MvPolynomial

end
end IntervalSource100

-- Upstream file STForMathlib/RingTheory/MvPolynomial/WeightedAeval.lean
section IntervalSource101
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# Weighted homogeneity under substitution

If `φ` is weighted homogeneous of degree `m` for the weights `w`, and every `g i` is weighted
homogeneous of degree `w i` for the weights `w'`, then `φ(g)` is weighted homogeneous of degree
`m` for `w'` (`MvPolynomial.IsWeightedHomogeneous.aeval_of_algebra`, for any `R`-algebra `S`).
Special cases: `map`, `rename`.
-/



namespace MvPolynomial

variable {R S σ τ : Type*} [CommSemiring R] [CommSemiring S]

theorem IsWeightedHomogeneous.aeval_of_algebra [Algebra R S] {w : σ → ℕ} {w' : τ → ℕ}
    {φ : MvPolynomial σ R} {m : ℕ} (hφ : IsWeightedHomogeneous w φ m)
    (g : σ → MvPolynomial τ S) (hg : ∀ i, IsWeightedHomogeneous w' (g i) (w i)) :
    IsWeightedHomogeneous w' (MvPolynomial.aeval g φ) m := by
  rw [aeval_def, eval₂_eq]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd ↦ ?_
  rw [← zero_add m]
  refine (isWeightedHomogeneous_C w' _).mul ?_
  have hw : ∑ i ∈ d.support, d i * w i = m := by
    rw [← hφ (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum]
    simp [mul_comm]
  rw [← hw]
  exact IsWeightedHomogeneous.prod _ _ _ fun i _ ↦ by
    simpa [smul_eq_mul] using (hg i).pow (d i)

theorem IsWeightedHomogeneous.map {w : σ → ℕ} {φ : MvPolynomial σ R} {m : ℕ}
    (hφ : IsWeightedHomogeneous w φ m) (f : R →+* S) :
    IsWeightedHomogeneous w (MvPolynomial.map f φ) m := fun d hd ↦
  hφ fun h0 ↦ hd (by rw [coeff_map, h0, map_zero])

theorem IsWeightedHomogeneous.rename {w : σ → ℕ} {w' : τ → ℕ} {f : σ → τ}
    (hf : ∀ i, w' (f i) = w i) {φ : MvPolynomial σ R} {m : ℕ}
    (hφ : IsWeightedHomogeneous w φ m) :
    IsWeightedHomogeneous w' (MvPolynomial.rename f φ) m := by
  rw [rename_eq_aeval]
  exact hφ.aeval_of_algebra _ fun i ↦ hf i ▸ isWeightedHomogeneous_X R w' (f i)

end MvPolynomial

end
end IntervalSource101

-- Upstream file STForMathlib/RingTheory/MvPolynomial/ResultantPoint.lean
section IntervalSource102
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






-- Used only inside proofs.



/-!
# Resultant forms of ideals over a point

Let the projection of `V(I)` to the block `h` be a point `P`, i.e. `I` contains the
`P_s X_t - P_t X_s` (`b s = b t = h`). If the first generic form is linear in the block `h`, then
`res_d(I)` is `(u · P)^D g` up to a constant, with `u · P = ∑_{b s = h} P_s u_s` and `g` free of
the first form (Rémond, LNM 1752, Ch. 7: "la forme résultante est `λ (u · P)^D`"; Evertse 1995,
§5, p. 247).

Specializing all forms but the first into an algebraically closed field, `res_d(I)` becomes
`c ∏_j U(z_j)` (`MvPolynomial.exists_specEval_resForm_eq`). Every zero of a factor `U(z_j)` is a
zero of `U(x)` for some zero `x` of `I` (`MvPolynomial.exists_zero_of_eval_specEval_resForm`),
and those are proportional to `P` in the block `h`; so each `U(z_j)` is proportional to `u · P`.

## Main results

* `MvPolynomial.exists_zero_of_eval_specEval_resForm`: the zeros of the specialized resultant
  form.
* `MvPolynomial.exists_specEval_resForm_eq_C_mul_pow`: the specialization is `c (u · P)^D`.
-/



namespace MvPolynomial

section Linear

variable {M L : Type*} [Fintype M] [Field L]

/-- Two linear forms such that `ℓ₁ = 0 ⇒ ℓ₂ = 0` are proportional. -/
theorem exists_eq_smul_of_forall_sum_eq_zero {α β : M → L} (hα : α ≠ 0)
    (h : ∀ a : M → L, ∑ m, a m * α m = 0 → ∑ m, a m * β m = 0) : ∃ μ : L, β = μ • α := by
  classical
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.1 hα
  refine ⟨β m₀ / α m₀, _root_.funext fun m ↦ ?_⟩
  have key := h (Pi.single m (α m₀) - Pi.single m₀ (α m)) (by
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring)
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at key
  have hm : α m₀ ≠ 0 := hm₀
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hm]
  linear_combination key

end Linear

section PointForm

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι} {L : Type*} [Field L]

theorem eval_pointForm_eq_sum (e : ι → ℕ) (x : σ → L)
    (a : GenericVar b (fun _ : Unit ↦ e) → L) :
    eval a (pointForm b e x) =
      ∑ m : blockMonomials b e, a ⟨(), m⟩ * ∏ s, x s ^ (m : σ →₀ ℕ) s := by
  simp [pointForm_eq, mul_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem prod_pow_single_one (x : σ → L) (t : σ) :
    ∏ s, x s ^ (Finsupp.single t 1 : σ →₀ ℕ) s = x t := by
  classical
  rw [Finset.prod_eq_single t (fun s _ hs ↦ by simp [Ne.symm hs])
    (by simp)]
  simp

end PointForm

section Point

universe u

variable {σ ι : Type u} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι}
  {K : Type u} [Field K] {κ : Type u} [Finite κ] {d : Option κ → ι → ℕ}
  {L : Type u} [Field L] [IsAlgClosed L]

/-- **The zeros of a specialized resultant form**: if `res_d(I)` vanishes after specializing the
forms `U_l` (`l ≠ none`) at `y` and the first one at `a`, then `U(x)(a) = 0` for a zero `x` of
`I`, nonzero in every block. -/
theorem exists_zero_of_eval_specEval_resForm (hb : Function.Surjective b)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsWeightedHomogeneous (multiWeight b))
    (hdim : (hilbertPoly b I).totalDegree + 1 ≤ Nat.card (Option κ)) (φ : K →+* L)
    (y : GenericVar b (fun l : κ ↦ d (some l)) → L) (a : GenericVar b (fun _ : Unit ↦ d none) → L)
    (h : eval a (specEval b φ y (resForm b K d I)) = 0) :
    ∃ x : σ → L, (∀ i, ∃ s, b s = i ∧ x s ≠ 0) ∧ (∀ p ∈ I, eval x (map φ p) = 0) ∧
      eval a (pointForm b (d none) x) = 0 := by
  classical
  set ψ : MvPolynomial (GenericVar b d) K →+* L := (eval a).comp (specEval b φ y)
  obtain ⟨-, S, ℓ, hS, -, hassoc⟩ := associated_resForm_prod (d := d) hb hI hdim
  have h0 : ψ (∏ 𝔭 ∈ S, resForm b K d 𝔭 ^ ℓ 𝔭) = 0 := by
    obtain ⟨v, hv⟩ := hassoc
    rw [← hv, map_mul]
    simp [ψ, h]
  rw [map_prod, Finset.prod_eq_zero_iff] at h0
  obtain ⟨𝔭, h𝔭, h𝔭0⟩ := h0
  rw [map_pow] at h𝔭0
  replace h𝔭0 := (pow_eq_zero_iff'.mp h𝔭0).1
  obtain ⟨hp, hh, hIp, hm, hd⟩ := (hS 𝔭).1 h𝔭
  obtain ⟨m, hm'⟩ := exists_associated_resForm_elimForm_pow (d := d) hb hh hm hd.le
  have he : ψ (elimForm K b d 𝔭) = 0 := by
    obtain ⟨v, hv⟩ := hm'
    have h1 : ψ (elimForm K b d 𝔭 ^ m) = 0 := by rw [← hv, map_mul, h𝔭0, zero_mul]
    rw [map_pow] at h1
    exact (pow_eq_zero_iff'.mp h1).1
  have hle : elimIdeal K b d 𝔭 ≤ RingHom.ker ψ := by
    by_cases hf : (elimIdeal K b d 𝔭).IsPrincipal ∧ elimIdeal K b d 𝔭 ≠ ⊤
    · rw [← span_elimForm_of_isPrincipal hf.1, Ideal.span_le, Set.singleton_subset_iff]
      exact he
    · rw [elimForm, dite_eq_right hf, map_one] at he
      exact absurd he one_ne_zero
  obtain ⟨x, hx, hxz⟩ := (elimIdeal_le_ker_iff hh ψ).1 hle
  refine ⟨x, hx, fun p hpI ↦ ?_, ?_⟩
  · have h1 := hxz _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem (map C) (hIp hpI)))
    rw [eval₂_map] at h1
    rw [eval_map, ← h1]
    congr 1
    exact RingHom.ext fun k ↦ by simp [ψ, specEval]
  · have h1 := hxz _ (Ideal.mem_sup_right (Ideal.subset_span ⟨none, rfl⟩))
    rw [← h1, eval_pointForm, eval₂_genericForm, eval₂_genericForm]
    simp [ψ, specEval]

/-- **The resultant form of an ideal over a point, specialized**: if `I` contains the
`P_s X_t - P_t X_s` of the block `h` and the first form is linear in the block `h`, then
specializing the other forms gives `c (u · P)^n`. -/
theorem exists_specEval_resForm_eq_C_mul_pow (hb : Function.Surjective b)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsWeightedHomogeneous (multiWeight b))
    (hdim : (hilbertPoly b I).totalDegree + 1 ≤ Nat.card (Option κ)) {h : ι}
    (hd : d none = Pi.single h 1) (P : σ → K) {s₀ : σ} (hs₀ : b s₀ = h) (hP₀ : P s₀ ≠ 0)
    (hPI : ∀ s t, b s = h → b t = h → C (P s) * X t - C (P t) * X s ∈ I) (φ : K →+* L)
    (y : GenericVar b (fun l : κ ↦ d (some l)) → L) :
    ∃ (c : L) (n : ℕ), specEval b φ y (resForm b K d I) =
      C c * pointForm b (d none) (φ ∘ P) ^ n := by
  classical
  obtain ⟨c, Z, hZ, hG⟩ := exists_specEval_resForm_eq (d := d) hb hI hdim φ y
  by_cases hc : c = 0
  · exact ⟨0, 0, by rw [hG, hc]; simp⟩
  have hmem : ∀ t, b t = h → Finsupp.single t 1 ∈ blockMonomials b (d none) := fun t ht ↦ by
    rw [hd, mem_blockMonomials_single]
    exact ⟨t, ht, rfl⟩
  have hM : ∀ m ∈ blockMonomials b (d none), ∃ t, b t = h ∧ m = Finsupp.single t 1 :=
    fun m hm ↦ by
      rw [hd, mem_blockMonomials_single] at hm
      exact hm
  set β : blockMonomials b (d none) → L := fun m ↦ ∏ s, (φ ∘ P) s ^ (m : σ →₀ ℕ) s
  have key : ∀ z ∈ Z, ∃ μ : L, pointForm b (d none) z = C μ * pointForm b (d none) (φ ∘ P) := by
    intro z hz
    set α : blockMonomials b (d none) → L := fun m ↦ ∏ s, z s ^ (m : σ →₀ ℕ) s
    have hα : α ≠ 0 := by
      obtain ⟨t, ht, hzt⟩ := hZ z hz h
      refine Function.ne_iff.2 ⟨⟨_, hmem t ht⟩, ?_⟩
      simpa [α, prod_pow_single_one] using hzt
    have hβ : β ≠ 0 := by
      refine Function.ne_iff.2 ⟨⟨_, hmem s₀ hs₀⟩, ?_⟩
      simpa [β, prod_pow_single_one] using hP₀
    have himp : ∀ a' : blockMonomials b (d none) → L,
        ∑ m, a' m * α m = 0 → ∑ m, a' m * β m = 0 := by
      intro a' ha'
      set a : GenericVar b (fun _ : Unit ↦ d none) → L := fun v ↦ a' v.2
      have hGa : eval a (specEval b φ y (resForm b K d I)) = 0 := by
        rw [hG, eval_mul, map_multiset_prod, Multiset.map_map]
        refine mul_eq_zero_of_right _ (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨z, hz, ?_⟩))
        rw [Function.comp_apply, eval_pointForm_eq_sum]
        exact ha'
      obtain ⟨x, hx, hxI, hxa⟩ := exists_zero_of_eval_specEval_resForm hb hI hdim φ y a hGa
      have hprop : ∀ t, b t = h → x t * φ (P s₀) = x s₀ * φ (P t) := fun t ht ↦ by
        have := hxI _ (hPI s₀ t hs₀ ht)
        simp only [map_sub, map_mul, map_C, map_X, eval_C, eval_X] at this
        linear_combination this
      have hφ₀ : φ (P s₀) ≠ 0 := (map_ne_zero φ).2 hP₀
      have hx₀ : x s₀ ≠ 0 := by
        intro h0
        obtain ⟨t, ht, hxt⟩ := hx h
        have := hprop t ht
        rw [h0, zero_mul] at this
        exact hxt ((mul_eq_zero.1 this).resolve_right hφ₀)
      have hcoef : ∀ m : blockMonomials b (d none),
          ∏ s, x s ^ (m : σ →₀ ℕ) s = x s₀ / φ (P s₀) * β m := fun m ↦ by
        obtain ⟨t, ht, hmt⟩ := hM m m.2
        simp only [β, hmt, prod_pow_single_one, Function.comp_apply]
        rw [div_mul_eq_mul_div, eq_div_iff hφ₀, hprop t ht]
      rw [eval_pointForm_eq_sum] at hxa
      simp only [a, hcoef] at hxa
      have : x s₀ / φ (P s₀) * ∑ m, a' m * β m = 0 := by
        rw [Finset.mul_sum]
        rw [← hxa]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring
      exact (mul_eq_zero.1 this).resolve_left (div_ne_zero hx₀ hφ₀)
    obtain ⟨μ, hμ⟩ := exists_eq_smul_of_forall_sum_eq_zero hα himp
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      exact hβ (by rw [hμ, zero_smul])
    refine ⟨μ⁻¹, ?_⟩
    rw [pointForm_eq, pointForm_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have := congrFun hμ m
    simp only [Pi.smul_apply, smul_eq_mul] at this
    change C (α m) * _ = C μ⁻¹ * (C (β m) * _)
    rw [this, ← mul_assoc, ← C_mul, inv_mul_cancel_left₀ hμ0]
  choose! μ hμ using key
  refine ⟨c * (Z.map μ).prod, Z.card, ?_⟩
  rw [hG, Multiset.map_congr rfl hμ, Multiset.prod_map_mul, Multiset.map_const',
    Multiset.prod_replicate]
  have hC : (Z.map fun x ↦ (C (μ x) : MvPolynomial (GenericVar b fun _ : Unit ↦ d none) L)).prod =
      C (Z.map μ).prod := by
    rw [map_multiset_prod, Multiset.map_map]
    rfl
  rw [hC, C_mul]
  ring

end Point

section Lift

universe u

variable {σ ι : Type u} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι}
  {K : Type u} [Field K] {κ : Type u} {d : Option κ → ι → ℕ}

variable (b d) in
/-- `u^{(0)} · P = ∑_m P^m u^{(0)}_m`: the first generic form at the point `P`. -/
noncomputable def firstPointForm {R : Type*} [CommRing R] (P : σ → R) :
    MvPolynomial (GenericVar b d) R :=
  ∑ m : blockMonomials b (d none), C (∏ s, P s ^ (m : σ →₀ ℕ) s) * X ⟨none, m⟩

variable (b d) in
/-- Specializing the coefficients of the first generic form at `a`. -/
noncomputable def firstSpec {R : Type*} [CommRing R]
    (a : GenericVar b (fun _ : Unit ↦ d none) → R) :
    MvPolynomial (GenericVar b d) R →ₐ[R] MvPolynomial (GenericVar b d) R :=
  aeval fun
    | ⟨none, m⟩ => C (a ⟨(), m⟩)
    | ⟨some l, m⟩ => X ⟨some l, m⟩

/-- The point `w` of `L^{K[d]}`, split into the first form and the others. -/
def firstPart {L : Type*} (w : GenericVar b d → L) : GenericVar b (fun _ : Unit ↦ d none) → L :=
  fun v ↦ w ⟨none, v.2⟩

/-- The point `w` of `L^{K[d]}`, split into the first form and the others. -/
def restPart {L : Type*} (w : GenericVar b d → L) :
    GenericVar b (fun l : κ ↦ d (some l)) → L :=
  fun v ↦ w ⟨some v.1, v.2⟩

theorem eval_specEval_firstPart {L : Type*} [Field L] (φ : K →+* L) (w : GenericVar b d → L)
    (F : MvPolynomial (GenericVar b d) K) :
    eval (firstPart w) (specEval b φ (restPart w) F) = eval w (map φ F) := by
  have h : (eval (firstPart w)).comp (specEval b φ (restPart w)) = (eval w).comp (map φ) := by
    refine ringHom_ext (fun k ↦ by simp [specEval]) fun v ↦ ?_
    rcases v with ⟨_ | l, m⟩ <;> simp [specEval, firstPart, restPart]
  exact RingHom.congr_fun h F

theorem eval_map_firstSpec {L : Type*} [Field L] (φ : K →+* L) (w : GenericVar b d → L)
    (a : GenericVar b (fun _ : Unit ↦ d none) → K) (F : MvPolynomial (GenericVar b d) K) :
    eval w (map φ (firstSpec b d a F)) =
      eval (fun v ↦ match v with
        | ⟨none, m⟩ => φ (a ⟨(), m⟩)
        | ⟨some l, m⟩ => w ⟨some l, m⟩) (map φ F) := by
  have h : (eval w).comp ((map φ).comp (firstSpec b d a).toRingHom) =
      (eval (fun v ↦ match v with
        | ⟨none, m⟩ => φ (a ⟨(), m⟩)
        | ⟨some l, m⟩ => w ⟨some l, m⟩)).comp (map φ) := by
    refine ringHom_ext (fun k ↦ by simp [firstSpec]) fun v ↦ ?_
    rcases v with ⟨_ | l, m⟩ <;> simp [firstSpec]
  exact RingHom.congr_fun h F

theorem eval_map_firstPointForm {L : Type*} [Field L] (φ : K →+* L) (w : GenericVar b d → L)
    (P : σ → K) :
    eval w (map φ (firstPointForm b d P)) = eval (firstPart w) (pointForm b (d none) (φ ∘ P)) := by
  rw [eval_pointForm_eq_sum, firstPointForm]
  simp [firstPart, map_prod, mul_comm]

theorem specEval_eq_aeval_map {L : Type*} [Field L] (φ : K →+* L)
    (y : GenericVar b (fun l : κ ↦ d (some l)) → L) (F : MvPolynomial (GenericVar b d) K) :
    specEval b φ y F = aeval (fun v : GenericVar b d ↦ match v with
      | ⟨none, m⟩ => (X ⟨(), m⟩ : MvPolynomial (GenericVar b fun _ : Unit ↦ d none) L)
      | ⟨some l, m⟩ => C (y ⟨l, m⟩)) (map φ F) := by
  have h : specEval b φ y = (aeval (fun v : GenericVar b d ↦ match v with
      | ⟨none, m⟩ => (X ⟨(), m⟩ : MvPolynomial (GenericVar b fun _ : Unit ↦ d none) L)
      | ⟨some l, m⟩ => C (y ⟨l, m⟩))).toRingHom.comp (map φ) := by
    refine ringHom_ext (fun k ↦ by simp [specEval]) fun v ↦ ?_
    rcases v with ⟨_ | l, m⟩ <;> simp [specEval]
  exact RingHom.congr_fun h F

/-- The specialized resultant form is homogeneous of the degree of `res_d(I)` in the first
form. -/
theorem isHomogeneous_specEval {L : Type*} [Field L] (φ : K →+* L)
    (y : GenericVar b (fun l : κ ↦ d (some l)) → L) {F : MvPolynomial (GenericVar b d) K}
    {D : ℕ} (hD : IsWeightedHomogeneous (groupWeight b d none) F D) :
    (specEval b φ y F).IsHomogeneous D := by
  rw [specEval_eq_aeval_map]
  refine (hD.map φ).aeval_of_algebra _ fun v ↦ ?_
  rcases v with ⟨_ | l, m⟩
  · simp only [groupWeight, ↓reduceIte]
    exact isWeightedHomogeneous_X L _ _
  · simp only [groupWeight, reduceCtorEq, ↓reduceIte]
    exact isWeightedHomogeneous_C _ _

theorem isHomogeneous_pointForm {L : Type*} [Field L] (e : ι → ℕ) (x : σ → L) :
    (pointForm b e x).IsHomogeneous 1 := by
  rw [pointForm_eq]
  exact IsHomogeneous.sum _ _ _ fun m _ ↦ (isHomogeneous_X L _).C_mul _

variable [Finite κ] [DecidableEq σ]

/-- **The resultant form of an ideal over a point**: if `I` contains the `P_s X_t - P_t X_s` of
the block `h`, the first form is linear in the block `h` and `res_d(I)` has degree `D` in it,
then `P_{s₀}^D res_d(I) = (u^{(0)} · P)^D g` with `g` the specialization of the first form at
`X_{s₀}`. -/
theorem C_mul_resForm_eq (hb : Function.Surjective b)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsWeightedHomogeneous (multiWeight b))
    (hdim : (hilbertPoly b I).totalDegree + 1 ≤ Nat.card (Option κ)) {h : ι}
    (hd : d none = Pi.single h 1) (P : σ → K) {s₀ : σ} (hs₀ : b s₀ = h) (hP₀ : P s₀ ≠ 0)
    (hPI : ∀ s t, b s = h → b t = h → C (P s) * X t - C (P t) * X s ∈ I) {D : ℕ}
    (hD : IsWeightedHomogeneous (groupWeight b d none) (resForm b K d I) D) :
    C (P s₀ ^ D) * resForm b K d I = firstPointForm b d P ^ D *
      firstSpec b d (fun v ↦ if (v.2 : σ →₀ ℕ) = Finsupp.single s₀ 1 then 1 else 0)
        (resForm b K d I) := by
  set L := AlgebraicClosure K
  set φ : K →+* L := algebraMap K L
  set F := resForm b K d I
  set a₀ : GenericVar b (fun _ : Unit ↦ d none) → K :=
    fun v ↦ if (v.2 : σ →₀ ℕ) = Finsupp.single s₀ 1 then 1 else 0
  have hmem : Finsupp.single s₀ 1 ∈ blockMonomials b (d none) := by
    rw [hd, mem_blockMonomials_single]
    exact ⟨s₀, hs₀, rfl⟩
  set Lφ := pointForm b (d none) (φ ∘ P)
  have hφ₀ : φ (P s₀) ≠ 0 := (map_ne_zero φ).2 hP₀
  have hL₀ : eval (fun v ↦ φ (a₀ v)) Lφ = φ (P s₀) := by
    rw [eval_pointForm_eq_sum, Finset.sum_eq_single ⟨_, hmem⟩]
    · simp [a₀, prod_pow_single_one]
    · rintro ⟨m, hm⟩ _ hne
      have : m ≠ Finsupp.single s₀ 1 := fun h' ↦ hne (Subtype.ext h')
      simp [a₀, this]
    · simp
  have hLne : Lφ ≠ 0 := fun h0 ↦ hφ₀ (by rw [← hL₀, h0, map_zero])
  apply map_injective φ φ.injective
  refine MvPolynomial.funext fun w ↦ ?_
  simp only [map_mul, map_pow, map_C, eval_C]
  rw [eval_map_firstSpec, eval_map_firstPointForm, ← eval_specEval_firstPart,
    ← eval_specEval_firstPart]
  obtain ⟨c, n, hcn⟩ := exists_specEval_resForm_eq_C_mul_pow hb hI hdim hd P hs₀ hP₀ hPI φ
    (restPart w)
  have hrest : restPart (L := L) (fun v : GenericVar b d ↦ match v with
      | ⟨none, m⟩ => φ (a₀ ⟨(), m⟩)
      | ⟨some l, m⟩ => w ⟨some l, m⟩) = restPart w := rfl
  have hfirst : firstPart (L := L) (fun v : GenericVar b d ↦ match v with
      | ⟨none, m⟩ => φ (a₀ ⟨(), m⟩)
      | ⟨some l, m⟩ => w ⟨some l, m⟩) = fun v ↦ φ (a₀ v) := rfl
  rw [hrest, hfirst, hcn]
  simp only [eval_mul, eval_pow, eval_C]
  rw [hL₀]
  by_cases hc : c = 0
  · simp [hc]
  have hnD : D = n := by
    have h1 := isHomogeneous_specEval φ (restPart w) hD
    rw [hcn] at h1
    have h2 : (C c * Lφ ^ n).IsHomogeneous n := by
      simpa using (isHomogeneous_C _ c).mul ((isHomogeneous_pointForm _ (φ ∘ P)).pow n)
    exact h1.inj_right h2 (mul_ne_zero (C_ne_zero.2 hc) (pow_ne_zero _ hLne))
  subst hnD
  ring

end Lift

end MvPolynomial

end
end IntervalSource102

-- Upstream file STForMathlib/NumberTheory/Height/PointHeight.lean
section IntervalSource103
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# Heights of ideals over a point

**The point bound** (Evertse 1995, §5, p. 247): if the projection of `V(I)` to the block `h`
is the point `P`, then `h(α res_d(I)) ≥ D log H(P)`, where the first form is linear in the block
`h` and `res_d(I)` has degree `D` in it (`MvPolynomial.logHeight_mul_le_gaussHeight_resForm`).
Indeed `P_{s₀}^D res_d(I) = (u · P)^D g` (`MvPolynomial.C_mul_resForm_eq`), heights are
additive and nonnegative, and the height of the linear form `u · P` is at least `log H(P)`
(`MvPolynomial.logHeight_le_gaussHeight_linear`): its Gaussian Mahler measure is the `ℓ²` norm
of `P` (`MvPolynomial.gaussLogMahler_linear`).
-/



open Finset Height Height.AdmissibleAbsValues Real

namespace MvPolynomial

section Linear

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {τ υ : Type*} [Fintype τ] [Fintype υ]

omit [Fintype τ] in
/-- `v ↦ max_t v(c_t)` is `1` at almost all finite places (as in Mathlib's private
`Height.hasFiniteMulSupport_iSup_nonarchAbsVal`). -/
theorem hasFiniteMulSupport_iSup_nonarch [Finite τ] {c : τ → K} (hc : c ≠ 0) :
    (fun v : nonarchAbsVal (K := K) ↦ ⨆ t, v.val (c t)).HasFiniteMulSupport := by
  refine (Set.finite_iUnion fun j : {j // c j ≠ 0} ↦
    AdmissibleAbsValues.hasFiniteMulSupport j.2).subset fun v hv ↦ ?_
  by_contra hni
  simp only [Set.mem_iUnion, not_exists, Function.mem_mulSupport, not_not] at hni
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
  have : Nonempty τ := ⟨i⟩
  refine hv (le_antisymm (ciSup_le fun j ↦ ?_) ?_)
  · rcases eq_or_ne (c j) 0 with h | h
    · rw [h, v.val.map_zero]
      exact zero_le_one
    · exact (hni ⟨j, h⟩).le
  · exact (hni ⟨i, hi⟩).symm.le.trans (Finite.le_ciSup_of_le i le_rfl)

/-- **The height of a linear form** is at least the height of its coefficients. -/
theorem logHeight_le_gaussHeight_linear (hK : ArchEmbedded K) {e : τ → υ}
    (he : Function.Injective e) {w : υ → ℂ} (hw : ∀ t, w (e t) = 1) (c : τ → K) :
    logHeight c ≤ gaussHeight w (∑ t, C (c t) * X (e t) : MvPolynomial υ K) := by
  classical
  set F : MvPolynomial υ K := ∑ t, C (c t) * X (e t)
  have hcoeff : ∀ t, F.coeff (Finsupp.single (e t) 1) = c t := fun t ↦ by
    simp [F, coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff, he.eq_iff]
  rcases eq_or_ne c 0 with rfl | hc
  · simp [logHeight_eq_log_mulHeight, F, gaussHeight]
  have hF : F ≠ 0 := fun h0 ↦ hc (_root_.funext fun t ↦ by rw [← hcoeff t, h0]; simp)
  have : Nonempty τ := ⟨(Function.ne_iff.1 hc).choose⟩
  rw [logHeight_eq_log_mulHeight]
  simp only [gaussHeight, hF, ↓reduceIte]
  refine log_le_log (mulHeight_pos c) ?_
  rw [mulHeight_eq hc]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun v ↦ Real.iSup_nonneg fun _ ↦ v.val.nonneg _)
    (Multiset.prod_nonneg fun x hx ↦ by
      obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 hx
      exact (archMahler_pos w v F).le)
  · refine Multiset.prod_map_le_prod_map₀ _ _ (fun v _ ↦ Real.iSup_nonneg fun _ ↦ v.nonneg _)
      fun v hv ↦ ciSup_le fun t ↦ ?_
    have h := hK v hv
    rw [archMahler_of h]
    set φ := h.choose
    have hφ : ∀ x, v x = ‖φ x‖ := h.choose_spec
    have hscale : scaleVars w (map φ F) = rename e (∑ t, C (φ (c t)) * X t) := by
      simp [F, scaleVars, hw]
    have hφc : (fun t ↦ φ (c t)) ≠ 0 := fun h0 ↦ hc (_root_.funext fun t ↦
      (map_eq_zero φ).1 (congrFun h0 t))
    rw [hscale, gaussLogMahler_rename he, gaussLogMahler_linear hφc,
      exp_log (Real.sqrt_pos.2 ?_), hφ]
    · exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun t ↦ ‖φ (c t)‖ ^ 2)
        (fun _ _ ↦ by positivity) (Finset.mem_univ t))
    · obtain ⟨t₀, ht₀⟩ := Function.ne_iff.1 hφc
      have h0 : φ (c t₀) ≠ 0 := ht₀
      exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum
        (f := fun t ↦ ‖φ (c t)‖ ^ 2) (fun _ _ ↦ by positivity) (Finset.mem_univ t₀))
  · refine finprod_le_finprod₀ (hasFiniteMulSupport_iSup_nonarch hc)
      (fun v ↦ Real.iSup_nonneg fun _ ↦ v.val.nonneg _)
      (hasFiniteMulSupport_maxNorm hF) fun v ↦ ciSup_le fun t ↦ ?_
    rw [← hcoeff t]
    exact le_maxNorm F _

end Linear

section Block

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι} {κ : Type*}
  {d : Option κ → ι → ℕ}

/-- The block `h` as the monomials of multidegree `ε_h`. -/
noncomputable def blockEquiv {h : ι} (hd : d none = Pi.single h 1) :
    {t // b t = h} ≃ blockMonomials b (d none) :=
  Equiv.ofBijective (fun t ↦ ⟨Finsupp.single t 1, by
      rw [hd, mem_blockMonomials_single]
      exact ⟨t, t.2, rfl⟩⟩)
    ⟨fun t t' htt ↦ Subtype.ext (Finsupp.single_left_injective one_ne_zero
      (congrArg Subtype.val htt)), fun ⟨m, hm⟩ ↦ by
        have hm' : m ∈ blockMonomials b (Pi.single h 1) := by rwa [← hd]
        obtain ⟨t, ht, rfl⟩ := (mem_blockMonomials_single (b := b)).1 hm'
        exact ⟨⟨t, ht⟩, rfl⟩⟩

theorem remodelWeight_none_single {h : ι} (hd : d none = Pi.single h 1)
    (m : blockMonomials b (d none)) : remodelWeight (⟨none, m⟩ : GenericVar b d) = 1 := by
  classical
  have hm : (m : σ →₀ ℕ) ∈ blockMonomials b (Pi.single h 1) := by
    rw [← hd]
    exact m.2
  obtain ⟨t, -, ht⟩ := (mem_blockMonomials_single (b := b)).1 hm
  simp only [remodelWeight, blockMultinomial, ht]
  rw [Finset.prod_eq_one fun i _ ↦ by
    rw [Finsupp.single_eq_pi_single]
    exact Nat.multinomial_single _ _ _]
  simp

end Block

section Point

universe u

variable {σ ι : Type u} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι}
  {K : Type u} [Field K] [AdmissibleAbsValues K] {κ : Type u} [Fintype κ]
  {d : Option κ → ι → ℕ}

/-- **The point bound** (Evertse 1995, §5, p. 247): if `I` contains the `P_s X_t - P_t X_s`
(`b s = b t = h`), so that `V(I)` projects to the point `P` in the block `h`, the first form is
linear in the block `h` and `res_d(I)` has degree `D` in it, then
`h(α res_d(I)) ≥ D log H(P)`. -/
theorem logHeight_mul_le_gaussHeight_resForm (hK : ArchEmbedded K) (hb : Function.Surjective b)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsWeightedHomogeneous (multiWeight b))
    (hdim : (hilbertPoly b I).totalDegree + 1 ≤ Nat.card (Option κ)) {h : ι}
    (hd : d none = Pi.single h 1) (P : σ → K) {s₀ : σ} (hs₀ : b s₀ = h) (hP₀ : P s₀ ≠ 0)
    (hPI : ∀ s t, b s = h → b t = h → C (P s) * X t - C (P t) * X s ∈ I) {D : ℕ}
    (hD : IsWeightedHomogeneous (groupWeight b d none) (resForm b K d I) D) :
    D * logHeight (fun t : {t // b t = h} ↦ P t) ≤ gaussHeight remodelWeight (resForm b K d I) := by
  classical
  have hw := remodelWeight_ne_zero (b := b) (d := d)
  have hF := resForm_ne_zero (d := d) hb hI hdim
  have hE := C_mul_resForm_eq hb hI hdim hd P hs₀ hP₀ hPI hD
  set Lin := firstPointForm b d P
  set g := firstSpec b d (fun v ↦ if (v.2 : σ →₀ ℕ) = Finsupp.single s₀ 1 then 1 else 0)
    (resForm b K d I)
  have hprod : Lin ^ D * g ≠ 0 := by
    rw [← hE]
    exact mul_ne_zero (C_ne_zero.2 (pow_ne_zero _ hP₀)) hF
  have hg : g ≠ 0 := right_ne_zero_of_mul hprod
  have hLin : Lin = ∑ m : blockMonomials b (d none),
      C (∏ s, P s ^ (m : σ →₀ ℕ) s) * X (⟨none, m⟩ : GenericVar b d) := rfl
  have hLlog := logHeight_le_gaussHeight_linear hK (e := fun m : blockMonomials b (d none) ↦
    (⟨none, m⟩ : GenericVar b d)) (fun m m' hmm ↦ by simpa using hmm)
    (remodelWeight_none_single hd) (fun m ↦ ∏ s, P s ^ (m : σ →₀ ℕ) s)
  rw [← hLin] at hLlog
  have hcomp : (fun m : blockMonomials b (d none) ↦ ∏ s, P s ^ (m : σ →₀ ℕ) s) ∘ blockEquiv hd =
      fun t : {t // b t = h} ↦ P t := by
    funext t
    simp only [Function.comp_apply, blockEquiv]
    exact prod_pow_single_one P t
  have hPh : logHeight (fun t : {t // b t = h} ↦ P t) =
      logHeight (fun m : blockMonomials b (d none) ↦ ∏ s, P s ^ (m : σ →₀ ℕ) s) := by
    rw [← hcomp, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_comp_equiv]
  have hFnn := gaussHeight_nonneg hK one_le_norm_remodelWeight (resForm b K d I)
  rcases Nat.eq_zero_or_pos D with rfl | hDpos
  · simpa using hFnn
  have hLne : Lin ≠ 0 := fun h0 ↦ hprod (by rw [h0, zero_pow hDpos.ne', zero_mul])
  rw [← gaussHeight_C_mul hK hw (pow_ne_zero D hP₀) (resForm b K d I), hE,
    gaussHeight_mul hK hw (pow_ne_zero _ hLne) hg, gaussHeight_pow hK hw hLne, hPh]
  have := gaussHeight_nonneg hK one_le_norm_remodelWeight g
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  nlinarith

end Point

end MvPolynomial

end
end IntervalSource103

-- Upstream file STForMathlib/Analysis/Polynomial/GaussianMahlerSpecialization.lean
section IntervalSource104
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






/-!
# Specializing a polynomial that splits into linear forms

Rémond's Lemma 2.1 (2) (LNM 1752, Ch. 7) at an archimedean place, in the Gaussian form: let
`P ∈ ℂ[τ ⊕ σ]` be such that every specialization `P(·, z)` is a product `c ∏_j L_j` of `D` linear
forms in the variables `τ`. Then specializing the variables `τ` at `a` gives
`log M(P(a, ·)) ≤ log M(P) + D log ‖a‖₂`. By Lemma 2.1 (1) both sides are averages over `z`,
and pointwise `|P(a, z)| = |c| ∏_j |L_j(a)| ≤ |c| ∏_j ‖L_j‖₂ ‖a‖₂ = M(P(·, z)) ‖a‖₂^D` by
Cauchy–Schwarz.

## Main definitions

* `MvPolynomial.specLeft a`: the specialization `P ↦ P(a, ·)` of `ℂ[τ ⊕ σ]` at `a ∈ ℂ^τ`.

## Main results

* `MvPolynomial.gaussLogMahler_specLeft_le`: Rémond's Lemma 2.1 (2); with the number of linear
  forms from homogeneity, `MvPolynomial.gaussLogMahler_specLeft_le_of_isWeightedHomogeneous`.
-/



open MeasureTheory ProbabilityTheory Real

namespace MvPolynomial

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

omit [Fintype σ] [Fintype τ] in
/-- The specialization `P(a, ·)` of `P ∈ ℂ[τ ⊕ σ]` at `a ∈ ℂ^τ`. -/
noncomputable def specLeft (a : τ → ℂ) : MvPolynomial (τ ⊕ σ) ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval (Sum.elim (fun t ↦ C (a t)) X)

omit [Fintype σ] [Fintype τ] in
theorem eval_specLeft (a : τ → ℂ) (z : σ → ℂ) (P : MvPolynomial (τ ⊕ σ) ℂ) :
    eval z (specLeft a P) = eval (Sum.elim a z) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [specLeft]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [specLeft, hp] at *

/-- `z ↦ log M(P(·, z))` is integrable (Fubini). -/
theorem integrable_gaussLogMahler_specRight (P : MvPolynomial (τ ⊕ σ) ℂ) :
    Integrable (fun z ↦ gaussLogMahler (specRight (gaussScale • z) P)) (complexGaussian σ) := by
  have hP : Integrable (fun x ↦ log ‖eval (gaussScale • x) P‖) (complexGaussian (τ ⊕ σ)) := by
    simpa [eval_gaussRescale] using integrable_log_norm_eval (gaussRescale P)
  have hmp := measurePreserving_sumPiEquivProdPi_symm (fun _ : τ ⊕ σ ↦ stdGaussian ℂ)
  have hf' := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hP
  refine hf'.integral_prod_right.congr (Filter.Eventually.of_forall fun z ↦ ?_)
  have hs : ∀ w : τ → ℂ, gaussScale • Sum.elim w z =
      Sum.elim (gaussScale • w) (gaussScale • z) := fun w ↦ by
    ext (s | s) <;> rfl
  simp only [Function.comp_apply, gaussLogMahler, eval_specRight]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  simp only [← hs]
  rfl

/-- **Cauchy–Schwarz** for a linear form. -/
theorem norm_sum_mul_le (x a : τ → ℂ) :
    ‖∑ t, x t * a t‖ ≤ √(∑ t, ‖x t‖ ^ 2) * √(∑ t, ‖a t‖ ^ 2) :=
  (norm_sum_le _ _).trans <| by
    simp_rw [norm_mul]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- The pointwise inequality: `|Q(a)| ≤ M(Q) ‖a‖₂^D` for `Q = c ∏_{j ≤ D} L_j` a product of linear
forms. -/
theorem log_norm_eval_le_gaussLogMahler (a : τ → ℂ) (c : ℂ) (Z : Multiset (τ → ℂ))
    (h : eval a (C c * (Z.map fun x ↦ ∑ t, C (x t) * X t).prod) ≠ 0) :
    log ‖eval a (C c * (Z.map fun x ↦ ∑ t, C (x t) * X t).prod)‖ ≤
      gaussLogMahler (C c * (Z.map fun x ↦ ∑ t, C (x t) * X t).prod) +
        Z.card * log √(∑ t, ‖a t‖ ^ 2) := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | cons x Z ih =>
    set L : MvPolynomial τ ℂ := ∑ t, C (x t) * X t
    set Q := C c * (Z.map fun x ↦ ∑ t, C (x t) * X t).prod
    have hQ : C c * ((x ::ₘ Z).map fun x ↦ ∑ t, C (x t) * X t).prod = L * Q := by
      rw [Multiset.map_cons, Multiset.prod_cons]
      ring
    rw [hQ] at h ⊢
    rw [eval_mul] at h
    have hL : eval a L ≠ 0 := left_ne_zero_of_mul h
    have hQ' : eval a Q ≠ 0 := right_ne_zero_of_mul h
    have hLa : eval a L = ∑ t, x t * a t := by simp [L]
    have hx : x ≠ 0 := fun h0 ↦ hL (by simp [hLa, h0])
    have hQ0 : Q ≠ 0 := fun h0 ↦ hQ' (by rw [h0, map_zero])
    rw [eval_mul, norm_mul, log_mul (norm_ne_zero_iff.2 hL) (norm_ne_zero_iff.2 hQ'),
      gaussLogMahler_mul (linear_ne_zero hx) hQ0, gaussLogMahler_linear hx, Multiset.card_cons,
      Nat.cast_add, Nat.cast_one]
    have hcs := norm_sum_mul_le x a
    rw [← hLa] at hcs
    have hpos := norm_pos_iff.2 hL
    have hxs : 0 < √(∑ t, ‖x t‖ ^ 2) := lt_of_le_of_ne (sqrt_nonneg _) fun h0 ↦ by
      rw [← h0, zero_mul] at hcs
      linarith
    have has : 0 < √(∑ t, ‖a t‖ ^ 2) := lt_of_le_of_ne (sqrt_nonneg _) fun h0 ↦ by
      rw [← h0, mul_zero] at hcs
      linarith
    have h1 : log ‖eval a L‖ ≤ log √(∑ t, ‖x t‖ ^ 2) + log √(∑ t, ‖a t‖ ^ 2) := by
      rw [← log_mul hxs.ne' has.ne']
      exact log_le_log hpos hcs
    linarith [ih hQ']

/-- **Rémond's Lemma 2.1 (2)** at an archimedean place: if every specialization `P(·, z)` is a
product of `D` linear forms, then `log M(P(a, ·)) ≤ log M(P) + D log ‖a‖₂`. -/
theorem gaussLogMahler_specLeft_le {P : MvPolynomial (τ ⊕ σ) ℂ} {D : ℕ} (a : τ → ℂ)
    (hP : ∀ z : σ → ℂ, ∃ (c : ℂ) (Z : Multiset (τ → ℂ)), Z.card = D ∧
      specRight z P = C c * (Z.map fun x ↦ ∑ t, C (x t) * X t).prod)
    (ha : specLeft a P ≠ 0) :
    gaussLogMahler (specLeft a P) ≤ gaussLogMahler P + D * log √(∑ t, ‖a t‖ ^ 2) := by
  set A := (D : ℝ) * log √(∑ t, ‖a t‖ ^ 2)
  have hint : ∫ z, (gaussLogMahler (specRight (gaussScale • z) P) + A) ∂complexGaussian σ =
      (∫ z, gaussLogMahler (specRight (gaussScale • z) P) ∂complexGaussian σ) + A := by
    rw [integral_add (integrable_gaussLogMahler_specRight P) (integrable_const A),
      integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
  rw [gaussLogMahler_eq_integral_specRight P, ← hint, gaussLogMahler]
  refine integral_mono_ae ?_ ((integrable_gaussLogMahler_specRight P).add (integrable_const A)) ?_
  · simpa [eval_gaussRescale] using integrable_log_norm_eval (gaussRescale (specLeft a P))
  filter_upwards [ae_eval_ne_zero (gaussRescale_ne_zero ha)] with z hz
  rw [eval_gaussRescale] at hz
  obtain ⟨c, Z, hZ, hQ⟩ := hP (gaussScale • z)
  have he : eval (gaussScale • z) (specLeft a P) = eval a (specRight (gaussScale • z) P) := by
    rw [eval_specLeft, eval_specRight]
  rw [he, hQ] at hz ⊢
  have h := log_norm_eval_le_gaussLogMahler a c Z hz
  rwa [hZ] at h

omit [Fintype σ] in
theorem isHomogeneous_prod_linear (Z : Multiset (τ → ℂ)) :
    ((Z.map fun x ↦ ∑ t, C (x t) * X t : Multiset (MvPolynomial τ ℂ)).prod).IsHomogeneous
      Z.card := by
  induction Z using Multiset.induction_on with
  | empty => simpa using isHomogeneous_one τ ℂ
  | cons x Z ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm]
    exact (IsHomogeneous.sum _ _ _ fun t _ ↦ (isHomogeneous_X ℂ t).C_mul _).mul ih

omit [Fintype σ] [Fintype τ] in
/-- `P(·, z)` is homogeneous of degree `D` if `P` has degree `D` in the variables `τ`. -/
theorem isHomogeneous_specRight {P : MvPolynomial (τ ⊕ σ) ℂ} {D : ℕ}
    (hD : IsWeightedHomogeneous (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) P D) (z : σ → ℂ) :
    (specRight z P).IsHomogeneous D :=
  hD.aeval_of_algebra _ fun i ↦ by
    rcases i with t | s
    · exact isWeightedHomogeneous_X ℂ _ t
    · exact isWeightedHomogeneous_C _ (z s)

/-- **Rémond's Lemma 2.1 (2)** at an archimedean place, for `P` of degree `D` in the variables
`τ` whose specializations `P(·, z)` are products of linear forms. -/
theorem gaussLogMahler_specLeft_le_of_isWeightedHomogeneous {P : MvPolynomial (τ ⊕ σ) ℂ} {D : ℕ}
    (a : τ → ℂ) (hD : IsWeightedHomogeneous (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) P D)
    (hP : ∀ z : σ → ℂ, ∃ (c : ℂ) (Z : Multiset (τ → ℂ)),
      specRight z P = C c * (Z.map fun x ↦ ∑ t, C (x t) * X t).prod)
    (ha : specLeft a P ≠ 0) :
    gaussLogMahler (specLeft a P) ≤ gaussLogMahler P + D * log √(∑ t, ‖a t‖ ^ 2) := by
  refine gaussLogMahler_specLeft_le a (fun z ↦ ?_) ha
  obtain ⟨c, Z, h⟩ := hP z
  by_cases hQ : specRight z P = 0
  · exact ⟨0, Multiset.replicate D 0, by simp, by rw [hQ, C_0, zero_mul]⟩
  refine ⟨c, Z, ?_, h⟩
  have h1 := isHomogeneous_specRight hD z
  rw [h] at hQ h1
  exact ((isHomogeneous_prod_linear Z).C_mul c).inj_right h1 hQ

end MvPolynomial

end
end IntervalSource104

-- Upstream file STForMathlib/NumberTheory/Height/SectionHeight.lean
section IntervalSource105
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/







-- Used only inside proofs.


/-!
# Specializing a resultant form to a hypersurface: local bounds

Let `f = res_d(I)` and `ρ : K[d] → K[d']` the specialization of the coefficients `u^{(0)}` of the
first generic form to those of a form `P` of multidegree `δ = d₀` (`MvPolynomial.sectionMap`;
`ρ(f)` is `res_{d'}(I + (P))` up to a constant, Rémond's Prop. 3.6). If `f` has degree `D` in
`u^{(0)}`, then at every place `ρ(f)` is bounded by `f` times the `D`-th power of the norm of
`P` (LNM 1752, Ch. 7, Lemma 2.1 (2) and Prop. 2.16):

* at an embedding `φ : K → ℂ`, `log M(α ρ(f)) ≤ log M(α f) + D log ‖P‖_φ`, with
  `‖P‖_φ² = ∑_m |φ(p_m)|² / C(δ, m)`;
* at a nonarchimedean `v`, `‖ρ(f)‖_v ≤ ‖f‖_v ‖P‖_v^D` for the Gauss norms.

## Main results

* `MvPolynomial.gaussLogMahler_sectionMap_le`, `MvPolynomial.maxNorm_sectionMap_le`.
* `MvPolynomial.gaussHeight_sectionMap_le`: `h(α ρ(f)) ≤ h(α f) + D h_m(P)`.
* `MvPolynomial.gaussHeight_resForm_sup_le`: **the intersection inequality**
  `h(α res_{d'}(I + (P))) ≤ ∑_i δ_i h(α res_{(ε_i, d')}(I)) + D h_m(P)`.
* `MvPolynomial.sectionMap_eq_aeval`: `ρ` as a substitution.
-/



open Real

namespace MvPolynomial

section Subst

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι} {K : Type*} [Field K]
  {κ : Type*} {d : Option κ → ι → ℕ}

variable (b d) in
/-- The variables of `K[d]`, those of `u^{(0)}` first. -/
def sectionVar : GenericVar b d ≃
    GenericVar b (fun _ : Unit ↦ d none) ⊕ GenericVar b (fun l : κ ↦ d (some l)) where
  toFun
    | ⟨none, m⟩ => .inl ⟨(), m⟩
    | ⟨some l, m⟩ => .inr ⟨l, m⟩
  invFun
    | .inl ⟨_, m⟩ => ⟨none, m⟩
    | .inr ⟨l, m⟩ => ⟨some l, m⟩
  left_inv := by rintro ⟨_ | l, m⟩ <;> rfl
  right_inv := by rintro (⟨_, m⟩ | ⟨l, m⟩) <;> rfl

variable (d) in
/-- The substitution of `sectionMap`: `u^{(0)}_m ↦ p_m`, `u^{(l)}_m ↦ u^{(l)}_m`. -/
noncomputable def sectionSubst (P : MvPolynomial σ K) :
    GenericVar b d → MvPolynomial (GenericVar b fun l : κ ↦ d (some l)) K
  | ⟨none, m⟩ => C (P.coeff (m : σ →₀ ℕ))
  | ⟨some l, m⟩ => X ⟨l, m⟩

theorem sectionMap_eq_aeval (P : MvPolynomial σ K) (F : MvPolynomial (GenericVar b d) K) :
    sectionMap b d P F = aeval (sectionSubst d P) F := by
  have h : sectionMap b d P = (aeval (sectionSubst (b := b) d P)).toRingHom := by
    refine ringHom_ext (fun a ↦ by simp) fun v ↦ ?_
    rcases v with ⟨_ | l, m⟩ <;> simp [sectionSubst]
  rw [h]
  rfl

/-- **The nonarchimedean bound**: `‖ρ(f)‖_v ≤ ‖f‖_v ‖P‖_v^D` if `f` has degree `D` in `u^{(0)}`. -/
theorem maxNorm_sectionMap_le {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (P : MvPolynomial σ K) {F : MvPolynomial (GenericVar b d) K} {D : ℕ}
    (hD : IsWeightedHomogeneous (groupWeight b d none) F D) :
    maxNorm v (sectionMap b d P F) ≤ maxNorm v F * maxNorm v P ^ D := by
  classical
  rw [sectionMap_eq_aeval]
  refine maxNorm_aeval_le hv _ F (mul_nonneg (maxNorm_nonneg _) (pow_nonneg (maxNorm_nonneg _) _))
    fun m hm ↦ mul_le_mul (le_maxNorm F m) ?_
      (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (maxNorm_nonneg _) _) (maxNorm_nonneg F)
  have hg : ∀ x, maxNorm v (sectionSubst d P x) ≤ maxNorm v P ^ groupWeight b d none x := by
    rintro ⟨_ | l, m'⟩
    · simpa [sectionSubst, groupWeight] using le_maxNorm P _
    · simp [sectionSubst, groupWeight]
  calc m.prod (fun x k ↦ maxNorm v (sectionSubst d P x) ^ k)
      ≤ m.prod (fun x k ↦ (maxNorm v P ^ groupWeight b d none x) ^ k) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (maxNorm_nonneg _) _)
          fun x _ ↦ pow_le_pow_left₀ (maxNorm_nonneg _) (hg x) _
    _ = maxNorm v P ^ D := by
        rw [← hD (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.prod, Finsupp.sum]
        simp_rw [← pow_mul]
        rw [Finset.prod_pow_eq_pow_sum]
        simp [mul_comm]

end Subst

section Arch

variable {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι} {K : Type} [Field K]
  {κ : Type} [Fintype κ] {d : Option κ → ι → ℕ}

/-- **The archimedean bound** (Rémond's Lemma 2.1 (2) with Prop. 2.16): if `f = res_d(I)` has
degree `D` in `u^{(0)}`, then `log M(α ρ(f)) ≤ log M(α f) + D log ‖P‖_φ`. -/
theorem gaussLogMahler_sectionMap_le (hb : Function.Surjective b)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsWeightedHomogeneous (multiWeight b))
    (hdim : (hilbertPoly b I).totalDegree ≤ Fintype.card κ) (P : MvPolynomial σ K)
    (φ : K →+* ℂ) {D : ℕ} (hD : IsWeightedHomogeneous (groupWeight b d none) (resForm b K d I) D)
    (hne : sectionMap b d P (resForm b K d I) ≠ 0) :
    gaussLogMahler (scaleVars remodelWeight (map φ (sectionMap b d P (resForm b K d I)))) ≤
      gaussLogMahler (scaleVars remodelWeight (map φ (resForm b K d I))) +
        D * log √(∑ v : GenericVar b (fun _ : Unit ↦ d none),
          ‖φ (P.coeff (v.2 : σ →₀ ℕ))‖ ^ 2 / blockMultinomial b (v.2 : σ →₀ ℕ)) := by
  classical
  have hcard : (hilbertPoly b I).totalDegree + 1 ≤ Nat.card (Option κ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option]
    omega
  set f := resForm b K d I
  set G := rename (sectionVar b d) (scaleVars remodelWeight (map φ f))
  set a : GenericVar b (fun _ : Unit ↦ d none) → ℂ := fun v ↦ φ (P.coeff v.2) / remodelWeight v
  have h1 : specLeft a G = scaleVars remodelWeight (map φ (sectionMap b d P f)) := by
    have h : (specLeft a).toRingHom.comp ((rename (sectionVar b d)).toRingHom.comp
        ((scaleVars remodelWeight).toRingHom.comp (map φ))) =
        (scaleVars remodelWeight).toRingHom.comp ((map φ).comp (sectionMap b d P)) := by
      refine ringHom_ext (fun k ↦ by simp [specLeft, scaleVars]) fun v ↦ ?_
      rcases v with ⟨_ | l, m⟩
      · simp only [specLeft, scaleVars, sectionVar, a, AlgHom.toRingHom_eq_coe, RingHom.coe_comp,
          RingHom.coe_coe, Function.comp_apply, map_X, sectionMap_X_none, map_C, algHom_C,
          algebraMap_eq, aeval_X, rename_X, map_mul, Equiv.coe_fn_mk, Sum.elim_inl]
        rw [← C_mul]
        congr 1
        exact mul_div_cancel₀ _ (remodelWeight_ne_zero
          (⟨(), m⟩ : GenericVar b (fun _ : Unit ↦ d none)))
      · simp [specLeft, scaleVars, sectionVar]
        rfl
    exact RingHom.congr_fun h f
  have h2 : IsWeightedHomogeneous (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) G D := by
    refine IsWeightedHomogeneous.rename (w := groupWeight b d none) (fun v ↦ ?_) ?_
    · rcases v with ⟨_ | l, m⟩ <;> simp [sectionVar, groupWeight]
    · exact (hD.map φ).aeval_of_algebra _ fun v ↦ (isWeightedHomogeneous_X ℂ _ v).C_mul _
  have h3 : ∀ z, ∃ (c : ℂ) (Z : Multiset (GenericVar b (fun _ : Unit ↦ d none) → ℂ)),
      specRight z G = C c * (Z.map fun x ↦ ∑ t, C (x t) * X t).prod := by
    intro z
    set y : GenericVar b (fun l : κ ↦ d (some l)) → ℂ := fun v ↦ remodelWeight v * z v
    have hs : specRight z G = scaleVars remodelWeight (specEval b φ y f) := by
      have h : (specRight z).toRingHom.comp ((rename (sectionVar b d)).toRingHom.comp
          ((scaleVars remodelWeight).toRingHom.comp (map φ))) =
          (scaleVars remodelWeight).toRingHom.comp (specEval b φ y) := by
        refine ringHom_ext (fun k ↦ by simp [specRight, scaleVars, specEval]) fun v ↦ ?_
        rcases v with ⟨_ | l, m⟩
        · simp [specRight, scaleVars, sectionVar, specEval]
          rfl
        · simp only [specRight, scaleVars, sectionVar, specEval, y, AlgHom.toRingHom_eq_coe,
            RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, map_X, aeval_X, rename_X,
            map_mul, aeval_C, rename_C, Equiv.coe_fn_mk, Sum.elim_inr, algebraMap_eq,
            coe_eval₂Hom, eval₂_X]
          rfl
      exact RingHom.congr_fun h f
    obtain ⟨c, Z, -, hcZ⟩ := exists_specEval_resForm_eq hb hI hcard φ y
    refine ⟨c, Z.map fun x v ↦ remodelWeight v * ∏ s, x s ^ (v.2 : σ →₀ ℕ) s, ?_⟩
    rw [hs, hcZ, map_mul, map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    · simp [scaleVars]
    · congr 1
      refine Multiset.map_congr rfl fun x _ ↦ ?_
      exact scaleVars_pointForm _ x
  have ha : specLeft a G ≠ 0 := by
    rw [h1]
    exact scaleVars_ne_zero remodelWeight_ne_zero fun h ↦
      hne (map_injective φ φ.injective (by rw [h, map_zero]))
  have key := gaussLogMahler_specLeft_le_of_isWeightedHomogeneous a h2 h3 ha
  rw [h1, gaussLogMahler_rename (sectionVar b d).injective] at key
  refine key.trans_eq ?_
  congr 4
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [a, remodelWeight, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]

theorem bombieriNorm_eq_sqrt_sum {δ : ι → ℕ} {P : MvPolynomial σ K}
    (hP : IsWeightedHomogeneous (multiWeight b) P δ) {φ : K →+* ℂ} {v : AbsoluteValue K ℝ}
    (hv : ∀ x, v x = ‖φ x‖) :
    bombieriNorm b v P = √(∑ u : GenericVar b (fun _ : Unit ↦ δ),
      ‖φ (P.coeff (u.2 : σ →₀ ℕ))‖ ^ 2 / blockMultinomial b (u.2 : σ →₀ ℕ)) := by
  rw [bombieriNorm, ← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.univ_unique,
    Finset.sum_singleton, Finset.sum_coe_sort (blockMonomials b δ)
      (fun m ↦ ‖φ (P.coeff m)‖ ^ 2 / blockMultinomial b m)]
  congr 1
  refine Finset.sum_subset (fun m hm ↦ mem_blockMonomials.2 (hP (mem_support_iff.1 hm)))
    (fun m _ hm ↦ by rw [notMem_support_iff.1 hm]; simp) |>.trans ?_
  simp [hv]

end Arch

section Global

open Height Height.AdmissibleAbsValues

variable {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι} {K : Type} [Field K]
  [AdmissibleAbsValues K] {κ : Type} [Fintype κ] {d : Option κ → ι → ℕ}

/-- **The height of a hypersurface section** (Rémond, LNM 1752, Ch. 7, proof of Thm 3.4): if
`f = res_d(I)` has degree `D` in `u^{(0)}` and `P` is a form of multidegree `d₀`, then
`h(α ρ(f)) ≤ h(α f) + D h_m(P)`. -/
theorem gaussHeight_sectionMap_le (hK : ArchEmbedded K) (hb : Function.Surjective b)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsWeightedHomogeneous (multiWeight b))
    (hdim : (hilbertPoly b I).totalDegree ≤ Fintype.card κ) {P : MvPolynomial σ K}
    (hP : IsWeightedHomogeneous (multiWeight b) P (d none)) (hP0 : P ≠ 0) {D : ℕ}
    (hD : IsWeightedHomogeneous (groupWeight b d none) (resForm b K d I) D)
    (hne : sectionMap b d P (resForm b K d I) ≠ 0) :
    gaussHeight remodelWeight (sectionMap b d P (resForm b K d I)) ≤
      gaussHeight remodelWeight (resForm b K d I) + D * bombieriLogHeight b P := by
  have hcard : (hilbertPoly b I).totalDegree + 1 ≤ Nat.card (Option κ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option]
    omega
  set f := resForm b K d I
  have hf0 : f ≠ 0 := resForm_ne_zero hb hI hcard
  simp only [gaussHeight, hne, hf0, ↓reduceIte, bombieriLogHeight_of_ne_zero b hP0]
  have hpos : ∀ F : MvPolynomial (GenericVar b fun l : κ ↦ d (some l)) K, F ≠ 0 →
      0 < (archAbsVal.map fun v ↦ archMahler remodelWeight v F).prod := fun F _ ↦
    Multiset.prod_pos fun _ hx ↦ by
      obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 hx
      exact archMahler_pos _ _ _
  have hposf : 0 < (archAbsVal.map fun v ↦ archMahler remodelWeight v f).prod :=
    Multiset.prod_pos fun _ hx ↦ by
      obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 hx
      exact archMahler_pos _ _ _
  have hB : 0 < (archAbsVal.map fun v ↦ bombieriNorm b v P).prod :=
    Multiset.prod_pos fun _ hx ↦ by
      obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 hx
      exact bombieriNorm_pos b v hP0
  have hNP : 0 < ∏ᶠ v : nonarchAbsVal (K := K), maxNorm v.val P := finprod_maxNorm_pos hP0
  -- the archimedean places
  have hA : (archAbsVal.map fun v ↦ archMahler remodelWeight v (sectionMap b d P f)).prod ≤
      (archAbsVal.map fun v ↦ archMahler remodelWeight v f).prod *
        (archAbsVal.map fun v ↦ bombieriNorm b v P).prod ^ D := by
    rw [← Multiset.prod_map_pow, ← Multiset.prod_map_mul]
    refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ (archMahler_pos _ _ _).le)
      fun v hv ↦ ?_
    have h := hK v hv
    rw [archMahler_of h, archMahler_of h, bombieriNorm_eq_sqrt_sum hP h.choose_spec]
    have key := gaussLogMahler_sectionMap_le hb hI hdim P h.choose hD hne
    have hs := bombieriNorm_eq_sqrt_sum hP h.choose_spec ▸ bombieriNorm_pos b v hP0
    calc exp (gaussLogMahler (scaleVars remodelWeight (map h.choose (sectionMap b d P f))))
        ≤ exp (gaussLogMahler (scaleVars remodelWeight (map h.choose f)) +
            D * log √(∑ u : GenericVar b (fun _ : Unit ↦ d none),
              ‖h.choose (P.coeff (u.2 : σ →₀ ℕ))‖ ^ 2 / blockMultinomial b (u.2 : σ →₀ ℕ))) :=
          exp_le_exp.2 key
      _ = _ := by rw [exp_add, exp_nat_mul, exp_log hs]
  -- the nonarchimedean places
  have hN : ∏ᶠ v : nonarchAbsVal (K := K), maxNorm v.val (sectionMap b d P f) ≤
      (∏ᶠ v : nonarchAbsVal (K := K), maxNorm v.val f) *
        (∏ᶠ v : nonarchAbsVal (K := K), maxNorm v.val P) ^ D := by
    have h1 := hasFiniteMulSupport_maxNorm (K := K) hne
    have h2 := hasFiniteMulSupport_maxNorm (K := K) hf0
    have h3 := hasFiniteMulSupport_maxNorm (K := K) hP0
    set S := (h1.union (h2.union h3)).toFinset
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) fun x hx ↦ by simp [S, hx],
      finprod_eq_prod_of_mulSupport_subset _ (s := S) fun x hx ↦ by simp [S, hx],
      finprod_eq_prod_of_mulSupport_subset _ (s := S) fun x hx ↦ by simp [S, hx],
      ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ maxNorm_nonneg _) fun v _ ↦
      maxNorm_sectionMap_le (isNonarchimedean _ v.2) P hD
  have hNf : 0 < ∏ᶠ v : nonarchAbsVal (K := K), maxNorm v.val f := finprod_maxNorm_pos hf0
  have hN' : 0 < ∏ᶠ v : nonarchAbsVal (K := K), maxNorm v.val (sectionMap b d P f) :=
    finprod_maxNorm_pos hne
  change log (_ * _) ≤ log (_ * _) + D * log (_ * ∏ᶠ v : nonarchAbsVal (K := K), maxNorm v.val P)
  rw [← log_pow, ← log_mul (mul_pos hposf hNf).ne' (pow_pos (mul_pos hB hNP) _).ne']
  refine log_le_log (mul_pos (hpos _ hne) hN') ?_
  calc _ ≤ ((archAbsVal.map fun v ↦ archMahler remodelWeight v f).prod *
        (archAbsVal.map fun v ↦ bombieriNorm b v P).prod ^ D) *
        ((∏ᶠ v : nonarchAbsVal (K := K), maxNorm v.val f) *
          (∏ᶠ v : nonarchAbsVal (K := K), maxNorm v.val P) ^ D) :=
        mul_le_mul hA hN hN'.le (mul_pos hposf (pow_pos hB _)).le
    _ = _ := by ring

/-- **The arithmetic intersection inequality for resultant forms** (Rémond, LNM 1752, Ch. 7,
Thm 3.4 with Cor. 3.6): let `P` be a form of multidegree `δ ≠ 0`, not a zero divisor modulo `I`,
and `D` the degree of `res_{(δ, d')}(I)` in its first form. Then
`h(α res_{d'}(I + (P))) ≤ ∑_i δ_i h(α res_{(ε_i, d')}(I)) + D h_m(P)`. -/
theorem gaussHeight_resForm_sup_le (hK : ArchEmbedded K) (hb : Function.Surjective b)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsWeightedHomogeneous (multiWeight b)) [Nonempty κ]
    (hdim : (hilbertPoly b I).totalDegree ≤ Fintype.card κ) {δ : ι → ℕ} (hδ : δ ≠ 0)
    {d' : κ → ι → ℕ} {P : MvPolynomial σ K} (hP : IsWeightedHomogeneous (multiWeight b) P δ)
    (hP0 : P ≠ 0) (hcol : I.colon {P} = I) {D : ℕ}
    (hD : IsWeightedHomogeneous (groupWeight b (leftIndex δ d') none)
      (resForm b K (leftIndex δ d') I) D) :
    gaussHeight remodelWeight (resForm b K d' (I ⊔ Ideal.span {P})) ≤
      ∑ i, (δ i : ℝ) *
          gaussHeight remodelWeight (resForm b K (leftIndex (Pi.single i 1) d') I) +
        D * bombieriLogHeight b P := by
  have hJ : (I ⊔ Ideal.span {P}).IsWeightedHomogeneous (multiWeight b) :=
    hI.sup (isWeightedHomogeneous_span fun x hx ↦ ⟨δ, (Set.mem_singleton_iff.mp hx) ▸ hP⟩)
  have hHJ : hilbertPoly b (I ⊔ Ideal.span {P}) =
      hilbertPoly b I - shiftPoly δ (hilbertPoly b I) :=
    hilbertPoly_sup_span_singleton_of_colon_eq hb hI hP hP0 hcol
  have hcardJ : (hilbertPoly b (I ⊔ Ideal.span {P})).totalDegree + 1 ≤ Nat.card κ := by
    rw [Nat.card_eq_fintype_card]
    by_cases h0 : (hilbertPoly b I).totalDegree = 0
    · rw [hHJ, totalDegree_eq_zero_iff_eq_C.mp h0, shiftPoly_C, sub_self, totalDegree_zero]
      exact Fintype.card_pos
    · have := totalDegree_sub_shiftPoly_le δ (hilbertPoly b I)
      rw [hHJ]
      omega
  have hres : resForm b K d' (I ⊔ Ideal.span {P}) ≠ 0 := resForm_ne_zero hb hJ hcardJ
  obtain ⟨u, hu₀⟩ := associated_sectionMap_resForm (d := leftIndex δ d') hb hI hP hP0 hcol hdim
  have hu : sectionMap b (leftIndex δ d') P (resForm b K (leftIndex δ d') I) * ↑u =
      resForm b K d' (I ⊔ Ideal.span {P}) := hu₀
  obtain ⟨c, hc, hcu⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  have hne : sectionMap b (leftIndex δ d') P (resForm b K (leftIndex δ d') I) ≠ 0 := fun h0 ↦
    hres (by rw [← hu, h0, zero_mul]; rfl)
  have heq : resForm b K d' (I ⊔ Ideal.span {P}) =
      C c * sectionMap b (leftIndex δ d') P (resForm b K (leftIndex δ d') I) := by
    rw [← hu, hcu, mul_comm]
    rfl
  have hw : ∀ t : GenericVar b d', remodelWeight t ≠ 0 := remodelWeight_ne_zero
  calc gaussHeight remodelWeight (resForm b K d' (I ⊔ Ideal.span {P}))
      = gaussHeight remodelWeight
          (sectionMap b (leftIndex δ d') P (resForm b K (leftIndex δ d') I)) := by
        rw [heq]
        exact gaussHeight_C_mul hK hw hc.ne_zero _
    _ ≤ gaussHeight remodelWeight (resForm b K (leftIndex δ d') I) + D * bombieriLogHeight b P :=
        gaussHeight_sectionMap_le hK hb hI hdim hP hP0 hD hne
    _ = _ := by rw [gaussHeight_resForm_leftIndex hK hb hI hdim hδ]

end Global

end MvPolynomial

end
end IntervalSource105
