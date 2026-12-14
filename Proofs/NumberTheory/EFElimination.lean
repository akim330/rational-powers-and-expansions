import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Proofs.NumberTheory.EFPolynomials
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Proofs.NumberTheory.EFBezout
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
Adapted for Lean 4.36 from rwst/Subspace-Theorems at commit
30cdebcd87e4d990b3f08e1b3828b3bda7883c06. See Subspace-LICENSE.txt.
The original copyright and authorship are recorded at each source
boundary. The port reuses the local qualitative development, groups
imports and encloses the source files in individual Lean sections.
-/

-- Upstream file STForMathlib/Probability/ComplexGaussian.lean
section IntervalSource73
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






-- Used only inside proofs.




/-!
# Products of complex Gaussians

`complexGaussian σ` is the product over a finite type `σ` of copies of the standard Gaussian
`stdGaussian ℂ` on `ℂ = ℝ²`. It is the measure behind the Gaussian Mahler measure of a
polynomial.

## Main results

* `ProbabilityTheory.map_sum_mul_complexGaussian`: the law of `∑ s, a s * z s` is that of
  `‖a‖₂ * w`, `w` standard Gaussian. This is the unitary invariance that the sphere measure of
  Rémond provides.
-/



open MeasureTheory Set Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal

namespace ProbabilityTheory

variable (σ : Type*) [Fintype σ]

/-- The product of standard Gaussians on `σ → ℂ`. -/
noncomputable def complexGaussian : Measure (σ → ℂ) :=
  Measure.pi fun _ : σ ↦ stdGaussian ℂ

instance : IsProbabilityMeasure (complexGaussian σ) := by
  rw [complexGaussian]
  infer_instance

variable {σ}

open Complex in
theorem inner_mul_left_complex (a z w : ℂ) : ⟪a * z, w⟫ = ⟪z, conj a * w⟫ := by
  simp [Complex.inner]
  ring

open Complex in
/-- The **law of a linear form** under `complexGaussian`: `∑ s, a s * z s` has the law of
`‖a‖₂ * w` with `w` standard Gaussian. -/
theorem map_sum_mul_complexGaussian (a : σ → ℂ) :
    (complexGaussian σ).map (fun z ↦ ∑ s, a s * z s) =
      (stdGaussian ℂ).map (fun w ↦ (√(∑ s, ‖a s‖ ^ 2) : ℂ) * w) := by
  apply Measure.ext_of_charFun
  ext t
  have hm : Measurable fun z : σ → ℂ ↦ ∑ s, a s * z s :=
    Finset.measurable_sum _ fun s _ ↦ (measurable_pi_apply s).const_mul _
  rw [charFun_apply, charFun_apply, integral_map hm.aemeasurable (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  simp_rw [inner_mul_left_complex, sum_inner, inner_mul_left_complex, ofReal_sum,
    Finset.sum_mul, Complex.exp_sum]
  rw [complexGaussian, integral_fintype_prod_eq_prod
    (f := fun s x ↦ cexp (⟪x, conj (a s) * t⟫ * I))]
  simp_rw [← charFun_apply, charFun_stdGaussian, ← Complex.exp_sum]
  congr 1
  simp only [conj_ofReal, norm_mul, ofReal_mul, mul_pow, RCLike.norm_conj, ← Finset.sum_div]
  have h : ((√(∑ s, ‖a s‖ ^ 2) : ℝ) : ℂ) ^ 2 = ∑ s, (‖a s‖ : ℂ) ^ 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    push_cast
    rfl
  rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), h, Finset.sum_mul,
    Finset.sum_neg_distrib]

/-! ### The real part, and a uniform bound for `log ‖w - a‖` -/

/-- The real part of a standard complex Gaussian is a standard real Gaussian. -/
theorem map_re_stdGaussian : (stdGaussian ℂ).map Complex.re = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_gaussianReal]
  have h : ∀ w : ℂ, ⟪w.re, t⟫ = ⟪w, (t : ℂ)⟫ := fun w ↦ by simp [Complex.inner, mul_comm]
  simp_rw [h, ← charFun_apply, charFun_stdGaussian]
  rw [Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
  simp [neg_div]

/-- Lines `re w = b` are null for the standard complex Gaussian. -/
theorem stdGaussian_re_eq (b : ℝ) : stdGaussian ℂ {w | w.re = b} = 0 := by
  have : {w : ℂ | w.re = b} = Complex.re ⁻¹' {b} := rfl
  rw [this, ← Measure.map_apply (by fun_prop) (measurableSet_singleton b), map_re_stdGaussian,
    gaussianReal_of_var_ne_zero 0 one_ne_zero]
  exact withDensity_absolutelyContinuous _ _ (Real.volume_singleton)

theorem gaussianPDF_zero_one_le_one (x : ℝ) : gaussianPDF 0 1 x ≤ 1 := by
  rw [gaussianPDF, ENNReal.ofReal_le_one, gaussianPDFReal]
  have h1 : 1 ≤ √(2 * π * (1 : NNReal)) := by
    rw [Real.one_le_sqrt]
    push_cast
    nlinarith [Real.two_le_pi]
  have h2 : rexp (-(x - 0) ^ 2 / (2 * (1 : NNReal))) ≤ 1 := by
    rw [exp_le_one_iff]
    push_cast
    nlinarith [sq_nonneg x]
  calc _ ≤ 1 * 1 := mul_le_mul (inv_le_one_of_one_le₀ h1) h2 (by positivity) zero_le_one
    _ = 1 := one_mul 1

theorem lintegral_gaussianReal_le {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂gaussianReal 0 1 ≤ ∫⁻ x, f x := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hf]
  exact lintegral_mono fun x ↦ mul_le_of_le_one_left (by simp) (gaussianPDF_zero_one_le_one x)

/-- The constant in `lintegral_enorm_log_norm_sub_le`. -/
noncomputable def gaussLogConst : ℝ≥0∞ :=
  ENNReal.ofReal (log 2) + ∫⁻ w, ‖w‖ₑ ∂stdGaussian ℂ + ∫⁻ x in Icc (-1) 1, ‖log x‖ₑ

theorem gaussLogConst_lt_top : gaussLogConst < ∞ := by
  have h1 : ∫⁻ w, ‖w‖ₑ ∂stdGaussian ℂ < ∞ :=
    (IsGaussian.integrable_id (μ := stdGaussian ℂ)).hasFiniteIntegral
  have h2 : ∫⁻ x in Icc (-1 : ℝ) 1, ‖log x‖ₑ < ∞ :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).1
      (intervalIntegral.intervalIntegrable_log' (a := -1) (b := 1))).hasFiniteIntegral
  simp [gaussLogConst, h1, h2]

theorem ofReal_posLog_inv_abs_le (x : ℝ) :
    ENNReal.ofReal (log⁺ |x|⁻¹) ≤ (Icc (-1) 1).indicator (fun x ↦ ‖log x‖ₑ) x := by
  by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · rw [indicator_of_mem hx, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.norm_eq_abs, abs_log_eq_posLog_add_posLog_inv, ← posLog_abs x⁻¹, abs_inv]
    linarith [posLog_nonneg (x := x)]
  · rw [indicator_of_notMem hx, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
    refine (posLog_eq_zero_iff _).2 ?_ |>.le
    rw [abs_inv, abs_abs]
    refine inv_le_one_of_one_le₀ ?_
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;>
      linarith

theorem lintegral_posLog_inv_le (b : ℝ) :
    ∫⁻ x, ENNReal.ofReal (log⁺ |x - b|⁻¹) ∂gaussianReal 0 1 ≤
      ∫⁻ x in Icc (-1) 1, ‖log x‖ₑ := by
  have hm : Measurable fun x : ℝ ↦ ENNReal.ofReal (log⁺ |x|⁻¹) :=
    ENNReal.measurable_ofReal.comp (continuous_posLog.measurable.comp
      (measurable_inv.comp continuous_abs.measurable))
  refine (lintegral_gaussianReal_le (f := fun x ↦ ENNReal.ofReal (log⁺ |x - b|⁻¹))
    (hm.comp (measurable_sub_const b))).trans ?_
  rw [lintegral_sub_right_eq_self (fun x ↦ ENNReal.ofReal (log⁺ |x|⁻¹)) b,
    ← lintegral_indicator measurableSet_Icc]
  exact lintegral_mono ofReal_posLog_inv_abs_le

theorem enorm_log_norm_sub_le {w a : ℂ} (hw : w.re ≠ a.re) :
    ‖log ‖w - a‖‖ₑ ≤ ENNReal.ofReal (log⁺ ‖a‖) + (ENNReal.ofReal (log 2) + ‖w‖ₑ) +
      ENNReal.ofReal (log⁺ |w.re - a.re|⁻¹) := by
  have hre : 0 < |w.re - a.re| := abs_pos.2 (sub_ne_zero.2 hw)
  have hle : |w.re - a.re| ≤ ‖w - a‖ := by
    simpa using Complex.abs_re_le_norm (w - a)
  have h1 : log⁺ ‖w - a‖ ≤ log⁺ ‖a‖ + (log 2 + ‖w‖) := by
    rw [sub_eq_add_neg]
    have := posLog_norm_add_le w (-a)
    rw [norm_neg] at this
    linarith [posLog_le_abs ‖w‖, abs_norm w]
  have h2 : log⁺ ‖w - a‖⁻¹ ≤ log⁺ |w.re - a.re|⁻¹ :=
    Real.posLog_le_posLog (by linarith [inv_nonneg.2 (norm_nonneg (w - a))])
      (inv_anti₀ hre hle)
  rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs,
    abs_log_eq_posLog_add_posLog_inv, ← ENNReal.ofReal_add (log_nonneg one_le_two) (norm_nonneg _),
    ← ENNReal.ofReal_add (posLog_nonneg) (add_nonneg (log_nonneg one_le_two) (norm_nonneg _)),
    ← ENNReal.ofReal_add (add_nonneg posLog_nonneg
      (add_nonneg (log_nonneg one_le_two) (norm_nonneg _))) posLog_nonneg]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- A bound for `∫ |log ‖w - a‖|` uniform in `a` up to `log⁺ ‖a‖`. -/
theorem lintegral_enorm_log_norm_sub_le (a : ℂ) :
    ∫⁻ w, ‖log ‖w - a‖‖ₑ ∂stdGaussian ℂ ≤ ENNReal.ofReal (log⁺ ‖a‖) + gaussLogConst := by
  have hae : ∀ᵐ w ∂stdGaussian ℂ, w.re ≠ a.re := by
    rw [ae_iff]
    simpa using stdGaussian_re_eq a.re
  refine (lintegral_mono_ae (hae.mono fun w hw ↦ enorm_log_norm_sub_le hw)).trans ?_
  rw [lintegral_add_right _ (by fun_prop), lintegral_add_left (by fun_prop),
    lintegral_add_left (by fun_prop), lintegral_const, lintegral_const, measure_univ, mul_one,
    mul_one]
  have h3 : ∫⁻ w, ENNReal.ofReal (log⁺ |w.re - a.re|⁻¹) ∂stdGaussian ℂ ≤
      ∫⁻ x in Icc (-1) 1, ‖log x‖ₑ := by
    have hm : Measurable fun x : ℝ ↦ ENNReal.ofReal (log⁺ |x - a.re|⁻¹) :=
      ENNReal.measurable_ofReal.comp (continuous_posLog.measurable.comp
        (measurable_inv.comp (continuous_abs.measurable.comp (measurable_sub_const _))))
    rw [← lintegral_map hm (by fun_prop), map_re_stdGaussian]
    exact lintegral_posLog_inv_le a.re
  rw [gaussLogConst, add_assoc]
  gcongr

/-! ### Polynomials in one variable -/

section OneVariable

open Polynomial

theorem enorm_log_norm_mul_prod_le (c w : ℂ) (s : Multiset ℂ) :
    ‖log ‖c * (s.map fun r ↦ w - r).prod‖‖ₑ ≤
      ‖log ‖c‖‖ₑ + (s.map fun r ↦ ‖log ‖w - r‖‖ₑ).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      mul_left_comm]
    by_cases h₁ : w - r = 0
    · simp [h₁]
    by_cases h₂ : c * (s.map fun r ↦ w - r).prod = 0
    · simp [h₂]
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 h₁) (norm_ne_zero_iff.2 h₂)]
    calc _ ≤ ‖log ‖w - r‖‖ₑ + ‖log ‖c * (s.map fun r ↦ w - r).prod‖‖ₑ := eNorm_add_le _ _
      _ ≤ _ := by
        rw [add_left_comm]
        gcongr

theorem enorm_log_norm_eval_le (p : ℂ[X]) (w : ℂ) :
    ‖log ‖p.eval w‖‖ₑ ≤ ‖log ‖p.leadingCoeff‖‖ₑ + (p.roots.map fun r ↦ ‖log ‖w - r‖‖ₑ).sum := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p)
    IsAlgClosed.card_roots_eq_natDegree]
  rw [eval_mul, eval_C, eval_multiset_prod]
  simp only [Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C]
  exact enorm_log_norm_mul_prod_le _ _ _

theorem lintegral_sum_enorm_log_norm_sub_le (s : Multiset ℂ) :
    ∫⁻ w, (s.map fun r ↦ ‖log ‖w - r‖‖ₑ).sum ∂stdGaussian ℂ ≤
      (s.map fun r ↦ ENNReal.ofReal (log⁺ ‖r‖)).sum + s.card * gaussLogConst := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    rw [lintegral_add_left (by fun_prop)]
    calc _ ≤ (ENNReal.ofReal (log⁺ ‖r‖) + gaussLogConst) +
          ((s.map fun r ↦ ENNReal.ofReal (log⁺ ‖r‖)).sum + s.card * gaussLogConst) :=
          add_le_add (lintegral_enorm_log_norm_sub_le r) ih
      _ = _ := by push_cast; ring

/-- Landau's inequality, logarithmic form: `∑ log⁺ |r| ≤ log ‖p‖₁ - log |lead p|`. -/
theorem sum_posLog_roots_le {p : ℂ[X]} (hp : p ≠ 0) :
    (p.roots.map fun r ↦ log⁺ ‖r‖).sum ≤
      log (p.sum fun _ a ↦ ‖a‖) - log ‖p.leadingCoeff‖ := by
  have hl : 0 < ‖p.leadingCoeff‖ := norm_pos_iff.2 (leadingCoeff_ne_zero.2 hp)
  have hprod : 0 < (p.roots.map fun r ↦ max 1 ‖r‖).prod :=
    Multiset.prod_pos fun x hx ↦ by
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hx
      exact lt_max_of_lt_left one_pos
  have h := (mahlerMeasure_eq_leadingCoeff_mul_prod_roots p).symm.trans_le
    (mahlerMeasure_le_sum_norm_coeff p)
  have hlog : (p.roots.map fun r ↦ log⁺ ‖r‖).sum =
      log (p.roots.map fun r ↦ max 1 ‖r‖).prod := by
    rw [Real.log_multiset_prod, Multiset.map_map]
    · exact congrArg Multiset.sum (Multiset.map_congr rfl fun r _ ↦
        posLog_eq_log_max_one (norm_nonneg r))
    · intro x hx
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hx
      exact (lt_max_of_lt_left one_pos).ne'
  rw [hlog, le_sub_iff_add_le, ← Real.log_mul hprod.ne' hl.ne', mul_comm]
  exact Real.log_le_log (mul_pos hl hprod) h

/-- The **one-variable bound**: `∫ |log |p(w)|| ≤ 2 |log |lead p|| + log⁺ ‖p‖₁ + deg p · C`. -/
theorem lintegral_enorm_log_norm_eval_le {p : ℂ[X]} (hp : p ≠ 0) :
    ∫⁻ w, ‖log ‖p.eval w‖‖ₑ ∂stdGaussian ℂ ≤
      2 * ‖log ‖p.leadingCoeff‖‖ₑ + ENNReal.ofReal (log⁺ (p.sum fun _ a ↦ ‖a‖)) +
        p.natDegree * gaussLogConst := by
  refine (lintegral_mono fun w ↦ enorm_log_norm_eval_le p w).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  refine (add_le_add_right (lintegral_sum_enorm_log_norm_sub_le p.roots) _).trans ?_
  rw [IsAlgClosed.card_roots_eq_natDegree, ← add_assoc]
  gcongr ?_ + _
  have hsum : (p.roots.map fun r ↦ ENNReal.ofReal (log⁺ ‖r‖)).sum =
      ENNReal.ofReal (p.roots.map fun r ↦ log⁺ ‖r‖).sum := by
    induction p.roots using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.map_cons, Multiset.sum_cons,
        ENNReal.ofReal_add posLog_nonneg (Multiset.sum_nonneg fun x hx ↦ by
          obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hx
          exact posLog_nonneg)]
  rw [hsum, two_mul, add_assoc]
  gcongr _ + ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) posLog_nonneg]
  refine ENNReal.ofReal_le_ofReal ((sum_posLog_roots_le hp).trans ?_)
  have h : log (p.sum fun _ a ↦ ‖a‖) ≤ log⁺ (p.sum fun _ a ↦ ‖a‖) := le_max_right _ _
  rw [Real.norm_eq_abs]
  linarith [neg_abs_le (log ‖p.leadingCoeff‖)]

end OneVariable

/-! ### Polynomials in several variables -/

section Several

instance : NullSingletonClass (stdGaussian ℂ) where
  measure_singleton w := measure_mono_null (fun z hz ↦ by simp [Set.mem_singleton_iff.1 hz])
    (stdGaussian_re_eq w.re)

/-- Integration over `Fin (n + 1) → ℂ` splits off the first coordinate. -/
theorem lintegral_complexGaussian_succ {n : ℕ} {f : (Fin (n + 1) → ℂ) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ z, f z ∂complexGaussian (Fin (n + 1)) =
      ∫⁻ z, ∫⁻ w, f (Fin.cons w z) ∂stdGaussian ℂ ∂complexGaussian (Fin n) := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ stdGaussian ℂ) 0).symm
  rw [complexGaussian, ← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) f,
    lintegral_prod_symm (f := fun a ↦ f ((MeasurableEquiv.piFinSuccAbove _ 0).symm a))
      (hf.comp (MeasurableEquiv.measurable _)).aemeasurable]
  refine lintegral_congr fun z ↦ lintegral_congr fun w ↦ ?_
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']

theorem complexGaussian_succ_apply {n : ℕ} {S : Set (Fin (n + 1) → ℂ)} (hS : MeasurableSet S) :
    complexGaussian (Fin (n + 1)) S =
      ∫⁻ z, stdGaussian ℂ {w | Fin.cons w z ∈ S} ∂complexGaussian (Fin n) := by
  rw [← lintegral_indicator_one hS, lintegral_complexGaussian_succ (measurable_one.indicator hS)]
  refine lintegral_congr fun z ↦ ?_
  have h : MeasurableSet {w : ℂ | Fin.cons w z ∈ S} :=
    have hc : Measurable fun w : ℂ ↦ (Fin.cons w z : Fin (n + 1) → ℂ) :=
      Measurable.of_eval fun i ↦ by
        induction i using Fin.cases <;> simp [measurable_id', measurable_const]
    hS.preimage hc
  rw [← lintegral_indicator_one h]
  rfl

open MvPolynomial in
theorem eval_cons_eq (n : ℕ) (F : MvPolynomial (Fin (n + 1)) ℂ) (w : ℂ) (z : Fin n → ℂ) :
    eval (Fin.cons w z) F = ((finSuccEquiv ℂ n F).map (eval z)).eval w :=
  eval_eq_eval_mv_eval' z w F

open MvPolynomial in
/-- The zero set of a nonzero polynomial is null for `complexGaussian`. -/
theorem complexGaussian_eval_eq_zero_fin (n : ℕ) :
    ∀ F : MvPolynomial (Fin n) ℂ, F ≠ 0 → complexGaussian (Fin n) {z | eval z F = 0} = 0 := by
  induction n with
  | zero =>
    intro F hF
    convert measure_empty (μ := complexGaussian (Fin 0)) using 1
    congr 1
    refine Set.eq_empty_of_forall_notMem fun z hz ↦ ?_
    rw [Set.mem_ofPred_eq, eq_C_of_isEmpty F, eval_C] at hz
    exact hF (by rw [eq_C_of_isEmpty F, hz, C_0])
  | succ n ih =>
    intro F hF
    set G := finSuccEquiv ℂ n F
    have hG : G ≠ 0 := (finSuccEquiv ℂ n).injective.ne (by simpa using hF)
    have hL := ih _ (Polynomial.leadingCoeff_ne_zero.2 hG)
    rw [complexGaussian_succ_apply (measurableSet_eq_fun (MvPolynomial.continuous_eval F).measurable
      measurable_const)]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hL] with z hz
    have hz : eval z G.leadingCoeff ≠ 0 := hz
    have hq : G.map (eval z) ≠ 0 := fun h ↦ hz (by
      rw [← Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hz, h,
        Polynomial.leadingCoeff_zero])
    refine measure_mono_null (fun w hw ↦ ?_) ((G.map (eval z)).roots.toFinset.finite_toSet
      |>.measure_zero _)
    rw [Set.mem_ofPred_eq, eval_cons_eq] at hw
    simpa [Polynomial.mem_roots hq] using hw

theorem measurable_enorm_log_norm_eval {τ : Type*} [Countable τ] (F : MvPolynomial τ ℂ) :
    Measurable fun z : τ → ℂ ↦ ‖log ‖MvPolynomial.eval z F‖‖ₑ :=
  (MvPolynomial.continuous_eval F).measurable.norm.log.eNorm

theorem posLog_le_abs_log (x : ℝ) : log⁺ x ≤ |log x| := by
  rw [abs_log_eq_posLog_add_posLog_inv]
  linarith [posLog_nonneg (x := x⁻¹)]

open MvPolynomial in
/-- The pointwise bound behind `lintegral_enorm_log_norm_eval_lt_top_fin`. -/
theorem lintegral_enorm_log_norm_eval_cons_le {n : ℕ} (F : MvPolynomial (Fin (n + 1)) ℂ)
    {z : Fin n → ℂ} (hz : eval z (finSuccEquiv ℂ n F).leadingCoeff ≠ 0) :
    ∫⁻ w, ‖log ‖eval (Fin.cons w z) F‖‖ₑ ∂stdGaussian ℂ ≤
      2 * ‖log ‖eval z (finSuccEquiv ℂ n F).leadingCoeff‖‖ₑ +
        (ENNReal.ofReal (log ((finSuccEquiv ℂ n F).natDegree + 1)) +
          ∑ i ∈ Finset.range ((finSuccEquiv ℂ n F).natDegree + 1),
            ‖log ‖eval z ((finSuccEquiv ℂ n F).coeff i)‖‖ₑ) +
        (finSuccEquiv ℂ n F).natDegree * gaussLogConst := by
  set G := finSuccEquiv ℂ n F
  have hq : G.map (eval z) ≠ 0 := fun h ↦ hz (by
    rw [← Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hz, h,
      Polynomial.leadingCoeff_zero])
  simp_rw [eval_cons_eq]
  refine (lintegral_enorm_log_norm_eval_le hq).trans ?_
  rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hz,
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hz]
  gcongr
  rw [Polynomial.sum_over_range' _ (fun _ ↦ norm_zero) (G.natDegree + 1)
    (by rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hz]; omega)]
  simp_rw [Polynomial.coeff_map]
  have h1 : log⁺ (∑ i ∈ Finset.range (G.natDegree + 1), ‖eval z (G.coeff i)‖) ≤
      log (G.natDegree + 1) + ∑ i ∈ Finset.range (G.natDegree + 1),
        |log ‖eval z (G.coeff i)‖| := by
    refine (posLog_sum _ _).trans ?_
    rw [Finset.card_range]
    push_cast
    gcongr with i
    exact posLog_le_abs_log _
  refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (log_nonneg (by simp)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp_rw [← Real.norm_eq_abs, ofReal_norm]

open MvPolynomial in
/-- `log |F|` has finite `L¹` norm for `complexGaussian` (for `F = 0` it vanishes). -/
theorem lintegral_enorm_log_norm_eval_lt_top_fin (n : ℕ) :
    ∀ F : MvPolynomial (Fin n) ℂ,
      ∫⁻ z, ‖log ‖eval z F‖‖ₑ ∂complexGaussian (Fin n) < ∞ := by
  induction n with
  | zero =>
    intro F
    rw [eq_C_of_isEmpty F]
    simp
  | succ n ih =>
    intro F
    by_cases hF : F = 0
    · simp [hF]
    set G := finSuccEquiv ℂ n F
    have hG : G ≠ 0 := (finSuccEquiv ℂ n).injective.ne (by simpa using hF)
    have hL := complexGaussian_eval_eq_zero_fin n _ (Polynomial.leadingCoeff_ne_zero.2 hG)
    rw [lintegral_complexGaussian_succ (measurable_enorm_log_norm_eval F)]
    refine (lintegral_mono_ae ?_).trans_lt (b := ∫⁻ z, 2 * ‖log ‖eval z G.leadingCoeff‖‖ₑ +
        (ENNReal.ofReal (log (G.natDegree + 1)) +
          ∑ i ∈ Finset.range (G.natDegree + 1), ‖log ‖eval z (G.coeff i)‖‖ₑ) +
        G.natDegree * gaussLogConst ∂complexGaussian (Fin n)) ?_
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hL] with z hz
      exact lintegral_enorm_log_norm_eval_cons_le F hz
    rw [lintegral_add_right _ measurable_const, lintegral_add_left
      ((measurable_enorm_log_norm_eval _).const_mul _), lintegral_const_mul _
      (measurable_enorm_log_norm_eval _), lintegral_add_left measurable_const, lintegral_finsetSum _
      fun i _ ↦ measurable_enorm_log_norm_eval _]
    simp only [lintegral_const, measure_univ, mul_one]
    refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) (ih _),
      ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.sum_lt_top.2 fun i _ ↦ ih _⟩⟩,
      ENNReal.mul_lt_top (by simp) gaussLogConst_lt_top⟩

open MvPolynomial in
theorem eval_piCongrLeft_rename {τ : Type*} {n : ℕ} (e : τ ≃ Fin n) (F : MvPolynomial τ ℂ)
    (z : τ → ℂ) :
    eval (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) e z) (rename e F) = eval z F := by
  have : (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) e z) ∘ e = z :=
    _root_.funext fun s ↦ MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℂ) e z s
  rw [eval_rename, this]

theorem measurePreserving_piCongrLeft_complexGaussian {n : ℕ} (e : σ ≃ Fin n) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) e) (complexGaussian σ)
      (complexGaussian (Fin n)) :=
  measurePreserving_piCongrLeft (fun _ : Fin n ↦ stdGaussian ℂ) e

open MvPolynomial in
/-- The zero set of a nonzero polynomial is null for `complexGaussian`. -/
theorem complexGaussian_eval_eq_zero {F : MvPolynomial σ ℂ} (hF : F ≠ 0) :
    complexGaussian σ {z | eval z F = 0} = 0 := by
  set e := Fintype.equivFin σ
  have h := complexGaussian_eval_eq_zero_fin _ (rename e F)
    ((rename_injective _ e.injective).ne (by simpa using hF))
  rw [← (measurePreserving_piCongrLeft_complexGaussian e).measure_preimage
    (measurableSet_eq_fun (MvPolynomial.continuous_eval _).measurable
      measurable_const).nullMeasurableSet] at h
  convert h using 2
  ext z
  simp [eval_piCongrLeft_rename]

open MvPolynomial in
theorem ae_eval_ne_zero {F : MvPolynomial σ ℂ} (hF : F ≠ 0) :
    ∀ᵐ z ∂complexGaussian σ, eval z F ≠ 0 :=
  measure_eq_zero_iff_ae_notMem.1 (complexGaussian_eval_eq_zero hF)

open MvPolynomial in
theorem lintegral_enorm_log_norm_eval_lt_top (F : MvPolynomial σ ℂ) :
    ∫⁻ z, ‖log ‖eval z F‖‖ₑ ∂complexGaussian σ < ∞ := by
  set e := Fintype.equivFin σ
  have h := lintegral_enorm_log_norm_eval_lt_top_fin _ (rename e F)
  rw [← (measurePreserving_piCongrLeft_complexGaussian e).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _)] at h
  simpa [eval_piCongrLeft_rename] using h

open MvPolynomial in
/-- **`log |F|` is integrable** for the product of complex Gaussians (for every `F`; for
`F = 0` it vanishes). -/
theorem integrable_log_norm_eval (F : MvPolynomial σ ℂ) :
    Integrable (fun z ↦ log ‖eval z F‖) (complexGaussian σ) :=
  ⟨(MvPolynomial.continuous_eval F).measurable.norm.log.aestronglyMeasurable,
    lintegral_enorm_log_norm_eval_lt_top F⟩

end Several

end ProbabilityTheory

end
end IntervalSource73

-- Upstream file STForMathlib/Analysis/Polynomial/GaussianMahlerMeasure.lean
section IntervalSource74
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.



/-!
# The Gaussian Mahler measure of a polynomial in several variables

For `F ∈ ℂ[X_s : s ∈ σ]` we set `log M(F) = ∫ log |F(e^{-c} z)| dγ(z)`, with
`γ = complexGaussian σ` the product of standard complex Gaussians and `c = ∫ log |w| dγ₁(w)`.
The rescaling makes `∫ log |w| = 0`, so no degree term is needed. For multihomogeneous `F` this
is the sphere Mahler measure of G. Rémond (LNM 1752, Ch. 7, §2.1), by the polar decomposition
of `γ`; we never need this. The Gaussian is a product measure, which makes dummy variables and
Fubini easy, and it is unitarily invariant, which gives `M(∑ a_s X_s) = ‖a‖₂`.

## Main definitions

* `ProbabilityTheory.gaussLogMean`: `c = ∫ log |w| dγ₁(w)`.
* `MvPolynomial.gaussLogMahler F`: `log M(F)`.
* `MvPolynomial.specRight z`: the specialization `P ↦ P(·, z)` of `ℂ[τ ⊕ σ]` at `z ∈ ℂ^σ`.

## Main results

* `ProbabilityTheory.map_comp_complexGaussian`: forgetting coordinates maps `complexGaussian`
  to `complexGaussian`.
* `MvPolynomial.gaussLogMahler_mul`: `log M(F G) = log M(F) + log M(G)` for `F, G ≠ 0`.
* `MvPolynomial.gaussLogMahler_C`, `MvPolynomial.gaussLogMahler_rename` (dummy variables).
* `MvPolynomial.gaussLogMahler_linear`: `log M(∑ a_s X_s) = log ‖a‖₂`.
* `MvPolynomial.gaussLogMahler_eq_integral_specRight`: Rémond's Lemma 2.1 (1), `log M(P)` is
  the average of the `log M(P(·, z))`; hence `gaussLogMahler_eq_of_specRight`.
-/



open MeasureTheory Set Real

namespace ProbabilityTheory

/-- The mean `∫ log |w| dγ₁(w)` of `log |w|` for the standard complex Gaussian. -/
noncomputable def gaussLogMean : ℝ := ∫ w, log ‖w‖ ∂stdGaussian ℂ

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

/-- **Dummy variables**: forgetting the coordinates outside the image of an injection maps
`complexGaussian` to `complexGaussian`. -/
theorem map_comp_complexGaussian {f : σ → τ} (hf : Function.Injective f) :
    (complexGaussian τ).map (fun z ↦ z ∘ f) = complexGaussian σ := by
  classical
  have hm : Measurable fun z : τ → ℂ ↦ z ∘ f := measurable_pi_iff.2 fun i ↦ measurable_pi_apply _
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hpre : (fun z : τ → ℂ ↦ z ∘ f) ⁻¹' univ.pi s =
      univ.pi (Function.extend f s fun _ ↦ univ) := by
    ext z
    simp only [mem_preimage, mem_univ_pi, Function.comp_apply]
    refine ⟨fun h t ↦ ?_, fun h i ↦ by simpa [hf.extend_apply] using h (f i)⟩
    by_cases ht : ∃ i, f i = t
    · obtain ⟨i, rfl⟩ := ht
      simpa [hf.extend_apply] using h i
    · simp [Function.extend_apply' _ _ _ ht]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, complexGaussian, Measure.pi_pi]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map ⟨f, hf⟩)) fun t _ ht ↦ by
    have ht' : ¬∃ i, f i = t := fun ⟨i, hi⟩ ↦ ht (by simp [← hi])
    simp [Function.extend_apply' _ _ _ ht']]
  simp [hf.extend_apply]

theorem integrable_log_norm_stdGaussian : Integrable (fun w : ℂ ↦ log ‖w‖) (stdGaussian ℂ) :=
  have h : ∫⁻ w, ‖log ‖w‖‖ₑ ∂stdGaussian ℂ ≤ ENNReal.ofReal (log⁺ ‖(0 : ℂ)‖) + gaussLogConst := by
    simpa using lintegral_enorm_log_norm_sub_le 0
  ⟨(measurable_norm.log).aestronglyMeasurable,
    h.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, gaussLogConst_lt_top⟩)⟩

end ProbabilityTheory

namespace MvPolynomial

open ProbabilityTheory

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

/-- The scale `e^{-c}`, which makes `∫ log |e^{-c} w| dγ₁(w) = 0`. -/
noncomputable def gaussScale : ℂ := (rexp (-gaussLogMean) : ℝ)

theorem gaussScale_ne_zero : gaussScale ≠ 0 :=
  Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'

/-- Rescaling all variables by `gaussScale`. -/
noncomputable def gaussRescale : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval fun s ↦ C gaussScale * X s

omit [Fintype σ] in
theorem eval_gaussRescale (z : σ → ℂ) (F : MvPolynomial σ ℂ) :
    eval z (gaussRescale F) = eval (gaussScale • z) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [gaussRescale]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [gaussRescale, hp] at *

omit [Fintype σ] in
theorem gaussRescale_ne_zero {F : MvPolynomial σ ℂ} (hF : F ≠ 0) : gaussRescale F ≠ 0 := by
  refine fun h ↦ hF (MvPolynomial.funext fun w ↦ ?_)
  have := congrArg (eval (gaussScale⁻¹ • w)) h
  rw [eval_gaussRescale, smul_smul, mul_inv_cancel₀ gaussScale_ne_zero, one_smul] at this
  simpa using this

/-- The **Gaussian log-Mahler measure** `∫ log |F(e^{-c} z)| dγ(z)` of a complex polynomial. -/
noncomputable def gaussLogMahler (F : MvPolynomial σ ℂ) : ℝ :=
  ∫ z, log ‖eval (gaussScale • z) F‖ ∂complexGaussian σ

theorem gaussLogMahler_eq (F : MvPolynomial σ ℂ) :
    gaussLogMahler F = ∫ z, log ‖eval z (gaussRescale F)‖ ∂complexGaussian σ := by
  simp_rw [gaussLogMahler, eval_gaussRescale]

@[simp]
theorem gaussLogMahler_C (c : ℂ) : gaussLogMahler (C c : MvPolynomial σ ℂ) = log ‖c‖ := by
  simp [gaussLogMahler]

@[simp]
theorem gaussLogMahler_zero : gaussLogMahler (0 : MvPolynomial σ ℂ) = 0 := by
  simp [gaussLogMahler]

theorem gaussLogMahler_mul {F G : MvPolynomial σ ℂ} (hF : F ≠ 0) (hG : G ≠ 0) :
    gaussLogMahler (F * G) = gaussLogMahler F + gaussLogMahler G := by
  have h : (fun z ↦ log ‖eval z (gaussRescale (F * G))‖) =ᵐ[complexGaussian σ]
      fun z ↦ log ‖eval z (gaussRescale F)‖ + log ‖eval z (gaussRescale G)‖ := by
    filter_upwards [ae_eval_ne_zero (gaussRescale_ne_zero hF),
      ae_eval_ne_zero (gaussRescale_ne_zero hG)] with z hzF hzG
    rw [map_mul, eval_mul, norm_mul,
      Real.log_mul (norm_ne_zero_iff.2 hzF) (norm_ne_zero_iff.2 hzG)]
  rw [gaussLogMahler_eq, integral_congr_ae h, integral_add (integrable_log_norm_eval _)
    (integrable_log_norm_eval _), gaussLogMahler_eq, gaussLogMahler_eq]

theorem gaussLogMahler_prod {α : Type*} (s : Finset α) {F : α → MvPolynomial σ ℂ}
    (hF : ∀ a ∈ s, F a ≠ 0) : gaussLogMahler (∏ a ∈ s, F a) = ∑ a ∈ s, gaussLogMahler (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, ← C_1, gaussLogMahler_C, norm_one, log_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, gaussLogMahler_mul (hF a
      (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.2 fun b hb ↦ hF b
      (Finset.mem_insert_of_mem hb)), ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)]

theorem gaussLogMahler_pow {F : MvPolynomial σ ℂ} (hF : F ≠ 0) (n : ℕ) :
    gaussLogMahler (F ^ n) = n * gaussLogMahler F := by
  simpa using gaussLogMahler_prod (Finset.range n) (F := fun _ ↦ F) fun _ _ ↦ hF

theorem gaussLogMahler_multiset_prod (s : Multiset (MvPolynomial σ ℂ)) (hs : ∀ F ∈ s, F ≠ 0) :
    gaussLogMahler s.prod = (s.map gaussLogMahler).sum := by
  induction s using Multiset.induction_on with
  | empty => rw [Multiset.prod_zero, ← C_1, gaussLogMahler_C]; simp
  | cons F s ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      gaussLogMahler_mul (hs F (Multiset.mem_cons_self F s)) (Multiset.prod_ne_zero fun h ↦
        hs 0 (Multiset.mem_cons_of_mem h) rfl), ih fun G hG ↦ hs G (Multiset.mem_cons_of_mem hG)]

theorem gaussLogMahler_C_mul {c : ℂ} (hc : c ≠ 0) {F : MvPolynomial σ ℂ} (hF : F ≠ 0) :
    gaussLogMahler (C c * F) = log ‖c‖ + gaussLogMahler F := by
  rw [gaussLogMahler_mul (C_ne_zero.2 hc) hF, gaussLogMahler_C]

omit [Fintype σ] in
theorem continuous_eval_gaussScale_smul (F : MvPolynomial σ ℂ) :
    Continuous fun z : σ → ℂ ↦ eval (gaussScale • z) F :=
  (MvPolynomial.continuous_eval F).comp (continuous_const_smul _)

theorem gaussLogMahler_rename {f : σ → τ} (hf : Function.Injective f) (F : MvPolynomial σ ℂ) :
    gaussLogMahler (rename f F) = gaussLogMahler F := by
  have hm : Measurable fun z : τ → ℂ ↦ z ∘ f := measurable_pi_iff.2 fun i ↦ measurable_pi_apply _
  have hc : ∀ z : τ → ℂ, (gaussScale • z) ∘ f = gaussScale • (z ∘ f) := fun z ↦ rfl
  rw [gaussLogMahler, gaussLogMahler]
  simp_rw [eval_rename, hc]
  rw [← integral_map (f := fun z ↦ log ‖eval (gaussScale • z) F‖) hm.aemeasurable
    (continuous_eval_gaussScale_smul F).measurable.norm.log.aestronglyMeasurable,
    map_comp_complexGaussian hf]

/-- The Gaussian Mahler measure of a **linear form** is the `ℓ²` norm of its coefficients. -/
theorem gaussLogMahler_linear {a : σ → ℂ} (ha : a ≠ 0) :
    gaussLogMahler (∑ s, C (a s) * X s : MvPolynomial σ ℂ) = log √(∑ s, ‖a s‖ ^ 2) := by
  set r := √(∑ s, ‖a s‖ ^ 2)
  have hr : 0 < r := by
    obtain ⟨s, hs⟩ := Function.ne_iff.1 ha
    refine Real.sqrt_pos.2 (lt_of_lt_of_le (by exact pow_pos (norm_pos_iff.mpr hs) 2 : 0 < ‖a s‖ ^ 2)
      (Finset.single_le_sum (f := fun s ↦ ‖a s‖ ^ 2) (fun _ _ ↦ by positivity)
        (Finset.mem_univ s)))
  set a' : σ → ℂ := fun s ↦ gaussScale * a s
  have hr' : √(∑ s, ‖a' s‖ ^ 2) = rexp (-gaussLogMean) * r := by
    simp_rw [a', norm_mul, gaussScale, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_pow, ← Finset.mul_sum]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]
  have hm : Measurable fun z : σ → ℂ ↦ ∑ s, a' s * z s :=
    Finset.measurable_sum _ fun s _ ↦ (measurable_pi_apply s).const_mul _
  have heval : ∀ z : σ → ℂ, eval (gaussScale • z) (∑ s, C (a s) * X s) = ∑ s, a' s * z s :=
    fun z ↦ by simp [a', mul_left_comm, mul_assoc]
  set r' := rexp (-gaussLogMean) * r
  have hr'0 : 0 < r' := mul_pos (Real.exp_pos _) hr
  rw [gaussLogMahler]
  simp_rw [heval]
  rw [← integral_map (f := fun x : ℂ ↦ log ‖x‖) hm.aemeasurable
    measurable_norm.log.aestronglyMeasurable, map_sum_mul_complexGaussian, hr',
    integral_map (by fun_prop) measurable_norm.log.aestronglyMeasurable]
  have hae : (fun w : ℂ ↦ log ‖(r' : ℂ) * w‖) =ᵐ[stdGaussian ℂ] fun w ↦ log r' + log ‖w‖ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := stdGaussian ℂ) 0)]
      with w hw
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr'0.le,
      Real.log_mul hr'0.ne' (norm_ne_zero_iff.2 hw)]
  rw [integral_congr_ae hae, integral_add (integrable_const _) integrable_log_norm_stdGaussian,
    integral_const, ← gaussLogMean, Real.log_mul (Real.exp_pos _).ne' hr.ne', Real.log_exp]
  simp

theorem linear_ne_zero {a : σ → ℂ} (ha : a ≠ 0) : (∑ s, C (a s) * X s : MvPolynomial σ ℂ) ≠ 0 := by
  classical
  obtain ⟨t, ht⟩ := Function.ne_iff.1 ha
  intro h
  have := congrArg (fun p : MvPolynomial σ ℂ ↦ p.coeff (Finsupp.single t 1)) h
  exact ht (by simpa [coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff] using this)

/-! ### Averaging over specializations (Rémond, Lemma 2.1 (1)) -/

section Fubini

omit [Fintype σ] [Fintype τ] in
/-- The specialization `P(·, z)` of `P ∈ ℂ[τ ⊕ σ]` at `z ∈ ℂ^σ`. -/
noncomputable def specRight (z : σ → ℂ) : MvPolynomial (τ ⊕ σ) ℂ →ₐ[ℂ] MvPolynomial τ ℂ :=
  aeval (Sum.elim X fun s ↦ C (z s))

omit [Fintype σ] [Fintype τ] in
theorem eval_specRight (z : σ → ℂ) (w : τ → ℂ) (P : MvPolynomial (τ ⊕ σ) ℂ) :
    eval w (specRight z P) = eval (Sum.elim w z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specRight]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [specRight, hp] at *

/-- `complexGaussian (τ ⊕ σ)` is the product of `complexGaussian τ` and `complexGaussian σ`. -/
theorem integral_complexGaussian_sum {f : (τ ⊕ σ → ℂ) → ℝ}
    (hf : Integrable f (complexGaussian (τ ⊕ σ))) :
    ∫ x, f x ∂complexGaussian (τ ⊕ σ) =
      ∫ z, ∫ w, f (Sum.elim w z) ∂complexGaussian τ ∂complexGaussian σ := by
  have hmp := measurePreserving_sumPiEquivProdPi_symm (fun _ : τ ⊕ σ ↦ stdGaussian ℂ)
  have hf' : Integrable (f ∘ (MeasurableEquiv.sumPiEquivProdPi fun _ : τ ⊕ σ ↦ ℂ).symm)
      ((complexGaussian τ).prod (complexGaussian σ)) :=
    hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) |>.2 hf
  rw [complexGaussian, ← hmp.integral_comp (MeasurableEquiv.measurableEmbedding _) f]
  exact integral_prod_symm _ hf'

/-- **Rémond's Lemma 2.1 (1)**, Gaussian form: `log M(P)` is the average of the
`log M(P(·, z))` over the rescaled Gaussian. -/
theorem gaussLogMahler_eq_integral_specRight (P : MvPolynomial (τ ⊕ σ) ℂ) :
    gaussLogMahler P =
      ∫ z, gaussLogMahler (specRight (gaussScale • z) P) ∂complexGaussian σ := by
  have hP : Integrable (fun x ↦ log ‖eval (gaussScale • x) P‖) (complexGaussian (τ ⊕ σ)) := by
    simpa [eval_gaussRescale] using integrable_log_norm_eval (gaussRescale P)
  rw [gaussLogMahler, integral_complexGaussian_sum hP]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  have hs : ∀ w : τ → ℂ, gaussScale • Sum.elim w z =
      Sum.elim (gaussScale • w) (gaussScale • z) := fun w ↦ by
    ext (s | s) <;> rfl
  simp_rw [gaussLogMahler, eval_specRight, hs]

/-- **Lemma 2.1 (1) along a splitting** `V ≃ τ ⊕ σ` of the variables. -/
theorem gaussLogMahler_eq_integral_split {V : Type*} [Fintype V] (eqv : V ≃ τ ⊕ σ)
    (P : MvPolynomial V ℂ) :
    gaussLogMahler P = ∫ y, ∫ u, log ‖eval (gaussScale • (Sum.elim u y ∘ eqv)) P‖
      ∂complexGaussian τ ∂complexGaussian σ := by
  have hP : Integrable (fun x ↦ log ‖eval (gaussScale • x) (rename eqv P)‖)
      (complexGaussian (τ ⊕ σ)) := by
    simpa [eval_gaussRescale] using integrable_log_norm_eval (gaussRescale (rename eqv P))
  rw [← gaussLogMahler_rename eqv.injective P, gaussLogMahler, integral_complexGaussian_sum hP]
  simp_rw [eval_rename]
  rfl

/-- **Comparison by specializations**: if `P(·, z)` and `Q(·, z)` have the same Mahler measure for
every `z`, so do `P` and `Q`. -/
theorem gaussLogMahler_eq_of_specRight {τ' : Type*} [Fintype τ'] {P : MvPolynomial (τ ⊕ σ) ℂ}
    {Q : MvPolynomial (τ' ⊕ σ) ℂ}
    (h : ∀ z, gaussLogMahler (specRight z P) = gaussLogMahler (specRight z Q)) :
    gaussLogMahler P = gaussLogMahler Q := by
  rw [gaussLogMahler_eq_integral_specRight, gaussLogMahler_eq_integral_specRight]
  simp_rw [h]

end Fubini

end MvPolynomial

end
end IntervalSource74

-- Upstream file STForMathlib/Analysis/Polynomial/GaussianMahlerLowerBound.lean
section IntervalSource75
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.



/-!
# A lower bound for the Gaussian Mahler measure

The Gaussian Mahler measure bounds a coefficient from below: `log |F_m| ≤ log M(F)` for a
monomial `m` of the support of `F` that depends only on the support. In one variable this is
`|lead p| ≤ M(p)` (Jensen); the standard complex Gaussian is rotation invariant, so averages
over it are averages of circle averages, and the rescaling makes `∫ log |s w| = 0`. In several
variables, average over the first variable (Lemma 2.1 (1)) and induct.

## Main results

* `ProbabilityTheory.integral_circleAverage_stdGaussian`: polar averaging for `stdGaussian ℂ`.
* `Polynomial.log_norm_leadingCoeff_le_integral`: the one-variable bound.
* `MvPolynomial.exists_mem_log_norm_coeff_le`: `log |F_m| ≤ log M(F)` for some `m` depending only
  on the support of `F`.
-/



open MeasureTheory Real

namespace ProbabilityTheory

theorem measurePreserving_mul_circle (a : Circle) :
    MeasurePreserving (fun w : ℂ ↦ (a : ℂ) * w) (stdGaussian ℂ) (stdGaussian ℂ) := by
  have h := stdGaussian_map (E := ℂ) (rotation a)
  refine ⟨(rotation a).continuous.measurable, ?_⟩
  convert h using 2
  funext w
  exact (rotation_apply a w).symm

theorem measurableEmbedding_mul_circle (a : Circle) :
    MeasurableEmbedding fun w : ℂ ↦ (a : ℂ) * w := by
  convert (rotation a).toHomeomorph.measurableEmbedding using 1
  funext w
  exact (rotation_apply a w).symm

/-- **Polar averaging**: for the rotation-invariant `stdGaussian ℂ`, `∫ f` is the average of the
circle averages of `f` over the radii `‖w‖`. -/
theorem integral_circleAverage_stdGaussian {f : ℂ → ℝ} (hfm : Measurable f)
    (hf : Integrable f (stdGaussian ℂ)) :
    Integrable (fun w ↦ circleAverage f 0 ‖w‖) (stdGaussian ℂ) ∧
      ∫ w, circleAverage f 0 ‖w‖ ∂stdGaussian ℂ = ∫ w, f w ∂stdGaussian ℂ := by
  set μ := (volume : Measure ℝ).restrict (Set.Ioc 0 (2 * π))
  set F : ℂ × ℝ → ℝ := fun p ↦ f (Circle.exp p.2 * p.1)
  have hcont : Continuous fun p : ℂ × ℝ ↦ (Circle.exp p.2 : ℂ) * p.1 :=
    (continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_snd)).mul continuous_fst
  have hFm : Measurable F := hfm.comp hcont.measurable
  have hsec : ∀ θ, Integrable (fun w ↦ F (w, θ)) (stdGaussian ℂ) := fun θ ↦
    (measurePreserving_mul_circle (Circle.exp θ)).integrable_comp_of_integrable hf
  have hint : ∀ θ, ∫ w, F (w, θ) ∂stdGaussian ℂ = ∫ w, f w ∂stdGaussian ℂ := fun θ ↦
    (measurePreserving_mul_circle (Circle.exp θ)).integral_comp
      (measurableEmbedding_mul_circle _) f
  have hnorm : ∀ θ, ∫ w, ‖F (w, θ)‖ ∂stdGaussian ℂ = ∫ w, ‖f w‖ ∂stdGaussian ℂ := fun θ ↦
    (measurePreserving_mul_circle (Circle.exp θ)).integral_comp
      (measurableEmbedding_mul_circle _) fun w ↦ ‖f w‖
  have hF : Integrable F ((stdGaussian ℂ).prod μ) := by
    refine (integrable_prod_iff' hFm.aestronglyMeasurable).2
      ⟨Filter.Eventually.of_forall hsec, ?_⟩
    simp_rw [hnorm]
    exact integrable_const _
  have hcirc : ∀ w, circleAverage f 0 ‖w‖ = (2 * π)⁻¹ * ∫ θ, F (w, θ) ∂μ := by
    intro w
    rw [circleAverage_eq_integral_add (Complex.arg w),
      intervalIntegral.integral_of_le two_pi_pos.le, smul_eq_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    simp only [F]
    congr 1
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [circleMap_zero, Circle.coe_exp]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  refine ⟨?_, ?_⟩
  · simp_rw [hcirc]
    exact hF.integral_prod_left.const_mul _
  · simp_rw [hcirc]
    rw [integral_const_mul, integral_integral_swap hF]
    simp_rw [hint]
    rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le
      two_pi_pos.le, sub_zero, ← mul_assoc, inv_mul_cancel₀ two_pi_pos.ne', one_mul]

end ProbabilityTheory

namespace Polynomial

open ProbabilityTheory
open MvPolynomial (gaussScale gaussScale_ne_zero)

theorem integrable_log_norm_eval {p : ℂ[X]} (hp : p ≠ 0) :
    Integrable (fun w ↦ log ‖p.eval w‖) (stdGaussian ℂ) :=
  ⟨(continuous_norm.comp p.continuous).measurable.log.aestronglyMeasurable,
    (lintegral_enorm_log_norm_eval_le hp).trans_lt (ENNReal.add_lt_top.2
      ⟨ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) eNorm_lt_top, ENNReal.ofReal_lt_top⟩,
        ENNReal.mul_lt_top (by simp) gaussLogConst_lt_top⟩)⟩

theorem log_norm_gaussScale : log ‖gaussScale‖ = -gaussLogMean := by
  rw [gaussScale, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le, log_exp]

/-- `∫ log ‖s w‖ dγ(w) = 0`: the point of the rescaling. -/
theorem integral_log_norm_gaussScale_mul :
    Integrable (fun w : ℂ ↦ log ‖gaussScale * w‖) (stdGaussian ℂ) ∧
      ∫ w, log ‖gaussScale * w‖ ∂stdGaussian ℂ = 0 := by
  have hae : ∀ᵐ w ∂stdGaussian ℂ, w ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := stdGaussian ℂ) 0)
  have h : (fun w : ℂ ↦ log ‖gaussScale * w‖) =ᵐ[stdGaussian ℂ]
      fun w ↦ log ‖gaussScale‖ + log ‖w‖ := by
    filter_upwards [hae] with w hw
    rw [norm_mul, log_mul (norm_ne_zero_iff.2 gaussScale_ne_zero) (norm_ne_zero_iff.2 hw)]
  have hmean : ∫ w, log ‖w‖ ∂stdGaussian ℂ = gaussLogMean := rfl
  refine ⟨((integrable_const _).add integrable_log_norm_stdGaussian).congr h.symm, ?_⟩
  rw [integral_congr_ae h, integral_add (integrable_const _) integrable_log_norm_stdGaussian,
    integral_const, hmean, log_norm_gaussScale]
  simp

theorem leadingCoeff_comp_C_mul_X (p : ℂ[X]) {c : ℂ} (hc : c ≠ 0) :
    (p.comp (C c * X)).leadingCoeff = p.leadingCoeff * c ^ p.natDegree := by
  rw [leadingCoeff_comp (by rw [natDegree_C_mul_X c hc]; exact one_ne_zero), leadingCoeff_C_mul_X]

/-- **The one-variable lower bound**: `log |lead p| ≤ ∫ log |p(s w)| dγ(w)`. By polar averaging and
Jensen, the circle average of `log |p(s ·)|` over the radius `‖w‖` is at least
`log |lead p| + deg p · log ‖s w‖`, whose integral is `log |lead p|`. -/
theorem log_norm_leadingCoeff_le_integral {p : ℂ[X]} (hp : p ≠ 0) :
    log ‖p.leadingCoeff‖ ≤ ∫ w, log ‖p.eval (gaussScale * w)‖ ∂stdGaussian ℂ := by
  have hlp : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hp
  set q := p.comp (C gaussScale * X)
  have hq : ∀ w, p.eval (gaussScale * w) = q.eval w := fun w ↦ by simp [q]
  have hq0 : q ≠ 0 := fun h ↦ by
    have := leadingCoeff_comp_C_mul_X p gaussScale_ne_zero
    rw [← show q = p.comp (C gaussScale * X) from rfl, h, leadingCoeff_zero] at this
    exact mul_ne_zero hlp (pow_ne_zero _ gaussScale_ne_zero) this.symm
  have hfm : Measurable fun w ↦ log ‖p.eval (gaussScale * w)‖ :=
    (continuous_norm.comp (p.continuous.comp (continuous_const.mul continuous_id))).measurable.log
  have hf : Integrable (fun w ↦ log ‖p.eval (gaussScale * w)‖) (stdGaussian ℂ) := by
    simpa [hq] using integrable_log_norm_eval hq0
  obtain ⟨hint, heq⟩ := integral_circleAverage_stdGaussian hfm hf
  rw [← heq]
  have hlow : ∀ w : ℂ, w ≠ 0 → log ‖p.leadingCoeff‖ + p.natDegree * log ‖gaussScale * w‖ ≤
      circleAverage (fun z ↦ log ‖p.eval (gaussScale * z)‖) 0 ‖w‖ := fun w hw ↦ by
    set c : ℂ := gaussScale * ‖w‖
    have hc : c ≠ 0 := mul_ne_zero gaussScale_ne_zero (by simpa using hw)
    have hcw : ‖c‖ = ‖gaussScale * w‖ := by simp [c]
    set r := p.comp (C c * X)
    have hr : circleAverage (fun z ↦ log ‖p.eval (gaussScale * z)‖) 0 ‖w‖ =
        r.logMahlerMeasure := by
      rw [circleAverage_eq_circleAverage_zero_one, logMahlerMeasure_def]
      congr 1
      funext z
      simp [r, c, mul_assoc]
    have hlead := leadingCoeff_comp_C_mul_X p hc
    have hr0 : r.leadingCoeff ≠ 0 := by
      rw [hlead]
      exact mul_ne_zero hlp (pow_ne_zero _ hc)
    rw [hr, logMahlerMeasure_eq_log_MahlerMeasure]
    calc log ‖p.leadingCoeff‖ + p.natDegree * log ‖gaussScale * w‖ = log ‖r.leadingCoeff‖ := by
          rw [hlead, norm_mul p.leadingCoeff, norm_pow, log_mul (norm_ne_zero_iff.2 hlp)
            (pow_ne_zero _ (norm_ne_zero_iff.2 hc)), log_pow, hcw]
      _ ≤ log r.mahlerMeasure := log_le_log (norm_pos_iff.2 hr0) (leadingCoeff_le_mahlerMeasure r)
  have hae : ∀ᵐ w ∂stdGaussian ℂ, w ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := stdGaussian ℂ) 0)
  obtain ⟨hsi, hs0⟩ := integral_log_norm_gaussScale_mul
  have hlin : Integrable (fun w : ℂ ↦ log ‖p.leadingCoeff‖ + p.natDegree * log ‖gaussScale * w‖)
      (stdGaussian ℂ) := (integrable_const _).add (hsi.const_mul _)
  calc log ‖p.leadingCoeff‖
      = ∫ w, (log ‖p.leadingCoeff‖ + p.natDegree * log ‖gaussScale * w‖) ∂stdGaussian ℂ := by
        rw [integral_add (integrable_const _) (hsi.const_mul _), integral_const_mul, hs0]
        simp
    _ ≤ _ := integral_mono_ae hlin hint (hae.mono hlow)

end Polynomial

namespace ProbabilityTheory

/-- Integration over `Fin (n + 1) → ℂ` splits off the first coordinate (Bochner integrals). -/
theorem integral_complexGaussian_succ {n : ℕ} {f : (Fin (n + 1) → ℂ) → ℝ}
    (hf : Integrable f (complexGaussian (Fin (n + 1)))) :
    Integrable (fun y ↦ ∫ w, f (Fin.cons w y) ∂stdGaussian ℂ) (complexGaussian (Fin n)) ∧
      ∫ z, f z ∂complexGaussian (Fin (n + 1)) =
        ∫ y, ∫ w, f (Fin.cons w y) ∂stdGaussian ℂ ∂complexGaussian (Fin n) := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ stdGaussian ℂ) 0).symm
  have he : ∀ p : ℂ × (Fin n → ℂ),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0).symm p = Fin.cons p.1 p.2 :=
    fun p ↦ by simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.insertNth_zero']
  have hf' := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hf
  have h2 := hf'.integral_prod_right
  simp only [Function.comp_apply, he] at h2
  refine ⟨h2, ?_⟩
  calc ∫ z, f z ∂complexGaussian (Fin (n + 1))
      = ∫ p, f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0).symm p)
          ∂(stdGaussian ℂ).prod (complexGaussian (Fin n)) :=
        (hmp.integral_comp (MeasurableEquiv.measurableEmbedding _) f).symm
    _ = _ := by
        have h3 := integral_prod_symm _ hf'
        simp only [Function.comp_apply, he] at h3
        simp only [he]
        exact h3

end ProbabilityTheory

namespace MvPolynomial

open ProbabilityTheory

/-- The Mahler measure of `F` bounds that of its leading coefficient in the first variable. -/
theorem gaussLogMahler_leadingCoeff_finSuccEquiv_le {n : ℕ} {F : MvPolynomial (Fin (n + 1)) ℂ}
    (hF : F ≠ 0) : gaussLogMahler (finSuccEquiv ℂ n F).leadingCoeff ≤ gaussLogMahler F := by
  set P := finSuccEquiv ℂ n F
  set Q := P.leadingCoeff
  have hP : P ≠ 0 := by simpa [P] using hF
  have hQ : Q ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hP
  have hFi : Integrable (fun z ↦ log ‖eval (gaussScale • z) F‖) (complexGaussian (Fin (n + 1))) :=
    by simpa [eval_gaussRescale] using integrable_log_norm_eval (gaussRescale F)
  obtain ⟨hint, heq⟩ := integral_complexGaussian_succ hFi
  have hcons : ∀ (w : ℂ) (y : Fin n → ℂ), eval (gaussScale • (Fin.cons w y : Fin (n + 1) → ℂ)) F =
      (P.map (eval (gaussScale • y))).eval (gaussScale * w) := fun w y ↦ by
    have h : gaussScale • (Fin.cons w y : Fin (n + 1) → ℂ) =
        Fin.cons (gaussScale * w) (gaussScale • y) := by
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
    rw [h, eval_eq_eval_mv_eval']
  rw [gaussLogMahler, gaussLogMahler, heq]
  refine integral_mono_ae ?_ hint ?_
  · simpa [eval_gaussRescale] using integrable_log_norm_eval (gaussRescale Q)
  filter_upwards [ae_eval_ne_zero (gaussRescale_ne_zero hQ)] with y hy
  rw [eval_gaussRescale] at hy
  simp_rw [hcons]
  have hlead : (P.map (eval (gaussScale • y))).leadingCoeff = eval (gaussScale • y) Q :=
    Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hy
  have hne : P.map (eval (gaussScale • y)) ≠ 0 := fun h0 ↦ hy (by
    rw [← hlead, h0, Polynomial.leadingCoeff_zero])
  rw [← hlead]
  exact Polynomial.log_norm_leadingCoeff_le_integral hne

theorem exists_mem_log_norm_coeff_le_fin (n : ℕ) :
    ∀ S : Finset (Fin n →₀ ℕ), S.Nonempty → ∃ m ∈ S, ∀ F : MvPolynomial (Fin n) ℂ,
      F.support = S → log ‖F.coeff m‖ ≤ gaussLogMahler F := by
  induction n with
  | zero =>
    intro S hS
    obtain ⟨m, hm⟩ := hS
    refine ⟨m, hm, fun F _ ↦ ?_⟩
    rw [Subsingleton.elim m 0]
    conv_rhs => rw [F.eq_C_of_isEmpty]
    rw [gaussLogMahler_C]
  | succ n ih =>
    intro S hS
    set k := S.sup fun m ↦ m 0
    set T := S.filter fun m ↦ m 0 = k
    have hT : T.Nonempty := by
      obtain ⟨m, hm, hmk⟩ := S.exists_mem_eq_sup hS fun m ↦ m 0
      exact ⟨m, Finset.mem_filter.2 ⟨hm, hmk.symm⟩⟩
    obtain ⟨m', hm', H⟩ := ih (T.image Finsupp.tail) (hT.image _)
    obtain ⟨m₀, hm₀T, rfl⟩ := Finset.mem_image.1 hm'
    have hm₀ := Finset.mem_filter.1 hm₀T
    refine ⟨m₀, hm₀.1, fun F hF ↦ ?_⟩
    have hF0 : F ≠ 0 := by
      rintro rfl
      exact hS.ne_empty (by simpa using hF.symm)
    set P := finSuccEquiv ℂ n F
    have hdeg : P.natDegree = k := by rw [natDegree_finSuccEquiv, degreeOf_eq_sup, hF]
    have hQsupp : P.leadingCoeff.support = T.image Finsupp.tail := by
      rw [Polynomial.leadingCoeff, hdeg]
      have h := image_support_finSuccEquiv (f := F) (i := k)
      rw [hF] at h
      have hT' : T = (P.coeff k).support.image (Finsupp.cons k) := h.symm
      rw [hT', Finset.image_image]
      simp [Function.comp_def, Finsupp.tail_cons]
    have hcoeff : F.coeff m₀ = P.leadingCoeff.coeff (Finsupp.tail m₀) := by
      rw [Polynomial.leadingCoeff, hdeg, finSuccEquiv_coeff_coeff, ← hm₀.2, Finsupp.cons_tail]
    rw [hcoeff]
    exact (H _ hQsupp).trans (gaussLogMahler_leadingCoeff_finSuccEquiv_le hF0)

/-- **The Gaussian Mahler measure bounds a coefficient**: for every nonempty `S` there is `m ∈ S`
with `log |F_m| ≤ log M(F)` for every `F` with support `S`. -/
theorem exists_mem_log_norm_coeff_le {σ : Type*} [Fintype σ] (S : Finset (σ →₀ ℕ))
    (hS : S.Nonempty) : ∃ m ∈ S, ∀ F : MvPolynomial σ ℂ, F.support = S →
      log ‖F.coeff m‖ ≤ gaussLogMahler F := by
  classical
  set e := Fintype.equivFin σ
  obtain ⟨m', hm', H⟩ :=
    exists_mem_log_norm_coeff_le_fin _ (S.image (Finsupp.mapDomain e)) (hS.image _)
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hm'
  refine ⟨m, hm, fun F hF ↦ ?_⟩
  have h := H (rename e F) (by rw [support_rename_of_injective e.injective, hF])
  rwa [coeff_rename_mapDomain _ e.injective, gaussLogMahler_rename e.injective] at h

end MvPolynomial

end
end IntervalSource75

-- Upstream file STForMathlib/RingTheory/MvPolynomial/GradedPiece.lean
section IntervalSource76
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# Graded pieces of quotients of polynomial rings

For an ideal `I` of `R[X]`, multigraded by blocks `b : σ → ι`, `MvPolynomial.gradedPiece b I k`
is the `R`-module `(R[X]/I)_k = R[X]_k / (I ∩ R[X]_k)`. It is a finite `R`-module.

* `MvPolynomial.gradedPiece.factor`: the projection `(R[X]/I)_k → (R[X]/I')_k` for `I ≤ I'`.
* `MvPolynomial.gradedPiece.mulMap`: multiplication `(R[X]/I')_k → (R[X]/I)_{a+k}` by a form `f`
  of multidegree `a` with `f I' ⊆ I`.
* `MvPolynomial.gradedPiece.exact_mulMap_factor`: for a multihomogeneous `I`, the sequence
  `0 → (R[X]/I')_k → (R[X]/I)_{a+k} → (R[X]/(I + (f)))_{a+k} → 0` is exact as soon as
  `f g ∈ I` forces `g ∈ I'` in multidegree `k`.
-/



namespace MvPolynomial

variable {σ ι R : Type*} [CommRing R] [DecidableEq ι] (b : σ → ι)

/-- The multidegree-`k` part `(R[X]/I)_k` of `R[X]/I`, as an `R`-module. -/
abbrev gradedPiece (I : Ideal (MvPolynomial σ R)) (k : ι → ℕ) : Type _ :=
  weightedHomogeneousSubmodule R (multiWeight b) k ⧸
    (I.restrictScalars R).comap (weightedHomogeneousSubmodule R (multiWeight b) k).subtype

namespace gradedPiece

variable {b}

omit [DecidableEq ι] in
theorem weightedHomogeneousSubmodule_eq_span [Fintype σ] [Fintype ι] [DecidableEq ι]
    (k : ι → ℕ) : weightedHomogeneousSubmodule R (multiWeight b) k =
      Submodule.span R ((fun c ↦ monomial c (1 : R)) '' (blockMonomials b k : Set (σ →₀ ℕ))) := by
  refine le_antisymm (fun p hp ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [p.as_sum]
    refine Submodule.sum_mem _ fun c hc ↦ ?_
    rw [← mul_one (p.coeff c), ← smul_eq_mul, ← smul_monomial]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, ?_, rfl⟩)
    exact mem_blockMonomials.mpr (hp (mem_support_iff.mp hc))
  · rintro _ ⟨c, hc, rfl⟩
    exact isWeightedHomogeneous_monomial _ _ _ (mem_blockMonomials.mp hc)

instance [Finite σ] [Finite ι] (I : Ideal (MvPolynomial σ R)) (k : ι → ℕ) :
    Module.Finite R (gradedPiece b I k) := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ι
  have : Module.Finite R (weightedHomogeneousSubmodule R (multiWeight b) k) := by
    rw [Module.Finite.iff_fg, weightedHomogeneousSubmodule_eq_span]
    exact Submodule.fg_span ((blockMonomials b k).finite_toSet.image _)
  infer_instance

/-- The projection `(R[X]/I)_k → (R[X]/I')_k` for `I ≤ I'`. -/
noncomputable def factor {I I' : Ideal (MvPolynomial σ R)} (h : I ≤ I') (k : ι → ℕ) :
    gradedPiece b I k →ₗ[R] gradedPiece b I' k :=
  Submodule.mapQ _ _ LinearMap.id fun _ hx ↦ h hx

theorem factor_surjective {I I' : Ideal (MvPolynomial σ R)} (h : I ≤ I') (k : ι → ℕ) :
    Function.Surjective (factor (b := b) h k) := by
  intro x
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  exact ⟨Submodule.mkQ _ x, rfl⟩

/-- Multiplication by a form `f` of multidegree `a`, `(R[X]/I')_k → (R[X]/I)_{k+a}`, when
`I' f ⊆ I`. -/
noncomputable def mulMap {I I' : Ideal (MvPolynomial σ R)} {f : MvPolynomial σ R} {a : ι → ℕ}
    (hf : IsWeightedHomogeneous (multiWeight b) f a) (h : ∀ g ∈ I', g * f ∈ I) (k : ι → ℕ) :
    gradedPiece b I' k →ₗ[R] gradedPiece b I (k + a) :=
  Submodule.mapQ _ _ ((LinearMap.mulRight R f).restrict fun _ hg ↦ IsWeightedHomogeneous.mul
    hg hf) fun _ hg ↦ h _ hg

theorem mulMap_mk {I I' : Ideal (MvPolynomial σ R)} {f : MvPolynomial σ R} {a : ι → ℕ}
    (hf : IsWeightedHomogeneous (multiWeight b) f a) (h : ∀ g ∈ I', g * f ∈ I) {k : ι → ℕ}
    (g : weightedHomogeneousSubmodule R (multiWeight b) k) :
    mulMap hf h k (Submodule.Quotient.mk g) =
      Submodule.Quotient.mk ⟨g * f, IsWeightedHomogeneous.mul g.2 hf⟩ :=
  rfl

theorem mulMap_injective {I I' : Ideal (MvPolynomial σ R)} {f : MvPolynomial σ R} {a : ι → ℕ}
    (hf : IsWeightedHomogeneous (multiWeight b) f a) (h : ∀ g ∈ I', g * f ∈ I) {k : ι → ℕ}
    (hinj : ∀ g ∈ weightedHomogeneousSubmodule R (multiWeight b) k, g * f ∈ I → g ∈ I') :
    Function.Injective (mulMap hf h k) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨g, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [LinearMap.mem_ker, Submodule.mkQ_apply, mulMap_mk, Submodule.Quotient.mk_eq_zero] at hx
  exact (Submodule.Quotient.mk_eq_zero _).mpr (hinj g g.2 hx)

/-- **Exactness** of `(R[X]/I')_k → (R[X]/I)_{k+a} → (R[X]/(I + (f)))_{k+a}` for a
multihomogeneous `I`. -/
theorem exact_mulMap_factor {I I' : Ideal (MvPolynomial σ R)} {f : MvPolynomial σ R}
    {a : ι → ℕ} (hI : I.IsWeightedHomogeneous (multiWeight b))
    (hf : IsWeightedHomogeneous (multiWeight b) f a) (h : ∀ g ∈ I', g * f ∈ I) (k : ι → ℕ) :
    Function.Exact (mulMap hf h k)
      (factor (b := b) (le_sup_left : I ≤ I ⊔ Ideal.span {f}) (k + a)) := by
  intro y
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  constructor
  · intro hy
    have hy' : (y : MvPolynomial σ R) ∈ I ⊔ Ideal.span {f} := by
      change Submodule.Quotient.mk (p := (Submodule.comap
        (weightedHomogeneousSubmodule R (multiWeight b) (k + a)).subtype
        (Submodule.restrictScalars R (I ⊔ Ideal.span {f})))) y = 0 at hy
      have := (Submodule.Quotient.mk_eq_zero _).mp hy
      exact this
    obtain ⟨j, hj, z, hz, hjz⟩ := Submodule.mem_sup.mp hy'
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    have hyc : (y : MvPolynomial σ R) =
        weightedHomogeneousComponent (multiWeight b) (k + a) (y : MvPolynomial σ R) :=
      ((mem_weightedHomogeneousSubmodule R _ _ _).mp y.2).weightedHomogeneousComponent_same.symm
    rw [← hjz, map_add, hf.weightedHomogeneousComponent_add_mul] at hyc
    refine ⟨Submodule.Quotient.mk ⟨_, weightedHomogeneousComponent_mem _ g k⟩, ?_⟩
    rw [mulMap_mk, Submodule.mkQ_apply, Submodule.Quotient.eq]
    change weightedHomogeneousComponent _ k g * f - (y : MvPolynomial σ R) ∈ I
    rw [← hjz, hyc, show ∀ x z : MvPolynomial σ R, z - (x + z) = -x from fun x z ↦ by ring]
    exact I.neg_mem (hI hj (k + a))
  · rintro ⟨x, hx⟩
    rw [← hx]
    obtain ⟨g, rfl⟩ := Submodule.mkQ_surjective _ x
    have : ((g : MvPolynomial σ R) * f) ∈ I ⊔ Ideal.span {f} :=
      Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self f))
    rw [Submodule.mkQ_apply, mulMap_mk]
    exact (Submodule.Quotient.mk_eq_zero _).mpr this

end gradedPiece

end MvPolynomial

end
end IntervalSource76

-- Upstream file STForMathlib/RingTheory/TensorProduct/IsBaseChangeQuotient.lean
section IntervalSource77
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# Base change of a quotient module

If `h : M → N` is a base change by `S`, then so is the induced map `M ⧸ P → N ⧸ S·h(P)` for every
submodule `P` of `M` (`IsBaseChange.quotient`), by right exactness of the tensor product.
-/



namespace IsBaseChange

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
  [IsScalarTower R S N] (h : M →ₗ[R] N) (P : Submodule R M)

/-- The map `M ⧸ P → N ⧸ S·h(P)` induced by `h`. -/
noncomputable def quotientMap : M ⧸ P →ₗ[R] N ⧸ Submodule.span S (h '' P) :=
  P.liftQ (((Submodule.span S (h '' P)).mkQ.restrictScalars R) ∘ₗ h) fun x hx ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨x, hx, rfl⟩

@[simp]
theorem quotientMap_mk (x : M) :
    quotientMap S h P (Submodule.Quotient.mk x) = Submodule.Quotient.mk (h x) :=
  rfl

variable {S h} in
/-- **Base change of a quotient**: if `h : M → N` is a base change by `S`, so is the induced map
`M ⧸ P → N ⧸ S·h(P)`. -/
theorem quotient (hb : IsBaseChange S h) : IsBaseChange S (quotientMap S h P) := by
  refine IsBaseChange.of_right_exact S (TensorProduct.mk R S P 1) h (quotientMap S h P)
    (f := P.subtype) (g := P.mkQ) (f' := (h ∘ₗ P.subtype).liftBaseChange S)
    (g' := (Submodule.span S (h '' P)).mkQ) ?_ ?_ (TensorProduct.isBaseChange R P S) hb
    (LinearMap.exact_subtype_mkQ P) (Submodule.mkQ_surjective P) ?_
    (Submodule.mkQ_surjective _)
  · ext x
    simp
  · ext x
    rfl
  · rw [LinearMap.exact_iff, Submodule.ker_mkQ, LinearMap.range_liftBaseChange,
      LinearMap.range_comp, Submodule.range_subtype, Submodule.map_coe]

end IsBaseChange

end
end IntervalSource77

-- Upstream file STForMathlib/RingTheory/MvPolynomial/GradedPieceBaseChange.lean
section IntervalSource78
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






-- Used only inside proofs.



/-!
# Graded pieces under extension of the coefficients

For an `R`-algebra `R'` and a multihomogeneous ideal `I` of `R[X]`, the graded piece
`(R'[X]/I R'[X])_k` is the base change `R' ⊗_R (R[X]/I)_k`
(`MvPolynomial.gradedPiece.isBaseChange`). No flatness is needed: the tensor product is right
exact, and the homogeneous elements of `I R'[X]` of multidegree `k` are spanned by the images of
those of `I`.

With `isLocalizedModule_iff_isBaseChange` this covers localization of the coefficients, and with
`IsBaseChange.basis` it gives bases of `(R'[X]/I R'[X])_k` from bases of `(R[X]/I)_k`.
-/



namespace MvPolynomial

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι}
  {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R']

omit [Fintype σ] [Fintype ι] in
theorem IsWeightedHomogeneous.map_algebraMap {f : MvPolynomial σ R} {a : ι → ℕ}
    (hf : IsWeightedHomogeneous (multiWeight b) f a) :
    IsWeightedHomogeneous (multiWeight b) (map (algebraMap R R') f) a := fun c hc ↦
  hf fun h0 ↦ hc (by rw [coeff_map, h0, map_zero])

namespace gradedPiece

variable (b R R') in
/-- The map `R[X]_k → R'[X]_k` of the multihomogeneous parts. -/
noncomputable def polyMap (k : ι → ℕ) :
    weightedHomogeneousSubmodule R (multiWeight b) k →ₗ[R]
      weightedHomogeneousSubmodule R' (multiWeight b) k where
  toFun f := ⟨map (algebraMap R R') f, IsWeightedHomogeneous.map_algebraMap f.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' r f := Subtype.ext (map_smul (mapAlgHom (Algebra.ofId R R')) r (f : MvPolynomial σ R))

omit [Fintype σ] [Fintype ι] in
@[simp]
theorem coe_polyMap (k : ι → ℕ) (f : weightedHomogeneousSubmodule R (multiWeight b) k) :
    (polyMap b R R' k f : MvPolynomial σ R') = map (algebraMap R R') (f : MvPolynomial σ R) :=
  rfl

variable (b R) in
/-- The monomial basis of `R[X]_k`. -/
noncomputable def monomialBasis (k : ι → ℕ) :
    Module.Basis (blockMonomials b k) R (weightedHomogeneousSubmodule R (multiWeight b) k) :=
  (Module.Basis.span ((basisMonomials σ R).linearIndependent.comp
    (fun c : blockMonomials b k ↦ (c : σ →₀ ℕ)) Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (by
      rw [gradedPiece.weightedHomogeneousSubmodule_eq_span]
      congr 1
      ext p
      simp))

theorem coe_monomialBasis (k : ι → ℕ) (c : blockMonomials b k) :
    (monomialBasis b R k c : MvPolynomial σ R) = monomial (c : σ →₀ ℕ) 1 := by
  rw [monomialBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]
  rfl

omit [Fintype σ] [Fintype ι] in
/-- `R[X]_k → R'[X]_k` is a base change. -/
theorem isBaseChange_polyMap [Finite σ] [Finite ι] (k : ι → ℕ) :
    IsBaseChange R' (polyMap b R R' k) := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ι
  have h := IsBaseChange.comp_equiv (monomialBasis b R k).repr _
    (IsBaseChange.of_basis R (monomialBasis b R' k))
  convert h
  refine (monomialBasis b R k).ext fun c ↦ ?_
  apply Subtype.ext
  simp [coe_monomialBasis]

omit [Fintype σ] [Fintype ι] in
/-- The multidegree-`k` elements of `I R'[X]` are spanned by the images of those of `I`. -/
theorem span_polyMap_image [Finite ι] (I : Ideal (MvPolynomial σ R))
    (hI : I.IsWeightedHomogeneous (multiWeight b)) (k : ι → ℕ) :
    Submodule.span R' (polyMap b R R' k ''
        ((I.restrictScalars R).comap (weightedHomogeneousSubmodule R (multiWeight b) k).subtype :
          Set _)) =
      ((I.map (map (algebraMap R R'))).restrictScalars R').comap
        (weightedHomogeneousSubmodule R' (multiWeight b) k).subtype := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun y hy ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact Ideal.mem_map_of_mem (map (algebraMap R R')) hx
  have hy' : (y : MvPolynomial σ R') ∈ (Submodule.span R' (polyMap b R R' k ''
      ((I.restrictScalars R).comap (weightedHomogeneousSubmodule R (multiWeight b) k).subtype :
        Set _))).map (weightedHomogeneousSubmodule R' (multiWeight b) k).subtype := by
    rw [Submodule.map_span, ← Set.image_comp]
    have := weightedHomogeneousComponent_mem_span_homogImage (algebraMap R R') I hI hy k
    rw [Submodule.subtype_apply,
      ((mem_weightedHomogeneousSubmodule _ _ _ _).mp y.2).weightedHomogeneousComponent_same] at this
    convert this using 2
    ext z
    simp only [Set.mem_image, Function.comp_apply, homogImage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, ⟨hx, x.2⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxk⟩, rfl⟩
      exact ⟨⟨x, hxk⟩, hx, rfl⟩
  obtain ⟨z, hz, hzy⟩ := hy'
  rwa [← Subtype.ext hzy]

omit [Fintype σ] in
variable (b R') in
/-- The map `(R[X]/I)_k → (R'[X]/I R'[X])_k`. -/
noncomputable def baseChangeMap (I : Ideal (MvPolynomial σ R))
    (hI : I.IsWeightedHomogeneous (multiWeight b)) (k : ι → ℕ) :
    gradedPiece b I k →ₗ[R] gradedPiece b (I.map (map (algebraMap R R'))) k :=
  ((Submodule.quotEquivOfEq _ _ (span_polyMap_image I hI k)).toLinearMap.restrictScalars R).comp
    (IsBaseChange.quotientMap R' (polyMap b R R' k) _)

omit [Fintype σ] in
theorem baseChangeMap_mk (I : Ideal (MvPolynomial σ R))
    (hI : I.IsWeightedHomogeneous (multiWeight b)) {k : ι → ℕ}
    (f : weightedHomogeneousSubmodule R (multiWeight b) k) :
    baseChangeMap b R' I hI k (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (polyMap b R R' k f) :=
  rfl

omit [Fintype σ] in
/-- **Graded pieces commute with extension of the coefficients**:
`(R'[X]/I R'[X])_k = R' ⊗_R (R[X]/I)_k` for a multihomogeneous ideal `I`. -/
theorem isBaseChange [Finite σ] (I : Ideal (MvPolynomial σ R))
    (hI : I.IsWeightedHomogeneous (multiWeight b)) (k : ι → ℕ) :
    IsBaseChange R' (baseChangeMap b R' I hI k) :=
  ((isBaseChange_polyMap k).quotient _).comp (IsBaseChange.ofEquiv _)

end gradedPiece

end MvPolynomial

end
end IntervalSource78

-- Upstream file STForMathlib/RingTheory/MvPolynomial/PartialDegree.lean
section IntervalSource79
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# Partial degrees of the Hilbert polynomial of a prime

Let `𝔭` be a multihomogeneous prime of `B = K[X_s : s ∈ σ]`, the variables in blocks `b : σ → ι`,
with `H_𝔭 ≠ 0`. For a set `J` of blocks, let `r_J` be the rank of the variables of the blocks `J`
modulo `𝔭`, that is the transcendence degree of `K[x_s : b s ∈ J]`, `x_s = X_s mod 𝔭`
(`MvPolynomial.blockRank`, a rank in the algebraic matroid `MvPolynomial.varMatroid`). Then
`e_J(B/𝔭) = r_J - |J|` is the partial degree of the Hilbert polynomial `H_𝔭` in `(T_i)_{i ∈ J}`,
and for `J ⊆ J₁` one monomial of `H_𝔭` of top degree attains both `e_J` and `e_{J₁}` (G. Rémond,
*Élimination multihomogène*, Chapter 5 of Nesterenko–Philippon (eds.), *Introduction to algebraic
independence theory*, LNM 1752 (2001), Thm 2.10(1), (3) for primes; Lemma 2.7).

The proofs use the cone decomposition of the standard monomials
(`MvPolynomial.exists_hilbertPoly_eq_sum_conePoly_lex`). The monomials of a cone polynomial lie
below its type, and the free variables of a cone are independent modulo `𝔭`, which gives the upper
bound. For the lower bound, take nested bases `I ⊆ I₁ ⊆ T` of the variables of `J`, of `J₁`, and
of all variables; `T` is a transcendence basis meeting every block, and its type is a monomial of
`H_𝔭` with nonzero coefficient (`MvPolynomial.totalDegree_hilbertPoly_eq_and_one_le_multidegree`).

## Main statements

* `MvPolynomial.le_coneType_of_coeff_conePoly_ne_zero`: the monomials of a cone polynomial lie
  below its type.
* `MvPolynomial.blockRank_mono`, `MvPolynomial.blockRank_inter_add_blockRank_union_le`:
  `J ↦ r_J` is monotone and submodular (Lemma 2.7).
* `MvPolynomial.sum_add_card_le_blockRank`: `∑_{i ∈ J} α_i ≤ r_J - |J|` for every monomial `T^α`
  of `H_𝔭`.
* `MvPolynomial.exists_coeff_hilbertPoly_ne_zero_blockRank`: a monomial of `H_𝔭` of top degree
  with `∑_{i ∈ J} α_i = r_J - |J|` and `∑_{i ∈ J₁} α_i = r_{J₁} - |J₁|`.
* `MvPolynomial.card_le_blockRank`: `|J| ≤ r_J`.
-/



open Finset

namespace MvPolynomial

variable {σ ι K : Type*} [DecidableEq ι]

section DegreeOf

variable {R : Type*} [CommSemiring R]

/-- A substitution `X_j ↦ f_j` with `deg_{X_i} f_j ≤ [i = j]` does not raise the degree in
`X_i`. -/
theorem degreeOf_aeval_le {f : ι → MvPolynomial ι R} {i : ι}
    (hf : ∀ j, degreeOf i (f j) ≤ if i = j then 1 else 0) (P : MvPolynomial ι R) :
    degreeOf i (aeval f P) ≤ degreeOf i P := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun β hβ ↦ ?_)
  rw [aeval_monomial, Finsupp.prod]
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [algebraMap_eq, degreeOf_C, zero_add]
  refine (degreeOf_prod_le _ _ _).trans ?_
  refine le_trans ?_ (monomial_le_degreeOf i hβ)
  calc ∑ j ∈ β.support, degreeOf i (f j ^ β j)
      ≤ ∑ j ∈ β.support, β j * (if i = j then 1 else 0) :=
        Finset.sum_le_sum fun j _ ↦ (degreeOf_pow_le _ _ _).trans
          (Nat.mul_le_mul_left _ (hf j))
    _ ≤ β i := by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
          (fun h ↦ by simp [Finsupp.notMem_support_iff.mp h])]
        simp

end DegreeOf

omit [DecidableEq ι] in
theorem degreeOf_shiftPoly_le (a : ι → ℕ) (P : MvPolynomial ι ℚ) (i : ι) :
    degreeOf i (shiftPoly a P) ≤ degreeOf i P := by
  classical
  refine degreeOf_aeval_le (fun j ↦ ?_) P
  refine (degreeOf_sub_le _ _ _).trans (max_le ?_ (by rw [degreeOf_C]; exact Nat.zero_le _))
  by_cases hij : i = j
  · subst hij
    simp
  · simp [degreeOf_X_of_ne hij]

theorem degreeOf_binomPoly_le (n : ℕ) (j i : ι) :
    degreeOf i (binomPoly n j) ≤ if i = j then n else 0 := by
  rw [binomPoly]
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_C, zero_add, Polynomial.aeval_eq_sum_range]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  rw [Finset.mem_range, ascPochhammer_natDegree] at hk
  rw [smul_eq_C_mul]
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_C, zero_add]
  refine (degreeOf_pow_le _ _ _).trans ?_
  have h1 : degreeOf i (X j + 1 : MvPolynomial ι ℚ) ≤ if i = j then 1 else 0 := by
    refine (degreeOf_add_le _ _ _).trans (max_le ?_ (by simp))
    by_cases hij : i = j
    · subst hij
      simp
    · simp [degreeOf_X_of_ne hij, hij]
  split_ifs at h1 ⊢ with hij
  · exact (Nat.mul_le_mul_left _ h1).trans (by omega)
  · simp [Nat.le_zero.mp h1]

section Cones

variable [Fintype ι]

/-- The monomials of a cone polynomial lie below its type. -/
theorem le_coneType_of_coeff_conePoly_ne_zero {b : σ → ι} {V : Finset σ} {w : ι → ℕ}
    {α : ι →₀ ℕ} (hα : (conePoly b V w).coeff α ≠ 0) (i : ι) : α i ≤ coneType b V i := by
  have h1 := monomial_le_degreeOf i (mem_support_iff.mpr hα)
  refine h1.trans ((degreeOf_shiftPoly_le _ _ i).trans ((degreeOf_prod_le _ _ _).trans ?_))
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by
    have := degreeOf_binomPoly_le (#{s ∈ V | b s = j} - 1) j i
    simpa [Ne.symm hji] using this) (by simp)]
  have := degreeOf_binomPoly_le (#{s ∈ V | b s = i} - 1) i i
  simpa [coneType] using this

/-- For `V` meeting every block, `∑_{i ∈ J} (|V ∩ block i| - 1) + |J| = |V ∩ blocks J|`. -/
theorem sum_coneType_add_card (b : σ → ι) {V : Finset σ}
    (hV : ∀ i, ∃ s ∈ V, b s = i) (J : Finset ι) :
    ∑ i ∈ J, coneType b V i + #J = #{s ∈ V | b s ∈ J} := by
  rw [Finset.card_eq_sum_card_fiberwise (s := {s ∈ V | b s ∈ J}) (f := b) (t := J)
      fun s hs ↦ (mem_filter.mp hs).2,
    Finset.card_eq_sum_ones J, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hfib : {s ∈ {s ∈ V | b s ∈ J} | b s = i} = {s ∈ V | b s = i} := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr fun s _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hi, h⟩⟩
  obtain ⟨s, hs, hsi⟩ := hV i
  have : 0 < #{s ∈ V | b s = i} := Finset.card_pos.mpr ⟨s, by simp [hs, hsi]⟩
  rw [hfib]
  simp only [coneType, Finsupp.equivFunOnFinite_symm_apply_apply]
  omega


end Cones

section Rank

variable [Field K]

/-- The rank of the variables of the blocks `J` modulo `𝔭`, that is the transcendence degree of
`K[x_s : b s ∈ J]`, `x_s = X_s mod 𝔭`. It is `ht 𝔭_J + n_J + |J| - ht 𝔭_J` in Rémond's
notation, so Rémond's `e_J(B/𝔭) = n_J - ht 𝔭_J` is `blockRank 𝔭 b J - |J|`. -/
noncomputable def blockRank (𝔭 : Ideal (MvPolynomial σ K)) [𝔭.IsPrime] (b : σ → ι)
    (J : Set ι) : ℕ :=
  ((varMatroid 𝔭).eRk (b ⁻¹' J)).toNat

omit [DecidableEq ι]

variable [Finite σ] {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime]

theorem cast_blockRank (b : σ → ι) (J : Set ι) :
    (blockRank 𝔭 b J : ℕ∞) = (varMatroid 𝔭).eRk (b ⁻¹' J) :=
  ENat.natCast_toNat (((varMatroid 𝔭).eRk_le_encard _).trans_lt
    (Set.toFinite _).encard_lt_top).ne

theorem card_le_blockRank_of_algebraicIndepOn {b : σ → ι} {J : Set ι} {W : Finset σ}
    (hW : AlgebraicIndepOn K (fun s ↦ Ideal.Quotient.mk 𝔭 (X s)) (W : Set σ))
    (hWJ : ∀ s ∈ W, b s ∈ J) : #W ≤ blockRank 𝔭 b J := by
  have h := (varMatroid_indep_iff.mpr hW).encard_le_eRk_of_subset (X := b ⁻¹' J)
    fun s hs ↦ hWJ s hs
  rw [← cast_blockRank, Set.encard_coe_eq_coe_finsetCard] at h
  exact_mod_cast h

omit [Finite σ] in
/-- Variables independent modulo `𝔭` over which every variable is algebraic form a transcendence
basis of `B/𝔭`. -/
theorem isTranscendenceBasis_of_forall_isAlgebraic {T : Set σ}
    (hT : AlgebraicIndepOn K (fun s ↦ Ideal.Quotient.mk 𝔭 (X s)) T)
    (halg : ∀ s, IsAlgebraic (Algebra.adjoin K ((fun t ↦ Ideal.Quotient.mk 𝔭 (X t)) '' T))
      (Ideal.Quotient.mk 𝔭 (X s))) :
    IsTranscendenceBasis K (fun t : T ↦ Ideal.Quotient.mk 𝔭 (X (t : σ))) := by
  set x : σ → MvPolynomial σ K ⧸ 𝔭 := fun t ↦ Ideal.Quotient.mk 𝔭 (X t)
  have : Nontrivial (MvPolynomial σ K ⧸ 𝔭) := hT.algebraMap_injective.nontrivial
  refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hT, ?_⟩
  change Algebra.IsAlgebraic (Algebra.adjoin K (Set.range fun t : T ↦ x t)) _
  rw [← Set.image_eq_range]
  constructor
  intro a
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine IsAlgebraic.adjoin_of_forall_isAlgebraic (s := Set.range x)
    (fun _ ⟨⟨s, hs⟩, _⟩ ↦ hs ▸ halg s) ?_
  have hP : Ideal.Quotient.mk 𝔭 P = aeval x P :=
    congrArg (· P) (MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ K 𝔭))
  have hmem : Ideal.Quotient.mk 𝔭 P ∈ Algebra.adjoin K (Set.range x) := by
    rw [hP, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  exact isAlgebraic_algebraMap (⟨_, hmem⟩ : Algebra.adjoin K (Set.range x))

/-- `J ↦ blockRank 𝔭 b J` is monotone (Rémond, LNM 1752, Ch. 5, Lemma 2.7, first
inequality). -/
theorem blockRank_mono (b : σ → ι) {J J' : Set ι} (h : J ⊆ J') :
    blockRank 𝔭 b J ≤ blockRank 𝔭 b J' := by
  have := (varMatroid 𝔭).eRk_mono (Set.preimage_mono (f := b) h)
  rw [← cast_blockRank, ← cast_blockRank] at this
  exact_mod_cast this

/-- `J ↦ blockRank 𝔭 b J` is submodular (Rémond, LNM 1752, Ch. 5, Lemma 2.7, second
inequality). -/
theorem blockRank_inter_add_blockRank_union_le (b : σ → ι) (J J' : Set ι) :
    blockRank 𝔭 b (J ∩ J') + blockRank 𝔭 b (J ∪ J') ≤ blockRank 𝔭 b J + blockRank 𝔭 b J' := by
  have := (varMatroid 𝔭).eRk_inter_add_eRk_union_le (b ⁻¹' J) (b ⁻¹' J')
  rw [← Set.preimage_inter, ← Set.preimage_union, ← cast_blockRank, ← cast_blockRank,
    ← cast_blockRank, ← cast_blockRank] at this
  exact_mod_cast this

variable [Finite ι] [DecidableEq ι]

/-- **The partial degrees of `H_𝔭` are at most the `e_J`** (Rémond, LNM 1752, Ch. 5,
Thm 2.10(1), upper bound for primes). For every monomial `T^α` of `H_𝔭` and every set of blocks
`J`, `∑_{i ∈ J} α_i ≤ e_J(B/𝔭) = blockRank 𝔭 b J - |J|`. The monomials of a cone polynomial lie
below its type, and the free variables of a cone of standard monomials are independent
modulo `𝔭`. -/
theorem sum_add_card_le_blockRank {b : σ → ι} (hb : Function.Surjective b)
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b)) {α : ι →₀ ℕ}
    (hα : (hilbertPoly b 𝔭).coeff α ≠ 0) (J : Finset ι) :
    ∑ i ∈ J, α i + #J ≤ blockRank 𝔭 b J := by
  classical
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ι
  let : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  obtain ⟨A, V, hVb, hVstd, -, hH⟩ := exists_hilbertPoly_eq_sum_conePoly_lex hb h𝔭
  rw [hH, coeff_sum] at hα
  obtain ⟨a, ha, hαa⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
  have hind : AlgebraicIndepOn K (fun s ↦ Ideal.Quotient.mk 𝔭 (X s)) (V a : Set σ) :=
    (algebraicIndepOn_iff 𝔭 _).mpr fun f hf hfI ↦
      eq_zero_of_forall_add_notMem_leadingMonomials (hVstd a ha) hf hfI
  have hle := card_le_blockRank_of_algebraicIndepOn
    (hind.mono (Finset.coe_subset.mpr (Finset.filter_subset (fun s ↦ b s ∈ J) (V a))))
    (J := (J : Set ι)) fun s hs ↦ (mem_filter.mp hs).2
  rw [← sum_coneType_add_card b (hVb a ha)] at hle
  refine le_trans ?_ hle
  gcongr with i
  exact le_coneType_of_coeff_conePoly_ne_zero hαa i

/-- **A monomial of `H_𝔭` with the partial degrees `e_J`, `e_{J₁}`** (Rémond, LNM 1752, Ch. 5,
Thm 2.10(3) for primes). For `J ⊆ J₁` there is a monomial `T^α` of `H_𝔭` of total degree
`deg H_𝔭` with `∑_{i ∈ J} α_i = e_J(B/𝔭)` and `∑_{i ∈ J₁} α_i = e_{J₁}(B/𝔭)`. Take nested bases
`I ⊆ I₁ ⊆ T` of the variables of `J`, of `J₁`, and of all variables in the algebraic matroid; `T`
meets every block and `α` is its type. With the upper bound, `e_J(B/𝔭)` is the partial degree of
`H_𝔭` in `(T_i)_{i ∈ J}`. -/
theorem exists_coeff_hilbertPoly_ne_zero_blockRank {b : σ → ι} (hb : Function.Surjective b)
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b)) (hne : hilbertPoly b 𝔭 ≠ 0)
    {J J₁ : Finset ι} (hJ : J ⊆ J₁) :
    ∃ α : ι →₀ ℕ, (hilbertPoly b 𝔭).coeff α ≠ 0 ∧
      α.degree = (hilbertPoly b 𝔭).totalDegree ∧
      ∑ i ∈ J, α i + #J = blockRank 𝔭 b J ∧ ∑ i ∈ J₁, α i + #J₁ = blockRank 𝔭 b J₁ := by
  classical
  have := Fintype.ofFinite ι
  set M := varMatroid 𝔭
  set x : σ → MvPolynomial σ K ⧸ 𝔭 := fun t ↦ Ideal.Quotient.mk 𝔭 (X t)
  have hE : ∀ S : Set σ, S ⊆ M.E := fun S ↦ by simp [M, varMatroid]
  obtain ⟨I, hI⟩ := M.exists_isBasis (b ⁻¹' J) (hE _)
  obtain ⟨I₁, hI₁, hII₁⟩ := hI.indep.subset_isBasis_of_subset
    (hI.subset.trans (Set.preimage_mono (Finset.coe_subset.mpr hJ))) (hE _)
  obtain ⟨B, hB, hI₁B⟩ := hI₁.indep.exists_isBase_superset
  obtain ⟨T, rfl⟩ : ∃ T : Finset σ, (T : Set σ) = B := ⟨(Set.toFinite B).toFinset, by simp⟩
  have hindT : AlgebraicIndepOn K x (T : Set σ) := varMatroid_indep_iff.mp hB.indep
  have halg : ∀ s, IsAlgebraic (Algebra.adjoin K (x '' T)) (x s) := by
    intro s
    by_contra h
    by_cases hs : s ∈ T
    · exact h (isAlgebraic_algebraMap
        (⟨x s, Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩ : Algebra.adjoin K (x '' T)))
    · have := hB.eq_of_subset_indep (varMatroid_indep_iff.mpr (hindT.insert h))
        (Set.subset_insert _ _)
      exact hs (Finset.mem_coe.mp (this ▸ Set.mem_insert s _))
  have hTB := isTranscendenceBasis_of_forall_isAlgebraic hindT halg
  have hTb := forall_exists_mem_of_isAlgebraic hb h𝔭 hne (W := fun _ ↦ (T : Set σ))
    (fun _ ↦ subset_rfl) fun s _ ↦ halg s
  obtain ⟨htot, hmult⟩ := totalDegree_hilbertPoly_eq_and_one_le_multidegree hb h𝔭 hTB hTb
  -- The blocks `J` meet `T` in the basis `I`.
  have hrank : ∀ {J : Finset ι} {I : Set σ}, M.IsBasis I (b ⁻¹' J) → I ⊆ T →
      ∑ i ∈ J, coneType b T i + #J = blockRank 𝔭 b J := by
    intro J I hI hIT
    have hIT' := hI.inter_eq_of_subset_indep hIT hB.indep
    have h := cast_blockRank (𝔭 := 𝔭) b J
    have hfil : (T : Set σ) ∩ b ⁻¹' J = ↑({s ∈ T | b s ∈ J}) := by
      ext s
      simp
    rw [hI.eRk_eq_encard, ← hIT', hfil, Set.encard_coe_eq_coe_finsetCard] at h
    rw [sum_coneType_add_card b hTb]
    exact_mod_cast h.symm
  refine ⟨coneType b T, fun h ↦ ?_, htot.symm, hrank hI (hII₁.trans hI₁B), hrank hI₁ hI₁B⟩
  rw [multidegree, h, mul_zero] at hmult
  exact absurd hmult (by norm_num)

/-- If `H_𝔭 ≠ 0`, the variables of the blocks `J` have rank at least `|J|`, that is
`e_J(B/𝔭) ≥ 0` (Rémond, LNM 1752, Ch. 5, Lemma 2.7, last assertion). -/
theorem card_le_blockRank {b : σ → ι} (hb : Function.Surjective b)
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b)) (hne : hilbertPoly b 𝔭 ≠ 0) (J : Finset ι) :
    #J ≤ blockRank 𝔭 b J := by
  obtain ⟨α, -, -, h, -⟩ := exists_coeff_hilbertPoly_ne_zero_blockRank hb h𝔭 hne
    (subset_refl J)
  omega

end Rank

section Transfer

/-- If every closure in `M` lies in the closure in `N`, then for `S ⊆ S₁`
`r_N(S₁) - r_N(S) ≤ r_M(S₁) - r_M(S)`. -/
theorem _root_.Matroid.eRk_add_eRk_le_of_closure_subset {M N : Matroid σ}
    (hMN : ∀ U, M.closure U ⊆ N.closure U) (hE : M.E = Set.univ) {S S₁ : Set σ}
    (h : S ⊆ S₁) : N.eRk S₁ + M.eRk S ≤ N.eRk S + M.eRk S₁ := by
  obtain ⟨B, hB⟩ := M.exists_isBasis S (hE ▸ Set.subset_univ S)
  obtain ⟨B₁, hB₁, hBB₁⟩ := hB.indep.subset_isBasis_of_subset (hB.subset.trans h)
    (hE ▸ Set.subset_univ S₁)
  have h1 : N.eRk S₁ ≤ N.eRk S + (B₁ \ B).encard := by
    have hS₁ : S₁ ⊆ N.closure B₁ := fun s hs ↦ hMN B₁ (hB₁.subset_closure hs)
    calc N.eRk S₁ ≤ N.eRk (N.closure B₁) := N.eRk_mono hS₁
      _ = N.eRk B₁ := N.eRk_closure_eq B₁
      _ ≤ N.eRk (S ∪ (B₁ \ B)) := N.eRk_mono fun t ht ↦ by
          by_cases htB : t ∈ B
          · exact Or.inl (hB.subset htB)
          · exact Or.inr ⟨ht, htB⟩
      _ ≤ N.eRk S + (B₁ \ B).encard := N.eRk_union_le_eRk_add_encard S _
  have h2 : M.eRk S₁ = (B₁ \ B).encard + M.eRk S := by
    rw [← hB₁.encard_eq_eRk, ← hB.encard_eq_eRk, Set.encard_sdiff_add_encard_of_subset hBB₁]
  rw [h2]
  calc N.eRk S₁ + M.eRk S ≤ N.eRk S + (B₁ \ B).encard + M.eRk S := add_le_add_left h1 _
    _ = N.eRk S + ((B₁ \ B).encard + M.eRk S) := add_assoc _ _ _

variable {K L : Type*} [Field K] [Field L]

theorem mem_closure_varMatroid_iff {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime] {U : Set σ}
    {s : σ} : s ∈ (varMatroid 𝔭).closure U ↔
      IsAlgebraic (Algebra.adjoin K ((fun t ↦ Ideal.Quotient.mk 𝔭 (X t)) '' U))
        (Ideal.Quotient.mk 𝔭 (X s)) := by
  rw [varMatroid, Matroid.comap_closure_eq, Set.mem_preimage,
    AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]

/-- **Algebraic relations transfer along an extension of primes**: if `𝔮 ∩ K[X] = 𝔭` for a
prime `𝔮` of `L[X]`, then every `x_s` algebraic over `K[x_T]` modulo `𝔭` is algebraic over
`L[y_T]` modulo `𝔮`. -/
theorem closure_varMatroid_subset (ρ : K →+* L) {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime]
    {q : Ideal (MvPolynomial σ L)} [q.IsPrime] (hq : q.comap (map ρ) = 𝔭) (U : Set σ) :
    (varMatroid 𝔭).closure U ⊆ (varMatroid q).closure U := by
  intro s hs
  rw [mem_closure_varMatroid_iff] at hs ⊢
  set φ : MvPolynomial σ K ⧸ 𝔭 →+* MvPolynomial σ L ⧸ q :=
    Ideal.Quotient.lift 𝔭 ((Ideal.Quotient.mk q).comp (map ρ)) fun a ha ↦ by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hq]
      exact ha
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      ← Ideal.mem_comap, hq] at ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have hφX : ∀ t, φ (Ideal.Quotient.mk 𝔭 (X t)) = Ideal.Quotient.mk q (X t) := fun t ↦ by
    simp [φ]
  set A := Algebra.adjoin K ((fun t ↦ Ideal.Quotient.mk 𝔭 (X t)) '' U)
  set B := Algebra.adjoin L ((fun t ↦ Ideal.Quotient.mk q (X t)) '' U)
  obtain ⟨p, hp0, hp⟩ := hs
  have hmem : ∀ a ∈ A, φ a ∈ B := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨t, ht, rfl⟩ := hx
      exact Algebra.subset_adjoin ⟨t, ht, (hφX t).symm⟩
    | algebraMap r =>
      have : φ (algebraMap K _ r) = algebraMap L _ (ρ r) := by
        change φ (Ideal.Quotient.mk 𝔭 (C r)) = Ideal.Quotient.mk q (C (ρ r))
        simp [φ]
      rw [this]
      exact B.algebraMap_mem _
    | add x y _ _ hx hy => rw [map_add]; exact B.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact B.mul_mem hx hy
  set ψ : A →+* B := (φ.comp A.val.toRingHom).codRestrict B.toSubsemiring fun a ↦ hmem a a.2
  have hψ : Function.Injective ψ := fun a b h ↦
    Subtype.ext (hφ (congrArg Subtype.val h))
  refine ⟨p.map ψ, (Polynomial.map_ne_zero_iff hψ).mpr hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← hφX s]
  have hcomp : (algebraMap B (MvPolynomial σ L ⧸ q)).comp ψ = φ.comp (algebraMap A _) := rfl
  rw [hcomp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hp, map_zero]

variable [Finite σ]

omit [DecidableEq ι] in
/-- **Block ranks along an extension of primes**: if `𝔮 ∩ K[X] = 𝔭`, then for `J ⊆ J₁`,
`r_{J₁}(𝔮) - r_J(𝔮) ≤ r_{J₁}(𝔭) - r_J(𝔭)` (the last assertion of Rémond's Lemma 2.12). -/
theorem blockRank_add_blockRank_le (ρ : K →+* L) {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime]
    {q : Ideal (MvPolynomial σ L)} [q.IsPrime] (hq : q.comap (map ρ) = 𝔭) (b : σ → ι)
    {J J₁ : Set ι} (h : J ⊆ J₁) :
    blockRank q b J₁ + blockRank 𝔭 b J ≤ blockRank q b J + blockRank 𝔭 b J₁ := by
  have := Matroid.eRk_add_eRk_le_of_closure_subset (closure_varMatroid_subset ρ hq)
    (by simp [varMatroid]) (Set.preimage_mono (f := b) h)
  rw [← cast_blockRank, ← cast_blockRank, ← cast_blockRank, ← cast_blockRank] at this
  exact_mod_cast this

end Transfer

end MvPolynomial

end

end IntervalSource79

-- Upstream file STForMathlib/RingTheory/MvPolynomial/Splitting.lean
section IntervalSource80
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.


/-!
# Splitting off one generic form

For an index `d = (d₀, d')` (`d : Option κ → ι → ℕ`, `d₀ = d none`), the coefficient ring of
the generic forms splits as `R[d] ≅ R[u^{(0)}][d']` (`MvPolynomial.splitEquiv`), and under this
isomorphism `𝔄_d(I) = 𝔄_{d'}(𝔄_{(d₀)}(I))` (`MvPolynomial.map_splitEquiv_charIdeal`, over a
Noetherian ring). Characteristic ideals commute with localization of the coefficients
(`MvPolynomial.map_charIdeal_of_isLocalization`), so with `L = Frac(K[u^{(0)}])` and
`𝔮 = 𝔄_{(d₀)}(𝔭) L[X]`:

* `𝔄_{d'}(𝔮) = 𝔄_d(𝔭) L[d'][X]` (`MvPolynomial.charIdeal_map_charIdeal`);
* `𝔈_{d'}(𝔮) = 𝔈_d(𝔭) L[d']` (`MvPolynomial.elimIdeal_map_charIdeal`).

These are the third and fourth assertions of G. Rémond's Lemma 2.12 (*Élimination
multihomogène*, Chapter 5 of Nesterenko–Philippon (eds.), *Introduction to algebraic
independence theory*, LNM 1752 (2001)), the induction step of Thm 2.13 and Prop. 3.4. The key
point is `𝔄_{d'}(J : 𝔪^∞) = 𝔄_{d'}(J)` (`MvPolynomial.saturation_genericIdeal_saturation`): over a
Noetherian ring `J : 𝔪^∞ = J : 𝔪^k`, and `(J : 𝔪^k)[d'] ⊆ J[d'] : 𝔪^k`.

## Main statements

* `MvPolynomial.map_saturation_of_equiv`: saturation commutes with isomorphisms of coefficients.
* `MvPolynomial.map_map_genericIdeal`, `MvPolynomial.map_charIdeal_of_isLocalization`: generic
  and characteristic ideals under maps and localizations of the coefficients.
* `MvPolynomial.comap_C_map_map_of_equiv`, `MvPolynomial.comap_C_map_map_of_isLocalization`:
  intersecting with the constants commutes with them.
* `MvPolynomial.saturation_genericIdeal_saturation`, `MvPolynomial.map_splitEquiv_charIdeal`.
* `MvPolynomial.charIdeal_map_charIdeal`, `MvPolynomial.elimIdeal_map_charIdeal`.
-/



open Finset

namespace MvPolynomial

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι}

section Map

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Saturation can only grow under a map of coefficients. -/
theorem map_saturation_le (f : R →+* S) (J : Ideal (MvPolynomial σ R)) :
    (saturation b J).map (map f) ≤ saturation b (J.map (map f)) := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  obtain ⟨n, hn⟩ := mem_saturation.mp hx
  refine mem_saturation.mpr ⟨n, fun g hg ↦ ?_⟩
  have hle : (irrelevantIdeal R b ^ n).map (map f) ≤ (J.map (map f)).colon {map f x} := by
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap, Submodule.mem_colon_singleton, smul_eq_mul, ← map_mul]
    exact Ideal.mem_map_of_mem _ (hn g hg)
  rw [← map_irrelevantIdeal f, ← Ideal.map_pow] at hg
  have := hle hg
  rwa [Submodule.mem_colon_singleton, smul_eq_mul] at this

/-- **Saturation commutes with isomorphisms of the coefficients.** -/
theorem map_saturation_of_equiv (e : R ≃+* S) (J : Ideal (MvPolynomial σ R)) :
    (saturation b J).map (map e.toRingHom) = saturation b (J.map (map e.toRingHom)) := by
  refine le_antisymm (map_saturation_le _ J) ?_
  have hinv : ∀ I : Ideal (MvPolynomial σ R),
      (I.map (map e.toRingHom)).map (map e.symm.toRingHom) = I := by
    intro I
    rw [Ideal.map_map]
    convert Ideal.map_id I
    refine RingHom.ext fun p ↦ ?_
    rw [RingHom.comp_apply, map_map, RingHom.id_apply]
    convert map_id p
    exact RingHom.ext fun a ↦ by simp
  have h := map_saturation_le (b := b) e.symm.toRingHom (J.map (map e.toRingHom))
  rw [hinv] at h
  have h2 := Ideal.map_mono (f := map e.toRingHom) h
  have hinv' : ∀ I : Ideal (MvPolynomial σ S),
      (I.map (map e.symm.toRingHom)).map (map e.toRingHom) = I := by
    intro I
    rw [Ideal.map_map]
    convert Ideal.map_id I
    refine RingHom.ext fun p ↦ ?_
    rw [RingHom.comp_apply, map_map, RingHom.id_apply]
    convert map_id p
    exact RingHom.ext fun a ↦ by simp
  rwa [hinv'] at h2

end Map

section Saturate

variable {R : Type*} [CommRing R] {κ : Type*} {d : κ → ι → ℕ}

theorem saturation_mono {I J : Ideal (MvPolynomial σ R)} (h : I ≤ J) :
    saturation b I ≤ saturation b J := fun _ hf ↦
  let ⟨n, hn⟩ := mem_saturation.mp hf
  mem_saturation.mpr ⟨n, fun g hg ↦ h (hn g hg)⟩

theorem genericIdeal_mono {I J : Ideal (MvPolynomial σ R)} (h : I ≤ J) :
    genericIdeal R b d I ≤ genericIdeal R b d J :=
  sup_le_sup_right (Ideal.map_mono h) _

/-- `(J : 𝔪^k)[d] ⊆ J[d] : 𝔪^k`. -/
theorem genericIdeal_colon_le (J : Ideal (MvPolynomial σ R)) (k : ℕ) :
    genericIdeal R b d (J.colon (irrelevantIdeal R b ^ k : Set _)) ≤
      (genericIdeal R b d J).colon
        (irrelevantIdeal (MvPolynomial (GenericVar b d) R) b ^ k : Set _) := by
  have hJ : genericIdeal R b d J ≤ (genericIdeal R b d J).colon
      (irrelevantIdeal (MvPolynomial (GenericVar b d) R) b ^ k : Set _) :=
    fun x hx ↦ Submodule.mem_colon.mpr fun g _ ↦ by
      rw [smul_eq_mul, mul_comm]
      exact Ideal.mul_mem_left _ g hx
  refine sup_le (Ideal.map_le_iff_le_comap.mpr fun f hf ↦ ?_) (le_sup_right.trans hJ)
  rw [Ideal.mem_comap, mem_colon_irrelevantIdeal_pow_iff]
  intro c hc
  have h1 := mem_colon_irrelevantIdeal_pow_iff.mp hf c hc
  have : monomial c (1 : MvPolynomial (GenericVar b d) R) * map C f =
      map C (monomial c 1 * f) := by
    simp [map_monomial]
  rw [this]
  exact le_sup_left (a := J.map (map C)) (Ideal.mem_map_of_mem _ h1)

variable [IsNoetherianRing R]

/-- **Saturating before adding generic forms changes nothing**: `𝔄_d(J : 𝔪^∞) = 𝔄_d(J)`. -/
theorem saturation_genericIdeal_saturation (J : Ideal (MvPolynomial σ R)) :
    saturation b (genericIdeal R b d (saturation b J)) = saturation b (genericIdeal R b d J) := by
  refine le_antisymm ?_ (saturation_mono (genericIdeal_mono (le_saturation J)))
  obtain ⟨k, hk⟩ := exists_saturation_eq_colon (b := b) J
  intro x hx
  obtain ⟨n, hn⟩ := mem_saturation.mp hx
  refine mem_saturation.mpr ⟨k + n, fun g hg ↦ ?_⟩
  rw [pow_add] at hg
  refine Submodule.mul_induction_on hg (fun a ha c hc ↦ ?_)
    (fun a c ha hc ↦ by rw [add_mul]; exact Ideal.add_mem _ ha hc)
  have h1 : c * x ∈ (genericIdeal R b d J).colon
      (irrelevantIdeal (MvPolynomial (GenericVar b d) R) b ^ k : Set _) :=
    genericIdeal_colon_le J k (hk ▸ hn c hc)
  rw [Submodule.mem_colon] at h1
  have := h1 a ha
  rw [smul_eq_mul, mul_comm] at this
  rwa [mul_assoc]

end Saturate

section Generic

variable {R S : Type*} [CommRing R] [CommRing S] {κ : Type*} {d : κ → ι → ℕ}

theorem map_map_genericForm (f : R →+* S) (l : κ) :
    map (map f) (genericForm R b d l) = genericForm S b d l := by
  simp [genericForm, map_monomial]

theorem map_map_genericIdeal (f : R →+* S) (I : Ideal (MvPolynomial σ R)) :
    (genericIdeal R b d I).map (map (map f)) = genericIdeal S b d (I.map (map f)) := by
  rw [genericIdeal, genericIdeal, Ideal.map_sup, Ideal.map_span, Ideal.map_map, Ideal.map_map]
  congr 1
  · congr 1
    refine RingHom.ext fun p ↦ ?_
    simp only [RingHom.comp_apply, map_map]
    congr 2
    exact RingHom.ext fun a ↦ by simp
  · rw [← Set.range_comp]
    congr 2
    exact _root_.funext (map_map_genericForm f)

variable [Algebra R S] (M : Submonoid R) [IsLocalization M S]

include M in
attribute [local instance] algebraMvPolynomial in
/-- **Characteristic ideals commute with localization of the coefficients.** -/
theorem map_charIdeal_of_isLocalization (I : Ideal (MvPolynomial σ R)) :
    (charIdeal R b d I).map (map (map (algebraMap R S))) =
      charIdeal S b d (I.map (map (algebraMap R S))) := by
  rw [charIdeal_eq_saturation, charIdeal_eq_saturation, ← map_map_genericIdeal]
  exact map_saturation (M.map (C (σ := GenericVar b d))) _

end Generic

section Comap

omit [Fintype σ] in
/-- Constants commute with isomorphisms of the coefficients. -/
theorem comap_C_map_map_of_equiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (J : Ideal (MvPolynomial σ A)) :
    (J.map (map e.toRingHom)).comap C = (J.comap C).map e.toRingHom := by
  have h1 : J.map (map e.toRingHom) = J.comap (map e.symm.toRingHom) :=
    Ideal.map_comap_of_equiv (I := J) (mapEquiv σ e)
  have h2 : (J.comap C).map e.toRingHom = (J.comap C).comap (e.symm : B →+* A) :=
    Ideal.map_comap_of_equiv e
  rw [h1, h2, Ideal.comap_comap, Ideal.comap_comap]
  congr 1
  exact RingHom.ext fun a ↦ by simp

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (M : Submonoid A)
  [IsLocalization M B]

omit [Fintype σ] in
include M in
attribute [local instance] algebraMvPolynomial in
/-- **Constants commute with localization of the coefficients.** -/
theorem comap_C_map_map_of_isLocalization (J : Ideal (MvPolynomial σ A)) :
    (J.map (map (algebraMap A B))).comap C = (J.comap C).map (algebraMap A B) := by
  refine le_antisymm (fun y hy ↦ ?_) (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_)
  · obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective M y
    rw [Ideal.mem_comap, isLocalization_C_mk' M] at hy
    obtain ⟨_, ⟨t, ht, rfl⟩, hta⟩ := (IsLocalization.mk'_mem_map_algebraMap_iff
      (M.map (C (σ := σ))) (MvPolynomial σ B) J _ _).mp hy
    rw [← map_mul] at hta
    exact (IsLocalization.mk'_mem_map_algebraMap_iff M B _ _ _).mpr ⟨t, ht, hta⟩
  · rw [Ideal.mem_comap, Ideal.mem_comap, ← map_C]
    exact Ideal.mem_map_of_mem _ hx

end Comap

section Split

variable {R : Type*} [CommRing R] {κ : Type*} (d : Option κ → ι → ℕ)

variable (b) in
/-- The coefficients of the generic forms of index `d = (d₀, d')`, split into those of `d'` and
those of `d₀ = d none`. -/
def splitVar : GenericVar b d ≃
    GenericVar b (fun l : κ ↦ d (some l)) ⊕ GenericVar b (fun _ : Unit ↦ d none) where
  toFun
    | ⟨none, m⟩ => .inr ⟨(), m⟩
    | ⟨some l, m⟩ => .inl ⟨l, m⟩
  invFun
    | .inl ⟨l, m⟩ => ⟨some l, m⟩
    | .inr ⟨(), m⟩ => ⟨none, m⟩
  left_inv := by rintro ⟨_ | l, m⟩ <;> rfl
  right_inv := by rintro (⟨l, m⟩ | ⟨⟨⟩, m⟩) <;> rfl

variable (R b) in
/-- `R[d] ≅ R[d₀][d']`. -/
noncomputable def splitEquiv : MvPolynomial (GenericVar b d) R ≃+*
    MvPolynomial (GenericVar b (fun l : κ ↦ d (some l)))
      (MvPolynomial (GenericVar b (fun _ : Unit ↦ d none)) R) :=
  (renameEquiv R (splitVar b d)).toRingEquiv.trans (sumRingEquiv R _ _)

theorem splitEquiv_C (r : R) : splitEquiv b R d (C r) = C (C r) := by
  simp [splitEquiv, sumRingEquiv_C]

theorem splitEquiv_X_some (l : κ) (m : blockMonomials b (d (some l))) :
    splitEquiv b R d (X ⟨some l, m⟩) = X ⟨l, m⟩ := by
  simp [splitEquiv, splitVar, sumRingEquiv_X_inl]

theorem splitEquiv_X_none (m : blockMonomials b (d none)) :
    splitEquiv b R d (X ⟨none, m⟩) = C (X ⟨(), m⟩) := by
  simp [splitEquiv, splitVar, sumRingEquiv_X_inr]

theorem map_splitEquiv_genericForm_some (l : κ) :
    map (splitEquiv b R d).toRingHom (genericForm R b d (some l)) =
      genericForm _ b (fun l : κ ↦ d (some l)) l := by
  simp [genericForm, map_monomial, splitEquiv_X_some]

theorem map_splitEquiv_genericForm_none :
    map (splitEquiv b R d).toRingHom (genericForm R b d none) =
      map C (genericForm R b (fun _ : Unit ↦ d none) ()) := by
  simp [genericForm, map_monomial, splitEquiv_X_none]

theorem map_splitEquiv_comp_map_C :
    (map (splitEquiv b R d).toRingHom).comp (map C : MvPolynomial σ R →+* _) =
      (map C).comp (map C) := by
  refine RingHom.ext fun p ↦ ?_
  simp only [RingHom.comp_apply, map_map]
  congr 2
  exact RingHom.ext fun a ↦ by simp [splitEquiv_C]

/-- `R[d]`-generic ideal, split: `I[d] = (I[d₀])[d']`. -/
theorem map_splitEquiv_genericIdeal (I : Ideal (MvPolynomial σ R)) :
    (genericIdeal R b d I).map (map (splitEquiv b R d).toRingHom) =
      genericIdeal _ b (fun l : κ ↦ d (some l)) (genericIdeal R b (fun _ : Unit ↦ d none) I) := by
  have hA : ⇑(map (splitEquiv b R d).toRingHom) '' Set.range (genericForm R b d) =
      insert (map C (genericForm R b (fun _ : Unit ↦ d none) ()))
        (Set.range (genericForm _ b (fun l : κ ↦ d (some l)))) := by
    rw [Option.range_eq, Set.image_insert_eq, map_splitEquiv_genericForm_none d, ← Set.range_comp]
    congr 2
    exact _root_.funext (map_splitEquiv_genericForm_some d)
  have hB : ⇑(map (C : MvPolynomial (GenericVar b fun _ : Unit ↦ d none) R →+*
        MvPolynomial (GenericVar b fun l : κ ↦ d (some l)) _)) ''
        Set.range (genericForm R b (fun _ : Unit ↦ d none)) =
      {map C (genericForm R b (fun _ : Unit ↦ d none) ())} := by
    rw [← Set.range_comp, Set.range_unique]
    rfl
  rw [genericIdeal, genericIdeal, genericIdeal, Ideal.map_sup, Ideal.map_sup, Ideal.map_span,
    Ideal.map_span, Ideal.map_map, map_splitEquiv_comp_map_C d, ← Ideal.map_map, hA, hB,
    Ideal.span_insert, sup_assoc]

variable [IsNoetherianRing R]

/-- **Splitting the characteristic ideal**: `𝔄_d(I) = 𝔄_{d'}(𝔄_{(d₀)}(I))` under
`R[d] ≅ R[d₀][d']`. -/
theorem map_splitEquiv_charIdeal (I : Ideal (MvPolynomial σ R)) :
    (charIdeal R b d I).map (map (splitEquiv b R d).toRingHom) =
      charIdeal _ b (fun l : κ ↦ d (some l)) (charIdeal R b (fun _ : Unit ↦ d none) I) := by
  rw [charIdeal_eq_saturation, map_saturation_of_equiv, map_splitEquiv_genericIdeal,
    charIdeal_eq_saturation, charIdeal_eq_saturation, saturation_genericIdeal_saturation]

/-- **Eliminating fewer forms**: if `𝔈_d(I) = 0`, then `𝔈_{(d₀)}(I) = 0`. -/
theorem elimIdeal_none_eq_bot {I : Ideal (MvPolynomial σ R)} (h : elimIdeal R b d I = ⊥) :
    elimIdeal R b (fun _ : Unit ↦ d none) I = ⊥ := by
  rw [eq_bot_iff]
  intro c hc
  have h1 : (C (C c) : MvPolynomial σ (MvPolynomial (GenericVar b fun l : κ ↦ d (some l))
      (MvPolynomial (GenericVar b fun _ : Unit ↦ d none) R))) ∈
      (charIdeal R b d I).map (map (splitEquiv b R d).toRingHom) := by
    rw [map_splitEquiv_charIdeal]
    refine le_saturation _ ((le_sup_left : _ ≤ genericIdeal _ b _ _) ?_)
    have : (C (C c) : MvPolynomial σ (MvPolynomial (GenericVar b fun l : κ ↦ d (some l))
        (MvPolynomial (GenericVar b fun _ : Unit ↦ d none) R))) = map C (C c) := by
      rw [map_C]
    rw [this]
    exact Ideal.mem_map_of_mem _ hc
  have h2 : C c ∈ ((charIdeal R b d I).map (map (splitEquiv b R d).toRingHom)).comap C := h1
  rw [comap_C_map_map_of_equiv, ← elimIdeal, h, Ideal.map_bot, Ideal.mem_bot] at h2
  rw [Ideal.mem_bot]
  exact C_injective _ _ (h2.trans C_0.symm)

end Split

section Reindex

variable {R : Type*} [CommRing R] {κ κ' : Type*} (f : κ' ≃ κ) (d : κ → ι → ℕ)

variable (R b) in
/-- Reindexing the generic forms along `f : κ' ≃ κ`. -/
noncomputable def reindexEquiv : MvPolynomial (GenericVar b (d ∘ f)) R ≃+*
    MvPolynomial (GenericVar b d) R :=
  (renameEquiv R (Equiv.sigmaCongrLeft f (β := fun l ↦ blockMonomials b (d l)))).toRingEquiv

theorem map_reindexEquiv_genericForm (l : κ') :
    map (reindexEquiv b R f d).toRingHom (genericForm R b (d ∘ f) l) = genericForm R b d (f l) := by
  simp [genericForm, map_monomial, reindexEquiv]

theorem map_reindexEquiv_genericIdeal (I : Ideal (MvPolynomial σ R)) :
    (genericIdeal R b (d ∘ f) I).map (map (reindexEquiv b R f d).toRingHom) =
      genericIdeal R b d I := by
  rw [genericIdeal, genericIdeal, Ideal.map_sup, Ideal.map_span, Ideal.map_map, ← Set.range_comp]
  congr 1
  · congr 1
    refine RingHom.ext fun p ↦ ?_
    simp only [RingHom.comp_apply, map_map]
    congr 2
    exact RingHom.ext fun a ↦ by simp [reindexEquiv]
  · congr 1
    rw [show ⇑(map (reindexEquiv b R f d).toRingHom) ∘ genericForm R b (d ∘ f) =
      genericForm R b d ∘ f from _root_.funext (map_reindexEquiv_genericForm f d)]
    exact f.surjective.range_comp _

theorem map_reindexEquiv_charIdeal (I : Ideal (MvPolynomial σ R)) :
    (charIdeal R b (d ∘ f) I).map (map (reindexEquiv b R f d).toRingHom) = charIdeal R b d I := by
  rw [charIdeal_eq_saturation, map_saturation_of_equiv, map_reindexEquiv_genericIdeal,
    charIdeal_eq_saturation]

theorem map_reindexEquiv_elimIdeal (I : Ideal (MvPolynomial σ R)) :
    (elimIdeal R b (d ∘ f) I).map (reindexEquiv b R f d).toRingHom = elimIdeal R b d I := by
  rw [elimIdeal, elimIdeal, ← comap_C_map_map_of_equiv, map_reindexEquiv_charIdeal]

theorem elimIdeal_comp_eq_bot_iff (I : Ideal (MvPolynomial σ R)) :
    elimIdeal R b (d ∘ f) I = ⊥ ↔ elimIdeal R b d I = ⊥ := by
  rw [← map_reindexEquiv_elimIdeal f d I]
  exact (Ideal.map_eq_bot_iff_of_injective (reindexEquiv b R f d).injective).symm

end Reindex

section Field

variable {K : Type*} [Field K] {κ : Type*} (d : Option κ → ι → ℕ) (𝔭 : Ideal (MvPolynomial σ K))

/-- **Rémond's Lemma 2.12, third assertion**: with `L = Frac(K[u^{(0)}])` and
`𝔮 = 𝔄_{(d₀)}(𝔭) L[X]`, `𝔄_{d'}(𝔮) = 𝔄_d(𝔭) L[d'][X]` under `K[d] ≅ K[u^{(0)}][d']`. -/
theorem charIdeal_map_charIdeal :
    charIdeal (FractionRing (GenericRing K b (d none))) b (fun l : κ ↦ d (some l))
      ((charIdeal K b (fun _ : Unit ↦ d none) 𝔭).map
        (map (algebraMap (GenericRing K b (d none)) (FractionRing (GenericRing K b (d none)))))) =
      ((charIdeal K b d 𝔭).map (map (splitEquiv b K d).toRingHom)).map
        (map (map (algebraMap (GenericRing K b (d none))
          (FractionRing (GenericRing K b (d none)))))) := by
  rw [map_splitEquiv_charIdeal,
    map_charIdeal_of_isLocalization (nonZeroDivisors (GenericRing K b (d none)))]

attribute [local instance] algebraMvPolynomial in
/-- **Rémond's Lemma 2.12, fourth assertion**: `𝔈_{d'}(𝔮) = 𝔈_d(𝔭) L[d']`. -/
theorem elimIdeal_map_charIdeal :
    elimIdeal (FractionRing (GenericRing K b (d none))) b (fun l : κ ↦ d (some l))
      ((charIdeal K b (fun _ : Unit ↦ d none) 𝔭).map
        (map (algebraMap (GenericRing K b (d none)) (FractionRing (GenericRing K b (d none)))))) =
      ((elimIdeal K b d 𝔭).map (splitEquiv b K d).toRingHom).map
        (map (algebraMap (GenericRing K b (d none))
          (FractionRing (GenericRing K b (d none))))) := by
  have h := comap_C_map_map_of_isLocalization (σ := σ)
    (B := MvPolynomial (GenericVar b fun l : κ ↦ d (some l))
      (FractionRing (GenericRing K b (d none))))
    ((nonZeroDivisors (GenericRing K b (d none))).map C)
    ((charIdeal K b d 𝔭).map (map (splitEquiv b K d).toRingHom))
  rw [elimIdeal, charIdeal_map_charIdeal]
  refine h.trans ?_
  rw [comap_C_map_map_of_equiv]
  rfl

end Field

end MvPolynomial

end

end IntervalSource80

-- Upstream file STForMathlib/RingTheory/MvPolynomial/EliminantCriterion.lean
section IntervalSource81
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# When the eliminant ideal vanishes

G. Rémond's criterion for the vanishing of the eliminant ideal (*Élimination multihomogène*,
Chapter 5 of Nesterenko–Philippon (eds.), *Introduction to algebraic independence theory*,
LNM 1752 (2001), Theorem 2.13 (1)): for a multihomogeneous prime `𝔭` of `K[X]` and multidegrees
`d = (d_l)_{l ∈ κ}`, `𝔈_d(𝔭) = 0` if and only if `𝔪 ⊄ 𝔭` and `e_J(𝔭) ≥ r_J(d)` for every set `J` of
blocks, where `r_J(d)` (`MvPolynomial.numForms`) counts the `l` with `supp d_l ⊆ J`
(`MvPolynomial.elimIdeal_eq_bot_iff`).

Both directions are inductions on the number of forms (`Fintype.induction_empty_option`) through
the generic hypersurface section `𝔮 = 𝔄_{(d₀)}(𝔭) L[X]` of Lemma 2.12, with `𝔈_{d'}(𝔮) = 𝔈_d(𝔭)
L[d']` and `H_𝔮 = Δ_{d₀} H_𝔭`. Rémond's specializations and prime avoidance (which need `K`
infinite and the principal ideal theorem) are replaced by the partial degrees of the Hilbert
polynomial (`MvPolynomial.exists_coeff_hilbertPoly_ne_zero_blockRank`):

* the monomials of `Δ_e P = P(T) - P(T - e)` lie strictly below monomials of `P` and agree with
  them outside `supp e` (`MvPolynomial.exists_of_coeff_sub_shiftPoly_ne_zero`), so the partial
  degrees drop by one exactly for the `J ⊇ supp e`;
* a top monomial `T^α` of `H_𝔭` with `α_i > 0`, `e_i > 0` gives the monomial `T^{α - ε_i}` of
  `Δ_e H_𝔭`, by positivity of the top coefficients
  (`MvPolynomial.coeff_hilbertPoly_sub_shiftPoly_ne_zero`); so `𝔈_{(e)}(𝔭) = 0` as soon as
  `e_{supp e}(𝔭) ≥ 1`, since otherwise `𝔮 = L[X]` and `Δ_e H_𝔭 = 0`;
* in the remaining case Rémond's last assertion of Lemma 2.12 is
  `MvPolynomial.blockRank_add_blockRank_le`.

## Main statements

* `MvPolynomial.numForms`: `r_J(d)`.
* `MvPolynomial.exists_of_coeff_sub_shiftPoly_ne_zero`,
  `MvPolynomial.coeff_hilbertPoly_sub_shiftPoly_ne_zero`: monomials of `Δ_e P`.
* `MvPolynomial.numForms_add_card_le_blockRank`,
  `MvPolynomial.elimIdeal_eq_bot_of_numForms_add_card_le`, `MvPolynomial.elimIdeal_eq_bot_iff`:
  Theorem 2.13 (1).
-/



open Finset

namespace MvPolynomial

section Shift

variable {ι : Type*} [Fintype ι]

/-- The expansion `∏_i (X_i - c_i)^{α_i} = ∑_{p ≤ α} ∏_i C(α_i, p_i) (-c_i)^{α_i - p_i} X^p`. -/
theorem prod_X_sub_C_pow_eq_sum [DecidableEq ι] (c : ι → ℚ) (α : ι → ℕ) :
    (∏ i, (X i - C (c i)) ^ α i : MvPolynomial ι ℚ) =
      ∑ p ∈ Fintype.piFinset fun i ↦ range (α i + 1),
        monomial (∑ i, Finsupp.single i (p i))
          (∏ i, ((α i).choose (p i) : ℚ) * (-c i) ^ (α i - p i)) := by
  have h : ∀ i, (X i - C (c i)) ^ α i = ∑ m ∈ range (α i + 1),
      (monomial (Finsupp.single i m) (((α i).choose m : ℚ) * (-c i) ^ (α i - m)) :
        MvPolynomial ι ℚ) := by
    intro i
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [X_pow_eq_monomial, ← map_neg, ← map_pow, ← map_natCast (C : ℚ →+* MvPolynomial ι ℚ),
      mul_assoc, ← map_mul, mul_comm, C_mul_monomial, mul_one, mul_comm]
  rw [Finset.prod_congr rfl fun i _ ↦ h i, Finset.prod_univ_sum]
  exact Finset.sum_congr rfl fun p _ ↦ (monomial_sum_prod _ _ _).symm

theorem coeff_prod_X_sub_C_pow (c : ι → ℚ) (α : ι → ℕ) (β : ι →₀ ℕ) :
    (∏ i, (X i - C (c i)) ^ α i : MvPolynomial ι ℚ).coeff β =
      if ∀ i, β i ≤ α i then ∏ i, ((α i).choose (β i) : ℚ) * (-c i) ^ (α i - β i) else 0 := by
  classical
  have key : ∀ p : ι → ℕ, (∑ i, Finsupp.single i (p i) = β ↔ p = ⇑β) := by
    intro p
    constructor
    · rintro rfl
      funext j
      simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
    · rintro rfl
      ext j
      simp
  rw [prod_X_sub_C_pow_eq_sum, coeff_sum]
  simp only [coeff_monomial, key]
  rw [Finset.sum_ite_eq']
  congr 1
  simp

theorem le_of_coeff_prod_X_sub_C_pow_ne_zero {c : ι → ℚ} {α : ι → ℕ} {β : ι →₀ ℕ}
    (h : (∏ i, (X i - C (c i)) ^ α i : MvPolynomial ι ℚ).coeff β ≠ 0) :
    (∀ i, β i ≤ α i) ∧ ∀ i, c i = 0 → β i = α i := by
  rw [coeff_prod_X_sub_C_pow] at h
  split_ifs at h with hle
  · refine ⟨hle, fun i hi ↦ ?_⟩
    have := (Finset.prod_ne_zero_iff.mp h) i (Finset.mem_univ i)
    rw [hi, neg_zero] at this
    have h0 : α i - β i = 0 := by
      by_contra h0
      exact this (by rw [zero_pow h0, mul_zero])
    have := hle i
    omega
  · exact absurd rfl h

theorem coeff_prod_X_sub_C_pow_self (c : ι → ℚ) (α : ι →₀ ℕ) :
    (∏ i, (X i - C (c i)) ^ α i : MvPolynomial ι ℚ).coeff α = 1 := by
  rw [coeff_prod_X_sub_C_pow]
  simp

theorem shiftPoly_eq_sum (e : ι → ℕ) (P : MvPolynomial ι ℚ) :
    shiftPoly e P = ∑ α ∈ P.support, C (P.coeff α) * ∏ i, (X i - C (e i : ℚ)) ^ α i := by
  conv_lhs => rw [P.as_sum]
  rw [shiftPoly, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, algebraMap_eq]

/-- **The monomials of `P(T) - P(T - e)`** lie strictly below monomials of `P`, and agree with
them outside the support of `e`. -/
theorem exists_of_coeff_sub_shiftPoly_ne_zero {ι : Type*} [Finite ι] (e : ι → ℕ)
    (P : MvPolynomial ι ℚ) {β : ι →₀ ℕ}
    (h : (P - shiftPoly e P).coeff β ≠ 0) :
    ∃ α : ι →₀ ℕ, P.coeff α ≠ 0 ∧ β ≤ α ∧ β ≠ α ∧ ∀ i, e i = 0 → β i = α i := by
  classical
  have := Fintype.ofFinite ι
  have hsum : P - shiftPoly e P = ∑ α ∈ P.support,
      C (P.coeff α) * (monomial α 1 - ∏ i, (X i - C (e i : ℚ)) ^ α i) := by
    rw [shiftPoly_eq_sum]
    simp only [mul_sub, C_mul_monomial, mul_one, Finset.sum_sub_distrib]
    rw [← P.as_sum]
  rw [hsum, coeff_sum] at h
  obtain ⟨α, hα, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [coeff_C_mul, coeff_sub, coeff_monomial] at hne
  have hαP := mem_support_iff.mp hα
  by_cases hβα : β = α
  · subst hβα
    simp only [↓reduceIte, coeff_prod_X_sub_C_pow_self, sub_self, mul_zero] at hne
    exact absurd rfl hne
  simp only [Ne.symm hβα, ↓reduceIte, zero_sub] at hne
  have h2 : (∏ i, (X i - C (e i : ℚ)) ^ α i : MvPolynomial ι ℚ).coeff β ≠ 0 := fun h0 ↦
    hne (by rw [h0, neg_zero, mul_zero])
  obtain ⟨hle, heq⟩ := le_of_coeff_prod_X_sub_C_pow_ne_zero h2
  exact ⟨α, hαP, hle, hβα, fun i hi ↦ heq i (by exact_mod_cast hi)⟩

end Shift

section Count

variable {ι κ : Type*}

/-- `r_J(d)`: the number of forms whose multidegree `d l` is supported in the blocks `J`. -/
noncomputable def numForms (d : κ → ι → ℕ) (J : Set ι) : ℕ :=
  Nat.card {l : κ // ∀ i, d l i ≠ 0 → i ∈ J}

theorem numForms_comp_equiv {κ' : Type*} (f : κ' ≃ κ) (d : κ → ι → ℕ) (J : Set ι) :
    numForms (d ∘ f) J = numForms d J :=
  Nat.card_congr (f.subtypeEquiv fun _ ↦ Iff.rfl)

theorem numForms_of_isEmpty [IsEmpty κ] (d : κ → ι → ℕ) (J : Set ι) : numForms d J = 0 :=
  Nat.card_eq_zero.mpr (Or.inl ⟨fun x ↦ isEmptyElim x.1⟩)

theorem numForms_option [Finite κ] (d : Option κ → ι → ℕ) (J : Set ι) :
    numForms d J = numForms (fun l ↦ d (some l)) J + Set.indicator
      {_u : Unit | ∀ i, d none i ≠ 0 → i ∈ J} 1 () := by
  classical
  have := Fintype.ofFinite κ
  rw [numForms, numForms, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter,
    Fintype.sum_option, add_comm, Set.indicator_apply]
  rfl

theorem numForms_option_of_subset [Finite κ] (d : Option κ → ι → ℕ) {J : Set ι}
    (h : ∀ i, d none i ≠ 0 → i ∈ J) :
    numForms d J = numForms (fun l ↦ d (some l)) J + 1 := by
  rw [numForms_option, Set.indicator_of_mem (by exact h)]
  rfl

theorem numForms_option_of_not_subset [Finite κ] (d : Option κ → ι → ℕ) {J : Set ι}
    (h : ¬∀ i, d none i ≠ 0 → i ∈ J) :
    numForms d J = numForms (fun l ↦ d (some l)) J := by
  rw [numForms_option, Set.indicator_of_notMem (by exact h), add_zero]

theorem numForms_mono [Finite κ] (d : κ → ι → ℕ) {J J₁ : Set ι} (h : J ⊆ J₁) :
    numForms d J ≤ numForms d J₁ :=
  Nat.card_le_card_of_injective (fun x ↦ ⟨x.1, fun i hi ↦ h (x.2 i hi)⟩)
    fun _ _ hxy ↦ Subtype.ext (by simpa using congrArg Subtype.val hxy)

/-- `J ↦ r_J(d)` is supermodular. -/
theorem numForms_add_numForms_le [Finite κ] (d : κ → ι → ℕ) (J J' : Set ι) :
    numForms d J + numForms d J' ≤ numForms d (J ∪ J') + numForms d (J ∩ J') := by
  classical
  have := Fintype.ofFinite κ
  set S : Set ι → Finset κ := fun J ↦ Finset.univ.filter fun l ↦ ∀ i, d l i ≠ 0 → i ∈ J
  have hS : ∀ J, numForms d J = (S J).card := fun J ↦ by
    rw [numForms, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hinter : S (J ∩ J') = S J ∩ S J' := by
    ext l
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
      Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨fun i hi ↦ (h i hi).1, fun i hi ↦ (h i hi).2⟩,
      fun h i hi ↦ ⟨h.1 i hi, h.2 i hi⟩⟩
  have hunion : S J ∪ S J' ⊆ S (J ∪ J') := by
    intro l
    simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_union]
    rintro (h | h) i hi
    exacts [Or.inl (h i hi), Or.inr (h i hi)]
  rw [hS, hS, hS, hS, hinter, ← Finset.card_union_add_card_inter]
  exact Nat.add_le_add_right (Finset.card_le_card hunion) _

end Count

section Positivity

variable {σ ι K : Type*} [Finite σ] [Finite ι] [DecidableEq ι] {b : σ → ι} [Field K]

/-- **`Δ_e H_I` keeps the top monomials with a variable in `supp e`**: if `T^α` is a monomial of
top degree of `H_I` with `α_i > 0` and `e_i > 0`, then `T^{α - ε_i}` is a monomial of
`H_I(T) - H_I(T - e)`; all contributions to its coefficient are nonnegative. -/
theorem coeff_hilbertPoly_sub_shiftPoly_ne_zero (hb : Function.Surjective b)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsWeightedHomogeneous (multiWeight b))
    {α : ι →₀ ℕ} (hα : (hilbertPoly b I).coeff α ≠ 0)
    (hdeg : α.degree = (hilbertPoly b I).totalDegree) {e : ι → ℕ} {i : ι} (hei : e i ≠ 0)
    (hαi : α i ≠ 0) :
    (hilbertPoly b I - shiftPoly e (hilbertPoly b I)).coeff (α - Finsupp.single i 1) ≠ 0 := by
  have := Fintype.ofFinite ι
  set H := hilbertPoly b I
  set β := α - Finsupp.single i 1
  have hle : Finsupp.single i 1 ≤ α := fun j ↦ by
    rw [Finsupp.single_apply]
    split_ifs with h
    · subst h
      omega
    · exact Nat.zero_le _
  have hβα : β + Finsupp.single i 1 = α := tsub_add_cancel_of_le hle
  have hβdeg : β.degree + 1 = α.degree := by
    rw [← hβα, map_add, Finsupp.degree_single]
  have hβ : H.totalDegree - 1 ≤ β.degree := by omega
  rw [coeff_sub_shiftPoly e H hβ]
  refine ne_of_gt (Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩)
  · have hj : H.totalDegree ≤ (β + Finsupp.single j 1).degree := by
      rw [map_add, Finsupp.degree_single]
      omega
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (coeff_hilbertPoly_nonneg hb hI hj)
      (by positivity))
  · rw [hβα]
    have hpos : 0 < H.coeff α :=
      lt_of_le_of_ne (coeff_hilbertPoly_nonneg hb hI hdeg.ge) (Ne.symm hα)
    exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hei)) (mul_pos hpos (by positivity))

end Positivity

section Helpers

variable {σ ι K : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι} [Field K]

omit [Fintype σ] [Fintype ι] [DecidableEq ι] in
theorem sum_tsub_single_add {ι : Type*} [DecidableEq ι] (α : ι →₀ ℕ) {i : ι} (hi : α i ≠ 0)
    (J : Finset ι) :
    ∑ j ∈ J, (α - Finsupp.single i 1 : ι →₀ ℕ) j + (if i ∈ J then 1 else 0) =
      ∑ j ∈ J, α j := by
  have hle : Finsupp.single i 1 ≤ α := fun j ↦ by
    rw [Finsupp.single_apply]
    split_ifs with h
    · subst h
      omega
    · exact Nat.zero_le _
  conv_rhs => rw [← tsub_add_cancel_of_le hle]
  simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
    Finset.sum_ite_eq]

/-- A multihomogeneous prime with `H_𝔭 ≠ 0` does not contain the irrelevant ideal. -/
theorem not_le_of_hilbertPoly_ne_zero (hb : Function.Surjective b)
    {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime] (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b))
    (hne : hilbertPoly b 𝔭 ≠ 0) : ¬irrelevantIdeal K b ≤ 𝔭 := by
  choose t ht hX using exists_X_notMem_of_hilbertPoly_ne_zero hb h𝔭 hne
  intro hle
  have hmem := hle (monomial_mem_irrelevantIdeal (S := K)
    (mem_blockMonomials.mpr (weight_sum_single_one ht)))
  have hprod : (monomial (∑ i, Finsupp.single (t i) 1) 1 : MvPolynomial σ K) =
      ∏ i, X (t i) := by
    simpa using monomial_sum_single_eq_prod (S := K) t fun _ ↦ 1
  rw [hprod] at hmem
  obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
  exact hX i hi

/-- `𝔈_d(𝔭) = 0` for no forms at all, when `𝔪 ⊄ 𝔭`. -/
theorem elimIdeal_eq_bot_of_isEmpty {κ : Type*} [IsEmpty κ] (d : κ → ι → ℕ)
    {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime] (hm : ¬irrelevantIdeal K b ≤ 𝔭) :
    elimIdeal K b d 𝔭 = ⊥ := by
  rw [eq_bot_iff]
  intro c hc
  rw [Ideal.mem_bot]
  by_contra hc0
  have hC : c = C (c.coeff 0) := eq_C_of_isEmpty c
  have h0 : c.coeff 0 ≠ 0 := fun h ↦ hc0 (by rw [hC, h, map_zero])
  have hc' : (C c : MvPolynomial σ (MvPolynomial (GenericVar b d) K)) ∈ charIdeal K b d 𝔭 := hc
  have htop : charIdeal K b d 𝔭 = ⊤ := Ideal.eq_top_of_isUnit_mem _ hc'
    (by rw [hC]; exact ((isUnit_iff_ne_zero.mpr h0).map C).map C)
  have := comap_map_C_charIdeal (d := d) hm
  rw [htop, Ideal.comap_top] at this
  exact Ideal.IsPrime.ne_top inferInstance this.symm

/-- If `𝔈_d(𝔭) ≠ 0`, the extension of `𝔄_d(𝔭)` to `L[X]` is the whole ring. -/
theorem map_charIdeal_eq_top {κ : Type*} {d : κ → ι → ℕ} {𝔭 : Ideal (MvPolynomial σ K)}
    (h : elimIdeal K b d 𝔭 ≠ ⊥) :
    (charIdeal K b d 𝔭).map (map (algebraMap (MvPolynomial (GenericVar b d) K)
      (FractionRing (MvPolynomial (GenericVar b d) K)))) = ⊤ := by
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ (show C c ∈ charIdeal K b d 𝔭
    from hc)) ?_
  rw [map_C]
  exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _
    (IsFractionRing.injective _ (FractionRing (MvPolynomial (GenericVar b d) K)))).mpr hc0)).map C

omit [Fintype σ] [Fintype ι] in
theorem hilbertPoly_top' [Finite σ] [Finite ι] (hb : Function.Surjective b) :
    hilbertPoly b (⊤ : Ideal (MvPolynomial σ K)) = 0 := by
  classical
  refine hilbertPoly_eq_of_forall_le hb (isWeightedHomogeneous_top _) (d₀ := 0) fun d _ ↦ ?_
  rw [hilbertFunction, Submodule.restrictScalars_top, top_inf_eq, Nat.sub_self]
  simp

end Helpers

section Criterion

universe u

variable {σ ι : Type u} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι}

/-- **Rémond's Thm 2.13 (1), direct sense**: if `𝔈_d(𝔭) = 0`, then for every set `J` of blocks
`e_J(𝔭) ≥ r_J(d)`, where `r_J(d)` counts the forms supported in `J`; in terms of ranks,
`r_J(d) + |J| ≤ blockRank 𝔭 b J`. By induction on the number of forms, through the generic
hypersurface section `𝔮 = 𝔄_{(d₀)}(𝔭) L[X]` (Lemma 2.12): `𝔈_{d'}(𝔮) = 0`, and the partial
degrees of `H_𝔮 = Δ_{d₀} H_𝔭` drop by one exactly in the `J ⊇ supp d₀`. -/
theorem numForms_add_card_le_blockRank (hb : Function.Surjective b) (κ : Type u) [Finite κ] :
    ∀ (K : Type u) [Field K] (𝔭 : Ideal (MvPolynomial σ K)) [𝔭.IsPrime],
      𝔭.IsWeightedHomogeneous (multiWeight b) → ∀ d : κ → ι → ℕ, elimIdeal K b d 𝔭 = ⊥ →
        ∀ J : Finset ι, numForms d J + #J ≤ blockRank 𝔭 b J := by
  have := Fintype.ofFinite κ
  refine Fintype.induction_empty_option (P := fun κ _ ↦ ∀ (K : Type u) [Field K]
    (𝔭 : Ideal (MvPolynomial σ K)) [𝔭.IsPrime], 𝔭.IsWeightedHomogeneous (multiWeight b) →
      ∀ d : κ → ι → ℕ, elimIdeal K b d 𝔭 = ⊥ →
        ∀ J : Finset ι, numForms d J + #J ≤ blockRank 𝔭 b J) ?_ ?_ ?_ κ
  · intro α β _ e IH K _ 𝔭 _ h𝔭 d hd J
    have := IH K 𝔭 h𝔭 (d ∘ e) ((elimIdeal_comp_eq_bot_iff e d 𝔭).mpr hd) J
    rwa [numForms_comp_equiv] at this
  · intro K _ 𝔭 _ h𝔭 d hd J
    rw [numForms_of_isEmpty, zero_add]
    exact card_le_blockRank hb h𝔭
      (hilbertPoly_ne_zero_of_not_le hb h𝔭 (not_le_of_elimIdeal_eq_bot hd)) J
  · intro α _ IH K _ 𝔭 _ h𝔭 d hd J
    set e := d none
    have h1 : elimIdeal K b (fun _ : Unit ↦ e) 𝔭 = ⊥ := elimIdeal_none_eq_bot d hd
    have hm := not_le_of_elimIdeal_eq_bot h1
    set L := FractionRing (GenericRing K b e)
    set q := (charIdeal K b (fun _ : Unit ↦ e) 𝔭).map (map (algebraMap (GenericRing K b e) L))
    have : q.IsPrime := isPrime_map_charIdeal h1
    have hqh : q.IsWeightedHomogeneous (multiWeight b) := isWeightedHomogeneous_map_charIdeal h𝔭
    have hqd : elimIdeal L b (fun l : α ↦ d (some l)) q = ⊥ := by
      rw [elimIdeal_map_charIdeal, hd, Ideal.map_bot, Ideal.map_bot]
    have IHq := IH L q hqh _ hqd J
    have hqne : hilbertPoly b q ≠ 0 :=
      hilbertPoly_ne_zero_of_not_le hb hqh (not_le_of_elimIdeal_eq_bot hqd)
    obtain ⟨β, hβ, -, hβJ, -⟩ :=
      exists_coeff_hilbertPoly_ne_zero_blockRank hb hqh hqne (subset_refl J)
    rw [hilbertPoly_map_charIdeal hb h𝔭 hm e] at hβ
    obtain ⟨γ, hγ, hβγ, hne, hagree⟩ := exists_of_coeff_sub_shiftPoly_ne_zero e _ hβ
    have hγJ := sum_add_card_le_blockRank hb h𝔭 hγ J
    have hsum : ∑ i ∈ J, β i ≤ ∑ i ∈ J, γ i := Finset.sum_le_sum fun i _ ↦ hβγ i
    by_cases hS : ∀ i, e i ≠ 0 → i ∈ (J : Set ι)
    · rw [numForms_option_of_subset d hS]
      have hlt : ∑ i ∈ J, β i < ∑ i ∈ J, γ i := by
        obtain ⟨i, hi⟩ : ∃ i, β i ≠ γ i := by
          by_contra h
          push Not at h
          exact hne (Finsupp.ext h)
        have hei : e i ≠ 0 := fun h0 ↦ hi (hagree i h0)
        exact Finset.sum_lt_sum (fun j _ ↦ hβγ j) ⟨i, hS i hei, lt_of_le_of_ne (hβγ i) hi⟩
      omega
    · rw [numForms_option_of_not_subset d hS]
      omega

/-- **Rémond's Thm 2.13 (1), converse**: if `𝔪 ⊄ 𝔭` and `e_J(𝔭) ≥ r_J(d)` for every set `J` of
blocks, then `𝔈_d(𝔭) = 0`. By induction on the number of forms through Lemma 2.12; the case
`supp d₀ ⊄ J` with `e_{J ∪ supp d₀}(𝔭) = e_J(𝔭)` uses the transfer of ranks along
`𝔮 ∩ K[X] = 𝔭` (`MvPolynomial.blockRank_add_blockRank_le`). -/
theorem elimIdeal_eq_bot_of_numForms_add_card_le (hb : Function.Surjective b) (κ : Type u)
    [Finite κ] : ∀ (K : Type u) [Field K] (𝔭 : Ideal (MvPolynomial σ K)) [𝔭.IsPrime],
      𝔭.IsWeightedHomogeneous (multiWeight b) → ¬irrelevantIdeal K b ≤ 𝔭 →
        ∀ d : κ → ι → ℕ, (∀ J : Finset ι, numForms d J + #J ≤ blockRank 𝔭 b J) →
          elimIdeal K b d 𝔭 = ⊥ := by
  have := Fintype.ofFinite κ
  refine Fintype.induction_empty_option (P := fun κ _ ↦ ∀ (K : Type u) [Field K]
    (𝔭 : Ideal (MvPolynomial σ K)) [𝔭.IsPrime], 𝔭.IsWeightedHomogeneous (multiWeight b) →
      ¬irrelevantIdeal K b ≤ 𝔭 → ∀ d : κ → ι → ℕ,
        (∀ J : Finset ι, numForms d J + #J ≤ blockRank 𝔭 b J) → elimIdeal K b d 𝔭 = ⊥)
    ?_ ?_ ?_ κ
  · intro α β _ e IH K _ 𝔭 _ h𝔭 hm d hd
    refine (elimIdeal_comp_eq_bot_iff e d 𝔭).mp (IH K 𝔭 h𝔭 hm (d ∘ e) fun J ↦ ?_)
    rw [numForms_comp_equiv]
    exact hd J
  · intro K _ 𝔭 _ h𝔭 hm d _
    exact elimIdeal_eq_bot_of_isEmpty d hm
  · intro α _ IH K _ 𝔭 _ h𝔭 hm d hd
    set e := d none
    set S : Finset ι := Finset.univ.filter fun i ↦ e i ≠ 0
    have hS : ∀ i, e i ≠ 0 → i ∈ (S : Set ι) := fun i hi ↦ by simp [S, hi]
    have hH𝔭 := hilbertPoly_ne_zero_of_not_le hb h𝔭 hm
    -- A top monomial of `H_𝔭` with a variable in `supp e`, for each `J ⊇ supp e`.
    have hpos : ∀ J : Finset ι, S ⊆ J → ∃ α' : ι →₀ ℕ, (hilbertPoly b 𝔭).coeff α' ≠ 0 ∧
        α'.degree = (hilbertPoly b 𝔭).totalDegree ∧ ∑ i ∈ J, α' i + #J = blockRank 𝔭 b J ∧
          ∃ i ∈ S, α' i ≠ 0 := by
      intro J hSJ
      obtain ⟨α', hα', hdeg, hS', hJ'⟩ :=
        exists_coeff_hilbertPoly_ne_zero_blockRank hb h𝔭 hH𝔭 hSJ
      refine ⟨α', hα', hdeg, hJ', ?_⟩
      have h1 := hd S
      rw [numForms_option_of_subset d hS] at h1
      have h2 : ∑ i ∈ S, α' i ≠ 0 := by omega
      obtain ⟨i, hi, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      exact ⟨i, hi, hi0⟩
    have hei : ∀ i ∈ S, e i ≠ 0 := fun i hi ↦ (Finset.mem_filter.mp hi).2
    -- Step 1: `𝔈_{(e)}(𝔭) = 0`.
    have h1 : elimIdeal K b (fun _ : Unit ↦ e) 𝔭 = ⊥ := by
      by_contra hne
      have htop := map_charIdeal_eq_top hne
      have hH := hilbertPoly_map_charIdeal hb h𝔭 hm e
      rw [htop, hilbertPoly_top' hb] at hH
      obtain ⟨α', hα', hdeg, -, i, hi, hi0⟩ := hpos S subset_rfl
      exact coeff_hilbertPoly_sub_shiftPoly_ne_zero hb h𝔭 hα' hdeg (hei i hi) hi0
        (by simp [← hH])
    set L := FractionRing (GenericRing K b e)
    set q := (charIdeal K b (fun _ : Unit ↦ e) 𝔭).map (map (algebraMap (GenericRing K b e) L))
    have : q.IsPrime := isPrime_map_charIdeal h1
    have hqh : q.IsWeightedHomogeneous (multiWeight b) := isWeightedHomogeneous_map_charIdeal h𝔭
    have hHq : hilbertPoly b q = hilbertPoly b 𝔭 - shiftPoly e (hilbertPoly b 𝔭) :=
      hilbertPoly_map_charIdeal hb h𝔭 hm e
    have hcomap : q.comap (map (algebraMap K L)) = 𝔭 := comap_map_charIdeal h1
    -- The first case: `supp e ⊆ J`.
    have hcase1 : ∀ J : Finset ι, S ⊆ J → blockRank 𝔭 b J ≤ blockRank q b J + 1 := by
      intro J hSJ
      obtain ⟨α', hα', hdeg, hJ', i, hi, hi0⟩ := hpos J hSJ
      have hβ := coeff_hilbertPoly_sub_shiftPoly_ne_zero hb h𝔭 hα' hdeg (hei i hi) hi0
      rw [← hHq] at hβ
      have h2 := sum_add_card_le_blockRank hb hqh hβ J
      have h3 := sum_tsub_single_add α' hi0 J
      simp only [hSJ hi, ↓reduceIte] at h3
      omega
    have hqne : hilbertPoly b q ≠ 0 := by
      obtain ⟨α', hα', hdeg, -, i, hi, hi0⟩ := hpos S subset_rfl
      intro h0
      have hβ := coeff_hilbertPoly_sub_shiftPoly_ne_zero hb h𝔭 hα' hdeg (hei i hi) hi0
      rw [← hHq, h0] at hβ
      exact hβ (by simp)
    have hqm : ¬irrelevantIdeal L b ≤ q := not_le_of_hilbertPoly_ne_zero hb hqh hqne
    -- Step 2: the conditions for `𝔮` and `d'`.
    have hqd : ∀ J : Finset ι, numForms (fun l : α ↦ d (some l)) J + #J ≤ blockRank q b J := by
      intro J
      by_cases hSJ : S ⊆ J
      · have h1 := hd J
        rw [numForms_option_of_subset d fun i hi ↦ hSJ (hS i hi)] at h1
        have := hcase1 J hSJ
        omega
      · have hnot : ¬∀ i, e i ≠ 0 → i ∈ (J : Set ι) := fun h ↦ hSJ fun i hi ↦
          h i (hei i hi)
        rw [← numForms_option_of_not_subset d hnot]
        obtain ⟨J₁, hJ₁⟩ : ∃ J₁, J₁ = J ∪ S := ⟨_, rfl⟩
        have hJJ₁ : J ⊆ J₁ := hJ₁ ▸ Finset.subset_union_left
        have hSJ₁ : S ⊆ J₁ := hJ₁ ▸ Finset.subset_union_right
        obtain ⟨α', hα', hdeg, hJ', hJ₁'⟩ :=
          exists_coeff_hilbertPoly_ne_zero_blockRank hb h𝔭 hH𝔭 hJJ₁
        by_cases hex : ∃ i ∈ S, i ∉ J ∧ α' i ≠ 0
        · obtain ⟨i, hi, hiJ, hi0⟩ := hex
          have hβ := coeff_hilbertPoly_sub_shiftPoly_ne_zero hb h𝔭 hα' hdeg (hei i hi) hi0
          rw [← hHq] at hβ
          have h2 := sum_add_card_le_blockRank hb hqh hβ J
          have h3 := sum_tsub_single_add α' hi0 J
          simp only [hiJ, ↓reduceIte, add_zero] at h3
          have := hd J
          omega
        · push Not at hex
          have hsum : ∑ i ∈ J₁, α' i = ∑ i ∈ J, α' i := by
            refine (Finset.sum_subset hJJ₁ fun i hi hiJ ↦ ?_).symm
            have hiS : i ∈ S := by
              rcases Finset.mem_union.mp (hJ₁ ▸ hi) with h | h
              · exact absurd h hiJ
              · exact h
            exact hex i hiS hiJ
          have htr := blockRank_add_blockRank_le (algebraMap K L) hcomap b
            (Finset.coe_subset.mpr hJJ₁)
          have hc1 := hcase1 J₁ hSJ₁
          have hdJ₁ := hd J₁
          rw [numForms_option_of_subset d fun i hi ↦ hSJ₁ (hS i hi)] at hdJ₁
          have hmono := numForms_mono (fun l : α ↦ d (some l))
            (Finset.coe_subset.mpr hJJ₁)
          have hcard := Finset.card_le_card hJJ₁
          rw [numForms_option_of_not_subset d hnot]
          omega
    have hqd' := IH L q hqh hqm _ hqd
    rw [elimIdeal_map_charIdeal] at hqd'
    have hinj : Function.Injective (map (algebraMap (GenericRing K b e) L) :
        MvPolynomial (GenericVar b fun l : α ↦ d (some l)) (GenericRing K b e) →+* _) :=
      map_injective _ (IsFractionRing.injective _ _)
    rw [Ideal.map_eq_bot_iff_of_injective hinj,
      Ideal.map_eq_bot_iff_of_injective (f := (splitEquiv b K d).toRingHom)
        (splitEquiv b K d).injective] at hqd'
    exact hqd'

/-- **Rémond's Theorem 2.13 (1)** (LNM 1752, Ch. 5): for a multihomogeneous prime `𝔭` over any
field, `𝔈_d(𝔭) = 0` if and only if `𝔪 ⊄ 𝔭` and `e_J(𝔭) ≥ r_J(d)` for every set of blocks `J`,
i.e. `ht 𝔭_J ≤ n_J - r_J(d)`. Here `e_J(𝔭) = blockRank 𝔭 b J - |J|` and `r_J(d)` is the number of
forms whose multidegree is supported in `J`. -/
theorem elimIdeal_eq_bot_iff (hb : Function.Surjective b) {κ : Type u} [Finite κ] {K : Type u}
    [Field K] {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime]
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b)) (d : κ → ι → ℕ) :
    elimIdeal K b d 𝔭 = ⊥ ↔ ¬irrelevantIdeal K b ≤ 𝔭 ∧
      ∀ J : Finset ι, numForms d J + #J ≤ blockRank 𝔭 b J :=
  ⟨fun h ↦ ⟨not_le_of_elimIdeal_eq_bot h, numForms_add_card_le_blockRank hb κ K 𝔭 h𝔭 d h⟩,
    fun ⟨hm, h⟩ ↦ elimIdeal_eq_bot_of_numForms_add_card_le hb κ K 𝔭 h𝔭 hm d h⟩

end Criterion

end MvPolynomial

end

end IntervalSource81

-- Upstream file STForMathlib/RingTheory/Polynomial/PrimeOverZero.lean
section IntervalSource82
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.



/-!
# Ideals of `R[X]` lying over zero

Let `R` be a unique factorization domain and `𝔓` an ideal of `R[X]` with `𝔓 ∩ R = 0`. Then
`𝔓` is generated by any prime element `x ∈ 𝔓` (`Ideal.eq_span_singleton_of_comap_C_eq_bot`).
Indeed `x` is primitive, hence irreducible over the fraction field `K` by Gauss's lemma. For
`g ∈ 𝔓` not divisible by `x` in `K[X]`, a Bézout relation `a x + b g = 1` in `K[X]`, with the
denominators cleared, puts a nonzero constant in `𝔓`. So `x ∣ g` in `K[X]`, hence in `R[X]`.

This is the last step of G. Rémond's proof of the principality of eliminant ideals
(*Élimination multihomogène*, Chapter 5 of Nesterenko–Philippon (eds.), *Introduction to
algebraic independence theory*, LNM 1752 (2001), Theorem 2.13 (2)).
-/



open Polynomial

namespace Ideal

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

/-- **An ideal of `R[X]` lying over zero is generated by any prime element in it**, for a
unique factorization domain `R`. -/
theorem eq_span_singleton_of_comap_C_eq_bot {P : Ideal R[X]}
    (hP : P.comap (C : R →+* R[X]) = ⊥) {x : R[X]} (hx : x ∈ P) (hxp : Prime x) :
    P = Ideal.span {x} := by
  classical
  set K := FractionRing R
  have hC : ∀ r : R, C r ∈ P → r = 0 := fun r hr ↦ by
    have : r ∈ P.comap (C : R →+* R[X]) := hr
    rwa [hP, Ideal.mem_bot] at this
  have hprim : x.IsPrimitive := by
    intro r ⟨y, hy⟩
    rcases hxp.dvd_or_dvd (show x ∣ C r * y from hy ▸ dvd_rfl) with h | h
    · have hr := hC r (P.mem_of_dvd h hx)
      rw [hr, map_zero, zero_mul] at hy
      exact absurd hy hxp.ne_zero
    · obtain ⟨t, rfl⟩ := h
      have : C r * t = 1 := by
        have h1 : x * 1 = x * (C r * t) := by rw [mul_one]; nth_rw 1 [hy]; ring
        exact (mul_left_cancel₀ hxp.ne_zero h1).symm
      exact isUnit_C.mp (IsUnit.of_mul_eq_one _ this)
  have hirr : Irreducible (x.map (algebraMap R K)) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map).mp hxp.irreducible
  refine le_antisymm (fun g hg ↦ ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))
  rw [Ideal.mem_span_singleton]
  refine hprim.dvd_of_fraction_map_dvd_fraction_map (K := K) (by_contra fun hdvd ↦ ?_)
  obtain ⟨a, b, hab⟩ := (hirr.coprime_iff_not_dvd).mpr hdvd
  obtain ⟨s₁, hs₁, ha⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) a
  obtain ⟨s₂, hs₂, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) b
  set a' := IsLocalization.integerNormalization (nonZeroDivisors R) a
  set b' := IsLocalization.integerNormalization (nonZeroDivisors R) b
  have hmap : (C s₂ * a' * x + C s₁ * b' * g).map (algebraMap R K) =
      (C (s₁ * s₂)).map (algebraMap R K) := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha, hb]
    have h1 : C (algebraMap R K s₂) * (s₁ • a) * x.map (algebraMap R K) +
        C (algebraMap R K s₁) * (s₂ • b) * g.map (algebraMap R K) =
        C (algebraMap R K (s₁ * s₂)) * (a * x.map (algebraMap R K) +
          b * g.map (algebraMap R K)) := by
      simp only [Algebra.smul_def, Polynomial.algebraMap_apply, map_mul]
      ring
    rw [h1, hab, mul_one]
  have heq := map_injective _ (IsFractionRing.injective R K) hmap
  have hmem : C (s₁ * s₂) ∈ P := by
    rw [← heq]
    exact P.add_mem (P.mul_mem_left _ hx) (P.mul_mem_left _ hg)
  exact mul_ne_zero (nonZeroDivisors.ne_zero hs₁) (nonZeroDivisors.ne_zero hs₂) (hC _ hmem)

end Ideal

end

end IntervalSource82

-- Upstream file STForMathlib/RingTheory/MvPolynomial/Principality.lean
section IntervalSource83
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# Principality of eliminant ideals

Rémond's principality theorem for eliminant ideals of primes (G. Rémond, *Élimination
multihomogène*, Chapter 5 of Nesterenko–Philippon (eds.), *Introduction to algebraic independence
theory*, LNM 1752 (2001), Theorem 2.13 (2)): if `e_J(𝔭) ≥ r_J(d) - 1` for every set `J` of
blocks, in terms of ranks `r_J(d) + |J| ≤ blockRank 𝔭 b J + 1`, then `𝔈_d(𝔭)` is principal
(`isPrincipal_elimIdeal`).

## Main results

* `ker_substMod`: `𝔈_d(𝔭)` is the kernel of Rémond's substitution taken modulo `𝔭`,
  `u^{(l)}_m ↦ ∑_{m'} (s_{m,m'} - s_{m',m}) x^{m'}` (Lemma 2.3).
* `eq_zero_of_rename_mem_elimIdeal`: if `𝔈_{d'}(𝔭) = 0` for the forms other than the first and
  `x^{m₀} ∉ 𝔭`, then `𝔈_d(𝔭)` contains no nonzero polynomial free of `Z = u^{(0)}_{m₀}`. The
  specialization `s^{(0)}_{m, m₀} ↦ Y_m` turns the substitution into `u^{(0)}_m ↦ x^{m₀} Y_m`,
  injective on the other variables.
* `isPrincipal_of_rename_mem_eq_zero`: a prime of `K[W]` meeting `K[W ∖ Z]` only in `0` is
  principal, by Gauss's lemma in `K[W ∖ Z][Z]`.
* `isPrincipal_elimIdeal`: Thm 2.13 (2). The sets `J` with `e_J(𝔭) = r_J(d) - 1` are stable
  under intersection (`J ↦ blockRank` is submodular, `J ↦ r_J(d)` supermodular). A form
  supported in the smallest one is dropped: the remaining forms satisfy the criterion of
  Thm 2.13 (1) (`elimIdeal_eq_bot_iff`), and the previous two results apply.

Unlike Rémond, the field `K` need not be infinite.
-/



open Finset

namespace MvPolynomial

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι}
variable {K : Type*} [Field K] {κ : Type*}

section Generic

variable {B D : Type*} [CommRing D]

/-- Scaling the variables, `X_m ↦ c X_m`. -/
noncomputable def scaleX (c : D) : MvPolynomial B D →+* MvPolynomial B D :=
  eval₂Hom C fun m ↦ C c * X m

omit [Fintype σ] [Fintype ι] [DecidableEq ι] in
theorem coeff_scaleX (c : D) (p : MvPolynomial B D) (k : B →₀ ℕ) :
    (scaleX c p).coeff k = c ^ k.degree * p.coeff k := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial k' a =>
    have : scaleX c (monomial k' a) = monomial k' (c ^ k'.degree * a) := by
      rw [scaleX, eval₂Hom_monomial, Finsupp.prod]
      simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
      rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, ← mul_assoc, ← map_mul,
        mul_comm a, ← Finsupp.prod, ← monomial_eq]
    rw [this, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [hp, hq, mul_add]

omit [Fintype σ] [Fintype ι] [DecidableEq ι] in
theorem scaleX_injective [IsDomain D] {c : D} (hc : c ≠ 0) :
    Function.Injective (scaleX (B := B) c) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext k
  have := coeff_scaleX c p k
  rw [hp] at this
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ hc)

omit [Fintype σ] [Fintype ι] [DecidableEq ι] in
theorem sumRingEquiv_symm_C {R S₁ S₂ : Type*} [CommRing R] (p : MvPolynomial S₂ R) :
    (sumRingEquiv R S₁ S₂).symm (C p) = rename Sum.inr p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [sumRingEquiv_symm_C_C, rename_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p n hp => rw [map_mul, map_mul, hp, sumRingEquiv_symm_C_X, map_mul, rename_X]

end Generic

section SubstMod

variable (b) (d : κ → ι → ℕ) (𝔭 : Ideal (MvPolynomial σ K))

/-- Rémond's substitution modulo `𝔭`: `u^{(l)}_m ↦ ∑_{m'} (s_{m,m'} - s_{m',m}) x^{m'}` with
`x = X mod 𝔭`, a map `K[d] → (K[X]/𝔭)[s]`. -/
noncomputable def substMod :
    MvPolynomial (GenericVar b d) K →+* MvPolynomial (PairVar b d) (MvPolynomial σ K ⧸ 𝔭) :=
  eval₂Hom (C.comp (algebraMap K _)) fun v ↦ ∑ m' : blockMonomials b (d v.1),
    C (Ideal.Quotient.mk 𝔭 (monomial (m' : σ →₀ ℕ) 1)) * (X ⟨v.1, v.2, m'⟩ - X ⟨v.1, m', v.2⟩)

theorem substMod_eq :
    substMod b d 𝔭 = (map (Ideal.Quotient.mk 𝔭)).comp
      ((commAlgEquiv K (PairVar b d) σ).symm.toRingEquiv.toRingHom.comp (substCoeff K b d)) := by
  have key : ∀ (m : σ →₀ ℕ) (w : PairVar b d), (commAlgEquiv K (PairVar b d) σ).symm
      (monomial m (X w)) = C (monomial m 1) * X w := by
    intro m w
    rw [AlgEquiv.symm_apply_eq, map_mul, commAlgEquiv_C, commAlgEquiv_X, map_monomial, map_one,
      mul_comm, C_mul_monomial, mul_one]
  have key0 : ∀ a : K, (commAlgEquiv K (PairVar b d) σ).symm (C (C a)) = C (C a) := by
    intro a
    rw [AlgEquiv.symm_apply_eq, commAlgEquiv_C, map_C]
  refine ringHom_ext (fun a ↦ ?_) fun v ↦ ?_
  · simp [substMod, substCoeff, key0]
    rfl
  · simp only [substMod, substCoeff, eval₂Hom_X', RingHom.coe_comp, Function.comp_apply,
      map_sum, map_sub]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    change _ = map (Ideal.Quotient.mk 𝔭) ((commAlgEquiv K (PairVar b d) σ).symm _) -
      map (Ideal.Quotient.mk 𝔭) ((commAlgEquiv K (PairVar b d) σ).symm _)
    rw [key, key]
    simp only [map_mul, map_C, map_X]
    ring

/-- **The eliminant ideal is the kernel of Rémond's substitution modulo `𝔭`** (Lemma 2.3). -/
theorem ker_substMod [𝔭.IsPrime] (hm : ¬irrelevantIdeal K b ≤ 𝔭) :
    RingHom.ker (substMod b d 𝔭) = elimIdeal K b d 𝔭 := by
  have h1 : (𝔭.map (C : MvPolynomial σ K →+* MvPolynomial (PairVar b d) (MvPolynomial σ K))).comap
      (commAlgEquiv K (PairVar b d) σ).symm.toRingEquiv.toRingHom = 𝔭.map (map C) := by
    rw [map_map_C_eq]
    exact (Ideal.map_comap_of_equiv _).symm
  rw [substMod_eq, ← RingHom.comap_ker, ker_map, Ideal.mk_ker, ← Ideal.comap_comap, h1,
    elimIdeal, charIdeal_eq_comap_subst hm, Ideal.comap_comap]
  congr 1
  exact RingHom.ext fun f ↦ by simp [subst]

end SubstMod

section Transport

variable {W : Type*}

omit [Fintype σ] [Fintype ι] [DecidableEq ι] in
/-- A prime of a ring `A ≅ R[X]`, `R` a unique factorization domain, meeting `R` only in `0` is
principal. -/
theorem isPrincipal_of_ringEquiv {A R : Type*} [CommRing A] [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (φ : A ≃+* Polynomial R) {P : Ideal A} [P.IsPrime]
    (h : ∀ r : R, φ.symm (Polynomial.C r) ∈ P → r = 0) : P.IsPrincipal := by
  set P' := P.comap (φ.symm : Polynomial R →+* A)
  have hmem : ∀ y, y ∈ P ↔ φ y ∈ P' := fun y ↦ by
    rw [Ideal.mem_comap]
    change _ ↔ φ.symm (φ y) ∈ P
    rw [RingEquiv.symm_apply_apply]
  by_cases hP : P' = ⊥
  · refine ⟨0, ?_⟩
    ext y
    rw [hmem, hP, Ideal.mem_bot, Ideal.submodule_span_eq, Ideal.span_singleton_eq_bot.mpr rfl,
      Ideal.mem_bot, map_eq_zero_iff φ φ.injective]
  obtain ⟨x, hxP, hx⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot (Ideal.comap_isPrime _ P) hP
  have hP' : P'.comap (Polynomial.C : R →+* _) = ⊥ := by
    rw [eq_bot_iff]
    intro r hr
    exact (Ideal.mem_bot).mpr (h r hr)
  have hspan := Ideal.eq_span_singleton_of_comap_C_eq_bot hP' hxP hx
  refine ⟨φ.symm x, ?_⟩
  ext y
  rw [hmem, hspan, Ideal.mem_span_singleton, Ideal.submodule_span_eq, Ideal.mem_span_singleton,
    ← map_dvd_iff φ, RingEquiv.apply_symm_apply]

omit [Fintype σ] [Fintype ι] [DecidableEq ι] in
/-- **A prime of `K[W]` meeting `K[W ∖ Z]` only in `0` is principal**, by Gauss's lemma in
`K[W ∖ Z][Z]`. -/
theorem isPrincipal_of_rename_mem_eq_zero (Z : W) {P : Ideal (MvPolynomial W K)} [P.IsPrime]
    (h : ∀ f : MvPolynomial {w // w ≠ Z} K, rename Subtype.val f ∈ P → f = 0) :
    P.IsPrincipal := by
  classical
  let e : MvPolynomial W K ≃ₐ[K] Polynomial (MvPolynomial {w // w ≠ Z} K) :=
    (renameEquiv K (Equiv.optionSubtypeNe Z).symm).trans (optionEquivLeft K _)
  have he : ∀ f, e (rename Subtype.val f) = Polynomial.C f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => simp [e]
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | mul_X p w hp =>
      rw [map_mul, map_mul, hp, map_mul, rename_X]
      congr 1
      simp [e, Equiv.optionSubtypeNe_symm_of_ne w.2]
  refine isPrincipal_of_ringEquiv e.toRingEquiv fun f hf ↦ h f ?_
  have : e.toRingEquiv.symm (Polynomial.C f) = rename Subtype.val f := by
    rw [← he]
    exact e.symm_apply_apply _
  rwa [this] at hf

end Transport

section Special

variable {κ : Type*} (d : Option κ → ι → ℕ) (𝔭 : Ideal (MvPolynomial σ K))
  (m₀ : blockMonomials b (d none))

open scoped Classical in
/-- The specialization of the `s`-variables: `s^{(0)}_{m, m₀} ↦ Y_m` for `m ≠ m₀`, the other
`s^{(0)}` to `0`, and the `s^{(l)}`, `l ≠ 0`, to themselves. -/
noncomputable def specVar : PairVar b d →
    MvPolynomial ({m : blockMonomials b (d none) // m ≠ m₀} ⊕
      PairVar b (fun l : κ ↦ d (some l))) (MvPolynomial σ K ⧸ 𝔭)
  | ⟨none, (m, m')⟩ => if h : m' = m₀ ∧ m ≠ m₀ then X (Sum.inl ⟨m, h.2⟩) else 0
  | ⟨some l, (m, m')⟩ => X (Sum.inr ⟨l, (m, m')⟩)

/-- The variables of `K[d]` other than `Z = u^{(0)}_{m₀}`. -/
def restEquiv : {v : GenericVar b d // v ≠ ⟨none, m₀⟩} ≃
    {m : blockMonomials b (d none) // m ≠ m₀} ⊕ GenericVar b (fun l : κ ↦ d (some l)) where
  toFun
    | ⟨⟨none, m⟩, h⟩ => .inl ⟨m, fun h' ↦ h (h' ▸ rfl)⟩
    | ⟨⟨some l, m⟩, _⟩ => .inr ⟨l, m⟩
  invFun
    | .inl ⟨m, h⟩ => ⟨⟨none, m⟩, fun h' ↦ h (eq_of_heq (Sigma.mk.inj h').2)⟩
    | .inr ⟨l, m⟩ => ⟨⟨some l, m⟩, fun h' ↦ Option.some_ne_none l (Sigma.mk.inj h').1⟩
  left_inv := by rintro ⟨⟨_ | l, m⟩, h⟩ <;> rfl
  right_inv := by rintro (⟨m, h⟩ | ⟨l, m⟩) <;> rfl

/-- The composite of Rémond's substitution modulo `𝔭`, restricted to the variables other than
`Z`, with the specialization. -/
noncomputable def specHom : MvPolynomial {v : GenericVar b d // v ≠ ⟨none, m₀⟩} K →+*
    MvPolynomial ({m : blockMonomials b (d none) // m ≠ m₀} ⊕
      PairVar b (fun l : κ ↦ d (some l))) (MvPolynomial σ K ⧸ 𝔭) :=
  (sumRingEquiv _ _ _).symm.toRingHom.comp
    ((scaleX (C (Ideal.Quotient.mk 𝔭 (monomial (m₀ : σ →₀ ℕ) 1)))).comp
      ((map (substMod b (fun l : κ ↦ d (some l)) 𝔭)).comp
        ((sumRingEquiv K _ _).toRingHom.comp (rename (restEquiv d m₀)).toRingHom)))

theorem eval₂Hom_specVar_comp :
    (eval₂Hom C (specVar d 𝔭 m₀)).comp ((substMod b d 𝔭).comp (rename Subtype.val).toRingHom) =
      specHom d 𝔭 m₀ := by
  classical
  refine ringHom_ext (fun a ↦ ?_) ?_
  · simp [specHom, substMod, scaleX]
  · rintro ⟨⟨_ | l, m⟩, h⟩
    · have hm : m ≠ m₀ := fun h' ↦ h (h' ▸ rfl)
      simp only [specHom, substMod, RingHom.coe_comp, Function.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, eval₂Hom_X', map_sum, map_mul,
        map_sub, eval₂Hom_C, RingEquiv.toRingHom_eq_coe, scaleX]
      have hr : restEquiv d m₀ ⟨⟨none, m⟩, h⟩ = Sum.inl ⟨m, hm⟩ := rfl
      rw [hr, sumRingEquiv_X_inl, map_X, eval₂Hom_X', map_mul, sumRingEquiv_symm_C_C,
        sumRingEquiv_symm_X]
      rw [Finset.sum_eq_single m₀ (fun m' _ hm' ↦ by simp [specVar, hm', hm]) (by simp)]
      have h1 : specVar d 𝔭 m₀ ⟨none, (m, m₀)⟩ = X (Sum.inl ⟨m, hm⟩) := by simp [specVar, hm]
      have h2 : specVar d 𝔭 m₀ ⟨none, (m₀, m)⟩ = 0 := by simp [specVar]
      rw [h1, h2]
      ring
    · simp only [specHom, substMod, RingHom.coe_comp, Function.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, eval₂Hom_X', map_sum, map_mul,
        map_sub, eval₂Hom_C, RingEquiv.toRingHom_eq_coe, scaleX]
      have hr : restEquiv d m₀ ⟨⟨some l, m⟩, h⟩ = Sum.inr ⟨l, m⟩ := rfl
      rw [hr, sumRingEquiv_X_inr, map_C, eval₂Hom_C, sumRingEquiv_symm_C, eval₂Hom_X']
      simp [specVar]

/-- **`𝔈_d(𝔭) ∩ K[d ∖ Z] = 0`** (Rémond, LNM 1752, Ch. 5, proof of Thm 2.13 (2)): if
`𝔈_{d'}(𝔭) = 0` and `x^{m₀} ∉ 𝔭`, no nonzero polynomial without `Z = u^{(0)}_{m₀}` lies in
`𝔈_d(𝔭)`. Rémond's substitution followed by the specialization `s^{(0)}_{m, m₀} ↦ Y_m` sends
`u^{(0)}_m ↦ x^{m₀} Y_m` and is injective on `K[d'][u^{(0)}_m : m ≠ m₀]`. -/
theorem eq_zero_of_rename_mem_elimIdeal [𝔭.IsPrime] (hm : ¬irrelevantIdeal K b ≤ 𝔭)
    (hd' : elimIdeal K b (fun l : κ ↦ d (some l)) 𝔭 = ⊥)
    (hm₀ : monomial (m₀ : σ →₀ ℕ) (1 : K) ∉ 𝔭)
    {f : MvPolynomial {v : GenericVar b d // v ≠ ⟨none, m₀⟩} K}
    (hf : rename Subtype.val f ∈ elimIdeal K b d 𝔭) : f = 0 := by
  have h0 : substMod b d 𝔭 (rename Subtype.val f) = 0 := by
    rw [← RingHom.mem_ker, ker_substMod b d 𝔭 hm]
    exact hf
  have h1 : specHom d 𝔭 m₀ f = 0 := by
    rw [← eval₂Hom_specVar_comp]
    simp [h0]
  have hsub : Function.Injective (substMod b (fun l : κ ↦ d (some l)) 𝔭) := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    rw [← RingHom.mem_ker, ker_substMod b _ 𝔭 hm, hd', Ideal.mem_bot] at hg
    exact hg
  have hc : (C (Ideal.Quotient.mk 𝔭 (monomial (m₀ : σ →₀ ℕ) 1)) :
      MvPolynomial (PairVar b fun l : κ ↦ d (some l)) (MvPolynomial σ K ⧸ 𝔭)) ≠ 0 := by
    rw [Ne, C_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact hm₀
  have hinj : Function.Injective (specHom d 𝔭 m₀) :=
    (sumRingEquiv _ _ _).symm.injective.comp ((scaleX_injective hc).comp
      ((map_injective _ hsub).comp ((sumRingEquiv K _ _).injective.comp
        (rename_injective _ (restEquiv d m₀).injective))))
  exact hinj (h1.trans (map_zero _).symm)

end Special

/-- If `𝔪 ⊆ 𝔭`, then `𝔈_d(𝔭)` is the whole ring. -/
theorem elimIdeal_eq_top_of_le {d : κ → ι → ℕ} {𝔭 : Ideal (MvPolynomial σ K)}
    (hm : irrelevantIdeal K b ≤ 𝔭) : elimIdeal K b d 𝔭 = ⊤ := by
  have h1 : (1 : MvPolynomial σ (MvPolynomial (GenericVar b d) K)) ∈ charIdeal K b d 𝔭 := by
    rw [charIdeal_eq_saturation, mem_saturation]
    refine ⟨1, fun g hg ↦ ?_⟩
    rw [pow_one, ← map_irrelevantIdeal (C : K →+* MvPolynomial (GenericVar b d) K)] at hg
    rw [mul_one]
    exact Ideal.mem_sup_left (Ideal.map_mono hm hg)
  rw [elimIdeal, (Ideal.eq_top_iff_one _).mpr h1, Ideal.comap_top]

section Main

universe u

variable {σ ι : Type u} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι}

/-- **Rémond's Thm 2.13 (2)**: if `e_J(𝔭) ≥ r_J(d) - 1` for every set `J` of blocks, i.e.
`r_J(d) + |J| ≤ blockRank 𝔭 b J + 1`, then the eliminant ideal `𝔈_d(𝔭)` is principal. The
sets `J` with equality are stable under intersection; a form `d_{l₀}` supported in the
smallest one can be dropped, `𝔈_{d'}(𝔭) = 0` for the others by Thm 2.13 (1), so `𝔈_d(𝔭)` is a
prime meeting `K[d ∖ Z]` only in `0` and is principal by Gauss's lemma. -/
theorem isPrincipal_elimIdeal (hb : Function.Surjective b) {κ : Type u} [Finite κ]
    {K : Type u} [Field K] {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime]
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b)) (d : κ → ι → ℕ)
    (h : ∀ J : Finset ι, numForms d J + #J ≤ blockRank 𝔭 b J + 1) :
    (elimIdeal K b d 𝔭).IsPrincipal := by
  classical
  by_cases hm : irrelevantIdeal K b ≤ 𝔭
  · rw [elimIdeal_eq_top_of_le hm]
    exact top_isPrincipal
  by_cases hall : ∀ J : Finset ι, numForms d J + #J ≤ blockRank 𝔭 b J
  · rw [(elimIdeal_eq_bot_iff hb h𝔭 d).mpr ⟨hm, hall⟩]
    exact bot_isPrincipal
  push Not at hall
  -- the tight sets `J`, with `r_J(d) + |J| = blockRank 𝔭 b J + 1`, are stable under `∩`
  have hinter : ∀ J J' : Finset ι, blockRank 𝔭 b J < numForms d J + #J →
      blockRank 𝔭 b J' < numForms d J' + #J' →
      blockRank 𝔭 b ↑(J ∩ J') < numForms d ↑(J ∩ J') + #(J ∩ J') := by
    intro J J' hJ hJ'
    have h1 := blockRank_inter_add_blockRank_union_le (𝔭 := 𝔭) b J J'
    have h2 := numForms_add_numForms_le d J J'
    have h3 := Finset.card_union_add_card_inter J J'
    have h4 := h (J ∪ J')
    have h5 := h (J ∩ J')
    rw [Finset.coe_union, Finset.coe_inter] at *
    omega
  obtain ⟨J₁, hJ₁⟩ := hall
  obtain ⟨J₀, hJ₀, hmin⟩ := (Finset.univ.filter fun J : Finset ι ↦
    blockRank 𝔭 b J < numForms d J + #J).exists_min_image Finset.card
    ⟨J₁, by simpa using hJ₁⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ₀ hmin
  have hsub : ∀ J : Finset ι, blockRank 𝔭 b J < numForms d J + #J → J₀ ⊆ J := fun J hJ ↦ by
    have := hmin _ (hinter J₀ J hJ₀ hJ)
    rw [← Finset.eq_of_subset_of_card_le Finset.inter_subset_left this]
    exact Finset.inter_subset_right
  -- a form supported in `J₀`
  have hcard := card_le_blockRank hb h𝔭 (hilbertPoly_ne_zero_of_not_le hb h𝔭 hm) J₀
  have hpos : 0 < numForms d J₀ := by omega
  obtain ⟨⟨l₀, hl₀⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  set f := Equiv.optionSubtypeNe l₀
  -- `𝔈_{d'}(𝔭) = 0` for the other forms
  have hd' : elimIdeal K b (fun l ↦ (d ∘ f) (some l)) 𝔭 = ⊥ := by
    refine (elimIdeal_eq_bot_iff hb h𝔭 _).mpr ⟨hm, fun J ↦ ?_⟩
    have hJ := h J
    by_cases hJ0 : ∀ i, (d ∘ f) none i ≠ 0 → i ∈ (J : Set ι)
    · have := numForms_option_of_subset (d ∘ f) hJ0
      rw [numForms_comp_equiv] at this
      omega
    · have := numForms_option_of_not_subset (d ∘ f) hJ0
      rw [numForms_comp_equiv] at this
      have hnt : ¬blockRank 𝔭 b J < numForms d J + #J := fun hlt ↦
        hJ0 fun i hi ↦ hsub J hlt (hl₀ i hi)
      omega
  obtain ⟨m₀, hm₀, hm₀𝔭⟩ := exists_monomial_notMem_of_not_le hm (d l₀)
  have : (elimIdeal K b (d ∘ f) 𝔭).IsPrime := isPrime_elimIdeal hm
  obtain ⟨x, hx⟩ := isPrincipal_of_rename_mem_eq_zero (⟨none, ⟨m₀, hm₀⟩⟩ : GenericVar b (d ∘ f))
    fun g hg ↦ eq_zero_of_rename_mem_elimIdeal (d ∘ f) 𝔭 ⟨m₀, hm₀⟩ hm hd' hm₀𝔭 hg
  refine ⟨reindexEquiv b K f d x, ?_⟩
  rw [← map_reindexEquiv_elimIdeal f d 𝔭, hx, Ideal.submodule_span_eq, Ideal.map_span,
    Set.image_singleton, Ideal.submodule_span_eq]
  rfl

end Main

end MvPolynomial

end

end IntervalSource83

-- Upstream file STForMathlib/RingTheory/MvPolynomial/EliminantForm.lean
section IntervalSource84
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.


/-!
# Eliminant forms

The eliminant form `elim_d(𝔭)` of a multihomogeneous prime and Rémond's Corollary 2.15
(G. Rémond, *Élimination multihomogène*, Chapter 5 of Nesterenko–Philippon (eds.),
*Introduction to algebraic independence theory*, LNM 1752 (2001), Def. 2.14, Cor. 2.15).

## Main results

* `rename_mem_elimIdeal`: `𝔈_{d ∘ f}(I) ⊆ 𝔈_d(I)` for a subfamily of the forms.
* `elimForm`: a generator of `𝔈_d(I)` when this ideal is principal and proper, `1` otherwise.
  Unlike Rémond's choice of representatives of the irreducibles, it is only determined up to a
  nonzero constant.
* Cor. 2.15, with `e_J(𝔭) ≥ r_J(d)` written `r_J(d) + |J| ≤ blockRank 𝔭 b J`:
  * `elimForm_eq_zero_iff_forall`: `elim_d(𝔭) = 0` if and only if `𝔪 ⊄ 𝔭` and
    `e_J(𝔭) ≥ r_J(d)` for all `J`.
  * `span_elimForm`: if `e_J(𝔭) ≥ r_J(d) - 1` for all `J`, then `elim_d(𝔭)` generates `𝔈_d(𝔭)`.
  * `elimForm_eq_one`: otherwise `elim_d(𝔭) = 1`. If `𝔪 ⊄ 𝔭`, then `𝔈_d(𝔭)` is not principal
    (`not_isPrincipal_elimIdeal`): a generator divides nonzero elements of `𝔈_{d'}(𝔭)` for
    each family `d'` of all forms but one, so it is constant.
-/



open Finset

namespace MvPolynomial

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι}

section Sub

variable {R : Type*} [CommRing R] {κ κ' : Type*} (f : κ' → κ) (d : κ → ι → ℕ)

/-- The coefficients of the generic forms of a subfamily `d ∘ f` among those of `d`. -/
def subVar : GenericVar b (d ∘ f) → GenericVar b d := fun v ↦ ⟨f v.1, v.2⟩

theorem subVar_injective (hf : Function.Injective f) :
    Function.Injective (subVar (b := b) f d) := by
  rintro ⟨a, m⟩ ⟨a', m'⟩ h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
  obtain rfl := hf h1
  exact Sigma.ext rfl h2

theorem map_rename_genericForm (l : κ') :
    map (rename (subVar (b := b) f d)).toRingHom (genericForm R b (d ∘ f) l) =
      genericForm R b d (f l) := by
  simp [genericForm, map_monomial, subVar]

theorem map_genericIdeal_le (I : Ideal (MvPolynomial σ R)) :
    (genericIdeal R b (d ∘ f) I).map (map (rename (subVar (b := b) f d)).toRingHom) ≤
      genericIdeal R b d I := by
  rw [genericIdeal, genericIdeal, Ideal.map_sup, Ideal.map_span, Ideal.map_map]
  refine sup_le_sup (le_of_eq ?_) (Ideal.span_mono ?_)
  · congr 1
    refine RingHom.ext fun p ↦ ?_
    rw [RingHom.comp_apply, map_map]
    exact congrArg (fun φ ↦ map φ p) (RingHom.ext fun c ↦ by simp)
  · rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    exact ⟨f l, (map_rename_genericForm f d l).symm⟩

/-- **Eliminating fewer forms**: `𝔈_{d ∘ f}(I) ⊆ 𝔈_d(I)`. -/
theorem rename_mem_elimIdeal {I : Ideal (MvPolynomial σ R)}
    {g : MvPolynomial (GenericVar b (d ∘ f)) R} (hg : g ∈ elimIdeal R b (d ∘ f) I) :
    rename (subVar f d) g ∈ elimIdeal R b d I := by
  have h1 : (C g : MvPolynomial σ _) ∈ saturation b (genericIdeal R b (d ∘ f) I) := hg
  have h2 := map_saturation_le (b := b) (rename (subVar (b := b) f d)).toRingHom _
    (Ideal.mem_map_of_mem _ h1)
  change C (rename (subVar f d) g) ∈ saturation b (genericIdeal R b d I)
  refine saturation_mono (map_genericIdeal_le f d I) ?_
  rwa [map_C] at h2

end Sub

section Constant

variable {W K : Type*} [Field K]

omit [Fintype σ] [Fintype ι] [DecidableEq ι] in
/-- A divisor of a nonzero polynomial without the variable `v` does not involve `v`. -/
theorem degreeOf_eq_zero_of_dvd {F g : MvPolynomial W K} (hFg : F ∣ g) (hg : g ≠ 0) {v : W}
    (hv : degreeOf v g = 0) : degreeOf v F = 0 := by
  obtain ⟨h, rfl⟩ := hFg
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)] at hv
  omega

omit [Fintype σ] [Fintype ι] [DecidableEq ι] in
theorem degreeOf_rename_of_notMem_range {W' : Type*} {e : W' → W} {v : W} (hv : v ∉ Set.range e)
    (g : MvPolynomial W' K) : degreeOf v (rename e g) = 0 := by
  classical
  rw [degreeOf_def, Multiset.count_eq_zero]
  intro hmem
  have : v ∈ (rename e g).vars := (mem_vars_iff_mem_support v).mpr (by
    obtain ⟨m, hm, hmv⟩ := mem_degrees.mp hmem
    exact ⟨m, mem_support_iff.mpr hm, hmv⟩)
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp (vars_rename e g this)
  exact hv ⟨w, rfl⟩

omit [Fintype σ] [Fintype ι] [DecidableEq ι] in
theorem eq_C_of_forall_degreeOf_eq_zero {F : MvPolynomial W K} (h : ∀ v, degreeOf v F = 0) :
    F = C (F.coeff 0) := by
  rw [← totalDegree_eq_zero_iff_eq_C, totalDegree_eq_zero_iff]
  intro m hm v
  have := monomial_le_degreeOf v hm
  rw [h v] at this
  omega

end Constant

section Form

open scoped Classical in
/-- **The eliminant form** `elim_d(I)` (Rémond, LNM 1752, Ch. 5, Def. 2.14, for primes): a
generator of `𝔈_d(I)` when this ideal is principal and proper, `1` otherwise. Rémond fixes the
generator by a choice of representatives of the irreducibles; here it is only determined up to a
nonzero constant. -/
noncomputable def elimForm (K : Type*) [Field K] (b : σ → ι) {κ : Type*} (d : κ → ι → ℕ)
    (I : Ideal (MvPolynomial σ K)) : MvPolynomial (GenericVar b d) K :=
  if h : (elimIdeal K b d I).IsPrincipal ∧ elimIdeal K b d I ≠ ⊤ then
    @Submodule.IsPrincipal.generator _ _ _ _ _ (elimIdeal K b d I) h.1
  else 1

variable {K : Type*} [Field K] {κ : Type*} {d : κ → ι → ℕ} {I : Ideal (MvPolynomial σ K)}

theorem span_elimForm_of_isPrincipal (h : (elimIdeal K b d I).IsPrincipal) :
    Ideal.span {elimForm K b d I} = elimIdeal K b d I := by
  classical
  by_cases ht : elimIdeal K b d I = ⊤
  · rw [elimForm, dite_eq_right (fun h' ↦ h'.2 ht), ht, Ideal.span_singleton_one]
  · rw [elimForm, dite_eq_left ⟨h, ht⟩]
    exact Ideal.span_singleton_generator _

theorem elimForm_eq_zero_iff : elimForm K b d I = 0 ↔ elimIdeal K b d I = ⊥ := by
  classical
  constructor
  · intro h0
    by_cases h : (elimIdeal K b d I).IsPrincipal
    · rw [← span_elimForm_of_isPrincipal h, h0, Ideal.span_singleton_eq_bot]
    · rw [elimForm, dite_eq_right (fun h' ↦ h h'.1)] at h0
      exact absurd h0 one_ne_zero
  · intro h
    have hp : (elimIdeal K b d I).IsPrincipal := h ▸ bot_isPrincipal
    have := span_elimForm_of_isPrincipal hp
    rwa [h, Ideal.span_singleton_eq_bot] at this

end Form

section Corollary

universe u

variable {σ ι : Type u} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι}
  {κ : Type u} [Finite κ] {K : Type u} [Field K] {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime]

/-- **Rémond's Cor. 2.15 (1)**: `elim_d(𝔭) = 0` if and only if `𝔪 ⊄ 𝔭` and
`e_J(𝔭) ≥ r_J(d)` for all `J`. -/
theorem elimForm_eq_zero_iff_forall (hb : Function.Surjective b)
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b)) (d : κ → ι → ℕ) :
    elimForm K b d 𝔭 = 0 ↔ ¬irrelevantIdeal K b ≤ 𝔭 ∧
      ∀ J : Finset ι, numForms d J + #J ≤ blockRank 𝔭 b J := by
  rw [elimForm_eq_zero_iff, elimIdeal_eq_bot_iff hb h𝔭]

/-- **Rémond's Cor. 2.15 (2)**: if `e_J(𝔭) ≥ r_J(d) - 1` for all `J`, then `elim_d(𝔭)`
generates `𝔈_d(𝔭)`. -/
theorem span_elimForm (hb : Function.Surjective b)
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b)) (d : κ → ι → ℕ)
    (h : ∀ J : Finset ι, numForms d J + #J ≤ blockRank 𝔭 b J + 1) :
    Ideal.span {elimForm K b d 𝔭} = elimIdeal K b d 𝔭 :=
  span_elimForm_of_isPrincipal (isPrincipal_elimIdeal hb h𝔭 d h)

/-- **Dropping one form loses at most one from each `r_J`**, so the criterion of
Thm 2.13 (1) fails for `d` minus one form when `e_J(𝔭) ≤ r_J(d) - 2` for some `J`. -/
theorem elimIdeal_subtype_ne_bot (hb : Function.Surjective b)
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b)) (d : κ → ι → ℕ) (l : κ) {J : Finset ι}
    (hJ : blockRank 𝔭 b J + 2 ≤ numForms d J + #J) :
    elimIdeal K b (d ∘ ((↑) : {l' // l' ≠ l} → κ)) 𝔭 ≠ ⊥ := by
  classical
  intro h0
  have h1 := ((elimIdeal_eq_bot_iff hb h𝔭 _).mp h0).2 J
  have h2 : numForms d J ≤ numForms (d ∘ ((↑) : {l' // l' ≠ l} → κ)) J + 1 := by
    rw [← numForms_comp_equiv (Equiv.optionSubtypeNe l), numForms_option]
    refine Nat.add_le_add_left ?_ _
    by_cases hs : ∀ i, (d ∘ Equiv.optionSubtypeNe l) none i ≠ 0 → i ∈ (J : Set ι)
    · rw [Set.indicator_of_mem (by exact hs)]
      rfl
    · rw [Set.indicator_of_notMem (by exact hs)]
      exact Nat.zero_le _
  omega

/-- **Rémond's Cor. 2.15 (3)**, the key step: if `𝔪 ⊄ 𝔭` and `e_J(𝔭) ≤ r_J(d) - 2` for some
`J`, then `𝔈_d(𝔭)` is not principal. A generator would divide nonzero elements of each
`𝔈_{d'}(𝔭) ⊆ 𝔈_d(𝔭)`, `d'` the forms other than one, so it would be a constant. -/
theorem not_isPrincipal_elimIdeal (hb : Function.Surjective b)
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b)) (d : κ → ι → ℕ)
    (hm : ¬irrelevantIdeal K b ≤ 𝔭) {J : Finset ι}
    (hJ : blockRank 𝔭 b J + 2 ≤ numForms d J + #J) : ¬(elimIdeal K b d 𝔭).IsPrincipal := by
  rintro ⟨F, hF⟩
  have hF' : elimIdeal K b d 𝔭 = Ideal.span {F} := hF
  have hdeg : ∀ v, degreeOf v F = 0 := by
    rintro ⟨l, m⟩
    obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (elimIdeal_subtype_ne_bot hb h𝔭 d l hJ)
    have hmem := rename_mem_elimIdeal _ d hg
    rw [hF', Ideal.mem_span_singleton] at hmem
    have hne : rename (subVar (b := b) ((↑) : {l' // l' ≠ l} → κ) d) g ≠ 0 := fun h0 ↦
      hg0 (rename_injective _ (subVar_injective _ d Subtype.val_injective) (h0.trans
        (map_zero _).symm))
    refine degreeOf_eq_zero_of_dvd hmem hne (degreeOf_rename_of_notMem_range ?_ g)
    rintro ⟨⟨l', m'⟩, h⟩
    exact l'.2 (Sigma.mk.inj_iff.mp h).1
  have hC := eq_C_of_forall_degreeOf_eq_zero hdeg
  have hbot : elimIdeal K b d 𝔭 ≠ ⊥ := fun h0 ↦ by
    have := ((elimIdeal_eq_bot_iff hb h𝔭 d).mp h0).2 J
    have hcard := card_le_blockRank hb h𝔭 (hilbertPoly_ne_zero_of_not_le hb h𝔭 hm) J
    omega
  have hc0 : F.coeff 0 ≠ 0 := fun h0 ↦ hbot (by
    rw [hF', hC, h0, map_zero, Ideal.span_singleton_eq_bot])
  have := (isPrime_elimIdeal (d := d) hm).ne_top
  rw [hF', hC] at this
  exact this (Ideal.span_singleton_eq_top.mpr ((isUnit_iff_ne_zero.mpr hc0).map C))

/-- **Rémond's Cor. 2.15 (3)**: if `e_J(𝔭) ≤ r_J(d) - 2` for some `J`, then `elim_d(𝔭) = 1`. -/
theorem elimForm_eq_one (hb : Function.Surjective b)
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b)) (d : κ → ι → ℕ) {J : Finset ι}
    (hJ : blockRank 𝔭 b J + 2 ≤ numForms d J + #J) : elimForm K b d 𝔭 = 1 := by
  classical
  rw [elimForm, dite_eq_right]
  rintro ⟨hp, ht⟩
  by_cases hm : irrelevantIdeal K b ≤ 𝔭
  · exact ht (elimIdeal_eq_top_of_le hm)
  · exact not_isPrincipal_elimIdeal hb h𝔭 d hm hJ hp

end Corollary

end MvPolynomial

end

end IntervalSource84
