import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Proofs.NumberTheory.EFResultantHeight
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Proofs.NumberTheory.EFResultants
import Proofs.NumberTheory.EFElimination
import Proofs.NumberTheory.EFBezout
import Proofs.NumberTheory.EFRoth
import Proofs.NumberTheory.SubspaceTheorem

/-!
Adapted for Lean 4.36 from rwst/Subspace-Theorems at commit
30cdebcd87e4d990b3f08e1b3828b3bda7883c06. See Subspace-LICENSE.txt.
The original copyright and authorship are recorded at each source
boundary. The port reuses the local qualitative development, groups
imports and encloses the source files in individual Lean sections.
-/

-- Upstream file STForMathlib/LinearAlgebra/Matrix/Hadamard.lean
section IntervalSource106
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# Hadamard's inequality

`|det A| ≤ ∏_i ‖A_i‖₂` for a square matrix over `ℝ` or `ℂ` (`Matrix.norm_det_le_prod_sqrt`). The
rows are written in the orthonormal basis that Gram–Schmidt makes from them, in which their
matrix is triangular; the change from the standard basis has a determinant of absolute value `1`.
-/



open Finset InnerProductSpace

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Hadamard's inequality**: `|det A| ≤ ∏_i (∑_j |a_{ij}|²)^{1/2}`. -/
theorem norm_det_le_prod_sqrt {N : ℕ} (A : Matrix (Fin N) (Fin N) 𝕜) :
    ‖A.det‖ ≤ ∏ i, √(∑ j, ‖A i j‖ ^ 2) := by
  set v : Fin N → EuclideanSpace 𝕜 (Fin N) := fun i ↦ WithLp.toLp 2 (A i)
  set e := EuclideanSpace.basisFun (Fin N) 𝕜
  have h : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin N)) = Fintype.card (Fin N) := by simp
  set b := gramSchmidtOrthonormalBasis h v
  have hdet : e.toBasis.det v = A.det := by
    rw [Module.Basis.det_apply, ← det_transpose]
    congr 1
  have hb : e.toBasis.det v = e.toBasis.det b * b.toBasis.det v := by
    conv_lhs => rw [e.toBasis.det.eq_smul_basis_det b.toBasis]
    rfl
  rw [← hdet, hb, norm_mul, e.det_to_matrix_orthonormalBasis b,
    one_mul, gramSchmidtOrthonormalBasis_det, norm_prod]
  gcongr with i
  calc ‖inner 𝕜 (b i) (v i)‖ ≤ ‖b i‖ * ‖v i‖ := norm_inner_le_norm _ _
    _ = √(∑ j, ‖A i j‖ ^ 2) := by
      rw [b.orthonormal.1 i, one_mul, EuclideanSpace.norm_eq]

end Matrix

end
end IntervalSource106

-- Upstream file STForMathlib/Analysis/Polynomial/GaussianMahlerDet.lean
section IntervalSource107
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.




/-!
# The Gaussian Mahler measure of the generic determinant

We show `log M(det (x_{ij})_{N × N}) ≤ N (log (2N) / 2 + 2)`
(`MvPolynomial.gaussLogMahler_det_mvPolynomialX_le`). By Hadamard's inequality
(`Matrix.norm_det_le_prod_sqrt`), `log |det(e^{-c} Z)|` is at most the sum of the `log` of the
norms of the rows. Each row is a vector of `N` independent Gaussians, and Jensen's inequality gives
`∫ log ‖e^{-c} z‖₂ ≤ -c + log (∫ ‖z‖₂²) / 2 = -c + log (2N) / 2`. Finally `c ≥ -2`
(`ProbabilityTheory.neg_two_le_gaussLogMean`), from `log |w| ≥ -log⁺ |re w|⁻¹` and
`∫_{-1}^{1} |log x| dx = 2`.

The true value is `log (N!) / 2 + O(N)`, the same order as Rémond's Stoll numbers.
-/



open MeasureTheory Set Real

namespace ProbabilityTheory

/-- The second moment of the standard real Gaussian. -/
theorem integral_sq_gaussianReal : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_eq_sub (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp))
  rw [variance_id_gaussianReal] at h
  simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal] at h
  norm_num at h
  exact h.symm

/-- The second moment of the standard complex Gaussian: `∫ |w|² dγ₁(w) = 2`. -/
theorem integral_norm_sq_stdGaussian : ∫ w : ℂ, ‖w‖ ^ 2 ∂stdGaussian ℂ = 2 := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis Complex.orthonormalBasisOneI,
    integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop)]
  have h : ∀ x : Fin 2 → ℝ, ‖∑ i, x i • Complex.orthonormalBasisOneI i‖ ^ 2 =
      x 0 ^ 2 + x 1 ^ 2 := fun x ↦ by
    simp [Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply, ← sq]
  simp_rw [h]
  have hi : ∀ i : Fin 2, Integrable (fun x : Fin 2 → ℝ ↦ x i ^ 2)
      (Measure.pi fun _ ↦ gaussianReal 0 1) := fun i ↦ by
    have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_sq
    exact integrable_comp_eval (μ := fun _ : Fin 2 ↦ gaussianReal 0 1) (i := i) h2
  have he : ∀ i : Fin 2, ∫ x, x i ^ 2 ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) = 1 :=
    fun i ↦ (integral_comp_eval (μ := fun _ : Fin 2 ↦ gaussianReal 0 1) (i := i)
      (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)).trans integral_sq_gaussianReal
  rw [integral_add (hi 0) (hi 1), he 0, he 1]
  norm_num

theorem integrable_norm_sq_stdGaussian : Integrable (fun w : ℂ ↦ ‖w‖ ^ 2) (stdGaussian ℂ) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian ℂ)).integrable_norm_pow two_ne_zero

/-- `∫_{-1}^{1} |log x| dx = 2`. -/
theorem lintegral_Icc_enorm_log : ∫⁻ x in Icc (-1 : ℝ) 1, ‖log x‖ₑ = ENNReal.ofReal 2 := by
  have hle : ∀ x ∈ Icc (-1 : ℝ) 1, log x ≤ 0 := fun x hx ↦ by
    rw [← log_abs]
    exact log_nonpos (abs_nonneg x) (abs_le.2 hx)
  have hneg : ∀ x ∈ Icc (-1 : ℝ) 1, ‖log x‖ₑ = ENNReal.ofReal (-log x) := fun x hx ↦ by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonpos (hle x hx)]
  rw [setLIntegral_congr_fun measurableSet_Icc hneg, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_neg, integral_log]
    norm_num
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).1
      (intervalIntegral.intervalIntegrable_log' (a := -1) (b := 1))).neg
  · exact ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ neg_nonneg.2 (hle x hx)

/-- `c = ∫ log |w| dγ₁(w) ≥ -2`. (In fact `c = (log 2 - γ) / 2`.) -/
theorem neg_two_le_gaussLogMean : -2 ≤ gaussLogMean := by
  set g : ℂ → ℝ := fun w ↦ log⁺ |w.re|⁻¹
  have hgm : Measurable g := continuous_posLog.measurable.comp
    (measurable_inv.comp (continuous_abs.measurable.comp Complex.measurable_re))
  have hlin : ∫⁻ w, ENNReal.ofReal (g w) ∂stdGaussian ℂ ≤ ENNReal.ofReal 2 := by
    have hm : Measurable fun x : ℝ ↦ ENNReal.ofReal (log⁺ |x|⁻¹) :=
      ENNReal.measurable_ofReal.comp (continuous_posLog.measurable.comp
        (measurable_inv.comp continuous_abs.measurable))
    have h := lintegral_posLog_inv_le 0
    simp only [sub_zero] at h
    rw [← map_re_stdGaussian, lintegral_map hm Complex.measurable_re,
      lintegral_Icc_enorm_log] at h
    exact h
  have hg : Integrable g (stdGaussian ℂ) := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ posLog_nonneg)]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  have hint : ∫ w, g w ∂stdGaussian ℂ ≤ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ posLog_nonneg)
      hgm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_two hlin
  have hae : ∀ᵐ w ∂stdGaussian ℂ, -g w ≤ log ‖w‖ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (stdGaussian_re_eq 0)] with w hw
    have hre : 0 < |w.re| := abs_pos.2 hw
    have hw0 : 0 < ‖w‖ := hre.trans_le (Complex.abs_re_le_norm w)
    rw [← posLog_sub_posLog_inv]
    have h1 : log⁺ ‖w‖⁻¹ ≤ g w := posLog_le_posLog (by linarith [inv_pos.2 hw0])
      (inv_anti₀ hre (Complex.abs_re_le_norm w))
    linarith [posLog_nonneg (x := ‖w‖)]
  have h := integral_mono_ae hg.neg integrable_log_norm_stdGaussian hae
  simp only [Pi.neg_apply, integral_neg] at h
  change -∫ w, g w ∂stdGaussian ℂ ≤ gaussLogMean at h
  linarith

end ProbabilityTheory

namespace MvPolynomial

open ProbabilityTheory

variable {τ : Type*} [Fintype τ]

theorem specRight_sum_X_mul_X (z : τ → ℂ) :
    specRight z (∑ t, X (Sum.inl t) * X (Sum.inr t) : MvPolynomial (τ ⊕ τ) ℂ) =
      ∑ t, C (z t) * X t := by
  simp [specRight, mul_comm]

/-- `log ‖z‖₂ = log M(∑_t z_t Y_t)`, also for `z = 0`. -/
theorem log_sqrt_eq_gaussLogMahler (z : τ → ℂ) :
    log √(∑ t, ‖z t‖ ^ 2) = gaussLogMahler
      (specRight z (∑ t, X (Sum.inl t) * X (Sum.inr t) : MvPolynomial (τ ⊕ τ) ℂ)) := by
  rw [specRight_sum_X_mul_X]
  by_cases hz : z = 0
  · simp [hz]
  · exact (gaussLogMahler_linear hz).symm

/-- **Jensen's inequality for a Gaussian vector**:
`∫ log ‖e^{-c} z‖₂ dγ(z) ≤ log (2 |τ|) / 2 + 2`. -/
theorem integrable_log_sqrt_and_integral_le :
    Integrable (fun z : τ → ℂ ↦ log √(∑ t, ‖gaussScale * z t‖ ^ 2)) (complexGaussian τ) ∧
      ∫ z, log √(∑ t, ‖gaussScale * z t‖ ^ 2) ∂complexGaussian τ ≤
        log (2 * Fintype.card τ) / 2 + 2 := by
  set P : MvPolynomial (τ ⊕ τ) ℂ := ∑ t, X (Sum.inl t) * X (Sum.inr t)
  have hint : Integrable (fun z : τ → ℂ ↦ log √(∑ t, ‖gaussScale * z t‖ ^ 2))
      (complexGaussian τ) := by
    refine (integrable_gaussLogMahler_specRight P).congr
      (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [P, ← log_sqrt_eq_gaussLogMahler, Pi.smul_apply, smul_eq_mul]
  refine ⟨hint, ?_⟩
  rcases isEmpty_or_nonempty τ with hτ | ⟨⟨t₀⟩⟩
  · simp
  set m : ℝ := 2 * Fintype.card τ
  have hm : 0 < m := by
    have := Fintype.card_pos_iff.2 ⟨t₀⟩
    positivity
  set a := ‖gaussScale‖
  have ha : 0 < a := norm_pos_iff.2 gaussScale_ne_zero
  set y : (τ → ℂ) → ℝ := fun z ↦ ∑ t, ‖z t‖ ^ 2
  have hti : ∀ t, Integrable (fun z : τ → ℂ ↦ ‖z t‖ ^ 2) (complexGaussian τ) := fun t ↦
    integrable_comp_eval (μ := fun _ : τ ↦ stdGaussian ℂ) integrable_norm_sq_stdGaussian
  have hyi : Integrable y (complexGaussian τ) := integrable_finsetSum _ fun t _ ↦ hti t
  have hy : ∫ z, y z ∂complexGaussian τ = m := by
    simp only [y]
    rw [integral_finsetSum _ fun t _ ↦ hti t]
    have h1 : ∀ t, ∫ z, ‖z t‖ ^ 2 ∂complexGaussian τ = 2 := fun t ↦
      (integral_comp_eval (μ := fun _ : τ ↦ stdGaussian ℂ) (i := t) (f := fun w : ℂ ↦ ‖w‖ ^ 2)
        (by fun_prop)).trans integral_norm_sq_stdGaussian
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, m]
    ring
  set A := log a + (log m - 1) / 2
  have hae : ∀ᵐ z ∂complexGaussian τ,
      log √(∑ t, ‖gaussScale * z t‖ ^ 2) ≤ A + (2 * m)⁻¹ * y z := by
    filter_upwards [ae_eval_ne_zero (X_ne_zero (R := ℂ) t₀)] with z hz
    rw [eval_X] at hz
    have hy0 : 0 < y z := lt_of_lt_of_le (by positivity : 0 < ‖z t₀‖ ^ 2)
      (Finset.single_le_sum (f := fun t ↦ ‖z t‖ ^ 2) (fun _ _ ↦ by positivity)
        (Finset.mem_univ t₀))
    have he : ∑ t, ‖gaussScale * z t‖ ^ 2 = a ^ 2 * y z := by
      simp_rw [norm_mul, mul_pow, ← Finset.mul_sum]
      rfl
    rw [he, Real.sqrt_mul (by positivity), Real.sqrt_sq ha.le,
      log_mul ha.ne' (Real.sqrt_pos.2 hy0).ne', log_sqrt hy0.le]
    have h1 := log_le_sub_one_of_pos (div_pos hy0 hm)
    rw [log_div hy0.ne' hm.ne'] at h1
    have h2 : y z / m = 2 * ((2 * m)⁻¹ * y z) := by field_simp
    simp only [A]
    linarith
  refine (integral_mono_ae (g := fun z ↦ A + (2 * m)⁻¹ * y z) hint
    ((integrable_const A).add (hyi.const_mul _)) hae).trans ?_
  rw [integral_add (integrable_const A) (hyi.const_mul _), integral_const, integral_const_mul,
    hy]
  simp only [probReal_univ, smul_eq_mul, one_mul, A]
  have hlog : log a ≤ 2 := by
    change log ‖gaussScale‖ ≤ 2
    rw [gaussScale, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le, log_exp]
    linarith [neg_two_le_gaussLogMean]
  have : (2 * m)⁻¹ * m = 1 / 2 := by field_simp
  linarith

/-- **The Gaussian Mahler measure of the generic determinant**:
`log M(det (x_{ij})_{N × N}) ≤ N (log (2N) / 2 + 2)`. -/
theorem gaussLogMahler_det_mvPolynomialX_le (N : ℕ) :
    gaussLogMahler (Matrix.mvPolynomialX (Fin N) (Fin N) ℂ).det ≤
      N * (log (2 * N) / 2 + 2) := by
  set D := (Matrix.mvPolynomialX (Fin N) (Fin N) ℂ).det
  have hD : D ≠ 0 := Matrix.det_mvPolynomialX_ne_zero _ _
  set B := log (2 * N) / 2 + 2
  set r : Fin N → (Fin N × Fin N → ℂ) → ℝ :=
    fun i z ↦ log √(∑ j, ‖gaussScale * z (i, j)‖ ^ 2)
  have hrow : ∀ i, Integrable (r i) (complexGaussian (Fin N × Fin N)) ∧
      ∫ z, r i z ∂complexGaussian (Fin N × Fin N) ≤ B := fun i ↦ by
    have hinj : Function.Injective (Prod.mk i : Fin N → Fin N × Fin N) := Prod.mk_right_injective i
    have hmeas : Measurable fun z : Fin N × Fin N → ℂ ↦ z ∘ Prod.mk i :=
      measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
    obtain ⟨h1, h2⟩ := integrable_log_sqrt_and_integral_le (τ := Fin N)
    rw [← map_comp_complexGaussian hinj] at h1 h2
    refine ⟨h1.comp_measurable hmeas, ?_⟩
    rw [integral_map hmeas.aemeasurable h1.aestronglyMeasurable, Fintype.card_fin] at h2
    exact h2
  have hlhs : Integrable (fun z ↦ log ‖eval (gaussScale • z) D‖)
      (complexGaussian (Fin N × Fin N)) := by
    simpa [eval_gaussRescale] using integrable_log_norm_eval (gaussRescale D)
  have hae : ∀ᵐ z ∂complexGaussian (Fin N × Fin N),
      log ‖eval (gaussScale • z) D‖ ≤ ∑ i, r i z := by
    filter_upwards [ae_eval_ne_zero (gaussRescale_ne_zero hD)] with z hz
    rw [eval_gaussRescale] at hz
    have hdet : eval (gaussScale • z) D = (Matrix.of fun i j ↦ gaussScale * z (i, j)).det := by
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp [Matrix.mvPolynomialX]
    rw [hdet] at hz ⊢
    have hH := Matrix.norm_det_le_prod_sqrt (Matrix.of fun i j ↦ gaussScale * z (i, j))
    simp only [Matrix.of_apply] at hH
    have hpos := norm_pos_iff.2 hz
    have hprod : ∏ i, √(∑ j, ‖gaussScale * z (i, j)‖ ^ 2) ≠ 0 := (hpos.trans_le hH).ne'
    rw [← log_prod fun i _ ↦ Finset.prod_ne_zero_iff.1 hprod i (Finset.mem_univ i)]
    exact log_le_log hpos hH
  calc gaussLogMahler D ≤ ∫ z, ∑ i, r i z ∂complexGaussian (Fin N × Fin N) :=
        integral_mono_ae hlhs (integrable_finsetSum _ fun i _ ↦ (hrow i).1) hae
    _ = ∑ i, ∫ z, r i z ∂complexGaussian (Fin N × Fin N) :=
        integral_finsetSum _ fun i _ ↦ (hrow i).1
    _ ≤ ∑ _i : Fin N, B := Finset.sum_le_sum fun i _ ↦ (hrow i).2
    _ = N * B := by simp

end MvPolynomial

end
end IntervalSource107

-- Upstream file STForMathlib/RingTheory/MvPolynomial/ResultantLinear.lean
section IntervalSource108
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# Resultant forms in generic linear forms

The heights of a multiprojective variety (Rémond, LNM 1752, Ch. 7, §2.3) are those of its
resultant forms of index `(ε_{τ 1}, …, ε_{τ r})`, in generic linear forms `U_l` of the blocks
`τ l` (`MvPolynomial.linIndex`). Only the number of forms in each block matters.

For `n = deg H_I` generic linear forms with `β_i` of them in the block `i`, the iterated
differences `Δ_{ε_{τ 1}} ⋯ Δ_{ε_{τ n}} H_I` are the constant `∏_i β_i! [T^β] H_I`, the
multidegree `d_β(I)` (`MvPolynomial.diffPoly_linIndex_coeff_zero`). So by Prop. 3.4 the degree of
`res_{(δ, ε_{τ 1}, …, ε_{τ n})}(I)` in the coefficients of its first form is `d_β(I)`
(`MvPolynomial.exists_isWeightedHomogeneous_resForm_leftIndex_linIndex`).

## Main definitions

* `MvPolynomial.linIndex`: the index of generic linear forms in the blocks `τ l`.
* `MvPolynomial.formCount`: the number of forms in each block.
-/



open Finset

namespace MvPolynomial

section Linear

variable {ι κ : Type*} [DecidableEq ι]

/-- The index `(ε_{τ l})_l` of generic linear forms `U_l` in the blocks `τ l`. -/
def linIndex (τ : κ → ι) : κ → ι → ℕ := fun l ↦ Pi.single (τ l) 1

/-- The number of `l ∈ s` with `τ l = i`, as a multidegree. -/
noncomputable def formCount (τ : κ → ι) (s : Finset κ) : ι →₀ ℕ :=
  ∑ l ∈ s, Finsupp.single (τ l) 1

theorem formCount_apply (τ : κ → ι) (s : Finset κ) (i : ι) :
    formCount τ s i = #{l ∈ s | τ l = i} := by
  classical
  simp [formCount, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]

omit [DecidableEq ι] in
theorem degree_formCount (τ : κ → ι) (s : Finset κ) : (formCount τ s).degree = #s := by
  simp [formCount, map_sum, Finsupp.degree_single]

/-- **Iterated differences in linear directions**: for `deg P ≤ |β| + #s`,
`β! [T^β] Δ_{ε_{τ l}, l ∈ s} P = (β + γ)! [T^{β + γ}] P`, with `γ = formCount τ s`. -/
theorem prod_factorial_mul_coeff_diffPoly [Fintype ι] (τ : κ → ι) (s : Finset κ)
    (P : MvPolynomial ι ℚ) (β : ι →₀ ℕ) (hP : P.totalDegree ≤ β.degree + #s) :
    (∏ i, ((β i).factorial : ℚ)) * (diffPoly (linIndex τ) s P).coeff β =
      (∏ i, (((β + formCount τ s) i).factorial : ℚ)) * P.coeff (β + formCount τ s) := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty => simp [formCount]
  | insert a s ha ih =>
    rw [diffPoly_insert _ ha]
    set Q := P - shiftPoly (linIndex τ a) P
    have hQ : Q.totalDegree ≤ β.degree + #s := by
      have : Q.totalDegree ≤ P.totalDegree - 1 := totalDegree_sub_shiftPoly_le _ P
      rw [card_insert_of_notMem ha] at hP
      omega
    rw [ih Q hQ]
    have hdeg : P.totalDegree - 1 ≤ (β + formCount τ s).degree := by
      rw [map_add, degree_formCount]
      rw [card_insert_of_notMem ha] at hP
      omega
    have hcoeff : Q.coeff (β + formCount τ s) =
        P.coeff (β + formCount τ s + Finsupp.single (τ a) 1) *
          ((β + formCount τ s) (τ a) + 1) := by
      rw [coeff_sub_shiftPoly _ P hdeg, Finset.sum_eq_single (τ a)]
      · simp [linIndex]
      · intro i _ hi
        simp [linIndex, hi]
      · simp
    have hγ : β + formCount τ (insert a s) = β + formCount τ s + Finsupp.single (τ a) 1 := by
      rw [formCount, sum_insert ha, ← formCount]
      abel
    rw [hcoeff, hγ, prod_factorial_add_single]
    ring

/-- `Δ_{ε_{τ 1}} ⋯ Δ_{ε_{τ n}} H = ∏_i β_i! [T^β] H` for `deg H ≤ n`, with `β` the number of
forms in each block. -/
theorem diffPoly_linIndex_coeff_zero [Fintype ι] [Fintype κ] (τ : κ → ι) (P : MvPolynomial ι ℚ)
    (hP : P.totalDegree ≤ Fintype.card κ) :
    (diffPoly (linIndex τ) univ P).coeff 0 =
      (∏ i, ((formCount τ univ i).factorial : ℚ)) * P.coeff (formCount τ univ) := by
  have := prod_factorial_mul_coeff_diffPoly τ univ P 0 (by simpa using hP)
  simpa using this

end Linear

section Degree

universe u

variable {σ ι : Type u} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι}
  {K : Type u} [Field K] {κ : Type u} [Fintype κ]

/-- **The degree of a resultant form in its first form** (Rémond, LNM 1752, Ch. 5, Prop. 3.4):
with the other forms linear, `β_i` of them in the block `i` and `|β| = deg H_I`,
`res_{(δ, ε_{τ 1}, …)}(I)` has degree `d_β(I)` in the coefficients of the first form. -/
theorem exists_isWeightedHomogeneous_resForm_leftIndex_linIndex (hb : Function.Surjective b)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsWeightedHomogeneous (multiWeight b)) (τ : κ → ι)
    (hdim : (hilbertPoly b I).totalDegree ≤ Fintype.card κ) (δ : ι → ℕ) :
    ∃ D : ℕ, (D : ℚ) = multidegree b I (formCount τ univ) ∧
      IsWeightedHomogeneous (groupWeight b (leftIndex δ (linIndex τ)) none)
        (resForm b K (leftIndex δ (linIndex τ)) I) D := by
  classical
  obtain ⟨D, hD, hhom⟩ := exists_isWeightedHomogeneous_resForm (K := K)
    (d := leftIndex δ (linIndex τ)) hb none hI (by rw [Fintype.card_option]; omega)
  refine ⟨D, ?_, hhom⟩
  rw [hD, diffPoly_erase_none, multidegree]
  exact diffPoly_linIndex_coeff_zero τ _ hdim

end Degree

end MvPolynomial

end
end IntervalSource108

-- Upstream file STForMathlib/RingTheory/MvPolynomial/ResultantReindex.lean
section IntervalSource109
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# Reindexing resultant forms

The resultant form `res_d(I)` does not depend on how the generic forms are numbered: for
`f : κ' ≃ κ`, renaming the coefficients of `res_{d ∘ f}(I)` along `f` gives `res_d(I)` up to a
unit (`MvPolynomial.associated_reindexEquiv_resForm`). The proof is the base change of the
pieces along the isomorphism `K[d ∘ f] ≃ K[d]`, a trivial localization.
-/



namespace MvPolynomial

universe u

variable {σ ι : Type u} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι}
  {K : Type u} [Field K] {κ κ' : Type u} [Finite κ]

/-- **Reindexing the generic forms** along `f : κ' ≃ κ`: `res_d(I)` is the image of
`res_{d ∘ f}(I)` up to a unit, for `deg H_I + 1 ≤ #κ`. -/
theorem associated_reindexEquiv_resForm (f : κ' ≃ κ) (d : κ → ι → ℕ)
    (hb : Function.Surjective b) {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsWeightedHomogeneous (multiWeight b))
    (hdim : (hilbertPoly b I).totalDegree + 1 ≤ Nat.card κ) :
    Associated (reindexEquiv b K f d (resForm b K (d ∘ f) I)) (resForm b K d I) := by
  have := Finite.of_equiv _ f.symm
  set e := reindexEquiv b K f d
  have : IsLocalization (⊥ : Submonoid (MvPolynomial (GenericVar b (d ∘ f)) K))
      (MvPolynomial (GenericVar b (d ∘ f)) K) := IsLocalization.of_le_isUnit bot_le
  have hloc := IsLocalization.isLocalization_of_base_ringEquiv ⊥
    (MvPolynomial (GenericVar b (d ∘ f)) K) e
  let : Algebra (MvPolynomial (GenericVar b d) K) (MvPolynomial (GenericVar b (d ∘ f)) K) :=
    ((RingHom.id (MvPolynomial (GenericVar b (d ∘ f)) K)).comp e.symm.toRingHom).toAlgebra
  have halg : ∀ p, algebraMap (MvPolynomial (GenericVar b d) K)
      (MvPolynomial (GenericVar b (d ∘ f)) K) p = e.symm p := fun _ ↦ rfl
  have hS : (⊥ : Submonoid (MvPolynomial (GenericVar b (d ∘ f)) K)).map e ≤ nonZeroDivisors _ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, Submonoid.mem_bot] at hx
    subst hx
    rw [map_one]
    exact one_mem _
  have hG : (genericIdeal K b d I).map (map (algebraMap (MvPolynomial (GenericVar b d) K)
      (MvPolynomial (GenericVar b (d ∘ f)) K))) = genericIdeal K b (d ∘ f) I := by
    rw [← map_reindexEquiv_genericIdeal f d, Ideal.map_map]
    convert Ideal.map_id _
    refine RingHom.ext fun p ↦ ?_
    rw [RingHom.comp_apply, map_map, RingHom.id_apply]
    convert map_id p
    exact RingHom.ext fun x ↦ e.symm_apply_eq.mpr rfl
  have hdim' : (hilbertPoly b I).totalDegree + 1 ≤ Nat.card κ' := by
    rwa [Nat.card_congr f]
  obtain ⟨⟨k₀, hk₀⟩, -⟩ := associated_resForm_prod (d := d) hb hI hdim
  obtain ⟨⟨k₁, hk₁⟩, -⟩ := associated_resForm_prod (d := d ∘ f) hb hI hdim'
  set k := k₀ ⊔ k₁
  have h0 := hk₀ k le_sup_left
  have hann : Module.annihilator (MvPolynomial (GenericVar b d) K) (genPiece b K d I k) ≠ ⊥ :=
    fun h ↦ resForm_ne_zero hb hI hdim
      (h0.symm.eq_zero_iff.mpr (Module.charForm_of_annihilator_eq_bot h))
  have hbc := gradedPiece.isBaseChange (R' := MvPolynomial (GenericVar b (d ∘ f)) K)
    (genericIdeal K b d I) (isWeightedHomogeneous_genericIdeal hI) k
  have eq : gradedPiece b ((genericIdeal K b d I).map (map (algebraMap
      (MvPolynomial (GenericVar b d) K) (MvPolynomial (GenericVar b (d ∘ f)) K)))) k
      ≃ₗ[MvPolynomial (GenericVar b (d ∘ f)) K] genPiece b K (d ∘ f) I k :=
    Submodule.quotEquivOfEq _ _ (by rw [hG])
  have hassoc := Module.associated_charForm_of_isBaseChange _ hS
    (hbc.comp (IsBaseChange.ofEquiv eq)) hann
  have h1 : Associated (resForm b K (d ∘ f) I) (e.symm (resForm b K d I)) :=
    (hk₁ k le_sup_right).symm.trans (hassoc.trans (h0.map e.symm.toRingHom))
  simpa using h1.map e.toRingHom

end MvPolynomial

end
end IntervalSource109

-- Upstream file STForMathlib/NumberTheory/Height/LinearHeight.lean
section IntervalSource110
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






/-!
# Heights of resultant forms: reindexing and components

* `MvPolynomial.gaussHeight_resForm_comp`: the height of `α res_d(I)` does not depend on the
  numbering of the generic forms.
* `MvPolynomial.gaussHeight_resForm_linIndex_congr`: for generic linear forms, it only depends on
  the number of forms in each block.
* `MvPolynomial.exists_gaussHeight_resForm_eq_sum`: **Rémond's Thm 3.3 for heights**,
  `h(α res_d(I)) = ∑_𝔭 ℓ_𝔭(I) h(α res_d(𝔭))` over the components of `I` of dimension `r - 1`.
-/



open Finset Height

namespace MvPolynomial

universe u

variable {σ ι : Type u} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι}
  {K : Type u} [Field K] [AdmissibleAbsValues K] {κ κ' : Type u} [Fintype κ] [Fintype κ']

/-- Heights of resultant forms do not depend on the numbering of the generic forms. -/
theorem gaussHeight_resForm_comp (hK : ArchEmbedded K) (f : κ' ≃ κ) (d : κ → ι → ℕ)
    (hb : Function.Surjective b) {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsWeightedHomogeneous (multiWeight b))
    (hdim : (hilbertPoly b I).totalDegree + 1 ≤ Nat.card κ) :
    gaussHeight remodelWeight (resForm b K (d ∘ f) I) =
      gaussHeight remodelWeight (resForm b K d I) := by
  rw [← gaussHeight_of_associated hK remodelWeight_ne_zero
    (associated_reindexEquiv_resForm f d hb hI hdim)]
  have h : reindexEquiv b K f d (resForm b K (d ∘ f) I) =
      rename (Equiv.sigmaCongrLeft f (β := fun l ↦ blockMonomials b (d l)))
        (resForm b K (d ∘ f) I) := rfl
  have hw : ∀ v : GenericVar b (d ∘ f), remodelWeight (b := b) (d := d)
      (Equiv.sigmaCongrLeft f (β := fun l ↦ blockMonomials b (d l)) v) = remodelWeight v := by
    intro v
    unfold remodelWeight
    rfl
  rw [h]
  exact (gaussHeight_rename _ hw _).symm

/-- For generic linear forms, heights of resultant forms only depend on the number of forms in
each block. -/
theorem gaussHeight_resForm_linIndex_congr (hK : ArchEmbedded K) {τ : κ → ι} {τ' : κ' → ι}
    (h : formCount τ univ = formCount τ' univ) (hb : Function.Surjective b)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsWeightedHomogeneous (multiWeight b))
    (hdim : (hilbertPoly b I).totalDegree + 1 ≤ Fintype.card κ) :
    gaussHeight remodelWeight (resForm b K (linIndex τ') I) =
      gaussHeight remodelWeight (resForm b K (linIndex τ) I) := by
  classical
  have hfib : ∀ i, {l' // τ' l' = i} ≃ {l // τ l = i} := fun i ↦ Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype, Fintype.card_subtype, ← formCount_apply, ← formCount_apply, h])
  have hf : linIndex τ ∘ Equiv.ofFiberEquiv hfib = linIndex τ' := _root_.funext fun l' ↦ by
    simp only [Function.comp_apply, linIndex, Equiv.ofFiberEquiv_map]
  rw [← hf]
  exact gaussHeight_resForm_comp hK _ _ hb hI (by rwa [Nat.card_eq_fintype_card])

/-- **Rémond's Thm 3.3 for heights**: `h(α res_d(I)) = ∑_𝔭 ℓ_𝔭(I) h(α res_d(𝔭))`, over the
relevant multihomogeneous primes `𝔭 ⊇ I` with `deg H_𝔭 = r - 1`. -/
theorem exists_gaussHeight_resForm_eq_sum (hK : ArchEmbedded K) (d : κ → ι → ℕ)
    (hb : Function.Surjective b) {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsWeightedHomogeneous (multiWeight b))
    (hdim : (hilbertPoly b I).totalDegree + 1 ≤ Nat.card κ) :
    ∃ (S : Finset (Ideal (MvPolynomial σ K))) (ℓ : Ideal (MvPolynomial σ K) → ℕ),
      (∀ 𝔭, 𝔭 ∈ S ↔ 𝔭.IsPrime ∧ 𝔭.IsWeightedHomogeneous (multiWeight b) ∧ I ≤ 𝔭 ∧
        ¬irrelevantIdeal K b ≤ 𝔭 ∧ (hilbertPoly b 𝔭).totalDegree + 1 = Nat.card κ) ∧
      (∀ 𝔭 ∈ S, ∀ [𝔭.IsPrime], Ideal.localLength 𝔭 I = ℓ 𝔭) ∧
      gaussHeight remodelWeight (resForm b K d I) =
        ∑ 𝔭 ∈ S, (ℓ 𝔭 : ℝ) * gaussHeight remodelWeight (resForm b K d 𝔭) := by
  obtain ⟨-, S, ℓ, hS, hℓ, hassoc⟩ := associated_resForm_prod (d := d) hb hI hdim
  have hne : ∀ 𝔭 ∈ S, resForm b K d 𝔭 ≠ 0 := fun 𝔭 h𝔭 ↦ by
    obtain ⟨_, h𝔭h, -, -, h𝔭d⟩ := (hS 𝔭).mp h𝔭
    exact resForm_ne_zero hb h𝔭h h𝔭d.le
  refine ⟨S, ℓ, hS, hℓ, ?_⟩
  rw [gaussHeight_of_associated hK remodelWeight_ne_zero hassoc,
    gaussHeight_prod hK remodelWeight_ne_zero _ fun 𝔭 h𝔭 ↦ pow_ne_zero _ (hne 𝔭 h𝔭)]
  exact sum_congr rfl fun 𝔭 h𝔭 ↦ gaussHeight_pow hK remodelWeight_ne_zero (hne 𝔭 h𝔭) _

end MvPolynomial

end
end IntervalSource110

-- Upstream file STForMathlib/NumberTheory/Height/SpaceHeight.lean
section IntervalSource111
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/







/-!
# The heights of the whole space

By Rémond's Lemma 3.7 (`MvPolynomial.associated_resForm_bot`), the resultant forms of
`ℙ = ℙ^{n_1} × ⋯ × ℙ^{n_q}` in generic linear forms are units or the determinants of generic
`(n_j + 1) × (n_j + 1)` matrices. Their coefficients are integers, so the nonarchimedean places
contribute at most `0`, and each archimedean place `log M(det)`. Hence
`h(α res(ℙ)) ≤ [K : ℚ] log M(det_{n_j + 1})` (`MvPolynomial.gaussHeight_resForm_bot_le`), with
the Gaussian Mahler measure `MvPolynomial.detLogMahler` of the generic determinant, and
`h(α res(ℙ)) = 0` in the degenerate cases (`MvPolynomial.gaussHeight_resForm_bot_eq_zero`).
Numerically, `log M(det_N) ≤ N (log (2N) / 2 + 2)` (`MvPolynomial.detLogMahler_le`). (Rémond
computes these heights exactly, LNM 1752, Ch. 7, Cor. 2.4.)
-/



open Finset Height Height.AdmissibleAbsValues Real

namespace MvPolynomial

/-- `log M(det (x_{ij}))`: the Gaussian Mahler measure of the generic `N × N` determinant. -/
noncomputable def detLogMahler (N : ℕ) : ℝ :=
  gaussLogMahler (Matrix.mvPolynomialX (Fin N) (Fin N) ℂ).det

/-- `log M(det_N) ≤ N (log (2N) / 2 + 2)`, by Hadamard's inequality. -/
theorem detLogMahler_le (N : ℕ) : detLogMahler N ≤ N * (log (2 * N) / 2 + 2) :=
  gaussLogMahler_det_mvPolynomialX_le N

theorem scaleVars_one {τ : Type*} (P : MvPolynomial τ ℂ) : scaleVars (fun _ ↦ 1) P = P := by
  change aeval (fun t ↦ C 1 * X t) P = P
  simp only [map_one, one_mul]
  exact aeval_X_left_apply P

theorem map_det_mvPolynomialX {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (N : ℕ) :
    map f (Matrix.mvPolynomialX (Fin N) (Fin N) R).det =
      (Matrix.mvPolynomialX (Fin N) (Fin N) S).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.mvPolynomialX]

section Det

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] [DecidableEq σ] {b : σ → ι}
  {κ : Type*} {d : κ → ι → ℕ} {τ : κ → ι}

/-- The coefficients of the generic linear forms of the block `j`, as the variables of a generic
`N × N` determinant. -/
noncomputable def detVar (hd : ∀ l, d l = Pi.single (τ l) 1) {j : ι}
    (e : {s // b s = j} ≃ {l // τ l = j}) {N : ℕ} (f : {s // b s = j} ≃ Fin N) :
    Fin N × Fin N → GenericVar b d :=
  fun p ↦ linVar hd (e (f.symm p.1)) (f.symm p.2 : σ)
    ((f.symm p.2).2.trans (e (f.symm p.1)).2.symm)

omit [DecidableEq σ] in
theorem detVar_injective (hd : ∀ l, d l = Pi.single (τ l) 1) {j : ι}
    (e : {s // b s = j} ≃ {l // τ l = j}) {N : ℕ} (f : {s // b s = j} ≃ Fin N) :
    Function.Injective (detVar hd e f) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  simp only [detVar, linVar, Sigma.mk.inj_iff] at h
  obtain ⟨h1, h2⟩ := h
  have hi : i = i' := f.symm.injective (e.injective (Subtype.ext h1))
  subst hi
  have h3 := Finsupp.single_left_injective one_ne_zero (congrArg Subtype.val (eq_of_heq h2))
  rw [Prod.mk.injEq]
  exact ⟨rfl, f.symm.injective (Subtype.ext h3)⟩

theorem det_linMatrix_eq (K : Type*) [CommRing K] (hd : ∀ l, d l = Pi.single (τ l) 1) {j : ι}
    (e : {s // b s = j} ≃ {l // τ l = j}) {N : ℕ} (f : {s // b s = j} ≃ Fin N) :
    (linMatrix K hd e).det =
      rename (detVar hd e f) (Matrix.mvPolynomialX (Fin N) (Fin N) K).det := by
  rw [← Matrix.det_submatrix_equiv_self f.symm (linMatrix K hd e), AlgHom.map_det]
  congr 1
  ext i i'
  simp [linMatrix, Matrix.mvPolynomialX, detVar]

end Det

section Height

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] [DecidableEq σ] {b : σ → ι}
  {κ : Type*} [Fintype κ] {d : κ → ι → ℕ} {τ : κ → ι}
  {K : Type*} [Field K] [AdmissibleAbsValues K]

/-- **The height of a generic determinant**: `h(α det(u^{(l)}_t)) ≤ [K : ℚ] log M(det_N)`. -/
theorem gaussHeight_det_linMatrix_le (hK : ArchEmbedded K) (hd : ∀ l, d l = Pi.single (τ l) 1)
    {j : ι} (e : {s // b s = j} ≃ {l // τ l = j}) :
    gaussHeight remodelWeight (linMatrix K hd e).det ≤
      totalWeight K * detLogMahler (Fintype.card {s // b s = j}) := by
  set N := Fintype.card {s // b s = j}
  set f := Fintype.equivFin {s // b s = j}
  set g := detVar hd e f
  have hg := detVar_injective hd e f
  rw [det_linMatrix_eq K hd e f]
  set P := (Matrix.mvPolynomialX (Fin N) (Fin N) K).det
  have hP : rename g P ≠ 0 := fun h ↦ Matrix.det_mvPolynomialX_ne_zero (Fin N) K
    (rename_injective g hg (by rw [h, map_zero]))
  have hw : ∀ p, remodelWeight (g p) = 1 := fun p ↦ by
    simp only [g, detVar, linVar, remodelWeight, blockMultinomial]
    rw [Finset.prod_eq_one fun i _ ↦ by
      rw [Finsupp.single_eq_pi_single]
      exact Nat.multinomial_single _ _ _]
    simp
  have harch : ∀ v ∈ archAbsVal (K := K),
      archMahler remodelWeight v (rename g P) = exp (detLogMahler N) := fun v hv ↦ by
    have h := hK v hv
    rw [archMahler_of h, map_rename, scaleVars_rename g (w := fun p ↦ remodelWeight (g p))
      (fun _ ↦ rfl), _root_.funext hw, scaleVars_one, gaussLogMahler_rename hg, map_det_mvPolynomialX]
    rfl
  have hnon : ∀ v : nonarchAbsVal (K := K), maxNorm v.val (rename g P) ≤ 1 := fun v ↦ by
    have hPZ : P = map (Int.castRingHom K) (Matrix.mvPolynomialX (Fin N) (Fin N) ℤ).det :=
      (map_det_mvPolynomialX _ N).symm
    rw [maxNorm_rename hg, hPZ]
    refine maxNorm_le zero_le_one fun m ↦ ?_
    rw [coeff_map, eq_intCast]
    exact (isNonarchimedean _ v.2).apply_intCast_le_one (map_zero_le v.val 1) (map_one v.val)
      (map_neg_eq_map v.val)
  have hfin : ∏ᶠ v : nonarchAbsVal (K := K), maxNorm v.val (rename g P) ≤ 1 := by
    rw [← finprod_one (α := nonarchAbsVal (K := K))]
    exact finprod_le_finprod₀ (hasFiniteMulSupport_maxNorm hP) (fun v ↦ maxNorm_nonneg _)
      (by fun_prop) hnon
  unfold gaussHeight
  split_ifs with h0
  · exact absurd h0 hP
  rw [Multiset.map_congr rfl harch, Multiset.map_const', Multiset.prod_replicate]
  calc log (exp (detLogMahler N) ^ archAbsVal.card *
        ∏ᶠ v : nonarchAbsVal (K := K), maxNorm v.val (rename g P))
      ≤ log (exp (detLogMahler N) ^ archAbsVal.card) :=
        log_le_log (mul_pos (pow_pos (exp_pos _) _) (finprod_maxNorm_pos hP))
          (mul_le_of_le_one_right (pow_pos (exp_pos _) _).le hfin)
    _ = totalWeight K * detLogMahler N := by
        rw [log_pow, log_exp, totalWeight]

theorem gaussHeight_of_isUnit {w : κ → ℂ} {F : MvPolynomial κ K} (hK : ArchEmbedded K)
    (hw : ∀ t, w t ≠ 0) (hF : IsUnit F) : gaussHeight w F = 0 := by
  rw [gaussHeight_of_associated hK hw (associated_one_iff_isUnit.2 hF), gaussHeight_one]

end Height

section Main

universe u

variable {σ ι : Type u} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι}
  {K : Type u} [Field K] [AdmissibleAbsValues K] {κ : Type u} [Fintype κ]
  {d : κ → ι → ℕ} {τ : κ → ι}

/-- **The height of `ℙ`**: with generic linear forms, `n_i` in the block `i ≠ j` and `n_j + 1`
in the block `j`, `h(α res(ℙ)) ≤ [K : ℚ] log M(det_{n_j + 1})`. -/
theorem gaussHeight_resForm_bot_le (hK : ArchEmbedded K) (hb : Function.Surjective b)
    (hd : ∀ l, d l = Pi.single (τ l) 1) {j : ι} (e : {s // b s = j} ≃ {l // τ l = j})
    (hcard : ∀ i ≠ j, #{l | τ l = i} + 1 = #{s | b s = i}) :
    gaussHeight remodelWeight (resForm b K d ⊥) ≤
      totalWeight K * detLogMahler (Fintype.card {s // b s = j}) := by
  classical
  rw [gaussHeight_of_associated hK remodelWeight_ne_zero (associated_resForm_bot hb hd e hcard)]
  exact gaussHeight_det_linMatrix_le hK hd e

/-- In the degenerate distributions of the linear forms, `h(α res(ℙ)) = 0`. -/
theorem gaussHeight_resForm_bot_eq_zero [DecidableEq κ] (hK : ArchEmbedded K)
    (hb : Function.Surjective b) (hd : ∀ l, d l = Pi.single (τ l) 1)
    (hκ : ∑ i, (#{s | b s = i} - 1) + 1 ≤ Fintype.card κ)
    (h : ∀ l₀, ∃ i, #{s | b s = i} ≤ #{l ∈ Finset.univ.erase l₀ | τ l = i}) :
    gaussHeight remodelWeight (resForm b K d ⊥) = 0 :=
  gaussHeight_of_isUnit hK remodelWeight_ne_zero (isUnit_resForm_bot hb hd hκ h)

end Main

end MvPolynomial

end
end IntervalSource111

-- Upstream file QuantitativeSubspace/ResultantHeights.lean
section IntervalSource112
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/







/-!
# Heights of resultant forms satisfy the interface

The heights `h_β(𝔮)` of LNM 1752, Ch. 7, §2.3, with the Gaussian Mahler measure at the
archimedean places (`MvPolynomial.gaussHeight`): `h_β(𝔮)` is the height of `α res(𝔮)`, the
resultant form of `𝔮` in `|β|` generic linear forms, `β_i` of them in the block `i`
(`MvPolynomial.resHeight`). They form a `MvPolynomial.MultiprojectiveHeight`
(`MvPolynomial.resultantHeight`) over every field whose archimedean absolute values come from
complex embeddings, e.g. number fields (`MvPolynomial.archEmbedded_of_numberField`):

* nonnegativity is the product formula and `|f_m| ≤ M(f)` (`MvPolynomial.gaussHeight_nonneg`);
* `h(ℙ) ≤ [K : ℚ] log M(det_{n_l + 1})` (`MvPolynomial.gaussHeight_resForm_bot_le`), so
  `botBound n = log M(det_{n + 1}) ≤ (n + 1)(log (2(n + 1)) / 2 + 2)`
  (`MvPolynomial.resultantHeight_botBound_le`);
* the intersection inequality is `MvPolynomial.gaussHeight_resForm_sup_le` (Rémond's Thm 3.4 with
  Cor. 3.6, via Thm 2.2), split over the components by Thm 3.3
  (`MvPolynomial.resHeight_eq_cycleHeight`). The degree in the first form is the multidegree
  (`MvPolynomial.exists_isWeightedHomogeneous_resForm_leftIndex_linIndex`);
* the point bound is `MvPolynomial.logHeight_mul_le_gaussHeight_resForm`, transported to the
  heights `h_β` by the same reindexing (`MvPolynomial.logHeight_mul_le_cycleHeight`).
-/



open Finset Height Height.AdmissibleAbsValues

namespace MvPolynomial

variable {σ ι K : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [Field K]

/-- The `|β|` generic linear forms of the heights of index `β`: `β_i` forms in the block `i`. -/
abbrev LinForms (β : ι →₀ ℕ) : Type := Σ i, Fin (β i)

omit [DecidableEq ι] in
theorem formCount_linForms (β : ι →₀ ℕ) :
    formCount (Sigma.fst : LinForms β → ι) univ = β := by
  ext i
  classical
  simp [formCount, Fintype.sum_sigma]

omit [DecidableEq ι] in
theorem card_linForms (β : ι →₀ ℕ) : Fintype.card (LinForms β) = β.degree := by
  rw [Fintype.card_sigma, Finsupp.degree_eq_sum]
  simp

omit [Fintype ι] [DecidableEq ι] in
theorem formCount_option {κ : Type*} [Fintype κ] (τ : κ → ι) (i : ι) :
    formCount (fun y : Option κ ↦ y.elim i τ) univ = formCount τ univ + Finsupp.single i 1 := by
  simp [formCount, Fintype.sum_option, add_comm]

omit [Fintype σ] [Fintype ι] in
theorem leftIndex_single_linIndex {κ : Type*} (τ : κ → ι) (i : ι) :
    leftIndex (Pi.single i 1) (linIndex τ) = linIndex fun y : Option κ ↦ y.elim i τ := by
  funext y
  cases y <;> rfl

variable [AdmissibleAbsValues K]

variable (b : σ → ι) in
/-- **The height `h_β(𝔮)`** of LNM 1752, Ch. 7, §2.3: the height of `α res(𝔮)`, the resultant form
of `𝔮` in `|β|` generic linear forms, `β_i` of them in the block `i`. -/
noncomputable def resHeight (𝔮 : Ideal (MvPolynomial σ K)) (β : ι →₀ ℕ) : ℝ :=
  gaussHeight remodelWeight (resForm b K (linIndex (Sigma.fst : LinForms β → ι)) 𝔮)

variable {b : σ → ι}

/-- **The height of a cycle is that of its resultant form** (Rémond's Thm 3.3): for
`dim V(J) < |β|`, `h(α res_β(J)) = ∑_𝔮 ℓ_𝔮(J) h_β(𝔮)` over the components of dimension
`|β| - 1`. -/
theorem resHeight_eq_cycleHeight (hK : ArchEmbedded K) (hb : Function.Surjective b)
    {J : Ideal (MvPolynomial σ K)} (hJ : J.IsWeightedHomogeneous (multiWeight b)) {β : ι →₀ ℕ}
    (hdim : (hilbertPoly b J).totalDegree + 1 ≤ β.degree) :
    resHeight b J β = cycleHeight b (resHeight b) J β := by
  have hcard : Nat.card (LinForms β) = β.degree := by
    rw [Nat.card_eq_fintype_card, card_linForms]
  obtain ⟨S, ℓ, hS, hℓ, hsum⟩ := exists_gaussHeight_resForm_eq_sum hK
    (linIndex (Sigma.fst : LinForms β → ι)) hb hJ (hcard ▸ hdim)
  rw [hcard] at hS
  have hSc : S = components b J (β.degree - 1) := by
    ext 𝔭
    rw [hS, mem_components]
    constructor
    · rintro ⟨h𝔭p, h𝔭h, hJ𝔭, hm, hdeg⟩
      have hne := hilbertPoly_ne_zero_of_not_le hb h𝔭h hm
      refine ⟨⟨⟨h𝔭p, hJ𝔭⟩, fun 𝔮 h𝔮 h𝔮𝔭 ↦ ?_⟩, hne, by omega⟩
      have := h𝔮.1
      obtain ⟨𝔮', h𝔮', h𝔮'𝔮⟩ := Ideal.exists_minimalPrimes_le h𝔮.2
      have := h𝔮'.1.1
      have h𝔮'h := hJ.of_mem_minimalPrimes h𝔮'
      by_cases heq : 𝔮' = 𝔭
      · exact heq ▸ h𝔮'𝔮
      have hlt : 𝔮' < 𝔭 := lt_of_le_of_ne (h𝔮'𝔮.trans h𝔮𝔭) heq
      have h1 := totalDegree_hilbertPoly_lt_of_lt hb h𝔮'h h𝔭h hlt hne
      have h2 := totalDegree_hilbertPoly_le_of_le hb hJ h𝔮'h h𝔮'.1.2
      omega
    · rintro ⟨h𝔭J, hne, hdeg⟩
      have := h𝔭J.1.1
      have h𝔭h := hJ.of_mem_minimalPrimes h𝔭J
      exact ⟨this, h𝔭h, h𝔭J.1.2, fun hm ↦ hne (hilbertPoly_eq_zero_of_le hb h𝔭h hm),
        by omega⟩
  rw [resHeight, hsum, cycleHeight, ← hSc]
  refine sum_congr rfl fun 𝔭 h𝔭 ↦ ?_
  have : 𝔭.IsPrime := ((hS 𝔭).1 h𝔭).1
  rw [primeMult_eq, hℓ 𝔭 h𝔭, ENat.toNat_natCast, resHeight]

omit [DecidableEq ι] [AdmissibleAbsValues K] in
theorem bombieriNorm_C [DecidableEq ι] (b : σ → ι) (v : AbsoluteValue K ℝ) {c : K} (hc : c ≠ 0) :
    bombieriNorm b v (C c : MvPolynomial σ K) = v c := by
  classical
  simp only [bombieriNorm, support_C, hc, ↓reduceIte, sum_singleton, coeff_zero_C]
  simp [blockMultinomial, Nat.multinomial, Real.sqrt_sq (v.nonneg c)]

/-- The polynomial height of a nonzero constant is `0` (the product formula). -/
theorem bombieriLogHeight_C (b : σ → ι) {c : K} (hc : c ≠ 0) :
    bombieriLogHeight b (C c : MvPolynomial σ K) = 0 := by
  have h : ∀ v : nonarchAbsVal (K := K), (⨆ m : (C c : MvPolynomial σ K).support,
      v.val ((C c : MvPolynomial σ K).coeff m)) = v.val c := fun v ↦ maxNorm_C (v := v.val) c
  rw [bombieriLogHeight_of_ne_zero b (C_ne_zero.2 hc),
    Multiset.map_congr rfl fun v _ ↦ bombieriNorm_C b v hc, finprod_congr h,
    product_formula hc, Real.log_one]

omit [Fintype σ] [Fintype ι] [AdmissibleAbsValues K] in
/-- A form of multidegree `0` is a constant. -/
theorem eq_C_of_isWeightedHomogeneous_zero {p : MvPolynomial σ K}
    (hp : IsWeightedHomogeneous (multiWeight b) p 0) : p = C (p.coeff 0) := by
  have hw : ∀ s, multiWeight b s ≠ 0 := fun s h ↦ by
    simpa [multiWeight] using congrFun h (b s)
  calc p = weightedHomogeneousComponent (multiWeight b) 0 p :=
        hp.weightedHomogeneousComponent_same.symm
    _ = C (p.coeff 0) := weightedHomogeneousComponent_zero p hw

/-- **The arithmetic intersection inequality for the heights `h_β`** (Rémond, LNM 1752, Ch. 7,
Thm 3.4 with Cor. 3.6): for a form `p` of multidegree `δ`, not a zero divisor modulo `J`, and
`|β| = dim V(J) ≥ 1`, `h_β(V(J) · div p) ≤ ∑_i δ_i h_{β + ε_i}(V(J)) + d_β(J) h_m(p)`. -/
theorem cycleHeight_resHeight_sup_le (hK : ArchEmbedded K) (hb : Function.Surjective b)
    {J : Ideal (MvPolynomial σ K)} (p : MvPolynomial σ K) (δ : ι → ℕ)
    (hJ : J.IsWeightedHomogeneous (multiWeight b)) (hp : IsWeightedHomogeneous (multiWeight b) p δ)
    (hcol : J.colon {p} = J) (β : ι →₀ ℕ) (h1 : 1 ≤ β.degree)
    (hβ : β.degree = (hilbertPoly b J).totalDegree) :
    cycleHeight b (resHeight b) (J ⊔ Ideal.span {p}) β ≤
      ∑ i, (δ i : ℝ) * cycleHeight b (resHeight b) J (β + Finsupp.single i 1) +
        (multidegree b J β : ℝ) * bombieriLogHeight b p := by
  have hnn : ∀ γ, 0 ≤ cycleHeight b (resHeight b) J γ := fun γ ↦
    sum_nonneg fun 𝔮 _ ↦ mul_nonneg (Nat.cast_nonneg _) (gaussHeight_resForm_nonneg hK _ _)
  have hp0 : p ≠ 0 := by
    rintro rfl
    have hJt : J = ⊤ := (Ideal.eq_top_iff_one J).2
      (hcol ▸ Submodule.mem_colon_singleton.2 (by simp))
    rw [hJt, hilbertPoly_top hb] at hβ
    simp at hβ
    omega
  obtain ⟨D, hD, hhom⟩ := exists_isWeightedHomogeneous_resForm_leftIndex_linIndex hb hJ
    (Sigma.fst : LinForms β → ι) (by rw [card_linForms]; omega) δ
  rw [formCount_linForms] at hD
  have hDnn : (0 : ℝ) ≤ multidegree b J β := by
    rw [← hD]
    positivity
  rcases eq_or_ne δ 0 with rfl | hδ
  · -- `p` is a nonzero constant, so `J + (p) = (1)`.
    have hpC := eq_C_of_isWeightedHomogeneous_zero hp
    have hc : p.coeff 0 ≠ 0 := fun h ↦ hp0 (by rw [hpC, h, map_zero])
    have hu : IsUnit p := hpC ▸ (isUnit_iff_ne_zero.2 hc).map C
    have htop : J ⊔ Ideal.span {p} = ⊤ :=
      eq_top_iff.2 ((Ideal.span_singleton_eq_top.2 hu).ge.trans le_sup_right)
    rw [htop, cycleHeight, components_top, sum_empty, hpC, bombieriLogHeight_C b hc]
    simp
  -- The main case: Thm 3.4 with Cor. 3.6 for the resultant forms, split over the components.
  have hne : Nonempty (LinForms β) :=
    Fintype.card_pos_iff.1 (by rw [card_linForms]; omega)
  have hdimJ : (hilbertPoly b J).totalDegree ≤ Fintype.card (LinForms β) := by
    rw [card_linForms]
    omega
  have key := gaussHeight_resForm_sup_le hK hb hJ hdimJ hδ hp hp0 hcol hhom
  have hJp : (J ⊔ Ideal.span {p}).IsWeightedHomogeneous (multiWeight b) :=
    hJ.sup (isWeightedHomogeneous_span fun x hx ↦ ⟨δ, (Set.mem_singleton_iff.mp hx) ▸ hp⟩)
  have hdimJp : (hilbertPoly b (J ⊔ Ideal.span {p})).totalDegree + 1 ≤ β.degree := by
    rw [hilbertPoly_sup_span_singleton_of_colon_eq hb hJ hp hp0 hcol]
    have := totalDegree_sub_shiftPoly_le δ (hilbertPoly b J)
    omega
  have hterm : ∀ i, gaussHeight remodelWeight (resForm b K
      (leftIndex (Pi.single i 1) (linIndex (Sigma.fst : LinForms β → ι))) J) =
        cycleHeight b (resHeight b) J (β + Finsupp.single i 1) := fun i ↦ by
    have hdeg : (hilbertPoly b J).totalDegree + 1 ≤ (β + Finsupp.single i 1).degree := by
      rw [map_add, Finsupp.degree_single]
      omega
    rw [leftIndex_single_linIndex, gaussHeight_resForm_linIndex_congr hK
      (τ := (Sigma.fst : LinForms (β + Finsupp.single i 1) → ι))
      (by rw [formCount_linForms, formCount_option, formCount_linForms]) hb hJ
      (by rw [card_linForms]; exact hdeg)]
    exact resHeight_eq_cycleHeight hK hb hJ hdeg
  rw [← resHeight_eq_cycleHeight hK hb hJp hdimJp]
  refine key.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [hterm i]]
  congr 2
  exact_mod_cast hD

/-- **The point bound** (Evertse 1995, §5, p. 247) for the heights `h_β`: if `V(J)` projects to
the point `P` in the block `h`, i.e. `J` contains the `P_s X_t - P_t X_s` (`b s = b t = h`), then
`h_{β + ε_h}(V(J)) ≥ d_β(V(J)) log H(P)`. -/
theorem logHeight_mul_le_cycleHeight (hK : ArchEmbedded K) (hb : Function.Surjective b)
    {J : Ideal (MvPolynomial σ K)} (hJ : J.IsWeightedHomogeneous (multiWeight b)) {h : ι}
    (P : σ → K) {s₀ : σ} (hs₀ : b s₀ = h) (hP₀ : P s₀ ≠ 0)
    (hPJ : ∀ s t, b s = h → b t = h → C (P s) * X t - C (P t) * X s ∈ J) (β : ι →₀ ℕ)
    (hβ : (hilbertPoly b J).totalDegree ≤ β.degree) :
    (multidegree b J β : ℝ) * Height.logHeight (fun t : {t // b t = h} ↦ P t) ≤
      cycleHeight b (resHeight b) J (β + Finsupp.single h 1) := by
  obtain ⟨D, hD, hhom⟩ := exists_isWeightedHomogeneous_resForm_leftIndex_linIndex hb hJ
    (Sigma.fst : LinForms β → ι) (by rw [card_linForms]; exact hβ) (Pi.single h 1)
  rw [formCount_linForms] at hD
  have hdeg : (hilbertPoly b J).totalDegree + 1 ≤ (β + Finsupp.single h 1).degree := by
    rw [map_add, Finsupp.degree_single]
    omega
  have hcard : (hilbertPoly b J).totalDegree + 1 ≤ Nat.card (Option (LinForms β)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, card_linForms]
    omega
  have key := logHeight_mul_le_gaussHeight_resForm hK hb hJ hcard rfl P hs₀ hP₀ hPJ hhom
  rw [leftIndex_single_linIndex, gaussHeight_resForm_linIndex_congr hK
    (τ := (Sigma.fst : LinForms (β + Finsupp.single h 1) → ι))
    (by rw [formCount_linForms, formCount_option, formCount_linForms]) hb hJ
    (by rw [card_linForms]; exact hdeg)] at key
  rw [← resHeight_eq_cycleHeight hK hb hJ hdeg]
  have hDR : (multidegree b J β : ℝ) = D := by
    rw [← hD]
    push_cast
    rfl
  rw [hDR]
  exact key

omit [Fintype ι] [Field K] [AdmissibleAbsValues K] in
theorem card_block [Finite ι] (hb : Function.Surjective b) (i : ι) :
    #{s | b s = i} = bottomType b i + 1 := by
  obtain ⟨s, hs⟩ := hb i
  have hpos : 0 < #{s | b s = i} := card_pos.2 ⟨s, by simp [hs]⟩
  have : bottomType b i = Nat.card {s // b s = i} - 1 := rfl
  rw [this, Nat.card_eq_fintype_card, Fintype.card_subtype]
  omega

omit [Fintype σ] in
theorem card_linForms_fiber (β : ι →₀ ℕ) (i : ι) :
    #{x : LinForms β | x.1 = i} = β i := by
  rw [← formCount_apply, formCount_linForms]

/-- **The height of `ℙ`** in the index `n + ε_l`: `h(ℙ) ≤ [K : ℚ] log M(det_{n_l + 1})`. -/
theorem resHeight_bot_single_le (hK : ArchEmbedded K) (hb : Function.Surjective b) (l : ι) :
    resHeight b (⊥ : Ideal (MvPolynomial σ K)) (bottomType b + Finsupp.single l 1) ≤
      totalWeight K * detLogMahler (bottomType b l + 1) := by
  classical
  set β := bottomType b + Finsupp.single l 1
  have hcl : Fintype.card {s // b s = l} = bottomType b l + 1 := by
    rw [Fintype.card_subtype, card_block hb]
  have hfib : ∀ i, #{x : LinForms β | x.1 = i} = bottomType b i + if i = l then 1 else 0 :=
    fun i ↦ by
      rw [card_linForms_fiber]
      by_cases hi : i = l <;> simp [β, hi]
  have e : {s // b s = l} ≃ {x : LinForms β // x.1 = l} := Fintype.equivOfCardEq (by
    rw [hcl, Fintype.card_subtype, hfib]
    simp)
  have h := gaussHeight_resForm_bot_le (K := K) hK hb (d := linIndex (Sigma.fst : LinForms β → ι))
    (fun _ ↦ rfl) e fun i hi ↦ by simp [hfib, card_block hb, hi]
  rwa [hcl] at h

/-- The other heights of `ℙ` vanish. -/
theorem resHeight_bot_of_ne (hK : ArchEmbedded K) (hb : Function.Surjective b) {β : ι →₀ ℕ}
    (hβ : β.degree = (bottomType b).degree + 1)
    (hne : ∀ l, β ≠ bottomType b + Finsupp.single l 1) :
    resHeight b (⊥ : Ideal (MvPolynomial σ K)) β = 0 := by
  have hsum : (bottomType b).degree = ∑ i, (#{s | b s = i} - 1) := by
    rw [Finsupp.degree_eq_sum]
    exact sum_congr rfl fun i _ ↦ by rw [card_block hb, Nat.add_sub_cancel]
  refine gaussHeight_resForm_bot_eq_zero hK hb (fun _ ↦ rfl)
    (by rw [card_linForms, hβ, hsum]) fun l₀ ↦ ?_
  by_contra! h
  have hle : ∀ i, β i ≤ (bottomType b + Finsupp.single l₀.1 1 : ι →₀ ℕ) i := fun i ↦ by
    have hi := h i
    rw [filter_erase] at hi
    rw [card_block hb] at hi
    have hf := card_linForms_fiber β i
    simp only [Finsupp.coe_add, Pi.add_apply]
    by_cases h0 : l₀.1 = i
    · rw [card_erase_of_mem (by simp [h0])] at hi
      have hi' : #{x : LinForms β | x.1 = i} - 1 < bottomType b i + 1 := by convert hi
      have : 0 < #{x : LinForms β | x.1 = i} := card_pos.2 ⟨l₀, by simp [h0]⟩
      rw [h0, Finsupp.single_eq_same]
      omega
    · rw [erase_eq_of_notMem (by simp [h0])] at hi
      have hi' : #{x : LinForms β | x.1 = i} < bottomType b i + 1 := by convert hi
      rw [Finsupp.single_eq_of_ne (Ne.symm h0)]
      omega
  have hdeg : β.degree = (bottomType b + Finsupp.single l₀.1 1).degree := by
    rw [hβ, map_add, Finsupp.degree_single]
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum] at hdeg
  have heq := (sum_eq_sum_iff_of_le fun i _ ↦ hle i).1 hdeg
  exact hne l₀.1 (Finsupp.ext fun i ↦ heq i (mem_univ i))

/-- **Rémond's heights**, with the Gaussian Mahler measure at the archimedean places, **form a
multiprojective height theory**, over every field whose archimedean absolute values come from
complex embeddings (e.g. number fields, `MvPolynomial.archEmbedded_of_numberField`). The bound
for `h(ℙ^n)` is `log M(det_{n + 1})`, the Gaussian Mahler measure of the generic
`(n + 1) × (n + 1)` determinant. -/
noncomputable def resultantHeight (hK : ArchEmbedded K) (hb : Function.Surjective b) :
    MultiprojectiveHeight (K := K) b where
  height := resHeight b
  height_nonneg _ _ _ _ _ := gaussHeight_resForm_nonneg hK _ _
  botBound n := detLogMahler (n + 1)
  height_bot_single_le l := resHeight_bot_single_le hK hb l
  height_bot_of_ne _ hβ hne := resHeight_bot_of_ne hK hb hβ hne
  cycleHeight_sup_le _ p δ hJ hp hcol β h1 hβ :=
    cycleHeight_resHeight_sup_le hK hb p δ hJ hp hcol β h1 hβ
  logHeight_mul_le_cycleHeight _ _ P _ hJ hs₀ hP₀ hPJ β hβ :=
    logHeight_mul_le_cycleHeight hK hb hJ P hs₀ hP₀ hPJ β hβ

/-- The bound for `h(ℙ^n)` is at most `(n + 1)(log (2(n + 1)) / 2 + 2)`. -/
theorem resultantHeight_botBound_le (hK : ArchEmbedded K) (hb : Function.Surjective b) (n : ℕ) :
    (resultantHeight hK hb).botBound n ≤ (n + 1 : ℕ) * (Real.log (2 * (n + 1 : ℕ)) / 2 + 2) :=
  detLogMahler_le (n + 1)

end MvPolynomial

end
end IntervalSource112

-- Upstream file QuantitativeSubspace/FormNonVanishing.lean
section IntervalSource113
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/








-- Used only inside proofs.





/-!
# EF13's non-vanishing result

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, Proposition 12.1 (= Evertse 1996, Lemma 26).

Let `P ≠ 0` over a number field `K` be multihomogeneous of degree `r_h` in the block `h` of
`n + 1` variables, `h < m`, with `r_h / r_{h+1} > m / ε`, and let `T_h` be the hyperplanes
`M_h(x) = 0`, `M_h ∈ K^{n+1}`, with `r_h h(M_h)` large against `h(P)` and `Σ r`. Let `y_h` be
`n` points spanning `T_h` over a field `E ⊇ K` of characteristic zero. Then there are integers
`|z_{hl}| ≤ n/ε + 1` and a derivative `P_i`, `Σ_h (Σ_l i_hl)/r_h ≤ 2mε`, that does not vanish at
the point `(Σ_l z_{hl} y_{hl})_h` of the grid.

This assembles Evertse's generalized Roth lemma (Q1.5, `formIndex_le_of_sq_lt_ratio`, applied over
`K` with Rémond's heights `resultantHeight`) with Bombieri–Gubler's passage from the index along
the forms to a non-vanishing derivative at a grid point (DA 5.5–5.6). The grid points live over
`E`, the forms over `K`: the index along the forms does not change under the extension
(`MvPolynomial.formIndex_map`).

EF13's hyperplanes are given by their Euclidean heights `H₂(T_h)`; by the duality theorem these
are the heights `H₂(M_h)` of their normal vectors (`Submodule.exists_normal_logHeight_le`, with
the comparison `h(M) ≥ h₂(M) - [K:ℚ] log √(n+1)` of the max and Euclidean norms).

## Main results

* `MvPolynomial.substFormInv_map`, `MvPolynomial.formIndex_map`: the index along the forms under a
  field extension.
* `MvPolynomial.exists_eval_hasseDeriv_ne_zero_of_logHeight`: EF13 Prop. 12.1.
* `Submodule.exists_normal_logHeight_le`: a hyperplane of `Kⁿ` as the kernel of a form whose
  height is at least that of the hyperplane, up to `[K:ℚ] log √n`.

This is milestone Q4.1c of `QuantitativeSubspace/README.md`.
-/



open Finset Height AdmissibleAbsValues Module

namespace MvPolynomial

/-! ### The index along the forms under a field extension -/

section Map

variable {K E : Type*} [Field K] [Field E] (f : K →+* E) {κ ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The change of coordinates solving `M_h = X_{h,i₀(h)}` commutes with extending the scalars. -/
theorem substFormInv_map (i₀ : κ → ι) (M : κ → ι → K) (P : MvPolynomial (κ × ι) K) :
    substFormInv i₀ (fun h i ↦ f (M h i)) (P.map f) = (substFormInv i₀ M P).map f := by
  have key : (substFormInv i₀ (fun h i ↦ f (M h i))).toRingHom.comp (map f) =
      (map f).comp (substFormInv i₀ M).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun p ↦ ?_
    · simp
    · obtain ⟨h, i⟩ := p
      by_cases hi : i = i₀ h
      · subst hi
        simp [map_sub, map_sum, map_inv₀]
      · simp [substFormInv_X_of_ne _ _ hi]
  exact congrArg (· P) key

variable [Fintype κ]

omit [DecidableEq ι] in
/-- **The index along the forms does not change under a field extension.** -/
theorem formIndex_map {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) {M : κ → ι → K} (hM : ∀ h, M h ≠ 0)
    (P : MvPolynomial (κ × ι) K) :
    formIndex d (fun h i ↦ f (M h i)) (P.map f) = formIndex d M P := by
  classical
  have hex : ∀ h, ∃ i, M h i ≠ 0 := fun h ↦ Function.ne_iff.mp (hM h)
  choose i₀ hi₀ using hex
  have hi₀' : ∀ h, f (M h (i₀ h)) ≠ 0 := fun h ↦ (_root_.map_ne_zero f).2 (hi₀ h)
  have h1 := formIndex_eq_weightedOrder (d := d) hd hi₀ P
  have h2 := formIndex_eq_weightedOrder (d := d) (M := fun h i ↦ f (M h i)) hd hi₀' (P.map f)
  rw [h1, h2, substFormInv_map]
  simp only [weightedOrder, support_map_of_injective _ f.injective]

end Map

/-! ### EF13 Proposition 12.1 -/

section NonVanishing

variable {K : Type} [Field K] [NumberField K] {E : Type*} [Field E] [CharZero E] [Algebra K E]
  {ι : Type*} [Fintype ι]

/-- **EF13 Proposition 12.1** (Evertse 1996, Lemma 26). Let `P ≠ 0` over a number field `K` be
multihomogeneous of degree `r` in `m ≥ 1` blocks of `n + 1 ≥ 2` variables, `r` decreasing with
`r_h / r_{h+1} > m / ε`, and let `M_h ≠ 0` be forms over `K` with
`n max(1, m/ε)^m (10 m² [K:ℚ] Σ r + m h(P)) < r_h h(M_h)`. Let `y_{h1}, …, y_{hn} ∈ E^{n+1}` span
the hyperplane `M_h = 0` over `E`. Then for integers `|z_{hl}| ≤ n/ε + 1` and a derivative of
weighted order `Σ_h (Σ_i I_{hi})/r_h ≤ 2mε`, `P_I` does not vanish at `(Σ_l z_{hl} y_{hl})_h`. -/
theorem exists_eval_hasseDeriv_ne_zero_of_logHeight {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hcard : Fintype.card ι = n + 1) {r : Fin m → ℕ} (hr : ∀ h, 0 < r h) (hanti : Antitone r)
    {ε : ℝ} (hε : 0 < ε) (hratio : ∀ i j : Fin m, (i : ℕ) + 1 = j → (m : ℝ) / ε < r i / r j)
    {P : MvPolynomial (Fin m × ι) K} (hP0 : P ≠ 0) (hP : IsMultiHomogeneous r P)
    {M : Fin m → ι → K} (hM : ∀ h, M h ≠ 0)
    (hheight : ∀ h, (n : ℝ) * max 1 ((m : ℝ) / ε) ^ m *
      (10 * m ^ 2 * finrank ℚ K * (∑ i, r i : ℕ) + m * P.logHeight) <
        r h * Height.logHeight (M h))
    {y : Fin m → Fin n → ι → E}
    (hy : ∀ (h : Fin m) (x : ι → E), ∑ i, algebraMap K E (M h i) * x i = 0 →
      x ∈ Submodule.span E (Set.range (y h))) :
    ∃ z : Fin m → Fin n → ℤ, (∀ h l, ((z h l).natAbs : ℝ) ≤ n / ε + 1) ∧
      ∃ I : Fin m × ι →₀ ℕ, ∑ h, (∑ i, (I (h, i) : ℝ)) / r h ≤ 2 * m * ε ∧
        eval (fun p : Fin m × ι ↦ ∑ l, (z p.1 l : E) * y p.1 l p.2)
          (hasseDeriv I (P.map (algebraMap K E))) ≠ 0 := by
  classical
  set θ : ℝ := m * ε
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hθ : 0 < θ := mul_pos hm0 hε
  have hratio' : ∀ i j : Fin m, (i : ℕ) + 1 = j → (m : ℝ) ^ 2 < θ * (r i / r j) := by
    intro i j hij
    have h := hratio i j hij
    have : (m : ℝ) ^ 2 = θ * (m / ε) := by simp only [θ]; field_simp
    rw [this]
    exact mul_lt_mul_of_pos_left h hθ
  -- Rémond's heights over `K`
  have hb : Function.Surjective (Prod.fst : Fin m × Fin 2 → Fin m) :=
    fun h ↦ ⟨(h, 0), rfl⟩
  set H := resultantHeight (archEmbedded_of_numberField K) hb
  have hbot : max (H.botBound 1) 0 ≤ 7 := by
    refine max_le ((resultantHeight_botBound_le _ hb 1).trans ?_) (by norm_num)
    have h4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      linarith
    norm_num
    linarith
  set D : ℕ := ∑ i, r i
  have hD : 1 ≤ D := (hr ⟨0, hm⟩).trans_le (single_le_sum (f := r) (fun _ _ ↦ Nat.zero_le _)
    (mem_univ (⟨0, hm⟩ : Fin m)))
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hw : totalWeight K = finrank ℚ K := NumberField.totalWeight_eq_finrank K
  have hheight' : ∀ h, (n : ℝ) * (max 1 ((m : ℝ) ^ 2 / θ) ^ m *
      (totalWeight K * max (H.botBound 1) 0 * D + m * (P.logHeight +
        totalWeight K * (D * Real.log 2 + m * Real.log D + m)))) <
          r h * Height.logHeight (M h) := by
    intro h
    refine lt_of_le_of_lt ?_ (hheight h)
    have hmθ : (m : ℝ) ^ 2 / θ = m / ε := by simp only [θ]; field_simp
    rw [hmθ, hw, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hd : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hlogD : Real.log D ≤ D := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have key : max (H.botBound 1) 0 * D + m * (D * Real.log 2 + m * Real.log D + m) ≤
        10 * m ^ 2 * D := by
      have h1 : max (H.botBound 1) 0 * D ≤ 7 * D := mul_le_mul_of_nonneg_right hbot (by linarith)
      have h2 : D * Real.log 2 + m * Real.log D + m ≤ D + m * D + m * D := by
        have := mul_le_mul_of_nonneg_left hlogD hm0.le
        nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 hm0.le
      have h4 : (D : ℝ) ≤ m ^ 2 * D := le_mul_of_one_le_left (by linarith) (by nlinarith)
      have h5 : (m : ℝ) * D ≤ m ^ 2 * D := by nlinarith
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left key hd]
  have hidx := formIndex_le_of_sq_lt_ratio H hn hcard hr hanti hθ hratio' hP0 hP
    (fun _ ↦ le_rfl) hM hheight'
  -- pass to `E`
  set f := algebraMap K E
  set P' := P.map f
  set M' : Fin m → ι → E := fun h i ↦ f (M h i)
  have hd : ∀ h, (0 : ℝ) ≤ r h := fun h ↦ Nat.cast_nonneg _
  have hM' : ∀ h, M' h ≠ 0 := fun h hc ↦ hM h (by
    ext i
    have := congrFun hc i
    simpa [M'] using this)
  have hP'0 : P' ≠ 0 := fun hc ↦ hP0 (map_injective f f.injective (by rw [map_zero]; exact hc))
  have hP' : IsMultiHomogeneous r P' := fun ν hν h ↦ hP (by
    rw [coeff_map] at hν
    exact fun hc ↦ hν (by rw [hc, map_zero])) h
  have hidx' : formIndex (fun h ↦ (r h : ℝ)) M' P' ≤ ENNReal.ofReal θ := by
    rw [formIndex_map f hd hM P]
    exact hidx
  obtain ⟨I, hI, hne⟩ := exists_linSubst_hasseDeriv_ne_zero_of_formIndex_le hd hM' hy hP'0
    hθ.le hidx'
  have hη : (0 : ℝ) < 2 * ε := by positivity
  have hI' : ∑ h, (∑ i, (I (h, i) : ℝ)) / (r h : ℝ) ≤ Fintype.card (Fin m) * (2 * ε) / 2 := by
    rw [Fintype.card_fin]
    convert hI using 1
    simp only [θ]
    ring
  obtain ⟨z, hz, I', -, hI'', hval⟩ :=
    exists_eval_hasseDeriv_ne_zero_of_sum_div_le hP' y hη I hI' hne
  refine ⟨z, fun h l ↦ (hz h l).trans_eq ?_, I', ?_, hval⟩
  · rw [Fintype.card_fin]
    field_simp
  · rw [Fintype.card_fin] at hI''
    linarith

end NonVanishing

end MvPolynomial

namespace Submodule

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **A hyperplane is the kernel of a form of about its height**: a subspace `W ⊆ Kⁿ` of
dimension `n - 1` is `{x : M ⬝ x = 0}` for some `M ≠ 0` with
`h₂(W) ≤ [K:ℚ]/2 log n + h(M)`, by the duality theorem and the comparison of the Euclidean and
max norms. -/
theorem exists_normal_logHeight_le {W : Submodule K (ι → K)}
    (hW : finrank K W + 1 = Fintype.card ι) :
    ∃ M : ι → K, M ≠ 0 ∧ (∀ x, x ∈ W ↔ ∑ i, M i * x i = 0) ∧
      W.arakelovLogHeight ≤ (finrank ℚ K : ℝ) / 2 * Real.log (Fintype.card ι) +
        Height.logHeight M := by
  set perp : Submodule K (ι → K) → Submodule K (ι → K) :=
    fun V ↦ V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap
  have hfin : ∀ V : Submodule K (ι → K), finrank K V + finrank K (perp V) = Fintype.card ι :=
    fun V ↦ by
    have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq V
    have h2 : finrank K (perp V) = finrank K V.dualAnnihilator := by
      change finrank K (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap) = _
      rw [comap_piEquiv_dualAnnihilator_eq_map V]
      exact LinearEquiv.finrank_map_eq _ _
    rw [h2, h1, Module.finrank_fintype_fun_eq_card]
  have hV1 : finrank K (perp W) = 1 := by have := hfin W; omega
  obtain ⟨⟨M, hMV⟩, hM0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (hV1 ▸ one_pos)
  have hM0' : M ≠ 0 := fun h ↦ hM0 (Subtype.ext h)
  have hVeq := eq_span_singleton_of_mem_of_finrank_eq_one hV1 hMV hM0'
  have hW' : W = perp (span K {M}) := by
    refine eq_of_le_of_finrank_eq (fun x hx ↦ ?_) ?_
    · refine mem_comap_piEquiv_dualAnnihilator.2 fun v hv ↦ ?_
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 hv
      have := mem_comap_piEquiv_dualAnnihilator.1 hMV x hx
      rw [smul_dotProduct, dotProduct_comm, this, smul_zero]
    · have h1 := hfin (span K {M})
      rw [finrank_span_singleton hM0'] at h1
      omega
  refine ⟨M, hM0', fun x ↦ ?_, ?_⟩
  · rw [hW', mem_comap_piEquiv_dualAnnihilator]
    constructor
    · intro h
      simpa [dotProduct] using h M (mem_span_singleton_self M)
    · intro h v hv
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 hv
      rw [smul_dotProduct]
      simp [dotProduct, h]
  · have : Nonempty ι := by
      by_contra hι
      rw [not_nonempty_iff] at hι
      exact hM0' (funext fun i ↦ hι.elim i)
    rw [hW', arakelovLogHeight_comap_piEquiv_dualAnnihilator, arakelovLogHeight_span_singleton hM0',
      ← NumberField.totalWeight_eq_finrank]
    exact NumberField.arakelovLogHeight_le_logHeight M

end Submodule

end
end IntervalSource113
