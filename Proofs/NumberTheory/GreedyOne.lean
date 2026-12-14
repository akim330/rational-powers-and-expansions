import Proofs.NumberTheory.GreedyComplexity
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# The greedy expansion of one

The integer span of a finite orbit containing one is nonzero and
stable under multiplication by the base. Hence the base is integral.
This excludes the periodic alternative for nonintegral rational bases.
-/
namespace Cobham
open Filter

/-- Low complexity at the initial state one forces an algebraic
integer base. The proof does not require exhibiting a period. -/
theorem integral_of_greedy_one {β : ℝ} (alg : IsAlgebraic ℚ β) (big : 1 < β)
    (r : ℕ → ℝ) (init : r 0 = 1) (step : ∀ i, r (i+1) = β*r i - ⌊β*r i⌋)
    (fail : ¬ Tendsto (fun n => (complexity (fun i => ⌊β*r i⌋) n : ℝ) / n) atTop atTop) :
    IsIntegral ℤ β := by
  have fin := greedy_states alg big isAlgebraic_one zero_le_one le_rfl r init step fail
  let M := Submodule.span ℤ (Set.range r)
  have mem (i) : r i ∈ M := Submodule.subset_span (Set.mem_range_self i)
  have one : (1 : ℝ) ∈ M := init ▸ mem 0
  have nz : M ≠ ⊥ := by intro h; rw [h] at one; exact one_ne_zero one
  refine isIntegral_of_smul_mem_submodule M nz (Submodule.fg_span fin) β ?_
  intro x hx
  change β*x ∈ M
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    have d := M.smul_mem ⌊β*r i⌋ one
    rw [zsmul_eq_mul,mul_one] at d
    have eq : β*r i = r (i+1) + ⌊β*r i⌋ := by rw [step,sub_add_cancel]
    rw [eq]
    exact M.add_mem (mem _) d
  | zero => rw [mul_zero]; exact M.zero_mem
  | add x y _ _ a b => rw [mul_add]; exact M.add_mem a b
  | smul c x _ ih =>
    rw [mul_smul_comm]
    exact M.smul_mem _ ih

/-- In particular every nonintegral rational base greater than one
has superlinear greedy complexity at one. -/
theorem rational_base_one {β : ℝ} (rat : β ∈ Set.range (Rat.cast : ℚ → ℝ))
    (notInt : β ∉ Set.range (Int.cast : ℤ → ℝ)) (big : 1 < β)
    (r : ℕ → ℝ) (init : r 0 = 1) (step : ∀ i, r (i+1) = β*r i - ⌊β*r i⌋) :
    Tendsto (fun n => (complexity (fun i => ⌊β*r i⌋) n : ℝ) / n) atTop atTop := by
  have alg : IsAlgebraic ℚ β := by
    obtain ⟨q,rfl⟩ := rat
    simpa using (isIntegral_algebraMap (R := ℚ) (A := ℝ) (x := q)).isAlgebraic
  by_contra fail
  exact notInt ((integral_of_greedy_one alg big r init step fail).mem_range_ratCast_iff.mp rat)

/-- The concrete base 3/2, with the first digit equal to one. -/
theorem three_halves_one (r : ℕ → ℝ) (init : r 0 = 1)
    (step : ∀ i, r (i+1) = (3/2)*r i - ⌊(3/2)*r i⌋) :
    Tendsto (fun n => (complexity (fun i => ⌊(3/2)*r i⌋) n : ℝ) / n) atTop atTop := by
  refine rational_base_one ⟨3/2,by norm_num⟩ ?_ (by norm_num) r init step
  rintro ⟨z,hz⟩
  have h : 2*z = 3 := by exact_mod_cast (by linarith : 2*(z:ℝ) = 3)
  omega

#print axioms integral_of_greedy_one
#print axioms rational_base_one
#print axioms three_halves_one
end Cobham
