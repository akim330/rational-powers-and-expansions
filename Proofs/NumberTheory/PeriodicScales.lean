import Proofs.NumberTheory.UniformEscape
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Matching the height and width scales

The elementary finite-window argument reserves width 1/(4 p^(n+2)).
Set n to the ceiling of log X divided by H, with H large enough that
this width covers X^(-ε). The entire record is longer by a fixed
factor K. Consequently the final time is at most a constant times log X.
-/
noncomputable section
namespace CriticalArc.Records
open CriticalArc.Uniform Real
variable {p : ℕ} {ε : ℝ}

/-- A fixed height slope that works for every requested threshold K. -/
def slope (p : ℕ) (ε : ℝ) := 4 * (log 4 + log p) / ε

theorem slope_pos (pp : 1 < p) (ep : 0 < ε) : 0 < slope p ε := by
  have := log_pos (by exact_mod_cast pp : (1:ℝ) < p)
  have := log_pos (by norm_num : (1:ℝ) < 4)
  unfold slope
  positivity

/-- The ceiling loses at most one unit. With n ≥ 2 the factor four
in the definition of H pays for this and the two extra powers of p. -/
theorem width_at_scale (pp : 1 < p) (ep : 0 < ε) {X : ℝ} (xp : 0 < X)
    (n : ℕ) (large : 2 ≤ n) (lower : slope p ε * (n-1) ≤ log X) :
    1/(p : ℝ) + X^(-ε) ≤ width p n := by
  have pl : 1 < (p : ℝ) := by exact_mod_cast pp
  have lp := log_pos pl
  have l4 := log_pos (show (1:ℝ) < 4 by norm_num)
  have nr : (2:ℝ) ≤ n := by exact_mod_cast large
  have cmp := mul_le_mul_of_nonneg_left lower ep.le
  rw [← mul_assoc,slope,mul_div_cancel₀ _ ep.ne'] at cmp
  have pw : log (4*(p : ℝ)^(n+2)) ≤ log X * ε := by
    rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_add,Nat.cast_ofNat]
    nlinarith [mul_le_mul_of_nonneg_right nr lp.le,mul_le_mul_of_nonneg_right nr l4.le]
  rw [width_formula]
  apply add_le_add le_rfl
  rw [rpow_def_of_pos xp,mul_neg,exp_neg,one_div]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    ((log_le_iff_le_exp (by positivity)).mp pw)

/-- Choose X₀ after the threshold. The resulting n is independent of
the multiplier, of the arcs and of the choices of the integral lifts. -/
theorem periodic_scales (pp : 1 < p) (ep : 0 < ε) (K : ℕ) (kp : 1 ≤ K) :
    ∃ C X₀ : ℝ, 0 < C ∧ 1 < X₀ ∧ ∀ X ≥ X₀, ∃ n : ℕ,
      K ≤ n ∧ K*n ≤ ⌈C*log X⌉₊ ∧ exp (-slope p ε*n) ≤ X⁻¹ ∧
      X ≤ exp (slope p ε*n) ∧ 1/(p : ℝ) + X^(-ε) ≤ width p n := by
  let H := slope p ε
  have pos : 0 < H := slope_pos pp ep
  have hk : 0 < (K : ℝ) := by exact_mod_cast kp
  refine ⟨K*(H⁻¹+1),exp (H*(K+2)+1),by positivity,one_lt_exp_iff.mpr (by positivity),?_⟩
  intro X hx
  have xp := (exp_pos _).trans_le hx
  have start : H*(K+2)+1 ≤ log X := (le_log_iff_exp_le xp).mpr hx
  have lg : 1 ≤ log X := by nlinarith [show 0 < H*((K:ℝ)+2) by positivity]
  let n := ⌈log X/H⌉₊
  have up : log X ≤ H*n := by
    rw [mul_comm]
    exact (div_le_iff₀ pos).mp (Nat.le_ceil _)
  have high : (K : ℝ)+2 ≤ n := by
    apply le_of_mul_le_mul_left _ pos
    linarith
  have hn : K+2 ≤ n := by exact_mod_cast high
  have bot : (n : ℝ) < log X/H + 1 := Nat.ceil_lt_add_one
    (div_nonneg (zero_le_one.trans lg) pos.le)
  have len : (n : ℝ) ≤ (H⁻¹+1)*log X := by
    rw [add_mul,one_mul,mul_comm _ (log X),← div_eq_mul_inv]
    linarith
  refine ⟨n,by omega,?_,?_,(log_le_iff_le_exp xp).mp up,width_at_scale pp ep xp n (by omega) ?_⟩
  · have val := (mul_le_mul_of_nonneg_left len hk.le)
    rw [← mul_assoc] at val
    exact_mod_cast val.trans (Nat.le_ceil _)
  · rw [neg_mul,exp_neg]
    exact (inv_le_inv₀ (exp_pos _) xp).mpr ((log_le_iff_le_exp xp).mp up)
  · change H*((n:ℝ)-1) ≤ _
    rw [mul_comm]
    exact (le_div_iff₀ pos).mp (by linarith)

#print axioms slope_pos
#print axioms width_at_scale
#print axioms periodic_scales
end CriticalArc.Records
