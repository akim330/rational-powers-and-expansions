import Proofs.NumberTheory.RecordPlaces

/-!
# Opposite estimates for a single lifted prefix

Choose a linear shift l to absorb the possible small size of the
multiplier. For m much larger than l, t^(m-l) times the last lift
is bounded away from zero at infinity and small at a prime of q.
The shift only depends on the height slope, not the chosen precision.
-/
noncomputable section
namespace CriticalArc.Records
open NumberField _root_.Height Real Cobham
variable {p q : ℕ}

/-- A single shift rate handles the full interval of real multipliers.
The scale N is a third of the original length n, rounded down. -/
theorem shift_rate {t H : ℝ} (pos : 0 < t) (small : t < 1) (hp : 0 < H) :
    ∃ a : ℕ, ∀ n N : ℕ, n ≤ 5*N → t^(a*N) ≤ exp (-H*n) := by
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (exp (5*H)) (one_lt_inv₀ pos |>.mpr small)
  refine ⟨a,fun n N le => ?_⟩
  rw [inv_pow] at ha
  have e : t^a ≤ exp (-(5*H)) := by
    rw [exp_neg,le_inv_comm₀ (by positivity) (by positivity)]
    exact ha.le
  refine (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) e N :
    t^(a*N) ≤ exp (-(5*H)) ^ N).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  have h : (n : ℝ) ≤ 5*N := by exact_mod_cast le
  nlinarith [mul_le_mul_of_nonneg_left h hp.le]

/-- The initial variable coordinate is an integer of height O(N).
The fixed factor p and additive error M cost only a constant in the slope. -/
theorem start_bound {H M : ℝ} (hp : 0 < p) (pos : 0 < H) (mp : 0 < M) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (n N : ℕ), 1 ≤ N → n ≤ 5*N →
      ∀ (x : ℝ) (z : ℤ), |x| ≤ exp (H*n) → |x-z| ≤ M →
      logHeight₁ ((p : ℚ)*z) ≤ R*N := by
  let c := (p : ℝ)*(1+M)
  have pl : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have large : 1 ≤ c := one_le_mul_of_one_le_of_one_le pl (by linarith)
  have cp := zero_lt_one.trans_le large
  refine ⟨log c + 5*H,add_nonneg (log_nonneg large) (by positivity),?_⟩
  intro n N np rel x z high rem
  have bound : |(z : ℝ)| ≤ (1+M)*exp (H*n) := by
    have h := abs_sub_le (z : ℝ) x 0
    rw [sub_zero,sub_zero,abs_sub_comm,add_comm] at h
    rw [add_mul,one_mul]
    exact h.trans (add_le_add high (rem.trans (le_mul_of_one_le_right mp.le
      (one_le_exp_iff.mpr (by positivity)))))
  have ne : (1 : ℝ) ≤ N := by exact_mod_cast np
  have le : (n : ℝ) ≤ 5*N := by exact_mod_cast rel
  rw [← Int.cast_natCast p,← Int.cast_mul]
  apply initial_height _ _ (mul_nonneg (add_nonneg (log_nonneg large) (by positivity)) (by positivity))
  rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ p by positivity)]
  refine (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg p)).trans ?_
  rw [← mul_assoc]
  change c * exp (H*n) ≤ _
  have cmp : log c + H*n ≤ (log c + 5*H)*N := by
    nlinarith [mul_le_mul_of_nonneg_left le pos.le,le_mul_of_one_le_right (log_nonneg large) ne]
  simpa only [exp_add,exp_log cp] using exp_le_exp.mpr cmp

/-- Rescale the last lift in the real identity. The tail error costs
at most one half once the remaining distance is sufficiently long. -/
theorem real_lower {t x z M : ℝ} (pos : 0 < t) {l m : ℕ}
    (le : l ≤ m) (low : t^l ≤ |x|) (rem : |x*t⁻¹^m-z| ≤ M)
    (cost : t^(m-l)*M ≤ 1/2) : 1/2 ≤ |t^(m-l)*z| := by
  let u := x*t⁻¹^m
  have low' : 1 ≤ |t^(m-l)*u| := by
    unfold u
    rw [inv_pow,← mul_assoc,mul_comm _ x,mul_assoc,
      show t^(m-l)*(t^m)⁻¹ = (t^l)⁻¹ by
        conv_lhs => arg 2; rw [← Nat.sub_add_cancel le,pow_add]
        field_simp]
    rw [abs_mul,abs_inv,abs_of_pos (pow_pos pos _),← div_eq_mul_inv]
    exact (one_le_div (by positivity)).mpr low
  have h : |t^(m-l)*u-t^(m-l)*z| ≤ 1/2 := by
    rw [← mul_sub,abs_mul,abs_of_pos (pow_pos pos _)]
    exact (mul_le_mul_of_nonneg_left rem (pow_pos pos _).le).trans cost
  have tri := abs_sub_le (t^(m-l)*u) (t^(m-l)*z) 0
  rw [sub_zero,sub_zero] at tri
  linarith

/-- Cancel the shift in the rational expression, using only honest
nonnegative powers after the cancellation. -/
theorem shift_cancel {t : ℚ} (nt : t ≠ 0) {m l : ℕ} (le : l ≤ m) (z : ℤ) :
    t^(-(l : ℤ)) * ((p : ℚ) * t^m * z) = (p : ℚ) * (t^(m-l) * z) := by
  rw [zpow_neg,zpow_natCast]
  have eq : t^m = t^(m-l)*t^l := by rw [← pow_add,Nat.sub_add_cancel le]
  rw [eq]
  field_simp

/-- Both inequalities use the same shifted rational value, even if x
is transcendental. The first place contracts because it divides q. -/
theorem prefix_estimates (hq : 2 ≤ q) (hp : q < p)
    (v : FinitePlace ℚ) (small : v ((q : ℚ)/p) < 1) (u : InfinitePlace ℚ)
    (g : ℕ → ℤ) {x M : ℝ} {l m h : ℕ} (far : h+l ≤ m)
    (low : ((q : ℝ)/p)^l ≤ |x|)
    (rem : |x*((p : ℝ)/q)^m-g m| ≤ M)
    (cost : ((q : ℝ)/p)^(m-l)*M ≤ 1/2) :
    let t := (q : ℚ)/p
    let Z := t^(-(l : ℤ)) * ((p : ℚ) * t^m * g m)
    v Z ≤ v t ^ h ∧ 1/2 ≤ u Z := by
  have pp : 0 < p := by omega
  have qp : 0 < q := by omega
  intro t Z
  have nt : t ≠ 0 := by unfold t; positivity
  unfold Z
  rw [shift_cancel nt (by omega)]
  constructor
  · rw [map_mul,map_mul,map_pow]
    refine (mul_le_of_le_one_left (by positivity) (natural _ _)).trans ?_
    refine (mul_le_of_le_one_right (by positivity) (integral _ _)).trans ?_
    exact pow_le_pow_of_le_one (apply_nonneg _ _) small.le (by omega)
  · rw [real_eval]
    push_cast [t]
    have pl : 1 ≤ |(p : ℝ)| := by rw [abs_of_nonneg (by positivity)];exact_mod_cast pp
    rw [abs_mul]
    refine le_trans ?_ (le_mul_of_one_le_left (abs_nonneg _) pl)
    exact real_lower (by positivity) (by omega) low (by rw [inv_div];exact rem) cost

#print axioms shift_rate
#print axioms start_bound
#print axioms real_lower
#print axioms shift_cancel
#print axioms prefix_estimates
end CriticalArc.Records
