import Proofs.NumberTheory.GridScale

/-!
# Room in a power window

The sample count is automatic if the ratio is huge. For a grid
long enough to violate the proposed count the ratio is at most log T.
An intermediate exponent then provides room both for the domain
threshold and for the entire matching window inside the word.
-/
noncomputable section
namespace CriticalArc.Records
open Finset Real Filter

/-- At least R+1 grid lengths require a final length at least R^R
when R is positive. Hence in a long grid R is at most log T. -/
theorem ratio_small {R N m : ℕ} {C T : ℝ} (mp : 1 ≤ m) (rp : 2 ≤ R)
    (cp : 1 ≤ C) (lp : 1 ≤ log R) (many : C*R^2*log R < N)
    (inside : ∀ i ∈ range N, (grid m R i : ℝ) ≤ T) : (R:ℝ) ≤ log T := by
  have pr : 1 ≤ (R:ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  have sq : (R:ℝ) ≤ (R:ℝ)^2 := by simpa [sq] using le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) R) pr
  have le := sq.trans (le_mul_of_one_le_left (sq_nonneg _) cp)
  have rn : (R:ℝ) < N := (le.trans (le_mul_of_one_le_right
    ((Nat.cast_nonneg R).trans le) lp)).trans_lt many
  have low : R^R ≤ grid m R R := by
    apply le_trans _ (Nat.le_mul_of_pos_left ((R^3)^R) mp)
    exact Nat.pow_le_pow_left (Nat.le_self_pow (by decide) R) R
  have bound : (R:ℝ)^R ≤ T := (show (R:ℝ)^R ≤ (grid m R R : ℝ) by exact_mod_cast low).trans
    (inside _ (mem_range.mpr (by exact_mod_cast rn)))
  have h := log_le_log (by positivity) bound
  rw [log_pow] at h
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) lp).trans h

/-- Logarithmic margins fit between any two distinct fixed powers. -/
theorem power_margin {a b D : ℝ} (ab : a < b) (dp : 0 < D) :
    ∀ᶠ T : ℕ in atTop, D*log T*(T:ℝ)^a ≤ (T:ℝ)^b := by
  have h := (isLittleO_log_rpow_atTop (sub_pos.mpr ab)).bound (inv_pos.mpr dp)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop 1] with T bound tp
  have one : 1 ≤ (T:ℝ) := by exact_mod_cast tp
  have pos := zero_lt_one.trans_le one
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg one),
    abs_of_nonneg (rpow_nonneg pos.le _)] at bound
  rw [rpow_sub pos] at bound
  exact (le_div_iff₀ (by positivity)).mp ((le_inv_mul_iff₀ dp).mp bound)

/-- Target with a common constant before both the record length and
the digit word. Input-dependent data are quantified by family T. -/
def Gain (family : ℕ → Set (ℕ → ℤ)) (a b : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop, ∀ d ∈ family T, ∃ k : ℕ,
    (T:ℝ)^a ≤ k ∧ (k:ℝ) ≤ (T:ℝ)^b ∧
      c*k*√(log T)/log (log T) < (recordFactors d T k).card

/-- It suffices to count grids whose every length meets a fixed
constant cutoff, dominates the height threshold and leaves enough
room for the last sampled factor. -/
theorem window_gain {a b C D : ℝ} (ha : 0 < a) (ab : a < b) (hb : b < 1)
    (cp : 0 < C) (dp : 0 < D) (family : ℕ → Set (ℕ → ℤ))
    (bound : ∀ᶠ R : ℕ in atTop, ∀ T : ℕ, 1 ≤ T → ∀ d ∈ family T, ∀ m N : ℕ,
      (∀ i ∈ range N, D*R*(T:ℝ)^a ≤ grid m R i) →
      (∀ i ∈ range N, (R+1)*grid m R i ≤ T) →
      (∀ i ∈ range N, (recordFactors d T (grid m R i)).card ≤ (R-1)*grid m R i) →
      (N:ℝ) ≤ C*R^2*log R) : Gain family a b := by
  let a' := (a+b)/2
  have aa : a < a' := by unfold a'; linarith
  have ab' : a' < b := by unfold a'; linarith
  obtain ⟨R₀,hr⟩ := eventually_atTop.1
    (bound.and ((tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1))
  have one : 1 ≤ max 1 C := le_max_left _ _
  have gain : Gain family a' b := by
    apply gain_of_grid_bound (ha.trans aa) ab' (zero_lt_one.trans_le one) R₀ family
    filter_upwards [power_margin aa dp,power_margin hb (by norm_num : (0:ℝ) < 2),
      (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1,
      eventually_ge_atTop 1] with T margin room lt ht
    change 1 ≤ log T at lt
    intro d hd R N r₀ rp sizes few
    have t1 : 1 ≤ (T:ℝ) := by exact_mod_cast ht
    have tpos := zero_lt_one.trans_le t1
    have mpos : 1 ≤ ⌈(T:ℝ)^a'⌉₊ := Nat.ceil_pos.mpr (by positivity)
    have lp : 1 ≤ log R := (hr R r₀).2
    by_contra! many
    have small := ratio_small mpos rp one lp many (T := T) (fun i hi =>
      (sizes i hi).trans ((rpow_le_rpow_of_exponent_le t1 hb.le).trans_eq (rpow_one _)))
    have high (i : ℕ) (hi : i ∈ range N) : (R+1)*grid ⌈(T:ℝ)^a'⌉₊ R i ≤ T := by
      rw [rpow_one] at room
      have h : ((R:ℝ)+1)*grid ⌈(T:ℝ)^a'⌉₊ R i ≤ (T:ℝ) :=
        (mul_le_mul (by linarith : (R:ℝ)+1 ≤ 2*log T) (sizes i hi)
          (Nat.cast_nonneg _) (by linarith)).trans room
      exact_mod_cast h
    have low (i : ℕ) (_ : i ∈ range N) :
        D*R*(T:ℝ)^a ≤ grid ⌈(T:ℝ)^a'⌉₊ R i := by
      have first := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left small dp.le)
        (rpow_nonneg tpos.le a)).trans margin
      refine (first.trans (Nat.le_ceil _)).trans (Nat.cast_le.mpr ?_)
      exact Nat.le_mul_of_pos_right _ (pow_pos (pow_pos (by omega) _) _)
    apply many.not_ge
    exact ((hr R r₀).1 T ht d hd _ N low high few).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (zero_le_one.trans lp))
  obtain ⟨c,hc,succ⟩ := gain
  refine ⟨c,hc,?_⟩
  filter_upwards [succ,eventually_ge_atTop 1] with T ok ht
  intro d hd
  obtain ⟨k,lo,hi,win⟩ := ok d hd
  exact ⟨k,(rpow_le_rpow_of_exponent_le (by exact_mod_cast ht) aa.le).trans lo,hi,win⟩

#print axioms window_gain
end CriticalArc.Records
