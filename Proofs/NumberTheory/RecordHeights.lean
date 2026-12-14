import Proofs.NumberTheory.SubspaceHeights
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp

import Proofs.NumberTheory.RecordPlanes
import Proofs.NumberTheory.EFBaseChange

/-!
# Height cost of an early approximation

The plane and line arguments need only one lower bound. Apply
the product formula to the *early error*, rather than to the
coefficients of the unique plane through two later points. All
heights in this file are relative logarithmic heights.
-/
noncomputable section
namespace CriticalArc.Records
open NumberField _root_.Height Real
variable {K : Type} [Field K] [NumberField K]

/-- Two subtractions cost one fixed archimedean allowance each,
even if the base has denominators. -/
theorem approximation_height (x b D : K) (i j : ℕ) :
    logHeight₁ (x*(b^j-b^i)-D) ≤ 2*(totalWeight K * log 2) + logHeight₁ x +
      ((j:ℝ)+i) * logHeight₁ b + logHeight₁ D := by
  have h := logHeight₁_sub_le (b^j) (b^i)
  rw [logHeight₁_pow,logHeight₁_pow] at h
  linarith [logHeight₁_sub_le (x*(b^j-b^i)) D, logHeight₁_mul_le x (b^j-b^i)]

/-- At a single embedding a nonzero algebraic number is at least
the exponential of minus its relative logarithmic height. -/
theorem early_lower (f : K →+* ℂ) {x b D : K} {i j : ℕ}
    (ne : x*(b^j-b^i)-D ≠ 0) {H : ℝ} (bound : logHeight₁ (x*(b^j-b^i)-D) ≤ H) :
    exp (-H) ≤ ‖f x*(f b^j-f b^i)-f D‖ := by
  have h := (InfinitePlace.mk f).exp_neg_logHeight₁_le_apply ne
  rw [InfinitePlace.apply,map_sub,map_mul,map_sub,map_pow,map_pow] at h
  exact (Real.exp_le_exp.mpr (neg_le_neg bound)).trans h

/-- Convert the additive log gap into the precise strict product
inequality required by powers_no_plane. This estimate also implies
the corresponding two-coordinate inequality since 2 ≤ 8. -/
theorem early_product (f : K →+* ℂ) {x b D : K} {i j k : ℕ}
    (big : 1 < ‖f b‖) (ne : x*(b^j-b^i)-D ≠ 0) {H : ℝ}
    (bound : logHeight₁ (x*(b^j-b^i)-D) ≤ H)
    (gap : log 8 + j*log ‖f b‖ + H < k*log ‖f b‖) :
    8*‖f b‖^j < ‖f x*(f b^j-f b^i)-f D‖*‖f b‖^k := by
  have bp := zero_lt_one.trans big
  have e := Real.exp_lt_exp.mpr (show log 8 + j*log ‖f b‖ < -H+k*log ‖f b‖ by linarith)
  rw [exp_add,exp_add,exp_log (by norm_num : (0 : ℝ) < 8),exp_nat_mul,exp_nat_mul,
    exp_log bp] at e
  exact e.trans_le (mul_le_mul_of_nonneg_right (early_lower f ne bound) (by positivity))

/-- Uniform version when all varying heights are bounded by A j.
The comparison length k must exceed a fixed multiple of j. -/
theorem early_uniform (f : K →+* ℂ) {x b D : K} {i j k : ℕ} {A : ℝ}
    (big : 1 < ‖f b‖) (ij : i < j) (ne : x*(b^j-b^i)-D ≠ 0)
    (hx : logHeight₁ x ≤ A*j) (hd : logHeight₁ D ≤ A*j)
    (gap : (log 8 + log ‖f b‖ + 2*(totalWeight K * log 2) +
      2*A+2*logHeight₁ b)*j < k*log ‖f b‖) :
    8*‖f b‖^j < ‖f x*(f b^j-f b^i)-f D‖*‖f b‖^k := by
  apply early_product f big ne (approximation_height x b D i j)
  have jp : 1 ≤ (j : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt ij)
  have le : (i : ℝ) ≤ j := by exact_mod_cast ij.le
  have cost : 0 ≤ log 8 + 2*(totalWeight K * log 2) := by
    have h8 := Real.log_nonneg (show (1 : ℝ) ≤ 8 by norm_num)
    have h2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    positivity
  linarith [le_mul_of_one_le_right cost jp, mul_le_mul_of_nonneg_right le (zero_le_logHeight₁ b)]

#print axioms early_product
#print axioms early_uniform
end CriticalArc.Records

end

/-!
# An exact match would cost at least j log q in height

At a zero of the steering error the input is rational. After
multiplying the exact equality by q^j, the remaining coefficient
is prime to q. Consequently q^j divides the reduced numerator of
the input. The result is independent of how ties in rounding are
resolved and applies to negative multipliers as well.
-/
noncomputable section
namespace CriticalArc.Records
open NumberField _root_.Height Real
variable {K : Type} [Field K] [NumberField K] {p q i j : ℕ}

/-- A rational represented with a denominator coprime to m retains
every factor of m in its reduced numerator, even if the supplied
denominator and the other numerator factor have common divisors. -/
theorem reduced_multiple {m L : ℕ} (cop : m.Coprime L) (r : ℚ) (D : ℤ)
    (eq : r * L = D * (m : ℚ)) : m ∣ r.num.natAbs := by
  have cleared : r.num * (L : ℤ) = D * m * r.den := by
    have e : (r.num : ℚ) * L = D * (m : ℚ) * r.den := by
      rw [← eq,mul_right_comm]
      have z : (r.num : ℚ) = r * r.den := by
        rw [← div_eq_iff (by exact_mod_cast r.den_ne_zero : (r.den : ℚ) ≠ 0)]
        exact Rat.num_div_den r
      rw [z]
    exact_mod_cast e
  have div : (m : ℤ) ∣ r.num * (L : ℤ) := by
    rw [cleared]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  apply cop.dvd_of_dvd_mul_right
  simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr div

/-- Transfer the numerator estimate to the logarithmic height in
any ambient number field using the standard degree normalization. -/
theorem multiple_height {m L : ℕ} (hm : 0 < m) (hl : 0 < L) (cop : m.Coprime L)
    {x : K} (nx : x ≠ 0) (D : ℤ) (eq : x * L = D * (m : K)) :
    Real.log m ≤ absLogHeight₁ x := by
  let r := (D : ℚ) * m / L
  have rat : r * L = D * (m : ℚ) := div_mul_cancel₀ _ (by positivity)
  have cast : algebraMap ℚ K r = x := by
    apply mul_right_cancel₀ (show (L : K) ≠ 0 by exact_mod_cast hl.ne')
    rw [eq]
    simpa only [map_mul,map_natCast,map_intCast] using congrArg (algebraMap ℚ K) rat
  have nr : r ≠ 0 := fun e => nx (by rw [← cast,e,map_zero])
  have pos : 0 < r.num.natAbs := Int.natAbs_pos.mpr (by simpa using nr)
  have le := Nat.le_of_dvd pos (reduced_multiple cop r D rat)
  have hr : Real.log m ≤ logHeight₁ r := by
    rw [Rat.logHeight₁_eq_log_max]
    exact log_le_log (by positivity) (by exact_mod_cast le.trans (le_max_left _ r.den))
  rw [← cast,absLogHeight₁_eq,← finrank_nsmul_logHeight₁,nsmul_eq_mul]
  have rank : (Module.finrank ℚ K : ℝ) ≠ 0 :=
    by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  rw [mul_div_cancel_left₀ _ rank]
  exact hr

/-- Nonzero steering error as soon as the later start exceeds the
height allowance. Coprimality is used only after clearing powers. -/
theorem steering_nonzero (hq : 2 ≤ q) (hp : q < p) (hc : p.Coprime q)
    {x : K} (nx : x ≠ 0) (ij : i < j) (cost : absLogHeight₁ x < j*Real.log q) (D : ℤ) :
    x*(((p : K)/q)^j-((p : K)/q)^i) - D ≠ 0 := by
  intro zero
  obtain ⟨s,js⟩ := Nat.exists_eq_add_of_le ij.le
  have sp : 0 < s := by omega
  have qp : 0 < q := by omega
  have pp : 0 < p := by omega
  have lt : q^s < p^s := Nat.pow_lt_pow_left hp sp.ne'
  have cop : q.Coprime (p^s-q^s) :=
    Nat.Coprime.of_dvd_left (dvd_pow_self q sp.ne')
      ((Nat.coprime_sub_self_right lt.le).mpr (hc.symm.pow s s))
  have exactEq : x * ((p^i*(p^s-q^s) : ℕ) : K) = D * ((q^j : ℕ) : K) := by
    have nq : (q : K) ≠ 0 := by exact_mod_cast qp.ne'
    have e := sub_eq_zero.mp zero
    rw [js,pow_add,div_pow,div_pow] at e
    rw [js,Nat.cast_mul,Nat.cast_sub lt.le,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,
      Nat.cast_pow,pow_add,← e]
    field_simp
  have h := multiple_height (pow_pos qp j) (Nat.mul_pos (pow_pos pp i) (Nat.sub_pos_of_lt lt))
    (((hc.symm.pow_right i).mul_right cop).pow_left j) nx D exactEq
  rw [Nat.cast_pow,Real.log_pow] at h
  exact cost.not_ge h

#print axioms reduced_multiple
#print axioms multiple_height
#print axioms steering_nonzero
end CriticalArc.Records
