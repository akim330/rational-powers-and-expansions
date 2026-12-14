import Proofs.NumberTheory.CobhamLocal

/-!
# The least exponent and the gain per replacement

Choose the desired exponential gain before choosing the precision B.
Once B is fixed, the coefficients can be arbitrarily large. Their
combined size is a fixed constant, so it costs only one extra unit
of exponent for sufficiently large scales. The second contracting
place therefore gives a bound independent of the chosen support.
-/

noncomputable section
namespace Cobham
open Filter NumberField Height Real
variable {K A J : Type} [Field K] [AddCommGroup A] [Fintype J]
    {F : Ultrafilter ℕ} {N : ℕ → ℕ}

/-- The total coefficient mass at the second place is fixed once the
precision and the template are fixed. No bound uniform in B is needed. -/
def mass (u : AbsoluteValue K ℝ) (c : J → (A →₀ K)) : ℝ :=
  ∑ j, ∑ a ∈ (c j).support, u (c j a)

/-- A nonzero value forces nonempty support. Choose a minimizer on
that finite support and then use the ultrafilter to fix it once. -/
theorem least_term (t : K) (L : A →ₗ[ℤ] (ℕ → ℤ)) (c : J → (A →₀ K))
    (b : J → ℕ → K) (nz : ∀ᶠ n in F, (∑ j, evaluate t L (c j) n * b j n) ≠ 0) :
    ∃ p : A, (∃ i, c i p ≠ 0) ∧
      ∀ᶠ n in F, ∀ j a, c j a ≠ 0 → L p n ≤ L a n := by
  classical
  let T := Finset.univ.biUnion fun j => (c j).support
  have iffT (a : A) : a ∈ T ↔ ∃ j, c j a ≠ 0 := by simp [T, Finsupp.mem_support_iff]
  have ne : T.Nonempty := by
    obtain ⟨n, hn⟩ := nz.exists
    by_contra empty
    apply hn
    apply Finset.sum_eq_zero
    intro j _
    have h : (c j).support = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      exact fun a ha => empty ⟨a, (iffT a).mpr ⟨j, Finsupp.mem_support_iff.mp ha⟩⟩
    simp [evaluate, h]
  have choose : ∀ᶠ n in F, ∃ p ∈ (T : Set A), ∀ a ∈ T, L p n ≤ L a n :=
    Eventually.of_forall fun n => T.exists_min_image (fun a => L a n) ne
  obtain ⟨p, hp, least⟩ := (Ultrafilter.eventually_exists_mem_iff T.finite_toSet).mp choose
  exact ⟨p, (iffT p).mp hp, least.mono fun _ h j a ha => h a ((iffT a).mpr ⟨j,ha⟩)⟩

/-- At a contracting place every monomial is bounded by the one of
least exponent. This estimate uses only the triangle inequality. -/
theorem least_estimate (u : AbsoluteValue K ℝ) {t : K} (nt : t ≠ 0) (small : u t < 1)
    (L : A →ₗ[ℤ] (ℕ → ℤ)) (c : J → (A →₀ K)) (b : J → ℕ → K)
    (p : A) (n : ℕ) (R : ℝ) (bound : ∀ j, u (b j n) ≤ exp R)
    (least : ∀ j a, c j a ≠ 0 → L p n ≤ L a n) :
    u (∑ j, evaluate t L (c j) n * b j n) ≤
      mass u c * exp ((L p n : ℝ) * log (u t) + R) := by
  refine (u.sum_le _ _).trans ?_
  rw [mass, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [evaluate, Finset.sum_mul, Finset.sum_mul]
  refine (u.sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro a ha
  rw [map_mul, map_mul, place_zpow u nt, mul_assoc, exp_add]
  have le : (L p n : ℝ) ≤ L a n := by
    exact_mod_cast least j a (Finsupp.mem_support_iff.mp ha)
  have neg := log_neg (u.pos_iff.mpr nt) small
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_right le neg.le)) (bound j)
    (apply_nonneg _ _) (exp_pos _).le) (apply_nonneg _ _)

/-- Compare upper and lower estimates at the second place. Here h and
d are the slopes of the coordinate and denominator height bounds. -/
theorem pivot_bound {m h d z n δ μ : ℝ}
    (dp : 0 < δ) (mp : 0 < μ) (cost : m < exp n * δ)
    (compare : exp (-(d*n)) * δ ≤ m * exp (z * (-μ) + h*n)) :
    z ≤ (h+d+1) / μ * n := by
  have lt := compare.trans_lt (mul_lt_mul_of_pos_right cost (exp_pos _))
  rw [mul_right_comm (exp n), ← exp_add] at lt
  have le := exp_lt_exp.mp (lt_of_mul_lt_mul_right lt dp.le)
  rw [div_mul_eq_mul_div, le_div_iff₀ mp]
  linarith

/-- Choose B to beat a prescribed saving rate R. The expression M is
the upper slope of the pivot, independent of the coefficient mass. -/
theorem choose_precision {q : ℝ} (qp : 0 < q) (qs : q < 1) (M d R : ℝ) :
    ∃ B : ℕ, 1 ≤ B ∧ d + 1 - M * log q + B * log q ≤ -R := by
  have pos := neg_pos.mpr (log_neg qp qs)
  obtain ⟨k, hk⟩ := exists_nat_gt ((d + 1 - M * log q + R) / -log q)
  have lt := (div_lt_iff₀ pos).mp hk
  refine ⟨k+1, Nat.succ_pos _, ?_⟩
  push_cast
  linarith

/-- After dividing by the pivot monomial the small residual still gives
the chosen exponential gain. Negative pivot exponents improve this bound. -/
theorem normalized_estimate (v : AbsoluteValue K ℝ) {t : K} (nt : t ≠ 0)
    (small : v t < 1) {D y : K} {B n : ℕ} {p : ℤ} {C M d R : ℝ}
    (hb : d + 1 - M * log (v t) + B * log (v t) ≤ -R)
    (hD : v D ≤ exp (d*n)) (hc : C ≤ exp n) (hy : v y ≤ C * (v t) ^ (B*n))
    (hp : (p : ℝ) ≤ M * n) :
    v (t ^ (-p) * (D * y)) ≤ exp (-R * n) := by
  have vp := v.pos_iff.mpr nt
  have hh : v y ≤ exp n * (v t) ^ (B*n) :=
    hy.trans (mul_le_mul_of_nonneg_right hc (pow_nonneg vp.le _))
  have power : (v t) ^ (B*n) = exp (((B*n : ℕ) : ℝ) * log (v t)) := by
    rw [exp_nat_mul, exp_log vp]
  rw [power] at hh
  rw [map_mul, map_mul, place_zpow v nt]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hD hh (apply_nonneg _ _) (exp_pos _).le)
    (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  push_cast
  linarith [mul_le_mul_of_nonpos_right hp (log_neg vp small).le,
    mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

#print axioms least_term
#print axioms least_estimate
#print axioms pivot_bound
#print axioms choose_precision
#print axioms normalized_estimate

end Cobham
