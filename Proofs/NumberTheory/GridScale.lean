import Proofs.NumberTheory.RecordGrid
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Converting a finite count on a geometric grid into a logarithmic gain

The analytic calculation is independent of the base or the number
field. R is the ratio between a tested length and the maximum allowed
start, in the order maximum / length. The number of samples needed to
beat C R² log R is only floor(C R² log R) + 1.
-/
noncomputable section
namespace CriticalArc.Records
open Real Filter Finset

/-- At large x even a fixed multiple of log x fits below √x.
This form also permits real constants much larger than one. -/
theorem eventually_log_small (D : ℝ) (hd : 0 < D) :
    ∀ᶠ x : ℝ in atTop, D*log x ≤ √x := by
  filter_upwards [(isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).bound
    (inv_pos.mpr hd),eventually_ge_atTop (1:ℝ)] with x h hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hx),
    ← sqrt_eq_rpow,abs_of_nonneg (sqrt_nonneg _)] at h
  exact (le_inv_mul_iff₀ hd).mp h

/-- Control the logarithmic cost of the grid without any estimate
of the positions of the exceptional intervals. -/
theorem grid_cost {C c L : ℝ} (hc : 0 < c) (small : c ≤ 1)
    (hC : 0 < C) (hl : 1 ≤ L) (ll : 1 ≤ log L) {R : ℕ} (rp : 1 ≤ R)
    (size : (R : ℝ) ≤ c*√L/log L) {i : ℕ} (le : (i : ℝ) ≤ C*R^2*log R) :
    (i : ℝ)*log R ≤ C*c^2*L := by
  have lp : 0 < log L := zero_lt_one.trans_le ll
  have sq : (√L)^2 = L := sq_sqrt (by linarith)
  have rs : (R : ℝ) ≤ L := by
    have a : c*√L ≤ √L := mul_le_of_le_one_left (sqrt_nonneg _) small
    have b : √L ≤ L := by nlinarith [sqrt_nonneg L]
    exact size.trans ((div_le_self (by positivity) ll).trans (a.trans b))
  have rn : 1 ≤ (R : ℝ) := by exact_mod_cast rp
  have rl : 0 ≤ log R := log_nonneg rn
  have bound : R*log R ≤ c*√L :=
    (mul_le_mul_of_nonneg_left (log_le_log (by linarith : 0 < (R : ℝ)) rs)
      (Nat.cast_nonneg R)).trans ((le_div_iff₀ lp).mp size)
  calc
    _ ≤ C*R^2*log R*log R := mul_le_mul_of_nonneg_right le rl
    _ = C*(R*log R)^2 := by ring
    _ ≤ C*(c*√L)^2 := by gcongr
    _ = C*c^2*L := by rw [mul_pow,sq]; ring

/-- If the finite grid starts at ceil(T^a), its last point is still
at most T^b. The spare exponent is used to pay for rounding up. -/
theorem grid_inside {T a b : ℝ} (ht : 1 < T) (ha : 0 < a)
    (margin : log 2 ≤ (b-a)/2*log T) {R i : ℕ} (rp : 1 ≤ R)
    (cost : (i : ℝ)*log R ≤ (b-a)/6*log T) :
    T^a ≤ (grid ⌈T^a⌉₊ R i : ℝ) ∧ (grid ⌈T^a⌉₊ R i : ℝ) ≤ T^b := by
  let k := ⌈T^a⌉₊
  have floor : T^a ≤ (k : ℝ) := Nat.le_ceil _
  have one : 1 ≤ T^a := Real.one_le_rpow ht.le ha.le
  have kp := one.trans floor
  have kpos := zero_lt_one.trans_le kp
  have kbound : (k : ℝ) ≤ 2*T^a := by
    have hh : (k : ℝ) < T^a + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have rr : 0 < R := rp
  constructor
  · exact floor.trans (by exact_mod_cast Nat.le_mul_of_pos_right k (show 0 < (R^3)^i by positivity))
  · change (grid k R i : ℝ) ≤ T^b
    rw [grid,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
    have ht' := zero_lt_one.trans ht
    rw [← Real.log_le_log_iff (by positivity) (by positivity),log_mul kpos.ne' (by positivity),
      Real.log_pow,Real.log_pow,Real.log_rpow ht']
    have h := Real.log_le_log kpos kbound
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow ht'] at h
    push_cast
    linarith

/-- A purely numerical grid. All constants, including the starting
threshold R₀, are fixed before T. This is where the logarithm of
the logarithm in the final gain enters. -/
theorem abundant_grid {a b C : ℝ} (ha : 0 < a) (ab : a < b) (hC : 0 < C) (R₀ : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop, ∃ R N : ℕ,
      R₀ ≤ R ∧ 2 ≤ R ∧
      c*√(log T)/log (log T) ≤ ((R-1 : ℕ) : ℝ) ∧
      C*R^2*log R < N ∧
      ∀ i ∈ range N, T^a ≤ (grid ⌈T^a⌉₊ R i : ℝ) ∧ (grid ⌈T^a⌉₊ R i : ℝ) ≤ T^b := by
  let c := min 1 (√((b-a)/(6*C)))
  have cp : 0 < c := by unfold c; have := sub_pos.mpr ab; positivity
  have c1 : c ≤ 1 := min_le_left _ _
  have cc : C*c^2 ≤ (b-a)/6 := by
    have h : c^2 ≤ (√((b-a)/(6*C)))^2 := by gcongr; exact min_le_right _ _
    rw [sq_sqrt (by have := sub_pos.mpr ab; positivity),le_div_iff₀ (by positivity)] at h
    linarith
  refine ⟨c/2,by positivity,?_⟩
  have den : 0 < (b-a)/2 := by linarith
  filter_upwards [eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop (log 2/((b-a)/2)),
    tendsto_log_atTop.eventually (eventually_log_small (((R₀ : ℝ)+4)/c) (by positivity))]
    with T ht hl ll margin big
  let L := log T
  let z := c*√L/log L
  have lp : 0 < log L := zero_lt_one.trans_le ll
  have large : (R₀ : ℝ)+4 ≤ z := by
    rw [div_mul_eq_mul_div,div_le_iff₀ cp] at big
    apply (le_div_iff₀ lp).mpr
    exact big.trans_eq (mul_comm _ _)
  let R := ⌊z⌋₊
  let N := ⌊C*R^2*log R⌋₊+1
  have lower : z < (R : ℝ)+1 := Nat.lt_floor_add_one _
  have rp : 2 ≤ R := by exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) R₀] : (2:ℝ) ≤ R)
  have upper : (R : ℝ) ≤ z := Nat.floor_le (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
  refine ⟨R,N,?_,rp,?_,?_,?_⟩
  · exact_mod_cast (by linarith : (R₀ : ℝ) ≤ R)
  · rw [Nat.cast_sub (by omega : 1 ≤ R),Nat.cast_one]
    have half : c/2*√(log T)/log (log T) = z/2 := by unfold z L; ring
    rw [half]
    linarith [Nat.cast_nonneg (α := ℝ) R₀]
  · unfold N
    rw [Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  · intro i hi
    have ir : (i : ℝ) ≤ C*R^2*log R := by
      have ir' : i ≤ ⌊C*R^2*log R⌋₊ := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have lr : 0 ≤ log R := log_nonneg (by exact_mod_cast (show 1 ≤ R by omega))
      exact (Nat.cast_le.mpr ir').trans (Nat.floor_le (by positivity))
    have cost := grid_cost cp c1 hC hl ll (show 1 ≤ R by omega) upper ir
    apply grid_inside ht ha _ (by omega : 1 ≤ R)
    · exact cost.trans (mul_le_mul_of_nonneg_right cc (zero_le_one.trans hl))
    · exact (div_le_iff₀ den).mp margin |>.trans_eq (mul_comm _ _)

/-- Transfer a uniform estimate on low-complexity grids to the
finite-record target, retaining the order of the word and length
quantifiers. The family of allowed records can depend on T. -/
theorem gain_of_grid_bound {a b C : ℝ} (ha : 0 < a) (ab : a < b) (hC : 0 < C) (R₀ : ℕ)
    (family : ℕ → Set (ℕ → ℤ))
    (bound : ∀ᶠ T : ℕ in atTop, ∀ d ∈ family T, ∀ R N : ℕ, R₀ ≤ R → 2 ≤ R →
      (∀ i ∈ range N, ((grid ⌈(T : ℝ)^a⌉₊ R i : ℕ) : ℝ) ≤ (T : ℝ)^b) →
      (∀ i ∈ range N, let k := grid ⌈(T : ℝ)^a⌉₊ R i
                      (recordFactors d T k).card ≤ (R-1)*k) →
      (N : ℝ) ≤ C*R^2*log R) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop, ∀ d ∈ family T, ∃ k : ℕ,
      (T : ℝ)^a ≤ k ∧ (k : ℝ) ≤ (T : ℝ)^b ∧
      c*k*√(log T)/log (log T) < (recordFactors d T k).card := by
  obtain ⟨c,cp,many⟩ := abundant_grid ha ab hC R₀
  refine ⟨c,cp,?_⟩
  filter_upwards [bound,tendsto_natCast_atTop_atTop.eventually many] with T h count
  intro d hd
  obtain ⟨R,N,hr,rp,rate,large,sizes⟩ := count
  by_contra! bad
  refine large.not_ge (h d hd R N hr rp (fun i hi => (sizes i hi).2) ?_)
  intro i hi
  let k := grid ⌈(T : ℝ)^a⌉₊ R i
  have h1 := bad k (sizes i hi).1 (sizes i hi).2
  have h2 := mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg (α := ℝ) k)
  have h3 : ((recordFactors d T k).card : ℝ) ≤ ((R-1 : ℕ) : ℝ)*k :=
    h1.trans (le_trans (by apply le_of_eq; ring) h2)
  exact_mod_cast h3

#print axioms gain_of_grid_bound
#print axioms grid_cost
#print axioms abundant_grid
end CriticalArc.Records
