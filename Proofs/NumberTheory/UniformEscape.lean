import Proofs.NumberTheory.BalancedRecurrence
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp

/-!
# Uniform escape bounds for rational powers

The finite obstruction to balanced errors gives an upper bound linear
in the number of bits needed to bound the initial multiplier and its
reciprocal. The final theorems give quantitative bounds valid for all
arc positions, including a logarithmic lower bound for escape counts.

The width excess here is exponential in the chosen time horizon.
Its exponent is fixed by the proof. The draft's Theorem 2 allows any
prescribed positive exponent in the input height.
-/

namespace CriticalArc.Uniform

section

/-! ## A finite geometric estimate

The order comparison may incur a small error. Reserve a tolerance that
decreases by a factor of p for each additional symbol being compared.
This lets the final escape theorem enlarge a closed arc slightly.
-/

variable {d : ℕ → ℤ} {y : ℕ → ℝ} {p q L : ℕ}

/-- Allowed discrepancy when comparing k more steps. -/
noncomputable def tol (p k : ℕ) : ℝ := 1 / (4 * (p : ℝ) * p ^ k)

/-- The actual excess over the critical width after dividing by p. -/
noncomputable def width (p k : ℕ) : ℝ := (1 + tol p k) / p

lemma tol_pos (pp : 0 < (p : ℝ)) (k : ℕ) : 0 < tol p k := by
  unfold tol
  positivity

lemma tol_le (pp : 1 ≤ (p : ℝ)) {k l : ℕ} (le : k ≤ l) : tol p l ≤ tol p k := by
  have hp := zero_lt_one.trans_le pp
  unfold tol
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pp le) (by positivity))

lemma tol_step (pp : 0 < (p : ℝ)) (k : ℕ) : (p : ℝ) * tol p (k + 1) = tol p k := by
  unfold tol
  rw [pow_succ]
  field_simp

/-- The q contribution stays strictly below one even with both comparison
errors present. The discrete gap p - q ≥ 1 provides the slack. -/
lemma tol_slack (hq : 2 ≤ q) (hp : q < p) :
    tol p 0 + (q : ℝ) * width p L < 1 := by
  have qp : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have pq : (q : ℝ) + 1 ≤ p := by exact_mod_cast hp
  have pl : 1 ≤ (p : ℝ) := by linarith
  have pp := zero_lt_one.trans_le pl
  have le := tol_le pl (Nat.zero_le L)
  have exact' : (p : ℝ) * tol p 0 = 1/4 := by
    simp only [tol, pow_zero, mul_one]
    field_simp
  have e : (q : ℝ) * tol p L ≤ p * tol p 0 :=
    mul_le_mul (by linarith) le (tol_pos pp L).le pp.le
  have w : (p : ℝ) * width p L = 1 + tol p L := mul_div_cancel₀ _ pp.ne'
  apply lt_of_mul_lt_mul_left _ pp.le
  have hw := congrArg (fun t : ℝ => (q : ℝ) * t) w
  linarith only [hw, exact', e, pq]

/-- A factor comparison at depth k tolerates a possible reversal of
size tol p k. In the equal digit case this error expands at rate p/q.
A change of one reverses order to within the width excess. Only
corresponding positions in the two windows need to share an interval.
The global horizon L and the precision n may be different. -/
lemma compare_windows {n : ℕ} (hq : 2 ≤ q) (hp : q < p)
    (step : ∀ i < L, (d i : ℝ) = p * y i - q * y (i + 1))
    (k i j : ℕ) (hi : i + k ≤ L) (hj : j + k ≤ L) (hk : k ≤ n)
    (span : ∀ a ≤ k, |y (i+a) - y (j+a)| ≤ width p n) (cmp : y i - y j ≤ tol p k) :
    count d i k ≤ count d j k ∧ count d j k ≤ count d i k + 1 := by
  have ql : 1 ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have pl : 1 ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have qp := zero_lt_one.trans_le ql
  have pp := zero_lt_one.trans_le pl
  have slack := tol_slack (L := n) hq hp
  have width_eq : (p : ℝ) * width p n = 1 + tol p n := mul_div_cancel₀ _ pp.ne'
  induction k generalizing i j with
  | zero => simp [count]
  | succ k ih =>
    have h₁ := step i (by omega)
    have h₂ := step j (by omega)
    have up := mul_le_mul_of_nonneg_left cmp pp.le
    rw [tol_step pp] at up
    have down := mul_le_mul_of_nonneg_left
      (abs_sub_le_iff.mp (span 0 (by omega))).2 pp.le
    simp only [Nat.add_zero] at down
    have a := mul_le_mul_of_nonneg_left
      (abs_sub_le_iff.mp (span 1 (by omega))).2 qp.le
    have b := mul_le_mul_of_nonneg_left (abs_le.mp (span 1 (by omega))).2 qp.le
    have tail (r) (hr : r ≤ k) : |y (i+1+r) - y (j+1+r)| ≤ width p n := by
      rw [Nat.add_assoc,Nat.add_assoc]
      exact span (1+r) (by omega)
    have tk := tol_le pl (Nat.zero_le k)
    have tl := tol_le pl (show k ≤ n by omega)
    have lo : d i < d j + 1 := by
      have h : (d i : ℝ) < d j + 1 := by linarith only [h₁, h₂, up, a, tk, slack]
      exact_mod_cast h
    have high : d j < d i + 2 := by
      have h : (d j : ℝ) < d i + 2 := by
        linarith only [h₁, h₂, down, b, width_eq, tk, tl, slack]
      exact_mod_cast h
    have qt : tol p k ≤ (q : ℝ) * tol p k :=
      le_mul_of_one_le_left (tol_pos pp k).le ql
    simp only [count] -- unfold the two first letters
    rcases show d i = d j ∨ d j = d i + 1 by omega with eq | eq
    · have e : (d i : ℝ) = d j := by exact_mod_cast eq
      have next : y (i + 1) - y (j + 1) ≤ tol p k := by
        apply le_of_mul_le_mul_left _ qp
        linarith only [up, qt, e, h₁, h₂]
      have := ih (i + 1) (j + 1) (by omega) (by omega) (by omega) tail next
      omega
    · have e : (d j : ℝ) = d i + 1 := by exact_mod_cast eq
      have next : y (j + 1) - y (i + 1) ≤ tol p k := by
        apply le_of_mul_le_mul_left _ qp
        linarith only [down, qt, tl, width_eq, e, h₁, h₂]
      have := ih (j + 1) (i + 1) (by omega) (by omega) (by omega)
        (fun r hr => by rw [abs_sub_comm];exact tail r hr) next
      omega

#print axioms compare_windows

/-- A common interval for the whole record implies the paired
hypothesis by applying the diameter bound in both orders. -/
lemma compare_factors (hq : 2 ≤ q) (hp : q < p)
    (span : ∀ i j, i ≤ L → j ≤ L → y i - y j ≤ width p L)
    (step : ∀ i < L, (d i : ℝ) = p * y i - q * y (i + 1))
    (k i j : ℕ) (hi : i + k ≤ L) (hj : j + k ≤ L) (cmp : y i - y j ≤ tol p k) :
    count d i k ≤ count d j k ∧ count d j k ≤ count d i k + 1 := by
  apply compare_windows hq hp step k i j hi hj (show k ≤ L by omega) _ cmp
  intro a ha
  exact abs_sub_le_iff.mpr ⟨span _ _ (by omega) (by omega),span _ _ (by omega) (by omega)⟩

/-- Sorting each pair of starting remainders gives the finite balance
condition in both directions, including equality at the endpoints. -/
lemma finite_balance (hq : 2 ≤ q) (hp : q < p)
    (span : ∀ i j, i ≤ L → j ≤ L → y i - y j ≤ width p L)
    (step : ∀ i < L, (d i : ℝ) = p * y i - q * y (i + 1)) : BalancedOn d L := by
  intro i j k hi hj
  have po := (tol_pos (p := p) (by exact_mod_cast (by omega : 0 < p)) k).le
  rcases le_total (y i) (y j) with le | le
  · have := compare_factors hq hp span step k i j hi hj ((sub_nonpos.mpr le).trans po)
    omega
  · exact (compare_factors hq hp span step k j i hj hi ((sub_nonpos.mpr le).trans po)).2

end

section

variable {p q H L : ℕ} {β ξ x : ℝ}

/-- The chosen width includes the critical arc, and is below one.
This keeps the normalized real representatives bounded by two. -/
lemma width_bounds (hq : 2 ≤ q) (hp : q < p) (L : ℕ) :
    1 / (p : ℝ) < width p L ∧ width p L < 1 := by
  have pl : 1 ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have pp := zero_lt_one.trans_le pl
  have ql : 1 ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have gt : 1 / (p : ℝ) < width p L :=
    (div_lt_div_iff_of_pos_right pp).mpr (lt_add_of_pos_right _ (tol_pos pp L))
  have wp := (one_div_pos.mpr pp).trans gt
  have low := le_mul_of_one_le_left wp.le ql
  exact ⟨gt, by linarith [tol_slack (L := L) hq hp, tol_pos pp 0]⟩

/-- A fixed shift beyond H makes even the smallest admissible starting
magnitude grow by more than one per step. The upper bound uses the same
shift and remains exponential in H. -/
lemma shift_bounds (hb : 1 < β) {t : ℕ} (ht : 1 < β ^ t * (β - 1))
    (lo : 1 ≤ |ξ| * β ^ H) (hi : |ξ| ≤ β ^ H) :
    1 < |ξ * β ^ (H + t)| * (β - 1) ∧ |ξ * β ^ (H + t)| ≤ β ^ (2 * H + t) := by
  have bp := zero_lt_one.trans hb
  rw [abs_mul, abs_of_pos (pow_pos bp _), pow_add β H, ← mul_assoc]
  constructor
  · rw [mul_assoc]
    exact ht.trans_le (le_mul_of_one_le_left (zero_lt_one.trans ht).le lo)
  · rw [two_mul, pow_add β (H + H), pow_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi
      (pow_pos bp _).le) (pow_pos bp _).le

/-- Moving the left endpoint into [0,1) changes every integral lift by
the same integer. The interval itself is kept whole when it wraps. -/
lemma lifts (hq : 2 ≤ q) (hp : q < p) {s : ℝ}
    (inside : ∀ i ≤ L, InArc s (width p L) (x * β ^ i)) :
    ∃ g : ℕ → ℤ, ∃ y : ℕ → ℝ,
      (∀ i, y i = x * β ^ i - g i) ∧ (∀ i ≤ L, |y i| ≤ 2) ∧
      ∀ i j, i ≤ L → j ≤ L → y i - y j ≤ width p L := by
  have all (i : ℕ) : ∃ z : ℤ, i ≤ L →
      Int.fract s ≤ x * β ^ i - z ∧ x * β ^ i - z ≤ Int.fract s + width p L := by
    by_cases inRange : i ≤ L
    · obtain ⟨z, lo, hi⟩ := inside i inRange
      refine ⟨z+⌊s⌋, fun _ => ?_⟩
      rw [Int.cast_add, Int.fract]
      constructor <;> linarith
    · exact ⟨0, fun h => (inRange h).elim⟩
  choose g hg using all
  refine ⟨g, fun i => x * β ^ i - g i, fun _ => rfl,?_,?_⟩
  · intro i hi
    rw [abs_le]
    constructor <;> linarith [(hg i hi).1,(hg i hi).2, Int.fract_nonneg s,
      Int.fract_lt_one s,(width_bounds hq hp L).2]
  · intro i j hi hj
    linarith [(hg i hi).2,(hg j hj).1]

/-- A uniform height exponent valid for all H ≥ 1. The bounded real
remainder costs a factor of at most three on top of the orbit size. -/
lemma lift_height (hb : 1 < β) (t : ℕ) :
    ∃ A : ℕ, ∀ H : ℕ, 0 < H → ∀ x : ℝ, |x| ≤ β ^ (2 * H + t) →
      ∀ (i : ℕ) (z : ℤ), |x * β ^ i - z| ≤ 2 → |z| ≤ (2 : ℤ) ^ (A * (H + i)) := by
  obtain ⟨A, ha⟩ := pow_unbounded_of_one_lt (3 * β ^ (2 + t)) (by norm_num : (1 : ℝ) < 2)
  refine ⟨A, fun H hH x hx i z hz => ?_⟩
  have bp := zero_lt_one.trans hb
  have upper : |(z : ℝ)| ≤ 3 * β ^ (2 * H + t + i) := by
    have size := mul_le_mul_of_nonneg_right hx (pow_pos bp i).le
    rw [← pow_add] at size
    have tri := abs_sub (x * β ^ i) (x * β ^ i - z)
    rw [sub_sub_cancel, abs_mul, abs_of_pos (pow_pos bp _)] at tri
    linarith [one_le_pow₀ hb.le (n := 2 * H + t + i)]
  have e : 2 * H + t + i ≤ (2 + t) * (H + i) := by
    have l := Nat.le_mul_of_pos_right t (show 0 < H + i by omega)
    rw [add_mul]
    omega
  have three : (3 : ℝ) ≤ 3 ^ (H + i) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
      (by omega : 1 ≤ H + i)
  have le : |(z : ℝ)| ≤ (2 : ℝ) ^ (A * (H + i)) := by
    rw [pow_mul]
    apply upper.trans
    apply le_trans _ (pow_le_pow_left₀ (by positivity) ha.le (H + i))
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul three (pow_le_pow_right₀ hb.le e) (by positivity) (by positivity)
  exact_mod_cast le

/-- The normalized lifts yield precisely the finite recurrence forbidden
by the balanced obstruction. Distinctness uses only the width, so the
argument handles either sign of the multiplier. -/
lemma trapped_segment (hq : 2 ≤ q) (hp : q < p) (hb : 1 < β)
    (ratio : (q : ℝ) * β = p) (gap : 1 < |x| * (β - 1)) {s : ℝ}
    {A : ℕ} (size : ∀ (i : ℕ) (z : ℤ), |x * β ^ i - z| ≤ 2 → |z| ≤ (2 : ℤ) ^ (A * (H + i)))
    (inside : ∀ i ≤ L, InArc s (width p L) (x * β ^ i)) :
    ∃ d, BalancedOn d L ∧ Nonempty (Segment p q A H L d) := by
  obtain ⟨g, y, val, small, span⟩ := lifts hq hp inside
  have step (i : ℕ) (_ : i < L) :
      (digit p q g i : ℝ) = p * y i - q * y (i + 1) := by
    simp only [digit, Int.cast_sub, Int.cast_mul, Int.cast_natCast, val, pow_succ]
    linear_combination x * β ^ i * ratio
  refine ⟨digit p q g, finite_balance hq hp span step, ⟨⟨g,?_,?_, fun _ _ _ _ eq => eq⟩⟩⟩
  · intro i j lt hj he
    have big : β ^ i * β ≤ β ^ j := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hb.le lt
    have diff : β - 1 ≤ β ^ j - β ^ i := by nlinarith [one_le_pow₀ hb.le (n := i)]
    have val' : |y j - y i| = |x| * (β ^ j - β ^ i) := by
      rw [val, val, he, sub_sub_sub_cancel_right,← mul_sub, abs_mul,
        abs_of_nonneg ((sub_pos.mpr hb).le.trans diff)]
    have w := (width_bounds hq hp L).2
    have close : |y j - y i| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [span i j (by omega) hj, span j i hj (by omega)]
    rw [val'] at close
    exact (gap.trans_le (mul_le_mul_of_nonneg_left diff (abs_nonneg _))).not_ge close.le
  · intro i hi
    exact size i _ (by rw [← val i]; exact small i hi)

end

section
variable {p q H C : ℕ} {ξ β : ℝ}

/-- Monotonicity of the width budget as the time horizon increases. -/
lemma width_le (pp : 1 ≤ (p : ℝ)) {i j : ℕ} (le : i ≤ j) : width p j ≤ width p i :=
  div_le_div_of_nonneg_right (add_le_add_right (tol_le pp le) _)
    (zero_le_one.trans pp)

/-- Escape property at a given multiplier of H. We allow any smaller
width since the same escape point works for all narrower intervals.
The lower bound is written without division so it applies to either sign. -/
def Escape (p : ℕ) (β : ℝ) (C : ℕ) : Prop :=
  ∀ H : ℕ, 1 ≤ H → ∀ ξ : ℝ, 1 ≤ |ξ| * β ^ H → |ξ| ≤ β ^ H →
    ∀ s w : ℝ, w ≤ width p (C * H) → ∃ i ≤ C * H, ¬ InArc s w (ξ * β ^ i)

/-- Uniform logarithmic-time escape including a strictly positive
width excess. The constants depend only on the reduced base. -/
theorem uniform_escape (hq : 2 ≤ q) (hp : q < p) (hc : p.Coprime q) :
    ∃ C : ℕ, 0 < C ∧ Escape p ((p : ℝ)/q) C := by
  let b := (p : ℝ)/q
  have qp : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have pl : 1 ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hb : 1 < b := (one_lt_div qp).mpr (by exact_mod_cast hp)
  have ratio : (q : ℝ) * b = p := mul_div_cancel₀ _ qp.ne'
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (1/(b - 1)) hb
  rw [div_lt_iff₀ (sub_pos.mpr hb)] at ht
  obtain ⟨A, height⟩ := lift_height hb t
  obtain ⟨D, _, bound⟩ := balanced_obstruction hq hp hc A
  let C := 1 + t + D
  refine ⟨C, by unfold C; omega,?_⟩
  intro H hh ξ lo hi s w hw
  by_contra! all
  let x := ξ * b ^ (H + t)
  obtain ⟨gap, sz⟩ := shift_bounds hb ht lo hi
  have cuts : H + t + D * H ≤ C * H := by
    have := Nat.le_mul_of_pos_right t hh
    unfold C
    rw [add_mul, add_mul, one_mul]
    omega
  have inside (i : ℕ) (le : i ≤ D * H) :
      InArc s (width p (D * H)) (x * b ^ i) := by
    obtain ⟨z, l, r⟩ := all (H + t + i) (by omega)
    have small := hw.trans (width_le pl (by omega : D * H ≤ C * H))
    unfold x
    rw [mul_assoc, ← pow_add]
    exact ⟨z, l, r.trans (add_le_add_right small _)⟩
  obtain ⟨d, bal, ⟨S⟩⟩ := trapped_segment hq hp hb ratio gap (height H hh x sz) inside
  exact (bound H hh d bal).false S

/-- A second form in terms of a product and an explicit excess term.
Both the denominator 4 and the two extra powers of p come from reserving
room in the one-step comparison. -/
lemma width_formula (p k : ℕ) :
    width p k = 1/(p : ℝ) + 1/(4 * (p : ℝ) ^ (k + 2)) := by
  unfold width tol
  rw [add_div, div_div]
  congr 2
  ring

/-- A fixed multiplier eventually has an escape on every multiplicative
time interval [J,BJ], uniformly in the position of the arc. -/
theorem escape_windows (hq : 2 ≤ q) (hp : q < p) (hc : p.Coprime q) :
    ∃ B : ℕ, 1 < B ∧ ∀ ξ : ℝ, ξ ≠ 0 → ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ s : ℝ,
      ∃ j, J ≤ j ∧ j ≤ B * J ∧ ¬ InArc s (1/(p : ℝ)) (ξ * ((p : ℝ)/q) ^ j) := by
  obtain ⟨C, cp, escape⟩ := uniform_escape hq hp hc
  let b := (p : ℝ)/q
  have qp : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hb : 1 < b := (one_lt_div qp).mpr (by exact_mod_cast hp)
  have bp := zero_lt_one.trans hb
  refine ⟨1 + 2 * C, by omega, fun ξ nz => ?_⟩
  have xp := abs_pos.mpr nz
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (max |ξ| (1/|ξ|)) hb
  refine ⟨a + 1, fun J hj s => ?_⟩
  have scale := ha.trans_le (pow_le_pow_right₀ hb.le (by omega : a ≤ J))
  obtain ⟨up, down⟩ := max_lt_iff.mp scale
  rw [div_lt_iff₀ xp, mul_comm] at down
  have lo : 1 ≤ |ξ * b ^ J| * b ^ (2 * J) := by
    rw [abs_mul, abs_of_pos (pow_pos bp _)]
    exact one_le_mul_of_one_le_of_one_le down.le (one_le_pow₀ hb.le)
  have hi : |ξ * b ^ J| ≤ b ^ (2 * J) := by
    rw [abs_mul, abs_of_pos (pow_pos bp _), two_mul, pow_add]
    exact mul_le_mul_of_nonneg_right up.le (pow_pos bp _).le
  obtain ⟨i, le, out⟩ := escape (2 * J) (by omega) _ lo hi s _ (width_bounds hq hp _).1.le
  refine ⟨J + i, by omega,?_,?_⟩
  · rw [add_mul, one_mul, mul_assoc, mul_left_comm]
    exact Nat.add_le_add_left le J
  · rw [pow_add,← mul_assoc]
    exact out

#print axioms uniform_escape
#print axioms escape_windows
end

section

variable {p q : ℕ}

/-- One escape in every geometric time window, with a width allowance
computed at the far endpoint. The lower endpoint N may be chosen freely
after the magnitude bounds are met. -/
lemma geometric_windows (hq : 2 ≤ q) (hp : q < p) (hc : p.Coprime q) :
    ∃ B : ℕ, 1 < B ∧ ∀ (H : ℕ), 1 ≤ H → ∀ ξ : ℝ,
      1 ≤ |ξ| * ((p : ℝ)/q) ^ H → |ξ| ≤ ((p : ℝ)/q) ^ H →
      ∀ N ≥ H, ∀ s w : ℝ, w ≤ width p (B * N) →
        ∃ j, N ≤ j ∧ j < B * N ∧ ¬ InArc s w (ξ * ((p : ℝ)/q) ^ j) := by
  obtain ⟨C, cp, escape⟩ := uniform_escape hq hp hc
  let b := (p : ℝ)/q
  have qp : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hb : 1 < b := (one_lt_div qp).mpr (by exact_mod_cast hp)
  have bp := zero_lt_one.trans hb
  have pl : 1 ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  let B := 2 + 2 * C
  refine ⟨B, by unfold B; omega, fun H hh ξ lo hi N hn s w hw => ?_⟩
  have grow := pow_le_pow_right₀ hb.le hn
  have lo' : 1 ≤ |ξ * b ^ N| * b ^ (2 * N) := by
    rw [abs_mul, abs_of_pos (pow_pos bp _)]
    apply one_le_mul_of_one_le_of_one_le _ (one_le_pow₀ hb.le)
    exact lo.trans (mul_le_mul_of_nonneg_left grow (abs_nonneg _))
  have hi' : |ξ * b ^ N| ≤ b ^ (2 * N) := by
    rw [abs_mul, abs_of_pos (pow_pos bp _), two_mul, pow_add]
    exact mul_le_mul_of_nonneg_right (hi.trans grow) (pow_pos bp _).le
  have len : N + C * (2 * N) < B * N := by
    rw [show B * N = 2 * N + C * (2 * N) by unfold B; ring]
    omega
  obtain ⟨i, le, out⟩ := escape (2 * N) (by omega) _ lo' hi' s w (hw.trans (width_le pl (by omega)))
  refine ⟨N + i, by omega, by omega,?_⟩
  rw [pow_add,← mul_assoc]
  exact out

/-- At least k distinct escapes by B^k H, with B independent of k and H.
Thus the number of escapes from an exact-width arc grows at least
logarithmically in time. A common positive width excess is also possible
for each finite horizon. No numerical value for B is extracted. -/
theorem many_escapes (hq : 2 ≤ q) (hp : q < p) (hc : p.Coprime q) :
    ∃ B : ℕ, 1 < B ∧ ∀ H : ℕ, 1 ≤ H → ∀ ξ : ℝ,
      1 ≤ |ξ| * ((p : ℝ)/q) ^ H → |ξ| ≤ ((p : ℝ)/q) ^ H →
      ∀ (k : ℕ) (s w : ℝ), w ≤ 1/(p : ℝ) + 1/(4 * (p : ℝ) ^ (B ^ k * H + 2)) →
        ∃ S : Finset ℕ, S.card = k ∧ ∀ j ∈ S,
          H ≤ j ∧ j < B ^ k * H ∧ ¬ InArc s w (ξ * ((p : ℝ)/q) ^ j) := by
  obtain ⟨B, hB, win⟩ := geometric_windows hq hp hc
  have pl : 1 ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  refine ⟨B, hB, fun H hh ξ lo hi k s w => ?_⟩
  simp only [← width_formula]
  induction k with
  | zero => exact fun _ => ⟨∅, by simp, by simp⟩
  | succ k ih =>
    intro hw
    have low : H ≤ B ^ k * H := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
    have next : B ^ k * H ≤ B ^ (k + 1) * H :=
      Nat.mul_le_mul_right H (Nat.pow_le_pow_right (by omega) (by omega))
    obtain ⟨S, card, inside⟩ := ih (hw.trans (width_le pl next))
    rw [pow_succ', mul_assoc] at hw
    obtain ⟨j, lj, uj, out⟩ := win H hh ξ lo hi _ low s w hw
    have fresh : j ∉ S := fun h => lj.not_gt (inside j h).2.1
    refine ⟨insert j S, by rw [Finset.card_insert_of_notMem fresh, card],?_⟩
    intro i mem
    rcases Finset.mem_insert.mp mem with eq | old
    · subst i
      rw [pow_succ', mul_assoc]
      exact ⟨low.trans lj, uj, out⟩
    · obtain ⟨l, r, e⟩ := inside i old
      exact ⟨l, r.trans_le next, e⟩

#print axioms many_escapes
end

section
variable {p q : ℕ}

/-- Explicit integer logarithm form. For each fixed nonzero multiplier
the cutoff H is independent of N and of the left endpoint s. There are
at least floor(log base B of floor(N/H)) escapes strictly before N. -/
theorem logarithmic_escapes (hq : 2 ≤ q) (hp : q < p) (hc : p.Coprime q) :
    ∃ B : ℕ, 1 < B ∧ ∀ ξ : ℝ, ξ ≠ 0 → ∃ H : ℕ, 0 < H ∧
      ∀ N ≥ H, ∀ s : ℝ, ∃ S : Finset ℕ, S.card = Nat.log B (N/H) ∧
        ∀ j ∈ S, H ≤ j ∧ j < N ∧ ¬ InArc s (1/(p : ℝ)) (ξ * ((p : ℝ)/q) ^ j) := by
  obtain ⟨B, bp, many⟩ := many_escapes hq hp hc
  refine ⟨B, bp, fun ξ nz => ?_⟩
  let b := (p : ℝ)/q
  have qp : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hb : 1 < b := (one_lt_div qp).mpr (by exact_mod_cast hp)
  obtain ⟨t, h⟩ := pow_unbounded_of_one_lt (max |ξ| (1/|ξ|)) hb
  let H := t + 1
  have pos : 0 < H := Nat.succ_pos _
  obtain ⟨up, down⟩ := max_lt_iff.mp (h.trans_le (pow_le_pow_right₀ hb.le (Nat.le_succ t)))
  rw [div_lt_iff₀ (abs_pos.mpr nz), mul_comm] at down
  refine ⟨H, pos, fun N hn s => ?_⟩
  let k := Nat.log B (N/H)
  have reach : B ^ k * H ≤ N :=
    (Nat.le_div_iff_mul_le pos).mp (Nat.pow_log_le_self B (Nat.div_pos hn pos).ne')
  obtain ⟨S, card, esc⟩ := many H pos ξ down.le up.le k s (1/(p : ℝ))
    (by apply le_add_of_nonneg_right; positivity)
  refine ⟨S, card, fun j mem => ?_⟩
  obtain ⟨lo, hi, out⟩ := esc j mem
  exact ⟨lo, hi.trans_le reach, out⟩

#print axioms logarithmic_escapes
end

end CriticalArc.Uniform
