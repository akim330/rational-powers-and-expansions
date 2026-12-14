import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Order.Preorder.Finite

/-!
# Critical arcs for powers of a rational number

The target is Theorem 1 of *Escape from critical arcs for rational powers*
(12 December 2026). The final declarations are
`flatto_lagarias_pollington`, `infinite_escapes` and
`flatto_lagarias_pollington_half_open`.

The exact width gives an order rule on the remainders. This rule
allows induction on two return words. The limiting binary word is balanced
and aperiodic, so its prefix counts have exposed points arbitrarily far out.
An integer auxiliary polynomial can therefore have high vanishing order
without vanishing identically on the prefix series. Reduction modulo two
powers of q gives a contradiction. All series computations here are finite.

See Research/Strategies.md for the mathematical argument and the distinction
between this proof and the manuscript's stronger finite theorems.
-/

namespace CriticalArc

/-! ## Integer lifts, ordered prefixes and the elementary range -/

section

/-- A closed arc is the image of a closed real interval under reduction modulo one.
The witness can have either sign, and the interval may cross an integer. -/
def InArc (s w x : ℝ) : Prop := ∃ z : ℤ, s ≤ x - z ∧ x - z ≤ s + w

/-- A digit is the integral discrepancy in the recurrence for the chosen lifts.
The definition applies even when the next integer part is negative. -/
def digit (p q : ℕ) (g : ℕ → ℤ) (i : ℕ) : ℤ := q * g (i + 1) - p * g i

/-- A prefix sum starting at position i. Recursing from the front lets us
compare tails immediately after the first letter. -/
def count (d : ℕ → ℤ) (i : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => d i + count d (i + 1) k

/-- Order on the remainders agrees with digit order. Equal letters preserve
order at the next step, while a unit jump reverses it (possibly to equality). -/
def OrderedCode (d : ℕ → ℤ) (y : ℕ → ℝ) : Prop :=
  ∀ i j, y i ≤ y j →
    (d i = d j ∧ y (i + 1) ≤ y (j + 1)) ∨ (d j = d i + 1 ∧ y (j + 1) ≤ y (i + 1))

variable {d : ℕ → ℤ} {y : ℕ → ℝ} {p q : ℕ}

/-- The full endpoint argument. The strict inequality q < p rules out a
negative jump even at the extremes of a closed arc. -/
theorem ordered_of_width (hq : 0 < (q : ℝ)) (hp : (q : ℝ) < p)
    (hw : ∀ i j, (p : ℝ) * (y i - y j) ≤ 1)
    (hd : ∀ i, (d i : ℝ) = p * y i - q * y (i + 1)) : OrderedCode d y := by
  have short (i j : ℕ) : (q : ℝ) * (y i - y j) < 1 := by
    by_cases h : y i ≤ y j
    · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hq.le (sub_nonpos.mpr h)) zero_lt_one
    · exact (mul_lt_mul_of_pos_right hp (sub_pos.mpr (lt_of_not_ge h))).trans_le (hw i j)
  intro i j hij
  have up := mul_le_mul_of_nonneg_left hij (hq.trans hp).le
  have lo : d i < d j + 1 := by
    have h : (d i : ℝ) < d j + 1 := by linarith [hd i, hd j, short (j + 1) (i + 1)]
    exact_mod_cast h
  have hi : d j < d i + 2 := by
    have h : (d j : ℝ) < d i + 2 := by linarith [hd i, hd j, short (i + 1) (j + 1), hw j i]
    exact_mod_cast h
  rcases show d i = d j ∨ d j = d i + 1 by omega with h | h
  · left
    refine ⟨h, le_of_mul_le_mul_left ?_ hq⟩
    have he : (d i : ℝ) = d j := by exact_mod_cast h
    linarith [hd i, hd j]
  · right
    refine ⟨h, le_of_mul_le_mul_left ?_ hq⟩
    have he : (d j : ℝ) = d i + 1 := by exact_mod_cast h
    linarith [hd i, hd j, hw j i]

/-- In the second branch the gain of one in the first letter pays for
the possible loss of one in the oppositely ordered suffix. -/
theorem OrderedCode.balance (h : OrderedCode d y) (k i j : ℕ) (hij : y i ≤ y j) :
    count d i k ≤ count d j k ∧ count d j k ≤ count d i k + 1 := by
  induction k generalizing i j with
  | zero => simp [count]
  | succ k ih =>
    simp only [count]
    rcases h i j hij with ⟨e, hy⟩ | ⟨e, hy⟩
    · have := ih _ _ hy
      omega
    · have := ih _ _ hy
      omega

/-- Sum of the k nonempty prefix counts. In remainder order it increases
by at most k, and a tie forces every individual prefix count to agree. -/
def rank (d : ℕ → ℤ) (i : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => rank d i k + count d i (k + 1)

/-- Equality of blocks includes overlaps, and includes the empty block. -/
def Agree (d : ℕ → ℤ) (i j k : ℕ) : Prop := ∀ a < k, d (i + a) = d (j + a)

/-- Removing the last term recovers the previous prefix sum. -/
theorem count_succ (i k : ℕ) : count d i (k + 1) = count d i k + d (i + k) := by
  induction k generalizing i with
  | zero => simp [count]
  | succ k ih =>
    rw [count, ih, count, add_assoc (d i), show i + 1 + k = i + (k + 1) by omega]

/-- This packages the range and the equality case in one induction. -/
theorem OrderedCode.rank_spec (h : OrderedCode d y) (k i j : ℕ) (hij : y i ≤ y j) :
    rank d i k ≤ rank d j k ∧ rank d j k ≤ rank d i k + k ∧
    (rank d i k = rank d j k → count d i k = count d j k ∧ Agree d i j k) := by
  induction k with
  | zero => simp [rank, count, Agree]
  | succ k ih =>
    have hc := h.balance (k + 1) i j hij
    simp only [rank, Nat.cast_succ]
    refine ⟨by omega, by omega, fun he => ?_⟩
    obtain ⟨prev, same⟩ := ih.2.2 (by omega)
    refine ⟨by omega, fun a ha => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with lt | rfl
    · exact same a lt
    · have tie : count d i (a + 1) = count d j (a + 1) := by omega
      rw [count_succ, count_succ (d := d) j] at tie
      omega

/-- Among any k+2 positions there must be a repeated k-block. Taking
a minimum rank accommodates negative letters without renumbering them. -/
theorem OrderedCode.repeat_block (h : OrderedCode d y) (k : ℕ) :
    ∃ i j, i < j ∧ j ≤ k + 1 ∧ Agree d i j k := by
  let r := fun i => rank d i k
  let s := Finset.range (k + 2)
  obtain ⟨b, _, hb⟩ := Finset.exists_min_image s r (by simp [s])
  have maps : ∀ i ∈ s, r i ∈ Finset.Icc (r b) (r b + k) := by
    intro i hi
    refine Finset.mem_Icc.mpr ⟨hb i hi, ?_⟩
    rcases le_total (y b) (y i) with hbi | hib
    · exact (h.rank_spec k b i hbi).2.1
    · exact (h.rank_spec k i b hib).1.trans (le_add_of_nonneg_right (by positivity))
  have card : (Finset.Icc (r b) (r b + k)).card < s.card := by
    rw [Int.card_Icc, show s = Finset.range (k + 2) from rfl, Finset.card_range]
    omega
  obtain ⟨i, hi, j, hj, ne, eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to card maps
  have same : Agree d i j k := by
    rcases le_total (y i) (y j) with hij | hji
    · exact ((h.rank_spec k i j hij).2.2 eq).2
    · exact fun a ha => (((h.rank_spec k j i hji).2.2 eq.symm).2 a ha).symm
  simp only [s, Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨i, j, lt, by omega, same⟩
  · exact ⟨j, i, gt, by omega, fun a ha => (same a ha).symm⟩

/-- Subtract the two recurrences one step at a time. The equal letters
cancel, leaving an exact equality of integers after clearing denominators. -/
theorem Agree.cross_mul {g : ℕ → ℤ} {i j k : ℕ} (h : Agree (digit p q g) i j k) :
    (q : ℤ) ^ k * (g (j + k) - g (i + k)) = (p : ℤ) ^ k * (g j - g i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (fun a ha => h a (by omega))
    have step : (q : ℤ) * (g (j + k + 1) - g (i + k + 1)) = p * (g (j + k) - g (i + k)) := by
      have he := h k (by omega)
      unfold digit at he
      linarith
    rw [← Nat.add_assoc, ← Nat.add_assoc i, pow_succ, mul_assoc, step,
      mul_left_comm, prev, pow_succ' (p : ℤ), mul_assoc]

/-- Coprimality removes the numerator from the divisibility. The natural
absolute value permits either sign of the difference. -/
theorem Agree.dvd {g : ℕ → ℤ} {i j k : ℕ} (h : Agree (digit p q g) i j k)
    (hc : p.Coprime q) : q ^ k ∣ (g j - g i).natAbs := by
  apply (hc.symm.pow k k).dvd_of_dvd_mul_left
  have hd : (q : ℤ) ^ k ∣ (p : ℤ) ^ k * (g j - g i) := ⟨_, h.cross_mul.symm⟩
  simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hd

/-- Discrete consequences of eventual confinement, with the starting time
advanced far enough that the lifts are distinct. The bound on differences
uses the later index j, so it applies to any two overlapping blocks. -/
structure Trapped (p q : ℕ) (b : ℝ) where
  /-- Integer parts relative to the chosen left endpoint. -/
  g : ℕ → ℤ
  /-- Remainders, kept in their common real interval even for wrapping arcs. -/
  y : ℕ → ℝ
  /-- Comparison of any two starting positions. -/
  ordered : OrderedCode (digit p q g) y
  /-- Uniform growth constant for differences of integer parts. -/
  C : ℝ
  /-- The exponential scale dominates the possible rounding error. -/
  growth : ∀ i j, i < j → 0 < |(g j : ℝ) - g i| ∧ |(g j : ℝ) - g i| ≤ C * b ^ j

/-- A long match requires a late second occurrence. This estimate is valid
on both sides of the threshold p = q². -/
theorem Trapped.repulsion {b : ℝ} (T : Trapped p q b) (hc : p.Coprime q)
    {i j k : ℕ} (lt : i < j) (h : Agree (digit p q T.g) i j k) :
    (q : ℝ) ^ k ≤ T.C * b ^ j := by
  have cast : ((T.g j - T.g i).natAbs : ℝ) = |(T.g j : ℝ) - T.g i| := by
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
  have pos : 0 < (T.g j - T.g i).natAbs := by
    have hr := (T.growth i j lt).1
    rw [← cast] at hr
    exact_mod_cast hr
  have le := Nat.le_of_dvd pos (h.dvd hc)
  apply le_trans _ (T.growth i j lt).2
  rw [← cast]
  exact_mod_cast le

/-- Construct the ordered code from an entire trapped tail. Passing to a
later tail makes every pair of consecutive *real* orbit points more than
one unit apart, so no integral difference in the divisibility argument vanishes. -/
theorem trapped_of_tail (hq : 2 ≤ q) (hp : q < p) {ξ s : ℝ} (hx : ξ ≠ 0)
    {N : ℕ} (tail : ∀ j ≥ N, InArc s (1 / (p : ℝ)) (ξ * ((p : ℝ) / q) ^ j)) :
    Nonempty (Trapped p q ((p : ℝ)/q)) := by
  let b : ℝ := (p : ℝ)/q
  have qp : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have pq : (q : ℝ) < p := by exact_mod_cast hp
  have pp := qp.trans pq
  have hb : 1 < b := (one_lt_div qp).mpr pq
  have bp : 0 < b := zero_lt_one.trans hb
  have hx' : 0 < |ξ| := abs_pos.mpr hx
  -- Take a late origin M for which the first gap is already larger than one.
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / (|ξ| * (b - 1))) hb
  let M := max N m
  let x := ξ * b ^ M
  have gap : 1 < |x| * (b - 1) := by
    have big := hm.trans_le (pow_le_pow_right₀ hb.le (le_max_right N m))
    rw [div_lt_iff₀ (mul_pos hx' (sub_pos.mpr hb))] at big
    dsimp [x]
    rw [abs_mul, abs_of_pos (pow_pos bp M)]
    linarith
  -- The integer in arc membership is the lift. There is no floor convention
  -- that would split an arc containing zero into two separate intervals.
  have all (i : ℕ) : InArc s (1 / (p : ℝ)) (x * b ^ i) := by
    dsimp [x]
    rw [mul_assoc, ← pow_add]
    exact tail (M + i) ((le_max_left N m).trans (Nat.le_add_right M i))
  choose g hg using all
  let r (i : ℕ) := x * b ^ i - (g i : ℝ)
  have width (i j : ℕ) : (p : ℝ) * (r i - r j) ≤ 1 := by
    rw [mul_comm, ← le_div_iff₀ pp]
    exact sub_le_iff_le_add.mpr (by unfold r; linarith [(hg i).2, (hg j).1])
  have rec' (i : ℕ) : (digit p q g i : ℝ) = p * r i - q * r (i + 1) := by
    have eq : (q : ℝ) * b = p := mul_div_cancel₀ _ qp.ne'
    simp only [digit, Int.cast_sub, Int.cast_mul, Int.cast_natCast, r, pow_succ]
    linear_combination x * b ^ i * eq
  refine ⟨⟨g, r, ordered_of_width qp pq width rec', |x| + 1, ?_⟩⟩
  intro i j lt
  have small : |r j - r i| ≤ 1 := by
    have one : 1 / (p : ℝ) ≤ 1 := (div_le_one pp).mpr (by exact_mod_cast (by omega : 1 ≤ p))
    rw [abs_le]
    unfold r
    constructor <;> linarith [(hg i).1, (hg j).1, (hg i).2, (hg j).2]
  have big : b ^ i * b ≤ b ^ j := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hb.le lt
  have diff : b - 1 ≤ b ^ j - b ^ i := by
    nlinarith [one_le_pow₀ hb.le (n := i)]
  have eq : |x * b ^ j - x * b ^ i| = |x| * (b ^ j - b ^ i) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg ((sub_pos.mpr hb).le.trans diff)]
  constructor
  · apply abs_pos.mpr
    intro he
    have e : r j - r i = x * b ^ j - x * b ^ i := by unfold r; linarith
    rw [e, eq] at small
    exact (not_lt_of_ge small) (gap.trans_le (mul_le_mul_of_nonneg_left diff (abs_nonneg x)))
  · have e : (g j : ℝ) - g i = (x * b ^ j - x * b ^ i) - (r j - r i) := by unfold r; ring
    rw [e]
    apply (abs_sub _ _).trans
    rw [eq, add_mul, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_self _ (pow_pos bp i).le) (abs_nonneg x))
      (small.trans (one_le_pow₀ hb.le))

/-- The elementary comparison of page 13. There are k+2 candidate starts,
so the second copy starts by k+1. If q > b, the required divisor outgrows
the entire difference, regardless of the constant attached to the tail. -/
theorem Trapped.impossible_of_lt {b : ℝ} (T : Trapped p q b) (hc : p.Coprime q)
    (hb : 1 < b) (h : b < q) : False := by
  have bp := zero_lt_one.trans hb
  have cpos : 0 < T.C := by
    have hg := T.growth 0 1 (by decide)
    exact pos_of_mul_pos_left (hg.1.trans_le hg.2) (pow_pos bp 1).le
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (T.C * b) ((one_lt_div bp).mpr h)
  obtain ⟨i, j, lt, late, same⟩ := T.ordered.repeat_block k
  have le := (T.repulsion hc lt same).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le late) cpos.le)
  rw [div_pow, lt_div_iff₀ (pow_pos bp k)] at hk
  rw [pow_succ'] at le
  exact hk.not_ge (by rwa [mul_assoc])

/-- The exact closed-arc assertion in the range of Dubickas's elementary
theorem. A negative start and a wrapping arc require no separate argument. -/
theorem escape_of_lt_sq (hq : 2 ≤ q) (hp : q < p) (hc : p.Coprime q) (hsq : p < q ^ 2)
    {ξ : ℝ} (hx : ξ ≠ 0) (s : ℝ) (N : ℕ) :
    ∃ j ≥ N, ¬ InArc s (1 / (p : ℝ)) (ξ * ((p : ℝ) / q) ^ j) := by
  by_contra! tail
  obtain ⟨T⟩ := trapped_of_tail hq hp hx tail
  have qp : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  apply T.impossible_of_lt hc ((one_lt_div qp).mpr (by exact_mod_cast hp))
  rw [div_lt_iff₀ qp, ← sq]
  exact_mod_cast hsq

end


/-! ## Two return words and induction on the zero interval -/

section

variable {d : ℕ → ℤ} {m n : ℕ}

/-- A decomposition of a tail into two kinds of blocks. The offset is
bounded by their combined length. Different occurrences of the same
letter must represent exactly the same word of original digits. -/
structure Blocks (d : ℕ → ℤ) (m n : ℕ) where
  /-- Both block lengths are positive. -/
  pos : 0 < m ∧ 0 < n
  /-- The block labels, with lengths m for zero and n for one. -/
  e : ℕ → ℤ
  /-- The labels are binary. -/
  bits : ∀ i, e i = 0 ∨ e i = 1
  /-- The ordered real values at the successive returns. -/
  r : ℕ → ℝ
  /-- The induced code again preserves order up to one cut. -/
  ord : OrderedCode e r
  /-- Positions of the successive cuts in the original word. -/
  f : ℕ → ℕ
  /-- A single unfinished block can be discarded at the start. -/
  start : f 0 < m + n
  /-- The length of the next block is determined by its label. -/
  step : ∀ i, f (i + 1) = f i + if e i = 0 then m else n
  /-- A block can be copied between any two occurrences. -/
  copy : ∀ i j, e i = e j → Agree d (f i) (f j) (if e i = 0 then m else n)

/-- Joining two consecutive matches gives a match of the sum of their lengths. -/
lemma Agree.join {i j a b : ℕ} (h : Agree d i j a) (k : Agree d (i + a) (j + a) b) :
    Agree d i j (a + b) := by
  intro x hx
  by_cases lt : x < a
  · exact h x lt
  · have := k (x - a) (by omega)
    rwa [show i + a + (x - a) = i + x by omega, show j + a + (x - a) = j + x by omega] at this

/-- The start positions increase strictly since both block lengths are positive. -/
lemma Blocks.mono (B : Blocks d m n) : StrictMono B.f := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [B.step]
  exact Nat.lt_add_of_pos_right (by have := B.pos; split <;> omega)

/-- Translate a match of k induced symbols back to the original positions. -/
lemma Blocks.expand (B : Blocks d m n) {i j k : ℕ} (h : Agree B.e i j k) :
    ∃ l, min m n * k ≤ l ∧ Agree d (B.f i) (B.f j) l := by
  induction k generalizing i j with
  | zero => exact ⟨0, by simp, by simp [Agree]⟩
  | succ k ih =>
    have eq : B.e i = B.e j := by simpa using h 0 (by omega)
    obtain ⟨l, le, same⟩ := ih (i := i + 1) (j := j + 1) (by
      intro a ha
      rw [show i + 1 + a = i + (a + 1) by omega, show j + 1 + a = j + (a + 1) by omega]
      exact h _ (by omega))
    rw [B.step, B.step j, ← eq] at same
    refine ⟨_, ?_, (B.copy _ _ eq).join same⟩
    rw [Nat.mul_succ]
    split <;> omega

/-- Interchanging letters and reversing the real order leaves the order
rule unchanged. This lets us do the return construction in one orientation. -/
def Blocks.flip (B : Blocks d m n) : Blocks d n m where
  pos := B.pos.symm
  e i := 1 - B.e i
  bits i := by have := B.bits i; omega
  r i := - B.r i
  ord := by
    intro i j h
    rcases B.ord j i (neg_le_neg_iff.mp h) with ⟨e, r⟩ | ⟨e, r⟩
    · exact Or.inl ⟨by dsimp; omega, neg_le_neg r⟩
    · exact Or.inr ⟨by dsimp; omega, neg_le_neg r⟩
  f := B.f
  start := by rw [add_comm]; exact B.start
  step i := by
    rw [B.step]
    rcases B.bits i with h | h <;> simp [h]
  copy i j h := by
    have eq : B.e i = B.e j := by omega
    rcases B.bits i with he | he <;> simpa [he] using B.copy i j eq

/-- If there is a pair of ones, no pair of zeros is possible by balance.
Hence after interchanging symbols the ones are isolated. -/
lemma Blocks.isolated_flip (B : Blocks d m n)
    (h : ¬ ∀ i, B.e i = 1 → B.e (i + 1) = 0) :
    ∀ i, B.flip.e i = 1 → B.flip.e (i + 1) = 0 := by
  push Not at h
  obtain ⟨j, hj, hj'⟩ := h
  intro i hi
  change 1 - B.e i = 1 at hi
  change 1 - B.e (i + 1) = 0
  have a := B.bits (i + 1)
  have b := B.bits (j + 1)
  rcases le_total (B.r i) (B.r j) with le | le <;>
    have hh := B.ord.balance 2 _ _ le <;> simp [count] at hh <;> omega

/-- Pair every isolated one with the following zero. Skip the initial zero,
if present, so that every retained zero block has a zero predecessor. -/
def Blocks.visit (B : Blocks d m n) : ℕ → ℕ
  | 0 => if B.e 0 = 0 then 1 else 0
  | i + 1 => if B.e (B.visit i) = 0 then B.visit i + 1 else B.visit i + 2

/-- Each retained zero starts just after another zero. A one, by contrast,
always sends its successor below all the successors of zeros. -/
lemma Blocks.preceded (B : Blocks d m n) (iso : ∀ i, B.e i = 1 → B.e (i + 1) = 0)
    (i : ℕ) (h : B.e (B.visit i) = 0) : ∃ j, B.visit i = j + 1 ∧ B.e j = 0 := by
  cases i with
  | zero =>
    rw [visit] at h ⊢
    split at *
    · exact ⟨0, by simp_all, by assumption⟩
    · contradiction
  | succ i =>
    rw [visit]
    split
    · exact ⟨_, rfl, by assumption⟩
    · exact ⟨B.visit i + 1, rfl, iso _ ((B.bits _).resolve_left (by assumption))⟩

/-- First return to the cuts immediately following zero. A visit encodes
either 0 or 10. The second step in 10 preserves order between zeros. -/
def Blocks.induce (B : Blocks d m n) (iso : ∀ i, B.e i = 1 → B.e (i + 1) = 0) :
    Blocks d m (m + n) where
  pos := ⟨B.pos.1, by have := B.pos; omega⟩
  e i := B.e (B.visit i)
  bits i := B.bits _
  r i := B.r (B.visit i)
  ord := by
    intro i j le
    simp only [visit]
    rcases B.ord _ _ le with ⟨eq, r⟩ | ⟨eq, r⟩
    · left
      refine ⟨eq, ?_⟩
      rw [eq]
      split
      · exact r
      · rename_i ne
        have a := iso _ ((B.bits _).resolve_left ne)
        have b := iso _ ((B.bits _).resolve_left (eq ▸ ne))
        rcases B.ord _ _ r with h | h
        · exact h.2
        · have he := h.1
          omega
    · right
      have hi := B.bits (B.visit i)
      have hj := B.bits (B.visit j)
      have zi : B.e (B.visit i) = 0 := by omega
      have oj : B.e (B.visit j) = 1 := by omega
      rw [ite_eq_left zi, ite_eq_right (by omega : B.e (B.visit j) ≠ 0)]
      -- The zero predecessor places r_i above the image of the one at j.
      obtain ⟨a, ha, za⟩ := B.preceded iso i zi
      have low : B.r (B.visit j + 1) ≤ B.r (B.visit i) := by
        rw [ha]
        have le' : B.r a ≤ B.r (B.visit j) := by
          by_contra! bad
          rcases B.ord _ _ bad.le with h | h <;> have := h.1 <;> omega
        rcases B.ord _ _ le' with h | h
        · have := h.1
          omega
        · exact h.2
      have zj := iso _ oj
      rcases B.ord _ _ low with h | h
      · exact ⟨eq, h.2⟩
      · have := h.1
        omega
  f i := B.f (B.visit i)
  start := by
    have hs := B.start
    rw [visit]
    split
    · rename_i he
      rw [B.step 0, ite_eq_left he]
      omega
    · omega
  step i := by
    simp only [visit]
    split
    · rename_i he
      rw [B.step, ite_eq_left he]
    · rename_i he
      have z := iso _ ((B.bits _).resolve_left he)
      rw [B.step (B.visit i + 1), ite_eq_left z, B.step, ite_eq_right he, add_assoc, add_comm n]
  copy i j eq := by
    have h := B.copy _ _ eq
    split
    · rename_i he
      rwa [ite_eq_left he] at h
    · rename_i hn
      rw [ite_eq_right hn] at h
      have a := iso _ ((B.bits _).resolve_left hn)
      have b := iso _ ((B.bits _).resolve_left (eq ▸ hn))
      have h' := B.copy _ _ (a.trans b.symm)
      rw [ite_eq_left a, B.step, B.step (B.visit j), ite_eq_right hn, ite_eq_right (eq ▸ hn)] at h'
      rw [add_comm m]
      exact h.join h'

end


/-! ## Recurrence of both labels and growth of the shorter block -/

section
variable {d : ℕ → ℤ} {m n : ℕ}

/-- No two different starts can agree forever. -/
def Aperiodic (d : ℕ → ℤ) : Prop := ∀ i j, i < j → ∃ k, ¬ Agree d i j k

/-- The divisibility estimate excludes even a single repeated infinite suffix. -/
lemma Trapped.aperiodic {p q : ℕ} {b : ℝ} (T : Trapped p q b)
    (hc : p.Coprime q) (hq : 2 ≤ q) : Aperiodic (digit p q T.g) := by
  intro i j lt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (T.C * b ^ j)
    (show 1 < (q : ℝ) by exact_mod_cast (by omega : 1 < q))
  exact ⟨k, fun h => hk.not_ge (T.repulsion hc lt h)⟩

/-- Every symbol transformation keeps the same obstruction to periodicity. -/
lemma Blocks.aperiodic (B : Blocks d m n) (ap : Aperiodic d) : Aperiodic B.e := by
  intro i j lt
  obtain ⟨k, hk⟩ := ap _ _ (B.mono lt)
  refine ⟨k, fun h => ?_⟩
  obtain ⟨l, hl, he⟩ := B.expand h
  have low : k ≤ min m n * k := Nat.le_mul_of_pos_left k (lt_min B.pos.1 B.pos.2)
  exact hk (fun a ha => he a (by omega))

/-- Each label recurs since a constant suffix is periodic. -/
lemma Blocks.one_later (B : Blocks d m n) (ap : Aperiodic d) (i : ℕ) :
    ∃ j ≥ i, B.e j = 1 := by
  by_contra! none
  obtain ⟨k, hk⟩ := B.aperiodic ap i (i + 1) (by omega)
  apply hk
  intro a _
  rw [(B.bits _).resolve_right (none (i + a) (by omega)),
    (B.bits _).resolve_right (none (i + 1 + a) (by omega))]

/-- A binary block spanning two ones forces every block of that length to
contain a one. We will count down this length under successive inductions. -/
lemma Blocks.gap (B : Blocks d m n) (ap : Aperiodic d) :
    ∃ k : ℕ, ∀ i, ∃ a < k, B.e (i + a) = 1 := by
  obtain ⟨i, _, hi⟩ := B.one_later ap 0
  obtain ⟨j, lt, hj⟩ := B.one_later ap (i + 1)
  have mon : Monotone (count B.e 0) := by
    apply monotone_nat_of_le_succ
    intro k
    rw [count_succ, zero_add]
    have := B.bits k
    omega
  have two : 2 ≤ count B.e 0 (j + 1) := by
    have h₀ := mon (Nat.zero_le i)
    have h₁ := mon lt
    rw [count_succ, zero_add, hi] at h₁
    rw [count] at h₀
    rw [count_succ, zero_add, hj]
    omega
  refine ⟨j + 1, fun b => ?_⟩
  by_contra! hz
  have z : ∀ l ≤ j + 1, count B.e b l = 0 := by
    intro l
    induction l with
    | zero => simp [count]
    | succ l ih =>
      intro hl
      rw [count_succ, ih (by omega), (B.bits _).resolve_right (hz l hl), zero_add]
  have eq := z _ le_rfl
  rcases le_total (B.r b) (B.r 0) with le | le <;>
    have := B.ord.balance (j + 1) _ _ le <;> omega

/-- A run of zeros in the new labels copies literally into the old labels. -/
lemma Blocks.run (B : Blocks d m n) (iso : ∀ i, B.e i = 1 → B.e (i + 1) = 0)
    {i k : ℕ} (h : ∀ a < k, (B.induce iso).e (i + a) ≠ 1) :
    ∀ a < k, B.e (B.visit i + a) = 0 := by
  have v : ∀ a ≤ k, B.visit (i + a) = B.visit i + a := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      intro le
      have hz : B.e (B.visit (i + a)) = 0 := (B.bits _).resolve_right (h a le)
      rw [← add_assoc, visit, ite_eq_left hz, ih (by omega), add_assoc]
  intro a ha
  rw [← v a ha.le]
  exact (B.bits _).resolve_right (h a ha)

/-- Repeatedly grouping 10 shortens the longest possible zero run. Thus a
change of orientation eventually occurs. At that point the smaller length
increases and the new lengths differ by at most a factor of two. -/
lemma Blocks.enlarge (B : Blocks d m n) (ap : Aperiodic d) (mn : m < n)
    (P Q : ℕ → ℕ → Prop) (init : P m n)
    (keep : ∀ x y, x < y → P x y → P x (x + y))
    (advance : ∀ x y, x < y → P x y → Q y (y + x)) :
    ∃ a b, m < a ∧ a < b ∧ b ≤ 2 * a ∧ Q a b ∧ Nonempty (Blocks d a b) := by
  obtain ⟨k, gap⟩ := B.gap ap
  induction k generalizing n with
  | zero =>
    obtain ⟨a, ha, _⟩ := gap 0
    omega
  | succ k ih =>
    have mp := B.pos.1
    by_cases iso : ∀ i, B.e i = 1 → B.e (i + 1) = 0
    · apply ih (B.induce iso) (by omega) (keep _ _ mn init)
      intro i
      by_contra! no
      have run := B.run iso no
      have v0 : B.e (B.visit i) = 0 := by
        by_cases hk : k = 0
        · obtain ⟨a, ha, he⟩ := gap (B.visit i)
          obtain ⟨c, hc, hf⟩ := gap (B.visit i + 1)
          have ea : a = 0 := by omega
          have ec : c = 0 := by omega
          rw [ea, add_zero] at he
          rw [ec, add_zero] at hf
          have := iso _ he
          omega
        · simpa using run 0 (by omega)
      obtain ⟨t, et, ht⟩ := B.preceded iso i v0
      obtain ⟨a, ha, he⟩ := gap t
      cases a with
      | zero => simp [ht] at he
      | succ a =>
        rw [show t + a.succ = B.visit i + a by omega, run a (by omega)] at he
        contradiction
    · let F := B.flip.induce (B.isolated_flip iso)
      exact ⟨n, n + m, mn, by omega, by omega, advance _ _ mn init, ⟨F⟩⟩

end


/-! ## Separation of small multiples -/

section

variable {d : ℕ → ℤ} {m n R k : ℕ}

/-- Small multiples of the two lengths stay more than R apart. The sum
of the multipliers is the induction parameter for the subtractive algorithm. -/
def Apart (R k m n : ℕ) : Prop :=
  ∀ a b : ℕ, 0 < a + b → a + b ≤ k → a * m + R < b * n ∨ b * n + R < a * m

/-- Adding one length to the other raises the permitted sum of multipliers
by one. Equal or reversed multipliers are handled by the larger length. -/
lemma Apart.step (h : Apart R k m n) (hm : R < m) (hn : R < n) :
    Apart R (k + 1) m (m + n) := by
  intro a b pos le
  rw [Nat.mul_add]
  by_cases zero : b = 0
  · subst b
    simp only [zero_mul, add_zero, zero_add] at *
    have := Nat.le_mul_of_pos_left m pos
    omega
  have big : n ≤ b * n := Nat.le_mul_of_pos_left _ (by omega)
  by_cases lt : b < a
  · have eq : (a - b) * m + b * m = a * m := by rw [← add_mul, Nat.sub_add_cancel lt.le]
    have := h (a - b) b (by omega) (by omega)
    omega
  · have := Nat.mul_le_mul_right m (le_of_not_gt lt)
    omega

/-- Swapping the two coordinates does not change separation. -/
lemma Apart.swap (h : Apart R k m n) : Apart R k n m := by
  intro a b pos le
  exact (h b a (by omega) (by omega)).symm

/-- Every ordered integer code begins as a binary system of unit blocks.
Taking the lower of two adjacent digit values handles a missing lower letter. -/
lemma OrderedCode.blocks {y : ℕ → ℝ} (h : OrderedCode d y) : Nonempty (Blocks d 1 1) := by
  have range' (i j : ℕ) : d i ≤ d j + 1 := by
    rcases le_total (y i) (y j) with le | le <;> have := h _ _ le <;> omega
  have base : ∃ a, ∀ i, d i = a ∨ d i = a + 1 := by
    by_cases low : ∃ i, d i < d 0
    · obtain ⟨i, hi⟩ := low
      exact ⟨d i, fun j => by have := range' j i; have := range' 0 j; omega⟩
    · push Not at low
      exact ⟨d 0, fun j => by have := range' j 0; have := low j; omega⟩
  obtain ⟨a, ha⟩ := base
  refine ⟨⟨by decide, fun i => d i - a, fun i => by have := ha i; omega,
    y, ?_, id, by decide, fun i => by simp, ?_⟩⟩
  · intro i j le
    rcases h i j le with ⟨e, l⟩ | ⟨e, l⟩
    · exact Or.inl ⟨by dsimp; omega, l⟩
    · exact Or.inr ⟨by dsimp; omega, l⟩
  · intro i j eq t ht
    simp only [ite_self] at ht
    have : t = 0 := by omega
    subst t
    simpa using (sub_left_inj.mp eq : d i = d j)

end


/-! ## Arbitrarily large separated scales -/

section

variable {d : ℕ → ℤ} {m n : ℕ}

/-- Arbitrarily large comparable scales are available, with any fixed
finite set of different exponent pairs separated as far as desired. -/
lemma OrderedCode.scales {y : ℕ → ℝ} (h : OrderedCode d y) (ap : Aperiodic d)
    (R k : ℕ) : ∃ m n, R < m ∧ m < n ∧ n ≤ 2 * m ∧ Apart R k m n ∧ Nonempty (Blocks d m n) := by
  have big (r : ℕ) : ∃ m n, r < m ∧ m < n ∧ n ≤ 2 * m ∧ Nonempty (Blocks d m n) := by
    induction r with
    | zero =>
      obtain ⟨B⟩ := h.blocks
      refine ⟨1, 2, by decide, by decide, by decide, ?_⟩
      by_cases iso : ∀ i, B.e i = 1 → B.e (i + 1) = 0
      · exact ⟨B.induce iso⟩
      · exact ⟨B.flip.induce (B.isolated_flip iso)⟩
    | succ r ih =>
      obtain ⟨m, n, lt, le, _, ⟨B⟩⟩ := ih
      obtain ⟨a, b, ma, ab, ba, _, F⟩ := B.enlarge ap le (fun _ _ => True)
        (fun _ _ => True) trivial (by simp) (by simp)
      exact ⟨a, b, by omega, ab, ba, F⟩
  induction k with
  | zero =>
    obtain ⟨m, n, mr, mn, le, F⟩ := big R
    exact ⟨m, n, mr, mn, le, fun a b ha hb => by omega, F⟩
  | succ k ih =>
    obtain ⟨m, n, mr, mn, _, sep, ⟨B⟩⟩ := ih
    obtain ⟨a, b, ma, ab, ba, se, F⟩ := B.enlarge ap mn
      (fun x y => R < x ∧ Apart R k x y) (Apart R (k + 1)) ⟨mr, sep⟩
      (fun x y xy hxy => ⟨hxy.1, fun i j hij ij =>
        hxy.2.step hxy.1 (hxy.1.trans xy) i j hij (by omega)⟩)
      (fun x y xy hxy => hxy.2.swap.step (hxy.1.trans xy) hxy.1)
    exact ⟨a, b, by omega, ab, ba, se, F⟩

end


/-! ## A limiting word and preservation of aperiodicity -/

section

variable {d u v : ℕ → ℤ} {m n k : ℕ}

/-- The first k labels occur on arbitrarily large separated scales. -/
def Recurs (d u : ℕ → ℤ) (k : ℕ) : Prop := ∀ R : ℕ, ∃ m n, ∃ B : Blocks d m n,
  R < m ∧ m < n ∧ n ≤ 2 * m ∧ Apart R R m n ∧ ∀ i < k, B.e i = u i

/-- In a two-letter alphabet at least one extension still occurs with
unbounded separation. If both failed, take the larger of their cutoffs. -/
lemma Recurs.extend (h : Recurs d u k) :
    ∃ v, Recurs d v (k + 1) ∧ ∀ i < k, v i = u i := by
  let w (a : ℤ) (i : ℕ) := if i = k then a else u i
  suffices ∃ a, Recurs d (w a) (k + 1) by
    obtain ⟨a, ha⟩ := this
    exact ⟨w a, ha, fun i hi => by simp [w, hi.ne]⟩
  by_contra! none
  have fail (a : ℤ) : ∃ R : ℕ, ¬ ∃ m n, ∃ B : Blocks d m n,
      R < m ∧ m < n ∧ n ≤ 2 * m ∧ Apart R R m n ∧ ∀ i < k + 1, B.e i = w a i :=
    not_forall.mp (none a)
  obtain ⟨r, hr⟩ := fail 0
  obtain ⟨s, hs⟩ := fail 1
  obtain ⟨m, n, B, lt, mn, mx, sep, same⟩ := h (r + s)
  have go (a : ℤ) (R : ℕ) (le : R ≤ r + s) (bit : B.e k = a) :
      ∃ x y, ∃ F : Blocks d x y,
      R < x ∧ x < y ∧ y ≤ 2 * x ∧ Apart R R x y ∧ ∀ i < k + 1, F.e i = w a i := by
    refine ⟨m, n, B, by omega, mn, mx,?_,?_⟩
    · intro i j pos ij
      have := sep i j pos (by omega)
      omega
    · intro i hi
      unfold w
      split
      · subst i
        exact bit
      · exact same i (by omega)
  rcases B.bits k with e | e
  · exact hr (go _ _ (by omega) e)
  · exact hs (go _ _ (by omega) e)

/-- A diagonal choice of prefixes. Only the finite prefixes will be used
to move identities back to an actual integer orbit. -/
lemma OrderedCode.limit {y : ℕ → ℝ} (h : OrderedCode d y) (ap : Aperiodic d) :
    ∃ u, ∀ k, Recurs d u k := by
  have h0 : Recurs d (fun _ => 0) 0 := by
    intro R
    obtain ⟨m, n, lt, mn, mx, sep, ⟨B⟩⟩ := h.scales ap R R
    exact ⟨m, n, B, lt, mn, mx, sep, by simp⟩
  let W (k : ℕ) := {v : ℕ → ℤ // Recurs d v k}
  let next (i : ℕ) (w : W i) : W (i + 1) :=
    ⟨w.property.extend.choose, w.property.extend.choose_spec.1⟩
  let seq : (i : ℕ) → W i := Nat.rec (motive := W) ⟨_, h0⟩ next
  let z (i : ℕ) := (seq (i + 1)).val i
  have stable (i k : ℕ) (lt : i < k) : (seq k).val i = z i := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hi : i = k
      · subst i
        rfl
      · exact ((seq k).property.extend.choose_spec.2 i (by omega)).trans (ih (by omega))
  refine ⟨z, fun k R => ?_⟩
  obtain ⟨m, n, B, lt, mn, mx, sep, same⟩ := (seq k).property R
  exact ⟨m, n, B, lt, mn, mx, sep, fun i hi => (same i hi).trans (stable i k hi)⟩

/-- A finite match transfers any prefix count contained in it. -/
lemma count_congr {i : ℕ} (h : ∀ a < i + k, u a = v a) :
    count u i k = count v i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [count_succ, count_succ (d := v), ih (fun a ha => h a (by omega)), h (i + k) (by omega)]

/-- Balance, including across nonoverlapping factors, survives the limit. -/
lemma recurs_balance (h : ∀ k, Recurs d u k) (i j k : ℕ) :
    count u i k ≤ count u j k + 1 := by
  obtain ⟨m, n, B, _, _, _, _, he⟩ := h (i + j + k) 0
  rw [← count_congr (u := B.e) (v := u) (i := i) (k := k) (fun a ha => he a (by omega)),
    ← count_congr (u := B.e) (v := u) (i := j) (k := k) (fun a ha => he a (by omega))]
  rcases le_total (B.r i) (B.r j) with le | le <;>
    have := B.ord.balance k _ _ le <;> omega

/-- The j-th cut occurs before (3+2j)m because n is at most twice m. -/
lemma Blocks.cut_bound (B : Blocks d m n) (mx : n ≤ 2 * m) (j : ℕ) :
    B.f j ≤ (3 + 2 * j) * m := by
  induction j with
  | zero =>
    have := B.start
    simp
    omega
  | succ j ih =>
    rw [B.step, show (3 + 2 * (j + 1)) * m = (3 + 2 * j) * m + 2 * m by ring]
    split <;> omega

/-- An arbitrarily long match at fixed positions in the limiting word would
give matches of length at least km by time (3+2j)m. Choose k before m. -/
lemma Trapped.limit_aperiodic {p q : ℕ} {b : ℝ} (T : Trapped p q b)
    (hc : p.Coprime q) (hq : 2 ≤ q) (hb : 1 < b)
    (h : ∀ k, Recurs (digit p q T.g) u k) : Aperiodic u := by
  intro i j lt
  have qp : 1 < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have pos := zero_lt_one.trans hb
  have C : 0 < T.C := by
    have hg := T.growth 0 1 (by decide)
    exact pos_of_mul_pos_left (hg.1.trans_le hg.2) (pow_pos pos 1).le
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((T.C + 1) * b ^ (3 + 2 * j)) qp
  obtain ⟨m, n, B, mp, mn, mx, _, he⟩ := h (j + k) 0
  refine ⟨k, fun same => ?_⟩
  have match' : Agree B.e i j k := by
    intro a ha
    rw [he _ (by omega), he _ (by omega), same a ha]
  obtain ⟨l, hl, hl'⟩ := B.expand match'
  rw [min_eq_left mn.le, mul_comm] at hl
  have big := T.repulsion hc (B.mono lt) hl'
  have cp : T.C ≤ (T.C + 1) ^ m := by
    have h1 := pow_le_pow_right₀ (show 1 ≤ T.C + 1 by linarith) (show 1 ≤ m by omega)
    rw [pow_one] at h1
    linarith
  have upper := big.trans (mul_le_mul cp (pow_le_pow_right₀ hb.le (B.cut_bound mx j))
    (pow_pos pos _).le (by positivity))
  rw [pow_mul, ← mul_pow] at upper
  have lower := pow_le_pow_right₀ qp.le hl
  rw [pow_mul] at lower
  exact (pow_lt_pow_left₀ hk (by positivity) mp.ne').not_ge (lower.trans upper)

end



/-! ## A unit strip with irrational slope -/

section
variable {u : ℕ → ℤ}

/-- Balance compares *any* two factors of the same length. -/
def Balanced (u : ℕ → ℤ) : Prop := ∀ i j k, count u i k ≤ count u j k + 1

/-- Split counts at an arbitrary cut. -/
lemma count_add (i a b : ℕ) : count u i (a + b) = count u i a + count u (i + a) b := by
  induction b with
  | zero => simp [count]
  | succ b ih => rw [← add_assoc, count_succ, ih, count_succ (i + a), add_assoc, add_assoc i]

/-- A longer factor can be cut against a shorter one. Balance bounds the
piece removed, proving the lower and upper slope constraints are compatible. -/
lemma Balanced.cross (h : Balanced u) (i j k l : ℕ) :
    (count u i k - 1) * (l : ℤ) ≤ (count u j l + 1) * (k : ℤ) := by
  induction t : k + l using Nat.strong_induction_on generalizing i j k l with
  | ind t ih =>
    by_cases kz : k = 0
    · subst k
      simp [count]
    by_cases lz : l = 0
    · subst l
      simp [count]
    rcases le_or_gt k l with le | gt
    · have rec' := ih (k + (l - k)) (by omega) i (j + k) k (l - k) rfl
      have split : count u j l = count u j k + count u (j + k) (l - k) := by
        rw [← count_add, Nat.add_sub_of_le le]
      rw [Nat.cast_sub le] at rec'
      nlinarith [mul_le_mul_of_nonneg_right (h i j k) (Int.natCast_nonneg k)]
    · have rec' := ih (k - l + l) (by omega) (i + l) j (k - l) l rfl
      have split : count u i k = count u i l + count u (i + l) (k - l) := by
        rw [← count_add, Nat.add_sub_of_le gt.le]
      rw [Nat.cast_sub gt.le] at rec'
      nlinarith [mul_le_mul_of_nonneg_right (h i j l) (Int.natCast_nonneg l)]

/-- Deviations of prefix counts from the line of slope a. -/
noncomputable def dev (u : ℕ → ℤ) (a : ℝ) (j : ℕ) : ℝ := count u 0 j - a * j

/-- The difference of deviations is the discrepancy of one factor. -/
lemma dev_add (a : ℝ) (i k : ℕ) :
    dev u a (i + k) - dev u a i = count u i k - a * k := by
  simp only [dev, count_add, zero_add, Int.cast_add, Nat.cast_add]
  ring

/-- Take the least upper bound of the lower constraints. A whole infinite
balanced word therefore lies within a strip of vertical width one. -/
lemma Balanced.strip (h : Balanced u) :
    ∃ a, ∀ i j, dev u a i - dev u a j ≤ 1 := by
  let S : Set ℝ := {x | ∃ i k : ℕ, 0 < k ∧ x = ((count u i k : ℝ) - 1) / k}
  have ne : S.Nonempty := ⟨_, 0, 1, by decide, rfl⟩
  have ub (j l : ℕ) (hl : 0 < l) : ((count u j l : ℝ) + 1) / l ∈ upperBounds S := by
    rintro x ⟨i, k, hk, rfl⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast h.cross i j k l
  have bounds (i k : ℕ) : |dev u (sSup S) (i + k) - dev u (sSup S) i| ≤ 1 := by
    by_cases zero : k = 0
    · simp [zero]
    have hk : 0 < k := by omega
    have kl : 0 < (k : ℝ) := by positivity
    have lo := (div_le_iff₀ kl).mp (le_csSup (show BddAbove S from ⟨_, ub 0 1 (by decide)⟩)
      (show ((count u i k : ℝ) - 1) / k ∈ S from ⟨i, k, hk, rfl⟩))
    have hi := (le_div_iff₀ kl).mp (csSup_le ne (ub i k hk))
    rw [dev_add, abs_le]
    constructor <;> linarith
  refine ⟨sSup S, fun i j => ?_⟩
  rcases le_total i j with le | le
  · have := bounds i (j - i)
    rw [Nat.add_sub_of_le le, abs_le] at this
    linarith
  · have := bounds j (i - j)
    rw [Nat.add_sub_of_le le, abs_le] at this
    linarith

/-- If all factors of length k have a common count from some point on,
taking a difference of consecutive counts makes the tail k-periodic. -/
lemma Aperiodic.varies (ap : Aperiodic u) (k : ℕ) (hk : 0 < k) (c : ℤ) (N : ℕ) :
    ∃ i ≥ N, count u i k ≠ c := by
  by_contra! same
  obtain ⟨l, hl⟩ := ap N (N + k) (by omega)
  apply hl
  intro a _
  have eq := count_succ (d := u) (N + a) k
  rw [count, same _ (by omega), same (N + a) (by omega)] at eq
  rw [show N + k + a = N + a + k by omega]
  omega

/-- A rational slope is impossible. At a denominator k the differences
between successive deviations in one residue class are integers. Balance
forces them all to have the same weak sign. Hence each residue class can
change at most once, as every deviation lies in a common unit interval. -/
lemma Aperiodic.no_integer_slope (ap : Aperiodic u) (bal : Balanced u)
    {a : ℝ} (strip : ∀ i j, dev u a i - dev u a j ≤ 1)
    (k : ℕ) (hk : 0 < k) (c : ℤ) (eq : a * k = c) : False := by
  let f := dev u a
  have step (i : ℕ) : f (i + k) - f i = ((count u i k - c : ℤ) : ℝ) := by
    rw [Int.cast_sub, ← eq]
    exact dev_add a i k
  obtain ⟨b, _, bad⟩ := ap.varies k hk c 0
  -- Orient the deviations so that every step is nondecreasing.
  have orient : ∃ g : ℕ → ℝ, (∀ i j, g i - g j ≤ 1) ∧
      ∀ i, g i ≤ g (i + k) ∧ (count u i k ≠ c → g i + 1 ≤ g (i + k)) := by
    rcases lt_or_gt_of_ne bad with lt | gt
    · refine ⟨fun i => - f i, fun i j => by dsimp; linarith [show f j - f i ≤ 1 from strip j i],
        fun i => ?_⟩
      have le : count u i k ≤ c := by have := bal i b k; omega
      have e := step i
      rw [Int.cast_sub] at e
      constructor
      · have l : (count u i k : ℝ) ≤ c := by exact_mod_cast le
        linarith
      · intro ne
        have l : (count u i k : ℝ) + 1 ≤ c := by exact_mod_cast (by omega : count u i k + 1 ≤ c)
        linarith
    · refine ⟨f, strip, fun i => ?_⟩
      have le : c ≤ count u i k := by have := bal b i k; omega
      have e := step i
      rw [Int.cast_sub] at e
      constructor
      · have l : (c : ℝ) ≤ count u i k := by exact_mod_cast le
        linarith
      · intro ne
        have l : (c : ℝ) + 1 ≤ count u i k := by exact_mod_cast (by omega : c + 1 ≤ count u i k)
        linarith
  obtain ⟨g, spread, mon⟩ := orient
  have stop (i : ℕ) : ∃ N, ∀ n ≥ N, count u (i + n * k) k = c := by
    have mg : Monotone (fun n => g (i + n * k)) := by
      apply monotone_nat_of_le_succ
      intro n
      rw [Nat.succ_mul, ← add_assoc]
      exact (mon _).1
    by_cases test : ∃ n, count u (i + n * k) k ≠ c
    · obtain ⟨n, hn⟩ := test
      refine ⟨n + 1, fun j hj => ?_⟩
      by_contra he
      have le : g (i + n * k + k) ≤ g (i + j * k) := by rw [add_assoc, ← Nat.succ_mul]; exact mg hj
      linarith [(mon _).2 hn, (mon _).2 he, spread (i + j * k + k) (i + n * k)]
    · push Not at test
      exact ⟨0, fun n _ => test n⟩
  have uniform (l : ℕ) : ∃ N, ∀ i < l, ∀ n ≥ N, count u (i + n * k) k = c := by
    induction l with
    | zero => exact ⟨0, by simp⟩
    | succ l ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨M, hM⟩ := stop l
      refine ⟨N + M, fun i hi n le => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact hN i h n (by omega)
      · exact hM n (by omega)
  obtain ⟨N, hN⟩ := uniform k
  obtain ⟨j, hj, ne⟩ := ap.varies k hk c (N * k)
  apply ne
  have := hN (j%k) (Nat.mod_lt _ hk) (j/k) ((Nat.le_div_iff_mul_le hk).mpr hj)
  rwa [mul_comm (j/k), Nat.mod_add_div] at this

end


/-! ## Exposing a late prefix by a linear weight -/

section

variable {u : ℕ → ℤ} {a : ℝ}

/-- No two deviations differ by an integer. In particular no pair
realizes the full width, although the supremum of the widths is one. -/
lemma Aperiodic.no_gap (ap : Aperiodic u) (bal : Balanced u)
    (strip : ∀ i j, dev u a i - dev u a j ≤ 1)
    {i j : ℕ} (ne : i ≠ j) (c : ℤ) (eq : dev u a i - dev u a j = c) : False := by
  have e : a * i - a * j = ((count u 0 i - count u 0 j - c : ℤ) : ℝ) := by
    unfold dev at eq
    push_cast
    linarith
  rcases lt_or_gt_of_ne ne with h | h
  · apply ap.no_integer_slope bal strip (j - i) (by omega) (-(count u 0 i - count u 0 j - c))
    rw [Nat.cast_sub h.le, Int.cast_neg, ← e]
    ring
  · apply ap.no_integer_slope bal strip (i - j) (by omega) (count u 0 i - count u 0 j - c)
    rw [Nat.cast_sub h.le, ← e]
    ring

/-- Dirichlet approximation rules out a smaller strip. Indeed an approximate
denominator k would make every k-block count equal to the same integer. -/
lemma Aperiodic.width (ap : Aperiodic u) (a w : ℝ) (hw : w < 1)
    (strip : ∀ i j, dev u a i - dev u a j ≤ w) : False := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - w))
  have eh := (div_lt_iff₀ (by linarith : 0 < 1 - w)).mp hn
  have hn' : 0 < n := by
    have np : 0 < (n : ℝ) := lt_trans (div_pos zero_lt_one (by linarith : 0 < 1 - w)) hn
    exact_mod_cast np
  obtain ⟨k, hk, _, near⟩ := Real.exists_nat_abs_mul_sub_round_le a hn'
  have ep : 1 / ((n : ℝ) + 1) < 1 - w := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨i, _, ne⟩ := ap.varies k hk (round ((k : ℝ) * a)) 0
  have l := strip (i + k) i
  have r := strip i (i + k)
  have e := dev_add (u := u) a i k
  rw [abs_le] at near
  rcases lt_or_gt_of_ne ne with lt | gt
  · have h : (count u i k : ℝ) + 1 ≤ round ((k : ℝ) * a) := by
      exact_mod_cast (by omega : count u i k + 1 ≤ round ((k : ℝ) * a))
    linarith
  · have h : (round ((k : ℝ) * a) : ℝ) + 1 ≤ count u i k := by
      exact_mod_cast (by omega : round ((k : ℝ) * a) + 1 ≤ count u i k)
    linarith

/-- A linear weight on a pair of exponents. Its coefficients will be
rationally independent so each finite support has a unique minimum. -/
noncomputable def wt (x y : ℝ) (i j : ℕ) : ℝ := x * i + y * j

/-- Natural version of the prefix count in a binary word. -/
def ones (u : ℕ → ℤ) (i : ℕ) : ℕ := (count u 0 i).toNat

/-- There are at most i ones in an i-letter binary word. -/
lemma ones_spec (bits : ∀ i, u i = 0 ∨ u i = 1) (i : ℕ) :
    (ones u i : ℤ) = count u 0 i ∧ ones u i ≤ i := by
  have aux : 0 ≤ count u 0 i ∧ count u 0 i ≤ i := by
    induction i with
    | zero => simp [count]
    | succ i ih =>
      rw [count_succ, zero_add]
      have := bits i
      omega
  unfold ones
  omega

/-- Every finite initial part of the path misses a later extreme. Tilt the
linear weight slightly toward increasing index, so the minimum is attained
and is still beyond the prescribed cutoff. -/
lemma Aperiodic.vertex (ap : Aperiodic u) (bal : Balanced u)
    (bits : ∀ i, u i = 0 ∨ u i = 1) (D : ℕ) :
    ∃ (x y : ℝ) (h : ℕ), D < h ∧
      (∀ i j l r, wt x y i j = wt x y l r → i = l ∧ j = r) ∧
      ∀ i, wt x y h (ones u h) ≤ wt x y i (ones u i) := by
  obtain ⟨a, strip⟩ := bal.strip
  let f := dev u a
  let s := Finset.range (D + 1)
  obtain ⟨b, _, lo⟩ := Finset.exists_min_image s f (by simp [s])
  obtain ⟨c, _, hi⟩ := Finset.exists_max_image s f (by simp [s])
  have small : f c - f b < 1 := by
    apply lt_of_le_of_ne (strip c b)
    intro eq
    by_cases same : c = b
    · simp [same] at eq
    · exact ap.no_gap bal strip same 1 (by simpa using eq)
  have outside : ∃ j, f j < f b ∨ f c < f j := by
    by_contra! inside
    exact ap.width a _ small (fun i j => sub_le_sub (inside i).2 (inside j).1)
  obtain ⟨j, hj⟩ := outside
  -- The signed integer multiple of the discrepancy dominates all
  -- of the first D indices but remains bounded as the index tends to infinity.
  have tilt : ∃ z : ℤ, z ≠ 0 ∧ ∀ i ∈ s, (j : ℝ) + z * f j < (i : ℝ) + z * f i := by
    have go (w : ℝ) (hw : 0 < w) : ∃ k : ℕ, 0 < (k : ℝ) ∧ (j : ℝ) < k * w := by
      obtain ⟨k, hk⟩ := exists_nat_gt ((j : ℝ)/w)
      exact ⟨k, lt_of_le_of_lt (by positivity) hk, (div_lt_iff₀ hw).mp hk⟩
    rcases hj with low | high
    · obtain ⟨k, kp, big⟩ := go _ (sub_pos.mpr low)
      refine ⟨k, by exact_mod_cast kp.ne', fun i mem => ?_⟩
      push_cast
      linarith [mul_le_mul_of_nonneg_left (lo i mem) kp.le, Nat.cast_nonneg (α := ℝ) i]
    · obtain ⟨k, kp, big⟩ := go _ (sub_pos.mpr high)
      refine ⟨-(k : ℤ), neg_ne_zero.mpr (by exact_mod_cast kp.ne'), fun i mem => ?_⟩
      push_cast
      linarith [mul_le_mul_of_nonneg_left (hi i mem) kp.le, Nat.cast_nonneg (α := ℝ) i]
  obtain ⟨z, nz, early⟩ := tilt
  let g (i : ℕ) : ℝ := i + z * f i
  obtain ⟨N, hN⟩ := exists_nat_gt (g 0 + |(z : ℝ)|)
  have gp (i : ℕ) : (i : ℝ) - |(z : ℝ)| ≤ g i := by
    have v : |f i| ≤ 1 := by
      have h0 : f 0 = 0 := by simp [f, dev, count]
      have l : f i - f 0 ≤ 1 := strip i 0
      have r : f 0 - f i ≤ 1 := strip 0 i
      rw [abs_le]
      constructor <;> linarith
    have mag := mul_le_mul_of_nonneg_left v (abs_nonneg (z : ℝ))
    rw [← abs_mul, mul_one, abs_le] at mag
    unfold g
    linarith
  obtain ⟨h, _, min⟩ := Finset.exists_min_image (Finset.range (N + 1)) g (by simp)
  have least (i : ℕ) : g h ≤ g i := by
    by_cases le : i ≤ N
    · exact min i (by simpa)
    · have l : (N : ℝ) < i := by exact_mod_cast (by omega : N < i)
      linarith [min 0 (by simp), gp i]
  have late : D < h := by
    by_contra! he
    exact (least j).not_gt (early h (by simpa [s]))
  let x := 1 - (z : ℝ) * a
  have val (i : ℕ) : wt x z i (ones u i) = g i := by
    have e : (ones u i : ℝ) = count u 0 i := by exact_mod_cast (ones_spec bits i).1
    unfold wt x g f dev
    rw [e]
    ring
  refine ⟨x, z, h, late,?_, fun i => by rw [val, val]; exact least i⟩
  intro i j l r eq
  unfold wt x at eq
  have zn : (z : ℝ) ≠ 0 := by exact_mod_cast nz
  by_cases il : i = l
  · subst l
    have e := mul_left_cancel₀ zn (add_left_cancel eq)
    exact ⟨rfl, by exact_mod_cast e⟩
  have bad (p q : ℤ) (pn : p ≠ 0) (e : a * p = q) : False := by
    rcases lt_or_gt_of_ne pn with lt | gt
    · apply ap.no_integer_slope bal strip (-p).toNat (by omega) (-q)
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -p)]
      push_cast
      linarith
    · apply ap.no_integer_slope bal strip p.toNat (by omega) q
      rw [← Int.cast_natCast, Int.toNat_of_nonneg gt.le]
      exact e
  exact (bad (z * (i - l : ℤ)) ((i - l : ℤ) + z * (j - r : ℤ)) (mul_ne_zero nz (by omega))
    (by push_cast; linarith)).elim

end


/-! ## An auxiliary polynomial and the least terms of its monomials -/

section
open Finset
variable {D K L : ℕ} {u : ℕ → ℤ}

/-- Coordinates of a prefix count the two different return lengths. -/
def point (u : ℕ → ℤ) (i : ℕ) : ℕ × ℕ := (i - ones u i, ones u i)

/-- Degrees of X, Y and Z in a monomial of the auxiliary polynomial. -/
abbrev Box (D : ℕ) := Fin D × Fin D × Fin D

/-- On substituting the sum of the first K prefix monomials for Z,
each term in Z^k selects k indices independently, with repetition. -/
abbrev Picks (t : Box D) (K : ℕ) := Fin t.2.2.val → Fin K

/-- Exponent pair after expansion, including the initial X,Y powers. -/
def addr (u : ℕ → ℤ) (t : Box D) (v : Picks t K) : ℕ × ℕ :=
  (t.1.val + ∑ i, (point u (v i)).1, t.2.1.val + ∑ i, (point u (v i)).2)

/-- The exact integer coefficient at a pair after expansion and collection. -/
def coeff (u : ℕ → ℤ) (K : ℕ) (c : Box D → ℤ) (a : ℕ × ℕ) : ℤ :=
  ∑ t, ∑ v : Picks t K, if addr u t v = a then c t else 0

/-- There are D³ unknowns and only L² low-order coefficients to kill.
Linear independence over the integers would violate the rank bound. -/
lemma auxiliary (u : ℕ → ℤ) (K : ℕ) (dim : L * L < D * (D * D)) :
    ∃ c : Box D → ℤ, (∃ t, c t ≠ 0) ∧
      ∀ a : ℕ × ℕ, a.1 < L → a.2 < L → coeff u K c a = 0 := by
  let f (t : Box D) (b : Fin L × Fin L) : ℤ :=
    ∑ v : Picks t K, if addr u t v = (b.1.val, b.2.val) then 1 else 0
  have dep : ¬ LinearIndependent ℤ f := by
    intro h
    have le := h.fintype_card_le_finrank
    rw [Module.finrank_pi] at le
    simp only [Box, Fintype.card_prod, Fintype.card_fin] at le
    exact dim.not_ge le
  obtain ⟨c, hc, nz⟩ := Fintype.not_linearIndependent_iff.mp dep
  refine ⟨c, nz, fun a h1 h2 => ?_⟩
  have eq := congrFun hc (⟨a.1, h1⟩, ⟨a.2, h2⟩)
  simpa [coeff, f, sum_apply, ← sum_filter, mul_comm] using eq

/-- Evaluate an additive weight on exponent pairs. -/
noncomputable def weight (x y : ℝ) (a : ℕ × ℕ) := wt x y a.1 a.2

/-- The change from length and number of ones to the two letter counts
is invertible and preserves the existence of a unique exposed point. -/
lemma exposed (ap : Aperiodic u) (bal : Balanced u)
    (bits : ∀ i, u i = 0 ∨ u i = 1) (D : ℕ) :
    ∃ (x y : ℝ) (h : ℕ), 2 * D < h ∧ Function.Injective (weight x y) ∧
      ∀ i, weight x y (point u h) ≤ weight x y (point u i) := by
  obtain ⟨x, y, h, late, inj, low⟩ := ap.vertex bal bits (2 * D)
  have e (a : ℕ × ℕ) : weight x (x + y) a = wt x y (a.1 + a.2) a.2 := by
    simp only [weight, wt, Nat.cast_add]
    ring
  refine ⟨x, x + y, h, late,?_, fun i => ?_⟩
  · rintro ⟨i, j⟩ ⟨k, l⟩ he
    rw [e, e] at he
    have ⟨h₁, h₂⟩ := inj _ _ _ _ he
    dsimp at h₁ h₂
    congr 1
    omega
  · rw [e, e]
    simp only [point, Nat.sub_add_cancel (ones_spec bits _).2]
    exact low i

/-- An expansion chooses its least possible weight by taking the same
exposed point in every factor. Here its coefficient within one power is one. -/
lemma addr_min {x y : ℝ} (inj : Function.Injective (weight x y))
    (bits : ∀ i, u i = 0 ∨ u i = 1)
    (h : Fin K) (low : ∀ i, weight x y (point u h) ≤ weight x y (point u i))
    (t : Box D) (v : Picks t K) :
    weight x y (addr u t (fun _ => h)) ≤ weight x y (addr u t v) ∧
    (weight x y (addr u t (fun _ => h)) = weight x y (addr u t v) → v = fun _ => h) := by
  have form (w : Picks t K) :
      weight x y (addr u t w) = wt x y t.1 t.2.1 + ∑ i, weight x y (point u (w i)) := by
    simp only [addr, weight, wt, Nat.cast_add, Nat.cast_sum, sum_add_distrib, ← mul_sum]
    ring
  rw [form, form]
  have le (i : Fin t.2.2.val) (_ : i ∈ univ) := low (v i)
  refine ⟨add_le_add_right (sum_le_sum le) _, fun eq => ?_⟩
  funext i
  have he := (sum_eq_sum_iff_of_le le).mp (add_left_cancel eq) i (mem_univ i)
  have ep := inj he
  have val (r : ℕ) : (point u r).1 + (point u r).2 = r := Nat.sub_add_cancel (ones_spec bits r).2
  apply Fin.ext
  exact ((val _).symm.trans ((congrArg (fun a => a.1 + a.2) ep.symm).trans (val _)))

/-- The special address determines the power k first, from disjoint
intervals [kh,kh+2D), and then both original coordinate exponents. -/
lemma addr_inj (bits : ∀ i, u i = 0 ∨ u i = 1) (h : Fin K) (late : 2 * D < h.val) :
    Function.Injective (fun t : Box D => addr u t (fun _ => h)) := by
  have form (t : Box D) : (addr u t (fun _ => h)).1 + (addr u t (fun _ => h)).2 =
      t.1.val + t.2.1.val + t.2.2.val * h.val := by
    simp only [addr, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have sz : (point u h).1 + (point u h).2 = h.val := Nat.sub_add_cancel (ones_spec bits _).2
    linear_combination t.2.2.val * sz
  have le (s t : Box D) (e : addr u s (fun _ => h) = addr u t (fun _ => h)) :
      s.2.2.val ≤ t.2.2.val := by
    by_contra! bad
    have step := Nat.mul_le_mul_right h.val (show t.2.2.val + 1 ≤ s.2.2.val from bad)
    rw [Nat.succ_mul] at step
    have eq := form s
    rw [e, form] at eq
    omega
  intro s t eq
  have same := Nat.le_antisymm (le s t eq) (le t s eq.symm)
  simp only [addr, sum_const, card_univ, Fintype.card_fin, same, Prod.mk.injEq] at eq
  exact Prod.ext (Fin.ext (Nat.add_right_cancel eq.1))
    (Prod.ext (Fin.ext (Nat.add_right_cancel eq.2)) (Fin.ext same))

end


/-! ## A nonzero coefficient after expanding and collecting terms -/

section
open Finset
variable {D K L : ℕ} {u : ℕ → ℤ}

/-- Only the finite set of addresses of the expanded polynomial is needed. -/
def grid (u : ℕ → ℤ) (D K : ℕ) : Finset (ℕ × ℕ) :=
  univ.biUnion (fun t : Box D => univ.image (fun v : Picks t K => addr u t v))

lemma mem_grid (t : Box D) (v : Picks t K) : addr u t v ∈ grid u D K :=
  mem_biUnion.mpr ⟨t, mem_univ _, mem_image.mpr ⟨v, mem_univ _, rfl⟩⟩

/-- The exposed monomial cannot cancel. Choose the least weight among the
special addresses with nonzero coefficient. All other contributions have
strictly greater weight or are identical to this single choice. -/
lemma coeff_survives {x y : ℝ} (inj : Function.Injective (weight x y))
    (bits : ∀ i, u i = 0 ∨ u i = 1)
    (h : Fin K) (late : 2 * D < h.val)
    (low : ∀ i, weight x y (point u h) ≤ weight x y (point u i))
    {c : Box D → ℤ} (nz : ∃ t, c t ≠ 0) :
    ∃ a ∈ grid u D K, coeff u K c a ≠ 0 ∧ a.1 + a.2 ≤ 2 * D + D * h.val := by
  let w (t : Box D) := addr u t (fun _ => h)
  let S := univ.filter (fun t => c t ≠ 0)
  have ne : S.Nonempty := by simpa [S, Finset.Nonempty] using nz
  obtain ⟨t, ht, min⟩ := exists_min_image S (fun t => weight x y (w t)) ne
  have nzt := (mem_filter.mp ht).2
  refine ⟨w t, mem_grid _ _, ?_, ?_⟩
  · have value : coeff u K c (w t) = c t := by
      unfold coeff
      rw [sum_eq_single t]
      · rw [sum_eq_single (fun _ => h)]
        · simp [w]
        · intro v _ ne'
          exact ite_eq_right (fun e => ne' ((addr_min inj bits h low t v).2
            (congrArg (weight x y) e.symm)))
        · simp
      · intro s _ st
        apply sum_eq_zero
        intro v _
        split
        · rename_i eq
          by_contra bad
          have l := min s (mem_filter.mpr ⟨mem_univ _, bad⟩)
          have r := (addr_min inj bits h low s v).1
          rw [eq] at r
          exact st (addr_inj bits h late (inj (le_antisymm r l)))
        · rfl
      · simp
    rwa [value]
  · simp only [w, addr, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have sz : (point u h).1 + (point u h).2 = h.val := Nat.sub_add_cancel (ones_spec bits _).2
    have le := Nat.mul_le_mul_right h.val t.2.2.isLt.le
    rw [← sz, mul_add] at le
    rw [mul_add D] at le
    have := congrArg (fun v => D * v) sz
    rw [mul_add] at this
    omega

/-- Evaluation in any commutative ring, either before or after collecting
addresses. This allows the same polynomial to be used modulo two different
powers of q. -/
lemma expand_eval {A : Type} [CommRing A] (u : ℕ → ℤ) (K : ℕ) (c : Box D → ℤ)
    (X Y : A) :
    (∑ a ∈ grid u D K, (coeff u K c a : A) * (X ^ a.1 * Y ^ a.2)) =
    ∑ t : Box D, (c t : A) * (X ^ t.1.val * Y ^ t.2.1.val) *
      (∑ i : Fin K, X ^ (point u i).1 * Y ^ (point u i).2) ^ t.2.2.val := by
  classical
  simp only [coeff, Int.cast_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm, Fintype.sum_pow, mul_sum]
  apply sum_congr rfl
  intro v _
  rw [sum_eq_single (addr u t v)]
  · simp only [ite_true, addr, pow_add, prod_mul_distrib, prod_pow_eq_pow_sum]
    ring
  · intro a _ na
    simp [Ne.symm na]
  · exact fun bad => (bad (mem_grid _ _)).elim

end



/-! ## Divisibility at the lowest exponent -/

section
open Finset
variable {p q N M : ℕ}

/-- Removing a small nonzero factor costs at most N powers of q. At a
noncoprime step remove one common prime from x and one entire q from
the modulus. The factor x decreases at least twofold at each such step. -/
lemma cancel_small {x y : ℕ} (xp : 0 < x) (small : x < 2 ^ N)
    (dvd : q ^ (N + M) ∣ x * y) : q ^ M ∣ y := by
  induction N generalizing x with
  | zero => simp at small; omega
  | succ N ih =>
    by_cases cop : q.Coprime x
    · exact ((cop.pow_left M).dvd_of_dvd_mul_left
        ((pow_dvd_pow q (by omega : M ≤ N.succ + M)).trans dvd))
    obtain ⟨r, prime, qr, xr⟩ := Nat.Prime.not_coprime_iff_dvd.mp cop
    obtain ⟨a, ha⟩ := xr
    subst x
    have ap : 0 < a := Nat.pos_of_mul_pos_left xp
    have al : a < 2 ^ N := by
      rw [pow_succ'] at small
      have := Nat.mul_le_mul_right a prime.two_le
      omega
    apply ih ap al
    rw [show N.succ + M = N + M + 1 by omega, pow_succ', mul_assoc] at dvd
    exact Nat.dvd_of_mul_dvd_mul_left prime.pos
      ((mul_dvd_mul_right qr (q ^ (N + M))).trans dvd)

/-- For integer lifts a small absolute value and divisibility imply zero. -/
lemma small_zero (hq : 2 ≤ q) {z : ℤ} (small : |z| < (2 : ℤ) ^ N)
    (eq : (z : ZMod (q ^ N)) = 0) : z = 0 := by
  have dvd := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp eq)
  by_contra nz
  have le := (Nat.pow_le_pow_left hq N).trans (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) dvd)
  have l : (2 : ℤ) ^ N ≤ |z| := by rw [← Int.natCast_natAbs]; exact_mod_cast le
  exact small.not_ge l

/-- A representative of q/p exists at every finite precision because
p is a unit. Its N-th power vanishes modulo q^N. -/
lemma ratio_mod (hc : p.Coprime q) (N : ℕ) :
    ∃ z : ZMod (q ^ N), IsUnit (p : ZMod (q ^ N)) ∧ p * z = q ∧ z ^ N = 0 := by
  have unit : IsUnit (p : ZMod (q ^ N)) := (ZMod.isUnit_iff_coprime _ _).mpr (hc.pow_right N)
  obtain ⟨v, hv⟩ := unit.exists_right_inv
  refine ⟨v * q, unit, by rw [← mul_assoc, hv, one_mul],?_⟩
  rw [mul_pow, ← Nat.cast_pow, ZMod.natCast_self, mul_zero]

/-- The two exponents of a monomial become a single exponent of q/p. -/
def expo (m n : ℕ) (a : ℕ × ℕ) := a.1 * m + a.2 * n

/-- Integer evaluation of a sparse bivariate sum, with X = z^m and Y = z^n. -/
def sparse {A : Type} [CommRing A] (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℤ)
    (m n : ℕ) (z : A) : A := ∑ a ∈ s, (c a : A) * z ^ (expo m n a)

/-- If adjacent exponents are separated, a nonzero lowest coefficient
survives modulo q to any precision exceeding its exponent by the gap.
A small multiplier is allowed by reserving extra precision for cancellation. -/
lemma lowest_survives {s : Finset (ℕ × ℕ)} {c : ℕ × ℕ → ℤ} {m n R J : ℕ}
    (hq : 2 ≤ q) {U : ℤ} (un : U ≠ 0) (us : |U| < (2 : ℤ) ^ J)
    {a : ℕ × ℕ} (mem : a ∈ s) (nz : c a ≠ 0) (cs : |c a| < (2 : ℤ) ^ R)
    (sep : ∀ b ∈ s, b ≠ a → c b ≠ 0 → expo m n a + R ≤ expo m n b)
    (prec : J + (expo m n a + R) ≤ N)
    {z : ZMod (q ^ N)} (cop : p.Coprime q) (ratio : p * z = q)
    (zero : (U : ZMod (q ^ N)) * sparse s c m n z = 0) : False := by
  classical
  let e := expo m n a
  let A := ZMod (q ^ N)
  -- Factoring out z^e leaves c a plus a multiple of z^R.
  let W : A := ∑ b ∈ s.erase a, (c b : A) * z ^ (expo m n b - (e + R))
  have factor : sparse s c m n z = z ^ e * ((c a : A) + z ^ R * W) := by
    unfold sparse W
    rw [← add_sum_erase _ _ mem, mul_add, mul_comm (z ^ e) (c a : A), ← mul_assoc, ← pow_add,
      mul_sum]
    congr 1
    apply sum_congr rfl
    intro b hb
    by_cases cb : c b = 0
    · simp [cb]
    have le := sep b (mem_of_mem_erase hb) (ne_of_mem_erase hb) cb
    rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le le]
  -- Replace the residue by an ordinary integer before cancelling. The
  -- only denominator p that was introduced is invertible modulo q^N.
  obtain ⟨w, hw⟩ : ∃ w : ℤ, (w : ZMod (q ^ N)) = W := by
    have : NeZero (q ^ N) := ⟨pow_ne_zero _ (by omega)⟩
    exact ⟨W.val, by simp [A]⟩
  let v : ℤ := (p : ℤ) ^ R * c a + (q : ℤ) ^ R * w
  have cast : (v : ZMod (q ^ N)) = (p : A) ^ R * ((c a : A) + z ^ R * W) := by
    simp only [v, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hw]
    rw [← ratio, mul_pow, mul_add, mul_assoc]
  have full : ((U * ((q : ℤ) ^ e * v) : ℤ) : ZMod (q ^ N)) = 0 := by
    rw [factor] at zero
    rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_natCast, cast, ← ratio, mul_pow]
    linear_combination (p : ZMod (q ^ N)) ^ e * (p : ZMod (q ^ N)) ^ R * zero
  have dvd := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp full)
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at dvd
  have tiny : U.natAbs < 2 ^ J := by rw [← Int.natCast_natAbs] at us; exact_mod_cast us
  have canc := cancel_small (Int.natAbs_pos.mpr un) tiny ((pow_dvd_pow q prec).trans dvd)
  rw [pow_add] at canc
  have vd := Nat.dvd_of_mul_dvd_mul_left (pow_pos (by omega : 0 < q) e) canc
  have vz : (v : ZMod (q ^ R)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (Int.natCast_dvd.mpr vd)
  have inv := (ZMod.isUnit_iff_coprime p (q ^ R)).mpr (cop.pow_right R)
  apply nz
  apply small_zero hq cs
  apply (inv.pow R).mul_left_cancel
  simp only [v, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at vz
  rw [← Nat.cast_pow q, ZMod.natCast_self, zero_mul, add_zero] at vz
  rwa [mul_zero]

end


/-! ## Clearing the auxiliary polynomial and bounding its size -/

section
open Finset
variable {p q m n D K L : ℕ} {u : ℕ → ℤ}

/-- Evaluate the polynomial at the two block powers and V/U after
clearing p^(3Dm) and U^D. The inequalities m ≤ n ≤ 2m ensure all powers
of p stay integral. -/
def cleared (p q m n : ℕ) (U V : ℤ) (c : Box D → ℤ) : ℤ :=
  ∑ t, c t * ((q : ℤ) ^ (t.1.val * m + t.2.1.val * n) *
    (p : ℤ) ^ (3 * D * m - (t.1.val * m + t.2.1.val * n))) *
    (V ^ t.2.2.val * U ^ (D - t.2.2.val))

/-- The bound on denominators used both for size and reduction. -/
lemma deg_le (t : Box D) (le : n ≤ 2 * m) : t.1.val * m + t.2.1.val * n ≤ 3 * D * m := by
  have a := Nat.mul_le_mul_right m t.1.isLt.le
  have b := Nat.mul_le_mul t.2.1.isLt.le le
  rw [show D * (2 * m) = 2 * (D * m) by ring] at b
  rw [mul_assoc 3]
  omega

/-- Substitute modulo a power of q without inverting U. Clearing U
before substitution is essential when U and q have a common factor. -/
lemma cleared_mod {A : Type} [CommRing A] (z : A) (ratio : (p : A) * z = q)
    (u : ℕ → ℤ) (K : ℕ) (c : Box D → ℤ) (mx : n ≤ 2 * m) (U V : ℤ)
    (rel : (U : A) * (∑ i : Fin K, z ^ (expo m n (point u i))) = V) :
    (cleared p q m n U V c : A) =
      (p : A) ^ (3 * D * m) * ((U : A) ^ D * sparse (grid u D K) (coeff u K c) m n z) := by
  let F := ∑ i : Fin K, z ^ (expo m n (point u i))
  have form : sparse (grid u D K) (coeff u K c) m n z =
      ∑ t : Box D, (c t : A) * (z ^ (t.1.val * m + t.2.1.val * n)) * F ^ t.2.2.val := by
    simpa only [sparse, F, expo, pow_add, mul_comm _ m, mul_comm _ n, pow_mul]
      using expand_eval u K c (z ^ m) (z ^ n)
  rw [form, mul_sum, mul_sum]
  unfold cleared
  rw [Int.cast_sum]
  apply sum_congr rfl
  intro t _
  let e := t.1.val * m + t.2.1.val * n
  have pq : (q : A) ^ e * (p : A) ^ (3 * D * m - e) = (p : A) ^ (3 * D * m) * z ^ e := by
    rw [← ratio, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_of_le (deg_le t mx)]
  have vu : (V : A) ^ t.2.2.val * (U : A) ^ (D - t.2.2.val) = (U : A) ^ D * F ^ t.2.2.val := by
    change (U : A) * F = V at rel
    rw [← rel, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_of_le t.2.2.isLt.le]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  rw [pq, vu]
  unfold e
  ring

/-- A uniform height bound for the cleared integer. The coefficient norm
is fixed before choosing the scale m and is absorbed into one extra 2^m. -/
lemma cleared_small {B : ℕ} {c : Box D → ℤ} {U V : ℤ}
    (hp : q < p) (mx : n ≤ 2 * m) (pb : (p : ℤ) ≤ 2 ^ B)
    (ub : |U| ≤ (2 : ℤ) ^ (B * m)) (vb : |V| ≤ (2 : ℤ) ^ (B * m))
    (cs : (∑ t, |c t|) < (2 : ℤ) ^ m) :
    |cleared p q m n U V c| < (2 : ℤ) ^ ((4 * B * D + 1) * m) := by
  let H := ((2 : ℤ) ^ B) ^ (3 * D * m) * ((2 : ℤ) ^ (B * m)) ^ D
  have hH : 0 < H := by unfold H; positivity
  have bound : |cleared p q m n U V c| ≤ ∑ t, |c t| * H := by
    unfold cleared
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro t _
    simp only [abs_mul, abs_pow, abs_of_nonneg (Int.natCast_nonneg _)]
    rw [mul_assoc |c t|]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have qp : (q : ℤ) ≤ 2 ^ B := (show (q : ℤ) ≤ p by exact_mod_cast hp.le).trans pb
    unfold H
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact (mul_le_mul (pow_le_pow_left₀ (by positivity) qp _)
        (pow_le_pow_left₀ (by positivity) pb _) (by positivity) (by positivity)).trans
          (by rw [← pow_add, Nat.add_sub_of_le (deg_le t mx)])
    · exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) vb _)
        (pow_le_pow_left₀ (abs_nonneg _) ub _) (by positivity) (by positivity)).trans
          (by rw [← pow_add, Nat.add_sub_of_le t.2.2.isLt.le])
  rw [← sum_mul] at bound
  apply lt_of_lt_of_eq (bound.trans_lt (mul_lt_mul_of_pos_right cs hH))
  unfold H
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  ring

end


/-! ## Separation and the low-precision equation -/

section
open Finset
variable {p q m n D K L R : ℕ} {u : ℕ → ℤ}

/-- Separation of multiples separates all exponent pairs in the box.
Only the case of opposing coordinate differences needs the full hypothesis. -/
lemma Apart.gap {a b : ℕ × ℕ} (sep : Apart R R m n) (mr : R < m) (mn : m < n)
    (ha : 2 * (a.1 + a.2) ≤ R) (hb : 2 * (b.1 + b.2) ≤ R)
    (ne : b ≠ a) (le : expo m n a ≤ expo m n b) :
    expo m n a + R ≤ expo m n b := by
  unfold expo at *
  have diff (x y : ℕ) (lt : x < y) (z : ℕ) : x * z + z ≤ y * z := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right z lt
  rcases lt_trichotomy a.1 b.1 with lt | eq | gt
  · by_cases h : b.2 < a.2
    · have s := sep (b.1 - a.1) (a.2 - b.2) (by omega) (by omega)
      have e : (b.1 - a.1) * m + a.1 * m = b.1 * m := by rw [← add_mul, Nat.sub_add_cancel lt.le]
      have f : (a.2 - b.2) * n + b.2 * n = a.2 * n := by rw [← add_mul, Nat.sub_add_cancel h.le]
      omega
    · have := Nat.mul_le_mul_right n (le_of_not_gt h)
      have := diff _ _ lt m
      omega
  · have nn : a.2 ≠ b.2 := fun e => ne (Prod.ext eq.symm e.symm)
    rw [eq] at le ⊢
    rcases lt_or_gt_of_ne nn with h | h <;> have := diff _ _ h n <;> omega
  · by_cases h : a.2 < b.2
    · have s := sep (a.1 - b.1) (b.2 - a.2) (by omega) (by omega)
      have e : (a.1 - b.1) * m + b.1 * m = a.1 * m := by rw [← add_mul, Nat.sub_add_cancel gt.le]
      have f : (b.2 - a.2) * n + a.2 * n = b.2 * n := by rw [← add_mul, Nat.sub_add_cancel h.le]
      omega
    · have := Nat.mul_le_mul_right n (le_of_not_gt h)
      have := diff _ _ gt m
      omega

/-- The arithmetic data carried by a recurring prefix. The same U,V
must work at all precisions through Km, with height independent of K. -/
def Approximates (p q B : ℕ) (u : ℕ → ℤ) : Prop :=
  ∀ K R : ℕ, ∃ m n : ℕ, ∃ U V : ℤ, R < m ∧ m < n ∧ n ≤ 2 * m ∧ Apart R R m n ∧
    U ≠ 0 ∧ |U| ≤ (2 : ℤ) ^ (B * m) ∧ |V| ≤ (2 : ℤ) ^ (B * m) ∧
    ∀ N ≤ K * m, ∀ z : ZMod (q ^ N), IsUnit (p : ZMod (q ^ N)) → p * z = q → z ^ N = 0 →
      (U : ZMod (q ^ N)) * (∑ i : Fin K, z ^ (expo m n (point u i))) = V

/-- Low coefficients vanish, so the cleared integer is divisible by q^(Lm).
It is strictly smaller than this modulus and therefore zero. -/
lemma vanish {B : ℕ} {U V : ℤ} {c : Box D → ℤ} (hq : 2 ≤ q) (hp : q < p)
    (hc : p.Coprime q) (mn : m < n) (mx : n ≤ 2 * m) (pb : (p : ℤ) ≤ 2 ^ B)
    (ub : |U| ≤ (2 : ℤ) ^ (B * m)) (vb : |V| ≤ (2 : ℤ) ^ (B * m))
    (cs : (∑ t, |c t|) < (2 : ℤ) ^ m)
    (le : 4 * B * D + 1 ≤ L)
    (low : ∀ a : ℕ × ℕ, a.1 < L → a.2 < L → coeff u K c a = 0)
    (rel : ∀ z : ZMod (q ^ (L * m)), IsUnit (p : ZMod (q ^ (L * m))) → p * z = q → z ^ (L * m) = 0 →
      (U : ZMod (q ^ (L * m))) * (∑ i : Fin K, z ^ (expo m n (point u i))) = V) :
    cleared p q m n U V c = 0 := by
  apply small_zero (N := L * m) hq
  · exact (cleared_small hp mx pb ub vb cs).trans_le
      (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right m le))
  obtain ⟨z, unit, ratio, nil⟩ := ratio_mod hc (L * m)
  rw [cleared_mod z ratio u K c mx U V (rel z unit ratio nil)]
  suffices sparse (grid u D K) (coeff u K c) m n z = 0 by rw [this, mul_zero, mul_zero]
  unfold sparse
  apply sum_eq_zero
  intro a _
  by_cases h : a.1 < L ∧ a.2 < L
  · rw [low a h.1 h.2, Int.cast_zero, zero_mul]
  have big : L * m ≤ expo m n a := by
    unfold expo
    by_cases h₁ : L ≤ a.1
    · exact (Nat.mul_le_mul_right _ h₁).trans (Nat.le_add_right _ _)
    · exact (Nat.mul_le_mul (by omega : L ≤ a.2) mn.le).trans (Nat.le_add_left _ _)
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le big
  rw [hb, pow_add, nil, zero_mul, mul_zero]

end


/-! ## The contradiction at higher precision -/

section
open Finset
variable {p q m n D K L R : ℕ} {u : ℕ → ℤ}

/-- Choose the scale only after the entire finite polynomial and its
expansion have been fixed. Thus even very large coefficients are harmless. -/
lemma cutoff (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℤ) (H : ℤ) :
    ∃ R : ℕ, H < 2 ^ R ∧ ∀ a ∈ s, 2 * (a.1 + a.2) ≤ R ∧ |c a| < 2 ^ R := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt H (by decide : (1 : ℤ) < 2)
    exact ⟨k, hk, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨k, hk, le⟩ := ih
    obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt |c a| (by decide : (1 : ℤ) < 2)
    let R := k + l + 2 * (a.1 + a.2)
    have pow (j : ℕ) (h : j ≤ R) : (2 : ℤ) ^ j ≤ 2 ^ R := pow_le_pow_right₀ (by decide) h
    refine ⟨R, hk.trans_le (pow k (by unfold R; omega)), fun b hb => ?_⟩
    rcases mem_insert.mp hb with rfl | mem
    · exact ⟨by unfold R; omega, hl.trans_le (pow l (by unfold R; omega))⟩
    · exact ⟨(le b mem).1.trans (by unfold R; omega),
        (le b mem).2.trans_le (pow k (by unfold R; omega))⟩

/-- A low-order zero produces an exact integer equation. Reducing the
same equation at the full precision Km then contradicts the first surviving
coefficient. All degree choices precede the choice of block lengths. -/
theorem no_approximation {B : ℕ} (hq : 2 ≤ q) (hp : q < p) (hc : p.Coprime q)
    (pb : (p : ℤ) ≤ 2 ^ B) (ap : Aperiodic u) (bal : Balanced u)
    (bits : ∀ i, u i = 0 ∨ u i = 1) (approx : Approximates p q B u) : False := by
  -- D is chosen so that the dimension D³ exceeds the square L².
  let A := 4 * B + 1
  let D := A * A + 1
  let L := A * D
  have dp : 0 < D := Nat.succ_pos _
  have dim : L * L < D * (D * D) := by
    rw [show L * L = A * A * (D * D) by unfold L; ring]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
  obtain ⟨x, y, h, late, inj, low⟩ := exposed ap bal bits D
  let H := 2 * D + D * h
  -- Even after losing BDm powers in the multiplier, the guaranteed
  -- nonzero term (at exponent at most 2Hm) remains detectable.
  let K := L + h + B * D + 2 * H + 3
  have hk : h < K := by unfold K; omega
  obtain ⟨c, nz, kill⟩ := auxiliary u K dim
  obtain ⟨a, mem, ca, small⟩ := coeff_survives inj bits (⟨h, hk⟩ : Fin K) late low nz
  change a.1 + a.2 ≤ H at small
  let s := grid u D K
  let f := coeff u K c
  obtain ⟨R, cr, bounds⟩ := cutoff s f (∑ t, |c t|)
  obtain ⟨m, n, U, V, mr, mn, mx, sep, un, ub, vb, rel⟩ := approx K R
  have cs : (∑ t, |c t|) < (2 : ℤ) ^ m := cr.trans_le (pow_le_pow_right₀ (by decide) mr.le)
  have ld : 4 * B * D + 1 ≤ L := by
    unfold L A
    rw [add_mul, one_mul]
    omega
  have exactZero := vanish hq hp hc mn mx pb ub vb cs ld kill
    (rel (L * m) (Nat.mul_le_mul_right m (by unfold K; omega)))
  -- Choose the *numerically* least exponent with nonzero coefficient.
  -- The exposed point bounds its size but need not itself be this term.
  let active := s.filter (fun b => f b ≠ 0)
  have am : a ∈ active := mem_filter.mpr ⟨mem, ca⟩
  obtain ⟨b, bm, least⟩ := exists_min_image active (expo m n) ⟨a, am⟩
  obtain ⟨bs, bn⟩ := mem_filter.mp bm
  have gap (w) (hw : w ∈ s) (ne : w ≠ b) (nw : f w ≠ 0) :
      expo m n b + R ≤ expo m n w :=
    sep.gap mr mn (bounds b bs).1 (bounds w hw).1 ne (least w (mem_filter.mpr ⟨hw, nw⟩))
  have sz : expo m n b ≤ 2 * H * m := by
    apply (least a am).trans
    have l := Nat.mul_le_mul_right (2 * m) small
    rw [add_mul] at l
    unfold expo
    rw [show 2 * H * m = H * (2 * m) by ring]
    exact (Nat.add_le_add (Nat.mul_le_mul_left a.1 (by omega : m ≤ 2 * m))
      (Nat.mul_le_mul_left a.2 mx)).trans l
  have prec : B * m * D + 1 + (expo m n b + R) ≤ K * m := by
    have e : K * m = L * m + h * m + B * m * D + 2 * H * m + 3 * m := by unfold K; ring
    omega
  have us : |U ^ D| < (2 : ℤ) ^ (B * m * D + 1) := by
    rw [abs_pow, pow_succ (2 : ℤ) (B * m * D), pow_mul (2 : ℤ) (B * m) D]
    have le := pow_le_pow_left₀ (abs_nonneg _) ub D
    have po : 0 < ((2 : ℤ) ^ (B * m)) ^ D := by positivity
    linarith
  obtain ⟨z, unit, ratio, nil⟩ := ratio_mod hc (K * m)
  apply lowest_survives hq (pow_ne_zero D un) us bs bn (bounds b bs).2 gap prec hc ratio
  apply (unit.pow (3 * D * m)).mul_left_cancel
  rw [mul_zero, Int.cast_pow, ← cleared_mod z ratio u K c mx U V
    (rel (K * m) le_rfl z unit ratio nil), exactZero, Int.cast_zero]

end


/-! ## Affine normalization of the orbit at consecutive cuts -/

section

variable {p q m n : ℕ} {b : ℝ} {d u : ℕ → ℤ}

/-- Time elapsed between the initial cut and cut i. -/
def elapsed (B : Blocks d m n) (i : ℕ) := B.f i - B.f 0

lemma elapsed_step (B : Blocks d m n) (i : ℕ) :
    elapsed B (i + 1) = elapsed B i + (if B.e i = 0 then m else n) := by
  have := B.mono.monotone (Nat.zero_le i)
  unfold elapsed
  rw [B.step]
  omega

lemma elapsed_ge (B : Blocks d m n) (le : m ≤ n) (i : ℕ) : i * m ≤ elapsed B i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul, elapsed_step]
    split <;> omega

/-- On a common prefix, the time of a cut is the linear combination of
the two lengths with exactly the coordinates used in the polynomial. -/
lemma elapsed_eq (B : Blocks d m n) (bits : ∀ i, u i = 0 ∨ u i = 1)
    (i : ℕ) (agree : ∀ j < i, B.e j = u j) : elapsed B i = expo m n (point u i) := by
  induction i with
  | zero => simp [elapsed, expo, point, ones, count]
  | succ i ih =>
    rw [elapsed_step, ih (fun j hj => agree j (by omega)), agree i (by omega)]
    have a := ones_spec bits i
    have c := (ones_spec bits (i + 1)).1
    rw [count_succ, zero_add] at c
    simp only [expo, point]
    rcases bits i with e | e
    · rw [ite_eq_left e, show ones u (i + 1) = ones u i by omega,
        show i + 1 - ones u i = i - ones u i + 1 by omega, Nat.succ_mul]
      omega
    · rw [ite_eq_right (by omega : u i ≠ 0), show ones u (i + 1) = ones u i + 1 by omega,
        Nat.add_sub_add_right, Nat.succ_mul, add_assoc]

/-- An integer sequence attached to the consecutive cuts, with the same
additive constant U for both return times. -/
def Flow (p q m n : ℕ) {d : ℕ → ℤ} (B : Blocks d m n) (W : ℕ → ℤ) (U : ℤ) : Prop :=
  ∀ i, let l := if B.e i = 0 then m else n
       (p : ℤ) ^ l * (W i - U) = (q : ℤ) ^ l * W (i + 1)

/-- Iterating the recurrence modulo q^N telescopes without introducing
denominators because p is a unit. -/
lemma Flow.sum {B : Blocks d m n} {W : ℕ → ℤ} {U : ℤ} (F : Flow p q m n B W U)
    {A : Type} [CommRing A] (z : A) (unit : IsUnit (p : A)) (ratio : (p : A) * z = q) (k : ℕ) :
    (W 0 : A) = U * (∑ i : Fin k, z ^ (elapsed B i)) + z ^ (elapsed B k) * W k := by
  induction k with
  | zero => simp [elapsed]
  | succ k ih =>
    let l := if B.e k = 0 then m else n
    have rec' : (W k : A) - U = z ^ l * W (k + 1) := by
      apply (unit.pow l).mul_left_cancel
      rw [← mul_assoc, ← mul_pow, ratio]
      have eq := congrArg (Int.cast (R := A)) (F k)
      simpa only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_natCast, l] using eq
    rw [Fin.sum_univ_castSucc, ih, elapsed_step, pow_add]
    change _ = U * ((∑ i : Fin k, z ^ (elapsed B i)) + z ^ (elapsed B k)) +
      z ^ (elapsed B k) * z ^ l * W (k + 1)
    linear_combination z ^ (elapsed B k) * rec'

/-- If the constant vanishes, the initial value is divisible by every
power of q. This would make both of the first two values zero. -/
lemma Flow.nonzero {B : Blocks d m n} {W : ℕ → ℤ} {U : ℤ} (F : Flow p q m n B W U)
    (hq : 2 ≤ q) (hc : p.Coprime q) (mn : m < n) (diff : W 0 ≠ W 1) : U ≠ 0 := by
  intro hz
  obtain ⟨k, big⟩ := pow_unbounded_of_one_lt |W 0| (by decide : (1 : ℤ) < 2)
  obtain ⟨z, unit, ratio, nil⟩ := ratio_mod hc k
  have enough : k ≤ elapsed B k :=
    (Nat.le_mul_of_pos_right k B.pos.1).trans (elapsed_ge B mn.le k)
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le enough
  have a := F.sum z unit ratio k
  rw [hz, Int.cast_zero, zero_mul, hl, pow_add, nil, zero_mul, zero_mul, add_zero] at a
  have w0 := small_zero hq big a
  have eq := F 0
  have qp : 0 < (q : ℤ) := by exact_mod_cast (by omega : 0 < q)
  dsimp only at eq
  rw [w0, hz, sub_zero, mul_zero] at eq
  exact diff (w0.trans ((mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero _ qp.ne')).symm)

/-- An affine change turns two separate block constants into one. Here
P,Q are p^m,q^m and S,T are p^n,q^n. The determinant PT-QS is nonzero
because n > m. The two displayed identities are obtained by elimination. -/
def determinant (p q m n : ℕ) : ℤ := (p : ℤ) ^ m * q ^ n - (q : ℤ) ^ m * p ^ n

/-- The common additive term after eliminating the two block errors. -/
def common (p q m n : ℕ) (a b : ℤ) : ℤ :=
  ((p : ℤ) ^ m - q ^ m) * b - ((p : ℤ) ^ n - q ^ n) * a

/-- The transformed integer at a cut. Its multiplier is the determinant. -/
def state (p q m n : ℕ) (a b g : ℤ) : ℤ :=
  determinant p q m n * g - (a * (p : ℤ) ^ n - b * (p : ℤ) ^ m)

/-- The determinant can be factored into nonzero powers times
q^(n-m)-p^(n-m), which is strictly negative. -/
lemma det_ne (hq : 2 ≤ q) (hp : q < p) (mn : m < n) : determinant p q m n ≠ 0 := by
  have qp : 0 < (q : ℤ) := by exact_mod_cast (by omega : 0 < q)
  have pq : (q : ℤ) < p := by exact_mod_cast hp
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le mn.le
  have lt := pow_lt_pow_left₀ pq qp.le (by omega : l ≠ 0)
  unfold determinant
  rw [pow_add, pow_add]
  exact sub_ne_zero.mpr (by
    have step := mul_lt_mul_of_pos_left lt (mul_pos (pow_pos (qp.trans pq) m) (pow_pos qp m))
    linarith)

/-- Equal digit blocks have the same integer error when their entire
length is traversed in one step. -/
lemma block_const {g : ℕ → ℤ} (B : Blocks (digit p q g) m n)
    {i j : ℕ} (eq : B.e i = B.e j) :
    let l := if B.e i = 0 then m else n
    (p : ℤ) ^ l * g (B.f i) - (q : ℤ) ^ l * g (B.f (i + 1)) =
      (p : ℤ) ^ l * g (B.f j) - (q : ℤ) ^ l * g (B.f (j + 1)) := by
  dsimp only
  rw [B.step, B.step j, ← eq]
  linarith [(B.copy _ _ eq).cross_mul]

/-- Constants of the representative zero and one blocks, used at every cut. -/
def err (p q l : ℕ) (g : ℕ → ℤ) (f : ℕ → ℕ) (i : ℕ) : ℤ :=
  (p : ℤ) ^ l * g (f i) - (q : ℤ) ^ l * g (f (i + 1))

lemma block_flow {g : ℕ → ℤ} (B : Blocks (digit p q g) m n)
    {r s : ℕ} (zr : B.e r = 0) (os : B.e s = 1) :
    let a := err p q m g B.f r
    let b := err p q n g B.f s
    Flow p q m n B (fun i => state p q m n a b (g (B.f i))) (common p q m n a b) := by
  intro a b i
  dsimp only [state, common, determinant]
  rcases B.bits i with zi | oi
  · have eq := block_const B (zi.trans zr.symm)
    dsimp only at eq
    rw [ite_eq_left zi] at eq ⊢
    change _ = a at eq
    linear_combination ((p : ℤ) ^ m * q ^ n - (q : ℤ) ^ m * p ^ n) * eq
  · have eq := block_const B (oi.trans os.symm)
    dsimp only at eq
    have ne : B.e i ≠ 0 := by omega
    rw [ite_eq_right ne] at eq ⊢
    change _ = b at eq
    linear_combination ((p : ℤ) ^ m * q ^ n - (q : ℤ) ^ m * p ^ n) * eq

end


/-! ## Heights uniform in the length of the matched prefix -/

section

variable {p q m n A B : ℕ} {b : ℝ} {x y : ℤ} {u : ℕ → ℤ}

/-- Height at scale m measured in bits. All constants here will be fixed
using only the first occurrence of each symbol, independently of K. -/
def Height (m A : ℕ) (z : ℤ) : Prop := |z| ≤ (2 : ℤ) ^ (A * m)

lemma Height.weaken (hx : Height m A x) (le : A ≤ B) : Height m B x :=
  le_trans hx (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (Nat.mul_le_mul_right _ le))

lemma Height.mul (hx : Height m A x) (hy : Height m B y) : Height m (A + B) (x * y) := by
  unfold Height at *
  rw [abs_mul, add_mul, pow_add]
  exact mul_le_mul hx hy (abs_nonneg _) (by positivity)

/-- A difference of two numbers at the same height costs at most one bit
per unit of scale, since m is positive. -/
lemma Height.sub (hx : Height m A x) (hy : Height m A y) (mp : 0 < m) :
    Height m (A + 1) (x - y) := by
  unfold Height at *
  apply (abs_sub _ _).trans
  have le : A * m + 1 ≤ (A + 1) * m := by rw [add_mul, one_mul]; omega
  apply le_trans _ (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) le)
  rw [pow_succ]
  linarith

/-- Bound all initial integer parts by one exponential. The shift by one
in the exponent covers the fixed starting value and the growth constant. -/
lemma Trapped.height (T : Trapped p q b) (hb : 1 < b) :
    ∃ C : ℕ, (p : ℤ) ≤ 2 ^ C ∧ ∀ i, |T.g i| ≤ (2 : ℤ) ^ (C * (i + 1)) := by
  obtain ⟨C, high⟩ := pow_unbounded_of_one_lt
    ((p : ℝ) + b+|(T.g 0 : ℝ)|+|T.C|) (by norm_num : (1 : ℝ) < 2)
  have pp : 0 ≤ (p : ℝ) := by positivity
  have g0 := abs_nonneg (T.g 0 : ℝ)
  have cp := abs_nonneg T.C
  have pb : (p : ℝ) ≤ 2 ^ C := by linarith
  have bc : b ≤ 2 ^ C := by linarith
  have sz : |(T.g 0 : ℝ)| + |T.C| ≤ 2 ^ C := by linarith
  refine ⟨C, by exact_mod_cast pb, fun i => ?_⟩
  have bd : |(T.g i : ℝ) - T.g 0| ≤ |T.C| * b ^ i := by
    by_cases z : i = 0
    · simp [z, cp]
    · exact (T.growth 0 i (by omega)).2.trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (zero_lt_one.trans hb).le _))
  have mag : |(T.g i : ℝ)| ≤ (2 : ℝ) ^ (C * (i + 1)) := by
    rw [pow_mul, pow_succ']
    apply le_trans _ (mul_le_mul sz (pow_le_pow_left₀ (zero_lt_one.trans hb).le bc i)
      (by have := zero_lt_one.trans hb; positivity) (by positivity))
    rw [add_mul]
    have ini := mul_le_mul_of_nonneg_left (one_le_pow₀ hb.le (n := i)) g0
    have tri := abs_add_le ((T.g i : ℝ) - T.g 0) (T.g 0 : ℝ)
    rw [sub_add_cancel] at tri
    linarith
  exact_mod_cast mag

/-- Each of the finitely many representative cuts is at an index O(m).
The same exponent also bounds the p and q powers in both blocks. -/
lemma initial_heights (T : Trapped p q b) (hp : q < p) (hb : 1 < b) (J : ℕ) :
    ∃ A : ℕ, (p : ℤ) ≤ 2 ^ A ∧ ∀ m n (F : Blocks (digit p q T.g) m n), n ≤ 2 * m →
      (∀ i ≤ J, Height m A (T.g (F.f i))) ∧
      (∀ l ≤ 2 * m, Height m A ((p : ℤ) ^ l) ∧ Height m A ((q : ℤ) ^ l)) := by
  obtain ⟨C, pb, sz⟩ := T.height hb
  let A := C * (4 + 2 * J)
  have le : C * 2 ≤ A := Nat.mul_le_mul_left _ (by omega)
  refine ⟨A, pb.trans (pow_le_pow_right₀ (by decide) (by omega)), fun m n F mx => ?_⟩
  constructor
  · intro i ij
    apply (sz _).trans
    apply pow_le_pow_right₀ (by decide)
    unfold A
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    have mp := F.pos.1
    have bd := (F.cut_bound mx i).trans (Nat.mul_le_mul_right m (by omega : 3 + 2 * i ≤ 3 + 2 * J))
    rw [show (4 + 2 * J) * m = (3 + 2 * J) * m + m by ring]
    omega
  · intro l hl
    have ht (a : ℕ) (ha : (a : ℤ) ≤ 2 ^ C) : Height m A ((a : ℤ) ^ l) := by
      unfold Height
      rw [abs_pow, abs_of_nonneg (Int.natCast_nonneg _)]
      apply (pow_le_pow_left₀ (by positivity) ha l).trans
      rw [← pow_mul]
      apply pow_le_pow_right₀ (by decide)
      apply (Nat.mul_le_mul_left C hl).trans
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ le
    exact ⟨ht p pb, ht q ((show (q : ℤ) ≤ p by exact_mod_cast hp.le).trans pb)⟩

/-- Height bounds after eliminating the two block constants. -/
lemma data_heights (mp : 0 < m)
    (P : Height m A ((p : ℤ) ^ m)) (Q : Height m A ((q : ℤ) ^ m))
    (S : Height m A ((p : ℤ) ^ n)) (T : Height m A ((q : ℤ) ^ n))
    {a b g : ℤ} (ha : Height m (A + A + 1) a) (hb : Height m (A + A + 1) b) (hg : Height m A g) :
    Height m (3 * A + 3) (common p q m n a b) ∧
    Height m (3 * A + 3) (state p q m n a b g) := by
  have hx := (((P.sub Q mp).mul hb).sub ((S.sub T mp).mul ha) mp)
  have hy := (((P.mul T).sub (Q.mul S) mp).mul hg)
  have hz := (ha.mul S).sub (hb.mul P) mp
  exact ⟨hx.weaken (by omega), ((hy.weaken (Nat.le_succ _)).sub hz mp).weaken (by omega)⟩

end


/-! ## The exact-width theorem and its half-open corollary -/

section

variable {p q : ℕ} {b : ℝ} {u : ℕ → ℤ}

/-- A recurring prefix supplies the equations at every precision up to Km.
Choose the two representative letters *before* K, and request a match long
enough to include them even if K is small. -/
theorem Trapped.approximations (T : Trapped p q b)
    (hq : 2 ≤ q) (hp : q < p) (hc : p.Coprime q) (hb : 1 < b)
    (recurs : ∀ k, Recurs (digit p q T.g) u k)
    (bits : ∀ i, u i = 0 ∨ u i = 1) (ap : Aperiodic u) :
    ∃ C, (p : ℤ) ≤ 2 ^ C ∧ Approximates p q C u := by
  have both : ∃ r s, u r = 0 ∧ u s = 1 := by
    have nonconst : ¬ ∀ i, u i = u 0 := by
      intro eq
      obtain ⟨k, hk⟩ := ap 0 1 (by decide)
      exact hk (fun a _ => (eq _).trans (eq _).symm)
    obtain ⟨i, hi⟩ := not_forall.mp nonconst
    rcases bits 0 with h | h
    · exact ⟨0, i, h, by have := bits i; omega⟩
    · exact ⟨i, 0, by have := bits i; omega, h⟩
  obtain ⟨r, s, hr, hs⟩ := both
  obtain ⟨A, pb, height⟩ := initial_heights T hp hb (r + s + 1)
  refine ⟨3 * A + 3, pb.trans (pow_le_pow_right₀ (by decide) (by omega)), fun K R => ?_⟩
  obtain ⟨m, n, F, mr, mn, mx, sep, same⟩ := recurs (K + r + s + 1) R
  have er := (same r (by omega)).trans hr
  have es := (same s (by omega)).trans hs
  let a := err p q m T.g F.f r
  let b' := err p q n T.g F.f s
  let W (i : ℕ) := state p q m n a b' (T.g (F.f i))
  let U := common p q m n a b'
  have flow : Flow p q m n F W U := block_flow F er es
  have diff : W 0 ≠ W 1 := by
    intro he
    have t : T.g (F.f 0) = T.g (F.f 1) :=
      mul_left_cancel₀ (det_ne hq hp mn) (sub_left_inj.mp he)
    have lt := (T.growth _ _ (F.mono (by decide : 0 < 1))).1
    rw [t, sub_self, abs_zero] at lt
    exact lt.false
  have un := flow.nonzero hq hc mn diff
  obtain ⟨gi, powers⟩ := height _ _ F mx
  obtain ⟨P, Q⟩ := powers m (by omega)
  obtain ⟨S, T'⟩ := powers n mx
  have ha : Height m (A + A + 1) a :=
    (P.mul (gi r (by omega))).sub (Q.mul (gi (r + 1) (by omega))) F.pos.1
  have hb' : Height m (A + A + 1) b' :=
    (S.mul (gi s (by omega))).sub (T'.mul (gi (s + 1) (by omega))) F.pos.1
  have bounds := data_heights F.pos.1 P Q S T' ha hb' (gi 0 (by omega))
  refine ⟨m, n, U, W 0, mr, mn, mx, sep, un, bounds.1, bounds.2, fun N le z unit ratio nil => ?_⟩
  have eq := flow.sum z unit ratio K
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (le.trans (elapsed_ge F mn.le K))
  rw [hl, pow_add, nil, zero_mul, zero_mul, add_zero] at eq
  rw [eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [elapsed_eq F bits i (fun j hj => same j (by omega))]

/-- The two incompatible conclusions for the limiting code rule out a
trapped tail for every coprime numerator and denominator in the question. -/
theorem Trapped.impossible (T : Trapped p q b)
    (hq : 2 ≤ q) (hp : q < p) (hc : p.Coprime q) (hb : 1 < b) : False := by
  obtain ⟨v, recurs⟩ := T.ordered.limit (T.aperiodic hc hq)
  have bits (i : ℕ) : v i = 0 ∨ v i = 1 := by
    obtain ⟨m, n, F, _, _, _, _, same⟩ := recurs (i + 1) 0
    rw [← same i (by omega)]
    exact F.bits i
  have ap := T.limit_aperiodic hc hq hb recurs
  obtain ⟨C, pb, approx⟩ := T.approximations hq hp hc hb recurs bits ap
  exact no_approximation hq hp hc pb ap (recurs_balance recurs) bits approx

/-- Flatto–Lagarias–Pollington at the exact width, in the closed-arc form
of Theorem 1. Every proposed final cutoff has an escape at or after it. -/
theorem flatto_lagarias_pollington (hq : 2 ≤ q) (hp : q < p) (hc : p.Coprime q)
    {ξ : ℝ} (hx : ξ ≠ 0) (s : ℝ) (N : ℕ) :
    ∃ j ≥ N, ¬ InArc s (1 / (p : ℝ)) (ξ * ((p : ℝ) / q) ^ j) := by
  by_contra! tail
  obtain ⟨T⟩ := trapped_of_tail hq hp hx tail
  have qp : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  exact T.impossible hq hp hc ((one_lt_div qp).mpr (by exact_mod_cast hp))


/-- The infinite set of escape times for each closed arc on the circle.
The membership witness in InArc is an arbitrary integer, so s is unrestricted. -/
theorem infinite_escapes (hq : 2 ≤ q) (hp : q < p) (hc : p.Coprime q)
    {ξ : ℝ} (hx : ξ ≠ 0) (s : ℝ) :
    Set.Infinite {j : ℕ | ¬ InArc s (1 / (p : ℝ)) (ξ * ((p : ℝ) / q) ^ j)} := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨j, hj, out⟩ := flatto_lagarias_pollington hq hp hc hx s (N + 1)
  exact ⟨j, out, hj⟩

/-- The original half-open interval formulation using ordinary fractional
parts. The floor is an integer witness for membership of the closed arc
whenever the fractional part belongs to the half-open real interval. -/
theorem flatto_lagarias_pollington_half_open (hq : 2 ≤ q) (hp : q < p)
    (hc : p.Coprime q) {ξ : ℝ} (hx : ξ ≠ 0) (s : ℝ) :
    Set.Infinite {j : ℕ | Int.fract (ξ * ((p : ℝ) / q) ^ j) ∉ Set.Ico s (s + 1 / (p : ℝ))} := by
  apply (infinite_escapes hq hp hc hx s).mono
  intro j outside inside
  exact outside ⟨⌊ξ * ((p : ℝ) / q) ^ j⌋, inside.1, inside.2.le⟩

/-- The set in equation (1.4) of Flatto, Lagarias and Pollington (1995).
Membership requires a positive multiplier whose entire orbit, including
time zero, stays in the indicated half-open interval. -/
def generalizedZ (p q : ℕ) (s t : ℝ) : Set ℝ :=
  {ξ | 0 < ξ ∧ ∀ j : ℕ, Int.fract (ξ * ((p : ℝ) / q) ^ j) ∈ Set.Ico s t}

/-- The all-interval assertion following Theorem 3.1 on page 138.
This holds in particular throughout the original range 0 ≤ s ≤ 1 - 1/p. -/
theorem generalizedZ_empty (hq : 2 ≤ q) (hp : q < p) (hc : p.Coprime q) (s : ℝ) :
    generalizedZ p q s (s + 1 / (p : ℝ)) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro ξ ⟨pos, trapped⟩
  obtain ⟨j, out⟩ := (flatto_lagarias_pollington_half_open hq hp hc pos.ne' s).nonempty
  exact out (trapped j)

-- Audit the dependencies of both the direct elementary range and the full theorem.
#print axioms escape_of_lt_sq
#print axioms flatto_lagarias_pollington
#print axioms infinite_escapes
#print axioms flatto_lagarias_pollington_half_open
#print axioms generalizedZ_empty

end

end CriticalArc
