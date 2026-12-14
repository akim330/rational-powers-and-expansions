import Proofs.NumberTheory.CriticalArc

/-!
# A finite obstruction to balanced recurrence digits

For fixed coprime p > q ≥ 2, a sequence of distinct integer states with
initial magnitude and two possible errors bounded by 2^H can follow a
balanced binary coding for fewer than C H steps. The constant depends
only on p and q. See `two_error_bound` and `no_balanced_errors`.

The proof uses the polynomial obstruction of CriticalArc. The new issue
is that the initial height, the code and the integer states may all vary
with the horizon. We control where the changes of block length happen
and only use recurrence data at positions within the finite horizon.
-/

namespace CriticalArc.Uniform

section

/-! ## Finite balanced words

A prefix can be completed by a rotation. We use a finite strict version
of the slope inequalities so that all floor decisions have room at the
right endpoint. This extension will never be assumed to encode any of
the integer recurrence beyond the original horizon.
-/

variable {d u : ℕ → ℤ} {L H A m n p q : ℕ}

/-- Only compare factors fully contained in the given finite word. Both
orders of the factors are quantified, giving an absolute bound of one. -/
def BalancedOn (u : ℕ → ℤ) (L : ℕ) : Prop :=
  ∀ i j k, i + k ≤ L → j + k ≤ L → count u i k ≤ count u j k + 1

/-- Strict compatibility of any two slope constraints of positive length.
When the lengths differ we remove one prefix and charge at most one unit
of discrepancy to that prefix. Equal lengths give a strict gap directly. -/
lemma BalancedOn.cross (h : BalancedOn u L) (i j k l : ℕ)
    (ki : i + k ≤ L) (lj : j + l ≤ L) (kp : 0 < k) (lp : 0 < l) :
    (count u i k - 1) * (l : ℤ) < (count u j l + 1) * (k : ℤ) := by
  induction t : k + l using Nat.strong_induction_on generalizing i j k l with
  | ind t ih =>
    rcases lt_trichotomy k l with lt | eq | gt
    · have rec' := ih (k + (l - k)) (by omega) i (j + k) k (l - k)
        ki (by omega) kp (by omega) rfl
      have split : count u j l = count u j k + count u (j + k) (l - k) := by
        rw [← count_add, Nat.add_sub_of_le lt.le]
      rw [Nat.cast_sub lt.le] at rec'
      rw [split]
      nlinarith [mul_le_mul_of_nonneg_right (h i j k ki (by omega)) (Int.natCast_nonneg k)]
    · subst l
      exact mul_lt_mul_of_pos_right (by have := h i j k ki lj; omega) (by positivity)
    · have rec' := ih (k - l + l) (by omega) (i + l) j (k - l) l
        (by omega) lj (by omega) lp rfl
      have split : count u i k = count u i l + count u (i + l) (k - l) := by
        rw [← count_add, Nat.add_sub_of_le gt.le]
      rw [Nat.cast_sub gt.le] at rec'
      rw [split]
      nlinarith [mul_le_mul_of_nonneg_right (h i j l (by omega) lj) (Int.natCast_nonneg l)]

/-- Choose a slope strictly between the largest lower constraint and the
smallest upper constraint. The empty word imposes no constraint. -/
lemma BalancedOn.slope (h : BalancedOn u L) :
    ∃ a : ℝ, ∀ i j, i ≤ L → j ≤ L → dev u a i - dev u a j < 1 := by
  by_cases lz : L = 0
  · subst L
    exact ⟨0, by simp⟩
  let s := ((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))).filter
    (fun z : ℕ × ℕ => 0 < z.2 ∧ z.1 + z.2 ≤ L)
  have mem (i k : ℕ) : (i, k) ∈ s ↔ 0 < k ∧ i + k ≤ L := by
    simp [s]
    omega
  have ne : s.Nonempty := ⟨(0, 1),(mem _ _).mpr (by omega)⟩
  let low (z : ℕ × ℕ) := ((count u z.1 z.2 : ℝ) - 1) / z.2
  let high (z : ℕ × ℕ) := ((count u z.1 z.2 : ℝ) + 1) / z.2
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image s low ne
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image s high ne
  obtain ⟨xp, xb⟩ := (mem x.1 x.2).mp hx
  obtain ⟨yp, yb⟩ := (mem y.1 y.2).mp hy
  have gap : low x < high y := by
    unfold low high
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast h.cross _ _ _ _ xb yb xp yp
  obtain ⟨a, la, ah⟩ := exists_between gap
  have diff (i k : ℕ) (kp : 0 < k) (ik : i + k ≤ L) :
      |dev u a (i + k) - dev u a i| < 1 := by
    have hm := (mem i k).mpr ⟨kp, ik⟩
    have kl : 0 < (k : ℝ) := by positivity
    have lo' := (hmax (i, k) hm).trans_lt la
    have hi' := ah.trans_le (hmin (i, k) hm)
    simp only [low, high] at lo' hi'
    have lo := (div_lt_iff₀ kl).mp lo'
    have hi := (lt_div_iff₀ kl).mp hi'
    rw [dev_add, abs_lt]
    constructor <;> linarith only [lo, hi]
  refine ⟨a, fun i j hi hj => ?_⟩
  rcases lt_trichotomy i j with lt | eq | gt
  · have := diff i (j - i) (by omega) (by omega)
    rw [Nat.add_sub_of_le lt.le, abs_lt] at this
    linarith
  · simp [eq]
  · have := diff j (i - j) (by omega) (by omega)
    rw [Nat.add_sub_of_le gt.le, abs_lt] at this
    linarith

/-- The largest prefix deviation is a valid intercept for every one of
the prescribed floor values. Continuing the floors gives an ordered code. -/
lemma BalancedOn.extend (h : BalancedOn u L) :
    ∃ d y, OrderedCode d y ∧ ∀ i < L, d i = u i := by
  obtain ⟨a, ha⟩ := h.slope
  obtain ⟨j, hj, largest⟩ := Finset.exists_max_image (Finset.range (L + 1)) (dev u a) (by simp)
  let r := dev u a j
  let x (i : ℕ) := r + a * i
  have value (i : ℕ) (hi : i ≤ L) : ⌊x i⌋ = count u 0 i := by
    have le : dev u a i ≤ r := largest _ (Finset.mem_range.mpr (by omega))
    have lt : r - dev u a i < 1 := ha _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hi
    rw [Int.floor_eq_iff]
    unfold x
    unfold dev at le lt
    constructor <;> linarith
  let y (i : ℕ) := Int.fract (x i)
  let d (i : ℕ) := ⌊x (i + 1)⌋ - ⌊x i⌋
  have rel (i : ℕ) : (d i : ℝ) = a + y i - y (i + 1) := by
    simp only [d, y, Int.fract, x, Int.cast_sub, Nat.cast_add, Nat.cast_one]
    ring
  have span (i j : ℕ) : y i - y j < 1 :=
    (sub_le_self _ (Int.fract_nonneg _)).trans_lt (Int.fract_lt_one _)
  refine ⟨d, y,?_, fun i hi => ?_⟩
  · intro i j le
    have lo : d i < d j + 1 := by
      have h' : (d i : ℝ) < d j + 1 := by linarith [rel i, rel j, span (j + 1) (i + 1)]
      exact_mod_cast h'
    have hi : d j < d i + 2 := by
      have h' : (d j : ℝ) < d i + 2 := by linarith [rel i, rel j, span j i, span (i + 1) (j + 1)]
      exact_mod_cast h'
    rcases show d i = d j ∨ d j = d i + 1 by omega with e | e
    · have er : (d i : ℝ) = d j := by exact_mod_cast e
      exact Or.inl ⟨e, by linarith [rel i, rel j]⟩
    · have er : (d j : ℝ) = d i + 1 := by exact_mod_cast e
      exact Or.inr ⟨e, by linarith [rel i, rel j, span j i]⟩
  · unfold d
    rw [value _ hi, value _ hi.le, count_succ, zero_add]
    omega

end

section

variable {p q A H L m n : ℕ} {d : ℕ → ℤ}

/-- An integer recurrence with a binary coding on just the measured prefix.
Equal labels force equal errors, with no condition on the size of the gap
between the two error values. Index L is included for states, excluded for
errors. H measures initial size in bits and A fixes the growth rate. -/
structure Segment (p q A H L : ℕ) (d : ℕ → ℤ) where
  /-- The integer state at each time. No data beyond L are constrained. -/
  g : ℕ → ℤ
  /-- Distinct integer states allow a divisibility lower bound. -/
  distinct : ∀ i j, i < j → j ≤ L → g i ≠ g j
  /-- The initial size and subsequent growth share one fixed exponent. -/
  size : ∀ i ≤ L, |g i| ≤ (2 : ℤ) ^ (A * (H + i))
  /-- The labels completely determine the error inside the prefix. -/
  code : ∀ i j, i < L → j < L → d i = d j → digit p q g i = digit p q g j

/-- A match is impossible when the required power of q exceeds the size
of the integer difference. The extra bit pays for subtraction. -/
lemma Segment.bound (S : Segment p q A H L d) (hq : 2 ≤ q) (hc : p.Coprime q)
    {i j k : ℕ} (lt : i < j) (endj : j + k ≤ L) (match' : Agree d i j k) :
    k ≤ A * (H + j) + 1 := by
  have same : Agree (digit p q S.g) i j k :=
    fun a ha => S.code _ _ (by omega) (by omega) (match' a ha)
  have nz : S.g j - S.g i ≠ 0 := sub_ne_zero.mpr (S.distinct i j lt (by omega)).symm
  have lower := (Nat.pow_le_pow_left hq k).trans
    (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (same.dvd hc))
  have low : (2 : ℤ) ^ k ≤ |S.g j - S.g i| := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast lower
  have le : |S.g i| ≤ (2 : ℤ) ^ (A * (H + j)) :=
    (S.size i (by omega)).trans (pow_le_pow_right₀ (by decide)
      (Nat.mul_le_mul_left _ (by omega)))
  have upper : (2 : ℤ) ^ k ≤ 2 ^ (A * (H + j) + 1) := by
    rw [pow_succ]
    linarith [abs_sub (S.g j) (S.g i), S.size j (by omega)]
  exact (pow_le_pow_iff_right₀ (by decide : (1 : ℤ) < 2)).mp upper

/-- The i-th cut is at least im positions after time zero. -/
lemma cut_lower (F : Blocks d m n) (mn : m ≤ n) (i : ℕ) : i * m ≤ F.f i :=
  (elapsed_ge F mn i).trans (Nat.sub_le _ _)

/-- If the current cut is at most d times the reference length, this
larger constant covers a run long enough to contradict the match bound. -/
def reach (A d : ℕ) := d + A * (d + 2) + 6

lemma reach_ge (A d : ℕ) : d ≤ reach A d := by unfold reach; omega

/-- A long interval containing no one is a repetition of the m-block.
Locate a one in physical time, even if m is tiny compared with n. -/
lemma Segment.hit (S : Segment p q A H L d) (hq : 2 ≤ q) (hc : p.Coprime q)
    (F : Blocks d m n) (mn : m ≤ n) (hn : H ≤ n) (i b : ℕ)
    (early : F.f i ≤ b * n) (room : reach A b * n ≤ L) :
    ∃ j ≥ i, F.e j = 1 ∧ F.f (j + 1) ≤ reach A b * n := by
  have mp := F.pos.1
  have np := F.pos.2
  -- k is the first integer with km above the available bit bound.
  let t := A * ((b + 2) * n) + 1
  let k := t / m + 1
  have km : t < k * m := by
    exact (Nat.div_lt_iff_lt_mul mp).mp (Nat.lt_succ_self _)
  have top : F.f i + k * m + n ≤ reach A b * n := by
    have h := Nat.div_mul_le_self t m
    unfold reach
    rw [add_mul _ 6, add_mul b, mul_assoc A]
    rw [show k * m = t / m * m + m by unfold k; rw [add_mul, one_mul]]
    have ht : t = A * ((b + 2) * n) + 1 := rfl
    omega
  by_contra! none
  -- Until the alleged first one, the cuts are exactly m apart.
  have run : ∀ a ≤ k, F.e (i + a) = 0 ∧ F.f (i + a) = F.f i + a * m := by
    intro a
    induction a with
    | zero =>
      intro _
      simp only [Nat.add_zero, Nat.zero_mul, and_true]
      rcases F.bits i with z | o
      · exact z
      · have := none i le_rfl o
        rw [F.step, ite_eq_right (by omega : F.e i ≠ 0)] at this
        omega
    | succ a ih =>
      intro le
      obtain ⟨z, eq⟩ := ih (by omega)
      have next : F.f (i + a.succ) = F.f i + a.succ * m := by
        rw [Nat.add_succ, F.step, ite_eq_left z, eq, Nat.succ_mul, add_assoc]
      refine ⟨?_, next⟩
      rcases F.bits (i + a.succ) with zz | oo
      · exact zz
      · have := none _ (by omega : i ≤ i + a.succ) oo
        have up : a.succ * m ≤ k * m := Nat.mul_le_mul_right m le
        rw [F.step, ite_eq_right (by omega : F.e (i + a.succ) ≠ 0), next] at this
        omega
  have same : Agree F.e i (i + 1) k := by
    intro a ha
    rw [(run a ha.le).1, show i + 1 + a = i + (a + 1) by omega, (run (a + 1) ha).1]
  obtain ⟨l, kl, copy⟩ := F.expand same
  rw [min_eq_left mn, mul_comm] at kl
  have cut : F.f (i + 1) = F.f i + m := by
    rw [F.step, ite_eq_left (by simpa using (run 0 (Nat.zero_le _)).1)]
  have rp := S.bound hq hc (F.mono (show i < i + 1 by omega))
    (show F.f (i + 1) + k * m ≤ L by omega) (fun a ha => copy a (ha.trans_le kl))
  have le := Nat.mul_le_mul_left A (show H + F.f (i + 1) ≤ (b + 2) * n by
    rw [add_mul]; omega)
  unfold t at km
  omega

end

section

variable {p q A H L m n : ℕ} {d : ℕ → ℤ}

/-- The first two occurrences of one certify an upper bound for every
gap in the full ordered extension. No further recurrence data are used. -/
lemma gap_of_two (B : Blocks d m n) {i j : ℕ} (hi : B.e i = 1) (hj : B.e j = 1)
    (lt : i + 1 ≤ j) : ∀ b, ∃ a < j + 1, B.e (b + a) = 1 := by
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
  intro b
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

/-- Quantitative form of the change of orientation in Blocks.enlarge.
After at most k steps the shorter block has grown, with at most km
letters added to n. P records the invariant during the run, Q the
stronger separation available once the orientation changes. -/
lemma switch (B : Blocks d m n) (mn : m < n)
    (P Q : ℕ → ℕ → Prop) (init : P m n)
    (keep : ∀ x y, x < y → P x y → P x (x + y))
    (advance : ∀ x y, x < y → P x y → Q y (y + x))
    (k : ℕ) (gap : ∀ i, ∃ a < k, B.e (i + a) = 1) :
    ∃ a b, n ≤ a ∧ a < b ∧ b ≤ 2 * a ∧ a ≤ n + k * m ∧ Q a b ∧
      Nonempty (Blocks d a b) := by
  induction k generalizing n with
  | zero =>
    obtain ⟨a, ha, _⟩ := gap 0
    omega
  | succ k ih =>
    have mp := B.pos.1
    by_cases iso : ∀ i, B.e i = 1 → B.e (i + 1) = 0
    · obtain ⟨a, b, ma, ab, ba, bound, prop, F⟩ := ih (B.induce iso) (by omega)
        (keep _ _ mn init) (by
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
          contradiction)
      rw [Nat.succ_mul]
      exact ⟨a, b, by omega, ab, ba, by omega, prop, F⟩
    · let F := B.flip.induce (B.isolated_flip iso)
      exact ⟨n, n + m, le_rfl, by omega, by omega, by omega, advance _ _ mn init, ⟨F⟩⟩

end

section

variable {p q A H L m n : ℕ} {d : ℕ → ℤ}

/-- Move just past an arbitrary threshold for the longer length. Each
return step grows it by at least one and at most doubles it. -/
lemma crossing {y : ℕ → ℝ} (ord : OrderedCode d y) (t : ℕ) :
    ∃ m n, m < n ∧ t < n ∧ n ≤ 2 * (t + 1) ∧ Nonempty (Blocks d m n) := by
  induction t with
  | zero =>
    obtain ⟨B⟩ := ord.blocks
    refine ⟨1, 2, by decide, by decide, by decide,?_⟩
    by_cases iso : ∀ i, B.e i = 1 → B.e (i + 1) = 0
    · exact ⟨B.induce iso⟩
    · exact ⟨B.flip.induce (B.isolated_flip iso)⟩
  | succ t ih =>
    obtain ⟨m, n, mn, tn, le, ⟨B⟩⟩ := ih
    by_cases past : t + 1 < n
    · exact ⟨m, n, mn, past, by omega, ⟨B⟩⟩
    have mp := B.pos.1
    by_cases iso : ∀ i, B.e i = 1 → B.e (i + 1) = 0
    · exact ⟨m, m + n, by omega, by omega, by omega, ⟨B.induce iso⟩⟩
    · exact ⟨n, n + m, by omega, by omega, by omega, ⟨B.flip.induce (B.isolated_flip iso)⟩⟩

/-- Uniform growth factor for one change of orientation. Two applications
of the hit bound locate the pair needed to force a switch. -/
def jump (A : ℕ) := 2 * (1 + reach A (reach A 2))

lemma jump_pos (A : ℕ) : 0 < jump A := by unfold jump; omega

/-- The physically measured gap is bounded by a multiple of n. This
prevents an arbitrarily large jump in the lengths, even when n/m is large. -/
lemma Segment.gap (S : Segment p q A H L d) (hq : 2 ≤ q) (hc : p.Coprime q)
    (F : Blocks d m n) (mn : m < n) (hn : H ≤ n) (room : jump A * n ≤ L) :
    ∃ k, k * m ≤ reach A (reach A 2) * n ∧ ∀ i, ∃ a < k, F.e (i + a) = 1 := by
  have l : reach A (reach A 2) * n ≤ L :=
    (Nat.mul_le_mul_right _ (by unfold jump; omega : reach A (reach A 2) ≤ jump A)).trans room
  obtain ⟨i, _, hi, li⟩ := S.hit hq hc F mn.le hn 0 2 (by have := F.start; omega)
    ((Nat.mul_le_mul_right _ (reach_ge _ _)).trans l)
  obtain ⟨j, lt, hj, lj⟩ := S.hit hq hc F mn.le hn (i + 1) _ li l
  exact ⟨j + 1,(cut_lower F mn.le _).trans lj, gap_of_two F hi hj lt⟩

/-- The k-th controlled switch gives separation of multiples whose sum
is at most k. Its size bound depends only on the requested separation
and on A, never on the varying integer state or initial height. -/
def cost (A R : ℕ) : ℕ → ℕ
  | 0 => jump A * (2 * (R + 2))
  | k + 1 => jump A * cost A R k

lemma Segment.scales (S : Segment p q A H L d) (hq : 2 ≤ q) (hc : p.Coprime q)
    {y : ℕ → ℝ} (ord : OrderedCode d y) (hp : 0 < H) (R k : ℕ)
    (room : cost A R k * H ≤ L) :
    ∃ m n, H ≤ m ∧ R < m ∧ m < n ∧ n ≤ 2 * m ∧ n ≤ cost A R k * H ∧
      Apart R k m n ∧ Nonempty (Blocks d m n) := by
  induction k with
  | zero =>
    obtain ⟨m, n, mn, large, small, ⟨F⟩⟩ := crossing ord ((R + 1) * H)
    have base : n ≤ 2 * (R + 2) * H := by
      rw [mul_assoc, show (R + 2) * H = (R + 1) * H + H by ring]
      omega
    have scale : jump A * n ≤ cost A R 0 * H := by
      rw [cost, mul_assoc]
      exact Nat.mul_le_mul_left _ base
    have hn : H ≤ n := by rw [add_mul, one_mul] at large; omega
    have rn := Nat.le_mul_of_pos_right (R + 1) hp
    obtain ⟨k, cap, gaps⟩ := S.gap hq hc F mn hn (scale.trans room)
    obtain ⟨a, b, na, ab, ba, bd, _, T⟩ := switch F mn (fun _ _ => True) (fun _ _ => True)
      trivial (by simp) (by simp) k gaps
    have size : b ≤ jump A * n := by
      unfold jump
      rw [mul_assoc, add_mul, one_mul]
      omega
    exact ⟨a, b, by omega, by omega, ab, ba, size.trans scale, fun i j pos ij => by omega, T⟩
  | succ k ih =>
    rw [cost, mul_assoc] at room
    obtain ⟨m, n, hm, rm, mn, _, bound, sep, ⟨F⟩⟩ :=
      ih ((Nat.le_mul_of_pos_left _ (jump_pos A)).trans room)
    have scale := Nat.mul_le_mul_left (jump A) bound
    obtain ⟨l, cap, gaps⟩ := S.gap hq hc F mn (by omega) (scale.trans room)
    obtain ⟨a, b, na, ab, ba, bd, se, T⟩ := switch F mn
      (fun x y => R < x ∧ Apart R k x y) (Apart R (k + 1)) ⟨rm, sep⟩
      (fun x y xy hxy => ⟨hxy.1, fun i j pos ij =>
        hxy.2.step hxy.1 (hxy.1.trans xy) i j pos (by omega)⟩)
      (fun x y xy hxy => hxy.2.swap.step (hxy.1.trans xy) hxy.1) l gaps
    have size : b ≤ jump A * n := by
      unfold jump
      rw [mul_assoc, add_mul, one_mul]
      omega
    rw [cost, mul_assoc]
    exact ⟨a, b, by omega, by omega, ab, ba, size.trans scale, se, T⟩

end

section

variable {p q A H L m n : ℕ} {d u : ℕ → ℤ}

/-- One finite record, viewed at a scale at least as large as its initial
bit bound. The fields make its changing origin and alphabet explicit. -/
structure Sample (p q A : ℕ) where
  /-- Initial height, horizon, and an extension of the record's labels. -/
  H : ℕ
  L : ℕ
  d : ℕ → ℤ
  /-- Data connecting the finite part of d to integer states. -/
  S : Segment p q A H L d
  /-- Lengths of the two block types and their occurrence data. -/
  m : ℕ
  n : ℕ
  F : Blocks d m n
  /-- These comparisons absorb the initial height into the local scale. -/
  hm : H ≤ m
  mn : m < n
  mx : n ≤ 2 * m

/-- Resolution R controls both separation of exponents and the number
of cuts that can be inspected before the record ends. -/
def Good (W : Sample p q A) (R : ℕ) : Prop :=
  R < W.m ∧ Apart R R W.m W.n ∧ (3 + 2 * R) * W.m ≤ W.L

lemma Good.mono {W : Sample p q A} {r R : ℕ} (h : Good W R) (le : r ≤ R) : Good W r := by
  refine ⟨le.trans_lt h.1,?_,(Nat.mul_le_mul_right W.m (by omega : 3 + 2 * r ≤ 3 + 2 * R)).trans h.2.2⟩
  intro a b pos ab
  have := h.2.1 a b pos (by omega)
  omega

lemma Good.cut {W : Sample p q A} {r i : ℕ} (h : Good W r) (le : i ≤ r) :
    W.F.f i ≤ W.L := (W.F.cut_bound W.mx i).trans (h.mono le).2.2

/-- Every prefix of u can be observed on arbitrarily well separated
finite samples. The sample is allowed to depend on both quantifiers. -/
def Seen (p q A : ℕ) (u : ℕ → ℤ) (k : ℕ) : Prop :=
  ∀ R : ℕ, ∃ W : Sample p q A, Good W R ∧ ∀ i < k, W.F.e i = u i

/-- One of the two possible extensions must keep recurring. Otherwise
the larger of the two cutoffs would already rule out the shorter prefix. -/
lemma Seen.extend {k : ℕ} (h : Seen p q A u k) :
    ∃ v, Seen p q A v (k + 1) ∧ ∀ i < k, v i = u i := by
  let w (a : ℤ) (i : ℕ) := if i = k then a else u i
  suffices ∃ a, Seen p q A (w a) (k + 1) by
    obtain ⟨a, ha⟩ := this
    exact ⟨w a, ha, fun i hi => by simp [w, hi.ne]⟩
  by_contra! none
  have fail (a : ℤ) : ∃ R : ℕ, ¬ ∃ W : Sample p q A,
      Good W R ∧ ∀ i < k + 1, W.F.e i = w a i := not_forall.mp (none a)
  obtain ⟨r, hr⟩ := fail 0
  obtain ⟨s, hs⟩ := fail 1
  obtain ⟨W, g, same⟩ := h (r + s)
  have next (a : ℤ) (ha : W.F.e k = a) : ∀ i < k + 1, W.F.e i = w a i := by
    intro i hi
    unfold w
    split
    · subst i
      exact ha
    · exact same i (by omega)
  rcases W.F.bits k with e | e
  · exact hr ⟨W, g.mono (by omega), next _ e⟩
  · exact hs ⟨W, g.mono (by omega), next _ e⟩

/-- A diagonal word shared one prefix at a time by the finite samples. -/
lemma limit (many : ∀ R, ∃ W : Sample p q A, Good W R) :
    ∃ u, ∀ k, Seen p q A u k := by
  have h0 : Seen p q A (fun _ => 0) 0 := by
    intro R
    obtain ⟨W, g⟩ := many R
    exact ⟨W, g, by simp⟩
  let T (k : ℕ) := {v : ℕ → ℤ // Seen p q A v k}
  let next (i : ℕ) (w : T i) : T (i + 1) :=
    ⟨w.property.extend.choose, w.property.extend.choose_spec.1⟩
  let seq : (i : ℕ) → T i := Nat.rec (motive := T) ⟨_, h0⟩ next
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
  obtain ⟨W, g, same⟩ := (seq k).property R
  exact ⟨W, g, fun i hi => (same i hi).trans (stable i k hi)⟩

/-- A finite agreement at well separated scales transfers all three
symbolic hypotheses of the auxiliary-polynomial argument. -/
lemma limit_properties (hq : 2 ≤ q) (hc : p.Coprime q) (seen : ∀ k, Seen p q A u k) :
    (∀ i, u i = 0 ∨ u i = 1) ∧ Balanced u ∧ Aperiodic u := by
  refine ⟨?_,?_,?_⟩
  · intro i
    obtain ⟨W, _, same⟩ := seen (i + 1) 0
    rw [← same i (by omega)]
    exact W.F.bits i
  · intro i j k
    obtain ⟨W, _, he⟩ := seen (i + j + k) 0
    rw [← count_congr (u := W.F.e) (v := u) (i := i) (k := k) (fun a ha => he a (by omega)),
      ← count_congr (u := W.F.e) (v := u) (i := j) (k := k) (fun a ha => he a (by omega))]
    rcases le_total (W.F.r i) (W.F.r j) with le | le <;>
      have := W.F.ord.balance k _ _ le <;> omega
  · intro i j lt
    -- This many labels force a match longer than the available bits.
    let k := A * (4 + 2 * j) + 2
    obtain ⟨W, g, he⟩ := seen (j + k) (j + k)
    refine ⟨k, fun same => ?_⟩
    have match' : Agree W.F.e i j k := by
      intro a ha
      rw [he _ (by omega), he _ (by omega), same a ha]
    obtain ⟨l, hl, copy⟩ := W.F.expand match'
    rw [min_eq_left W.mn.le, mul_comm] at hl
    have fj := W.F.cut_bound W.mx j
    have room : W.F.f j + k * W.m ≤ W.L := by
      apply le_trans _ g.2.2
      rw [show (3 + 2 * (j + k)) * W.m = (3 + 2 * j) * W.m + 2 * (k * W.m) by ring]
      omega
    have bad := W.S.bound hq hc (W.F.mono lt) room (fun a ha => copy _ (ha.trans_le hl))
    have hm := W.hm
    have mp := W.F.pos.1
    have upper : W.H + W.F.f j ≤ (4 + 2 * j) * W.m := by
      rw [show (4 + 2 * j) * W.m = W.m + (3 + 2 * j) * W.m by ring]
      omega
    have bound := Nat.mul_le_mul_left A upper
    rw [show k * W.m = A * ((4 + 2 * j) * W.m) + 2 * W.m by unfold k; ring] at bad
    omega

end

section

variable {p q A R : ℕ} {u : ℕ → ℤ}

/-- The transformed recurrence only needs to hold for R complete blocks. -/
def Runs (W : Sample p q A) (R : ℕ) (v : ℕ → ℤ) (U : ℤ) : Prop :=
  ∀ i < R, let l := if W.F.e i = 0 then W.m else W.n
           (p : ℤ) ^ l * (v i - U) = (q : ℤ) ^ l * v (i + 1)

/-- The two polynomial data are determined by two representative blocks.
A matching code supplies the integer error identity up to the next cut. -/
lemma Good.err_eq {W : Sample p q A} (g : Good W R) {i j : ℕ}
    (hi : i < R) (hj : j < R) (eq : W.F.e i = W.F.e j) :
    let l := if W.F.e i = 0 then W.m else W.n
    err p q l W.S.g W.F.f i = err p q l W.S.g W.F.f j := by
  let l := if W.F.e i = 0 then W.m else W.n
  have xi : W.F.f (i + 1) = W.F.f i + l := W.F.step i
  have xj : W.F.f (j + 1) = W.F.f j + l := by rw [W.F.step j, ← eq]
  have ci := g.cut (i := i + 1) hi
  have cj := g.cut (i := j + 1) hj
  have copy : Agree (digit p q W.S.g) (W.F.f i) (W.F.f j) l :=
    fun a ha => W.S.code _ _ (by omega) (by omega) (W.F.copy _ _ eq a ha)
  change err p q l _ _ _ = err p q l _ _ _
  unfold err
  rw [xi, xj]
  linarith [copy.cross_mul]

/-- The elimination used for the infinite orbit applies without change
at each cut inside the finite sample. -/
lemma Good.flow {W : Sample p q A} (g : Good W R)
    {r s : ℕ} (rr : r < R) (ss : s < R) (zr : W.F.e r = 0) (os : W.F.e s = 1) :
    let a := err p q W.m W.S.g W.F.f r
    let b := err p q W.n W.S.g W.F.f s
    Runs W R (fun i => state p q W.m W.n a b (W.S.g (W.F.f i)))
      (common p q W.m W.n a b) := by
  intro a b i hi
  dsimp only [state, common, determinant]
  rcases W.F.bits i with zi | oi
  · have eq := g.err_eq hi rr (zi.trans zr.symm)
    dsimp only [err] at eq
    rw [ite_eq_left zi] at eq ⊢
    change _ = a at eq
    linear_combination ((p : ℤ) ^ W.m * q ^ W.n - (q : ℤ) ^ W.m * p ^ W.n) * eq
  · have eq := g.err_eq hi ss (oi.trans os.symm)
    dsimp only [err] at eq
    have ne : W.F.e i ≠ 0 := by omega
    rw [ite_eq_right ne] at eq ⊢
    change _ = b at eq
    linear_combination ((p : ℤ) ^ W.m * q ^ W.n - (q : ℤ) ^ W.m * p ^ W.n) * eq

/-- Telescope just the first k cuts. The final term disappears at
precisions up to km, independently of the value of the last state. -/
lemma Runs.sum {W : Sample p q A} {v : ℕ → ℤ} {U : ℤ} (F : Runs W R v U)
    {N k : ℕ} (kr : k ≤ R) (le : N ≤ k * W.m) (z : ZMod (q ^ N))
    (unit : IsUnit (p : ZMod (q ^ N))) (ratio : p * z = q) (nil : z ^ N = 0) :
    (U : ZMod (q ^ N)) * (∑ i : Fin k, z ^ (elapsed W.F i)) = v 0 := by
  have partialSum (j : ℕ) (jr : j ≤ R) :
      (v 0 : ZMod (q ^ N)) = U * (∑ i : Fin j, z ^ (elapsed W.F i)) +
        z ^ (elapsed W.F j) * v j := by
    induction j with
    | zero => simp [elapsed]
    | succ j ih =>
      let l := if W.F.e j = 0 then W.m else W.n
      have step : (v j : ZMod (q ^ N)) - U = z ^ l * v (j + 1) := by
        apply (unit.pow l).mul_left_cancel
        rw [← mul_assoc, ← mul_pow, ratio]
        have eq := congrArg (Int.cast (R := ZMod (q ^ N))) (F j jr)
        simpa only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_natCast, l] using eq
      rw [Fin.sum_univ_castSucc, ih (by omega), elapsed_step, pow_add]
      change _ = U * ((∑ i : Fin j, z ^ (elapsed W.F i)) + z ^ (elapsed W.F j)) +
        z ^ (elapsed W.F j) * z ^ l * v (j + 1)
      linear_combination z ^ (elapsed W.F j) * step
  have eq := partialSum k kr
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (le.trans (elapsed_ge W.F W.mn.le k))
  rw [hl, pow_add, nil, zero_mul, zero_mul, add_zero] at eq
  exact eq.symm

/-- In the finite problem zero cannot be excluded by taking precision
to infinity. Instead R exceeds the fixed height exponent of the first
state, so vanishing modulo q^(Rm) already forces integer vanishing. -/
lemma Runs.nonzero {W : Sample p q A} {v : ℕ → ℤ} {U : ℤ} (F : Runs W R v U)
    (hq : 2 ≤ q) (hc : p.Coprime q) {B : ℕ} (br : B < R)
    (bound : Height W.m B (v 0)) (ne : v 0 ≠ v 1) : U ≠ 0 := by
  intro hz
  obtain ⟨z, unit, ratio, nil⟩ := ratio_mod hc (R * W.m)
  have eq := F.sum le_rfl le_rfl z unit ratio nil
  rw [hz, Int.cast_zero, zero_mul] at eq
  have small : |v 0| < (2 : ℤ) ^ (R * W.m) := lt_of_le_of_lt bound
    (pow_lt_pow_right₀ (by decide) (Nat.mul_lt_mul_of_pos_right br W.F.pos.1))
  have w0 := small_zero hq small eq.symm
  have rec' := F 0 (by omega)
  have qp : 0 < (q : ℤ) := by exact_mod_cast (by omega : 0 < q)
  dsimp only at rec'
  rw [w0, hz, sub_zero, mul_zero] at rec'
  exact ne (w0.trans ((mul_eq_zero.mp rec'.symm).resolve_left (pow_ne_zero _ qp.ne')).symm)

/-- A fixed bound on the representative indices supplies the same
height exponent for all samples, regardless of how many blocks follow. -/
lemma Good.heights {W : Sample p q A} (g : Good W R) (hp : q < p)
    {C J : ℕ} (ac : A ≤ C) (pb : (p : ℤ) ≤ 2 ^ C) (jr : J ≤ R) :
    let D := C * (4 + 2 * J)
    (∀ i ≤ J, Height W.m D (W.S.g (W.F.f i))) ∧
    (∀ l ≤ 2 * W.m, Height W.m D ((p : ℤ) ^ l) ∧ Height W.m D ((q : ℤ) ^ l)) := by
  intro D
  have le : C * 2 ≤ D := Nat.mul_le_mul_left _ (by omega)
  constructor
  · intro i ij
    apply (W.S.size _ (g.cut (ij.trans jr))).trans
    apply pow_le_pow_right₀ (by decide)
    unfold D
    rw [mul_assoc]
    apply Nat.mul_le_mul ac
    have hm := W.hm
    have bd := (W.F.cut_bound W.mx i).trans
      (Nat.mul_le_mul_right W.m (by omega : 3 + 2 * i ≤ 3 + 2 * J))
    rw [show (4 + 2 * J) * W.m = (3 + 2 * J) * W.m + W.m by ring]
    omega
  · intro l hl
    have ht (a : ℕ) (ha : (a : ℤ) ≤ 2 ^ C) : Height W.m D ((a : ℤ) ^ l) := by
      unfold Height
      rw [abs_pow, abs_of_nonneg (Int.natCast_nonneg _)]
      apply (pow_le_pow_left₀ (by positivity) ha l).trans
      rw [← pow_mul]
      apply pow_le_pow_right₀ (by decide)
      apply (Nat.mul_le_mul_left C hl).trans
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ le
    exact ⟨ht p pb, ht q ((show (q : ℤ) ≤ p by exact_mod_cast hp.le).trans pb)⟩

end

section
variable {p q A : ℕ} {u : ℕ → ℤ}

/-- A family of arbitrarily good samples produces the forbidden system
of approximations. In particular, the height exponent B depends only on
the first position of each letter in the limiting word, p, and A. -/
lemma sample_contradiction (hq : 2 ≤ q) (hp : q < p) (hc : p.Coprime q)
    (many : ∀ R, ∃ W : Sample p q A, Good W R) : False := by
  obtain ⟨u, seen⟩ := limit many
  obtain ⟨bits, bal, ap⟩ := limit_properties hq hc seen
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
  obtain ⟨c, pc⟩ := pow_unbounded_of_one_lt (p : ℤ) (by decide : (1 : ℤ) < 2)
  let C := c + A
  let J := r + s + 1
  let D := C * (4 + 2 * J)
  let B := 3 * D + 3
  have pb : (p : ℤ) ≤ 2 ^ C := pc.le.trans (pow_le_pow_right₀ (by decide) (by unfold C; omega))
  have cd : C ≤ D := Nat.le_mul_of_pos_right _ (by omega)
  apply no_approximation (B := B) hq hp hc
    (pb.trans (pow_le_pow_right₀ (by decide) (by unfold B; omega))) ap bal bits
  intro K R
  -- Request both representatives, enough resolution to rule out U = 0,
  -- the K cuts, and whatever separation is needed by the polynomial.
  let M := R + K + J + B + 1
  have jm : J ≤ M := by unfold M; omega
  have km : K ≤ M := by unfold M; omega
  have bm : B < M := by unfold M; omega
  have rm : r < M := by unfold J at jm; omega
  have sm : s < M := by unfold J at jm; omega
  obtain ⟨W, g, same⟩ := seen M M
  have er := (same r rm).trans hr
  have es := (same s sm).trans hs
  let a := err p q W.m W.S.g W.F.f r
  let b := err p q W.n W.S.g W.F.f s
  let v (i : ℕ) := state p q W.m W.n a b (W.S.g (W.F.f i))
  let U := common p q W.m W.n a b
  have f : Runs W M v U := g.flow rm sm er es
  have ne : v 0 ≠ v 1 := by
    intro he
    have eq : W.S.g (W.F.f 0) = W.S.g (W.F.f 1) :=
      mul_left_cancel₀ (det_ne hq hp W.mn) (sub_left_inj.mp he)
    exact W.S.distinct _ _ (W.F.mono (by decide : 0 < 1)) (g.cut (by omega)) eq
  obtain ⟨gi, powers⟩ := g.heights hp (by unfold C; omega) pb jm
  obtain ⟨P, Q⟩ := powers W.m (by omega)
  obtain ⟨S, T⟩ := powers W.n W.mx
  have mp := W.F.pos.1
  have ha : Height W.m (D + D + 1) a :=
    (P.mul (gi r (by unfold J; omega))).sub (Q.mul (gi (r + 1) (by unfold J; omega))) mp
  have hb : Height W.m (D + D + 1) b :=
    (S.mul (gi s (by unfold J; omega))).sub (T.mul (gi (s + 1) (by unfold J; omega))) mp
  have bounds := data_heights mp P Q S T ha hb (gi 0 (Nat.zero_le _))
  have un := f.nonzero hq hc bm bounds.2 ne
  have good := g.mono (by unfold M; omega : R ≤ M)
  refine ⟨W.m, W.n, U, v 0, good.1, W.mn, W.mx, good.2.1, un, bounds.1, bounds.2,?_⟩
  intro N le z unit ratio nil
  rw [← f.sum km le z unit ratio nil]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [elapsed_eq W.F bits i (fun j hj => same j (by omega))]

/-- The finite obstruction, stated for an array of errors coded by any
balanced word. Only equality of labels is used, so the actual values of
the two errors need not be consecutive, positive, or fixed in advance. -/
theorem balanced_obstruction (hq : 2 ≤ q) (hp : q < p) (hc : p.Coprime q) (A : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ H : ℕ, 0 < H → ∀ u : ℕ → ℤ,
      BalancedOn u (C * H) → IsEmpty (Segment p q A H (C * H) u) := by
  classical
  by_contra! fail
  apply sample_contradiction (A := A) hq hp hc
  intro R
  let C := (3 + 2 * R) * cost A R R + 1
  obtain ⟨H, hH, u, bal, ex⟩ := fail C (by unfold C; omega)
  obtain ⟨S⟩ : Nonempty (Segment p q A H (C * H) u) := by simpa using ex
  obtain ⟨d, y, ord, same⟩ := bal.extend
  let T : Segment p q A H (C * H) d :=
    ⟨S.g, S.distinct, S.size, fun i j hi hj he =>
      S.code i j hi hj ((same i hi).symm.trans (he.trans (same j hj)))⟩
  have room : (3 + 2 * R) * (cost A R R * H) ≤ C * H := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  obtain ⟨m, n, hm, rm, mn, mx, cap, sep, ⟨F⟩⟩ := T.scales hq hc ord hH R R
    ((Nat.le_mul_of_pos_left _ (by omega : 0 < 3 + 2 * R)).trans room)
  refine ⟨⟨H, C * H, d, T, m, n, F, hm, mn, mx⟩, rm, sep,?_⟩
  exact (Nat.mul_le_mul_left _ (mn.le.trans cap)).trans room

#print axioms balanced_obstruction
end

section

variable {p q A H L : ℕ} {u g : ℕ → ℤ}

/-- A concrete growth bound for a two-error recurrence, valid until the
end of the given prefix. The initial magnitude and both errors cost H
bits each. At a step, division by q cannot increase the numerator. -/
lemma recurrence_size (hq : 2 ≤ q) (pp : (p : ℤ) + 1 ≤ 2 ^ A) (ap : 1 ≤ A)
    (start : |g 0| ≤ (2 : ℤ) ^ H)
    (err : ∀ i < L, |digit p q g i| ≤ (2 : ℤ) ^ H) :
    ∀ i ≤ L, |g i| ≤ (2 : ℤ) ^ (A * (H + i)) := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [add_zero]
    exact start.trans (pow_le_pow_right₀ (by decide) (Nat.le_mul_of_pos_left H ap))
  | succ i ih =>
    intro le
    have prev := ih (by omega)
    have small : |digit p q g i| ≤ (2 : ℤ) ^ (A * (H + i)) :=
      (err i le).trans (pow_le_pow_right₀ (by decide)
        ((Nat.le_add_right H i).trans (Nat.le_mul_of_pos_left _ ap)))
    have step : (q : ℤ) * g (i + 1) = (p : ℤ) * g i + digit p q g i := by unfold digit; ring
    have q1 : 1 ≤ (q : ℤ) := by omega
    have tri := abs_add_le ((p : ℤ) * g i) (digit p q g i)
    rw [← step, abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg q),
      abs_of_nonneg (Int.natCast_nonneg p)] at tri
    rw [show A * (H + (i + 1)) = A + A * (H + i) by ring, pow_add]
    have lp := mul_le_mul_of_nonneg_left prev (Int.natCast_nonneg p)
    have lq := mul_le_mul_of_nonneg_right q1 (abs_nonneg (g (i + 1)))
    have lb := mul_le_mul_of_nonneg_right pp (by positivity : (0 : ℤ) ≤ 2 ^ (A * (H + i)))
    linarith

/-- Finite two-error theorem. Every balanced binary prefix of length CH
is forbidden when it determines the errors of distinct integer states
of initial size at most 2^H, and the same bound holds for both errors.
The coding f can vary freely with the prefix. -/
theorem two_error_bound (hq : 2 ≤ q) (hp : q < p) (hc : p.Coprime q) :
    ∃ C : ℕ, 0 < C ∧ ∀ H : ℕ, 0 < H → ∀ (g u : ℕ → ℤ) (f : ℤ → ℤ),
      |g 0| ≤ (2 : ℤ) ^ H → |f 0| ≤ (2 : ℤ) ^ H → |f 1| ≤ (2 : ℤ) ^ H →
      (∀ i j, i < j → j ≤ C * H → g i ≠ g j) →
      (∀ i < C * H, u i = 0 ∨ u i = 1) →
      (∀ i < C * H, digit p q g i = f (u i)) → ¬ BalancedOn u (C * H) := by
  obtain ⟨a, pa⟩ := pow_unbounded_of_one_lt ((p : ℤ) + 1) (by decide : (1 : ℤ) < 2)
  obtain ⟨C, cp, bound⟩ := balanced_obstruction hq hp hc (a + 1)
  refine ⟨C, cp, fun H hH g u f start z o distinct bits he bal => ?_⟩
  have small (i : ℕ) (hi : i < C * H) : |digit p q g i| ≤ (2 : ℤ) ^ H := by
    rw [he i hi]
    rcases bits i hi with e | e
    · rwa [e]
    · rwa [e]
  have pb := pa.le.trans (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (Nat.le_succ a))
  exact (bound H hH u bal).false ⟨g, distinct, recurrence_size hq pb (by omega) start small,
    fun i j hi hj e => by rw [he i hi, he j hj, e]⟩

/-- No injective integer orbit can have its errors coded by a balanced
binary sequence, even when the two errors are far apart. -/
theorem no_balanced_errors (hq : 2 ≤ q) (hp : q < p) (hc : p.Coprime q)
    (inj : Function.Injective g) (bits : ∀ i, u i = 0 ∨ u i = 1)
    (f : ℤ → ℤ) (code : ∀ i, digit p q g i = f (u i)) : ¬ Balanced u := by
  intro bal
  obtain ⟨C, _, bound⟩ := two_error_bound hq hp hc
  obtain ⟨h, sz⟩ := pow_unbounded_of_one_lt (|g 0| + |f 0| + |f 1|)
    (by decide : (1 : ℤ) < 2)
  have hi : |g 0| + |f 0| + |f 1| < (2 : ℤ) ^ (h + 1) :=
    sz.trans_le (pow_le_pow_right₀ (by decide) (Nat.le_succ h))
  have g0 := abs_nonneg (g 0)
  have f0 := abs_nonneg (f 0)
  have f1 := abs_nonneg (f 1)
  exact bound (h + 1) (Nat.succ_pos _) g u f (by linarith) (by linarith) (by linarith)
    (fun _ _ lt _ eq => lt.ne (inj eq)) (fun i _ => bits i) (fun i _ => code i)
    (fun i j k _ _ => bal i j k)

#print axioms two_error_bound
#print axioms no_balanced_errors

end

end CriticalArc.Uniform
