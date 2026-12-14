import Proofs.NumberTheory.ArnouxPlaces
import Mathlib.Data.Set.Card

/-!
# Counting states instead of elapsed time

The recurrence may stay inside a small set for an arbitrarily long
time. Bound each archimedean modulus by a constant times the number of
different values visited. At the first visit to state number p(n)+1,
two distinct states have representatives with equal n-letter blocks.
The product formula then gives an exponential lower bound on p(n).
-/

noncomputable section
namespace Cobham
open NumberField Filter ArnouxRauzy
open scoped Classical

variable {A K : Type}

/-- The length-n factor starting at i, including the unique empty
factor for n = 0. The finite index type makes counting independent of
any choice of ordering of the letters. -/
def factorAt (w : ℕ → A) (n i : ℕ) (r : Fin n) := w (i + r.val)

/-- Count factors over the entire one-sided word. Only finite alphabets
are used below, so the image is finite for each length. -/
def complexity (w : ℕ → A) (n : ℕ) := (Set.range (factorAt w n)).ncard

/-- Convert equality of indexed blocks into the list convention used
in the number-field product estimate. -/
theorem segment_of_factor {w : ℕ → A} {n i j : ℕ}
    (h : factorAt w n i = factorAt w n j) : segment w i n = segment w j n := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    rw [ArnouxRauzy.segment, ArnouxRauzy.segment, List.cons_eq_cons]
    refine ⟨by simpa [factorAt] using congrFun h 0, ih ?_⟩
    funext r
    simpa [factorAt, Nat.add_assoc, Nat.add_comm 1] using congrFun h r.succ

/-- The values visited strictly before time k. Keep k separate from
the cardinality of this set, since the waiting times are unrestricted. -/
def visited (T : ℕ → K) (k : ℕ) := (Finset.range k).image T

/-- If the range is infinite, every finite count occurs exactly as the
size of some initial set of values. Pick the first new state after
reaching the preceding count. -/
theorem visit_count {T : ℕ → K} (inf : (Set.range T).Infinite) (m : ℕ) :
    ∃ k, (visited T k).card = m := by
  induction m with
  | zero => exact ⟨0, by simp [visited]⟩
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih
    have fresh : ∃ i, T i ∉ visited T k := by
      by_contra! bad
      exact inf ((visited T k).finite_toSet.subset (Set.range_subset_iff.mpr bad))
    let i := Nat.find fresh
    have new : T i ∉ visited T k := Nat.find_spec fresh
    have late : k ≤ i := le_of_not_gt fun h =>
      new (Finset.mem_image_of_mem _ (Finset.mem_range.mpr h))
    have same : visited T i = visited T k := by
      apply Finset.Subset.antisymm
      · intro x hx
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
        exact not_not.mp (Nat.find_min fresh (Finset.mem_range.mp hj))
      · exact Finset.image_mono T (Finset.range_mono late)
    refine ⟨i+1, ?_⟩
    rw [visited, Finset.range_add_one, Finset.image_insert, ← visited, same,
      Finset.card_insert_of_notMem new, hk]

/-- The maximum can increase only when a previously unseen value is
inserted. This is the loop deletion argument without choosing a path. -/
theorem growth_by_visits (T : ℕ → K) (g : K → ℝ) {C : ℝ} (start : g (T 0) ≤ C)
    (grow : ∀ i, g (T (i+1)) ≤ g (T i) + C) (pos : 0 ≤ C) (k : ℕ) :
    ∀ x ∈ visited T k, g x ≤ C * (visited T k).card := by
  induction k with
  | zero => simp [visited]
  | succ k ih =>
    have next : visited T (k+1) = insert (T k) (visited T k) := by
      rw [visited, Finset.range_add_one, Finset.image_insert]; rfl
    rw [next]
    by_cases old : T k ∈ visited T k
    · rw [Finset.insert_eq_of_mem old]
      exact ih
    rw [Finset.card_insert_of_notMem old, Nat.cast_succ, mul_add, mul_one]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | earlier
    · cases k with
      | zero => simpa [visited] using start
      | succ i =>
        have mem : T i ∈ visited T (i+1) :=
          Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self i))
        exact (grow i).trans (add_le_add_left (ih _ mem) _)
    · exact (ih _ earlier).trans (le_add_of_nonneg_right pos)

variable [Fintype A]

/-- Choose one actual index per state before k. More states than
factors force a collision between distinct values, even if the same
state could be followed by many different letters. -/
theorem state_collision (w : ℕ → A) (T : ℕ → K) (n k : ℕ)
    (many : complexity w n < (visited T k).card) :
    ∃ i < k, ∃ j < k, T i ≠ T j ∧ segment w i n = segment w j n := by
  let V := visited T k
  have occ (x : V) : ∃ i < k, T i = x.val := by
    simpa [visited, V] using x.property
  choose index early eq using occ
  let P := Set.range (factorAt w n)
  have more : P.ncard < (Set.univ : Set ↥V).ncard := by
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card, V, P, complexity] using many
  obtain ⟨x,_,y,_,ne,h⟩ := Set.exists_ne_map_eq_of_ncard_lt_of_maps_to more
    (f := fun x => factorAt w n (index x)) (fun _ _ => Set.mem_range_self _)
  exact ⟨_, early x, _, early y, fun e => ne (Subtype.ext ((eq x).symm.trans
    (e.trans (eq y)))), segment_of_factor h⟩

variable [Field K] [NumberField K] {w : ℕ → A} {f : A → K} {β : K} {T : ℕ → K}

/-- Choose one bound for all archimedean places. At expanding places
use the assumed uniform bound directly. At every other place a new
state costs at most one digit norm. -/
theorem arch_by_visits (step : ∀ i, T (i+1) = β * (T i - f (w i)))
    (arch : ∀ u : InfinitePlace K, 1 < u β → ∃ C : ℝ, ∀ i, u (T i) ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : InfinitePlace K, ∀ k i : ℕ, i < k →
      u (T i) ≤ C * (visited T k).card := by
  have localBound (u : InfinitePlace K) : ∃ C : ℝ, ∀ k i : ℕ, i < k →
      u (T i) ≤ C * (visited T k).card := by
    by_cases exp : 1 < u β
    · obtain ⟨C,hC⟩ := arch u exp
      refine ⟨C, fun k i hi => (hC i).trans (le_mul_of_one_le_right
        ((apply_nonneg u _).trans (hC i)) ?_)⟩
      have mem : T i ∈ visited T k := Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
      exact_mod_cast Finset.card_pos.mpr (show (visited T k).Nonempty from ⟨_,mem⟩)
    obtain ⟨M, hM⟩ := Finite.bddAbove_range fun a => u (f a)
    let C := max (u (T 0)) M
    have start : u (T 0) ≤ C := le_max_left _ _
    have grow (i) : u (T (i+1)) ≤ u (T i) + C := by
      rw [step, map_mul]
      exact (mul_le_of_le_one_left (apply_nonneg _ _) (le_of_not_gt exp)).trans
        ((map_sub_le_add u.val _ _).trans
          (add_le_add le_rfl ((hM (Set.mem_range_self _)).trans (le_max_right _ _))))
    exact ⟨C, fun k i hi => growth_by_visits T u start grow ((apply_nonneg _ _).trans start)
      k _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))⟩
  choose c hc using localBound
  obtain ⟨C, upper⟩ := Finite.bddAbove_range c
  exact ⟨max 0 C, le_max_left _ _, fun u k i hi => (hc u k i hi).trans
    (mul_le_mul_of_nonneg_right ((upper (Set.mem_range_self u)).trans (le_max_right _ _))
      (Nat.cast_nonneg _))⟩

/-- If the tails are infinite, a fixed positive exponential is bounded
by a constant times a fixed power of p(n)+1 for *every* n. The degree
uses all embeddings, including both members of each complex pair. -/
theorem exponential_of_infinite_tails
    (step : ∀ i, T (i+1) = β * (T i - f (w i)))
    (v : InfinitePlace K) (big : 1 < v β)
    (arch : ∀ u : InfinitePlace K, 1 < u β → ∃ C : ℝ, ∀ i, u (T i) ≤ C)
    (finite : ∀ u : FinitePlace K, 1 < u β → ∃ C : ℝ, ∀ i, u (T i) ≤ C)
    (inf : (Set.range T).Infinite) :
    ∃ D : ℝ, ∀ n : ℕ, v β ^ n ≤ D * ((complexity w n : ℝ) + 1) ^ Module.finrank ℚ K := by
  obtain ⟨D, localProd⟩ := finite_product step finite
  obtain ⟨C, cn, bounds⟩ := arch_by_visits step arch
  obtain ⟨M, hm⟩ := arch v big
  let R := max C M
  have rn : 0 ≤ R := cn.trans (le_max_left _ _)
  refine ⟨(2*R)^Module.finrank ℚ K * D, fun n => ?_⟩
  obtain ⟨k, hk⟩ := visit_count inf (complexity w n + 1)
  obtain ⟨i, hi, j, hj, ne, same⟩ := state_collision w T n k (by omega)
  let m := (complexity w n : ℝ) + 1
  have mp : 1 ≤ m := by unfold m; simp
  have size (u : InfinitePlace K) (a : ℕ) (ha : a < k) : u (T a) ≤ R*m := by
    have h := bounds u k a ha
    rw [hk, Nat.cast_succ] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans mp))
  have diff (u : InfinitePlace K) : u (T i - T j) ≤ 2*R*m := by
    refine (map_sub_le_add u.val _ _).trans ?_
    rw [mul_assoc, two_mul]
    exact add_le_add (size u i hi) (size u j hj)
  have last : v (T (i+n) - T (j+n)) ≤ 2*R*m := by
    have atV (a) : v (T a) ≤ R*m :=
      (hm a).trans ((le_max_right _ _).trans (le_mul_of_one_le_right rn mp))
    refine (map_sub_le_add v.val _ _).trans ?_
    rw [mul_assoc, two_mul]
    exact add_le_add (atV (i+n)) (atV (j+n))
  -- There are no bounds on i and j themselves. The ending pair needs
  -- only the single expanding place v, which is bounded globally.
  have prod := matched_product step v big same diff last
  have nz := sub_ne_zero.mpr ne
  have all := mul_le_mul prod (localProd i j nz)
    (finprod_nonneg fun u => apply_nonneg _ _) (by unfold m; positivity)
  rw [mul_assoc, NumberField.prod_abs_eq_one nz, mul_one, mul_pow (2*R),
    mul_right_comm] at all
  exact all

/-- Any polynomial bound along unbounded common lengths suffices
after the local estimates have been proved. This includes the product
of the individual linear complexities in a finite family. -/
theorem finite_tails_of_places
    (step : ∀ i, T (i+1) = β * (T i - f (w i)))
    (v : InfinitePlace K) (big : 1 < v β)
    (arch : ∀ u : InfinitePlace K, 1 < u β → ∃ C : ℝ, ∀ i, u (T i) ≤ C)
    (finite : ∀ u : FinitePlace K, 1 < u β → ∃ C : ℝ, ∀ i, u (T i) ≤ C)
    (C r : ℕ) (few : ∀ L : ℕ, ∃ n ≥ L, complexity w n ≤ C * n ^ r) :
    (Set.range T).Finite := by
  by_contra inf
  obtain ⟨D, lower⟩ := exponential_of_infinite_tails step v big arch finite inf
  let d := Module.finrank ℚ K
  have tends := (tendsto_pow_const_div_const_pow_of_one_lt (r*d) big).const_mul
    (|D| * ((C : ℝ) + 1) ^ d)
  rw [mul_zero] at tends
  obtain ⟨L, hL⟩ := eventually_atTop.mp (tends.eventually_lt_const zero_lt_one)
  obtain ⟨n, hn, bound⟩ := few (L+1)
  have pos : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have p : (complexity w n : ℝ) + 1 ≤ (C + 1 : ℝ) * (n : ℝ) ^ r := by
    rw [add_mul, one_mul]
    exact add_le_add (by exact_mod_cast bound) (one_le_pow₀ pos)
  have small := hL n (by omega)
  rw [← mul_div_assoc, div_lt_one (pow_pos (zero_lt_one.trans big) n)] at small
  apply small.not_ge
  rw [mul_assoc, pow_mul, ← mul_pow]
  exact (lower n).trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity) p d)
    (by positivity) (abs_nonneg _))

#print axioms segment_of_factor
#print axioms visit_count
#print axioms growth_by_visits
#print axioms state_collision
#print axioms arch_by_visits
#print axioms exponential_of_infinite_tails
#print axioms finite_tails_of_places

end Cobham
