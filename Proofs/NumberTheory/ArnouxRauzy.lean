import Mathlib.Data.List.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Group.Basic

/-!
# Arnoux--Rauzy words and exact agreement of tail values

The argument in Research/ArnouxRauzy.md uses the product formula to show
that equal long blocks early in the word have equal algebraic tail values.
This file proves the combinatorial reduction. The hypothesis on the tail
values is explicit. No result on heights or transcendence is assumed here.
-/

namespace ArnouxRauzy

variable {A : Type*} [DecidableEq A]

/-- For a directive d, block d k b is the image of b under the first k
substitutions. The newest substitution acts on the right, so each symbol
other than d k gains the entire old block for d k as a left prefix. -/
def block (d : ℕ → A) : ℕ → A → List A
  | 0, b => [b]
  | k+1, b => if b = d k then block d k b else block d k (d k) ++ block d k b

/-- A marker will occur at every boundary with enough digits remaining.
Its length provides the common scale for both the arithmetic and the
combinatorial parts of the proof. -/
def marker (d : ℕ → A) : ℕ → List A
  | 0 => []
  | k+1 => block d k (d k) ++ marker d k

/-- The next marker length is the old length plus the selected block length. -/
private theorem marker_step (d : ℕ → A) (k : ℕ) :
    (marker d (k+1)).length = (block d k (d k)).length + (marker d k).length := by
  rw [marker, List.length_append]

/-- Each letter image is nonempty, and even the longest fits inside
the marker length plus one. No upper bound on directive gaps is used. -/
theorem block_bounds (d : ℕ → A) (k : ℕ) (b : A) :
    1 ≤ (block d k b).length ∧ (block d k b).length ≤ (marker d k).length + 1 := by
  induction k with
  | zero => simp [block, marker]
  | succ k ih =>
    rw [marker_step, block]
    split
    · omega
    · rw [List.length_append]
      omega

/-- The marker lengths grow at least by one at each level. -/
private theorem level_bound (d : ℕ → A) (k : ℕ) : k ≤ (marker d k).length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have pos := (block_bounds d k (d k)).1
    rw [marker_step]
    omega

/-- Distinct letters cannot both have very short images. If one is
selected its length is added to the other. If neither is selected,
both lengths increase by the same amount as the marker length. -/
private theorem pair_bound (d : ℕ → A) (k : ℕ) (a b : A) (h : a ≠ b) :
    (marker d k).length + 2 ≤ (block d k a).length + (block d k b).length := by
  induction k with
  | zero => simp [block, marker]
  | succ k ih =>
    simp only [marker_step, block]
    split <;> split
    · exact (h (by subst a; subst b; rfl)).elim
    all_goals
      simp only [List.length_append]
      omega

/-- At every switch of directive letters all images have lengths within
a factor four of the common scale. These levels suffice to present long
prefixes by boundedly many blocks at any fixed multiple of the scale. -/
theorem switch_bound (d : ℕ → A) (k : ℕ) (h : d k ≠ d (k+1)) (b : A) :
    (marker d (k+2)).length + 1 ≤ 4 * (block d (k+2) b).length := by
  have pair := pair_bound d k (d k) (d (k+1)) h
  have old := (block_bounds d k (d k)).2
  -- The newly selected block already contains both images at level k.
  have joined : (block d (k+1) (d (k+1))).length =
      (block d k (d k)).length + (block d k (d (k+1))).length := by
    rw [block, ite_eq_right (Ne.symm h), List.length_append]
  have lower : (block d (k+1) (d (k+1))).length ≤ (block d (k+2) b).length := by
    conv_rhs => rw [block]
    split
    · next same =>
      rw [same]
      exact Nat.le_refl _
    · rw [List.length_append]
      omega
  rw [marker_step, marker_step]
  omega

/-- Two distinct letters occurring arbitrarily late guarantee switch
levels beyond any cutoff. This supplies unbounded scales in the prefix
presentation theorem even for very long constant directive runs. -/
theorem switches (d : ℕ → A) (often : ∀ b N, ∃ k ≥ N, d k = b)
    {a b : A} (different : a ≠ b) (N : ℕ) : ∃ k ≥ N, d k ≠ d (k+1) := by
  by_contra none
  have same (k : ℕ) (hk : N ≤ k) : d k = d N := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have step : d k = d (k+1) := by
        by_contra bad
        exact none ⟨k, hk, bad⟩
      exact step.symm.trans ih
  obtain ⟨i, hi, ha⟩ := often a N
  obtain ⟨j, hj, hb⟩ := often b N
  exact different (ha.symm.trans ((same i hi).trans ((same j hj).symm.trans hb)))

/-- Pushing the marker through one letter block reverses the block.
This identity applies even when the word is far from the beginning of
the original substitution image. -/
theorem conjugacy (d : ℕ → A) (k : ℕ) (b : A) :
    block d k b ++ marker d k = marker d k ++ (block d k b).reverse := by
  induction k generalizing b with
  | zero => simp [block, marker]
  | succ k ih =>
    rw [block, marker]
    split
    · next same =>
      subst b
      rw [List.append_assoc, ih (d k)]
    · simp only [List.append_assoc, List.reverse_append]
      rw [ih (d k), ← List.append_assoc (block d k b), ih b, List.append_assoc]

/-- A deeper image is a list of complete blocks at any shallower level. -/
private theorem tiled (d : ℕ → A) (k m : ℕ) (h : k ≤ m) (b : A) :
    ∃ l : List A, l.flatMap (block d k) = block d m b := by
  induction m, h using Nat.le_induction generalizing b with
  | base => exact ⟨[b], by simp⟩
  | succ m _ ih =>
    obtain ⟨l, hl⟩ := ih b
    rw [block]
    split
    · exact ⟨l, hl⟩
    · obtain ⟨r, hr⟩ := ih (d m)
      exact ⟨r ++ l, by rw [List.flatMap_append, hr, hl]⟩

/-- Remove the fragment of one block cut by a start position i. The next
boundary is at most one marker length away. The suffix after that
boundary is still a concatenation of complete blocks. -/
private theorem align (d : ℕ → A) (k : ℕ) (l : List A) (i : ℕ) :
    ∃ j ≤ (marker d k).length, ∃ r : List A,
      (l.flatMap (block d k)).drop (i+j) = r.flatMap (block d k) := by
  induction l generalizing i with
  | nil => exact ⟨0, Nat.zero_le _, [], by simp⟩
  | cons b l ih =>
    by_cases start : i = 0
    · exact ⟨0, Nat.zero_le _, b :: l, by simp [start]⟩
    by_cases inside : i ≤ (block d k b).length
    · have bound := (block_bounds d k b).2
      refine ⟨(block d k b).length - i, by omega, l, ?_⟩
      rw [List.flatMap_cons, Nat.add_sub_of_le inside, List.drop_left]
    · obtain ⟨j, hj, r, hr⟩ := ih (i - (block d k b).length)
      refine ⟨j, hj, r, ?_⟩
      have parts : i+j = (block d k b).length + (i - (block d k b).length + j) := by omega
      rw [List.flatMap_cons, parts, ← List.drop_drop, List.drop_left, hr]

/-- A list of whole blocks followed by the marker starts with that marker.
If the list is long enough we can read the same marker without padding. -/
private theorem padded (d : ℕ → A) (k : ℕ) (l : List A) :
    ∃ v : List A, l.flatMap (block d k) ++ marker d k = marker d k ++ v := by
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons b l ih =>
    obtain ⟨v, hv⟩ := ih
    exact ⟨(block d k b).reverse ++ v, by
      rw [List.flatMap_cons, List.append_assoc, hv, ← List.append_assoc, conjugacy,
        List.append_assoc]⟩

/-- The length-n segment of the one-sided word w beginning at position i.
The recursive convention makes the order of digit evaluation explicit. -/
def segment (w : ℕ → A) (i : ℕ) : ℕ → List A
  | 0 => []
  | n+1 => w i :: segment w (i+1) n

omit [DecidableEq A] in
private theorem segment_length (w : ℕ → A) (i n : ℕ) :
    (segment w i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [segment, List.length_cons, ih]

omit [DecidableEq A] in
/-- Adjacent segments concatenate even when either one is empty. -/
private theorem segment_add (w : ℕ → A) (i n m : ℕ) :
    segment w i (n+m) = segment w i n ++ segment w (i+n) m := by
  induction n generalizing i with
  | zero => simp [segment]
  | succ n ih =>
    rw [Nat.succ_add, segment, segment, ih, List.cons_append]
    rw [show i+1+n = i+(n+1) by omega]

/-- A word belongs to the Arnoux--Rauzy shift if each initial segment
occurs inside a single iterated letter image. This entails the same
property for every factor since each is contained in a prefix. -/
def InShift (d w : ℕ → A) : Prop :=
  ∀ n : ℕ, ∃ (m : ℕ) (a : A) (u v : List A), block d m a = u ++ segment w 0 n ++ v

/-- Realize a sufficiently long prefix inside a single deeper image and
align once. The suffix of that prefix, with the remaining letters v
of the ambient image, is a concatenation of whole level-k blocks. -/
private theorem boundary {d w : ℕ → A} (hw : InShift d w) (k N : ℕ)
    (big : (marker d k).length+1 < N) :
    ∃ i ≤ (marker d k).length, ∃ r v : List A,
      segment w i (N-i) ++ v = r.flatMap (block d k) := by
  obtain ⟨m, a, u, v, eq⟩ := hw N
  -- No level below k has room for this many symbols.
  have km : k ≤ m := by
    by_cases high : k ≤ m
    · exact high
    have grows (j : ℕ) (hj : m ≤ j) : (marker d m).length ≤ (marker d j).length := by
      induction j, hj using Nat.le_induction with
      | base => exact Nat.le_refl _
      | succ j _ ih =>
        rw [marker_step]
        omega
    have weak := grows k (by omega)
    have bound := (block_bounds d m a).2
    rw [eq, List.length_append, List.length_append, segment_length] at bound
    omega
  obtain ⟨l, hl⟩ := tiled d k m km a
  obtain ⟨i, hi, r, hr⟩ := align d k l u.length
  refine ⟨i, hi, r, v, ?_⟩
  have splitSize := segment_add w 0 i (N-i)
  rw [Nat.add_sub_of_le (show i ≤ N by omega), Nat.zero_add] at splitSize
  rw [hl, eq, List.append_assoc, ← List.drop_drop, List.drop_left,
    splitSize, List.append_assoc, List.drop_left' (segment_length w 0 i)] at hr
  exact hr

/-- A marker appears within its own length of the origin, even for words
that start strictly inside a higher-level block. We realize a prefix in
one deeper image, align once, then read the marker by conjugacy. -/
theorem early_marker {d w : ℕ → A} (hw : InShift d w) (k : ℕ) :
    ∃ i ≤ (marker d k).length, segment w i (marker d k).length = marker d k := by
  let n := (marker d k).length
  obtain ⟨i, hi, r, v, hr⟩ := boundary hw k (2*n+2) (by omega)
  refine ⟨i, hi, ?_⟩
  -- Leave enough space to read the whole marker before the padding starts.
  have splitSize : 2*n+2-i = n+(2*n+2-i-n) := by omega
  rw [splitSize, segment_add] at hr
  obtain ⟨v', hv'⟩ := padded d k r
  rw [← hr, List.append_assoc, List.append_assoc] at hv'
  exact List.append_inj_left hv' (segment_length w i n)

/-- Adding the individual length inequalities from a switch gives a
two-sided estimate on any template word over the block alphabet. -/
private theorem template_length (d : ℕ → A) (k : ℕ) (h : d k ≠ d (k+1)) (r : List A) :
    let n := (marker d (k+2)).length + 1
    r.length * n ≤ 4 * (r.flatMap (block d (k+2))).length ∧
      (r.flatMap (block d (k+2))).length ≤ r.length * n := by
  dsimp only
  induction r with
  | nil => simp
  | cons b r ih =>
    have lower := switch_bound d k h b
    have upper := (block_bounds d (k+2) b).2
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

/-- At a switch, fix a single fragment R before prescribing B. For
every B up to the scale n, some prefix of length at least B*n consists
of R followed by exactly 4*B whole blocks. This checks the quantifier
order needed to express the prefix value by fixed coordinates. -/
theorem presentation {d w : ℕ → A} (hw : InShift d w) (k : ℕ)
    (h : d k ≠ d (k+1)) :
    let n := (marker d (k+2)).length + 1
    ∃ R : List A, R.length < n ∧ ∀ B ≤ n, ∃ l : List A,
      l.length = 4*B ∧
      B*n ≤ (R ++ l.flatMap (block d (k+2))).length ∧
      segment w 0 (R ++ l.flatMap (block d (k+2))).length =
        R ++ l.flatMap (block d (k+2)) := by
  let n := (marker d (k+2)).length + 1
  have pos : 0 < n := by omega
  -- The chosen ambient occurrence leaves at least 4*n whole blocks
  -- after the initial fragment, even if all of them have length n.
  let N := 4*n*n+n
  have big : n < N := Nat.lt_add_of_pos_left (Nat.mul_pos (Nat.mul_pos (by decide) pos) pos)
  obtain ⟨i, hi, r, v, hr⟩ := boundary hw (k+2) N big
  have enough : 4*n*n ≤ N-i := by omega
  have bound : N-i ≤ (r.flatMap (block d (k+2))).length := by
    rw [← hr, List.length_append, segment_length]
    omega
  have count : 4*n ≤ r.length :=
    Nat.le_of_mul_le_mul_right
      (Nat.le_trans enough (Nat.le_trans bound (template_length d k h r).2)) pos
  refine ⟨segment w 0 i, by rw [segment_length]; omega, fun B hB => ?_⟩
  -- Take a template of exactly 4*B letters from this one occurrence.
  let l := r.take (4*B)
  have length : l.length = 4*B := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  let z := l.flatMap (block d (k+2))
  obtain ⟨lo, up⟩ := template_length d k h l
  change l.length * n ≤ 4*z.length at lo
  change z.length ≤ l.length * n at up
  rw [length, Nat.mul_assoc] at lo
  rw [length] at up
  have fits : z.length ≤ N-i :=
    Nat.le_trans up (Nat.le_trans (Nat.mul_le_mul_right n (show 4*B ≤ 4*n by omega)) enough)
  refine ⟨l, length, ?_, ?_⟩
  · rw [List.length_append]
    change B*n ≤ _ + z.length
    omega
  · -- Cutting both concatenations to the same length gives exact words.
    have splitSize : N-i = z.length+(N-i-z.length) := by omega
    have tiles : r.flatMap (block d (k+2)) =
        z ++ (r.drop (4*B)).flatMap (block d (k+2)) := by
      unfold z l
      rw [← List.flatMap_append, List.take_append_drop]
    rw [splitSize, segment_add, List.append_assoc, tiles] at hr
    have trimmed : segment w i z.length = z :=
      List.append_inj_left hr (segment_length w i z.length)
    change segment w 0 (segment w 0 i ++ z).length = _
    rw [List.length_append, segment_length, segment_add, Nat.zero_add, trimmed]

/-- An occurrence of the next marker yields two copies of the current
one. Their starting positions differ by the selected block length. -/
private theorem two_markers {d w : ℕ → A} (k i : ℕ)
    (occ : segment w i (marker d (k+1)).length = marker d (k+1)) :
    segment w i (marker d k).length = marker d k ∧
    segment w i (block d k (d k)).length = block d k (d k) ∧
    segment w (i+(block d k (d k)).length) (marker d k).length = marker d k := by
  rw [marker] at occ
  have front := occ
  rw [conjugacy, List.length_append, segment_add] at front
  rw [List.length_append, segment_add] at occ
  exact ⟨List.append_inj_left front (segment_length _ _ _),
    List.append_inj_left occ (segment_length _ _ _),
    List.append_inj_right occ (segment_length _ _ _)⟩

section Tails

variable {K : Type*} [Field K]

/-- Prefixing a word to a tail value z. Each letter acts by the
affine map z ↦ f(a) + t z with the same nonzero multiplier. -/
def read (f : A → K) (t : K) : List A → K → K
  | [], z => z
  | a :: l, z => f a + t * read f t l z

omit [DecidableEq A] in
/-- Prefixing uv is the composition of prefixing v and prefixing u. -/
private theorem read_append (f : A → K) (t : K) (u v : List A) (z : K) :
    read f t (u ++ v) z = read f t u (read f t v z) := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append, read, read, ih]

omit [DecidableEq A] in
/-- The multiplier is nonzero, so a shared block map can be cancelled. -/
private theorem read_injective (f : A → K) {t : K} (ht : t ≠ 0) (u : List A) :
    Function.Injective (read f t u) := by
  induction u with
  | nil => exact fun _ _ h => h
  | cons a u ih =>
    intro x y h
    rw [read, read] at h
    exact ih (mul_left_cancel₀ ht (add_left_cancel h))

omit [DecidableEq A] in
/-- T stands for the actual tail sequence in the arithmetic application.
Only its single-step recurrence is needed to evaluate any finite word. -/
private theorem read_segment (w : ℕ → A) (f : A → K) (t : K) (T : ℕ → K)
    (step : ∀ i, T i = f (w i) + t * T (i+1)) (i n : ℕ) :
    T i = read f t (segment w i n) (T (i+n)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [segment, read, ← Nat.add_assoc, Nat.add_right_comm i n 1, ← ih (i+1)]
    exact step i

/-- Given exact equality of tail values for matching early blocks, the
successive selected blocks eventually fix the very same tail value c.
The equality assumption is the entire arithmetic input to this step. -/
theorem common_fixed {d w : ℕ → A} (hw : InShift d w)
    (f : A → K) (t : K) (T : ℕ → K) (step : ∀ i, T i = f (w i) + t * T (i+1))
    (N : ℕ) (agree : ∀ n ≥ N, ∀ i ≤ 4*n, ∀ j ≤ 4*n,
      segment w i n = segment w j n → T i = T j) :
    ∃ c : K, ∀ k ≥ N+2, read f t (block d k (d k)) c = c := by
  -- Choose just one early occurrence at each level. These choices need
  -- not be compatible since agree identifies any two early occurrences.
  choose pos small occ using early_marker hw
  have bridge (k : ℕ) (hk : N+2 ≤ k) :
      T (pos (k+1)) = T (pos k) ∧ read f t (block d k (d k)) (T (pos k)) = T (pos k) := by
    have hh := level_bound d k
    have sz := small (k+1)
    rw [marker_step] at sz
    have bound := (block_bounds d k (d k)).2
    have a := small k
    obtain ⟨front, mid, back⟩ := two_markers k _ (occ (k+1))
    have atStart := agree (marker d k).length (by omega) (pos (k+1)) (by omega)
      (pos k) (by omega) (front.trans (occ k).symm)
    have atEnd := agree (marker d k).length (by omega)
      (pos (k+1)+(block d k (d k)).length) (by omega) (pos k) (by omega)
      (back.trans (occ k).symm)
    have eq := read_segment w f t T step (pos (k+1)) (block d k (d k)).length
    rw [atStart, atEnd, mid] at eq
    exact ⟨atStart, eq.symm⟩
  -- Chaining adjacent levels gives one common value, even if a letter
  -- waits arbitrarily long before being selected in the directive.
  refine ⟨T (pos (N+2)), fun k hk => ?_⟩
  have same : T (pos k) = T (pos (N+2)) := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact (bridge k hk).1.trans ih
  rw [← same]
  exact (bridge k hk).2

/-- At a step whose selected image fixes c, every letter preserves
its fixed-point status across that step. This uses injectivity only
for the selected block, whose map is prefixed to all the other ones. -/
private theorem fixed_iff (d : ℕ → A) (f : A → K) {t : K} (ht : t ≠ 0)
    (c : K) (k : ℕ) (sel : read f t (block d k (d k)) c = c) (b : A) :
    read f t (block d (k+1) b) c = c ↔ read f t (block d k b) c = c := by
  rw [block]
  split
  · exact Iff.rfl
  · rw [read_append]
    exact ⟨fun h => read_injective f ht _ (h.trans sel.symm), fun h => by rw [h, sel]⟩

/-- Every letter is eventually selected. After that selection, propagate
its fixed point back to N. Then descend through the finitely many earlier
steps using the fact that each selected image is unchanged at that step. -/
theorem undo (d : ℕ → A) (often : ∀ b N, ∃ k ≥ N, d k = b)
    (f : A → K) {t : K} (ht : t ≠ 0) (c : K) (N : ℕ)
    (fixes : ∀ k ≥ N, read f t (block d k (d k)) c = c) :
    ∀ b : A, f b = c - t * c := by
  have allN (b : A) : read f t (block d N b) c = c := by
    obtain ⟨j, hj, sel⟩ := often b N
    have equiv : read f t (block d j b) c = c ↔ read f t (block d N b) c = c := by
      -- The equivalence applies at every later level, independently of
      -- the particular selection that will witness the fixed point.
      clear sel
      induction j, hj using Nat.le_induction with
      | base => exact Iff.rfl
      | succ j hj ih => exact (fixed_iff d f ht c j (fixes j hj) b).trans ih
    apply equiv.mp
    rw [← sel]
    exact fixes j hj
  -- This descent is independent of the eventual threshold and of the
  -- choice of occurrences made in the preceding theorem.
  have down (k : ℕ) (allK : ∀ b, read f t (block d k b) c = c) :
      ∀ b, read f t (block d 0 b) c = c := by
    induction k with
    | zero => exact allK
    | succ k ih =>
      have selected := allK (d k)
      rw [block, ite_eq_left rfl] at selected
      exact ih (fun b => (fixed_iff d f ht c k selected b).mp (allK b))
  intro b
  apply eq_sub_iff_add_eq.mpr
  exact down N allN b

/-- The main reduction for the arithmetic application. Whenever matching
blocks of all sufficiently large lengths beginning before four times
their length have equal tail values, the digit assignment is constant.
The assertion does not assume the tail sequence is injective or that
the coding is one-to-one. -/
theorem constant_of_agreement {d w : ℕ → A} (hw : InShift d w)
    (often : ∀ b N, ∃ k ≥ N, d k = b)
    (f : A → K) {t : K} (ht : t ≠ 0) (T : ℕ → K)
    (step : ∀ i, T i = f (w i) + t * T (i+1))
    (N : ℕ) (agree : ∀ n ≥ N, ∀ i ≤ 4*n, ∀ j ≤ 4*n,
      segment w i n = segment w j n → T i = T j) :
    ∀ a b : A, f a = f b := by
  obtain ⟨c, fixes⟩ := common_fixed hw f t T step N agree
  have same := undo d often f ht c (N+2) fixes
  exact fun a b => (same a).trans (same b).symm

end Tails

#print axioms block_bounds
#print axioms switch_bound
#print axioms switches
#print axioms conjugacy
#print axioms early_marker
#print axioms presentation
#print axioms common_fixed
#print axioms undo
#print axioms constant_of_agreement

end ArnouxRauzy
