import Proofs.NumberTheory.BlockMarks

/-!
# A fixed dictionary of arcs and short returns

The dictionary stores one arc per marked vertex and next letter,
plus one short return per marked vertex. The lengths of other short
returns need not be bounded multiples of a dictionary length. It is
enough to prove commutation of the corresponding finite words.
-/
noncomputable section
namespace Cobham
open scoped Classical
open ArnouxRauzy

variable {A : Type} {w : ℕ → A} {C n : ℕ}

/-- Use the same list convention as the tail recurrence. -/
abbrev sliceWord (w : ℕ → A) (i d : ℕ) := ArnouxRauzy.segment w i d

/-- Reading d letters gives a list of exactly that length. -/
theorem slice_size (w : ℕ → A) (i d : ℕ) : (sliceWord w i d).length = d := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => exact congrArg Nat.succ (ih (i+1))

/-- Split a segment at the prescribed offset, including both endpoints. -/
theorem slice_split (w : ℕ → A) (i d e : ℕ) :
    sliceWord w i (d+e) = sliceWord w i d ++ sliceWord w (i+d) e := by
  induction d generalizing i with
  | zero => simp [sliceWord, ArnouxRauzy.segment]
  | succ d ih =>
    rw [Nat.succ_add]
    change w i :: sliceWord w (i+1) (d+e) = w i :: (sliceWord w (i+1) d ++ _)
    rw [ih, show i+1+d=i+(d+1) by omega]

/-- The horizon n² works for every precision B ≤ n. The map code
needs to be injective only on the marks, whose number is bounded. -/
structure Marking (w : ℕ → A) (C n : ℕ) where
  k : ℕ
  wide : 2*n ≤ k
  count : complexity w k ≤ C*n
  M : Set (Fin k → A)
  start : factorAt w k 0 ∈ M
  stop : factorAt w k (n*n) ∈ M
  det : ∀ i j, factorAt w k i ∉ M → factorAt w k i = factorAt w k j →
    w (i+k) = w (j+k)
  code : (Fin k → A) → Fin (C+2)
  inj : Set.InjOn code M

/-- Obtain the marking at one good scale without any recurrence
hypothesis on the word. -/
theorem get_marking [Fintype A] (w : ℕ → A) (C n : ℕ) (pos : 0 < n)
    (few : complexity w (3*n) ≤ C*n) : Nonempty (Marking w C n) := by
  obtain ⟨k,hk,lt,sparse⟩ := spare_scale w C n pos few
  obtain ⟨M,size,h0,h1,det⟩ := mark_vertices w C k (n*n) sparse
  have h : M.encard ≤ (Set.univ : Set (Fin (C+2))).encard := by
    rw [← (Set.toFinite M).cast_ncard_eq, ← (Set.finite_univ).cast_ncard_eq,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact_mod_cast size
  obtain ⟨code,_,inj⟩ := (Set.toFinite M).exists_injOn_of_encard_le h
  exact ⟨⟨k,hk,(complexity_mono w lt.le).trans few,M,h0,h1,det,code,inj⟩⟩

/-- The extra option distinguishes one short return from the arcs
specified by the first letter after a marked k-factor. -/
abbrev BlockKey (C : ℕ) (A : Type) := Fin (C+2) × Option A

namespace Marking
variable (L : Marking w C n)

/-- Vertex, membership and label of the occurrence starting at i. -/
abbrev vertex (i : ℕ) := factorAt w L.k i
abbrev marked (i : ℕ) := L.vertex i ∈ L.M
abbrev label (i : ℕ) := L.code (L.vertex i)

/-- All positions strictly before d from i are deterministic. -/
def Clear (i d : ℕ) := ∀ h < d, ¬ L.marked (i+h)

/-- Until the next mark, equality at two positions forces equality
even at the first marked endpoint. Only one path needs to be clear. -/
theorem propagate {i j d : ℕ} (same : L.vertex i = L.vertex j) (free : L.Clear i d) :
    L.vertex (i+d) = L.vertex (j+d) := by
  induction d with
  | zero => exact same
  | succ d ih =>
    have e := ih (fun h hh => free h (by omega))
    exact slide_factor e (L.det _ _ (free d (by omega)) e)

/-- An arc takes its first step at a mark and then runs through
unmarked vertices up to the next mark. We record length minus one. -/
def Arc (i d : ℕ) := L.marked i ∧ L.Clear (i+1) d ∧ L.marked (i+1+d)

/-- Find the first later mark. The prescribed horizon ensures existence. -/
theorem next {i : ℕ} (hi : L.marked i) (early : i < n*n) :
    ∃ d, L.Arc i d ∧ i+1+d ≤ n*n := by
  have ex : ∃ d, L.marked (i+1+d) :=
    ⟨n*n-(i+1), by rw [Nat.add_sub_of_le early]; exact L.stop⟩
  exact ⟨Nat.find ex, ⟨hi,fun _ h => Nat.find_min ex h, Nat.find_spec ex⟩,
    by have := Nat.find_min' ex (m := n*n-(i+1))
         (by rw [Nat.add_sub_of_le early]; exact L.stop)
       omega⟩

/-- Two interior positions cannot agree. Their common continuation
would lead to an earlier occurrence of the endpoint mark. -/
theorem arc_size [Fintype A] {i d : ℕ} (arc : L.Arc i d) : d ≤ C*n := by
  have no (a b : ℕ) (lt : a < b) (hb : b < d)
      (e : L.vertex (i+1+a) = L.vertex (i+1+b)) : False := by
    have step := L.propagate (d := d-b) e (by
      intro h hh
      rw [Nat.add_assoc]
      exact arc.2.1 (a+h) (by omega))
    rw [Nat.add_assoc, Nat.add_assoc (i+1) b, Nat.add_sub_of_le hb.le] at step
    exact arc.2.1 _ (show a+(d-b)<d by omega) (by rw [marked,step]; exact arc.2.2)
  apply le_trans _ L.count
  refine Set.le_ncard_of_inj_on_range (fun j => L.vertex (i+1+j))
    (fun j _ => Set.mem_range_self _) ?_
  intro a ha b hb e
  exact le_antisymm (le_of_not_gt fun lt => no b a lt ha e.symm)
    (le_of_not_gt fun lt => no a b lt hb e)

/-- Equal starting vertices and the same outgoing edge have the same
first positive hitting time of the marked set. -/
theorem arc_word {i j d e : ℕ} (pos : 0 < L.k) (a : L.Arc i d) (b : L.Arc j e)
    (eq : L.vertex i = L.vertex j) (last : w (i+L.k) = w (j+L.k)) :
    sliceWord w i (d+1) = sliceWord w j (e+1) := by
  have slide := slide_factor eq last
  have bound {p q u v : ℕ} (c : L.Arc p u) (h : L.Arc q v)
      (s : L.vertex (p+1) = L.vertex (q+1)) : v ≤ u := by
    by_contra! lt
    have endEq := L.propagate s c.2.1
    exact h.2.1 u lt (by rw [marked,← endEq]; exact c.2.2)
  have len := le_antisymm (bound b a slide.symm) (bound a b slide)
  subst e
  apply segment_of_factor
  apply factor_eq_iff.mpr
  intro h hh
  cases h with
  | zero => exact factor_eq_iff.mp eq 0 pos
  | succ h =>
    have h' := L.propagate (d := h) slide (fun r hr => a.2.1 _ (by omega : r < d))
    simpa [Nat.add_assoc, Nat.add_comm 1] using factor_eq_iff.mp h' 0 pos


/-- Compare initial segments shorter than the common vertex. -/
theorem truncate {i j d : ℕ} (eq : L.vertex i = L.vertex j) (hd : d ≤ L.k) :
    sliceWord w i d = sliceWord w j d :=
  segment_of_factor (factor_eq_iff.mpr fun r hr => factor_eq_iff.mp eq r (hr.trans_le hd))

/-- Two returns, each at most n, have commuting words. Reading first
d then e or first e then d stays within the same initial k-factor. -/
theorem returns_commute {i j d e : ℕ} (eq : L.vertex i = L.vertex j)
    (hd : d ≤ n) (he : e ≤ n) (a : L.vertex (i+d) = L.vertex i)
    (b : L.vertex (j+e) = L.vertex j) :
    sliceWord w i d ++ sliceWord w j e = sliceWord w j e ++ sliceWord w i d := by
  have := L.wide
  calc
    _ = sliceWord w i (d+e) := by
      rw [slice_split, L.truncate (a.trans eq) (by omega : e ≤ L.k)]
    _ = sliceWord w j (e+d) := by rw [add_comm d, L.truncate eq (by omega : e+d ≤ L.k)]
    _ = _ := by rw [slice_split, L.truncate (b.trans eq.symm) (by omega : d ≤ L.k)]

/-- A key records the marked starting vertex and either a short return
or an outgoing edge. The latter determines the entire arc. -/
def Candidate (key : BlockKey C A) (i d : ℕ) : Prop :=
  L.marked i ∧ L.label i = key.1 ∧
    match key.2 with
    | none => 0 < d ∧ d ≤ n ∧ L.vertex (i+d) = L.vertex i
    | some a => w (i+L.k) = a ∧ ∃ e, d = e+1 ∧ L.Arc i e

/-- Select a single dictionary for all precisions. A one-letter word
fills unused slots, keeping every denominator nonzero. -/
theorem dictionary [Fintype A] (pos : 0 < n) :
    ∃ U : BlockKey C A → List A, (∀ q, 0 < (U q).length ∧ (U q).length ≤ (C+1)*n) ∧
      ∀ q i d, L.Candidate q i d →
        sliceWord w i d ++ U q = U q ++ sliceWord w i d := by
  have pk : 0 < L.k := by have := L.wide; omega
  have one (q : BlockKey C A) : ∃ V : List A, (0 < V.length ∧ V.length ≤ (C+1)*n) ∧
      ∀ i d, L.Candidate q i d → sliceWord w i d ++ V = V ++ sliceWord w i d := by
    by_cases used : ∃ j e, L.Candidate q j e
    · obtain ⟨j,e,h⟩ := used
      refine ⟨sliceWord w j e, ?_, ?_⟩
      · rw [slice_size, Nat.add_mul, one_mul]
        rcases q with ⟨l,_|a⟩
        · exact ⟨h.2.2.1, h.2.2.2.1.trans (by omega)⟩
        · obtain ⟨d,rfl,arc⟩ := h.2.2.2
          have := L.arc_size arc
          omega
      · intro i d g
        have eq : L.vertex i = L.vertex j := L.inj g.1 h.1 (g.2.1.trans h.2.1.symm)
        rcases q with ⟨l,_|a⟩
        · exact L.returns_commute eq g.2.2.2.1 h.2.2.2.1 g.2.2.2.2 h.2.2.2.2
        · obtain ⟨r,rfl,ar⟩ := g.2.2.2
          obtain ⟨s,rfl,bs⟩ := h.2.2.2
          rw [L.arc_word pk ar bs eq (g.2.2.1.trans h.2.2.1.symm)]
    · exact ⟨[w 0], ⟨by simp, by simp only [List.length_singleton, Nat.add_mul, one_mul]; omega⟩,
        fun i d h => (used ⟨i,d,h⟩).elim⟩
  choose U size ok using one
  exact ⟨U,size,ok⟩

#print axioms propagate
#print axioms next
#print axioms arc_size
#print axioms arc_word
#print axioms truncate
#print axioms returns_commute
#print axioms dictionary
end Marking
#print axioms slice_size
#print axioms slice_split
#print axioms get_marking
end Cobham
