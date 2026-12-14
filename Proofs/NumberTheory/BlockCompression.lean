import Proofs.NumberTheory.BlockArcs

/-!
# Compression at a single length

Each time a window and marked label are processed, jump to their
last occurrence before the goal and take one arc. That pair will
never be processed again. The route length counts two steps per
pair, allowing empty jumps to keep the length uniform.
-/
noncomputable section
namespace Cobham
open scoped Classical
variable {A I : Type} {w : ℕ → A} {C n : ℕ}

/-- A route cuts [i,m) into exactly r segments. Every segment commutes
with one dictionary word. Empty segments are permitted for padding. -/
def Route (w : ℕ → A) (U : I → List A) (i m : ℕ) : ℕ → Prop
  | 0 => i = m
  | r+1 => ∃ j, i ≤ j ∧ j ≤ m ∧ (∃ q, sliceWord w i (j-i) ++ U q =
      U q ++ sliceWord w i (j-i)) ∧ Route w U j m r

/-- Once the stopping point is reached all remaining cuts can stay
at that same position. -/
theorem idle_route (w : ℕ → A) (U : I → List A) (q : I) (i r : ℕ) :
    Route w U i i r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    exact ⟨i,le_rfl,le_rfl,⟨q,by simp [sliceWord,ArnouxRauzy.segment]⟩,ih⟩

namespace Marking
variable (L : Marking w C n)

/-- The quotient indexes a window of n consecutive positions.
Equality of slots for marked positions implies equal vertices. -/
def slot (i : ℕ) := (i/n,L.label i)

/-- Take the last occurrence of the current slot before the goal.
The short jump may have length zero. -/
theorem jump (pos : 0 < n) {i m : ℕ} (here : L.marked i) (early : i < m) :
    ∃ j, i ≤ j ∧ j < m ∧ L.marked j ∧ j-i ≤ n ∧ L.vertex j = L.vertex i ∧
      ∀ a, j < a → a < m → L.marked a → L.slot a ≠ L.slot i := by
  let T := (Finset.range m).filter fun a => L.marked a ∧ L.slot a = L.slot i
  have mem : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr early,here,rfl⟩
  have ne : T.Nonempty := ⟨i,mem⟩
  let j := T.max' ne
  obtain ⟨lt,hj,same⟩ := Finset.mem_filter.mp (T.max'_mem ne)
  have eq : j/n = i/n := congrArg Prod.fst same
  have short : j-i ≤ n := by
    have before : j < (i/n+1)*n := by
      rw [← eq, ← Nat.div_lt_iff_lt_mul pos]
      omega
    rw [Nat.add_mul,one_mul] at before
    have := Nat.div_mul_le_self i n
    omega
  refine ⟨j,Finset.le_max' T i mem,Finset.mem_range.mp lt,hj,short,
    L.inj hj here (congrArg Prod.snd same),?_⟩
  exact fun a ha hm mark e => ha.not_ge (Finset.le_max' T a
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm,mark,e⟩))

/-- Induct on the number of available slots. Only the last arc can
overshoot the target. All earlier positions are bounded by the goal. -/
theorem trace [Fintype A] (pos : 0 < n) {U : BlockKey C A → List A}
    (dict : ∀ q i d, L.Candidate q i d →
      sliceWord w i d ++ U q = U q ++ sliceWord w i d)
    (goal : ℕ) (bound : goal ≤ n*n) (r : ℕ) (S : Finset (ℕ × Fin (C+2)))
    (budget : S.card ≤ r) (i : ℕ) (start : L.marked i) (near : i ≤ goal+(C+1)*n)
    (avail : ∀ a, i ≤ a → a < goal → L.marked a → L.slot a ∈ S) :
    ∃ m, goal ≤ m ∧ m ≤ goal+(C+1)*n ∧ i ≤ m ∧ Route w U i m (2*r) := by
  induction r generalizing S i with
  | zero =>
    have done : goal ≤ i := le_of_not_gt fun h =>
      (Finset.card_pos.mpr ⟨_,avail i le_rfl h start⟩).not_ge budget
    exact ⟨i,done,near,le_rfl,rfl⟩
  | succ r ih =>
    by_cases hit : goal ≤ i
    · exact ⟨i,hit,near,le_rfl,idle_route w U (L.label i,none) i _⟩
    have lt := lt_of_not_ge hit
    obtain ⟨j,ij,jg,mj,short,eq,last⟩ := L.jump pos start lt
    obtain ⟨d,arc,_⟩ := L.next mj (jg.trans_le bound)
    let a := j+1+d
    have size : a ≤ goal+(C+1)*n := by
      have := L.arc_size arc
      rw [Nat.add_mul,one_mul]
      unfold a
      omega
    have fresh : ∀ b, a ≤ b → b < goal → L.marked b → L.slot b ∈ S.erase (L.slot i) := by
      intro b hb bg mb
      have jb : j < b := lt_of_lt_of_le (by unfold a; omega) hb
      exact Finset.mem_erase.mpr ⟨last b jb bg mb,avail b (ij.trans jb.le) bg mb⟩
    have cost : (S.erase (L.slot i)).card ≤ r := by
      rw [Finset.card_erase_of_mem (avail i le_rfl lt start)]
      omega
    obtain ⟨m,lo,hi,am,tail⟩ := ih _ cost a arc.2.2 size fresh
    have ja : j ≤ a := by unfold a; omega
    refine ⟨m,lo,hi,ij.trans (ja.trans am),?_⟩
    rw [Nat.mul_succ]
    refine ⟨j,ij,ja.trans am,⟨(L.label i,none),?_⟩,a,ja,am,
      ⟨(L.label j,some (w (j+L.k))),?_⟩,tail⟩
    · by_cases h : i=j
      · subst j; simp [sliceWord,ArnouxRauzy.segment]
      exact dict _ _ _ ⟨start,rfl,by omega,short,by rw [Nat.add_sub_of_le ij]; exact eq⟩
    · exact dict _ _ _ ⟨mj,rfl,rfl,d,by unfold a; omega,arc⟩
end Marking

/-- The bounded dictionary works simultaneously for every precision
B up to the working scale n. The actual prefix is allowed to overshoot
by one arc. Its number of pieces depends on C and B only. -/
theorem compress [Fintype A] (w : ℕ → A) (C n : ℕ) (pos : 0 < n)
    (few : complexity w (3*n) ≤ C*n) :
    ∃ U : BlockKey C A → List A, (∀ q, 0 < (U q).length ∧ (U q).length ≤ (C+1)*n) ∧
      ∀ B ≤ n, ∃ m, B*n ≤ m ∧ m ≤ (B+(C+1))*n ∧ Route w U 0 m (2*(B*(C+2))) := by
  obtain ⟨L⟩ := get_marking w C n pos few
  obtain ⟨U,size,dict⟩ := L.dictionary pos
  refine ⟨U,size,fun B hB => ?_⟩
  let S := Finset.range B ×ˢ (Finset.univ : Finset (Fin (C+2)))
  obtain ⟨m,lo,hi,_,path⟩ := L.trace pos dict (B*n) (Nat.mul_le_mul_right n hB)
    (B*(C+2)) S (by simp [S]) 0 L.start (Nat.zero_le _) (by
      intro a _ ha _
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
        ((Nat.div_lt_iff_lt_mul pos).mpr ha),Finset.mem_univ _⟩)
  exact ⟨m,lo,by rwa [Nat.add_mul B],path⟩

#print axioms idle_route
#print axioms Marking.jump
#print axioms Marking.trace
#print axioms compress
end Cobham
