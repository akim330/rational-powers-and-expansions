import Proofs.NumberTheory.Cobham
import Mathlib.Data.List.Infix
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The ends of substituted words stabilize in linear time

A letter is live if none of its iterates vanish. All other letters
disappear after a common number L of iterations. Following the first
live letter is a map of a finite set. After a fixed delay K it returns
to the same letter after another D steps. On that cycle the leftmost
block either stays unchanged or grows by at least one letter per turn.
This gives an explicit linear bound for stabilization of n-letter
prefixes. Reversing the substitution gives the same result at the right.
-/

namespace Cobham.Morphic
open scoped Classical
variable {A : Type} (σ : A → List A)

/-- A word after j substitutions, with empty images allowed. -/
def imageWord (j : ℕ) (u : List A) := u.flatMap (block σ j)

theorem split (u : List A) (i j : ℕ) :
    imageWord σ (i+j) u = imageWord σ i (imageWord σ j u) :=
  decompose σ u i j

@[simp] theorem single (j : ℕ) (a : A) : imageWord σ j [a] = block σ j a := by
  simp [imageWord]

@[simp] theorem append (j : ℕ) (u v : List A) :
    imageWord σ j (u ++ v) = imageWord σ j u ++ imageWord σ j v :=
  List.flatMap_append

@[simp] theorem cons (j : ℕ) (a : A) (u : List A) :
    imageWord σ j (a :: u) = block σ j a ++ imageWord σ j u :=
  List.flatMap_cons

/-- All dead letters disappear by a common time, even in the presence
of chains of distinct letters that are erased only after several steps. -/
def Live (a : A) := ∀ j, block σ j a ≠ []

theorem death_bound [Fintype A] :
    ∃ L, ∀ a, ¬ Live σ a → ∀ j ≥ L, block σ j a = [] := by
  have death (a : A) : ∃ j, ¬ Live σ a → block σ j a = [] := by
    by_cases h : Live σ a
    · exact ⟨0,fun e => (e h).elim⟩
    · unfold Live at h
      push Not at h
      exact ⟨h.choose,fun _ => h.choose_spec⟩
  choose d hd using death
  refine ⟨Finset.univ.sup d,fun a h j hj => ?_⟩
  have le : d a ≤ j := (Finset.le_sup (f := d) (Finset.mem_univ a)).trans hj
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [← single,Nat.add_comm,split,single,hd a h]
  rfl

/-- Ignore the transient letters when finding the leftmost surviving block. -/
noncomputable def lead : List A → Option A
  | [] => none
  | a :: u => if Live σ a then some a else lead u

theorem lead_empty (u : List A) :
    lead σ u = none ↔ ∃ j, imageWord σ j u = [] := by
  induction u with
  | nil => exact ⟨fun _ => ⟨0,rfl⟩,fun _ => rfl⟩
  | cons a u ih =>
    have later (v : List A) (i j : ℕ) (le : i ≤ j) (eq : imageWord σ i v = []) :
        imageWord σ j v = [] := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
      rw [Nat.add_comm,split,eq]; rfl
    rw [lead]
    split
    next h =>
      refine ⟨by simp, ?_⟩
      rintro ⟨j,hj⟩
      exact (h j (List.append_eq_nil_iff.mp hj).1).elim
    next h =>
      rw [ih]
      refine ⟨?_,fun ⟨j,hj⟩ => ⟨j,(List.append_eq_nil_iff.mp hj).2⟩⟩
      rintro ⟨j,hj⟩
      unfold Live at h
      push Not at h
      obtain ⟨k,hk⟩ := h
      have e := later [a] k (max k j) (le_max_left _ _) (by rw [single,hk])
      simp only [single] at e
      exact ⟨_,by rw [cons,e,later u j _ (le_max_right k j) hj];rfl⟩

/-- For sufficiently late levels the first surviving letter really is
the first nonempty block. The same suffix works for every such level. -/
theorem first_block {L : ℕ} (die : ∀ a, ¬ Live σ a → ∀ j ≥ L, block σ j a = [])
    (u : List A) :
    (lead σ u = none → ∀ j ≥ L, imageWord σ j u = []) ∧
    (∀ b, lead σ u = some b → Live σ b ∧
      ∃ r, ∀ j ≥ L, imageWord σ j u = block σ j b ++ imageWord σ j r) := by
  induction u with
  | nil => simp [lead,imageWord]
  | cons a u ih =>
    rw [lead]
    split
    next h =>
      refine ⟨by simp,fun b e => ?_⟩
      cases e
      exact ⟨h,u,fun _ _ => rfl⟩
    next h =>
      refine ⟨fun e j hj => ?_,fun b e => ?_⟩
      · rw [cons,die a h _ hj,ih.1 e _ hj]; rfl
      · obtain ⟨live,r,hr⟩ := ih.2 b e
        exact ⟨live,r,fun j hj => by rw [cons,die a h _ hj,List.nil_append,hr _ hj]⟩

/-- The leading live letter after expanding a word depends just on
the leading live letter of the original word. -/
theorem lead_iter (u : List A) (k : ℕ) :
    lead σ (imageWord σ k u) = (lead σ u).bind (fun a => lead σ (block σ k a)) := by
  have join (x y : List A) : lead σ (x ++ y) =
      (lead σ x).or (lead σ y) := by
    induction x with
    | nil => rfl
    | cons a x ih =>
      simp only [List.cons_append,lead]
      split
      · rfl
      · exact ih
  induction u with
  | nil => rfl
  | cons a u ih =>
    have test : lead σ (block σ k a) = none ↔ ¬ Live σ a := by
      rw [lead_empty]
      constructor
      · rintro ⟨j,e⟩ live
        apply live (j+k)
        rw [← single,split,single,e]
      · intro h
        unfold Live at h
        push Not at h
        obtain ⟨j,hj⟩ := h
        refine ⟨j,?_⟩
        rw [← single σ k a,← split,Nat.add_comm,split,single,hj];rfl
    rw [cons,join,ih]
    conv_rhs => rw [lead]
    split
    next h =>
      cases e : lead σ (block σ k a) with
      | none => exact (test.mp e h).elim
      | some b => simp [e]
    next h => rw [test.mpr h]; rfl

/-- Pigeonholing maps on the alphabet gives a common delay and
a positive return time for the first surviving letter of any word. -/
theorem lead_cycle [Fintype A] :
    ∃ K D : ℕ, 0 < D ∧ ∀ u, lead σ (imageWord σ (D+K) u) = lead σ (imageWord σ K u) := by
  let f (j : ℕ) (a : A) := lead σ (block σ j a)
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite f
  have make (i j : ℕ) (lt : i < j) (eq : f i = f j) :
      ∃ K D : ℕ, 0 < D ∧ ∀ u, lead σ (imageWord σ (D+K) u) = lead σ (imageWord σ K u) := by
    refine ⟨i,j-i,by omega,fun u => ?_⟩
    rw [Nat.sub_add_cancel lt.le,lead_iter,lead_iter]
    exact congrArg (Option.bind (lead σ u)) eq.symm
  rcases ne.lt_or_gt with h | h
  · exact make _ _ h e
  · exact make _ _ h e.symm

/-- On the cycle, successive blocks either agree or each return adds
at least one letter. If a return adds a letter at j it also did so at
every earlier level, since a vanished word can never reappear. -/
theorem cycle_growth {L D : ℕ} {b : A} {v : List A}
    (grow : ∀ j ≥ L, block σ (j+D) b = block σ j b ++ imageWord σ j v)
    (n j : ℕ) (large : L + n * D ≤ j) (more : imageWord σ j v ≠ []) :
    n ≤ (block σ j b).length := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [Nat.succ_mul] at large
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show D ≤ j by omega)
    rw [Nat.add_comm D k,grow k (by omega), List.length_append]
    have ne : imageWord σ k v ≠ [] := by
      intro empty
      apply more
      rw [split,empty]; rfl
    have := ih k (by omega) ne
    have := List.length_pos_iff.mpr ne
    omega

/-- Appending a nonempty common prefix reduces the number of letters
needed on the right by at least one. -/
theorem next_take (n : ℕ) (x y z : List A) (ne : x ≠ [])
    (same : y.take n = z.take n) : (x ++ y).take (n+1) = (x ++ z).take (n+1) := by
  have := List.length_pos_iff.mpr ne
  have h := congrArg (List.take (n+1-x.length)) same
  rw [List.take_take,List.take_take,min_eq_left (by omega)] at h
  rw [List.take_append,List.take_append,h]

/-- After C(n+1) levels all n-letter prefixes recur with the same
period D. Uniformity in the input word will be useful at arbitrary cuts. -/
theorem stable_left [Fintype A] :
    ∃ C D : ℕ, 0 < D ∧ ∀ n j, C*(n+1) ≤ j → ∀ u,
      (imageWord σ (j+D) u).take n = (imageWord σ j u).take n := by
  obtain ⟨L,die⟩ := death_bound σ
  obtain ⟨K,D,pos,cycle⟩ := lead_cycle σ
  let C := L+K+D
  refine ⟨C,D,pos,?_⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro j hj u
    rw [Nat.mul_succ] at hj
    have room : L + (n+1)*D ≤ C*(n+1) + (L+D) := by
      have := Nat.mul_le_mul_left (n+1) (show D ≤ C by unfold C;omega)
      rw [Nat.mul_comm (n+1) C] at this
      omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show K ≤ j by unfold C at *;omega)
    have late : L ≤ k := by unfold C at *;omega
    rw [show K+k+D=k+D+K by omega,split σ u (k+D) K,Nat.add_comm K k,split σ u k K]
    cases e : lead σ (imageWord σ K u) with
    | none =>
      have van := (first_block σ die _).1 e
      rw [van _ (by omega),van _ late]
    | some b =>
      obtain ⟨live,r,hr⟩ := (first_block σ die _).2 b e
      have step := cycle u
      rw [split,lead_iter,e] at step
      change lead σ (block σ D b) = some b at step
      obtain ⟨_,v,hv⟩ := (first_block σ die _).2 b step
      have grow (i : ℕ) (hi : L ≤ i) :
          block σ (i+D) b = block σ i b ++ imageWord σ i v := by
        rw [← single σ (i+D),split,single,hv i hi]
      rw [hr _ (by omega),hr _ late,grow k late]
      by_cases empty : imageWord σ k v = []
      · rw [empty,List.append_nil]
        exact next_take n _ _ _ (live k) (ih k (by unfold C at *;omega) r)
      · have len := cycle_growth σ grow (n+1) k (by unfold C at *;omega) empty
        rw [List.append_assoc,List.take_append_of_le_length len,List.take_append_of_le_length len]

/-- Reading backwards is iteration of the substitution with reversed images. -/
theorem reverse_iter (j : ℕ) (u : List A) :
    (imageWord σ j u).reverse = imageWord (List.reverse ∘ σ) j u.reverse := by
  have h (i : ℕ) (a : A) :
      (block σ i a).reverse = block (List.reverse ∘ σ) i a := by
    induction i generalizing a with
    | zero => simp [block]
    | succ i ih =>
      rw [block,block,List.reverse_flatMap]
      exact List.flatMap_congr fun b _ => ih b
  unfold imageWord
  rw [List.reverse_flatMap]
  exact List.flatMap_congr fun a _ => h j a

/-- The period can always be multiplied, so the left and right periods
can be synchronized without any divisibility conventions. -/
theorem repeat_period {B : Type} (g : ℕ → B) {P T : ℕ}
    (step : ∀ j ≥ T, g (j+P) = g j) (i : ℕ) (hi : T ≤ i) (k : ℕ) :
    g (i+k*P) = g i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc,step _ (by omega),ih]

/-- Every level j has a representative below C(n+1) with the same
two ends, simultaneously for every word. -/
theorem end_representatives [Fintype A] :
    ∃ C : ℕ, ∀ n j : ℕ, ∃ i < C*(n+1), ∀ u,
      (imageWord σ j u).take n = (imageWord σ i u).take n ∧
      (imageWord σ j u).reverse.take n = (imageWord σ i u).reverse.take n := by
  obtain ⟨B,P,hP,left⟩ := stable_left σ
  obtain ⟨E,Q,hQ,right⟩ := stable_left (List.reverse ∘ σ)
  let D := Q*P
  have pos : 0 < D := Nat.mul_pos hQ hP
  refine ⟨B+E+D,fun n j => ?_⟩
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases small : j < (B+E+D)*(n+1)
    · exact ⟨j,small,fun _ => ⟨rfl,rfl⟩⟩
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_succ D] at small
    obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (show D ≤ j by omega)
    obtain ⟨i,hi,same⟩ := ih k (by omega)
    refine ⟨i,hi,fun u => ?_⟩
    rw [eq,Nat.add_comm D k]
    constructor
    · exact (repeat_period (fun a => (imageWord σ a u).take n)
        (fun l h => left n l h u) k (by omega) Q).trans (same u).1
    · refine Eq.trans ?_ (same u).2
      rw [reverse_iter,reverse_iter,show D=P*Q from Nat.mul_comm _ _]
      exact repeat_period (fun a => (imageWord (List.reverse ∘ σ) a u.reverse).take n)
        (fun l h => right n l h _) k (by omega) P

#print axioms stable_left
#print axioms end_representatives
end Cobham.Morphic
