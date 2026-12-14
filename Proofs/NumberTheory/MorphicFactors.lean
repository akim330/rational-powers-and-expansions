import Proofs.NumberTheory.MorphicEnds
import Proofs.NumberTheory.DistinctTails

/-!
# Quadratic factor complexity without a nonerasing assumption

Descend through substituted letters while the entire factor lies inside
one letter image. At its first crossing it is a suffix of a letter block
and a prefix of the expansion of a remaining template. Only finitely many
templates arise. The previous module bounds the number of different
levels needed to reproduce both pieces simultaneously.
-/
namespace Cobham.Morphic
open scoped Classical
open List
variable {A : Type} (σ : A → List A)

/-- Locate an infix in an expanded list. The crossing case allows
empty pieces as well, so it has no exceptional boundary conventions. -/
theorem locate (j : ℕ) (x u : List A) (pos : 2 ≤ x.length)
    (part : x <:+: imageWord σ j u) :
    (∃ a, x <:+: block σ j a) ∨
      ∃ a r, r <:+ u ∧ ∃ y z, x = y ++ z ∧ y <:+ block σ j a ∧ z <+: imageWord σ j r := by
  induction u with
  | nil =>
    have h : x.length ≤ 0 := part.length_le
    omega
  | cons a u ih =>
    rw [cons] at part
    rcases infix_append_iff.mp part with h | h | ⟨y,z,eq,l,r⟩
    · exact Or.inl ⟨a,h⟩
    · rcases ih h with inside | ⟨b,v,hv,cut⟩
      · exact Or.inl inside
      · exact Or.inr ⟨b,v,hv.trans ⟨[a],rfl⟩,cut⟩
    · exact Or.inr ⟨a,u,⟨[a],rfl⟩,y,z,eq,l,r⟩

/-- The possible right-hand templates are suffixes of a single
substitution image or of the starting prefix P. -/
noncomputable def pieces [Fintype A] (P : List A) : Finset (List A) :=
  P.tails.toFinset ∪ Finset.univ.biUnion fun a => (σ a).tails.toFinset

/-- Every crossing can be read from two ends with one offset k. -/
def readCut (n j : ℕ) (a : A) (r : List A) (k : ℕ) : List A :=
  ((block σ j a).reverse.take k).reverse ++ (imageWord σ j r).take (n-k)

/-- Commutation of truncation with an earlier, longer truncation
transfers one crossing to the representative of its level. -/
theorem cut_eq (n i j : ℕ) (a : A) (r : List A) (k : ℕ) (le : k ≤ n)
    (agree : ∀ u, (imageWord σ j u).take n = (imageWord σ i u).take n ∧
      (imageWord σ j u).reverse.take n = (imageWord σ i u).reverse.take n) :
    readCut σ n j a r k = readCut σ n i a r k := by
  have l := congrArg (List.take k) (agree [a]).2
  have h := congrArg (List.take (n-k)) (agree r).1
  rw [single,single,take_take,take_take,min_eq_left le] at l
  rw [take_take,take_take,min_eq_left (Nat.sub_le _ _)] at h
  rw [readCut,readCut,l,h]

/-- At level zero an infix of length at least two cannot be inside
a singleton. Each descent at a positive level starts a fresh template. -/
theorem crossing [Fintype A] (P x : List A) (pos : 2 ≤ x.length)
    (j : ℕ) (u : List A) (shape : ∀ r, r <:+ u → r ∈ pieces σ P)
    (part : x <:+: imageWord σ j u) :
    ∃ a, ∃ r ∈ pieces σ P, ∃ level k : ℕ, k ≤ x.length ∧
      x = readCut σ x.length level a r k := by
  induction j generalizing u with
  | zero =>
    rcases locate σ 0 x u pos part with ⟨a,h⟩ | ⟨a,r,hr,y,z,e,l,h⟩
    · have le : x.length ≤ 1 := h.length_le
      omega
    · refine ⟨a,r,shape r hr,0,y.length,by rw [e,length_append];omega,?_⟩
      have left := prefix_iff_eq_take.mp l.reverse
      rw [length_reverse] at left
      rw [e,readCut,length_append,Nat.add_sub_cancel_left,← left,reverse_reverse,
        ← prefix_iff_eq_take.mp h]
  | succ j ih =>
    rcases locate σ (j+1) x u pos part with ⟨a,h⟩ | ⟨a,r,hr,y,z,e,l,h⟩
    · refine ih (σ a) (fun r hr => ?_) h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨a,Finset.mem_univ _,List.mem_toFinset.mpr ((mem_tails _ _).mpr hr)⟩)
    · refine ⟨a,r,shape r hr,j+1,y.length,by rw [e,length_append];omega,?_⟩
      have left := prefix_iff_eq_take.mp l.reverse
      rw [length_reverse] at left
      rw [e,readCut,length_append,Nat.add_sub_cancel_left,← left,reverse_reverse,
        ← prefix_iff_eq_take.mp h]

/-- The occurrence at offset b becomes a literal list infix once
the iterated prefix extends beyond its last position. -/
theorem in_prefix {w : ℕ → A} {u : List A} (start : Begins w u) (b n : ℕ)
    (room : n+b ≤ u.length) : List.ofFn (factorAt w n b) <:+: u := by
  apply infix_iff_getElem?.mpr
  refine ⟨b,by rwa [List.length_ofFn],fun i hi => ?_⟩
  have hin : i < n := by simpa only [List.length_ofFn] using hi
  rw [List.getElem?_eq_getElem (by omega),start,List.getElem_ofFn]
  simp [factorAt,Nat.add_comm]

/-- Two choices of linear size, the representative level and the
offset of the cut, give a quadratic bound on all distinct factors. -/
theorem quadratic [Fintype A] (P : List A) (w : ℕ → A)
    (cover : ∀ m : ℕ, ∃ j, m ≤ (imageWord σ j P).length ∧ Begins w (imageWord σ j P)) :
    ∃ C : ℕ, ∀ n ≥ 2, complexity w n ≤ C*n^2 := by
  obtain ⟨B,hB⟩ := end_representatives σ
  let S := pieces σ P
  refine ⟨Fintype.card A * S.card * B * 4,fun n hn => ?_⟩
  let I := A × ↥S × Fin (B*(n+1)) × Fin (n+1)
  let read (i : I) := readCut σ n i.2.2.1 i.1 i.2.1 i.2.2.2
  have sub : Set.range (List.ofFn ∘ factorAt w n) ⊆ Set.range read := by
    rintro _ ⟨b,rfl⟩
    obtain ⟨j,len,start⟩ := cover (n+b)
    let x := List.ofFn (factorAt w n b)
    have size : x.length = n := List.length_ofFn
    obtain ⟨a,r,hr,l,k,le,e⟩ := crossing σ P x (by omega) j P
      (fun r hr => Finset.mem_union_left _ (List.mem_toFinset.mpr ((mem_tails _ _).mpr hr)))
      (in_prefix start b n len)
    rw [size] at le e
    obtain ⟨i,hi,agree⟩ := hB n l
    exact ⟨(a,⟨r,hr⟩,⟨i,hi⟩,⟨k,by omega⟩),(e.trans (cut_eq σ n i l a r k le agree)).symm⟩
  have card : (Set.range read).ncard ≤ Nat.card I := by
    rw [← Set.image_univ,← Set.ncard_univ]
    exact Set.ncard_image_le
  have h := (Set.ncard_le_ncard sub).trans card
  rw [Set.range_comp,Set.ncard_image_of_injective _ List.ofFn_injective] at h
  refine h.trans ?_
  simp only [I,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
  calc
    _ ≤ Fintype.card A * (S.card * (B*(2*n) * (2*n))) := by gcongr <;> omega
    _ = _ := by ring

#print axioms crossing
#print axioms quadratic
end Cobham.Morphic
