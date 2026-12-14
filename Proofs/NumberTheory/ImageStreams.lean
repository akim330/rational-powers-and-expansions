import Proofs.NumberTheory.Cobham
import Mathlib.Data.List.Infix

/-!
# Concatenating nonempty blocks on a one-sided stream

The output is specified by its finite prefixes. The lower bound of
one output symbol per input letter makes these prefixes exhaustive.
We prove existence and uniqueness to avoid any assumption about how
to parse an infinite concatenation when the block lengths vary.
-/
namespace Cobham
open List
variable {A B : Type} {w : ℕ → A} {u v : List A}

/-- A morphism on words acts on a stream by sending every prefix to
a prefix of the output. Nonerasing maps give exactly one such output. -/
def BlockImage (τ : A → List B) (w : ℕ → A) (d : ℕ → B) : Prop :=
  ∀ v, Begins w v → Begins d (v.flatMap τ)

/-- Restrict a stream equality to a smaller prefix. -/
theorem begins_shorter (start : Begins w v) (p : u <+: v) : Begins w u :=
  fun i hi => (p.getElem hi).trans (start i (hi.trans_le p.length_le))

/-- Two finite prefixes are ordered by their lengths. -/
theorem begins_order (a : Begins w u) (b : Begins w v) (le : u.length ≤ v.length) :
    u <+: v := by
  apply prefix_iff_eq_take.mpr
  apply List.ext_getElem
  · rw [length_take,min_eq_left le]
  · intro i hi hi'
    rw [getElem_take,a _ hi,b]

/-- Any cofinal chain of nested finite lists defines a unique stream.
The proof reads each position in any list long enough to contain it. -/
theorem stream_of_chain (v : ℕ → List A) (nested : ∀ i j, i ≤ j → v i <+: v j)
    (long : ∀ i, ∃ j, i < (v j).length) :
    ∃! w : ℕ → A, ∀ j, Begins w (v j) := by
  choose k hk using long
  let x (i : ℕ) := (v (k i))[i]'(hk i)
  refine ⟨x,?_,?_⟩
  · intro j i hi
    rcases le_total j (k i) with le | le
    · exact (nested _ _ le).getElem hi
    · exact ((nested _ _ le).getElem (hk i)).symm
  · intro y all
    funext i
    exact (all (k i) i (hk i)).symm

/-- The literal list of the first n letters. -/
def initial (w : ℕ → A) (n : ℕ) := List.ofFn (fun i : Fin n => w i.val)

@[simp] theorem initial_length (w : ℕ → A) (n : ℕ) : (initial w n).length = n :=
  length_ofFn

theorem initial_begins (w : ℕ → A) (n : ℕ) : Begins w (initial w n) := by
  intro i hi
  simp only [initial,List.getElem_ofFn]

/-- Concatenating nonempty images never shortens a finite word. -/
theorem nonerasing_length {τ : A → List B} (ne : ∀ a, τ a ≠ []) (v : List A) :
    v.length ≤ (v.flatMap τ).length := by
  induction v with
  | nil => exact le_rfl
  | cons a u ih =>
    rw [flatMap_cons,length_append,length_cons]
    have := length_pos_of_ne_nil (ne a)
    omega

/-- Existence also covers a one-letter alphabet. No injectivity or
prefix-code assumption is made on the images. -/
theorem block_image_unique {τ : A → List B} (ne : ∀ a, τ a ≠ []) (w : ℕ → A) :
    ∃! d, BlockImage τ w d := by
  let v (j : ℕ) := (initial w j).flatMap τ
  have chain (i j : ℕ) (le : i ≤ j) : v i <+: v j :=
    (begins_order (initial_begins w i) (initial_begins w j) (by simpa)).flatMap τ
  have long (i : ℕ) : ∃ j, i < (v j).length :=
    ⟨i+1,lt_of_lt_of_le (by simp) (nonerasing_length ne (initial w (i+1)))⟩
  obtain ⟨d,hd,unique⟩ := stream_of_chain v chain long
  refine ⟨d,fun p hp => ?_,fun x hx => unique x (fun j => hx _ (initial_begins _ j))⟩
  exact begins_shorter (hd p.length) ((begins_order hp (initial_begins _ p.length)
    (by simp)).flatMap τ)

/-- A letter belonging to a prefix occurs at a genuine stream index. -/
theorem occurs_in_prefix {a : A} (start : Begins w v) (mem : a ∈ v) :
    ∃ i, w i = a := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp mem
  exact ⟨i,(start i hi).symm.trans e⟩

#print axioms stream_of_chain
#print axioms block_image_unique
end Cobham
