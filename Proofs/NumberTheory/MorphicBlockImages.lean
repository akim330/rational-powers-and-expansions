import Proofs.NumberTheory.ImageStreams
import Proofs.NumberTheory.MorphicTails

/-!
# Nonempty variable-length images of morphic fixed points

Replace each letter a by tags (a,0),...,(a,|τ(a)|-1). The substitution
of the first tag emits all tags of σ(a). The other tags erase. This
intertwines the substitutions on complete blocks. The same nonzero
growing eigenweight, supported on the first tags, proves the required
growth even if the target blocks coincide or have different lengths.
-/
noncomputable section
namespace Cobham
open List
namespace Expansion
variable {A : Type} (τ : A → List ℂ)

/-- The finite alphabet of source letters with an offset in their images. -/
abbrev Tag := Σ a : A, Fin (τ a).length

/-- The entire tagged block belonging to a. -/
def tags (a : A) : List (Tag τ) := List.ofFn (fun i => ⟨a,i⟩)

/-- Reading a tag gives the actual output digit at its offset. -/
def read (b : Tag τ) : ℂ := (τ b.1).get b.2

/-- Only the leading tag propagates the next generation. -/
def subst (σ : A → List A) (b : Tag τ) : List (Tag τ) :=
  if b.2.val = 0 then (σ b.1).flatMap (tags τ) else []

/-- Carry the eigenvector on precisely the tags responsible for expansion. -/
def weight (e : A → ℂ) (b : Tag τ) : ℂ :=
  if b.2.val = 0 then e b.1 else 0

theorem decode (a : A) : (tags τ a).map (read τ) = τ a := by
  rw [tags,List.map_ofFn]
  exact List.ofFn_get _

theorem tagged_nonempty (ne : ∀ a, τ a ≠ []) (a : A) : tags τ a ≠ [] := by
  intro empty
  apply ne a
  rw [← decode τ a,empty]
  rfl

/-- The zeroth tag is the only source of a nonempty substitution
or a nonzero weight in this block. -/
theorem leading (ne : ∀ a, τ a ≠ []) (a : A) :
    ∃ b r, tags τ a = b :: r ∧ b.1 = a ∧ b.2.val = 0 ∧ ∀ c ∈ r, c.2.val ≠ 0 := by
  have head (n : ℕ) (pos : 0 < n) (f : Fin n → Tag τ)
      (law : ∀ i, (f i).1 = a ∧ (f i).2.val = i.val) :
      ∃ b r, List.ofFn f = b :: r ∧ b.1 = a ∧ b.2.val = 0 ∧ ∀ c ∈ r, c.2.val ≠ 0 := by
    cases n with
    | zero => omega
    | succ m =>
      rw [List.ofFn_succ]
      refine ⟨_,_,rfl,(law 0).1,(law 0).2,?_⟩
      intro c hc
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
      exact (law i.succ).2 ▸ (by simp : i.succ.val ≠ 0)
  exact head _ (List.length_pos_of_ne_nil (ne a)) (fun i => ⟨a,i⟩) (fun _ => ⟨rfl,rfl⟩)

/-- Substituting the tagged expansion gives the expansion of the
substituted list. The argument includes empty source images. -/
theorem intertwine (ne : ∀ a, τ a ≠ []) (σ : A → List A) (u : List A) :
    (u.flatMap (tags τ)).flatMap (subst τ σ) = (u.flatMap σ).flatMap (tags τ) := by
  rw [flatMap_assoc,flatMap_assoc]
  apply flatMap_congr
  intro a _
  obtain ⟨b,r,eq,base,zero,rest⟩ := leading τ ne a
  have vanish : r.flatMap (subst τ σ) = [] := flatMap_eq_nil_iff.mpr
    (fun c hc => ite_eq_right (rest c hc))
  rw [eq,flatMap_cons,vanish,append_nil,subst,ite_eq_left zero,base]

/-- The total weight of a tagged list equals its original weight. -/
theorem total_weight (ne : ∀ a, τ a ≠ []) (e : A → ℂ) (u : List A) :
    ((u.flatMap (tags τ)).map (weight τ e)).sum = (u.map e).sum := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨b,r,eq,base,zero,rest⟩ := leading τ ne a
    have vanish : (r.map (weight τ e)).sum = 0 := by
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz
      exact ite_eq_right (rest c hc)
    rw [flatMap_cons,map_append,sum_append,ih,eq,map_cons,sum_cons,vanish,
      add_zero,weight,ite_eq_left zero,base,map_cons,sum_cons]

/-- The growth witness is transported without spectral comparison
of two incidence matrices. -/
theorem eigen (ne : ∀ a, τ a ≠ []) {σ : A → List A} {e : A → ℂ} {μ : ℂ}
    (eig : Eigenweight σ e μ) (nz : ∃ a, e a ≠ 0) :
    Eigenweight (subst τ σ) (weight τ e) μ ∧ ∃ b, weight τ e b ≠ 0 := by
  constructor
  · intro b
    by_cases h : b.2.val = 0
    · rw [subst,ite_eq_left h,total_weight τ ne,eig,weight,ite_eq_left h]
    · simp [subst,weight,h]
  · obtain ⟨a,ha⟩ := nz
    exact ⟨⟨a,⟨0,List.length_pos_of_ne_nil (ne a)⟩⟩,ha⟩

/-- Every partial prefix is contained in a complete tagged prefix.
This is where nonemptiness of each output block is used. -/
theorem tagged_fixed (ne : ∀ a, τ a ≠ []) {σ : A → List A} {w : ℕ → A}
    (fixed : ∀ u, Begins w u → Begins w (u.flatMap σ)) (occurs : ∀ a, ∃ i, w i = a)
    {x : ℕ → Tag τ} (hx : BlockImage (tags τ) w x) :
    (∀ v, Begins x v → Begins x (v.flatMap (subst τ σ))) ∧ (∀ b, ∃ i, x i = b) := by
  constructor
  · intro v hv
    let u := initial w v.length
    have pre := initial_begins w v.length
    have le : v.length ≤ (u.flatMap (tags τ)).length :=
      (initial_length w v.length).symm.le.trans (nonerasing_length (tagged_nonempty τ ne) u)
    have sub := (begins_order hv (hx u pre) le).flatMap (subst τ σ)
    rw [intertwine τ ne] at sub
    exact begins_shorter (hx _ (fixed u pre)) sub
  · rintro ⟨a,j⟩
    obtain ⟨k,hk⟩ := occurs a
    refine occurs_in_prefix (hx _ (initial_begins w (k+1))) ?_
    apply mem_flatMap.mpr
    exact ⟨a,List.mem_ofFn.mpr ⟨⟨k,by omega⟩,hk⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩

/-- Forgetting tags produces exactly the desired concatenation,
including when that concatenation has ambiguous parses. -/
theorem read_image {w : ℕ → A} {x : ℕ → Tag τ} (hx : BlockImage (tags τ) w x) :
    BlockImage τ w (read τ ∘ x) := by
  intro u hu
  have same : (u.flatMap (tags τ)).map (read τ) = u.flatMap τ := by
    rw [map_flatMap]
    exact flatMap_congr fun a _ => decode τ a
  rw [← same]
  intro i hi
  rw [List.getElem_map,hx u hu]
  rfl

end Expansion

open Expansion
variable {A : Type} [Fintype A] {σ : A → List A} {w : ℕ → A}

/-- The expansion also preserves a quadratic factor bound on the
actual output. We retain finiteness and algebraicity of its alphabet
for later use when an auxiliary initial marker is removed. -/
theorem block_image_tails_of_weight
    (fixed : ∀ u, Begins w u → Begins w (u.flatMap σ)) (occurs : ∀ a, ∃ i, w i = a)
    {e : A → ℂ} {μ : ℂ} (eig : Eigenweight σ e μ) (nz : ∃ a, e a ≠ 0)
    (high : 1 < ‖μ‖) (τ : A → List ℂ) (ne : ∀ a, τ a ≠ [])
    (digits : ∀ a z, z ∈ τ a → IsAlgebraic ℚ z)
    {d : ℕ → ℂ} (output : BlockImage τ w d)
    {β : ℂ} (alg : IsAlgebraic ℚ β) (big : 1 < ‖β‖) :
    (Set.range d).Finite ∧ (∀ i, IsAlgebraic ℚ (d i)) ∧
    (∃ C : ℕ, ∀ n ≥ 2, complexity d n ≤ C*n^2) ∧ TailCriterion β⁻¹ d := by
  classical
  obtain ⟨x,hx,_⟩ := block_image_unique (tagged_nonempty τ ne) w
  have same := (block_image_unique ne w).unique output (read_image τ hx)
  subst d
  obtain ⟨fix',all⟩ := tagged_fixed τ ne fixed occurs hx
  obtain ⟨ev,nz'⟩ := eigen τ ne eig nz
  have hd (b : Tag τ) : IsAlgebraic ℚ (read τ b) := digits _ _ (List.get_mem _ _)
  obtain ⟨C,hC⟩ := morphic_quadratic fix' all ev nz' high
  have fin := (Set.finite_range (read τ)).subset (Set.range_comp_subset_range x (read τ))
  have forward := presented_polynomial (presented_morphic fix' all ev nz' high)
    ⟨C,hC⟩ (read τ) hd alg big
  have nt := inv_ne_zero (norm_pos_iff.mp (zero_lt_one.trans big))
  have sm : ‖β⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ big
  refine ⟨fin,fun i => hd (x i),⟨C,fun n hn =>
    (complexity_map x (Set.toFinite _) (read τ) n).trans (hC n hn)⟩,
    ⟨forward,fun states => ?_⟩,digit_local_iff nt sm fin,
    fun h => digit_agreement nt sm fin (forward h)⟩
  have mem := tail_field nt sm (read τ) x states
  apply mem_algebraicClosure_iff.mp
  refine IntermediateField.adjoin_le_iff.mpr ?_ mem
  rintro a (rfl | ⟨j,rfl⟩)
  · exact mem_algebraicClosure_iff.mpr alg.inv
  · exact mem_algebraicClosure_iff.mpr (hd (x j))

/-- The full finite-tail theorem for variable-length nonempty
algebraic blocks. The spectral radius refers to the original
substitution on its occurring alphabet. -/
theorem morphic_block_image [DecidableEq A]
    (fixed : ∀ u, Begins w u → Begins w (u.flatMap σ)) (occurs : ∀ a, ∃ i, w i = a)
    (growth : 1 < spectralRadius ℂ (incidence σ))
    (τ : A → List ℂ) (ne : ∀ a, τ a ≠ [])
    (digits : ∀ a z, z ∈ τ a → IsAlgebraic ℚ z)
    {d : ℕ → ℂ} (output : BlockImage τ w d)
    {β : ℂ} (alg : IsAlgebraic ℚ β) (big : 1 < ‖β‖) :
    TailCriterion β⁻¹ d := by
  obtain ⟨_,_,eig,nz,high⟩ := eigenweight_of_radius σ growth
  exact (block_image_tails_of_weight fixed occurs eig nz high τ ne digits output alg big).2.2.2

#print axioms Expansion.intertwine
#print axioms Expansion.eigen
#print axioms Expansion.tagged_fixed
#print axioms block_image_tails_of_weight
#print axioms morphic_block_image
end Cobham
