import Proofs.NumberTheory.MorphicFactors
import Proofs.NumberTheory.CobhamStatements
import Proofs.NumberTheory.TailCharacterization

/-!
# Finite tails for morphic fixed points

The complexity estimate and the local estimates are separate. Growth
of one eigenweight ensures coverage by arbitrarily long iterates of a
single prefix. The same eigenweight gives the bounded presentation used
by the Subspace Theorem. Quadratic factor complexity then rules out
infinitely many normalized tails by the first-occurrence argument.
-/
noncomputable section
namespace Cobham
open NumberField
variable {A : Type} [Fintype A] {σ : A → List A} {w : ℕ → A}

/-- Every factor lies in an iterate of one fixed initial word P.
This argument uses every occurring letter, including those erased. -/
theorem morphic_quadratic (fixed : ∀ v, Begins w v → Begins w (v.flatMap σ))
    (occurs : ∀ a, ∃ i, w i = a) {e : A → ℂ} {μ : ℂ} (eig : Eigenweight σ e μ)
    (nz : ∃ a, e a ≠ 0) (big : 1 < ‖μ‖) :
    ∃ C : ℕ, ∀ n ≥ 2, complexity w n ≤ C*n^2 := by
  choose atLetter hit using occurs
  let m := Finset.univ.sup atLetter + 1
  let P := List.ofFn (fun i : Fin m => w i)
  have hp : Begins w P := fun i hi => by simp only [P,List.getElem_ofFn]
  have covers (a : A) : a ∈ P := by
    have lt : atLetter a < m := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ a))
    exact List.mem_ofFn.mpr ⟨⟨atLetter a,lt⟩, hit a⟩
  refine Morphic.quadratic σ P w (fun n => ?_)
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (n : ℝ) big
  have bound := hj.le.trans (incidence_growth eig nz P covers j)
  refine ⟨j,by unfold Morphic.imageWord; exact_mod_cast bound,?_⟩
  have zero (v : List A) : Morphic.imageWord σ 0 v = v := by
    induction v with
    | nil => rfl
    | cons a v ih => rw [Morphic.cons,ih,block]; rfl
  have one : block σ 1 = σ := by
    funext a
    exact zero (σ a)
  clear bound hj
  induction j with
  | zero => rwa [zero]
  | succ j ih =>
    rw [Nat.add_comm,Morphic.split]
    unfold Morphic.imageWord
    rw [one]
    exact fixed _ ih

/-- The coding in Lemma 4.1 can identify arbitrary letters. Mapping a
factor is a function, so it cannot increase the number of factors. -/
theorem morphic_coded_quadratic [DecidableEq A]
    (fixed : ∀ v, Begins w v → Begins w (v.flatMap σ)) (occurs : ∀ a, ∃ i, w i = a)
    (growth : 1 < spectralRadius ℂ (incidence σ)) {B : Type} (f : A → B) :
    ∃ C : ℕ, ∀ n ≥ 2, complexity (f ∘ w) n ≤ C*n^2 := by
  obtain ⟨_,_,eig,nz,big⟩ := eigenweight_of_radius σ growth
  obtain ⟨C,bound⟩ := morphic_quadratic fixed occurs eig nz big
  exact ⟨C,fun n hn => (complexity_map w (Set.toFinite _) f n).trans (bound n hn)⟩

/-- If the value is algebraic, work in a field containing it as well
as the digits and the base. Any unbounded local orbit would be the
forbidden disagreement for this particular presentation. -/
theorem presented_polynomial {I : Type} [Fintype I] (pres : Presented w I)
    (few : ∃ C : ℕ, ∀ n ≥ 2, complexity w n ≤ C*n^2)
    (f : A → ℂ) (digits : ∀ a, IsAlgebraic ℚ (f a))
    {β : ℂ} (alg : IsAlgebraic ℚ β) (big : 1 < ‖β‖)
    (hx : IsAlgebraic ℚ (tailSeries β⁻¹ f w 0)) :
    (Set.range (tailSeries β⁻¹ f w)).Finite := by
  let x := tailSeries β⁻¹ f w 0
  let D := insert x (Set.range f)
  let E := IntermediateField.adjoin ℚ (insert β D)
  have all (z) (hz : z ∈ D) : IsAlgebraic ℚ z := by
    rcases hz with rfl | ⟨a,rfl⟩
    · exact hx
    · exact digits a
  let _ : NumberField E := generatedField β D alg ((Set.finite_range _).insert _) all
  let b : E := ⟨β,IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)⟩
  let y : E := ⟨x,IntermediateField.subset_adjoin ℚ _
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩
  let g (a : A) : E := ⟨f a,IntermediateField.subset_adjoin ℚ _
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self a)))⟩
  let ι := E.val.toRingHom
  have nt := inv_ne_zero (norm_pos_iff.mp (zero_lt_one.trans big))
  have sm : ‖β⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ big
  have sum : HasSum (fun j => ι (g (w j)) * (ι b)⁻¹ ^ j) (ι y) := tail_hasSum nt sm f w
  have bounds := of_not_not (fun h => no_disagreement
    (Disagreement.witness ι b y g w pres big sum h))
  obtain ⟨C,upper⟩ := few
  have fin := finite_tails_of_places (w := w) (f := g) (T := tails b g w y)
    (β := b) (fun _ => rfl) (InfinitePlace.mk ι) big bounds.1 bounds.2 C 2
    (fun L => ⟨L+2,by omega,upper _ (by omega)⟩)
  have ne : b⁻¹ ≠ 0 := inv_ne_zero (fun h => (norm_pos_iff.mp (zero_lt_one.trans big))
    (congrArg Subtype.val h))
  have s : ‖ι (b⁻¹)‖ < 1 := by rw [map_inv₀]; exact sm
  have eq := tailSeries_eq ι ne s g w (x := y) (by rw [map_inv₀]; exact sum)
  rw [inv_inv,map_inv₀] at eq
  change (Set.range (tailSeries (ι b)⁻¹ (ι ∘ g) w)).Finite
  rw [eq,Set.range_comp]
  exact fin.image _

/-- **Theorem 1.2.** The spectral radius is computed on the occurring
alphabet. Neither a complexity bound nor a presentation is assumed.
The field, convergence and local rule refer to the actual coded word. -/
theorem morphic_finite_tails [DecidableEq A]
    (fixed : ∀ v, Begins w v → Begins w (v.flatMap σ)) (occurs : ∀ a, ∃ i, w i = a)
    (growth : 1 < spectralRadius ℂ (incidence σ))
    (f : A → ℂ) (digits : ∀ a, IsAlgebraic ℚ (f a))
    {β : ℂ} (alg : IsAlgebraic ℚ β) (big : 1 < ‖β‖) :
    TailCriterion β⁻¹ (f ∘ w) := by
  obtain ⟨_,_,eig,nz,high⟩ := eigenweight_of_radius σ growth
  have forward := presented_polynomial (presented_morphic fixed occurs eig nz high)
    (morphic_quadratic fixed occurs eig nz high) f digits alg big
  have nt := inv_ne_zero (norm_pos_iff.mp (zero_lt_one.trans big))
  have sm : ‖β⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ big
  have fin : (Set.range (f ∘ w)).Finite :=
    (Set.finite_range f).subset fun _ ⟨i,e⟩ => ⟨w i,e⟩
  refine ⟨⟨forward,fun states => ?_⟩,digit_local_iff nt sm fin,
    fun h => digit_agreement nt sm fin (forward h)⟩
  have mem := tail_field nt sm f w states
  apply mem_algebraicClosure_iff.mp
  refine IntermediateField.adjoin_le_iff.mpr ?_ mem
  rintro a (rfl | ⟨j,rfl⟩)
  · exact mem_algebraicClosure_iff.mpr alg.inv
  · exact mem_algebraicClosure_iff.mpr (digits (w j))

#print axioms morphic_quadratic
#print axioms morphic_coded_quadratic
#print axioms presented_polynomial
#print axioms morphic_finite_tails
end Cobham
