import Proofs.NumberTheory.WeightedTails

/-!
# The full criterion, including the actual digit field

The local rule and the field are both constructed from the combined
digit word. The auxiliary decomposition into components is used only
for proving finiteness from algebraicity.
-/
noncomputable section
namespace Cobham
open scoped Classical
variable {t : ℂ} {d : ℕ → ℂ}

/-- The word itself is the coding. This notation deliberately allows
the ambient alphabet ℂ, with finiteness of its occurring range below. -/
abbrev digitTails (t : ℂ) (d : ℕ → ℂ) := tailSeries t id d

/-- Equal blocks of one fixed length determine all the normalized
tail values. The empty length is permitted for a constant state. -/
def LocallyDetermined (t : ℂ) (d : ℕ → ℂ) : Prop :=
  ∃ n, ∀ i j, factorAt d n i = factorAt d n j → digitTails t d i = digitTails t d j

/-- Reindex a finite-range word by its actual alphabet. This gives
the recurrence even when the domain of the coding itself is infinite. -/
theorem digit_recurrence (nt : t ≠ 0) (small : ‖t‖ < 1) (finite : (Set.range d).Finite) :
    digitTails t d = tails t⁻¹ id d (digitTails t d 0) := by
  let D := Set.range d
  let _ : Fintype D := finite.fintype
  let w (i : ℕ) : D := ⟨_,Set.mem_range_self i⟩
  have eq := tail_recurrence nt small (Subtype.val : D → ℂ) w
  have same (n) : tails t⁻¹ (Subtype.val : D → ℂ) w (digitTails t d 0) n =
      tails t⁻¹ id d (digitTails t d 0) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [tails,tails,ih]; rfl
  exact eq.trans (funext same)

/-- Local determination is equivalent to a finite range. For the
reverse direction use the finite set of actual length-n blocks,
even when the same digit comes from several component symbols. -/
theorem digit_local_iff (nt : t ≠ 0) (small : ‖t‖ < 1) (finite : (Set.range d).Finite) :
    (Set.range (digitTails t d)).Finite ↔ LocallyDetermined t d := by
  constructor
  · intro states
    have big : 1 < ‖t⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr nt)).mpr small
    have step (j) : digitTails t d (j+1) = t⁻¹ * (digitTails t d j - id (d j)) := by
      rw [digit_recurrence nt small finite]
      rfl
    obtain ⟨n,det⟩ := determined_of_finite (f := id) (w := d) big step states
    exact ⟨n,fun i j h => det i j (segment_of_factor h)⟩
  · rintro ⟨n,det⟩
    let D := Set.range d
    let _ : Fintype D := finite.fintype
    let w (i : ℕ) : D := ⟨_, Set.mem_range_self i⟩
    let X := Set.range (factorAt w n)
    have occ (p : X) : ∃ i, factorAt w n i = p.val := p.property
    choose index h using occ
    refine (Set.finite_range (fun p : X => digitTails t d (index p))).subset ?_
    rintro _ ⟨i,rfl⟩
    let p : X := ⟨_,Set.mem_range_self i⟩
    exact ⟨p,det (index p) i (funext fun r => congrArg Subtype.val (congrFun (h p) r))⟩

/-- The field and every summand refer to actual digits. Only the
contracting condition on v is needed for convergence once the tails
are finite. This also covers non-Archimedean absolute values. -/
def DigitAgreement (t : ℂ) (d : ℕ → ℂ) : Prop :=
  let F := IntermediateField.adjoin ℚ (insert t (Set.range d))
  let τ : F := ⟨t,IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)⟩
  let u (j : ℕ) : F := ⟨d j,IntermediateField.subset_adjoin ℚ _
    (Set.mem_insert_of_mem _ (Set.mem_range_self j))⟩
  ∃ hx : digitTails t d 0 ∈ F, ∀ v : AbsoluteValue F ℝ, v τ < 1 →
    HasSum (fun j => algebraMap F v.Completion (u j * τ^j))
      (algebraMap F v.Completion (⟨_,hx⟩ : F))

/-- Use the repeated-state formula to descend to the true field. Its
embedding is injective, so the recurrence has finite range there as
well. A finite range gives uniform bounds at every absolute value. -/
theorem digit_agreement (nt : t ≠ 0) (small : ‖t‖ < 1) (finite : (Set.range d).Finite)
    (states : (Set.range (digitTails t d)).Finite) : DigitAgreement t d := by
  unfold DigitAgreement
  intro F τ u
  have hx : digitTails t d 0 ∈ F := field_of_finite_tails nt small id d
    (by rw [← digit_recurrence nt small finite]; exact states)
  let D := Set.range d
  let _ : Fintype D := finite.fintype
  let w (i : ℕ) : D := ⟨_,Set.mem_range_self i⟩
  let f (a : D) : F := ⟨a.val,IntermediateField.subset_adjoin ℚ _
    (Set.mem_insert_of_mem _ a.property)⟩
  let ι := F.val.toRingHom
  let x : F := ⟨_,hx⟩
  have ne : τ ≠ 0 := fun eq => nt (congrArg Subtype.val eq)
  have sum : HasSum (fun j => ι (f (w j)) * ι τ^j) (ι x) :=
    tail_hasSum nt small (Subtype.val : D → ℂ) w
  have fin : (Set.range (tails τ⁻¹ f w x)).Finite := by
    have st : (Set.range (tailSeries (ι τ) (ι ∘ f) w)).Finite := states
    rw [tailSeries_eq ι ne small f w sum,Set.range_comp] at st
    exact st.of_finite_image ι.injective.injOn
  refine ⟨hx,fun v hv => ?_⟩
  obtain ⟨M,hM⟩ := (fin.image v).bddAbove
  exact hasSum_of_bounded_tails (x := x) v ne hv w f
    ⟨M,fun j => hM ⟨_,Set.mem_range_self j,rfl⟩⟩

/-- Collect the three equivalent conditions and the field assertion
without placing the field assertion in the hypotheses. -/
def TailCriterion (t : ℂ) (d : ℕ → ℂ) : Prop :=
  (IsAlgebraic ℚ (digitTails t d 0) ↔ (Set.range (digitTails t d)).Finite) ∧
  ((Set.range (digitTails t d)).Finite ↔ LocallyDetermined t d) ∧
  (IsAlgebraic ℚ (digitTails t d 0) → DigitAgreement t d)

/-- **Theorem 1.1**, for finitely many finite-range algebraic words
with explicit algebraic coefficients and common lengths. -/
theorem finite_tails_simultaneous {I : Type} [Fintype I] {β : ℂ}
    (alg : IsAlgebraic ℚ β) (big : 1 < ‖β‖)
    (w : I → ℕ → ℂ) (fin : ∀ i, (Set.range (w i)).Finite)
    (digits : ∀ i j, IsAlgebraic ℚ (w i j)) (few : CommonLinear w)
    (c : I → ℂ) (hc : ∀ i, IsAlgebraic ℚ (c i)) :
    TailCriterion β⁻¹ (fun j => ∑ i, c i * w i j) := by
  let D := ⋃ i, Set.range (w i)
  let _ : Fintype D := (Set.finite_iUnion fin).fintype
  have mem (i j) : w i j ∈ D := Set.mem_iUnion.mpr ⟨i,Set.mem_range_self j⟩
  let u (i : I) (j : ℕ) : D := ⟨_,mem i j⟩
  let f (i : I) (z : D) := c i * z.val
  let d := fun j => ∑ i, c i * w i j
  have finite : (Set.range d).Finite :=
    (Set.finite_range (combine f)).subset fun _ ⟨j,h⟩ => ⟨parallel u j,h⟩
  have low : CommonLinear u := by
    obtain ⟨C,hC⟩ := few
    refine ⟨C,fun L => ?_⟩
    obtain ⟨n,hn,hp⟩ := hC L
    refine ⟨n,hn,fun i => ?_⟩
    let restrict (a : ℂ) : D := if h : a ∈ D then ⟨a,h⟩ else u i 0
    have eq : u i = restrict ∘ w i := by
      funext j
      simp only [Function.comp_apply,restrict,dite_eq_left (mem i j)]
      rfl
    rw [eq]
    exact (complexity_map _ (fin i) _ _).trans (hp i)
  have hd (i z) : IsAlgebraic ℚ (f i z) := by
    obtain ⟨j,memj⟩ := Set.mem_iUnion.mp z.property
    obtain ⟨k,eq⟩ := memj
    exact mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).mul_mem
      (mem_algebraicClosure_iff.mpr (hc i)) (mem_algebraicClosure_iff.mpr (eq ▸ digits j k)))
  have nt := inv_ne_zero (norm_pos_iff.mp (zero_lt_one.trans big))
  have sm : ‖β⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ big
  have iff' := simultaneous_tail_iff alg.inv nt sm u low f hd
  exact ⟨iff',digit_local_iff nt sm finite,fun h => digit_agreement nt sm finite (iff'.mp h)⟩

/-- The originally requested single-word theorem, specialized to the
actual complex word. No injection of an abstract alphabet is needed. -/
theorem finite_tails {β : ℂ} (alg : IsAlgebraic ℚ β) (big : 1 < ‖β‖)
    (d : ℕ → ℂ) (finite : (Set.range d).Finite) (digits : ∀ i, IsAlgebraic ℚ (d i))
    (few : LowComplexity d) : TailCriterion β⁻¹ d := by
  have low : CommonLinear (fun _ : Unit => d) := by
    obtain ⟨C,hC⟩ := few
    refine ⟨C,fun L => ?_⟩
    obtain ⟨n,hn,hp⟩ := hC L
    exact ⟨n,hn,fun _ => hp⟩
  simpa using finite_tails_simultaneous alg big (fun _ : Unit => d) (fun _ => finite)
    (fun _ => digits) low (fun _ => 1) (fun _ => isAlgebraic_one)

#print axioms digit_recurrence
#print axioms digit_local_iff
#print axioms digit_agreement
#print axioms finite_tails_simultaneous
#print axioms finite_tails
end Cobham
