import Proofs.NumberTheory.CommonCuts
import Proofs.NumberTheory.TailConsequences

/-!
# Finite tails at common low-complexity scales

The main theorem is stated directly for complex series. The common
scales need only be unbounded, and there is no condition on gaps
between consecutive good lengths. The field conclusion uses the
actual sums of digits, allowing zero coefficients and cancellation.
-/
noncomputable section
namespace Cobham
open Filter NumberField
open scoped Classical

variable {I A K : Type} [Fintype I] [Fintype A] [Field K]

/-- An unbounded sequence with bounded complexity ratios, with a
single constant and common lengths for the family. -/
def CommonLinear (w : I → ℕ → A) : Prop :=
  ∃ C : ℕ, ∀ L : ℕ, ∃ n ≥ L, ∀ i, complexity (w i) n ≤ C*n

/-- This is the one-word version of finite liminf. The natural-number
bound avoids any convention for division at the empty block. -/
def LowComplexity (w : ℕ → A) : Prop :=
  ∃ C : ℕ, ∀ L : ℕ, ∃ n ≥ L, complexity w n ≤ C*n

omit [Fintype I] in
/-- Rescale by a factor of three to leave space for the window and
the choice of vertex length. Monotonicity allows rounding down. -/
theorem working_scales {w : I → ℕ → A} (few : CommonLinear w) :
    ∃ C N, commonScales w C N := by
  obtain ⟨c,h⟩ := few
  choose m hm good using fun k => h (3*(k+1))
  refine ⟨c*5,fun k => m k / 3,fun k => by change k+1 ≤ m k/3; have := hm k; omega,fun i k => ?_⟩
  have := hm k
  refine (complexity_mono (w i) (by omega : 3*(m k/3) ≤ m k)).trans ((good k i).trans ?_)
  rw [mul_assoc]
  exact Nat.mul_le_mul_left c (by omega : m k ≤ 5*(m k/3))

/-- Every parallel block is reconstructed from the tuple of its
projections. The projections need not occur independently. -/
theorem parallel_count (w : I → ℕ → A) (n : ℕ) :
    complexity (parallel w) n ≤ ∏ i, complexity (w i) n := by
  let X (i : I) := Set.range (factorAt (w i) n)
  let join (p : ∀ i, ↥(X i)) (r : Fin n) (i : I) := (p i).val r
  have sub : Set.range (factorAt (parallel w) n) ⊆ Set.range join := by
    rintro _ ⟨j,rfl⟩
    exact ⟨fun i => ⟨_,Set.mem_range_self j⟩,rfl⟩
  refine (Set.ncard_le_ncard sub).trans ?_
  rw [← Set.image_univ]
  refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_pi]
  exact le_of_eq (Finset.prod_congr rfl fun i _ => by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]; rfl)

/-- Combine the two-place theorem and the product formula over any
number field containing the digits, the base and the value. -/
theorem finite_parallel [NumberField K] (ι : K →+* ℂ) {t x : K} (nt : t ≠ 0)
    (small : ‖ι t‖ < 1) (w : I → ℕ → A) (f : I → A → K) (few : CommonLinear w)
    (sum : HasSum (fun j => ι (combine f (parallel w j)) * ι t ^ j) (ι x)) :
    (Set.range (tailSeries (ι t) (ι ∘ combine f) (parallel w))).Finite := by
  rw [tailSeries_eq ι nt small _ _ sum,Set.range_comp]
  apply Set.Finite.image
  obtain ⟨C,N,good⟩ := working_scales few
  let v := InfinitePlace.mk ι
  have big : 1 < v t⁻¹ := by
    rw [map_inv₀]
    exact (one_lt_inv₀ (v.val.pos_iff.mpr nt)).mpr small
  have atPlace (u : AbsoluteValue K ℝ) (hu : IsPlace u) (large : 1 < u t⁻¹) :
      ∃ M : ℝ, ∀ j, u (tails t⁻¹ (combine f) (parallel w) x j) ≤ M := by
    rw [map_inv₀] at large
    exact common_tails_bounded ι nt small w f good sum u hu
      ((one_lt_inv₀ (u.pos_iff.mpr nt)).mp large)
  obtain ⟨c,hc⟩ := few
  refine finite_tails_of_places (w := parallel w) (f := combine f) (fun _ => rfl) v big
    (fun u => atPlace u.val (.inl ⟨u,rfl⟩)) (fun u => atPlace u.val (.inr ⟨u,rfl⟩))
    (c ^ Fintype.card I) (Fintype.card I) ?_
  intro L
  obtain ⟨n,hn,bound⟩ := hc L
  refine ⟨n,hn,(parallel_count w n).trans ?_⟩
  rw [← mul_pow,← Finset.card_univ,← Finset.prod_const]
  exact Finset.prod_le_prod fun i _ => bound i

/-- The complex convention of the note. The sum starts at exponent
zero, so for the greedy application it will equal β times the input. -/
theorem tail_hasSum {t : ℂ} (nt : t ≠ 0) (small : ‖t‖ < 1) (f : A → ℂ) (w : ℕ → A) :
    HasSum (fun j => f (w j) * t^j) (tailSeries t f w 0) := by
  have big : 1 < ‖t⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr nt)).mpr small
  simpa [tailSeries] using (series_summable w f big).hasSum

/-- Identify all actual tails with the recurrence, over ℂ itself. -/
theorem tail_recurrence {t : ℂ} (nt : t ≠ 0) (small : ‖t‖ < 1) (f : A → ℂ) (w : ℕ → A) :
    tailSeries t f w = tails t⁻¹ f w (tailSeries t f w 0) :=
  tailSeries_eq (RingHom.id ℂ) nt small f w (x := tailSeries t f w 0)
    (tail_hasSum nt small f w)

/-- Recover the original sum in the field of the actual digits.
This direction does not use complexity. -/
theorem tail_field {t : ℂ} (nt : t ≠ 0) (small : ‖t‖ < 1) (f : A → ℂ) (w : ℕ → A)
    (fin : (Set.range (tailSeries t f w)).Finite) :
    tailSeries t f w 0 ∈ IntermediateField.adjoin ℚ (insert t (Set.range (f ∘ w))) := by
  rw [tail_recurrence nt small f w] at fin
  exact field_of_finite_tails nt small f w fin

/-- **Theorem 1.1, simultaneous series.** Arbitrary algebraic
codings may include the scalar coefficient of each component. -/
theorem simultaneous_tail_iff {t : ℂ} (alg : IsAlgebraic ℚ t)
    (nt : t ≠ 0) (small : ‖t‖ < 1) (w : I → ℕ → A) (few : CommonLinear w)
    (f : I → A → ℂ) (hd : ∀ i a, IsAlgebraic ℚ (f i a)) :
    IsAlgebraic ℚ (tailSeries t (combine f) (parallel w) 0) ↔
      (Set.range (tailSeries t (combine f) (parallel w))).Finite := by
  let x := tailSeries t (combine f) (parallel w) 0
  constructor
  · intro hx
    -- Adjoin the putative algebraic sum even if the component sums
    -- themselves are transcendental. Only the combined sum is needed.
    let D := insert x (Set.range (Function.uncurry f))
    let E := IntermediateField.adjoin ℚ (insert t D)
    have fd : D.Finite := (Set.finite_range _).insert _
    have all (z) (hz : z ∈ D) : IsAlgebraic ℚ z := by
      rcases hz with rfl | ⟨⟨i,a⟩,rfl⟩
      · exact hx
      · exact hd i a
    let _ : NumberField E := generatedField t D alg fd all
    let τ : E := ⟨t,IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)⟩
    let y : E := ⟨x,IntermediateField.subset_adjoin ℚ _
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩
    let g (i : I) (a : A) : E := ⟨f i a,IntermediateField.subset_adjoin ℚ _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (i,a))))⟩
    let ι := E.val.toRingHom
    have e : ι ∘ combine g = combine f := by
      funext a
      simp only [Function.comp_apply,combine,map_sum]
      rfl
    have sum : HasSum (fun j => ι (combine g (parallel w j)) * ι τ ^ j) (ι y) := by
      have h := tail_hasSum nt small (combine f) (parallel w)
      change HasSum (fun j => combine f (parallel w j) * t ^ j) x at h
      rw [← e] at h
      exact h
    have fin := finite_parallel ι (t := τ) (fun h => nt (congrArg Subtype.val h)) small w g few sum
    rw [e] at fin
    exact fin
  · intro fin
    have mem := tail_field nt small _ _ fin
    apply mem_algebraicClosure_iff.mp
    refine IntermediateField.adjoin_le_iff.mpr ?_ mem
    rintro a (rfl | ⟨j,rfl⟩)
    · exact mem_algebraicClosure_iff.mpr alg
    · exact (algebraicClosure ℚ ℂ).sum_mem fun i _ =>
        mem_algebraicClosure_iff.mpr (hd i (w i j))

/-- **Single-word criterion.** No compression, height, field,
recurrence, growth or local convergence hypothesis is left over. -/
theorem finite_tail_iff {β : ℂ} (alg : IsAlgebraic ℚ β) (big : 1 < ‖β‖)
    (w : ℕ → A) (few : LowComplexity w) (f : A → ℂ) (hd : ∀ a, IsAlgebraic ℚ (f a)) :
    IsAlgebraic ℚ (tailSeries β⁻¹ f w 0) ↔ (Set.range (tailSeries β⁻¹ f w)).Finite := by
  have nt := inv_ne_zero (norm_pos_iff.mp (zero_lt_one.trans big))
  have small : ‖β⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ big
  have low : CommonLinear (fun _ : Unit => w) := by
    obtain ⟨C,h⟩ := few
    refine ⟨C,fun L => ?_⟩
    obtain ⟨n,hn,p⟩ := h L
    exact ⟨n,hn,fun _ => p⟩
  have h := simultaneous_tail_iff alg.inv nt small _ low (fun _ => f) (fun _ => hd)
  have eq : tailSeries β⁻¹ (combine (fun _ : Unit => f)) (parallel fun _ : Unit => w) =
      tailSeries β⁻¹ f w := by
    funext j
    simp [tailSeries,combine,parallel]
  rwa [eq] at h

#print axioms working_scales
#print axioms parallel_count
#print axioms finite_parallel
#print axioms tail_hasSum
#print axioms tail_recurrence
#print axioms tail_field
#print axioms simultaneous_tail_iff
#print axioms finite_tail_iff
end Cobham
