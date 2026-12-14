import Proofs.NumberTheory.CobhamTransfer
import Proofs.NumberTheory.ArnouxPlaces

/-!
# Reduction of the Arnoux–Rauzy question to the same arithmetic obstruction

An algebraic value and finitely many algebraic letters generate a number
field together with the base. Its inclusion in ℂ provides the original
place. If all expanding places had bounded tails, the product formula
and substitution argument would force the coding to be constant.
-/

namespace Cobham

open NumberField ArnouxRauzy

/-- The negation of transcendence gives the same number-field witness
as in the morphic case. The distinct output values guarantee both that
the alphabet is nontrivial and that the directive switches arbitrarily
late. No injectivity of the coding is needed. -/
theorem arnoux_obstruction {A : Type} [Fintype A] [DecidableEq A]
    {d w : ℕ → A} (hw : InShift d w) (often : ∀ b N, ∃ k ≥ N, d k = b)
    (f : A → ℂ) (digits : ∀ a, IsAlgebraic ℚ (f a))
    (nonconstant : ∃ a b, f a ≠ f b)
    {β : ℂ} (alg : IsAlgebraic ℚ β) (big : 1 < ‖β‖)
    (failure : ¬ Transcendental ℚ (∑' j : ℕ, f (w j) * β⁻¹ ^ j)) :
    Disagreement := by
  classical
  let x := ∑' j : ℕ, f (w j) * β⁻¹ ^ j
  have hx : IsAlgebraic ℚ x := not_not.mp failure
  -- Insert the base and series value into the finite set of digit values.
  -- The finiteness proof also covers repeated and zero digits.
  let S := insert β (insert x (Set.range f))
  have fs : S.Finite := ((Set.finite_range f).insert x).insert β
  have integrality : ∀ z ∈ S, IsIntegral ℚ z := by
    intro z hz
    rcases hz with rfl | rfl | ⟨a, rfl⟩
    · exact alg.isIntegral
    · exact hx.isIntegral
    · exact (digits a).isIntegral
  let E := IntermediateField.adjoin ℚ S
  let : Finite S := fs
  let : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin integrality
  let : NumberField E := NumberField.of_module_finite ℚ E
  -- The inclusion of E sends each of these lifts back to its definition.
  let ι := E.val.toRingHom
  let b : E := ⟨β, IntermediateField.subset_adjoin ℚ S (Set.mem_insert _ _)⟩
  let y : E := ⟨x, IntermediateField.subset_adjoin ℚ S (by simp [S])⟩
  let g : A → E := fun a => ⟨f a, IntermediateField.subset_adjoin ℚ S (by simp [S])⟩
  obtain ⟨a, c, diff⟩ := nonconstant
  have present := presented_arnoux hw often (fun eq : a = c => diff (congrArg f eq))
  refine Disagreement.witness ι b y g w present big (series_summable w f big).hasSum ?_
  rintro ⟨arch, finite⟩
  have all := constant_of_places hw often g b (tails b g w y)
    (fun _ => rfl) (InfinitePlace.mk ι) big arch finite
  exact diff (congrArg ι (all a c))

#print axioms arnoux_obstruction

end Cobham
