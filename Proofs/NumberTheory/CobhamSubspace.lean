import Proofs.NumberTheory.CobhamNormalize

/-!
# The exact Subspace Theorem input

This file proves a reduction, not the external number-field theorem.
The proposition below spells out its product and quantifiers so the
boundary can be checked without any new axiom, library or version pin.

The comparison is with NumberField.exists_finset_submodule_of_approxProd_le
in rwst/Subspace-Theorems, revision e345643c2531c6902c38d316c3490f5b55b182cc,
DiophantineApproximation/SubspaceTheorem.lean. We need only small types.
The absolute value extension is the identity and the coefficient field
is the number field itself. In particular, the algebra map appearing
inside each form is the identity. All infinite places are used here.
-/

namespace Cobham
open Filter NumberField Height Module
open scoped Classical

/-- The number-field Subspace Theorem over the coefficient field K.
For every choice of places and independent forms and every positive ε,
a single finite family of proper subspaces covers all qualifying points.
This is a definition of the input statement. It provides no proof of it. -/
def NumberFieldSubspace : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {I : Type} [Fintype I] [Nontrivial I]
    (A : Finset (InfinitePlace K)) (S : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → I → Dual K (I → K)),
    (∀ v ∈ A, LinearIndependent K (L v.val)) →
    (∀ v ∈ S, LinearIndependent K (L v.val)) →
    ∀ {ε : ℝ}, 0 < ε →
      ∃ T : Finset (Submodule K (I → K)), (∀ P ∈ T, P ≠ ⊤) ∧
        ∀ x : I → K, x ≠ 0 →
          (∏ v ∈ A, (∏ i, v.val (L v.val i (fun j => algebraMap K K (x j))) /
            ⨆ j, v (x j)) ^ v.mult) *
          (∏ v ∈ S, ∏ i, v.val (L v.val i (fun j => algebraMap K K (x j))) /
            ⨆ j, v (x j)) ≤ mulHeight x ^ (-(Fintype.card I : ℝ) - ε) →
          ∃ P ∈ T, x ∈ P

/-- The local approximation product really is the expression displayed
in the input with every infinite place selected. The definitional proof
also checks the placement of the powers, product and local denominator. -/
theorem approximation_formula {K I : Type} [Field K] [NumberField K] [Fintype I]
    (S : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → I → Dual K (I → K)) (x : I → K) :
    approximation S L x =
      (∏ v : InfinitePlace K, (∏ i, v.val (L v.val i (fun j => algebraMap K K (x j))) /
        ⨆ j, v (x j)) ^ v.mult) *
      (∏ v ∈ S, ∏ i, v.val (L v.val i (fun j => algebraMap K K (x j))) /
        ⨆ j, v (x j)) := rfl

/-- A prepared configuration contradicts the number-field theorem.
The positive ε and the forms are fixed before obtaining the cover.
Intersect the set of good indices with the set where *every* subspace
in that particular cover is avoided, then take one index. -/
theorem prepared_refutes_subspace (bad : PreparedForms) : ¬ NumberFieldSubspace := by
  intro cover
  obtain ⟨K, J, field, nf, fj, r, ⟨s⟩⟩ := savings_of_prepared bad
  obtain ⟨B⟩ := choose_boxes s
  let _ := B.dimension
  obtain ⟨ε, pos, small⟩ := B.approximation_bound
  obtain ⟨T, proper, contains⟩ := cover Finset.univ s.S B.forms
    (fun _ _ => B.forms_independent _) (fun _ _ => B.forms_independent _) pos
  obtain ⟨n, ⟨ne, bound⟩, avoid⟩ := (small.and (B.avoid T proper)).exists
  rw [approximation_formula] at bound
  obtain ⟨P, mem, inside⟩ := contains _ ne bound
  exact avoid P mem inside

/-- The unconditional reduction. A failure of even one target would
disprove the explicitly stated number-field Subspace Theorem. -/
theorem subspace_reduction
    (bad : ¬ (GeneralizedCobham ∧ ArnouxTranscendence ∧ LetterIndependence)) :
    ¬ NumberFieldSubspace :=
  prepared_refutes_subspace (prepared_reduction bad)

/-- The implication in the forward direction, with the unresolved
external input visible in the theorem's type. There is no implicit
instance or postulate supplying this input. -/
theorem targets_of_subspace : NumberFieldSubspace →
    GeneralizedCobham ∧ ArnouxTranscendence ∧ LetterIndependence :=
  fun cover => by_contra fun bad => subspace_reduction bad cover

#print axioms approximation_formula
#print axioms prepared_refutes_subspace
#print axioms subspace_reduction
#print axioms targets_of_subspace

end Cobham
