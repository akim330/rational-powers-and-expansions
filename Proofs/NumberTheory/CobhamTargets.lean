import Proofs.NumberTheory.ArnouxTransfer
import Proofs.NumberTheory.CobhamSeparation
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Exact statements and the common remaining obligation

The three definitions below are the goals from the manuscript. The
last theorem in this file reduces *any* failure to the same arithmetic
configuration. It does not assert that this configuration is impossible.
There are no postulates for the Subspace Theorem or the separation step.
-/

namespace Cobham
open ArnouxRauzy

/-- The integer-coded statement for a fixed point on its occurring
alphabet. In finite dimension, spectral radius greater than one means
there is some eigenvalue μ of norm greater than one. We quantify over
its nonzero eigenvector e directly. A fixed point is described by its
prefixes. Growth ensures that the substituted prefixes exhaust the word.
The power at the first letter is zero. -/
def GeneralizedCobham : Prop :=
  ∀ {A : Type} [Fintype A] {σ : A → List A} {w : ℕ → A},
    (∀ v, Begins w v → Begins w (v.flatMap σ)) → (∀ a, ∃ i, w i = a) →
    ∀ {e : A → ℂ} {μ : ℂ}, Eigenweight σ e μ → (∃ a, e a ≠ 0) → 1 < ‖μ‖ →
    ∀ (f : A → ℤ) {β : ℂ}, IsAlgebraic ℚ β → 1 < ‖β‖ →
      let x := ∑' j : ℕ, (f (w j) : ℂ) * β⁻¹ ^ j
      x ∈ IntermediateField.adjoin ℚ {β} ∨ Transcendental ℚ x

/-- The strengthened Arnoux–Rauzy target. Nonconstant codings require
at least two symbols, but are allowed to identify some symbols.
The language condition ranges over all shifts, with unbounded gaps
permitted between uses of a directive letter. -/
def ArnouxTranscendence : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] {d w : ℕ → A},
    InShift d w → (∀ b N, ∃ k ≥ N, d k = b) →
    ∀ f : A → ℂ, (∀ a, IsAlgebraic ℚ (f a)) → (∃ a b, f a ≠ f b) →
    ∀ {β : ℂ}, IsAlgebraic ℚ β → 1 < ‖β‖ →
      Transcendental ℚ (∑' j : ℕ, f (w j) * β⁻¹ ^ j)

/-- One geometric subseries per letter, retaining the exponent at
each original occurrence in the full word. -/
noncomputable def letterSeries {A : Type} [DecidableEq A] (w : ℕ → A) (β : ℂ) (a : A) : ℂ :=
  ∑' j : ℕ, (if w j = a then (1 : ℂ) else 0) * β⁻¹ ^ j

/-- Linear independence over the algebraic numbers, without adding 1
to the family. Adjoining 1 would introduce the geometric-sum relation. -/
def LetterIndependence : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] {d w : ℕ → A},
    InShift d w → (∀ b N, ∃ k ≥ N, d k = b) →
    ∀ {β : ℂ}, IsAlgebraic ℚ β → 1 < ‖β‖ →
      LinearIndependent (algebraicClosure ℚ ℂ) (letterSeries w β)

/-- The finite sum over letters can be exchanged with the convergent
series because every indicator series converges absolutely. At each
position the unique selected coefficient is the code of its letter. -/
theorem letter_sum {A : Type} [Fintype A] [DecidableEq A] (w : ℕ → A)
    {β : ℂ} (big : 1 < ‖β‖) (f : A → algebraicClosure ℚ ℂ) :
    (∑ a, f a • letterSeries w β a) =
      ∑' j : ℕ, (f (w j) : ℂ) * β⁻¹ ^ j := by
  let entry (a : A) (j : ℕ) :=
    (f a : ℂ) * ((if w j = a then (1 : ℂ) else 0) * β⁻¹ ^ j)
  have each (a : A) : Summable (entry a) :=
    (series_summable w (fun b => if b = a then (1 : ℂ) else 0) big).mul_left _
  calc
    _ = ∑ a, ∑' j, entry a j := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [Algebra.smul_def, entry, letterSeries, tsum_mul_left]
      rfl
    _ = ∑' j, ∑ a, entry a j :=
      (Summable.tsum_finsetSum (f := entry) (fun a _ => each a)).symm
    _ = _ := by
      apply tsum_congr
      intro j
      rw [Finset.sum_eq_single_of_mem (w j) (Finset.mem_univ _)]
      · simp [entry]
      · intro a _ ha
        simp [entry, Ne.symm ha]

/-- A nonconstant relation would yield an algebraic series of value
zero. In a constant relation the geometric sum is nonzero, so the
common coefficient must vanish. This proves the corollary reduction
without assuming a linear independence criterion. -/
theorem independence_of_transcendence (goal : ArnouxTranscendence) : LetterIndependence := by
  intro A _ _ d w hw often β alg big
  refine Fintype.linearIndependent_iff.mpr ?_
  intro f relation a
  rw [letter_sum w big f] at relation
  by_cases diff : ∃ b c, (f b : ℂ) ≠ (f c : ℂ)
  · have transc := goal hw often (fun i => (f i : ℂ))
      (fun i => mem_algebraicClosure_iff.mp (f i).property) diff alg big
    rw [relation] at transc
    exact (transc (mem_algebraicClosure_iff.mp (zero_mem (algebraicClosure ℚ ℂ)))).elim
  · push Not at diff
    have small : ‖β⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ big
    have ne : 1 - β⁻¹ ≠ 0 := by
      intro bad
      rw [← sub_eq_zero.mp bad, norm_one] at small
      exact lt_irrefl _ small
    have constant : (∑' j : ℕ, (f a : ℂ) * β⁻¹ ^ j) = 0 :=
      (tsum_congr fun j => congrArg (fun y : ℂ => y * β⁻¹ ^ j) (diff a (w j))).trans relation
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one small] at constant
    exact Subtype.ext ((mul_eq_zero.mp constant).resolve_right (inv_ne_zero ne))

/-- The single common obstruction, obtained from a failure of any of
the three conclusions with their full quantifiers. Its definition has
only finite lists, height and integrality bounds, and local inequalities.
Proving its negation would close all three targets by contraposition. -/
theorem joint_reduction (bad : ¬ (GeneralizedCobham ∧ ArnouxTranscendence ∧ LetterIndependence)) :
    SeparatedPrefixes := by
  apply separation
  by_contra no
  have first : GeneralizedCobham := by
    intro A _ σ w fixed occurs e μ eig nz growth f β alg big
    exact by_contra fun failure => no (morphic_obstruction fixed occurs eig nz growth f alg big failure)
  have second : ArnouxTranscendence := by
    intro A _ _ d w hw often f digits diff β alg big
    exact by_contra fun failure => no (arnoux_obstruction hw often f digits diff alg big failure)
  exact bad ⟨first, second, independence_of_transcendence second⟩

#print axioms letter_sum
#print axioms independence_of_transcendence
#print axioms joint_reduction

end Cobham
