import Proofs.NumberTheory.CobhamAlgebraic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# The published questions in matrix and numerical digit notation

These corollaries eliminate the explicit eigenvector from the Cobham
hypothesis and specialize the Arnoux–Rauzy theorem to identity coding
on {0, …, d}. Both series include the term at exponent zero.
-/

namespace Cobham
open Module

variable {A : Type} [Fintype A] [DecidableEq A]

/-- The row indexed by a counts each letter in the image of a.
This orientation turns evaluation by letter weights into matrix times
column vector, including for an empty image. -/
noncomputable def incidence (σ : A → List A) : Matrix A A ℂ :=
  Matrix.of fun a b => ((σ a).count b : ℂ)

/-- Group a finite sum of weights by the letter that contributed them. -/
theorem count_weight (w : List A) (e : A → ℂ) :
    (∑ a, (w.count a : ℂ) * e a) = (w.map e).sum := by
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [List.count_cons, Nat.cast_add, add_mul, Finset.sum_add_distrib, ih,
      List.map_cons, List.sum_cons]
    simp [ite_mul, add_comm]

/-- Mathlib's spectral radius is a supremum. If it exceeds 1,
one eigenvalue has modulus greater than 1. The associated nonzero
vector has precisely the substitution law required by the proof. -/
theorem eigenweight_of_radius (σ : A → List A)
    (growth : 1 < spectralRadius ℂ (incidence σ)) :
    ∃ (e : A → ℂ) (μ : ℂ), Eigenweight σ e μ ∧ (∃ a, e a ≠ 0) ∧ 1 < ‖μ‖ := by
  rw [spectralRadius_eq_of_unital] at growth
  obtain ⟨μ, h⟩ := lt_iSup_iff.mp growth
  obtain ⟨mem, big⟩ := lt_iSup_iff.mp h
  rw [← Matrix.spectrum_toLin'] at mem
  obtain ⟨e, he⟩ := (End.HasEigenvalue.of_mem_spectrum mem).exists_hasEigenvector
  refine ⟨e, μ, ?_, Function.ne_iff.mp he.2, ?_⟩
  · intro a
    rw [← count_weight]
    exact congrFun he.apply_eq_smul a
  · have hn : 1 < ‖μ‖₊ := by exact_mod_cast big
    exact_mod_cast hn

/-- Cobham's algebraic-base dichotomy for integer-coded fixed points
with exponential incidence growth. All letters of A occur in the word.
A substituted initial segment is again an initial segment. The growth
condition guarantees these images exhaust the infinite word. -/
theorem spectral_cobham {σ : A → List A} {w : ℕ → A}
    (fixed : ∀ v, Begins w v → Begins w (v.flatMap σ)) (occurs : ∀ a, ∃ i, w i = a)
    (growth : 1 < spectralRadius ℂ (incidence σ)) (f : A → ℤ)
    {β : ℂ} (alg : IsAlgebraic ℚ β) (big : 1 < ‖β‖) :
    let x := ∑' j : ℕ, (f (w j) : ℂ) * β⁻¹ ^ j
    x ∈ IntermediateField.adjoin ℚ {β} ∨ Transcendental ℚ x := by
  obtain ⟨e, μ, law, nz, high⟩ := eigenweight_of_radius σ growth
  exact generalized_cobham fixed occurs law nz high f alg big

/-- Identity coding for Seo and Steiner's question. The positive d
gives two distinct numerical symbols, including in the binary case. -/
theorem arnoux_digits {d : ℕ} (hd : 1 ≤ d) {u w : ℕ → Fin (d+1)}
    (word : ArnouxRauzy.InShift u w) (often : ∀ b N, ∃ k ≥ N, u k = b)
    {β : ℂ} (alg : IsAlgebraic ℚ β) (big : 1 < ‖β‖) :
    Transcendental ℚ (∑' j : ℕ, ((w j).val : ℂ) * β⁻¹ ^ j) := by
  refine arnoux_transcendence word often (fun a => (a.val : ℂ)) ?_ ?_ alg big
  · intro a
    exact isAlgebraic_natCast (R := ℚ) a.val
  · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩

#print axioms count_weight
#print axioms eigenweight_of_radius
#print axioms spectral_cobham
#print axioms arnoux_digits

end Cobham
