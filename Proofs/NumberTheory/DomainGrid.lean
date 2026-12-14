import Proofs.NumberTheory.EFCover
import Proofs.NumberTheory.RecordGrid

/-!
# Counting sampled approximation domains with varying weights

We apply the simultaneous interval theorem to the image of the
actual sample set under the weights map. No bound on the number of
different weights is needed. Each exceptional subspace receives at
most two points when the indicated three-point exclusion holds.
-/
noncomputable section
namespace CriticalArc.Records
open Finset NumberField NumberField.FormSystem Module
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  [Nontrivial ι] [DecidableEq ι]

/-- Keep both the determinant condition and the form height in the
statement. This permits forms depending on the record, as long as
they are fixed across the sampled scales of that record. -/
theorem domain_grid_count
    (S : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (inf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (fin : ∀ v ∈ S, LinearIndependent K (L v.1))
    (A : Finset ℕ) (X : ℕ → ι → K) (Q : ℕ → ℝ) (c : ℕ → AbsoluteValue K ℝ → ι → ℝ)
    {ε D X₀ : ℝ} (ep : 0 < ε) (upper : ε ≤ 4 * Fintype.card ι * D)
    (saving : ∀ i ∈ A, approxWeight S (c i) ≤ -ε)
    (budget : ∀ i ∈ A, (Fintype.card (InfinitePlace K) + S.card) * approxAbsWeight S (c i) ≤ D)
    {s R : ℕ} (count : formCount S L ≤ s) (forms : s + Fintype.card ι ≤ R)
    (places : Fintype.card (InfinitePlace K) + S.card ≤ R ^ Fintype.card ι)
    (threshold : domainThreshold (Fintype.card ι) (finrank ℚ K) s ε D (formLogHeight S L) ≤ X₀)
    (large : ∀ i ∈ A, 1 < Q i ∧ X₀ ≤ Real.log (Q i))
    (localBounds : ∀ i ∈ A, X i ∈ approxDomain S L (c i) (Q i))
    (sep : ∀ i ∈ A, ∀ j ∈ A, i < j →
      cutRatio R (domainDelta (Fintype.card ι) ε D)*Real.log (Q i) ≤ Real.log (Q j))
    (sparse : ∀ V : Submodule K (ι → K), V ≠ ⊤ → ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A,
      i < j → j < k → X i ∈ V → X j ∈ V → X k ∈ V → False) :
    let n := Fintype.card ι
    let t := Fintype.card (InfinitePlace K) + S.card
    let δ := domainDelta n ε D
    (A.card : ℝ) ≤ familyCount n t *
      (2 + ((n ^ n) ^ t : ℕ) * (60 * n * (n+3) * chainBound n R δ)) := by
  intro n t δ
  have hn : 2 ≤ n := Fintype.one_lt_card
  have hr : 2 ≤ R := hn.trans ((Nat.le_add_left n s).trans forms)
  have den : 0 < 4 * (n : ℝ) * D := ep.trans_le upper
  have dp : 0 < δ := div_pos ep den
  have du : δ ≤ 1 := (div_le_one den).mpr upper
  obtain ⟨spaces,hs,proper,cuts,hc,_,cover⟩ :=
    exists_forall_mem_interval_approxDomain_ef_family inf fin (c '' (↑A : Set ℕ)) ep
      (by rintro _ ⟨i,hi,rfl⟩; exact saving i hi) upper
      (by rintro _ ⟨i,hi,rfl⟩; exact budget i hi) count forms places threshold
  have card : A.card ≤ spaces.card*2 + cuts.card := by
    refine cover_count A spaces cuts (fun V i => X i ∈ V) (fun i => Real.log (Q i))
      (zero_le_one.trans (one_lt_cutRatio hr dp du).le) sep
      (fun V hv => sparse V (proper V hv)) ?_
    intro i hi
    rcases cover (c i) ⟨i,hi,rfl⟩ _ (large i hi).1 (large i hi).2 with ⟨V,hv,h⟩|h
    · exact Or.inl ⟨V,hv,h (localBounds i hi)⟩
    · exact Or.inr h
  have first : A.card ≤ familyCount n t * 2 +
      familyCount n t * ((n^n)^t * intervalCount n R δ) :=
    card.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hs) hc)
  rw [← Nat.mul_add] at first
  have cast := Nat.cast_le (α := ℝ) |>.mpr first
  push_cast at cast ⊢
  apply cast.trans
  gcongr
  exact intervalCount_le hn hr dp du

#print axioms NumberField.FormSystem.exists_intervals_cover_family
#print axioms NumberField.exists_forall_mem_interval_approxDomain_ef_family
#print axioms NumberField.FormSystem.intervalCount_le
#print axioms domain_grid_count
end CriticalArc.Records
