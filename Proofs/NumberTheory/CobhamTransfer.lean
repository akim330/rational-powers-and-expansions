import Proofs.NumberTheory.Cobham
import Proofs.NumberTheory.ArnouxRauzy
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.SeparableDegree

/-!
# The shared reduction for morphic and Arnoux–Rauzy series

The target of the arithmetic part of the manuscript is to rule out
`Cobham.Disagreement`. A witness has a genuine convergent series at one
complex embedding and unbounded normalized tails at an expanding place.
No agreement theorem is postulated. This file constructs such witnesses
from a failure of the algebraic-base dichotomy. The Arnoux–Rauzy
application uses the same definition and the product formula.
-/

noncomputable section
namespace Cobham

open NumberField

/-- A list of blocks indexed by I is chosen at each of arbitrarily large
scales n. At this one scale it must work for all B ≤ n. The bound on
the number of blocks may depend on B, independently of the scale.
For finite I there are only finitely many templates at each B. -/
def Presented {A : Type} (w : ℕ → A) (I : Type) : Prop :=
  ∃ cost : ℕ → ℕ, ∀ cutoff : ℕ, ∃ n ≥ cutoff, ∃ blocks : I → List A,
    (∀ i, (blocks i).length ≤ n) ∧ ∀ B ≤ n, ∃ l : List I,
    l.length ≤ cost B ∧ B * n ≤ (l.flatMap blocks).length ∧ Begins w (l.flatMap blocks)

section Lists

variable {A : Type} [Fintype A]

/-- Morphic templates already work at all precisions simultaneously.
Taking their lengths supplies the cost function before the scale. -/
theorem presented_morphic {σ : A → List A} {w : ℕ → A}
    (fixed : ∀ v, Begins w v → Begins w (v.flatMap σ)) (occurs : ∀ a, ∃ i, w i = a)
    {e : A → ℂ} {μ : ℂ} (eig : Eigenweight σ e μ)
    (nz : ∃ a, e a ≠ 0) (big : 1 < ‖μ‖) : Presented w A := by
  obtain ⟨l, hl⟩ := morphic_prefixes fixed occurs eig nz big
  refine ⟨fun B => (l B).length, fun cutoff => ?_⟩
  obtain ⟨n, hn, blocks, size, parts⟩ := hl cutoff
  exact ⟨n, hn, blocks, size, fun B _ => ⟨l B, le_rfl, (parts B).2, (parts B).1⟩⟩

open ArnouxRauzy in
omit [Fintype A] in
/-- The recursive segment notation in the Arnoux–Rauzy development
gives the same initial word as the indexed prefix predicate. -/
private theorem begins_segment (w : ℕ → A) (n : ℕ) : Begins w (segment w 0 n) := by
  have get (k j i : ℕ) (hi : i < (segment w k j).length) :
      (segment w k j)[i] = w (k+i) := by
    induction j generalizing k i with
    | zero => simp [ArnouxRauzy.segment] at hi
    | succ j ih =>
      cases i with
      | zero => simp [ArnouxRauzy.segment]
      | succ i =>
        simp only [ArnouxRauzy.segment, List.getElem_cons_succ]
        rw [ih, show k+1+i = k+(i+1) by omega]
  intro i hi
  simpa using get 0 n i hi

open ArnouxRauzy in
omit [Fintype A] in
/-- At a switch use one extra letter for the possibly empty initial
fragment. The remaining 4B letters designate full substitution blocks.
A switch occurs beyond each cutoff, and marker length grows with level. -/
theorem presented_arnoux [DecidableEq A] {d w : ℕ → A} (hw : InShift d w)
    (often : ∀ b N, ∃ k ≥ N, d k = b) {a b : A} (ne : a ≠ b) :
    Presented w (Option A) := by
  refine ⟨fun B => 4*B+1, fun cutoff => ?_⟩
  obtain ⟨k, late, sw⟩ := switches d often ne cutoff
  have grows (i : ℕ) : i ≤ (marker d i).length := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have pos := (block_bounds d i (d i)).1
      rw [marker, List.length_append]
      omega
  let n := (marker d (k+2)).length + 1
  obtain ⟨R, short, parts⟩ := presentation hw k sw
  let words : Option A → List A := fun o => o.elim R (ArnouxRauzy.block d (k+2))
  refine ⟨n, late.trans ((Nat.le_add_right k 2).trans
    ((grows (k+2)).trans (Nat.le_succ _))), words, ?_, fun B hB => ?_⟩
  · rintro (_ | i)
    · exact short.le
    · exact (block_bounds d (k+2) i).2
  obtain ⟨l, size, enough, first⟩ := parts B hB
  refine ⟨none :: l.map some, by simp [size], ?_⟩
  rw [List.flatMap_cons, List.flatMap_map]
  refine ⟨enough, ?_⟩
  exact first ▸ begins_segment w _

end Lists

/-- The algebraic tail sequence starts at x. The definition uses no
convergence assumptions and so is meaningful in every completion. -/
def tails {K A : Type} [Field K] (β : K) (f : A → K) (w : ℕ → A) (x : K) : ℕ → K
  | 0 => x
  | j+1 => β * (tails β f w x j - f (w j))

/-- The exact obstruction remaining in the arithmetic argument.
All fields, codings and complex embeddings are quantified by the
constructor. The first expansion starts at exponent zero. The last
condition is failure of boundedness at some place where β expands,
with both the Archimedean and non-Archimedean cases included. -/
inductive Disagreement : Prop where
  | witness {K A I : Type} [Field K] [NumberField K] [Fintype A] [Fintype I]
      (ι : K →+* ℂ) (β x : K) (f : A → K) (w : ℕ → A)
      (presentation : Presented w I) (large : 1 < ‖ι β‖)
      (sum : HasSum (fun j => ι (f (w j)) * (ι β)⁻¹ ^ j) (ι x))
      (failure : ¬ ((∀ v : InfinitePlace K, 1 < v β →
                        ∃ C : ℝ, ∀ j, v (tails β f w x j) ≤ C) ∧
                     (∀ v : FinitePlace K, 1 < v β →
                        ∃ C : ℝ, ∀ j, v (tails β f w x j) ≤ C))) :
      Disagreement

/-- Absolute convergence is needed to identify the Lean infinite sum
with an actual series. The digit norm is bounded on the finite alphabet. -/
theorem series_summable {A : Type} [Fintype A] (w : ℕ → A) (f : A → ℂ)
    {β : ℂ} (big : 1 < ‖β‖) : Summable (fun j => f (w j) * β⁻¹ ^ j) := by
  obtain ⟨C, bound⟩ := (Set.finite_range (fun a => ‖f a‖)).bddAbove
  have small : ‖β⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ big
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg _) small).mul_left C)
  intro j
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (bound (Set.mem_range_self (w j))) (by positivity)

section Embeddings

variable {K A : Type} [Field K]

/-- Subtracting the recursions in two embeddings cancels the digits.
The resulting difference is a pure power of the common base times
the initial difference, so boundedness makes the initial values equal. -/
theorem equal_of_bounded (φ ψ : K →+* ℂ) (β x : K) (f : A → K) (w : ℕ → A)
    (base : φ β = ψ β) (digits : ∀ a, φ (f a) = ψ (f a)) (big : 1 < ‖ψ β‖)
    (bounded : ∀ v : InfinitePlace K, 1 < v β →
      ∃ C : ℝ, ∀ j, v (tails β f w x j) ≤ C) : φ x = ψ x := by
  have eq (n : ℕ) : φ (tails β f w x n) - ψ (tails β f w x n) =
      ψ β ^ n * (φ x - ψ x) := by
    induction n with
    | zero => simp [tails]
    | succ n ih =>
      rw [tails, map_mul, map_mul, map_sub, map_sub, base, digits, ← mul_sub,
        sub_sub_sub_cancel_right, ih, pow_succ']
      ring
  -- The embedding need not be continuous for the original absolute value.
  -- Each complex embedding defines its own infinite place instead.
  obtain ⟨C, hc⟩ := bounded (InfinitePlace.mk φ) (by rwa [InfinitePlace.apply, base])
  obtain ⟨D, hd⟩ := bounded (InfinitePlace.mk ψ) big
  by_contra ne
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n, large⟩ := pow_unbounded_of_one_lt ((C + D) / ‖φ x - ψ x‖) big
  have bound := (norm_sub_le (φ (tails β f w x n)) (ψ (tails β f w x n))).trans
    (add_le_add (hc n) (hd n))
  rw [eq, norm_mul, norm_pow] at bound
  exact (not_lt_of_ge bound) ((div_lt_iff₀ pos).mp large)

end Embeddings

/-- If an algebraic series lies outside the base field, the normalized
tails must be unbounded in some expanding completion. The only
number field needed is obtained by adjoining the base and the value. -/
theorem outside_field {A I : Type} [Fintype A] [Fintype I] (w : ℕ → A)
    (presentation : Presented w I) (f : A → ℤ) {β x : ℂ} (alg : IsAlgebraic ℚ β)
    (big : 1 < ‖β‖) (hx : IsAlgebraic ℚ x)
    (sum : HasSum (fun j => (f (w j) : ℂ) * β⁻¹ ^ j) x)
    (outside : x ∉ IntermediateField.adjoin ℚ {β}) : Disagreement := by
  -- Both extensions are finite because the two generators are algebraic.
  let F := IntermediateField.adjoin ℚ {β}
  let : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional alg.isIntegral
  let : NumberField F := NumberField.of_module_finite ℚ F
  let E := IntermediateField.adjoin F {x}
  let : FiniteDimensional F E :=
    IntermediateField.adjoin.finiteDimensional (hx.tower_top F).isIntegral
  let : NumberField E := NumberField.of_module_finite F E
  let b : F := ⟨β, IntermediateField.mem_adjoin_simple_self ℚ β⟩
  let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self F x⟩
  let ι := E.val
  refine Disagreement.witness ι.toRingHom (algebraMap F E b) y
    (fun a => (f a : E)) w presentation ?_ ?_ ?_
  · change 1 < ‖ι (algebraMap F E b)‖
    rw [ι.commutes]
    exact big
  · simp only [map_intCast]
    exact sum
  intro all
  -- If all expanding places were bounded, the generator would have
  -- the same value under every F-embedding. Separability counts those
  -- embeddings by the degree, so the extension would be trivial.
  have unique (φ : E →ₐ[F] ℂ) : φ = ι := by
    apply IntermediateField.adjoin_algHom_ext F
    intro z hz
    obtain rfl : z = x := Set.mem_singleton_iff.mp hz
    exact equal_of_bounded φ.toRingHom ι.toRingHom (algebraMap F E b) y
      (fun a => (f a : E)) w ((φ.commutes b).trans (ι.commutes b).symm)
      (fun a => by simp) big all.1
  have dim : Module.finrank F E = 1 := by
    rw [← AlgHom.card F E ℂ]
    exact Fintype.card_eq_one_iff.mpr ⟨ι, unique⟩
  have trivial : E = ⊥ := IntermediateField.finrank_eq_one_iff.mp dim
  have mem : x ∈ E := IntermediateField.mem_adjoin_simple_self F x
  rw [trivial, IntermediateField.mem_bot] at mem
  obtain ⟨z, hz⟩ := mem
  exact outside (hz ▸ z.property)

/-- The exact negation of the integer-coded dichotomy supplies the
arithmetic obstruction. The growing eigenvalue refers to the incidence
matrix on letters that actually occur in w. -/
theorem morphic_obstruction {A : Type} [Fintype A] {σ : A → List A} {w : ℕ → A}
    (fixed : ∀ v, Begins w v → Begins w (v.flatMap σ)) (occurs : ∀ a, ∃ i, w i = a)
    {e : A → ℂ} {μ : ℂ} (eig : Eigenweight σ e μ)
    (nz : ∃ a, e a ≠ 0) (growth : 1 < ‖μ‖)
    (f : A → ℤ) {β : ℂ} (alg : IsAlgebraic ℚ β) (big : 1 < ‖β‖)
    (failure : let x := ∑' j : ℕ, (f (w j) : ℂ) * β⁻¹ ^ j
               ¬ (x ∈ IntermediateField.adjoin ℚ {β} ∨ Transcendental ℚ x)) :
    Disagreement := by
  have bad := not_or.mp failure
  exact outside_field w (presented_morphic fixed occurs eig nz growth) f alg big
    (not_not.mp bad.2) (series_summable w (fun a => (f a : ℂ)) big).hasSum bad.1

#print axioms presented_morphic
#print axioms presented_arnoux
#print axioms series_summable
#print axioms equal_of_bounded
#print axioms outside_field
#print axioms morphic_obstruction

end Cobham
