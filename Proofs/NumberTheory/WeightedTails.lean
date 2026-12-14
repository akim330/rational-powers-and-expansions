import Proofs.NumberTheory.GreedyComplexity

/-!
# Linear combinations with explicit coefficients

The components can use different finite subsets of the same ambient
type. Restrict to the union before using the parallel-word theorem.
The resulting statement refers to a sum of actual series at each
offset, with no additional hypothesis on individual values.
-/
noncomputable section
namespace Cobham
open scoped Classical
variable {I A : Type} [Fintype I]

/-- A geometric majorant gives absolute convergence with a finite
actual digit range, even when the ambient type is infinite. -/
theorem finite_summable {β : ℂ} (big : 1 < ‖β‖) (w : ℕ → A)
    (fin : (Set.range w).Finite) (f : A → ℂ) (j : ℕ) :
    Summable (fun k => f (w (j+k)) * β⁻¹ ^ k) := by
  obtain ⟨M,hM⟩ := (fin.image (fun a => ‖f a‖)).bddAbove
  have small : ‖β⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ big
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg _) small).mul_left M)
  intro k
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right (hM ⟨_,Set.mem_range_self (j+k),rfl⟩) (by positivity)

/-- Exchange the finite sum and the absolutely convergent series.
The independent algebraic coefficients can be zero. -/
theorem weighted_sum {β : ℂ} (big : 1 < ‖β‖) (w : I → ℕ → A)
    (fin : ∀ i, (Set.range (w i)).Finite) (f : I → A → ℂ) (c : I → ℂ) (j : ℕ) :
    (∑ i, c i * tailSeries β⁻¹ (f i) (w i) j) =
      tailSeries β⁻¹ (combine fun i a => c i * f i a) (parallel w) j := by
  let entry (i : I) (k : ℕ) := c i * (f i (w i (j+k)) * β⁻¹ ^ k)
  have sm (i) : Summable (entry i) := (finite_summable big (w i) (fin i) (f i) j).mul_left _
  calc
    _ = ∑ i, ∑' k, entry i k := Finset.sum_congr rfl fun i _ => by exact (tsum_mul_left).symm
    _ = ∑' k, ∑ i, entry i k :=
      (Summable.tsum_finsetSum (f := entry) (fun i _ => sm i)).symm
    _ = _ := by
      unfold tailSeries
      exact tsum_congr fun k => by simp only [entry,combine,parallel,Finset.sum_mul,mul_assoc]

/-- **The finite-tail criterion for a weighted sum of series.** The
digits are allowed to be arbitrary algebraic codings of the component
letters. The zero-component case is the empty sum. -/
theorem weighted_tail_iff {β : ℂ} (alg : IsAlgebraic ℚ β) (big : 1 < ‖β‖)
    (w : I → ℕ → A) (fin : ∀ i, (Set.range (w i)).Finite) (few : CommonLinear w)
    (f : I → A → ℂ) (hd : ∀ i a, IsAlgebraic ℚ (f i a))
    (c : I → ℂ) (hc : ∀ i, IsAlgebraic ℚ (c i)) :
    IsAlgebraic ℚ (∑ i, c i * tailSeries β⁻¹ (f i) (w i) 0) ↔
      (Set.range (fun j => ∑ i, c i * tailSeries β⁻¹ (f i) (w i) j)).Finite := by
  let X := ⋃ i, Set.range (w i)
  let _ : Fintype X := (Set.finite_iUnion fin).fintype
  have mem (i j) : w i j ∈ X := Set.mem_iUnion.mpr ⟨i,Set.mem_range_self j⟩
  let u (i : I) (j : ℕ) : X := ⟨_,mem i j⟩
  have low : CommonLinear u := by
    obtain ⟨C,hC⟩ := few
    refine ⟨C,fun L => ?_⟩
    obtain ⟨n,hn,hp⟩ := hC L
    refine ⟨n,hn,fun i => ?_⟩
    let restrict (a : A) : X := if h : a ∈ X then ⟨a,h⟩ else u i 0
    have eq : u i = restrict ∘ w i := by
      funext j
      simp only [Function.comp_apply,restrict,dite_eq_left (mem i j)]
      rfl
    rw [eq]
    exact (complexity_map _ (fin i) _ _).trans (hp i)
  let g (i : I) (a : X) := c i * f i a.val
  have digits (i a) : IsAlgebraic ℚ (g i a) := mem_algebraicClosure_iff.mp
    ((algebraicClosure ℚ ℂ).mul_mem (mem_algebraicClosure_iff.mpr (hc i))
      (mem_algebraicClosure_iff.mpr (hd i a.val)))
  have eq : (fun j => ∑ i, c i * tailSeries β⁻¹ (f i) (w i) j) =
      tailSeries β⁻¹ (combine g) (parallel u) := by
    funext j
    exact weighted_sum big w fin f c j
  have zero := congrFun eq 0
  rw [eq,zero]
  exact simultaneous_tail_iff alg.inv (inv_ne_zero (norm_pos_iff.mp (zero_lt_one.trans big)))
    (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ big) u low g digits

/-- Read the recurrence directly on the parallel word, with no
change to the order of the finite coefficient sum. -/
theorem weighted_step {β : ℂ} (big : 1 < ‖β‖)
    (w : I → ℕ → A) (fin : ∀ i, (Set.range (w i)).Finite)
    (f : I → A → ℂ) (c : I → ℂ) (j : ℕ) :
    (∑ i, c i * tailSeries β⁻¹ (f i) (w i) (j+1)) =
      β * ((∑ i, c i * tailSeries β⁻¹ (f i) (w i) j) - ∑ i, c i * f i (w i j)) := by
  have nz := norm_pos_iff.mp (zero_lt_one.trans big)
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have eq : tailSeries β⁻¹ (f i) (w i) j =
      f i (w i j) + β⁻¹ * tailSeries β⁻¹ (f i) (w i) (j+1) := by
    unfold tailSeries
    rw [(finite_summable big _ (fin i) (f i) j).tsum_eq_zero_add,← tsum_mul_left]
    simp only [Nat.add_zero,pow_zero,mul_one]
    congr 1
    apply tsum_congr
    intro k
    rw [show j+(k+1)=j+1+k by omega,pow_succ]
    ring
  rw [eq,← mul_sub,add_sub_cancel_left,mul_left_comm β (c i),mul_inv_cancel_left₀ nz]

#print axioms finite_summable
#print axioms weighted_sum
#print axioms weighted_tail_iff
#print axioms weighted_step
end Cobham
