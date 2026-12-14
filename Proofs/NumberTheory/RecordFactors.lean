import Proofs.NumberTheory.BlockMarks
import Proofs.NumberTheory.UniformEscape

/-!
# Factor counts for finite records

The allowed starts are exactly the positions whose entire block belongs
to the record. We can pass to the infinite compression theorem by padding
with one letter. This adds at most n distinct factors of length n.
-/
noncomputable section
namespace CriticalArc
open Cobham
open scoped Classical

/-- Record of length L, truncated before position L. The count is
zero for n > L and one for length zero, even for the empty word. -/
def recordFactors (d : ℕ → ℤ) (L n : ℕ) : Finset (Fin n → ℤ) :=
  (Finset.range (L+1-n)).image (factorAt d n)

namespace Records
variable {p q : ℕ}

/-- Bounded remainders imply a fixed finite alphabet for all the
records, including those belonging to different real multipliers. -/
theorem bounded_letters {M : ℝ} (d : ℕ → ℤ) (y : ℕ → ℝ) (L : ℕ)
    (small : ∀ j ≤ L, |y j| ≤ M)
    (step : ∀ j < L, (d j : ℝ) = p*y j - q*y (j+1)) (j : ℕ) (hj : j < L) :
    |(d j : ℝ)| ≤ ((p : ℝ) + q)*M := by
  rw [step _ hj,add_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ p by positivity),
    abs_of_nonneg (show (0:ℝ) ≤ q by positivity)]
  exact add_le_add (mul_le_mul_of_nonneg_left (small j hj.le) (by positivity))
    (mul_le_mul_of_nonneg_left (small _ hj) (by positivity))

/-- Extend by zero. The subtype guarantees the same alphabet at
every scale. Prefix comparisons below only use the genuine part. -/
theorem padded {R : ℕ} (d : ℕ → ℤ) (L : ℕ)
    (bound : ∀ j < L, |(d j : ℝ)| ≤ R) :
    ∃ w : ℕ → ↥(Finset.Icc (-(R : ℤ)) (R : ℤ)),
      (∀ j < L, (w j).val = d j) ∧
      ∀ n, 0 < n → n ≤ L → complexity w n ≤ (recordFactors d L n).card + n := by
  let A := ↥(Finset.Icc (-(R : ℤ)) (R : ℤ))
  let zero : A := ⟨0,Finset.mem_Icc.mpr (by omega)⟩
  let encode (z : ℤ) : A := if h : z ∈ Finset.Icc (-(R : ℤ)) (R : ℤ) then ⟨z,h⟩ else zero
  let w (j : ℕ) := if j < L then encode (d j) else zero
  refine ⟨w,fun j hj => ?_,fun n pos hn => ?_⟩
  · have h : d j ∈ Finset.Icc (-(R : ℤ)) (R : ℤ) := by
      exact Finset.mem_Icc.mpr (by exact_mod_cast abs_le.mp (bound j hj))
    simp only [w,ite_eq_left hj,encode,dite_eq_left h]
  · let valid := (recordFactors d L n).image (fun x => encode ∘ x)
    let extra := (Finset.Ioc (L-n) L).image (factorAt w n)
    have cover : Set.range (factorAt w n) ⊆ ↑(valid ∪ extra) := by
      rintro _ ⟨j,rfl⟩
      apply Finset.mem_union.mpr
      by_cases le : j+n ≤ L
      · refine Or.inl (Finset.mem_image.mpr ⟨factorAt d n j,
          Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩,?_⟩)
        funext a
        simp only [Function.comp_apply,factorAt,w,ite_eq_left (show j+a.val < L by omega)]
      · refine Or.inr (Finset.mem_image.mpr ⟨min j L,Finset.mem_Ioc.mpr ⟨lt_min (by omega) (by omega),min_le_right _ _⟩,?_⟩)
        by_cases h : j ≤ L
        · rw [min_eq_left h]
        · rw [min_eq_right (by omega)]
          funext a
          simp [factorAt,w,show ¬ j + a.val < L by omega]
    have h := Set.ncard_le_ncard cover
    rw [Set.ncard_coe_finset] at h
    refine h.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le
      (Finset.card_image_le.trans ?_)))
    rw [Nat.card_Ioc]
    omega

#print axioms bounded_letters
#print axioms padded
end Records
end CriticalArc
