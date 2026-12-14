import Proofs.NumberTheory.RecordMass
import Proofs.NumberTheory.RecordHeights

/-!
# Uniform height and absolute-weight budgets for both systems

Every matrix entry is zero, one or a signed copy of the same local
coefficient. For the absolute weights the larger power contributes
at most j times the absolute local logarithm of the base. This
works for nonintegral bases and either sign of that logarithm.
-/
noncomputable section
namespace CriticalArc.Records
open NumberField Module _root_.Height Real Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-- Number of matrix entries contributing to the relative height. -/
def entries (S : Finset (FinitePlace K)) (n : ℕ) : ℝ :=
  Fintype.card ((InfinitePlace K ⊕ ↥S) × Fin n × Fin n)

/-- A uniform scalar height bounds the total height entry by entry. -/
theorem entries_height {n : ℕ} (S : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → Fin n → Dual K (Fin n → K)) {H : ℝ}
    (bound : ∀ v i j, logHeight₁ (formMatrix L v i j) ≤ H) :
    formLogHeight S L ≤ entries S n * H := by
  unfold formLogHeight
  simpa only [sum_const,card_univ,nsmul_eq_mul,entries] using
    (sum_le_sum (s := univ) (fun t : (InfinitePlace K ⊕ ↥S) × Fin n × Fin n =>
      fun _ => bound (sPlace S t.1) t.2.1 t.2.2))

/-- In the third row there are two copies, with opposite signs. -/
theorem long_height (S : Finset (FinitePlace K)) {x : AbsoluteValue K ℝ → K} {H : ℝ}
    (hp : 0 ≤ H) (bound : ∀ v, logHeight₁ (x v) ≤ H) :
    formLogHeight S (longForms x) ≤ entries S 3 * H := by
  apply entries_height
  intro v i j
  rw [formMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp [longForms,Pi.single_apply,logHeight₁_zero,logHeight₁_one,logHeight₁_neg,hp,bound v]

/-- In the second row only the first entry varies. -/
theorem short_height (S : Finset (FinitePlace K)) {x : AbsoluteValue K ℝ → K} {H : ℝ}
    (hp : 0 ≤ H) (bound : ∀ v, logHeight₁ (x v) ≤ H) :
    formLogHeight S (shortForms x) ≤ entries S 2 * H := by
  apply entries_height
  intro v i j
  rw [formMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp [shortForms,Pi.single_apply,logHeight₁_zero,logHeight₁_one,logHeight₁_neg,hp,bound v]

/-- A single function suffices to majorize both systems at every
selected place. A is the linear growth bound for the error envelope. -/
def cap (b : K) (A : ℝ) (v : AbsoluteValue K ℝ) := |log (v b)| + log 2 + A

/-- The common allowance in the domain theorem, enlarged to be
at least one for its saving constraint. -/
def allowance (S : Finset (FinitePlace K)) (b : K) (A : ℝ) (n : ℕ) :=
  max 1 (((Fintype.card (InfinitePlace K) : ℝ) + S.card) * (n * mass S (cap b A)))

/-- One absolute bound at a place for the two power coordinates,
the difference of powers and the common last coordinate. -/
theorem cap_at {i j : ℕ} (ij : i < j) (b : K) {A : ℝ} (ap : 0 ≤ A)
    (E : AbsoluteValue K ℝ → ℝ) (v : AbsoluteValue K ℝ) (h : |E v| ≤ A*j) :
    (∀ r, |longWeights b E i j v r| ≤ cap b A v) ∧
    (∀ r, |shortWeights b E i j v r| ≤ cap b A v) := by
  have hp : 1 ≤ (j : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt ij)
  have jp := zero_lt_one.trans_le hp
  have le : (i : ℝ) ≤ j := by exact_mod_cast ij.le
  have ip := Nat.cast_nonneg (α := ℝ) i
  have lp := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  have base := abs_nonneg (log (v b))
  have main : |(i : ℝ)*log (v b)| ≤ i*|log (v b)| := by rw [abs_mul,abs_of_nonneg ip]
  have diff : |(i:ℝ)*log (v b)+((j:ℝ)-i)*max 0 (log (v b))+log 2| ≤
      j*|log (v b)|+log 2 := by
    have hmax : |max 0 (log (v b))| ≤ |log (v b)| := by
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le base (le_abs_self _)
    refine (abs_add_le _ _).trans (add_le_add ?_ (le_of_eq (abs_of_nonneg lp)))
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul ((j:ℝ)-i),abs_of_nonneg (sub_nonneg.mpr le)]
    linarith [mul_le_mul_of_nonneg_left hmax (sub_nonneg.mpr le)]
  have cost := le_mul_of_one_le_right lp hp
  have aj := mul_nonneg ap jp.le
  have bj := mul_nonneg base jp.le
  have ijl := mul_le_mul_of_nonneg_right le base
  constructor <;> intro r <;> fin_cases r <;>
    simp [longWeights,shortWeights,cap,abs_div,abs_of_pos jp,div_le_iff₀ jp] <;>
    linarith [show |(j:ℝ)*log (v b)| = j*|log (v b)| by rw [abs_mul,abs_of_pos jp]]

/-- A common local estimate for the error coordinate gives the
budget simultaneously for the long and short systems. -/
theorem both_budgets {S : Finset (FinitePlace K)} {x : AbsoluteValue K ℝ → K}
    {b D : K} {i j : ℕ} {A : ℝ} (ap : 0 ≤ A) {E : AbsoluteValue K ℝ → ℝ}
    (h : LocalBounds S x b D E i j) (bound : ∀ v : InfinitePlace K, |E v.1| ≤ A*j) :
    ((Fintype.card (InfinitePlace K) : ℝ)+S.card)*approxAbsWeight S (longWeights b E i j)
      ≤ allowance S b A 3 ∧
    ((Fintype.card (InfinitePlace K) : ℝ)+S.card)*approxAbsWeight S (shortWeights b E i j)
      ≤ allowance S b A 2 := by
  have arch (v : InfinitePlace K) := cap_at h.before b ap E v.1 (bound v)
  have fin (v : FinitePlace K) (hv : v ∈ S) := cap_at h.before b ap E v.1
    (by rw [h.zero v hv,abs_zero]; positivity)
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left (budget_of_majorant _ _ (cap b A)
      (fun v => (arch v).1) (fun v hv => (fin v hv).1)) (by positivity)) ?_
    rw [Fintype.card_fin]
    exact le_max_right _ _
  · refine le_trans (mul_le_mul_of_nonneg_left (budget_of_majorant _ _ (cap b A)
      (fun v => (arch v).2) (fun v hv => (fin v hv).2)) (by positivity)) ?_
    rw [Fintype.card_fin]
    exact le_max_right _ _

#print axioms both_budgets
end CriticalArc.Records
