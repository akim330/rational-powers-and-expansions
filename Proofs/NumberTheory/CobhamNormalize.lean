import Proofs.NumberTheory.CobhamNumerator

/-!
# The exact height exponent

The numerator saves exp(-N). The new height constant may depend on
the entire enlarged box because it is used only to select ε > 0
in the Subspace Theorem, after every linear form has been fixed.
-/

noncomputable section
namespace Cobham
open Filter NumberField Height Real

/-- A full height h, a restricted denominator R and a numerator P.
When h ≤ R ≤ exp(C n), saving exp(-n) pays exactly h^(-1/C).
No sign assumption on P is needed. -/
theorem normalize_product (m : ℕ) {n C h R P : ℝ} (cp : 0 < C) (hp : 0 < h)
    (lo : h ≤ R) (hi : R ≤ exp (C*n)) (save : P ≤ exp (-n)) :
    P / R ^ m ≤ h ^ (-(m : ℝ) - C⁻¹) := by
  have small : log h ≤ C*n := (log_le_iff_le_exp hp).mpr (lo.trans hi)
  have discount : exp (-n) ≤ h ^ (-C⁻¹) := by
    rw [rpow_def_of_pos hp, exp_le_exp, mul_neg, neg_le_neg_iff, ← div_eq_mul_inv,
      div_le_iff₀ cp, mul_comm n]
    exact small
  have eq : h ^ (-(m : ℝ) - C⁻¹) = h ^ (-C⁻¹) / h ^ m := by
    rw [show -(m : ℝ) - C⁻¹ = -C⁻¹ - m by ring, rpow_sub hp, rpow_natCast]
  rw [eq]
  exact div_le_div₀ (rpow_pos_of_pos hp _).le (save.trans discount) (pow_pos hp m)
    (pow_le_pow_left₀ hp.le lo m)

namespace Boxes
variable {K J : Type} [Field K] [NumberField K] [Fintype J] {r : ℕ} {s : Savings K J r}
    (B : Boxes s)

/-- A box with two distinct shifts and the pivot coordinate supplies
at least two vector entries, as required by the number-field theorem. -/
theorem dimension : Nontrivial (J × ↥B.W) := by
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp B.size
  exact ⟨⟨(s.i,⟨a,ha⟩), (s.i,⟨b,hb⟩), fun h => ne (congrArg (fun z : J × ↥B.W => z.2.val) h)⟩⟩

/-- Avoidance for this particular box follows from the uniform
avoidance field of Savings by the injection of its indices. -/
theorem avoid (T : Finset (Submodule K (J × ↥B.W → K))) (proper : ∀ P ∈ T, P ≠ ⊤) :
    ∀ᶠ n in s.F, ∀ P ∈ T, B.vector n ∉ P :=
  s.escape _ Subtype.val Subtype.val_injective T proper

/-- Every coordinate avoids zero simultaneously by finiteness of W and J. -/
theorem entries_nonzero : ∀ᶠ n in s.F, ∀ q, B.vector n q ≠ 0 :=
  eventually_all.mpr fun q => coordinate_nonzero B.vector B.avoid q

/-- Negative powers do not introduce primes outside S, since the
base is a unit there. -/
theorem integral (n : ℕ) (q : J × ↥B.W) (v : FinitePlace K) (out : v ∉ s.S) :
    v (B.vector n q) ≤ 1 := by
  rw [vector, map_mul, map_zpow₀, s.units _ out, one_zpow, one_mul]
  exact (s.coords q.1 n).2 v out

/-- There is a common height slope because the shifts now lie in a
fixed finite box. Its size is allowed to depend on the box. -/
theorem entry_height : ∃ C : ℝ, ∀ n q, logHeight₁ (B.vector n q) ≤ C * s.N n := by
  choose M hM using s.linear
  obtain ⟨m, hm⟩ := Finite.bddAbove_range (fun a : ↥B.W => M a.val)
  refine ⟨(m : ℝ) * logHeight₁ s.t + s.H, fun n q => ?_⟩
  have le : (s.L q.2.val n).natAbs ≤ m * s.N n :=
    (hM _ _).trans (Nat.mul_le_mul_right _ (hm (Set.mem_range_self q.2)))
  rw [vector]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_zpow, add_mul, mul_right_comm (m : ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast le) (zero_le_logHeight₁ _))
    (s.coords q.1 n).1

/-- At each selected place all entries are bounded by the same
exponential, hence so is their maximum. Multiply over the fixed set
of places and enlarge the resulting slope to at least one. -/
theorem denominator_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n, restricted s.S (supSize (B.vector n)) ≤ exp (C * s.N n) := by
  let _ := B.dimension
  obtain ⟨D, hd⟩ := B.entry_height
  let m := (∑ w : InfinitePlace K, w.mult) + s.S.card
  refine ⟨max 1 ((m : ℝ)*D), zero_lt_one.trans_le (le_max_left _ _), fun n => ?_⟩
  have bound (u : AbsoluteValue K ℝ) (hu : IsPlace u) :
      supSize (B.vector n) u ≤ exp (D * s.N n) :=
    ciSup_le fun q => local_upper hu (hd n q)
  have pos (u : AbsoluteValue K ℝ) : 0 ≤ supSize (B.vector n) u :=
    Finite.le_ciSup_of_le (Classical.arbitrary (J × ↥B.W)) (apply_nonneg _ _)
  refine (restricted_mono s.S (g := fun _ => exp (D * s.N n)) pos bound).trans ?_
  rw [restricted_exp, exp_le_exp, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)

/-- This is the normalized smallness inequality in the hypothesis
of the number-field Subspace Theorem. The same ε works on a set in F,
so all subsequent finite subspace covers must meet the avoidance set. -/
theorem approximation_bound :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in s.F, B.vector n ≠ 0 ∧
      approximation s.S B.forms (B.vector n) ≤
        mulHeight (B.vector n) ^ (-(Fintype.card (J × ↥B.W) : ℝ) - ε) := by
  let _ := B.dimension
  obtain ⟨C, cp, hi⟩ := B.denominator_bound
  refine ⟨C⁻¹, inv_pos.mpr cp, ?_⟩
  filter_upwards [B.entries_nonzero, B.numerator_bound] with n nz save
  have lo := height_le_restricted s.S (B.vector n) nz (B.integral n)
  refine ⟨fun h => nz (Classical.arbitrary _) (congrFun h _), ?_⟩
  rw [approximation_eq]
  exact normalize_product _ cp (mulHeight_pos _) lo (hi n) save

#print axioms dimension
#print axioms avoid
#print axioms entries_nonzero
#print axioms integral
#print axioms entry_height
#print axioms denominator_bound
#print axioms approximation_bound

end Boxes
#print axioms normalize_product
end Cobham
