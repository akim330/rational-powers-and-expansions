import Proofs.NumberTheory.CobhamBoxes

/-!
# The fixed rows at the distinguished place

Index the rows and columns directly by pairs (coordinate, shift).
Giving untouched rows weight ⊤ puts them last without a permutation
of indices. Among the other rows order by a single well-chosen scale.
This is the triangular minor argument expressed directly for duals.
-/

noncomputable section
namespace Cobham
open NumberField Filter Module
open scoped Classical

variable {K I : Type} [Field K] [Fintype I]

/-- For a nonzero relation, evaluation on the basis vector of a
least-weight participating row leaves just its diagonal entry. The
weights need only increase at nonzero off-diagonal entries. -/
theorem triangular_duals [DecidableEq I] {α : Type} [LinearOrder α] (w : I → α)
    (R : I → Dual K (I → K))
    (diag : ∀ i, R i (Pi.single i 1) ≠ 0)
    (off : ∀ i j, i ≠ j → R i (Pi.single j 1) ≠ 0 → w i < w j) :
    LinearIndependent K R := by
  apply Fintype.linearIndependent_iff.mpr
  intro g eq i
  by_contra gi
  let T := Finset.univ.filter fun j => g j ≠ 0
  have mem (j) : j ∈ T ↔ g j ≠ 0 := by simp [T]
  obtain ⟨p, hp, least⟩ := T.exists_min_image w ⟨i, (mem i).mpr gi⟩
  have h := DFunLike.congr_fun eq (Pi.single p 1)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h
  rw [Fintype.sum_eq_single p] at h
  · exact (mul_ne_zero ((mem p).mp hp) (diag p)) h
  · intro j ne
    by_cases zero : g j = 0
    · rw [zero, zero_mul]
    · exact mul_eq_zero_of_right _ (by_contra fun h =>
        (not_lt_of_ge (least j ((mem j).mpr zero))) (off j p ne h))

/-- At every other place use all coordinate forms. -/
theorem coordinate_duals :
    LinearIndependent K (fun i : I => (LinearMap.proj i : Dual K (I → K))) := by
  apply triangular_duals (fun _ => (0 : ℕ))
  · intro i
    simp
  · intro i j ne h
    exact (h (by simp [Pi.single_eq_of_ne ne])).elim

/-- Exponential factor charged once for each replaced row. -/
def expRate {J : Type} [NumberField K] [Fintype J] {r : ℕ} (s : Savings K J r) (n : ℕ) : ℝ :=
  Real.exp (-(2 * Fintype.card J * s.H + 1) * s.N n)

namespace Boxes
variable {J : Type} [NumberField K] [Fintype J] {r : ℕ} {s : Savings K J r}
    (B : Boxes s)

/-- One form per index. A replacement is the coefficient array
translated by the row shift minus the common pivot. The definition is
independent of the varying index n. -/
def row (q : J × ↥B.W) : Dual K (J × ↥B.W → K) :=
  if q ∈ B.U then ∑ h : J × ↥B.W,
    s.c h.1 (s.p + h.2.val - q.2.val) • (LinearMap.proj h : Dual K (J × ↥B.W → K))
  else LinearMap.proj q

/-- On a basis vector only the corresponding summand survives. -/
theorem row_entry (q h : J × ↥B.W) (hq : q ∈ B.U) :
    B.row q (Pi.single h 1) = s.c h.1 (s.p + h.2.val - q.2.val) := by
  rw [row, ite_eq_left hq, LinearMap.sum_apply, Fintype.sum_eq_single h]
  · simp
  · intro k ne
    simp [Pi.single_eq_of_ne ne]

/-- Choose one scale at which all shifts in W have distinct weights
and p has least weight on the entire support. The ordering is used
only to certify independence of the fixed rows. -/
theorem row_independent : LinearIndependent K B.row := by
  have distinct : ∀ᶠ n in s.F, ∀ a b : ↥B.W, a ≠ b → s.L a.val n ≠ s.L b.val n := by
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro b
    by_cases ne : a = b
    · exact Eventually.of_forall fun _ h => (h ne).elim
    have diff := Ultrafilter.eventually_not.mpr (s.sep _ _ (Subtype.val_injective.ne ne) 0)
    exact diff.mono fun _ h _ eq => h (sub_eq_zero.mpr eq)
  obtain ⟨n, least, order⟩ := (s.least.and distinct).exists
  let weight (q : J × ↥B.W) : WithTop ℤ := if q ∈ B.U then ↑(s.L q.2.val n) else ⊤
  apply triangular_duals weight
  · intro q
    by_cases hq : q ∈ B.U
    · rw [B.row_entry q q hq, add_sub_cancel_right, B.pivot q hq]
      exact s.pivot
    · simp [row, hq]
  · intro q h ne nz
    by_cases hq : q ∈ B.U
    · rw [B.row_entry q h hq] at nz
      have ge := least _ _ nz
      rw [map_sub, map_add, Pi.sub_apply, Pi.add_apply] at ge
      unfold weight
      rw [ite_eq_left hq]
      by_cases hh : h ∈ B.U
      · rw [ite_eq_left hh, WithTop.coe_lt_coe]
        have neq : q.2 ≠ h.2 := fun eq => ne
          (Prod.ext ((B.pivot q hq).trans (B.pivot h hh).symm) eq)
        exact lt_of_le_of_ne (by omega) (order _ _ neq)
      · rw [ite_eq_right hh]
        exact WithTop.coe_lt_top _
    · exact (nz (by simp [row, hq, ne])).elim

/-- The vector indexed by all shifts in the enlarged box. -/
def vector (n : ℕ) (q : J × ↥B.W) : K :=
  s.t ^ s.L q.2.val n * s.b q.1 n

/-- For each original coordinate the injection a ↦ q+a-p realizes
the entire Laurent support in the outer box. Columns outside the image
have zero coefficient. This also handles an empty support. -/
theorem translated_sum (n : ℕ) (q : J × ↥B.W) (hq : q ∈ B.U) (j : J) :
    (∑ w : ↥B.W, s.c j (s.p + w.val - q.2.val) * B.vector n (j,w)) =
      s.t ^ s.L q.2.val n * (s.t ^ (-s.L s.p n) *
        (evaluate s.t s.L (s.c j) n * s.b j n)) := by
  let f (a : (s.c j).support) : ↥B.W :=
    ⟨q.2.val + a.val - s.p, B.cover q hq j a.val (Finsupp.mem_support_iff.mp a.property)⟩
  have inverse (a : (s.c j).support) : s.p + (f a).val - q.2.val = a.val := by
    change s.p + (q.2.val + a.val - s.p) - q.2.val = a.val
    abel
  have inj : Function.Injective f := by
    intro a b eq
    apply Subtype.ext
    rw [← inverse a, eq, inverse]
  symm
  rw [evaluate, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_attach]
  apply Fintype.sum_of_injective f inj
  · intro w out
    apply mul_eq_zero_of_left
    by_contra nz
    refine out ⟨⟨_, Finsupp.mem_support_iff.mpr nz⟩, Subtype.ext ?_⟩
    change q.2.val + (s.p + w.val - q.2.val) - s.p = w.val
    abel
  · intro a
    rw [inverse]
    change _ = _ * (s.t ^ s.L (q.2.val + a.val - s.p) n * s.b j n)
    rw [map_sub, map_add, Pi.sub_apply, Pi.add_apply, sub_eq_add_neg, zpow_add₀ s.nt,
      zpow_add₀ s.nt]
    ring

/-- The normalized saving is therefore identical for every replacement.
It is applied at the original place v only. -/
theorem row_gain :
    ∀ᶠ n in s.F, ∀ q : J × ↥B.W,
      s.v (B.row q (B.vector n)) ≤
        (if q ∈ B.U then expRate s n else 1) * s.v (B.vector n q) := by
  filter_upwards [s.gain] with n save
  intro q
  by_cases hq : q ∈ B.U
  · rw [row, ite_eq_left hq, ite_eq_left hq, LinearMap.sum_apply, Fintype.sum_prod_type]
    simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply]
    simp_rw [B.translated_sum n q hq, ← Finset.mul_sum]
    rw [map_mul, vector, B.pivot q hq, map_mul s.v _ (s.b s.i n),
      mul_left_comm (expRate s n)]
    exact mul_le_mul_of_nonneg_left save (apply_nonneg _ _)
  · simp [row, hq]

#print axioms translated_sum
#print axioms row_gain
#print axioms row_entry
#print axioms row_independent

end Boxes

#print axioms triangular_duals
#print axioms coordinate_duals

end Cobham
