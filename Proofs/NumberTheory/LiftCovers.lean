import Proofs.NumberTheory.RecordFactors
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff covers for a single dictionary of steering blocks

Fix the initial integer, an integer bound on remainders, and a
dictionary of length-k blocks. The m aligned blocks of a prefix
determine its final lift exactly. Thus at most |D|^m pieces of
diameter 2M β^(-km) are needed, with no uniqueness of lifts required.
-/
noncomputable section
namespace CriticalArc.Entropy
open Filter Metric MeasureTheory Real Cobham
open scoped Topology ENNReal NNReal Classical
variable {p q k : ℕ}

/-- Endpoints of two systems of lifts agree whenever the initial
integers and the first m aligned blocks agree. -/
theorem end_lift (hq : 0 < q) (g g' : ℕ → ℤ) (start : g 0 = g' 0)
    (m : ℕ) (same : ∀ r < m, factorAt (digit p q g) k (k*r) = factorAt (digit p q g') k (k*r)) :
    g (k*m) = g' (k*m) := by
  induction m with
  | zero => simpa using start
  | succ m ih =>
    have base := ih fun r hr => same r (by omega)
    have eq (i : ℕ) (le : i ≤ k) : g (k*m+i) = g' (k*m+i) := by
      induction i with
      | zero => simpa using base
      | succ i ih' =>
        have e : digit p q g (k*m+i) = digit p q g' (k*m+i) :=
          congrFun (same m (by omega)) ⟨i,le⟩
        unfold digit at e
        rw [ih' (by omega)] at e
        rw [← Nat.add_assoc]
        exact mul_left_cancel₀ (by exact_mod_cast hq.ne' : (q : ℤ) ≠ 0) (sub_left_injective e)
    rw [Nat.mul_succ]
    exact eq k le_rfl

/-- Points covered by a particular finite list of aligned blocks.
The remainders are bounded through the endpoint, also at m = 0. -/
def cylinder (p q M : ℕ) (z : ℤ) (D : Finset (Fin k → ℤ)) (m : ℕ)
    (code : Fin m → D) : Set ℝ :=
  {x | ∃ g : ℕ → ℤ, g 0 = z ∧ |x*((p : ℝ)/q)^(k*m)-g (k*m)| ≤ M ∧
    ∀ r : Fin m, factorAt (digit p q g) k (k*r.val) = (code r).val}

/-- Multipliers represented by the fixed dictionary, allowing a
different lift at every point and arbitrary overlap between blocks. -/
def represented (p q M : ℕ) (z : ℤ) (D : Finset (Fin k → ℤ)) : Set ℝ :=
  {x | ∃ g : ℕ → ℤ, g 0 = z ∧ (∀ n, |x*((p : ℝ)/q)^n-g n| ≤ M) ∧
    ∀ n, factorAt (digit p q g) k n ∈ D}

/-- Convert the equality of final lifts to an ordinary Euclidean
diameter bound, then use the extended distance required for μH. -/
theorem cylinder_diam (hq : 0 < q) (big : 1 < (p : ℝ)/q) (M : ℕ)
    (z : ℤ) (D : Finset (Fin k → ℤ)) (m : ℕ) (code : Fin m → D) :
    ediam (cylinder p q M z D m code) ≤
      ENNReal.ofReal (2*(M : ℝ)*(((p : ℝ)/q)^k)⁻¹^m) := by
  refine ediam_le ?_
  rintro x ⟨g,hg,bx,cx⟩ y ⟨g',hg',by',cy⟩
  have matchEnd := end_lift (p := p) (k := k) hq g g' (hg.trans hg'.symm) m
    (fun r hr => (cx ⟨r,hr⟩).trans (cy ⟨r,hr⟩).symm)
  rw [matchEnd] at bx
  rw [edist_dist,Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  rw [inv_pow,← pow_mul,← div_eq_mul_inv,le_div_iff₀ (pow_pos (zero_lt_one.trans big) _),
    ← abs_of_pos (pow_pos (zero_lt_one.trans big) (k*m)),← abs_mul,sub_mul,two_mul]
  have e := abs_sub (x*((p : ℝ)/q)^(k*m) - g' (k*m)) (y*((p : ℝ)/q)^(k*m) - g' (k*m))
  rw [sub_sub_sub_cancel_right] at e
  exact e.trans (add_le_add bx by')

/-- Cost of a single level of the Hausdorff cover. The count and
the d-th power of the diameter combine into one geometric factor. -/
theorem level_cost {D : Type} [Fintype D] (m : ℕ) (F : (Fin m → D) → Set ℝ)
    {A r d : ℝ} (ha : 0 ≤ A) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (bound : ∀ i, ediam (F i) ≤ ENNReal.ofReal (A*r^m)) :
    ∑ i, ediam (F i) ^ d ≤ ENNReal.ofReal (A^d * ((Fintype.card D : ℝ) * r^d)^m) := by
  calc
    _ ≤ ∑ _i : Fin m → D, ENNReal.ofReal (A*r^m) ^ d :=
      Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (bound i) hd
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (by positivity) hd,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Nat.cast_pow,Real.mul_rpow ha (by positivity),
        ← Real.rpow_natCast_mul hr, mul_comm (m : ℝ),Real.rpow_mul_natCast hr, mul_pow]
      ring

/-- A dictionary whose logarithmic count is below the dimensional
threshold has zero d-dimensional Hausdorff measure. -/
theorem represented_null (hq : 0 < q) (big : 1 < (p : ℝ)/q) (M : ℕ)
    (z : ℤ) (D : Finset (Fin k → ℤ)) (hk : 0 < k) {d : ℝ} (hd : 0 ≤ d)
    (rate : Real.log D.card < d * (k * Real.log ((p : ℝ)/q))) :
    μH[d] (represented p q M z D) = 0 := by
  let r := (((p : ℝ)/q)^k)⁻¹
  have rp : 0 < r := inv_pos.mpr (pow_pos (zero_lt_one.trans big) _)
  have small : r < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ big hk.ne')
  have decay : (Fintype.card D : ℝ)*r^d < 1 := by
    rw [Fintype.card_coe]
    by_cases zero : D.card = 0
    · simp [zero]
    have cp : 0 < (D.card : ℝ) := by positivity
    rw [← Real.log_lt_log_iff (by positivity) one_pos,Real.log_one,
      Real.log_mul cp.ne' (by positivity),Real.log_rpow rp]
    unfold r
    rw [Real.log_inv,Real.log_pow]
    linarith
  have radii := ENNReal.tendsto_ofReal
    ((tendsto_pow_atTop_nhds_zero_of_lt_one rp.le small).const_mul (2*(M : ℝ)))
  rw [mul_zero,ENNReal.ofReal_zero] at radii
  have cost := ENNReal.tendsto_ofReal
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) decay).const_mul ((2*(M : ℝ))^d))
  rw [mul_zero,ENNReal.ofReal_zero] at cost
  have cover (m : ℕ) : represented p q M z D ⊆ ⋃ i, cylinder p q M z D m i := by
    rintro x ⟨g,hg,bnd,all⟩
    exact Set.mem_iUnion.mpr ⟨fun i => ⟨_,all (k*i.val)⟩,g,hg,bnd _,fun _ => rfl⟩
  refine le_antisymm ?_ bot_le
  have upper := Measure.hausdorffMeasure_le_liminf_sum d (represented p q M z D) _ radii
    (cylinder p q M z D) (Eventually.of_forall (cylinder_diam hq big M z D))
    (Eventually.of_forall cover)
  refine upper.trans (le_trans ?_ cost.liminf_eq.le)
  refine liminf_le_liminf ?_
  exact Eventually.of_forall fun m => level_cost m _ (by positivity) rp.le hd
    (cylinder_diam hq big M z D m)

#print axioms end_lift
#print axioms represented_null
end CriticalArc.Entropy
