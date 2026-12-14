import Proofs.NumberTheory.RecordWeights

/-!
# Cancellation of the main powers in the approximation weight

The quantitative theorem uses unnormalized absolute values with
the infinite-place multiplicities. We implement that convention as a
linear functional. The product formula annihilates the logarithms of
a power of the base, including any nonintegral rational base.
-/
noncomputable section
namespace CriticalArc.Records
open NumberField Finset Real Module
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-- A sum of logarithmic local bounds over the selected places. -/
def mass (S : Finset (FinitePlace K)) : (AbsoluteValue K ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun g := (∑ v : InfinitePlace K, (v.mult : ℝ)*g v.1) + ∑ v ∈ S, g v.1
  map_add' g h := by
    simp only [Pi.add_apply,mul_add,sum_add_distrib]
    ring
  map_smul' c g := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_add,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring

/-- The functional is order preserving. Both local multiplicities
and finite-place coefficients are nonnegative. -/
theorem mass_le (S : Finset (FinitePlace K)) {g h : AbsoluteValue K ℝ → ℝ}
    (inf : ∀ v : InfinitePlace K, g v.1 ≤ h v.1)
    (fin : ∀ v ∈ S, g v.1 ≤ h v.1) : mass S g ≤ mass S h :=
  add_le_add (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (inf v) (Nat.cast_nonneg _))
    (sum_le_sum fin)

/-- No place outside S contributes to the logarithmic product. -/
theorem mass_log (S : Finset (FinitePlace K)) {b : K} (nb : b ≠ 0)
    (unit : ∀ v : FinitePlace K, v ∉ S → v b = 1) :
    mass S (fun v => log (v b)) = 0 := by
  have e := NumberField.prod_abs_eq_one nb
  have supp : Function.mulSupport (fun v : FinitePlace K => v b) ⊆ (S : Set (FinitePlace K)) := by
    intro v hv
    by_contra out
    exact hv (unit v out)
  rw [finprod_eq_prod_of_mulSupport_subset _ supp] at e
  have arch (v : InfinitePlace K) : 0 < v b ^ v.mult := pow_pos (v.1.pos nb) _
  have fin (v : FinitePlace K) : 0 < v b := v.1.pos nb
  have e' := congrArg log e
  rw [log_mul (prod_pos fun v _ => arch v).ne' (prod_pos fun v _ => fin v).ne',
    log_prod (fun v _ => (arch v).ne'),log_prod (fun v _ => (fin v).ne'),log_one] at e'
  simp only [log_pow] at e'
  exact e'

/-- The signed total weight in the actual approximation domains. -/
theorem weight_eq_mass {ι : Type} [Fintype ι] (S : Finset (FinitePlace K))
    (c : AbsoluteValue K ℝ → ι → ℝ) :
    approxWeight S c = mass S (fun v => ∑ i, c v i) := rfl

/-- For the three-coordinate points both main powers disappear.
Only the logarithmic error envelope E remains. -/
theorem long_mass (S : Finset (FinitePlace K)) {b : K} (nb : b ≠ 0)
    (unit : ∀ v : FinitePlace K, v ∉ S → v b = 1)
    (E : AbsoluteValue K ℝ → ℝ) (i j : ℕ) :
    approxWeight S (longWeights b E i j) = mass S E / j := by
  let l (v : AbsoluteValue K ℝ) := log (v b)
  have e : (fun v => ∑ r, longWeights b E i j v r) =
      (j : ℝ)⁻¹ • (((j : ℝ)+(i : ℝ)) • l + E) := by
    funext v
    simp [longWeights,Fin.sum_univ_succ,div_eq_mul_inv,l]
    <;> ring
  have vanish : mass S l = 0 := mass_log S nb unit
  rw [weight_eq_mass,e,map_smul,map_add,map_smul,vanish]
  simp [div_eq_mul_inv,mul_comm]

/-- For the two-coordinate points the only extra costs are the
gap times the positive log mass and a fixed triangle allowance. -/
theorem short_mass (S : Finset (FinitePlace K)) {b : K} (nb : b ≠ 0)
    (unit : ∀ v : FinitePlace K, v ∉ S → v b = 1)
    (E : AbsoluteValue K ℝ → ℝ) (i j : ℕ) :
    approxWeight S (shortWeights b E i j) =
      (((j:ℝ)-i)*mass S (fun v => max 0 (log (v b))) +
        mass S (fun _ => log 2) + mass S E) / j := by
  let l (v : AbsoluteValue K ℝ) := log (v b)
  let h (v : AbsoluteValue K ℝ) := max 0 (log (v b))
  have e : (fun v => ∑ r, shortWeights b E i j v r) =
      (j : ℝ)⁻¹ • ((i : ℝ) • l + ((j : ℝ)-i) • h + (fun _ => log 2) + E) := by
    funext v
    simp [shortWeights,Fin.sum_univ_succ,div_eq_mul_inv,l,h]
    <;> ring
  have vanish : mass S l = 0 := mass_log S nb unit
  rw [weight_eq_mass,e,map_smul,map_add,map_add,map_add,map_smul,map_smul,vanish]
  simp [h,div_eq_mul_inv,mul_comm]

/-- A common local majorant prevents the absolute-weight budget
from growing with the sampling grid. -/
theorem budget_of_majorant {ι : Type} [Fintype ι] (S : Finset (FinitePlace K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (B : AbsoluteValue K ℝ → ℝ)
    (inf : ∀ v : InfinitePlace K, ∀ i, |c v.1 i| ≤ B v.1)
    (fin : ∀ v ∈ S, ∀ i, |c v.1 i| ≤ B v.1) :
    approxAbsWeight S c ≤ Fintype.card ι * mass S B := by
  have localBound (v : AbsoluteValue K ℝ) (h : ∀ i, |c v i| ≤ B v) :
      (∑ i, |c v i|) ≤ ((Fintype.card ι : ℝ) • B) v := by
    simpa using sum_le_sum (s := (univ : Finset ι)) (fun i _ => h i)
  rw [← smul_eq_mul,← map_smul]
  exact mass_le S (g := fun v => ∑ i, |c v i|) (fun v => localBound _ (inf v))
    (fun v hv => localBound _ (fin v hv))

#print axioms mass_log
#print axioms long_mass
#print axioms short_mass
#print axioms budget_of_majorant
end CriticalArc.Records
