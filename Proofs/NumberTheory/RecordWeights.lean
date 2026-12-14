import Proofs.NumberTheory.SubspaceTheorem
import Proofs.NumberTheory.CobhamRows

/-!
# The actual two- and three-coordinate systems for a record

The coefficient may vary with the place, but is fixed across all
samples. At a finite place it is zero, so the forms are coordinates.
The parameter E is a logarithmic error bound before dividing by the
logarithmic level j. The signed weights of the two powers cancel by
the product formula. Combining them costs only the separation times
the height, plus the fixed triangle-inequality allowance.
-/
noncomputable section
namespace CriticalArc.Records
open NumberField Module Finset Real
open scoped Classical
variable {K : Type} [Field K]

/-- The two powers are separate. A zero coefficient gives the identity. -/
def longForms (x : AbsoluteValue K ℝ → K) (v : AbsoluteValue K ℝ) :
    Fin 3 → Dual K (Fin 3 → K) :=
  let row (i : Fin 3) : Dual K (Fin 3 → K) := LinearMap.proj i
  ![row 0,row 1,row 2 - x v • (row 0 - row 1)]

/-- For short gaps use the difference of powers as one coordinate. -/
def shortForms (x : AbsoluteValue K ℝ → K) (v : AbsoluteValue K ℝ) :
    Fin 2 → Dual K (Fin 2 → K) :=
  ![LinearMap.proj 0,LinearMap.proj 1 - x v • LinearMap.proj 0]

/-- Both systems are triangular in reverse coordinate order. -/
theorem long_independent (x : AbsoluteValue K ℝ → K) (v : AbsoluteValue K ℝ) :
    LinearIndependent K (longForms x v) := by
  apply Cobham.triangular_duals (fun i => 2-i.val)
  · intro i
    fin_cases i <;> simp [longForms,Pi.single_apply]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [longForms,Pi.single_apply]

theorem short_independent (x : AbsoluteValue K ℝ → K) (v : AbsoluteValue K ℝ) :
    LinearIndependent K (shortForms x v) := by
  apply Cobham.triangular_duals (fun i => 1-i.val)
  · intro i
    fin_cases i <;> simp [shortForms]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [shortForms]

/-- Logarithmic exponents for the long-gap case. -/
def longWeights (b : K) (E : AbsoluteValue K ℝ → ℝ) (i j : ℕ)
    (v : AbsoluteValue K ℝ) : Fin 3 → ℝ :=
  ![(j:ℝ)*log (v b)/j,(i:ℝ)*log (v b)/j,E v/j]

/-- Bound the difference by twice the larger power. Keeping the
same allowance at finite places simplifies the finite sum of weights. -/
def shortWeights (b : K) (E : AbsoluteValue K ℝ → ℝ) (i j : ℕ)
    (v : AbsoluteValue K ℝ) : Fin 2 → ℝ :=
  ![((i:ℝ)*log (v b)+((j:ℝ)-i)*max 0 (log (v b))+log 2)/j,E v/j]

/-- A positive logarithmic level turns each log bound into an
inequality with the exact normalization of approxDomain. -/
theorem level_eq {j : ℕ} (jp : 0 < j) (a : ℝ) :
    (Real.exp j)^(a/(j : ℝ)) = Real.exp a := by
  have j0 : (j : ℝ) ≠ 0 := by positivity
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,mul_div_cancel₀ _ j0]

/-- The exact size of a power at a place with positive base value. -/
theorem power_eval (v : AbsoluteValue K ℝ) {b : K} (nb : b ≠ 0) (i : ℕ) :
    v (b^i) = Real.exp (i*Real.log (v b)) := by
  rw [map_pow,Real.exp_nat_mul,Real.exp_log (v.pos nb)]

/-- The logarithm of the larger power can be written without a
case split when the exponent difference is nonnegative. -/
theorem diff_eval (v : AbsoluteValue K ℝ) {b : K} (nb : b ≠ 0)
    {i j : ℕ} (le : i ≤ j) :
    v (b^j-b^i) ≤ Real.exp ((i:ℝ)*log (v b)+((j:ℝ)-i)*max 0 (log (v b))+log 2) := by
  let z := (i:ℝ)*log (v b)+((j:ℝ)-i)*max 0 (log (v b))
  have h : 0 ≤ (j:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast le)
  have lo : (i:ℝ)*log (v b) ≤ z := le_add_of_nonneg_right
    (mul_nonneg h (le_max_left _ _))
  have hi : (j:ℝ)*log (v b) ≤ z := by
    unfold z
    linarith [mul_le_mul_of_nonneg_left (le_max_right 0 (log (v b))) h]
  refine (v.sub_le_add _ _).trans ?_
  rw [power_eval v nb,power_eval v nb,Real.exp_add _ (log 2),Real.exp_log (by norm_num : (0:ℝ)<2)]
  exact (add_le_add (Real.exp_le_exp.mpr hi) (Real.exp_le_exp.mpr lo)).trans_eq
    (by unfold z; ring)

variable [NumberField K]

/-- Local estimates used for the last coordinate of both systems.
At primes outside S the difference is integral and the base is a unit. -/
structure LocalBounds (S : Finset (FinitePlace K)) (x : AbsoluteValue K ℝ → K)
    (b D : K) (E : AbsoluteValue K ℝ → ℝ) (i j : ℕ) : Prop where
  /-- A power of the base can be inverted. -/
  nonzero : b ≠ 0
  /-- First occurrence is strictly before the second. -/
  before : i < j
  /-- A common finite support for the base's non-unit places. -/
  units : ∀ v : FinitePlace K, v ∉ S → v b = 1
  /-- Integer lifts and integral digit evaluations have this property. -/
  integral : ∀ v : FinitePlace K, v D ≤ 1
  /-- All finite rows evaluate the raw coordinates. -/
  inactive : ∀ v ∈ S, x v.1 = 0
  /-- No saving is required on the last finite coordinate. -/
  zero : ∀ v ∈ S, E v.1 = 0
  /-- At the real embedding this comes from matching. At other
  embeddings it is a bound on a conjugate of the same expression. -/
  arch : ∀ v : InfinitePlace K, v (D-x v.1*(b^j-b^i)) ≤ exp (E v.1)

variable {S : Finset (FinitePlace K)} {x : AbsoluteValue K ℝ → K} {b D : K}
  {E : AbsoluteValue K ℝ → ℝ} {i j : ℕ}

/-- Actual points satisfy every inequality in the long-gap domain. -/
theorem LocalBounds.long_domain (h : LocalBounds S x b D E i j) :
    ![b^j,b^i,D] ∈ approxDomain S (longForms x) (longWeights b E i j) (exp j) := by
  have jp := Nat.zero_lt_of_lt h.before
  have loc (v : AbsoluteValue K ℝ) (e : v (D-x v*(b^j-b^i)) ≤ exp (E v)) :
      ∀ r, v (longForms x v r ![b^j,b^i,D]) ≤ (exp j)^(longWeights b E i j v r) := by
    intro r
    fin_cases r <;> simp [longForms,longWeights,level_eq jp,power_eval v h.nonzero,e]
  refine ⟨fun v => loc v.1 (h.arch v),?_,?_⟩
  · intro v hv
    apply loc
    rw [h.inactive v hv,h.zero v hv,zero_mul,sub_zero,exp_zero]
    exact h.integral v
  · intro v hv r
    fin_cases r <;> simp [map_pow,h.units v hv,h.integral v]

/-- At omitted finite places the difference of two integral powers
is integral by the strong triangle inequality, without the factor 2. -/
theorem LocalBounds.short_domain (h : LocalBounds S x b D E i j) :
    ![b^j-b^i,D] ∈ approxDomain S (shortForms x) (shortWeights b E i j) (exp j) := by
  have jp := Nat.zero_lt_of_lt h.before
  have loc (v : AbsoluteValue K ℝ) (e : v (D-x v*(b^j-b^i)) ≤ exp (E v)) :
      ∀ r, v (shortForms x v r ![b^j-b^i,D]) ≤ (exp j)^(shortWeights b E i j v r) := by
    intro r
    fin_cases r
    · simpa [shortForms,shortWeights,level_eq jp] using diff_eval v h.nonzero h.before.le
    · simpa [shortForms,shortWeights,level_eq jp] using e
  refine ⟨fun v => loc v.1 (h.arch v),?_,?_⟩
  · intro v hv
    apply loc
    rw [h.inactive v hv,h.zero v hv,zero_mul,sub_zero,exp_zero]
    exact h.integral v
  · intro v hv r
    fin_cases r
    · change v (b^j-b^i) ≤ 1
      rw [sub_eq_add_neg]
      exact (FinitePlace.add_le v _ _).trans (by simp [map_pow,h.units v hv])
    · exact h.integral v

#print axioms long_independent
#print axioms short_independent
#print axioms LocalBounds.long_domain
#print axioms LocalBounds.short_domain
end CriticalArc.Records
