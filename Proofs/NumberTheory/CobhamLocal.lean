import Proofs.NumberTheory.CobhamPrepared

/-!
# Local and restricted height bounds for Section 4

Mathlib's relative height counts a complex place twice. Keeping the
multiplicity inside the product allows the final comparison with the
number-field Subspace Theorem without changing the normalization.
-/

noncomputable section
namespace Cobham
open NumberField Height Filter Real

variable {K : Type} [Field K] [NumberField K]

/-- The places allowed in the local estimates are the normalized
number-field places, including the distinguished complex embedding. -/
def IsPlace (u : AbsoluteValue K ℝ) : Prop :=
  (∃ v : InfinitePlace K, u = v.val) ∨ (∃ v : FinitePlace K, u = v.val)

/-- Product of one local factor per place, with all infinite places
included and only the primes in S included. -/
def restricted (S : Finset (FinitePlace K)) (f : AbsoluteValue K ℝ → ℝ) : ℝ :=
  (∏ v : InfinitePlace K, f v.val ^ v.mult) * ∏ v ∈ S, f v.val

/-- The finite part of a height can be truncated from below. At every
omitted prime the max with 1 ensures a factor of at least 1. -/
private theorem truncate_max (S : Finset (FinitePlace K)) (x : K) :
    (∏ v ∈ S, max (v x) 1) ≤ ∏ᶠ v : FinitePlace K, max (v x) 1 := by
  classical
  by_cases hx : x = 0
  · simp [hx]
  let T := S ∪ (FinitePlace.hasFiniteMulSupport hx).toFinset
  have support : Function.mulSupport (fun v : FinitePlace K => max (v x) 1) ⊆ ↑T := by
    intro v hv
    refine Finset.mem_union.mpr (.inr ((FinitePlace.hasFiniteMulSupport hx).mem_toFinset.mpr ?_))
    apply Function.mem_mulSupport.mpr
    intro eq
    exact Function.mem_mulSupport.mp hv (by simp [eq])
  rw [finprod_eq_prod_of_mulSupport_subset _ support]
  exact Finset.prod_le_prod_of_subset_of_one_le₀ Finset.subset_union_left
    (fun _ _ => zero_le_one.trans (le_max_right _ _)) (fun _ _ _ => le_max_right _ _)

/-- Products over S of a single coordinate are bounded by its full
multiplicative height. This remains valid for the zero coordinate. -/
theorem restricted_le_height (S : Finset (FinitePlace K)) (x : K) :
    restricted S (fun u => u x) ≤ mulHeight₁ x := by
  rw [restricted, NumberField.mulHeight₁_eq]
  refine mul_le_mul (Finset.prod_le_prod₀ (fun v _ => pow_nonneg (apply_nonneg _ _) _)
    fun v _ => pow_le_pow_left₀ (apply_nonneg _ _) (le_max_left _ _) _) ?_
    (Finset.prod_nonneg fun _ _ => apply_nonneg _ _)
    (Finset.prod_nonneg fun _ _ => pow_nonneg (zero_le_one.trans (le_max_right _ _)) _)
  exact (Finset.prod_le_prod₀ (fun _ _ => apply_nonneg _ _) (fun _ _ => le_max_left _ _)).trans
    (truncate_max S x)

/-- The restricted product of a nonzero S-unit without taking
maxima is exactly one by the product formula. -/
theorem restricted_unit (S : Finset (FinitePlace K)) {t : K} (nt : t ≠ 0)
    (unit : ∀ a ∉ S, a t = 1) : restricted S (fun u => u t) = 1 := by
  have support : Function.mulSupport (fun v : FinitePlace K => v t) ⊆ ↑S := by
    intro v hv
    exact by_contra fun h => Function.mem_mulSupport.mp hv (unit v h)
  have eq := NumberField.prod_abs_eq_one nt
  rwa [finprod_eq_prod_of_mulSupport_subset _ support] at eq

/-- Each absolute value is dominated by the multiplicative height,
even at a complex place with multiplicity two. -/
theorem place_le_height {u : AbsoluteValue K ℝ} (hu : IsPlace u) (x : K) :
    u x ≤ mulHeight₁ x := by
  classical
  rw [NumberField.mulHeight₁_eq]
  have arch (v : InfinitePlace K) : 1 ≤ max (v x) 1 ^ v.mult :=
    one_le_pow₀ (le_max_right _ _)
  rcases hu with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · have h := Finset.prod_le_prod_of_subset_of_one_le₀ (f := fun w => max (w x) 1 ^ w.mult)
      (Finset.subset_univ ({v} : Finset (InfinitePlace K)))
      (fun w _ => zero_le_one.trans (arch w)) (fun w _ _ => arch w)
    rw [Finset.prod_singleton] at h
    refine (le_trans (le_max_left (v x) 1) (le_trans ?_ h)).trans (le_mul_of_one_le_right
      (Finset.prod_nonneg fun w _ => zero_le_one.trans (arch w)) (one_le_finprod fun _ => le_max_right _ _))
    exact le_self_pow₀ (le_max_right _ _) InfinitePlace.mult_ne_zero
  · have h := truncate_max {v} x
    rw [Finset.prod_singleton] at h
    exact ((le_max_left _ _).trans h).trans (le_mul_of_one_le_left
      (finprod_nonneg fun _ => zero_le_one.trans (le_max_right _ _))
      (Finset.one_le_prod₀ fun w _ => arch w))

/-- A height bound gives an exponential bound on local size. Applying
it to the inverse gives the reciprocal estimate at a nonzero point. -/
theorem local_upper {u : AbsoluteValue K ℝ} (hu : IsPlace u)
    {x : K} {R : ℝ} (h : logHeight₁ x ≤ R) : u x ≤ exp R := by
  have hh := exp_le_exp.mpr h
  rw [logHeight₁_eq_log_mulHeight₁, exp_log (mulHeight₁_pos x)] at hh
  exact (place_le_height hu x).trans hh

/-- For a nonzero coordinate, normalize by its inverse to control the
loss incurred by replacing its coordinate form. -/
theorem local_lower {u : AbsoluteValue K ℝ} (hu : IsPlace u)
    {x : K} {R : ℝ} (hx : x ≠ 0) (h : logHeight₁ x ≤ R) : exp (-R) ≤ u x := by
  have hh := local_upper hu (x := x⁻¹) (R := R) (by rwa [logHeight₁_inv])
  rw [map_inv₀] at hh
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (u.pos_iff.mpr hx)]
  exact hh

/-- Translating a coordinate by any integer power of a fixed S-unit
has no cost in the restricted product, even for a negative exponent. -/
theorem translate_product (S : Finset (FinitePlace K)) {t : K} (nt : t ≠ 0)
    (unit : ∀ a ∉ S, a t = 1) (m : ℤ) (x : K) :
    restricted S (fun u => u (t ^ m * x)) = restricted S (fun u => u x) := by
  have h := restricted_unit S (zpow_ne_zero m nt) (by
    intro v hv
    rw [map_zpow₀, unit v hv, one_zpow])
  unfold restricted at *
  simp only [map_mul, mul_pow, Finset.prod_mul_distrib]
  rw [mul_mul_mul_comm, h, one_mul]

omit [NumberField K] in
/-- Integer powers at the chosen place have a real exponential expression.
Nonvanishing is essential when passing through the logarithm. -/
theorem place_zpow (u : AbsoluteValue K ℝ) {t : K} (nt : t ≠ 0) (m : ℤ) :
    u (t ^ m) = exp ((m : ℝ) * log (u t)) := by
  rw [map_zpow₀, ← log_zpow, exp_log (zpow_pos (u.pos_iff.mpr nt) m)]

/-- Given any fixed constant, eventually exp(N) dominates it. The constant
may depend on a support fixed after B, while the coefficient of N is one. -/
theorem absorb_constant {F : Ultrafilter ℕ} (free : (F : Filter ℕ) ≤ atTop)
    {N : ℕ → ℕ} (large : ∀ n, n+1 ≤ N n) (c : ℝ) :
    ∀ᶠ n in F, c < exp (N n) := by
  obtain ⟨m, hm⟩ := exists_nat_gt c
  filter_upwards [(eventually_ge_atTop m).filter_mono free] with n hn
  have le : (m : ℝ) ≤ N n := by exact_mod_cast hn.trans ((Nat.le_succ n).trans (large n))
  exact (hm.trans_le le).trans_le (by linarith [add_one_le_exp (N n : ℝ)])

#print axioms place_zpow
#print axioms absorb_constant
#print axioms translate_product
#print axioms restricted_le_height
#print axioms restricted_unit
#print axioms place_le_height
#print axioms local_upper
#print axioms local_lower

end Cobham
