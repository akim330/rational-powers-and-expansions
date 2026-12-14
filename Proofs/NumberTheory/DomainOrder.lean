import Proofs.NumberTheory.DomainGrid

/-!
# Dependence on the inverse saving

Keep dimension and the form budget fixed while the normalized
saving is d/R. The exceptional interval width grows only linearly
in R. The total sample bound is at most C R² log R. The constants
and all threshold inequalities are explicit.
-/
noncomputable section
namespace CriticalArc.Records
open NumberField NumberField.FormSystem Real

/-- The coefficient of the leading term in the interval estimate. -/
def chainCoefficient (n : ℕ) (d : ℝ) : ℝ :=
  64000 * (n : ℝ)^8 * 4^n / d^2

/-- The additive two in chainBound costs at most two more units
of R² log R once log R is at least one. -/
theorem chain_order {n s : ℕ} (hn : 0 < n) (hs : 0 < s) {d R : ℝ}
    (hd : 0 < d) (hr : 1 ≤ R) (lr : 1 ≤ log R) (fixed : log (64*n*s/d) ≤ log R) :
    chainBound n s (d/R) ≤ (2*chainCoefficient n d+2)*(R^2*log R) := by
  have rp := zero_lt_one.trans_le hr
  have c : 0 ≤ chainCoefficient n d := by unfold chainCoefficient; positivity
  have geo : 1 ≤ R^2*log R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr) lr
  have logBound : log (64*n*s/(d/R)) ≤ 2*log R := by
    rw [div_div_eq_mul_div, mul_div_right_comm,Real.log_mul (by positivity) rp.ne']
    linarith
  have eq : 64000*(n : ℝ)^8*4^n / (d/R)^2 = chainCoefficient n d*R^2 := by
    unfold chainCoefficient
    rw [div_pow,div_div_eq_mul_div,mul_div_right_comm]
  rw [chainBound,eq]
  linarith [mul_le_mul_of_nonneg_left logBound (mul_nonneg c (sq_nonneg R))]

/-- The interval-width requirement follows from a square ratio
of integer heights as soon as R exceeds one fixed constant. -/
theorem cut_separated {s : ℕ} {d R u v : ℝ} (hd : 0 < d)
    (rp : 0 < R) (hu : 0 ≤ u) (size : log (3*s) ≤ d*R) (sep : R^2*u ≤ v) :
    cutRatio s (d/R)*u ≤ v := by
  have h : cutRatio s (d/R) ≤ R^2 := by
    rw [cutRatio,div_div_eq_mul_div,div_le_iff₀ hd]
    exact (mul_le_mul_of_nonneg_right size rp.le).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_right h hu).trans sep

/-- A constant depending on dimension, number of places and d.
The log threshold in chain_order also depends on the form budget. -/
def sampleCoefficient (n t : ℕ) (d : ℝ) : ℝ :=
  (familyCount n t : ℝ)*(2+(((n^n)^t : ℕ) : ℝ) *
    (60*n*(n+3)*(2*chainCoefficient n d+2)))

/-- Convert precisely the right hand side of domain_grid_count to
the hypothesis used by gain_of_grid_bound. -/
theorem sample_order {n s : ℕ} (t : ℕ) (hn : 0 < n) (hs : 0 < s) {d R : ℝ}
    (hd : 0 < d) (hr : 1 ≤ R) (lr : 1 ≤ log R) (fixed : log (64*n*s/d) ≤ log R) :
    (familyCount n t : ℝ) *
      (2+(((n^n)^t : ℕ) : ℝ)*(60*n*(n+3)*chainBound n s (d/R))) ≤
      sampleCoefficient n t d * R^2 * log R := by
  let H := R^2*log R
  have geo : 1 ≤ H := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr) lr
  have h := chain_order hn hs hd hr lr fixed
  let A : ℝ := (((n^n)^t : ℕ) : ℝ)
  have ac : 0 ≤ A*(60*n*(n+3)) := by unfold A; positivity
  have bound : 2+A*(60*n*(n+3)*chainBound n s (d/R)) ≤
      (2+A*(60*n*(n+3)*(2*chainCoefficient n d+2)))*H := by
    unfold H at *
    linarith [mul_le_mul_of_nonneg_left h ac]
  have z := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) (familyCount n t))
  exact z.trans_eq (by unfold sampleCoefficient A H; ring)

/-- The saving parameter for a grid with ratio R² has this
specific form. Multiplication of the two denominators is exact. -/
theorem delta_ratio (n : ℕ) (ε A R : ℝ) :
    domainDelta n (ε/R) A = domainDelta n ε A / R := by
  rw [domainDelta,domainDelta,div_right_comm]

/-- At all sufficiently large integer R a single constant controls
the count for the given dimension, forms budget and base saving.
In particular the result is uniform in the number of weight tuples. -/
theorem eventual_sample_order {n s : ℕ} (t : ℕ) (hn : 0 < n) (hs : 0 < s)
    {d : ℝ} (hd : 0 < d) :
    ∀ᶠ R : ℕ in Filter.atTop,
      (familyCount n t : ℝ) *
        (2+(((n^n)^t : ℕ) : ℝ)*(60*n*(n+3)*chainBound n s (d/R))) ≤
        sampleCoefficient n t d * R^2 * log R := by
  have grow := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [Filter.eventually_ge_atTop 1,grow.eventually_ge_atTop 1,
    grow.eventually_ge_atTop (log (64*n*s/d))] with R hr lr fixed
  exact sample_order t hn hs hd (by exact_mod_cast hr) lr fixed

#print axioms eventual_sample_order
#print axioms chain_order
#print axioms sample_order
end CriticalArc.Records
