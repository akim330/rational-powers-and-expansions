import Proofs.NumberTheory.DomainOrder

/-!
# Uniform constants for sampled approximation domains

The explicit threshold in the domain theorem contains a product of
the form height with the inverse saving. This file retains that term.
At saving ε/R and form height at most F H it suffices to start at
a fixed multiple of R H. All constants precede the choices of forms,
points, exponents and even the cardinality of the sampled set.
-/
noncomputable section
namespace CriticalArc.Records
open NumberField NumberField.FormSystem Real Module Filter
open scoped Classical

/-- A simultaneous dilation in the height and inverse saving costs
at most their product. The factor H on the pure logarithm and the
factor R on the additive height only enlarge the bound. -/
theorem threshold_scale {n d s : ℕ} (hn : 1 ≤ n) (hd : 0 < d)
    {ε D F H R x : ℝ} (ep : 0 < ε) (dp : 0 < D) (fp : 0 ≤ F)
    (hh : 1 ≤ H) (hr : 1 ≤ R) (hx : x ≤ F*H) :
    domainThreshold n d s (ε/R) D x ≤ domainThreshold n d s ε D F * R * H := by
  have hp : 0 < H := zero_lt_one.trans_le hh
  have rp : 0 < R := zero_lt_one.trans_le hr
  let a := log n.factorial + n * F / d
  let δ := domainDelta n ε D
  have pos : 0 < δ := by unfold δ domainDelta; positivity
  have lf := Real.log_nonneg (Nat.one_le_cast.mpr (Nat.factorial_pos n))
  have ln := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have ap : 0 ≤ a := by unfold a; positivity
  have ha : log n.factorial + n*x/d ≤ a*H := by
    unfold a
    rw [add_mul]
    refine add_le_add (le_mul_of_one_le_right lf hh) ?_
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n))
      (Nat.cast_nonneg d)).trans_eq (by ring)
  have hb := ha.trans (le_mul_of_one_le_left (mul_nonneg ap hp.le) hr)
  rw [domainThreshold, domainThreshold, delta_ratio]
  change _ ≤ d / (2*D) * (a + log n / δ + ((s+n).choose n : ℝ) * a / (n*δ)) * R * H
  rw [div_div_eq_mul_div,← mul_div_assoc (n:ℝ) δ R,div_div_eq_mul_div]
  calc
    _ ≤ d / (2*D) * (R*(a*H) + log n * R / δ * H +
        ((s+n).choose n : ℝ) * (a*H) * R / (n*δ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (add_le_add hb (le_mul_of_one_le_right (by positivity) hh))
        (by gcongr)
    _ = _ := by ring

variable {K : Type} [Field K] [NumberField K]

/-- The count property for a fixed dimension. J controls the
starting scale and C controls the number of samples. H can vary
from one record to another. The measure of height is entrywise. -/
def DomainEstimate (S : Finset (FinitePlace K)) (n : ℕ)
    (ε D F C J : ℝ) (R : ℕ) : Prop :=
  ∀ (H : ℝ), 1 ≤ H →
  ∀ (L : AbsoluteValue K ℝ → Fin n → Dual K (Fin n → K)),
    (∀ v, LinearIndependent K (L v)) → formLogHeight S L ≤ F*H →
  ∀ (A : Finset ℕ) (X : ℕ → Fin n → K) (j : ℕ → ℕ)
    (c : ℕ → AbsoluteValue K ℝ → Fin n → ℝ),
    (∀ i ∈ A, 0 < j i ∧ J*R*H ≤ j i) →
    (∀ i ∈ A, approxWeight S (c i) ≤ -(ε/R)) →
    (∀ i ∈ A, (Fintype.card (InfinitePlace K) + S.card)*approxAbsWeight S (c i) ≤ D) →
    (∀ i ∈ A, X i ∈ approxDomain S L (c i) (exp (j i))) →
    (∀ i ∈ A, ∀ l ∈ A, i < l → R^2*j i ≤ j l) →
    (∀ V : Submodule K (Fin n → K), V ≠ ⊤ → ∀ i ∈ A, ∀ l ∈ A, ∀ m ∈ A,
      i < l → l < m → X i ∈ V → X l ∈ V → X m ∈ V → False) →
    (A.card : ℝ) ≤ C*R^2*log R

/-- Fix the number of places once. Bounding the number of forms
by the number of local rows works for every record and allows the
interval theorem to be used without an input-dependent cutoff. -/
theorem uniform_domains (S : Finset (FinitePlace K)) {n : ℕ} (hn : 2 ≤ n)
    {ε D F : ℝ} (ep : 0 < ε) (eu : ε ≤ 1) (dp : 1 ≤ D) (fp : 0 ≤ F) :
    ∃ C J : ℝ, 0 < C ∧ 0 < J ∧ ∀ᶠ R : ℕ in atTop, DomainEstimate S n ε D F C J R := by
  let t := Fintype.card (InfinitePlace K) + S.card
  let s := n*t
  let r := s+n+t
  let δ := domainDelta n ε D
  let J := domainThreshold n (finrank ℚ K) s ε D F
  have hD := zero_lt_one.trans_le dp
  have np : 0 < n := by omega
  have dr : 0 < δ := by unfold δ domainDelta; positivity
  have pr : 0 < r := by unfold r; omega
  have places : t ≤ r^n :=
    (show t ≤ r by unfold r; omega).trans (Nat.le_self_pow (by omega) _)
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  refine ⟨max 1 (sampleCoefficient n t δ), max 1 J,
    zero_lt_one.trans_le (le_max_left _ _), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [eventual_sample_order t np pr dr, eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (log (3*r)/δ)]
    with R count pos big
  have hr : 1 ≤ (R : ℝ) := by exact_mod_cast pos
  have rp := zero_lt_one.trans_le hr
  have logp := log_nonneg hr
  have size : log (3*r) ≤ δ*R := by rw [mul_comm δ]; exact (div_le_iff₀ dr).mp big
  intro H hh L indep height A X j c large saving budget localBounds sep sparse
  have ub : ε/R ≤ 4 * (Fintype.card (Fin n) : ℝ) * D := by
    rw [Fintype.card_fin]
    exact (div_le_self ep.le hr).trans (eu.trans (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast np)) dp))
  have bound := threshold_scale (s := s) (d := finrank ℚ K) (n := n) np finrank_pos
    ep hD fp hh hr height
  have h := domain_grid_count S L (fun _ => indep _) (fun _ _ => indep _)
    A X (fun i => exp (j i)) c (div_pos ep rp) ub saving budget
    (s := s) (R := r) (X₀ := J*R*H) (by simpa [s,t] using formCount_le S L)
    (by rw [Fintype.card_fin]; unfold r; omega)
    (by rw [Fintype.card_fin]; exact places)
    (by rw [Fintype.card_fin]; exact bound)
    (by
      intro i hi
      have hp := (large i hi).1
      refine ⟨Real.one_lt_exp_iff.mpr (by positivity), ?_⟩
      rw [Real.log_exp]
      apply le_trans _ (large i hi).2
      have : 0 < H := zero_lt_one.trans_le hh
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right _ J) rp.le) this.le)
    localBounds
    (by
      intro i hi l hl lt
      rw [log_exp,log_exp,Fintype.card_fin,delta_ratio]
      exact cut_separated dr rp (Nat.cast_nonneg _) size (by exact_mod_cast sep i hi l hl lt))
    sparse
  simp only [Fintype.card_fin, delta_ratio] at h
  exact (h.trans count).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right _ _) (sq_nonneg _)) logp)

#print axioms uniform_domains
end CriticalArc.Records
