import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.Order.WellQuasiOrder
import Mathlib.Data.Finsupp.PWO
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finset.Finsupp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Combinatorics.Matroid.Map
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Algebraic.MvPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
Adapted for Lean 4.36 from rwst/Subspace-Theorems at commit
30cdebcd87e4d990b3f08e1b3828b3bda7883c06. See Subspace-LICENSE.txt.
The original copyright and authorship are recorded at each source
boundary. The port reuses the local qualitative development, groups
imports and encloses the source files in individual Lean sections.
-/

-- Upstream file STForMathlib/RingTheory/MvPolynomial/AgreeAbove.lean
section IntervalSource36
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






-- Used only inside proofs.



/-!
# Polynomials agreeing in high degrees

`MvPolynomial.AgreeAbove n P Q` says that `P` and `Q` have the same coefficients in every total
degree `≥ n`. For polynomials of total degree `≤ n` it says that they have the same top form. The
relation is compatible with sums, and with products under degree bounds, and substituting
`X i + (constant)` for the variables preserves it (`MvPolynomial.agreeAbove_aeval`). This is the
calculus behind the leading coefficients of Hilbert polynomials.

## Main statements

* `MvPolynomial.AgreeAbove.mul`, `MvPolynomial.AgreeAbove.prod`: products of polynomials of
  bounded degree.
* `MvPolynomial.agreeAbove_aeval`: substitutions `X i ↦ X i + c i` keep the top form.
* `MvPolynomial.coeff_sum_of_agreeAbove`, `MvPolynomial.totalDegree_sum_of_agreeAbove`: the top
  coefficients and the total degree of a sum of polynomials, each with a monomial as its top form
  and all coefficients of these monomials positive.
-/



open Finset

variable {ι R : Type*}

namespace MvPolynomial

section CommRing

variable [CommRing R]

/-- `P` and `Q` have the same coefficients in every total degree `≥ n`. -/
def AgreeAbove (n : ℕ) (P Q : MvPolynomial ι R) : Prop :=
  ∀ α : ι →₀ ℕ, n ≤ α.degree → P.coeff α = Q.coeff α

namespace AgreeAbove

variable {n m : ℕ} {P P' Q Q' : MvPolynomial ι R}

@[refl] theorem refl (n : ℕ) (P : MvPolynomial ι R) : AgreeAbove n P P := fun _ _ ↦ rfl

theorem symm (h : AgreeAbove n P Q) : AgreeAbove n Q P := fun α hα ↦ (h α hα).symm

theorem trans (h : AgreeAbove n P Q) (h' : AgreeAbove n Q Q') : AgreeAbove n P Q' :=
  fun α hα ↦ (h α hα).trans (h' α hα)

theorem mono (h : AgreeAbove n P Q) (hnm : n ≤ m) : AgreeAbove m P Q :=
  fun α hα ↦ h α (hnm.trans hα)

theorem add (h : AgreeAbove n P P') (h' : AgreeAbove n Q Q') :
    AgreeAbove n (P + Q) (P' + Q') := fun α hα ↦ by
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h α hα, h' α hα]

theorem sub (h : AgreeAbove n P P') (h' : AgreeAbove n Q Q') :
    AgreeAbove n (P - Q) (P' - Q') := fun α hα ↦ by rw [coeff_sub, coeff_sub, h α hα, h' α hα]

theorem C_mul (h : AgreeAbove n P P') (a : R) : AgreeAbove n (C a * P) (C a * P') :=
  fun α hα ↦ by rw [coeff_C_mul, coeff_C_mul, h α hα]

theorem smul (h : AgreeAbove n P P') (a : R) : AgreeAbove n (a • P) (a • P') :=
  fun α hα ↦ by rw [coeff_smul, coeff_smul, h α hα]

/-- Agreeing in every degree `≥ 0` is equality. -/
theorem eq_of_zero (h : AgreeAbove 0 P Q) : P = Q :=
  MvPolynomial.ext _ _ fun α ↦ h α (Nat.zero_le _)

theorem sum {τ : Type*} {s : Finset τ} {f f' : τ → MvPolynomial ι R}
    (h : ∀ t ∈ s, AgreeAbove n (f t) (f' t)) : AgreeAbove n (∑ t ∈ s, f t) (∑ t ∈ s, f' t) :=
  fun α hα ↦ by
    rw [coeff_sum, coeff_sum]
    exact Finset.sum_congr rfl fun t ht ↦ h t ht α hα

end AgreeAbove

theorem coeff_eq_zero_of_totalDegree_lt_degree {P : MvPolynomial ι R} {α : ι →₀ ℕ}
    (h : P.totalDegree < α.degree) : P.coeff α = 0 :=
  coeff_eq_zero_of_totalDegree_lt (by rwa [← Finsupp.degree_apply])

theorem totalDegree_le_of_forall_coeff_eq_zero {n : ℕ} {P : MvPolynomial ι R}
    (h : ∀ α : ι →₀ ℕ, n < α.degree → P.coeff α = 0) : P.totalDegree ≤ n := by
  refine Finset.sup_le fun v hv ↦ ?_
  by_contra hlt
  refine mem_support_iff.mp hv (h v ?_)
  rw [Finsupp.degree_apply]
  exact lt_of_not_ge hlt

/-- A polynomial agreeing above `n` with one of total degree `≤ n` has total degree `≤ n`. -/
theorem AgreeAbove.totalDegree_le {n : ℕ} {P Q : MvPolynomial ι R} (h : AgreeAbove n P Q)
    (hQ : Q.totalDegree ≤ n) : P.totalDegree ≤ n :=
  totalDegree_le_of_forall_coeff_eq_zero fun α hα ↦ by
    rw [h α hα.le, coeff_eq_zero_of_totalDegree_lt_degree (hQ.trans_lt hα)]

theorem AgreeAbove.mul {n m : ℕ} {P P' Q Q' : MvPolynomial ι R} (h : AgreeAbove n P P')
    (h' : AgreeAbove m Q Q') (hP : P.totalDegree ≤ n) (hP' : P'.totalDegree ≤ n)
    (hQ : Q.totalDegree ≤ m) (hQ' : Q'.totalDegree ≤ m) :
    AgreeAbove (n + m) (P * Q) (P' * Q') := fun α hα ↦ by
  classical
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have hdeg : x.1.degree + x.2.degree = α.degree := by rw [← map_add, hx]
  rcases lt_trichotomy x.1.degree n with h1 | h1 | h1
  · have h2 : m < x.2.degree := by omega
    rw [coeff_eq_zero_of_totalDegree_lt_degree (hQ.trans_lt h2),
      coeff_eq_zero_of_totalDegree_lt_degree (hQ'.trans_lt h2), mul_zero, mul_zero]
  · rw [h x.1 h1.ge, h' x.2 (by omega)]
  · rw [coeff_eq_zero_of_totalDegree_lt_degree (hP.trans_lt h1),
      coeff_eq_zero_of_totalDegree_lt_degree (hP'.trans_lt h1), zero_mul, zero_mul]

theorem AgreeAbove.prod {τ : Type*} {s : Finset τ} {n : τ → ℕ} {f f' : τ → MvPolynomial ι R}
    (h : ∀ t ∈ s, AgreeAbove (n t) (f t) (f' t)) (hf : ∀ t ∈ s, (f t).totalDegree ≤ n t)
    (hf' : ∀ t ∈ s, (f' t).totalDegree ≤ n t) :
    AgreeAbove (∑ t ∈ s, n t) (∏ t ∈ s, f t) (∏ t ∈ s, f' t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AgreeAbove.refl 0 (1 : MvPolynomial ι R)
  | insert t s ht ih =>
    rw [Finset.sum_insert ht, Finset.prod_insert ht, Finset.prod_insert ht]
    refine (h t (mem_insert_self t s)).mul
      (ih (fun u hu ↦ h u (mem_insert_of_mem hu)) (fun u hu ↦ hf u (mem_insert_of_mem hu))
        fun u hu ↦ hf' u (mem_insert_of_mem hu))
      (hf t (mem_insert_self t s)) (hf' t (mem_insert_self t s)) ?_ ?_
    · exact (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun u hu ↦
        hf u (mem_insert_of_mem hu))
    · exact (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun u hu ↦
        hf' u (mem_insert_of_mem hu))

theorem AgreeAbove.pow {P P' : MvPolynomial ι R} (h : AgreeAbove 1 P P')
    (hP : P.totalDegree ≤ 1) (hP' : P'.totalDegree ≤ 1) (k : ℕ) :
    AgreeAbove k (P ^ k) (P' ^ k) := by
  simpa using AgreeAbove.prod (s := Finset.range k) (n := fun _ ↦ 1) (fun _ _ ↦ h)
    (fun _ _ ↦ hP) (fun _ _ ↦ hP')

theorem totalDegree_X_le_one (i : ι) : (X i : MvPolynomial ι R).totalDegree ≤ 1 := by
  refine (totalDegree_monomial_le _ _).trans ?_
  simp

theorem totalDegree_X_add_C_le_one (i : ι) (c : R) : (X i + C c).totalDegree ≤ 1 :=
  (totalDegree_add _ _).trans (max_le (totalDegree_X_le_one i) (by simp))

theorem totalDegree_C_mul_le (a : R) (P : MvPolynomial ι R) :
    (C a * P).totalDegree ≤ P.totalDegree :=
  (totalDegree_mul _ _).trans (by simp)

theorem totalDegree_pow_le_of_le_one {P : MvPolynomial ι R} (hP : P.totalDegree ≤ 1) (k : ℕ) :
    (P ^ k).totalDegree ≤ k :=
  (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left k hP)

theorem agreeAbove_X_add_C (i : ι) (c : R) : AgreeAbove 1 (X i + C c) (X i) := fun α hα ↦ by
  classical
  have : α ≠ 0 := by
    rintro rfl
    simp at hα
  simp [AddMonoidAlgebra.coeff_add, coeff_C, Ne.symm this]

/-- Substituting for each variable `X i` a polynomial of degree `≤ 1` does not raise the total
degree. -/
theorem totalDegree_aeval_le {f : ι → MvPolynomial ι R} (hf : ∀ i, (f i).totalDegree ≤ 1)
    (P : MvPolynomial ι R) : (aeval f P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun v hv ↦ ?_)
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_C_mul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  exact (Finset.sum_le_sum fun i _ ↦ totalDegree_pow_le_of_le_one (hf i) _).trans
    (le_totalDegree hv)

/-- Substituting for each variable `X i` a polynomial of degree `≤ 1` that agrees with `X i` in
degree `1` does not change the coefficients of top degree. -/
theorem agreeAbove_aeval {f : ι → MvPolynomial ι R} (hf : ∀ i, AgreeAbove 1 (f i) (X i))
    (hf' : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial ι R) :
    AgreeAbove P.totalDegree (aeval f P) P := by
  have key : ∀ v ∈ P.support, AgreeAbove P.totalDegree (aeval f (monomial v (P.coeff v)))
      (monomial v (P.coeff v)) := by
    intro v hv
    rw [aeval_monomial, monomial_eq, algebraMap_eq]
    refine AgreeAbove.C_mul ?_ _
    have hv' : ∑ i ∈ v.support, v i ≤ P.totalDegree := le_totalDegree hv
    refine AgreeAbove.mono ?_ hv'
    exact AgreeAbove.prod (fun i _ ↦ (hf i).pow (hf' i) (totalDegree_X_le_one i) _)
      (fun i _ ↦ totalDegree_pow_le_of_le_one (hf' i) _)
      fun i _ ↦ totalDegree_pow_le_of_le_one (totalDegree_X_le_one i) _
  have := AgreeAbove.sum key
  rwa [← map_sum, ← P.as_sum] at this

/-- **Top coefficients of a sum.** If each `Q t` has total degree `≤ |m t|` and top form the
monomial `c t · T^{m t}`, then in every degree `≥ max |m t|` the coefficient of `T^α` in `∑ Q t` is
the sum of the `c t` with `m t = α`. -/
theorem coeff_sum_of_agreeAbove [DecidableEq ι] {τ : Type*} {s : Finset τ}
    {Q : τ → MvPolynomial ι R} {m : τ → ι →₀ ℕ} {c : τ → R}
    (hQ : ∀ t ∈ s, AgreeAbove (m t).degree (Q t) (monomial (m t) (c t)))
    {α : ι →₀ ℕ} (hα : ∀ t ∈ s, (m t).degree ≤ α.degree) :
    (∑ t ∈ s, Q t).coeff α = ∑ t ∈ s with m t = α, c t := by
  classical
  rw [coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [hQ t ht α (hα t ht), coeff_monomial]

end CommRing

section Ordered

variable [CommRing R] [PartialOrder R] [IsStrictOrderedRing R]

/-- **Total degree of a sum.** If each `Q t` has total degree `≤ |m t|` and top form the monomial
`c t · T^{m t}` with `c t > 0`, then no cancellation occurs among the top forms, and
`∑ Q t` has total degree `max |m t|`. -/
theorem totalDegree_sum_of_agreeAbove {τ : Type*} {s : Finset τ} {Q : τ → MvPolynomial ι R}
    {m : τ → ι →₀ ℕ} {c : τ → R}
    (hQ : ∀ t ∈ s, AgreeAbove (m t).degree (Q t) (monomial (m t) (c t)))
    (hdeg : ∀ t ∈ s, (Q t).totalDegree ≤ (m t).degree) (hc : ∀ t ∈ s, 0 < c t) :
    (∑ t ∈ s, Q t).totalDegree = s.sup fun t ↦ (m t).degree := by
  classical
  refine le_antisymm ((totalDegree_finsetSum _ _).trans (Finset.sup_mono_fun hdeg)) ?_
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨t₀, ht₀, hmax⟩ := s.exists_max_image (fun t ↦ (m t).degree) hs
  rw [Finset.sup_le_iff.mpr hmax |>.antisymm (Finset.le_sup (f := fun t ↦ (m t).degree) ht₀)]
  have hcoeff := coeff_sum_of_agreeAbove hQ (α := m t₀) hmax
  have hpos : 0 < ∑ t ∈ s with m t = m t₀, c t :=
    Finset.sum_pos (fun t ht ↦ hc t (Finset.mem_filter.mp ht).1) ⟨t₀, by simp [ht₀]⟩
  have hmem : m t₀ ∈ (∑ t ∈ s, Q t).support := by
    rw [mem_support_iff, hcoeff]
    exact hpos.ne'
  rw [Finsupp.degree_apply]
  exact le_totalDegree hmem

end Ordered

end MvPolynomial

end
end IntervalSource36

-- Upstream file STForMathlib/RingTheory/MvPolynomial/StandardMonomials.lean
section IntervalSource37
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/







-- Used only inside proofs.



/-!
# Weighted homogeneous ideals and their standard monomials

Let `w : σ → M` be a weight on the variables. An ideal `I` of `K[X]` is *`w`-homogeneous* if it
contains the `w`-homogeneous components of its elements. Fix a monomial order. The *leading
monomials* of `I` are the degrees, for that order, of the nonzero elements of `I`. They form an
upper set of exponents.

The main result counts dimensions by leading monomials. If the monomials of weight `d` form a
finite set `S`, then the degree-`d` part of `I` has dimension the number of members of `S` that are
leading monomials of `I`. The remaining members of `S`, the *standard monomials*, therefore count
the dimension of the degree-`d` part of `K[X]/I`. This is the linear algebra behind Hilbert
functions computed through Gröbner bases, and it needs no Gröbner basis.

## Main definitions

* `Ideal.IsWeightedHomogeneous w I`: `I` contains the `w`-homogeneous components of its elements.
* `MvPolynomial.leadingMonomials m I`: the degrees of the nonzero elements of `I` for the monomial
  order `m`.

## Main statements

* `MvPolynomial.linearIndependent_of_injective_degree`: polynomials with pairwise distinct
  leading monomials are linearly independent.
* `MvPolynomial.finrank_weightedHomogeneousSubmodule`: the weight-`d` part of `K[X]` has
  dimension the number of monomials of weight `d`.
* `MvPolynomial.finrank_inf_weightedHomogeneousSubmodule`: the weight-`d` part of a homogeneous
  ideal has dimension the number of its leading monomials of weight `d`.
-/



open Module
open scoped MonomialOrder

variable {σ M R K : Type*} [AddCommMonoid M]

/-- An ideal of `R[X]` is `w`-homogeneous if it contains the `w`-homogeneous components of its
elements. -/
def Ideal.IsWeightedHomogeneous [CommSemiring R] (w : σ → M) (I : Ideal (MvPolynomial σ R)) :
    Prop :=
  ∀ ⦃p⦄, p ∈ I → ∀ d, MvPolynomial.weightedHomogeneousComponent w d p ∈ I

namespace MvPolynomial

section Semiring

variable [CommSemiring R]

theorem isWeightedHomogeneous_top (w : σ → M) :
    (⊤ : Ideal (MvPolynomial σ R)).IsWeightedHomogeneous w :=
  fun _ _ _ ↦ Submodule.mem_top

theorem isWeightedHomogeneous_bot (w : σ → M) :
    (⊥ : Ideal (MvPolynomial σ R)).IsWeightedHomogeneous w := by
  intro p hp d
  rw [Ideal.mem_bot] at hp ⊢
  simp [hp]

end Semiring

variable [Field K]

section LeadingMonomials

variable (m : MonomialOrder σ)

/-- The *leading monomials* of an ideal: the degrees, for the monomial order `m`, of its nonzero
elements. -/
def leadingMonomials (I : Ideal (MvPolynomial σ K)) : Set (σ →₀ ℕ) :=
  {c | ∃ f ∈ I, f ≠ 0 ∧ m.degree f = c}

variable {m}

theorem add_mem_leadingMonomials {I : Ideal (MvPolynomial σ K)} {c : σ →₀ ℕ}
    (hc : c ∈ leadingMonomials m I) (e : σ →₀ ℕ) : e + c ∈ leadingMonomials m I := by
  classical
  obtain ⟨f, hfI, hf0, rfl⟩ := hc
  have hmono : (monomial e (1 : K)) ≠ 0 := by simp
  refine ⟨monomial e 1 * f, I.mul_mem_left _ hfI, mul_ne_zero hmono hf0, ?_⟩
  rw [m.degree_mul hmono hf0, m.degree_monomial]
  simp

/-- The leading monomials of an ideal form an upper set. -/
theorem isUpperSet_leadingMonomials (I : Ideal (MvPolynomial σ K)) :
    IsUpperSet (leadingMonomials m I) := by
  intro c e hce hc
  obtain ⟨k, rfl⟩ := le_iff_exists_add.mp hce
  simpa [add_comm] using add_mem_leadingMonomials hc k

/-- Polynomials with pairwise distinct leading monomials are linearly independent. -/
theorem linearIndependent_of_injective_degree {ι : Type*} {f : ι → MvPolynomial σ K}
    (hf : ∀ i, f i ≠ 0) (hinj : Function.Injective fun i ↦ m.degree (f i)) :
    LinearIndependent K f := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum
  by_contra! h
  obtain ⟨j, hjs, hj⟩ := h
  set t := s.filter fun i ↦ g i ≠ 0 with ht
  have hjt : j ∈ t := by simp [ht, hjs, hj]
  obtain ⟨i₀, hi₀t, hmax⟩ :=
    Finset.exists_max_image t (fun i ↦ m.toSyn (m.degree (f i))) ⟨j, hjt⟩
  have hi₀ : i₀ ∈ s ∧ g i₀ ≠ 0 := by simpa [ht] using hi₀t
  have hcoeff := congrArg (fun p : MvPolynomial σ K ↦ p.coeff (m.degree (f i₀))) hsum
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul, Finsupp.coe_finsetSum,
    Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcoeff
  rw [Finset.sum_eq_single_of_mem i₀ hi₀.1] at hcoeff
  · simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
    exact mul_ne_zero hi₀.2 (m.coeff_degree_ne_zero_iff.mpr (hf i₀)) hcoeff
  · intro i his hne
    by_cases hgi : g i = 0
    · simp [hgi]
    have hle := hmax i (by simp [ht, his, hgi])
    have hlt : m.degree (f i) ≺[m] m.degree (f i₀) := by
      refine lt_of_le_of_ne hle fun heq ↦ hne (hinj ?_)
      exact m.toSyn.injective heq
    simp [m.coeff_eq_zero_of_lt hlt]

end LeadingMonomials

section Finrank

variable {w : σ → M}

/-- The weight-`d` part of `K[X]` has dimension the number of monomials of weight `d`. -/
theorem finrank_weightedHomogeneousSubmodule {d : M} {S : Finset (σ →₀ ℕ)}
    (hS : ∀ c, c ∈ S ↔ Finsupp.weight w c = d) :
    finrank K (weightedHomogeneousSubmodule K w d) = S.card := by
  have hset : {c | Finsupp.weight w c = d} = (S : Set (σ →₀ ℕ)) := by
    ext c
    simp [hS]
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported, hset,
    (AddMonoidAlgebra.supportedEquivFinsupp (R := K) (S := K) (S : Set (σ →₀ ℕ))).finrank_eq]
  simp

theorem finiteDimensional_weightedHomogeneousSubmodule {d : M} {S : Finset (σ →₀ ℕ)}
    (hS : ∀ c, c ∈ S ↔ Finsupp.weight w c = d) :
    FiniteDimensional K (weightedHomogeneousSubmodule K w d) := by
  have hset : {c | Finsupp.weight w c = d} = (S : Set (σ →₀ ℕ)) := by
    ext c
    simp [hS]
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported, hset]
  exact LinearEquiv.finiteDimensional
    (AddMonoidAlgebra.supportedEquivFinsupp (R := K) (S := K) (S : Set (σ →₀ ℕ))).symm

variable (m : MonomialOrder σ)

/-- The `w`-homogeneous component of the weight of the leading monomial keeps that monomial. -/
theorem degree_weightedHomogeneousComponent_degree {f : MvPolynomial σ K} (hf : f ≠ 0) :
    weightedHomogeneousComponent w (Finsupp.weight w (m.degree f)) f ≠ 0 ∧
      m.degree (weightedHomogeneousComponent w (Finsupp.weight w (m.degree f)) f) =
        m.degree f := by
  classical
  set g := weightedHomogeneousComponent w (Finsupp.weight w (m.degree f)) f
  have hcoeff : g.coeff (m.degree f) = f.coeff (m.degree f) := by
    simp [g, coeff_weightedHomogeneousComponent]
  have hg : g ≠ 0 := by
    intro h
    rw [h] at hcoeff
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
    exact m.coeff_degree_ne_zero_iff.mpr hf hcoeff.symm
  refine ⟨hg, ?_⟩
  apply m.toSyn.injective
  apply le_antisymm
  · refine m.degree_le_iff.mpr fun c hc ↦ m.le_degree ?_
    rw [mem_support_iff] at hc ⊢
    intro hfc
    simp [g, coeff_weightedHomogeneousComponent, hfc] at hc
  · apply m.le_degree
    rw [mem_support_iff, hcoeff]
    exact m.coeff_degree_ne_zero_iff.mpr hf

/-- In a homogeneous ideal, every leading monomial is the leading monomial of a homogeneous
element of the same weight. -/
theorem exists_mem_weightedHomogeneousSubmodule {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsWeightedHomogeneous w) {c : σ →₀ ℕ} (hc : c ∈ leadingMonomials m I) :
    ∃ f ∈ I, f ∈ weightedHomogeneousSubmodule K w (Finsupp.weight w c) ∧ f ≠ 0 ∧
      m.degree f = c := by
  obtain ⟨f, hfI, hf0, rfl⟩ := hc
  obtain ⟨hg0, hgdeg⟩ := degree_weightedHomogeneousComponent_degree (w := w) m hf0
  exact ⟨_, hI hfI _, weightedHomogeneousComponent_isWeightedHomogeneous _ _, hg0, hgdeg⟩

/-- **Counting by leading monomials.** The weight-`d` part of a homogeneous ideal has dimension
the number of its leading monomials of weight `d`. -/
theorem finrank_inf_weightedHomogeneousSubmodule {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsWeightedHomogeneous w) {d : M} {S : Finset (σ →₀ ℕ)}
    (hS : ∀ c, c ∈ S ↔ Finsupp.weight w c = d) [DecidablePred (· ∈ leadingMonomials m I)] :
    finrank K ↥(I.restrictScalars K ⊓ weightedHomogeneousSubmodule K w d) =
      (S.filter (· ∈ leadingMonomials m I)).card := by
  classical
  set Γ := weightedHomogeneousSubmodule K w d
  set V := I.restrictScalars K ⊓ Γ
  set T := S.filter (· ∈ leadingMonomials m I)
  have : FiniteDimensional K Γ := finiteDimensional_weightedHomogeneousSubmodule hS
  have : FiniteDimensional K V := Submodule.finiteDimensional_of_le inf_le_right
  apply le_antisymm
  · -- The standard monomials of weight `d` span a complement of `V` inside `Γ`.
    set W : Submodule K (MvPolynomial σ K) :=
      AddMonoidAlgebra.supported K K (↑(S \ T) : Set (σ →₀ ℕ))
    have hWΓ : W ≤ Γ := by
      change W ≤ weightedHomogeneousSubmodule K w d
      rw [weightedHomogeneousSubmodule_eq_finsupp_supported]
      refine AddMonoidAlgebra.supported_mono fun c hc ↦ ?_
      have : c ∈ S := (Finset.mem_sdiff.mp hc).1
      exact (hS c).mp this
    have : FiniteDimensional K W := Submodule.finiteDimensional_of_le hWΓ
    have hdisj : V ⊓ W = ⊥ := by
      rw [eq_bot_iff]
      intro p ⟨⟨hpI, hpΓ⟩, hpW⟩
      rw [Submodule.mem_bot]
      by_contra hp0
      have hmem : m.degree p ∈ p.support := m.degree_mem_support hp0
      have hSdiff : m.degree p ∈ S \ T := by
        by_contra hnot
        exact (mem_support_iff.mp hmem) (AddMonoidAlgebra.mem_supported'.mp hpW _ hnot)
      have hw : Finsupp.weight w (m.degree p) = d :=
        (mem_weightedHomogeneousSubmodule K w d p).mp hpΓ (mem_support_iff.mp hmem)
      have hST := Finset.mem_sdiff.mp hSdiff
      exact hST.2 (Finset.mem_filter.mpr ⟨hST.1, p, hpI, hp0, rfl⟩)
    have hfinW : finrank K W = (S \ T).card := by
      rw [(AddMonoidAlgebra.supportedEquivFinsupp (R := K) (S := K)
        (↑(S \ T) : Set (σ →₀ ℕ))).finrank_eq]
      simp
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hdisj, finrank_bot, add_zero] at hsum
    have hle : finrank K ↥(V ⊔ W) ≤ finrank K Γ :=
      Submodule.finrank_mono (sup_le inf_le_right hWΓ)
    rw [finrank_weightedHomogeneousSubmodule hS] at hle
    have hcard : (S \ T).card + T.card = S.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    omega
  · -- A leading monomial of weight `d` comes from a homogeneous element of `I`.
    have hchoose : ∀ c : T, ∃ f ∈ I, f ∈ Γ ∧ f ≠ 0 ∧ m.degree f = c := by
      intro c
      have hc := Finset.mem_filter.mp c.2
      have := exists_mem_weightedHomogeneousSubmodule m hI hc.2
      rwa [(hS c).mp hc.1] at this
    choose f hfI hfΓ hf0 hfdeg using hchoose
    let g : T → V := fun c ↦ ⟨f c, hfI c, hfΓ c⟩
    have hli : LinearIndependent K g := by
      apply LinearIndependent.of_comp V.subtype
      refine linearIndependent_of_injective_degree (m := m) (f := fun c ↦ f c) hf0 ?_
      intro c c' h
      exact Subtype.ext (by simpa [hfdeg] using h)
    simpa using hli.fintype_card_le_finrank

end Finrank

end MvPolynomial

end
end IntervalSource37

-- Upstream file STForMathlib/RingTheory/MvPolynomial/Multigraded.lean
section IntervalSource38
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/







-- Used only inside proofs.



/-!
# Multihomogeneous polynomials and multigraded Hilbert functions

The coordinate ring of a product of projective spaces `ℙ^{n₁} × ⋯ × ℙ^{n_q}` is `K[X]`, with the
variables split into blocks, one block of `n_i + 1` variables for each factor. A polynomial is
*multihomogeneous* of multidegree `d : ι → ℕ` if it is homogeneous of degree `d i` in the `i`-th
block for every `i`. We encode the blocks by a map `b : σ → ι` and use Mathlib's weighted
homogeneity, with the weight `multiWeight b` that sends the variable `X s` to the `b s`-th unit
vector of `ι → ℕ`.

The *Hilbert function* of an ideal `I` is `d ↦ dim_K (K[X]/I)_d`. For a multihomogeneous ideal it
counts the standard monomials of multidegree `d` for any monomial order
(`hilbertFunction_eq_card_filter`). This is the input to the multigraded Hilbert–Samuel theorem in
`STForMathlib.RingTheory.MvPolynomial.HilbertPolynomial`.

The file also proves the exact-sequence identity behind Bézout's theorem
(`finrank_sup_span_singleton_add_finrank_colon`). For `g` multihomogeneous of multidegree `e`, the
sequence `0 → (K[X]/(J : g))(−e) → K[X]/J → K[X]/(J + (g)) → 0` gives, in multidegree `d + e`,
`h_{J + (g)}(d + e) = h_J(d + e) − h_{(J : g)}(d)`. See G. Rémond, *Élimination multihomogène*,
Chapter 5 of Nesterenko–Philippon (eds.), *Introduction to algebraic independence theory*, LNM
1752 (2001), §2.2.

## Main definitions

* `MvPolynomial.multiWeight b`: the multigrading of `K[X]` by the blocks `b : σ → ι`.
* `MvPolynomial.blockMonomials b d`: the monomials of multidegree `d`.
* `MvPolynomial.hilbertFunction b I d`: `dim_K (K[X]/I)_d`.

## Main statements

* `MvPolynomial.card_blockMonomials`: there are `∏ i, C(N_i + d i - 1, d i)` monomials of
  multidegree `d`, where `N_i` is the size of the `i`-th block.
* `MvPolynomial.hilbertFunction_eq_card_filter`: the Hilbert function counts standard monomials.
* `Ideal.IsWeightedHomogeneous.colon`, `MvPolynomial.isWeightedHomogeneous_span`: colon
  ideals and ideals generated by homogeneous elements are homogeneous.
* `MvPolynomial.finrank_sup_span_singleton_add_finrank_colon`: the exact-sequence identity.
-/



open Module Finset

variable {σ ι M R K : Type*}

namespace MvPolynomial

section Homogeneous

variable [AddCommMonoid M] [CommSemiring R]

theorem IsWeightedHomogeneous.weightedHomogeneousComponent_add_mul [IsCancelAdd M]
    {w : σ → M} {g : MvPolynomial σ R} {e : M} (hg : IsWeightedHomogeneous w g e)
    (p : MvPolynomial σ R) (d : M) :
    weightedHomogeneousComponent w (d + e) (p * g) = weightedHomogeneousComponent w d p * g := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    have hmul : IsWeightedHomogeneous w (monomial u a * g) (Finsupp.weight w u + e) :=
      (isWeightedHomogeneous_monomial w u a rfl).mul hg
    by_cases hu : Finsupp.weight w u = d
    · subst hu
      rw [hmul.weightedHomogeneousComponent_same,
        (isWeightedHomogeneous_monomial w u a rfl).weightedHomogeneousComponent_same]
    · rw [hmul.weightedHomogeneousComponent_ne _ (fun h ↦ hu (add_right_cancel h.symm)),
        (isWeightedHomogeneous_monomial w u a rfl).weightedHomogeneousComponent_ne _
          (Ne.symm hu), zero_mul]
  | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq, add_mul]

/-- The colon ideal of a homogeneous ideal by a homogeneous element is homogeneous. -/
theorem _root_.Ideal.IsWeightedHomogeneous.colon [IsCancelAdd M] {w : σ → M}
    {J : Ideal (MvPolynomial σ R)}
    (hJ : J.IsWeightedHomogeneous w) {g : MvPolynomial σ R} {e : M}
    (hg : IsWeightedHomogeneous w g e) :
    (J.colon {g}).IsWeightedHomogeneous w := by
  intro p hp d
  rw [Submodule.mem_colon_singleton, smul_eq_mul] at hp ⊢
  rw [← hg.weightedHomogeneousComponent_add_mul]
  exact hJ hp _

/-- The sum of two homogeneous ideals is homogeneous. -/
theorem _root_.Ideal.IsWeightedHomogeneous.sup {w : σ → M} {I J : Ideal (MvPolynomial σ R)}
    (hI : I.IsWeightedHomogeneous w) (hJ : J.IsWeightedHomogeneous w) :
    (I ⊔ J).IsWeightedHomogeneous w := by
  intro p hp d
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hp
  rw [map_add]
  exact Submodule.add_mem_sup (hI hx d) (hJ hy d)

attribute [local instance] weightedGradedAlgebra in
/-- For a decidable weight monoid, `w`-homogeneity is Mathlib's homogeneity for the weighted
grading. -/
theorem isWeightedHomogeneous_iff_isHomogeneous [DecidableEq M] {w : σ → M}
    {I : Ideal (MvPolynomial σ R)} :
    I.IsWeightedHomogeneous w ↔ I.IsHomogeneous (weightedHomogeneousSubmodule R w) := by
  refine ⟨fun h i r hr ↦ ?_, fun h p hp d ↦ weightedHomogeneousComponent_mem_of_mem R w h hp d⟩
  have := h hr i
  rwa [← weightedDecomposition.decompose'_apply] at this

attribute [local instance] weightedGradedAlgebra in
/-- An ideal generated by homogeneous elements is homogeneous. -/
theorem isWeightedHomogeneous_span {w : σ → M} {s : Set (MvPolynomial σ R)}
    (hs : ∀ g ∈ s, ∃ e, IsWeightedHomogeneous w g e) :
    (Ideal.span s).IsWeightedHomogeneous w := by
  classical
  rw [isWeightedHomogeneous_iff_isHomogeneous]
  refine Ideal.homogeneous_span _ s fun g hg ↦ ?_
  obtain ⟨e, he⟩ := hs g hg
  exact ⟨e, he⟩

end Homogeneous

section Blocks

variable [DecidableEq ι]

/-- The multigrading of `R[X]` by blocks of variables: `X s` gets the `b s`-th unit vector. -/
def multiWeight (b : σ → ι) : σ → ι → ℕ := fun s ↦ Pi.single (b s) 1

theorem weight_multiWeight_apply [Fintype σ] (b : σ → ι) (c : σ →₀ ℕ) (i : ι) :
    Finsupp.weight (multiWeight b) c i = ∑ s with b s = i, c s := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
  simp only [multiWeight, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_subset (fun s hs ↦ ?_) (fun s hs hs' ↦ ?_)
  · simp only [Finset.mem_filter, Finsupp.mem_support_iff] at hs
    simp [hs.2.symm]
  · simp only [Finset.mem_filter, Finsupp.mem_support_iff, not_and] at hs'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    by_contra h
    exact hs' h hs.symm

variable [Fintype σ] [Fintype ι]

/-- The monomials of multidegree `d` for the blocks `b`. -/
noncomputable def blockMonomials (b : σ → ι) (d : ι → ℕ) : Finset (σ →₀ ℕ) := by
  classical
  exact (Fintype.piFinset fun i ↦ ({s | b s = i} : Finset σ).finsuppAntidiag (d i)).image
    fun f ↦ ∑ i, f i

/-- The block of a finsupp supported in block `j`, filtered to block `i`. -/
private theorem filter_sum_blocks (b : σ → ι) {f : ι → σ →₀ ℕ}
    (hf : ∀ j, (f j).support ⊆ ({s | b s = j} : Finset σ)) (i : ι) :
    Finsupp.filter (b · = i) (∑ j, f j) = f i := by
  classical
  rw [Finsupp.filter_sum, Finset.sum_eq_single i]
  · rw [Finsupp.filter_eq_self_iff]
    intro s hs
    have := hf i (Finsupp.mem_support_iff.mpr hs)
    simpa using this
  · intro j _ hji
    ext s
    rw [Finsupp.filter_apply]
    split_ifs with hs
    · by_contra h
      have := hf j (Finsupp.mem_support_iff.mpr (by simpa using h))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact hji (this.symm.trans hs)
    · rfl
  · simp

theorem mem_blockMonomials {b : σ → ι} {d : ι → ℕ} {c : σ →₀ ℕ} :
    c ∈ blockMonomials b d ↔ Finsupp.weight (multiWeight b) c = d := by
  classical
  unfold blockMonomials
  rw [Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [Fintype.mem_piFinset] at hf
    have hsupp : ∀ j, (f j).support ⊆ ({s | b s = j} : Finset σ) :=
      fun j ↦ (Finset.mem_finsuppAntidiag.mp (hf j)).2
    funext i
    rw [weight_multiWeight_apply]
    have : ∀ s ∈ ({s | b s = i} : Finset σ), (∑ j, f j) s = f i s := by
      intro s hs
      rw [← filter_sum_blocks b hsupp i, Finsupp.filter_apply]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      simp [hs]
    rw [Finset.sum_congr rfl this]
    exact (Finset.mem_finsuppAntidiag.mp (hf i)).1
  · intro hc
    refine ⟨fun i ↦ Finsupp.filter (b · = i) c, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_finsuppAntidiag]
      refine ⟨?_, fun s hs ↦ ?_⟩
      · rw [← congrFun hc i, weight_multiWeight_apply]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        simp [hs]
      · rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hs
        split_ifs at hs with h
        · simpa using h
        · exact absurd rfl hs
    · ext s
      rw [Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single (b s)]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp

/-- A sum of block-supported finsupps, evaluated at `s`, is the block of `s` evaluated at `s`. -/
theorem sum_apply_of_support_subset (b : σ → ι) {f : ι → σ →₀ ℕ}
    (hf : ∀ j, (f j).support ⊆ ({s | b s = j} : Finset σ)) (s : σ) :
    (∑ j, f j) s = f (b s) s := by
  rw [← filter_sum_blocks b hf (b s), Finsupp.filter_apply]
  simp

private theorem injOn_sum_blocks [DecidableEq σ] (b : σ → ι) (d : ι → ℕ) :
    Set.InjOn (fun f : ι → σ →₀ ℕ ↦ ∑ i, f i)
      (Fintype.piFinset fun i ↦ ({s | b s = i} : Finset σ).finsuppAntidiag (d i)) := by
  intro f hf g hg hfg
  simp only [Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, Finset.mem_coe,
    forall_const] at hf hg
  have hsf : ∀ j, (f j).support ⊆ ({s | b s = j} : Finset σ) :=
    fun j ↦ (Finset.mem_finsuppAntidiag.mp (hf j)).2
  have hsg : ∀ j, (g j).support ⊆ ({s | b s = j} : Finset σ) :=
    fun j ↦ (Finset.mem_finsuppAntidiag.mp (hg j)).2
  funext i
  rw [← filter_sum_blocks b hsf i, ← filter_sum_blocks b hsg i]
  exact congrArg _ hfg

theorem card_blockMonomials (b : σ → ι) (d : ι → ℕ) :
    #(blockMonomials b d) = ∏ i, (#({s | b s = i} : Finset σ) + d i - 1).choose (d i) := by
  classical
  unfold blockMonomials
  rw [Finset.card_image_of_injOn (injOn_sum_blocks b d), Fintype.card_piFinset]
  simp_rw [Finset.card_finsuppAntidiag_nat_eq_choose]

open Classical in
/-- A sum over the monomials of multidegree `d` is a sum over one monomial of degree `d i` in
each block `i`. -/
theorem sum_blockMonomials {M : Type*} [AddCommMonoid M] (b : σ → ι) (d : ι → ℕ)
    (F : (σ →₀ ℕ) → M) :
    ∑ c ∈ blockMonomials b d, F c =
      ∑ f ∈ Fintype.piFinset fun i ↦ ({s | b s = i} : Finset σ).finsuppAntidiag (d i),
        F (∑ i, f i) := by
  unfold blockMonomials
  exact Finset.sum_image (injOn_sum_blocks b d)

variable [Field K]

/-- The multidegree-`d` part of `K[X]` has dimension the number of monomials of multidegree `d`. -/
theorem finrank_multiWeight (b : σ → ι) (d : ι → ℕ) :
    finrank K (weightedHomogeneousSubmodule K (multiWeight b) d) = #(blockMonomials b d) :=
  finrank_weightedHomogeneousSubmodule fun _ ↦ mem_blockMonomials

omit [Fintype σ] [Fintype ι] in
instance [Finite σ] [Finite ι] (b : σ → ι) (d : ι → ℕ) :
    FiniteDimensional K (weightedHomogeneousSubmodule K (multiWeight b) d) := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ι
  exact finiteDimensional_weightedHomogeneousSubmodule fun _ ↦ mem_blockMonomials

/-- The *Hilbert function* `d ↦ dim_K (K[X]/I)_d` of an ideal for the multigrading by blocks. -/
noncomputable def hilbertFunction (b : σ → ι) (I : Ideal (MvPolynomial σ K)) (d : ι → ℕ) : ℕ :=
  finrank K (weightedHomogeneousSubmodule K (multiWeight b) d) -
    finrank K ↥(I.restrictScalars K ⊓ weightedHomogeneousSubmodule K (multiWeight b) d)

/-- **The Hilbert function counts standard monomials.** For a multihomogeneous ideal and any
monomial order, `dim_K (K[X]/I)_d` is the number of monomials of multidegree `d` that are not
leading monomials of `I`. -/
theorem hilbertFunction_eq_card_filter (m : MonomialOrder σ) (b : σ → ι)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsWeightedHomogeneous (multiWeight b)) (d : ι → ℕ)
    [DecidablePred (· ∈ leadingMonomials m I)] :
    hilbertFunction b I d = #((blockMonomials b d).filter (· ∉ leadingMonomials m I)) := by
  rw [hilbertFunction, finrank_multiWeight,
    finrank_inf_weightedHomogeneousSubmodule m hI fun _ ↦ mem_blockMonomials,
    ← Finset.card_filter_add_card_filter_not (s := blockMonomials b d)
      (p := (· ∈ leadingMonomials m I))]
  omega

omit [Fintype σ] [Fintype ι] in
/-- **The exact-sequence identity.** For a homogeneous ideal `J` and a nonzero homogeneous `g` of
multidegree `e`, in multidegree `d + e`:
`dim (J + (g))_{d+e} + dim (J : g)_d = dim J_{d+e} + dim K[X]_d`. -/
theorem finrank_sup_span_singleton_add_finrank_colon [Finite σ] [Finite ι] (b : σ → ι)
    {J : Ideal (MvPolynomial σ K)} (hJ : J.IsWeightedHomogeneous (multiWeight b))
    {g : MvPolynomial σ K} {e : ι → ℕ} (hg : IsWeightedHomogeneous (multiWeight b) g e)
    (hg0 : g ≠ 0) (d : ι → ℕ) :
    finrank K ↥((J ⊔ Ideal.span {g}).restrictScalars K ⊓
        weightedHomogeneousSubmodule K (multiWeight b) (d + e)) +
      finrank K ↥((J.colon {g}).restrictScalars K ⊓
        weightedHomogeneousSubmodule K (multiWeight b) d) =
      finrank K ↥(J.restrictScalars K ⊓ weightedHomogeneousSubmodule K (multiWeight b) (d + e)) +
        finrank K (weightedHomogeneousSubmodule K (multiWeight b) d) := by
  set w := multiWeight b
  set φ : MvPolynomial σ K →ₗ[K] MvPolynomial σ K := LinearMap.mulRight K g
  have hφ : Function.Injective φ := fun p q h ↦ mul_right_cancel₀ hg0 h
  set A := J.restrictScalars K ⊓ weightedHomogeneousSubmodule K w (d + e)
  set B := (weightedHomogeneousSubmodule K w d).map φ
  have hsup : (J ⊔ Ideal.span {g}).restrictScalars K ⊓
      weightedHomogeneousSubmodule K w (d + e) = A ⊔ B := by
    apply le_antisymm
    · rintro x ⟨hxJ, hxΓ⟩
      obtain ⟨j, hj, y, hy, rfl⟩ := Submodule.mem_sup.mp hxJ
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      have hx : j + a * g = weightedHomogeneousComponent w (d + e) (j + a * g) :=
        ((mem_weightedHomogeneousSubmodule K w _ _).mp hxΓ).weightedHomogeneousComponent_same.symm
      rw [hx, map_add, hg.weightedHomogeneousComponent_add_mul]
      refine Submodule.add_mem_sup ⟨hJ hj _, weightedHomogeneousComponent_mem w _ _⟩ ?_
      exact ⟨_, weightedHomogeneousComponent_mem w _ _, rfl⟩
    · refine sup_le (inf_le_inf_right _ ?_) ?_
      · exact Submodule.restrictScalars_mono K le_sup_left
      · rintro x ⟨p, hp, rfl⟩
        refine ⟨?_, ?_⟩
        · exact (le_sup_right : Ideal.span {g} ≤ J ⊔ Ideal.span {g})
            (Ideal.mem_span_singleton'.mpr ⟨p, rfl⟩)
        · exact ((mem_weightedHomogeneousSubmodule K w _ _).mp hp).mul hg
  have hinf : A ⊓ B = ((J.colon {g}).restrictScalars K ⊓
      weightedHomogeneousSubmodule K w d).map φ := by
    ext x
    constructor
    · rintro ⟨⟨hxJ, _⟩, p, hp, rfl⟩
      refine ⟨p, ⟨?_, hp⟩, rfl⟩
      change p ∈ J.colon {g}
      rw [Submodule.mem_colon_singleton, smul_eq_mul]
      exact hxJ
    · rintro ⟨p, ⟨hpJ, hp⟩, rfl⟩
      change p ∈ J.colon {g} at hpJ
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at hpJ
      exact ⟨⟨hpJ, ((mem_weightedHomogeneousSubmodule K w _ _).mp hp).mul hg⟩, p, hp, rfl⟩
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [← hsup, hinf, ← (Submodule.equivMapOfInjective φ hφ _).finrank_eq,
    ← (Submodule.equivMapOfInjective φ hφ _).finrank_eq] at hdim
  exact hdim

end Blocks

end MvPolynomial

end
end IntervalSource38

-- Upstream file STForMathlib/RingTheory/MvPolynomial/HilbertPolynomial.lean
section IntervalSource39
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






-- Used only inside proofs.







/-!
# The multigraded Hilbert–Samuel theorem

Let `K[X]` be graded by blocks of variables `b : σ → ι`, every block nonempty, as the coordinate
ring of a product of projective spaces. For every multihomogeneous ideal `I` the Hilbert function
`d ↦ dim_K (K[X]/I)_d` agrees with a polynomial in `d` for `d` large in every coordinate
(`MvPolynomial.exists_hilbertPolynomial`). This is van der Waerden's theorem (1928), the
foundation of the theory of multiprojective degrees; see G. Rémond, *Élimination multihomogène*,
Chapter 5 of Nesterenko–Philippon (eds.), *Introduction to algebraic independence theory*,
LNM 1752 (2001), Theorem 2.10.

The proof here is combinatorial rather than Rémond's induction over prime filtrations. By
`MvPolynomial.hilbertFunction_eq_card_filter` the Hilbert function counts the monomials of
multidegree `d` outside the upper set of leading monomials of `I`. By Dickson's lemma that upper
set is generated by finitely many monomials `G`. Removing one generator `g` changes the count by
the count for the translate `(G - g)` in multidegree `d - deg g`, which gives polynomiality by
induction on `#G`. The monomials themselves are counted by
`∏ i, C(d i + N_i - 1, N_i - 1)`, a polynomial in `d`.

## Main statements

* `MvPolynomial.eval_blockCountPoly`: the number of monomials of multidegree `d` is a polynomial
  in `d`.
* `MvPolynomial.exists_card_filter_forall_not_le`: the number of monomials of multidegree `d`
  above none of the finitely many monomials `G` is a polynomial in `d`, for `d` large.
* `MvPolynomial.exists_hilbertPolynomial`: the multigraded Hilbert function of a multihomogeneous
  ideal is a polynomial for `d` large.
* `MvPolynomial.hilbertPoly_eq_of_forall_le`: that polynomial, `MvPolynomial.hilbertPoly`, is
  unique.
* `MvPolynomial.hilbertPoly_bot`: the Hilbert polynomial of the whole space is
  `∏ i, C(T_i + n_i, n_i)`.
* `MvPolynomial.hilbertPoly_sup_span_singleton`: `H_{J + (g)}(T) = H_J(T) - H_{(J : g)}(T - e)`,
  `MvPolynomial.hilbertPoly_sup_span_singleton_of_colon_eq` its case `(J : g) = J`, and
  `MvPolynomial.hilbertPoly_sup_span_singleton_of_isPrime` its case `J` prime, `g ∉ J`.
-/



open Finset

variable {σ ι K : Type*}

namespace MvPolynomial

section Shift

/-- The translate `P(T - a)` of a polynomial in the variables `T_i`. -/
noncomputable def shiftPoly (a : ι → ℕ) (P : MvPolynomial ι ℚ) : MvPolynomial ι ℚ :=
  aeval (fun i ↦ X i - C (a i : ℚ)) P

theorem eval_shiftPoly (a : ι → ℕ) (P : MvPolynomial ι ℚ) (x : ι → ℚ) :
    eval x (shiftPoly a P) = eval (fun i ↦ x i - a i) P := by
  have := congrArg (fun φ ↦ φ P) (comp_aeval (R := ℚ) (fun i ↦ X i - C (a i : ℚ)) (aeval x))
  simp only [AlgHom.comp_apply] at this
  simpa [shiftPoly] using this

end Shift

theorem weight_mono {M : Type*} {w : σ → M → ℕ} {g c : σ →₀ ℕ} (h : g ≤ c) :
    Finsupp.weight w g ≤ Finsupp.weight w c := by
  obtain ⟨k, rfl⟩ := le_iff_exists_add.mp h
  rw [map_add]
  exact le_self_add

section Count

/-- The polynomial `C(T_i + n, n) = (T_i + 1) ⋯ (T_i + n) / n!` in the variable `T_i`. -/
noncomputable def binomPoly (n : ℕ) (i : ι) : MvPolynomial ι ℚ :=
  C ((n.factorial : ℚ)⁻¹) * Polynomial.aeval (X i + 1) (ascPochhammer ℚ n)

theorem eval_binomPoly (n : ℕ) (i : ι) (d : ι → ℕ) :
    eval (fun i ↦ (d i : ℚ)) (binomPoly n i) = (d i + n).choose n := by
  have hev : ∀ q : Polynomial ℚ,
      eval (fun i ↦ (d i : ℚ)) (Polynomial.aeval (X i + 1) q) = q.eval ((d i : ℚ) + 1) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n a => simp
  rw [binomPoly, map_mul, eval_C, hev]
  have hcast : ((d i : ℚ) + 1) = ((d i + 1 : ℕ) : ℚ) := by push_cast; ring
  rw [hcast, ← ascPochhammer_eval_cast, ascPochhammer_nat_eq_ascFactorial,
    Nat.ascFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

variable [DecidableEq ι] [Fintype σ] [Fintype ι]

/-- The polynomial `∏ i, C(T_i + N_i - 1, N_i - 1)`, with `N_i` the size of the `i`-th block. -/
noncomputable def blockCountPoly (b : σ → ι) : MvPolynomial ι ℚ :=
  ∏ i, binomPoly (#({s | b s = i} : Finset σ) - 1) i

/-- With every block nonempty, the number of monomials of multidegree `d` is the value at `d` of
`blockCountPoly`. -/
theorem eval_blockCountPoly {b : σ → ι} (hb : Function.Surjective b) (d : ι → ℕ) :
    eval (fun i ↦ (d i : ℚ)) (blockCountPoly b) = #(blockMonomials b d) := by
  rw [card_blockMonomials, blockCountPoly, map_prod, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [eval_binomPoly]
  obtain ⟨s, hs⟩ := hb i
  have : 0 < #({s | b s = i} : Finset σ) := Finset.card_pos.mpr ⟨s, by simp [hs]⟩
  rw [show #({s | b s = i} : Finset σ) + d i - 1 = d i + (#({s | b s = i} : Finset σ) - 1) by
    omega, Nat.choose_symm_add]

/-- The monomials of multidegree `d` above `g` and above none of `G` correspond, by translation
by `g`, to the monomials of multidegree `d - deg g` above none of `G - g`. -/
theorem card_filter_le_forall_not_le [DecidableEq σ] (b : σ → ι) (g : σ →₀ ℕ)
    (G : Finset (σ →₀ ℕ)) (d : ι → ℕ) (hd : Finsupp.weight (multiWeight b) g ≤ d) :
    #((blockMonomials b d).filter fun c ↦ g ≤ c ∧ ∀ g' ∈ G, ¬g' ≤ c) =
      #((blockMonomials b (d - Finsupp.weight (multiWeight b) g)).filter
        fun c ↦ ∀ g' ∈ G.image (· - g), ¬g' ≤ c) := by
  classical
  set e := Finsupp.weight (multiWeight b) g
  symm
  refine Finset.card_nbij' (g + ·) (· - g) ?_ ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_coe, Finset.mem_filter, mem_blockMonomials] at hc ⊢
    refine ⟨?_, le_self_add, fun g' hg' hle ↦ ?_⟩
    · rw [map_add, hc.1, add_tsub_cancel_of_le hd]
    · exact hc.2 (g' - g) (Finset.mem_image_of_mem _ hg') (tsub_le_iff_left.mpr hle)
  · intro c hc
    rw [Finset.mem_coe, Finset.mem_filter, mem_blockMonomials] at hc ⊢
    obtain ⟨hcw, hgc, hG⟩ := hc
    refine ⟨?_, fun g' hg' hle ↦ ?_⟩
    · have hsum :
          Finsupp.weight (multiWeight b) c = e + Finsupp.weight (multiWeight b) (c - g) := by
        rw [← map_add, add_tsub_cancel_of_le hgc]
      rw [← hcw, hsum, add_tsub_cancel_left]
    · obtain ⟨g'', hg'', rfl⟩ := Finset.mem_image.mp hg'
      refine hG g'' hg'' ?_
      have := tsub_le_iff_left.mp hle
      rwa [add_tsub_cancel_of_le hgc] at this
  · intro c _
    simp
  · intro c hc
    rw [Finset.mem_coe, Finset.mem_filter] at hc
    exact add_tsub_cancel_of_le hc.2.1

theorem card_filter_le_forall_not_le_eq_zero (b : σ → ι) (g : σ →₀ ℕ) (G : Finset (σ →₀ ℕ))
    (d : ι → ℕ) (hd : ¬Finsupp.weight (multiWeight b) g ≤ d) :
    #((blockMonomials b d).filter fun c ↦ g ≤ c ∧ ∀ g' ∈ G, ¬g' ≤ c) = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c hc h
  rw [mem_blockMonomials] at hc
  exact hd (hc ▸ weight_mono h.1)

/-- **Polynomiality of the count of standard monomials.** For finitely many monomials `G`, the
number of monomials of multidegree `d` above none of them is a polynomial in `d` for `d` large in
every coordinate. -/
theorem exists_card_filter_forall_not_le {b : σ → ι} (hb : Function.Surjective b)
    (G : Finset (σ →₀ ℕ)) :
    ∃ (P : MvPolynomial ι ℚ) (d₀ : ι → ℕ), ∀ d, d₀ ≤ d →
      (#((blockMonomials b d).filter fun c ↦ ∀ g ∈ G, ¬g ≤ c) : ℚ) =
        eval (fun i ↦ (d i : ℚ)) P := by
  classical
  suffices h : ∀ n, ∀ G : Finset (σ →₀ ℕ), #G ≤ n → ∃ (P : MvPolynomial ι ℚ) (d₀ : ι → ℕ),
      ∀ d, d₀ ≤ d → (#((blockMonomials b d).filter fun c ↦ ∀ g ∈ G, ¬g ≤ c) : ℚ) =
        eval (fun i ↦ (d i : ℚ)) P from h _ G le_rfl
  intro n
  induction n with
  | zero =>
    intro G hG
    rw [Nat.le_zero, Finset.card_eq_zero] at hG
    subst hG
    exact ⟨blockCountPoly b, 0, fun d _ ↦ by simp [eval_blockCountPoly hb]⟩
  | succ n ih =>
    intro G hG
    rcases G.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
    · exact ih ∅ (by simp)
    set G₀ := G.erase g
    have hG₀ : #G₀ ≤ n := by
      simp only [G₀, Finset.card_erase_of_mem hg]
      omega
    obtain ⟨P₀, d₀, hP₀⟩ := ih G₀ hG₀
    obtain ⟨P₁, d₁, hP₁⟩ := ih (G₀.image (· - g)) (Finset.card_image_le.trans hG₀)
    set e := Finsupp.weight (multiWeight b) g
    refine ⟨P₀ - shiftPoly e P₁, d₀ ⊔ (d₁ + e), fun d hd ↦ ?_⟩
    have hd₀ : d₀ ≤ d := le_sup_left.trans hd
    have hde : d₁ + e ≤ d := le_sup_right.trans hd
    have he : e ≤ d := le_add_self.trans hde
    have hd₁ : d₁ ≤ d - e := le_tsub_of_add_le_right hde
    have hcongr : ((blockMonomials b d).filter fun c ↦ (∀ g' ∈ G₀, ¬g' ≤ c) ∧ g ≤ c) =
        (blockMonomials b d).filter fun c ↦ g ≤ c ∧ ∀ g' ∈ G₀, ¬g' ≤ c :=
      Finset.filter_congr fun c _ ↦ and_comm
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (blockMonomials b d).filter fun c ↦ ∀ g' ∈ G₀, ¬g' ≤ c) (p := fun c ↦ g ≤ c)
    rw [Finset.filter_filter, Finset.filter_filter, hcongr,
      card_filter_le_forall_not_le b g G₀ d he] at hsplit
    have hG : G = insert g G₀ := (Finset.insert_erase hg).symm
    have hfilter : ((blockMonomials b d).filter fun c ↦ ∀ g' ∈ G, ¬g' ≤ c) =
        (blockMonomials b d).filter fun c ↦ (∀ g' ∈ G₀, ¬g' ≤ c) ∧ ¬g ≤ c := by
      refine Finset.filter_congr fun c _ ↦ ?_
      rw [hG, Finset.forall_mem_insert]
      tauto
    rw [hfilter, map_sub, eval_shiftPoly, ← hP₀ d hd₀]
    have hsub : (fun i ↦ (d i : ℚ) - (e i : ℚ)) = fun i ↦ ((d - e) i : ℚ) := by
      funext i
      rw [Pi.sub_apply, Nat.cast_sub (he i)]
    rw [hsub, ← hP₁ (d - e) hd₁]
    have := congrArg (Nat.cast (R := ℚ)) hsplit
    push_cast at this
    linarith

end Count

section HilbertPolynomial

variable [Field K]

/-- The upper set of leading monomials is generated by finitely many monomials (Dickson). -/
theorem exists_finset_leadingMonomials [Finite σ] (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ K)) :
    ∃ G : Finset (σ →₀ ℕ), ∀ c, c ∈ leadingMonomials m I ↔ ∃ g ∈ G, g ≤ c := by
  set U := leadingMonomials m I
  have hfin : {x | Minimal (· ∈ U) x}.Finite :=
    (setOfPred_minimal_antichain _).finite_of_partiallyWellOrderedOn
      (Set.isPWO_of_wellQuasiOrderedLE _)
  refine ⟨hfin.toFinset, fun c ↦ ⟨fun hc ↦ ?_, ?_⟩⟩
  · obtain ⟨g, hgc, hg⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ U) c hc
    exact ⟨g, by simpa using hg, hgc⟩
  · rintro ⟨g, hg, hgc⟩
    rw [Set.Finite.mem_toFinset] at hg
    exact isUpperSet_leadingMonomials I hgc hg.1

/-- **The multigraded Hilbert–Samuel theorem** (van der Waerden). With every block nonempty, the
Hilbert function of a multihomogeneous ideal agrees with a polynomial for `d` large in every
coordinate. -/
theorem exists_hilbertPolynomial [DecidableEq ι] [Finite σ] [Finite ι] {b : σ → ι}
    (hb : Function.Surjective b) {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsWeightedHomogeneous (multiWeight b)) :
    ∃ (P : MvPolynomial ι ℚ) (d₀ : ι → ℕ), ∀ d, d₀ ≤ d →
      (hilbertFunction b I d : ℚ) = eval (fun i ↦ (d i : ℚ)) P := by
  classical
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ι
  let : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  set m : MonomialOrder σ := MonomialOrder.lex
  obtain ⟨G, hG⟩ := exists_finset_leadingMonomials m I
  obtain ⟨P, d₀, hP⟩ := exists_card_filter_forall_not_le hb G
  refine ⟨P, d₀, fun d hd ↦ ?_⟩
  rw [hilbertFunction_eq_card_filter m b hI, ← hP d hd]
  congr 2
  refine Finset.filter_congr fun c _ ↦ ?_
  rw [hG]
  push Not
  rfl

/-- A polynomial vanishing at every `d ≥ d₀` of `ℕ^ι` is zero. -/
theorem eq_zero_of_forall_le_eval_eq_zero [Finite ι] {P : MvPolynomial ι ℚ} (d₀ : ι → ℕ)
    (h : ∀ d, d₀ ≤ d → eval (fun i ↦ (d i : ℚ)) P = 0) : P = 0 := by
  classical
  refine eq_zero_of_eval_zero_at_prod_finset P
    (fun i ↦ (Finset.range (P.degreeOf i + 1)).image fun n ↦ ((d₀ i + n : ℕ) : ℚ))
    (fun i ↦ ?_) fun x hx ↦ ?_
  · rw [Finset.card_image_of_injective _ fun a c hac ↦ by simpa using hac]
    simp
  · choose n _ hxn using fun i ↦ Finset.mem_image.mp (hx i)
    have := h (fun i ↦ d₀ i + n i) fun i ↦ Nat.le_add_right _ _
    rwa [show x = fun i ↦ ((d₀ i + n i : ℕ) : ℚ) from funext fun i ↦ (hxn i).symm]

/-- Two polynomials agreeing at every `d ≥ d₀` of `ℕ^ι` are equal. -/
theorem eq_of_forall_le_eval_eq [Finite ι] {P Q : MvPolynomial ι ℚ} (d₀ : ι → ℕ)
    (h : ∀ d, d₀ ≤ d → eval (fun i ↦ (d i : ℚ)) P = eval (fun i ↦ (d i : ℚ)) Q) : P = Q :=
  sub_eq_zero.mp <| eq_zero_of_forall_le_eval_eq_zero d₀ fun d hd ↦ by
    rw [map_sub, h d hd, sub_self]

variable [DecidableEq ι]

open Classical in
/-- The *Hilbert polynomial* of an ideal: the polynomial that agrees with the Hilbert function for
`d` large in every coordinate. It exists for multihomogeneous ideals when every block is nonempty
(`MvPolynomial.exists_hilbertPolynomial`); it is `0` by convention otherwise. -/
noncomputable def hilbertPoly (b : σ → ι) (I : Ideal (MvPolynomial σ K)) : MvPolynomial ι ℚ :=
  if h : ∃ (P : MvPolynomial ι ℚ) (d₀ : ι → ℕ), ∀ d, d₀ ≤ d →
      (hilbertFunction b I d : ℚ) = eval (fun i ↦ (d i : ℚ)) P then h.choose else 0

theorem exists_forall_le_hilbertFunction_eq_hilbertPoly [Finite σ] [Finite ι] {b : σ → ι}
    (hb : Function.Surjective b) {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsWeightedHomogeneous (multiWeight b)) :
    ∃ d₀ : ι → ℕ, ∀ d, d₀ ≤ d → (hilbertFunction b I d : ℚ) = eval (fun i ↦ (d i : ℚ))
      (hilbertPoly b I) := by
  have h := exists_hilbertPolynomial (K := K) hb hI
  rw [hilbertPoly]
  split_ifs
  exact h.choose_spec

/-- The Hilbert polynomial is the unique polynomial that agrees with the Hilbert function for
`d` large. -/
theorem hilbertPoly_eq_of_forall_le [Finite σ] [Finite ι] {b : σ → ι}
    (hb : Function.Surjective b) {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsWeightedHomogeneous (multiWeight b)) {P : MvPolynomial ι ℚ} {d₀ : ι → ℕ}
    (hP : ∀ d, d₀ ≤ d → (hilbertFunction b I d : ℚ) = eval (fun i ↦ (d i : ℚ)) P) :
    hilbertPoly b I = P := by
  obtain ⟨d₁, hd₁⟩ := exists_forall_le_hilbertFunction_eq_hilbertPoly hb hI
  exact eq_of_forall_le_eval_eq (d₀ ⊔ d₁) fun d hd ↦ by
    rw [← hd₁ d (le_sup_right.trans hd), hP d (le_sup_left.trans hd)]

theorem hilbertFunction_cast [Finite σ] [Finite ι] (b : σ → ι) (I : Ideal (MvPolynomial σ K))
    (d : ι → ℕ) :
    (hilbertFunction b I d : ℚ) =
      (Module.finrank K (weightedHomogeneousSubmodule K (multiWeight b) d) : ℚ) -
        Module.finrank K ↥(I.restrictScalars K ⊓ weightedHomogeneousSubmodule K (multiWeight b) d)
    := by
  rw [hilbertFunction, Nat.cast_sub (Submodule.finrank_mono inf_le_right)]

/-- **The Hilbert polynomial of `J + (g)`.** For a multihomogeneous ideal `J` and a nonzero
multihomogeneous `g` of multidegree `e`, `H_{J + (g)}(T) = H_J(T) - H_{(J : g)}(T - e)`. When `J`
is prime and `g ∉ J` the colon ideal is `J` itself, and this computes the Hilbert polynomial of the
hypersurface section `V(J) ∩ {g = 0}`. -/
theorem hilbertPoly_sup_span_singleton [Finite σ] [Finite ι] {b : σ → ι}
    (hb : Function.Surjective b) {J : Ideal (MvPolynomial σ K)}
    (hJ : J.IsWeightedHomogeneous (multiWeight b)) {g : MvPolynomial σ K} {e : ι → ℕ}
    (hg : IsWeightedHomogeneous (multiWeight b) g e) (hg0 : g ≠ 0) :
    hilbertPoly b (J ⊔ Ideal.span {g}) =
      hilbertPoly b J - shiftPoly e (hilbertPoly b (J.colon {g})) := by
  have hJg : (J ⊔ Ideal.span {g}).IsWeightedHomogeneous (multiWeight b) :=
    hJ.sup (isWeightedHomogeneous_span fun x hx ↦ ⟨e, (Set.mem_singleton_iff.mp hx) ▸ hg⟩)
  have hcol : (J.colon {g}).IsWeightedHomogeneous (multiWeight b) := hJ.colon hg
  obtain ⟨d₁, hd₁⟩ := exists_forall_le_hilbertFunction_eq_hilbertPoly hb hJ
  obtain ⟨d₂, hd₂⟩ := exists_forall_le_hilbertFunction_eq_hilbertPoly hb hcol
  refine hilbertPoly_eq_of_forall_le hb hJg (d₀ := d₁ ⊔ (d₂ + e)) fun D hD ↦ ?_
  have he : e ≤ D := le_add_self.trans (le_sup_right.trans hD)
  have hd₂' : d₂ ≤ D - e := le_tsub_of_add_le_right (le_sup_right.trans hD)
  obtain ⟨d, rfl⟩ : ∃ d, D = d + e := ⟨D - e, (tsub_add_cancel_of_le he).symm⟩
  rw [add_tsub_cancel_right] at hd₂'
  have key := finrank_sup_span_singleton_add_finrank_colon b hJ hg hg0 d
  have hsub : (fun i ↦ (((d + e) i : ℕ) : ℚ) - (e i : ℚ)) = fun i ↦ ((d i : ℕ) : ℚ) := by
    funext i
    simp
  rw [map_sub, eval_shiftPoly, hsub, ← hd₁ _ (le_sup_left.trans hD), ← hd₂ d hd₂',
    hilbertFunction_cast, hilbertFunction_cast, hilbertFunction_cast]
  have := congrArg (Nat.cast (R := ℚ)) key
  push_cast at this
  linarith

/-- The Hilbert polynomial of the whole multiprojective space is `∏ i, C(T_i + n_i, n_i)`, with
`n_i + 1` variables in the `i`-th block. -/
theorem hilbertPoly_bot [Fintype σ] [Fintype ι] {b : σ → ι} (hb : Function.Surjective b) :
    hilbertPoly (K := K) b ⊥ = blockCountPoly b := by
  refine hilbertPoly_eq_of_forall_le hb (isWeightedHomogeneous_bot _) (d₀ := 0) fun d _ ↦ ?_
  rw [eval_blockCountPoly hb, hilbertFunction, finrank_multiWeight,
    Submodule.restrictScalars_bot, bot_inf_eq, finrank_bot]
  simp

/-- **The Hilbert polynomial of a section by a nonzerodivisor.** For a multihomogeneous ideal `J`
and a nonzero multihomogeneous `g` of multidegree `e` with `(J : g) = J`,
`H_{J + (g)}(T) = H_J(T) - H_J(T - e)`. -/
theorem hilbertPoly_sup_span_singleton_of_colon_eq [Finite σ] [Finite ι] {b : σ → ι}
    (hb : Function.Surjective b) {J : Ideal (MvPolynomial σ K)}
    (hJ : J.IsWeightedHomogeneous (multiWeight b)) {g : MvPolynomial σ K} {e : ι → ℕ}
    (hg : IsWeightedHomogeneous (multiWeight b) g e) (hg0 : g ≠ 0) (hcol : J.colon {g} = J) :
    hilbertPoly b (J ⊔ Ideal.span {g}) = hilbertPoly b J - shiftPoly e (hilbertPoly b J) := by
  rw [hilbertPoly_sup_span_singleton hb hJ hg hg0, hcol]

omit [DecidableEq ι] in
/-- For a prime `𝔭` and `g ∉ 𝔭`, `(𝔭 : g) = 𝔭`. -/
theorem _root_.Ideal.colon_singleton_eq_of_isPrime {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime]
    {g : MvPolynomial σ K} (hg𝔭 : g ∉ 𝔭) : 𝔭.colon {g} = 𝔭 := by
  ext x
  rw [Submodule.mem_colon_singleton, smul_eq_mul]
  exact ⟨fun h ↦ (Ideal.IsPrime.mem_or_mem ‹_› h).resolve_right hg𝔭,
    fun h ↦ 𝔭.mul_mem_right g h⟩

/-- **The Hilbert polynomial of a hypersurface section.** For a multihomogeneous prime `𝔭` and a
multihomogeneous `g ∉ 𝔭` of multidegree `e`, `H_{𝔭 + (g)}(T) = H_𝔭(T) - H_𝔭(T - e)`. -/
theorem hilbertPoly_sup_span_singleton_of_isPrime [Finite σ] [Finite ι] {b : σ → ι}
    (hb : Function.Surjective b) {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime]
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b)) {g : MvPolynomial σ K} {e : ι → ℕ}
    (hg : IsWeightedHomogeneous (multiWeight b) g e) (hg𝔭 : g ∉ 𝔭) :
    hilbertPoly b (𝔭 ⊔ Ideal.span {g}) = hilbertPoly b 𝔭 - shiftPoly e (hilbertPoly b 𝔭) :=
  hilbertPoly_sup_span_singleton_of_colon_eq hb h𝔭 hg (fun h ↦ hg𝔭 (h ▸ 𝔭.zero_mem))
    (Ideal.colon_singleton_eq_of_isPrime hg𝔭)

end HilbertPolynomial

end MvPolynomial

end
end IntervalSource39

-- Upstream file STForMathlib/RingTheory/MvPolynomial/MultiprojectiveDegree.lean
section IntervalSource40
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/







-- Used only inside proofs.



/-!
# The top form of a multigraded Hilbert polynomial

The multigraded Hilbert polynomial `H_I` of a multihomogeneous ideal has nonnegative top
coefficients. More precisely, for `|α|` equal to its total degree, `α! · [T^α] H_I` is a natural
number: it counts the cones of type `α` in a decomposition of the standard monomials
(`MvPolynomial.coeff_hilbertPoly_mul_factorial`). These numbers are the multiprojective degrees of
`V(I)` (G. Rémond, *Élimination multihomogène*, Chapter 5 of Nesterenko–Philippon (eds.),
*Introduction to algebraic independence theory*, LNM 1752 (2001), Theorem 2.10 and §2.3).

The proof is a *Stanley decomposition* of the standard monomials. If every generator `g` of the
upper set of leading monomials has coordinates `≤ k`, whether a monomial `c` is standard depends
only on its truncation `min(c, k)`. The monomials with a given truncation `a` form the cone
`a + ℕ^{V}`, where `V` is the set of variables with `a s = k`. In multidegree `d` that cone has
`∏ i, C(d i - |a|_i + N_i - 1, N_i - 1)` points, with `N_i` the number of variables of `V` in the
`i`-th block, for `d` large. This is a polynomial in `d` of total degree `∑ (N_i - 1)` whose top
form is the monomial `∏ i, T_i^{N_i - 1} / (N_i - 1)!` (`MvPolynomial.agreeAbove_conePoly`).
Positive top forms cannot cancel in a sum.

The second half is the degree formula for hypersurface sections (Evertse 1995, Lemma 1(iv)). By
`MvPolynomial.hilbertPoly_sup_span_singleton_of_isPrime`, `H_{𝔭 + (g)}(T) = H_𝔭(T) - H_𝔭(T - e)`,
and to first order `P(T) - P(T - e) = ∑ i, e i ∂_i P` (`MvPolynomial.agreeAbove_sub_shiftPoly`).
So `d_β(𝔭 + (g)) = ∑ i, e i d_{β + ε_i}(𝔭)`, and with the positivity above the dimension drops by
exactly one when `g` has positive degree in every block.

## Main definitions

* `MvPolynomial.conePoly b V w`: the polynomial counting the points of a cone.
* `MvPolynomial.coneType b V`: its top exponent, `i ↦ N_i - 1`.
* `MvPolynomial.dirDeriv e`: the derivative `∑ i, e i ∂_i`.
* `MvPolynomial.multidegree b I α`: the degree `d_α(I) = α! · [T^α] H_I`.

## Main statements

* `MvPolynomial.exists_hilbertPoly_eq_sum_conePoly`: the Hilbert polynomial is a sum of cone
  polynomials; `MvPolynomial.exists_hilbertPoly_eq_sum_conePoly_lex` with the cones made of
  standard monomials for a chosen lexicographic order.
* `MvPolynomial.totalDegree_eq_sup_of_eq_sum_conePoly`: the top coefficients of a sum of cone
  polynomials count cones.
* `MvPolynomial.coeff_hilbertPoly_mul_factorial`: `α! · [T^α] H_I` is the number of cones of type
  `α`, in every degree `|α| ≥ deg H_I`.
* `MvPolynomial.coeff_hilbertPoly_nonneg`: the top coefficients are nonnegative, and
  `MvPolynomial.exists_multidegree_eq_natCast`: the top degrees are natural numbers.
* `MvPolynomial.agreeAbove_sub_shiftPoly`: the top part of `P(T) - P(T - e)` is `∑ i, e i ∂_i P`.
* `MvPolynomial.multidegree_sup_span_singleton_of_isPrime`: Evertse's Lemma 1(iv).
* `MvPolynomial.totalDegree_hilbertPoly_sup_span_singleton`: a hypersurface section of positive
  degree in every block drops the dimension by exactly one.
-/



open Finset

variable {σ ι K : Type*}

namespace MvPolynomial

section TopForms

theorem aeval_ascPochhammer (i : ι) (n : ℕ) :
    (Polynomial.aeval (X i + 1 : MvPolynomial ι ℚ) (ascPochhammer ℚ n)).totalDegree ≤ n ∧
      AgreeAbove n (Polynomial.aeval (X i + 1 : MvPolynomial ι ℚ) (ascPochhammer ℚ n))
        (X i ^ n) := by
  induction n with
  | zero => simpa using AgreeAbove.refl 0 (1 : MvPolynomial ι ℚ)
  | succ n ih =>
    have hlin : Polynomial.aeval (X i + 1 : MvPolynomial ι ℚ) (Polynomial.X + (n : Polynomial ℚ)) =
        X i + C (1 + n : ℚ) := by
      rw [map_add, Polynomial.aeval_X, map_natCast, C_add, map_natCast, add_assoc, map_one]
    rw [ascPochhammer_succ_right, map_mul, hlin, pow_succ]
    exact ⟨(totalDegree_mul _ _).trans (add_le_add ih.1 (totalDegree_X_add_C_le_one i _)),
      ih.2.mul (agreeAbove_X_add_C i _) ih.1 (totalDegree_pow_le_of_le_one
        (totalDegree_X_le_one i) n) (totalDegree_X_add_C_le_one i _) (totalDegree_X_le_one i)⟩

theorem totalDegree_binomPoly_le (n : ℕ) (i : ι) : (binomPoly n i).totalDegree ≤ n :=
  (totalDegree_C_mul_le _ _).trans (aeval_ascPochhammer i n).1

/-- The top form of `C(T_i + n, n)` is `T_i^n / n!`. -/
theorem agreeAbove_binomPoly (n : ℕ) (i : ι) :
    AgreeAbove n (binomPoly n i) (C ((n.factorial : ℚ)⁻¹) * X i ^ n) :=
  (aeval_ascPochhammer i n).2.C_mul _

theorem totalDegree_shiftPoly_le (a : ι → ℕ) (P : MvPolynomial ι ℚ) :
    (shiftPoly a P).totalDegree ≤ P.totalDegree := by
  refine totalDegree_aeval_le (fun i ↦ ?_) P
  rw [sub_eq_add_neg, ← C_neg]
  exact totalDegree_X_add_C_le_one i _

/-- Translation does not change the top form. -/
theorem agreeAbove_shiftPoly (a : ι → ℕ) (P : MvPolynomial ι ℚ) :
    AgreeAbove P.totalDegree (shiftPoly a P) P := by
  refine agreeAbove_aeval (fun i ↦ ?_) (fun i ↦ ?_) P
  · rw [sub_eq_add_neg, ← C_neg]
    exact agreeAbove_X_add_C i _
  · rw [sub_eq_add_neg, ← C_neg]
    exact totalDegree_X_add_C_le_one i _

end TopForms

section Cones

variable [Fintype ι] [DecidableEq ι]

/-- The number of variables of `V` in the `i`-th block, minus one: the exponent of `T_i` in the
top form of `conePoly b V w`. -/
noncomputable def coneType (b : σ → ι) (V : Finset σ) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ #{s ∈ V | b s = i} - 1

/-- The polynomial `∏ i, C(T_i - w_i + N_i - 1, N_i - 1)`, with `N_i` the number of variables of
`V` in the `i`-th block. For `d ≥ w` it counts the monomials of multidegree `d` in a cone
`a + ℕ^V` with `|a| = w`. -/
noncomputable def conePoly (b : σ → ι) (V : Finset σ) (w : ι → ℕ) : MvPolynomial ι ℚ :=
  shiftPoly w (∏ i, binomPoly (#{s ∈ V | b s = i} - 1) i)

omit [DecidableEq ι] in
theorem prod_C_mul_X_pow (c : ι → ℚ) (n : ι → ℕ) :
    ∏ i, C (c i) * X i ^ n i = monomial (Finsupp.equivFunOnFinite.symm n) (∏ i, c i) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finset.prod_mul_distrib,
    map_prod]
  simp

/-- The top form of a cone polynomial is `∏ i, T_i^{N_i - 1} / (N_i - 1)!`. -/
theorem agreeAbove_conePoly (b : σ → ι) (V : Finset σ) (w : ι → ℕ) :
    AgreeAbove (coneType b V).degree (conePoly b V w)
      (monomial (coneType b V) (∏ i, ((coneType b V i).factorial : ℚ)⁻¹)) ∧
      (conePoly b V w).totalDegree ≤ (coneType b V).degree := by
  set P := ∏ i, binomPoly (#{s ∈ V | b s = i} - 1) i
  have hdeg : (coneType b V).degree = ∑ i, (#{s ∈ V | b s = i} - 1) := by
    rw [Finsupp.degree_eq_sum]
    simp [coneType]
  have hP : P.totalDegree ≤ (coneType b V).degree :=
    hdeg ▸ (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ ↦
      totalDegree_binomPoly_le _ i)
  refine ⟨?_, (totalDegree_shiftPoly_le w P).trans hP⟩
  refine ((agreeAbove_shiftPoly w P).mono hP).trans ?_
  have := AgreeAbove.prod (s := univ) (fun i _ ↦ agreeAbove_binomPoly
    (#{s ∈ V | b s = i} - 1) i) (fun i _ ↦ totalDegree_binomPoly_le _ i)
    (fun i _ ↦ (totalDegree_C_mul_le _ _).trans
      (totalDegree_pow_le_of_le_one (totalDegree_X_le_one i) _))
  rw [prod_C_mul_X_pow, ← hdeg] at this
  exact this

theorem eval_conePoly (b : σ → ι) (V : Finset σ) {w d : ι → ℕ} (hwd : w ≤ d) :
    eval (fun i ↦ (d i : ℚ)) (conePoly b V w) =
      ∏ i, ((d i - w i + (#{s ∈ V | b s = i} - 1)).choose (#{s ∈ V | b s = i} - 1) : ℚ) := by
  rw [conePoly, eval_shiftPoly]
  have : (fun i ↦ (d i : ℚ) - (w i : ℚ)) = fun i ↦ ((d i - w i : ℕ) : ℚ) := by
    funext i
    rw [Nat.cast_sub (hwd i)]
  rw [this, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ eval_binomPoly _ i (fun i ↦ d i - w i)

end Cones

section Difference

variable [Fintype ι]

/-- The derivative `∑ i, e i ∂_i` in the direction `e`. -/
noncomputable def dirDeriv (e : ι → ℕ) : MvPolynomial ι ℚ →ₗ[ℚ] MvPolynomial ι ℚ :=
  ∑ i, (e i : ℚ) • (pderiv i).toLinearMap

theorem dirDeriv_apply (e : ι → ℕ) (P : MvPolynomial ι ℚ) :
    dirDeriv e P = ∑ i, (e i : ℚ) • pderiv i P := by
  simp [dirDeriv]

theorem coeff_dirDeriv (e : ι → ℕ) (P : MvPolynomial ι ℚ) (β : ι →₀ ℕ) :
    (dirDeriv e P).coeff β = ∑ i, (e i : ℚ) * (P.coeff (β + Finsupp.single i 1) * (β i + 1)) := by
  rw [dirDeriv_apply, coeff_sum]
  simp [coeff_pderiv]

omit [Fintype ι] in
theorem totalDegree_pderiv_le (i : ι) (P : MvPolynomial ι ℚ) :
    (pderiv i P).totalDegree ≤ P.totalDegree - 1 :=
  totalDegree_le_of_forall_coeff_eq_zero fun α hα ↦ by
    rw [coeff_pderiv, coeff_eq_zero_of_totalDegree_lt_degree, zero_mul]
    rw [map_add, Finsupp.degree_single]
    omega

theorem totalDegree_dirDeriv_le (e : ι → ℕ) (P : MvPolynomial ι ℚ) :
    (dirDeriv e P).totalDegree ≤ P.totalDegree - 1 := by
  rw [dirDeriv_apply]
  exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦
    (totalDegree_smul_le _ _).trans (totalDegree_pderiv_le i P))

omit [Fintype ι] in
theorem shiftPoly_mul (a : ι → ℕ) (P Q : MvPolynomial ι ℚ) :
    shiftPoly a (P * Q) = shiftPoly a P * shiftPoly a Q :=
  map_mul _ _ _

omit [Fintype ι] in
theorem shiftPoly_X (a : ι → ℕ) (i : ι) : shiftPoly a (X i) = X i - C (a i : ℚ) :=
  aeval_X _ _

omit [Fintype ι] in
theorem shiftPoly_smul (a : ι → ℕ) (c : ℚ) (P : MvPolynomial ι ℚ) :
    shiftPoly a (c • P) = c • shiftPoly a P :=
  map_smul (aeval fun i ↦ X i - C (a i : ℚ)) c P

omit [Fintype ι] in
theorem shiftPoly_sum {τ : Type*} (a : ι → ℕ) (s : Finset τ) (f : τ → MvPolynomial ι ℚ) :
    shiftPoly a (∑ t ∈ s, f t) = ∑ t ∈ s, shiftPoly a (f t) :=
  map_sum (aeval fun i ↦ X i - C (a i : ℚ)) f s

theorem agreeAbove_sub_shiftPoly_monomial (e : ι → ℕ) (v : ι →₀ ℕ) :
    AgreeAbove (v.degree - 1) (monomial v 1 - shiftPoly e (monomial v 1))
      (dirDeriv e (monomial v 1)) := by
  classical
  induction h : v.degree generalizing v with
  | zero =>
    have hv : v = 0 := by
      ext s
      have := (Finsupp.degree_eq_zero_iff v).mp h
      simp [this]
    subst hv
    have h1 : shiftPoly e (1 : MvPolynomial ι ℚ) = 1 := map_one _
    have h0 : monomial (0 : ι →₀ ℕ) (1 : ℚ) = 1 := rfl
    rw [h0, h1, sub_self, dirDeriv_apply]
    simpa using AgreeAbove.refl 0 (0 : MvPolynomial ι ℚ)
  | succ k ih =>
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra hne
      push Not at hne
      have : v = 0 := Finsupp.ext hne
      simp [this] at h
    set w := v - Finsupp.single i 1
    have hv : v = w + Finsupp.single i 1 :=
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))).symm
    have hw : w.degree = k := by
      have := congrArg Finsupp.degree hv
      rw [map_add, Finsupp.degree_single, h] at this
      omega
    have hXw : (monomial w (1 : ℚ)).totalDegree ≤ k :=
      (totalDegree_monomial_le _ _).trans (by rw [← hw, Finsupp.degree_apply]; rfl)
    rw [hv, monomial_add_single, pow_one]
    have hΔ : monomial w (1 : ℚ) * X i - shiftPoly e (monomial w 1 * X i) =
        (monomial w 1 - shiftPoly e (monomial w 1)) * X i +
          C (e i : ℚ) * shiftPoly e (monomial w 1) := by
      rw [shiftPoly_mul, shiftPoly_X]
      ring
    have hD : dirDeriv e (monomial w (1 : ℚ) * X i) =
        dirDeriv e (monomial w 1) * X i + C (e i : ℚ) * monomial w 1 := by
      simp only [dirDeriv_apply, Derivation.leibniz, pderiv_X, smul_add, Finset.sum_add_distrib,
        Finset.sum_mul]
      rw [add_comm]
      congr 1
      · exact Finset.sum_congr rfl fun x _ ↦ by rw [smul_mul_assoc, mul_comm, smul_eq_mul]
      · simp [Pi.single_apply, smul_eq_C_mul]
    rw [hΔ, hD]
    refine AgreeAbove.add ?_ ((agreeAbove_shiftPoly e _).mono hXw |>.C_mul _)
    rcases k with _ | k
    · rw [(ih w hw).eq_of_zero]
    · have ih' := ih w hw
      simp only [Nat.add_sub_cancel] at ih' ⊢
      have hD' : (dirDeriv e (monomial w (1 : ℚ))).totalDegree ≤ k :=
        (totalDegree_dirDeriv_le e _).trans (by omega)
      exact ih'.mul (AgreeAbove.refl 1 (X i)) (ih'.totalDegree_le hD') hD'
        (totalDegree_X_le_one i) (totalDegree_X_le_one i)

/-- **Taylor's formula to first order.** The top part of `P(T) - P(T - e)` is `∑ i, e i ∂_i P`. -/
theorem agreeAbove_sub_shiftPoly (e : ι → ℕ) (P : MvPolynomial ι ℚ) :
    AgreeAbove (P.totalDegree - 1) (P - shiftPoly e P) (dirDeriv e P) := by
  have key : ∀ v ∈ P.support, AgreeAbove (P.totalDegree - 1)
      (monomial v (P.coeff v) - shiftPoly e (monomial v (P.coeff v)))
      (dirDeriv e (monomial v (P.coeff v))) := by
    intro v hv
    have hm : monomial v (P.coeff v) = P.coeff v • monomial v (1 : ℚ) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hm, shiftPoly_smul, ← smul_sub, map_smul]
    have hdeg : v.degree ≤ P.totalDegree := by
      rw [Finsupp.degree_apply]
      exact le_totalDegree hv
    exact ((agreeAbove_sub_shiftPoly_monomial e v).mono (by omega)).smul _
  have := AgreeAbove.sum key
  rwa [Finset.sum_sub_distrib, ← shiftPoly_sum, ← map_sum, ← P.as_sum] at this

omit [Fintype ι] in
theorem totalDegree_sub_shiftPoly_le [Finite ι] (e : ι → ℕ) (P : MvPolynomial ι ℚ) :
    (P - shiftPoly e P).totalDegree ≤ P.totalDegree - 1 :=
  have := Fintype.ofFinite ι
  (agreeAbove_sub_shiftPoly e P).totalDegree_le (totalDegree_dirDeriv_le e P)

/-- The coefficients of `P(T) - P(T - e)` in degree `≥ deg P - 1`. -/
theorem coeff_sub_shiftPoly (e : ι → ℕ) (P : MvPolynomial ι ℚ) {β : ι →₀ ℕ}
    (hβ : P.totalDegree - 1 ≤ β.degree) :
    (P - shiftPoly e P).coeff β =
      ∑ i, (e i : ℚ) * (P.coeff (β + Finsupp.single i 1) * (β i + 1)) := by
  rw [agreeAbove_sub_shiftPoly e P β hβ, coeff_dirDeriv]

end Difference

section Truncation

/-- The truncation `min(c, k)` of a monomial, coordinatewise. -/
noncomputable def truncate (k : ℕ) (c : σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.mapRange (fun n ↦ min n k) (by simp) c

theorem truncate_apply (k : ℕ) (c : σ →₀ ℕ) (s : σ) : truncate k c s = min (c s) k :=
  Finsupp.mapRange_apply

/-- A monomial with coordinates `≤ k` divides `c` iff it divides the truncation of `c`. -/
theorem le_truncate_iff {k : ℕ} {g c : σ →₀ ℕ} (hg : ∀ s, g s ≤ k) :
    g ≤ truncate k c ↔ g ≤ c := by
  simp only [Finsupp.le_def, truncate_apply]
  exact forall_congr' fun s ↦ ⟨fun h ↦ h.trans (min_le_left _ _), fun h ↦ le_min h (hg s)⟩

variable [Fintype σ]

/-- The monomials with all coordinates `≤ k`. -/
noncomputable def box (k : ℕ) : Finset (σ →₀ ℕ) :=
  (univ : Finset σ).finsupp fun _ ↦ range (k + 1)

theorem mem_box {k : ℕ} {a : σ →₀ ℕ} : a ∈ box k ↔ ∀ s, a s ≤ k := by
  simp [box, Finset.mem_finsupp_iff]

theorem truncate_mem_box (k : ℕ) (c : σ →₀ ℕ) : truncate k c ∈ box k :=
  mem_box.mpr fun s ↦ by
    rw [truncate_apply]
    exact min_le_right _ _

/-- The variables that are free in the cone of monomials with truncation `a`. -/
def coneVars (k : ℕ) (a : σ →₀ ℕ) : Finset σ := {s | a s = k}

theorem truncate_eq_iff {k : ℕ} {a c : σ →₀ ℕ} (ha : a ∈ box k) :
    truncate k c = a ↔ a ≤ c ∧ (c - a).support ⊆ coneVars k a := by
  rw [mem_box] at ha
  simp only [Finsupp.ext_iff, truncate_apply, Finsupp.le_def, Finset.subset_iff,
    Finsupp.mem_support_iff, Finsupp.tsub_apply, coneVars, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · intro h
    exact ⟨fun s ↦ by have := h s; have := ha s; omega,
      fun s hs ↦ by have := h s; have := ha s; omega⟩
  · rintro ⟨h₁, h₂⟩ s
    have := h₁ s
    have := ha s
    by_cases hs : c s - a s = 0
    · omega
    · have := h₂ hs
      omega

end Truncation

section Count

variable [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]

/-- The monomials of multidegree `e` supported in `V`, counted with the blocks of `V`. -/
theorem card_filter_support_subset (b : σ → ι) (V : Finset σ) (e : ι → ℕ) :
    #((blockMonomials b e).filter (·.support ⊆ V)) =
      ∏ i, (#{s ∈ V | b s = i} + e i - 1).choose (e i) := by
  set b' : σ → Option ι := fun s ↦ if s ∈ V then some (b s) else none
  set e' : Option ι → ℕ := fun o ↦ o.elim 0 e
  have hnone : ({s | b' s = none} : Finset σ) = ({s | s ∉ V} : Finset σ) := by
    ext s
    by_cases hs : s ∈ V <;> simp [b', hs]
  have hsome : ∀ i, ({s | b' s = some i} : Finset σ) = {s ∈ V | b s = i} := by
    intro i
    ext s
    by_cases hs : s ∈ V <;> simp [b', hs]
  have hset : (blockMonomials b e).filter (·.support ⊆ V) = blockMonomials b' e' := by
    ext x
    rw [Finset.mem_filter, mem_blockMonomials, mem_blockMonomials, funext_iff, funext_iff]
    simp only [weight_multiWeight_apply, Option.forall, e', Option.elim, hnone, hsome]
    have hzero : x.support ⊆ V ↔ ∑ s with s ∉ V, x s = 0 := by
      rw [Finset.sum_eq_zero_iff, Finset.subset_iff]
      simp only [Finsupp.mem_support_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h s hs ↦ by_contra fun h' ↦ hs (h h'), fun h s hs ↦ by_contra fun h' ↦ hs (h s h')⟩
    have hblock : x.support ⊆ V → ∀ i, ∑ s with b s = i, x s = ∑ s ∈ V with b s = i, x s := by
      intro h i
      rw [Finset.sum_filter, Finset.sum_filter]
      refine (Finset.sum_subset (Finset.subset_univ V) fun s _ hs ↦ ?_).symm
      have : x s = 0 := by
        by_contra h'
        exact hs (h (Finsupp.mem_support_iff.mpr h'))
      simp [this]
    rw [hzero]
    constructor
    · rintro ⟨h, hV⟩
      refine ⟨hV, fun i ↦ ?_⟩
      rw [← hblock (hzero.mpr hV) i, h i]
    · rintro ⟨hV, h⟩
      refine ⟨fun i ↦ ?_, hV⟩
      rw [hblock (hzero.mpr hV) i, h i]
  rw [hset, card_blockMonomials, Fintype.prod_option]
  simp [e', hsome]

omit [Fintype σ] [DecidableEq σ] [Fintype ι] in
theorem weight_mono' {b : σ → ι} {a c : σ →₀ ℕ} (h : a ≤ c) :
    Finsupp.weight (multiWeight b) c =
      Finsupp.weight (multiWeight b) (c - a) + Finsupp.weight (multiWeight b) a := by
  rw [← map_add, tsub_add_cancel_of_le h]

/-- The monomials of multidegree `d` with truncation `a` are the translates by `a` of the
monomials of multidegree `d - |a|` supported in the free variables of `a`. -/
theorem card_filter_truncate_eq (b : σ → ι) {k : ℕ} {a : σ →₀ ℕ} (ha : a ∈ box k) {d : ι → ℕ}
    (hd : Finsupp.weight (multiWeight b) a ≤ d) :
    #((blockMonomials b d).filter (truncate k · = a)) =
      #((blockMonomials b (d - Finsupp.weight (multiWeight b) a)).filter
        (·.support ⊆ coneVars k a)) := by
  refine Finset.card_nbij' (· - a) (· + a) ?_ ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_coe, Finset.mem_filter, mem_blockMonomials, truncate_eq_iff ha] at hc
    rw [Finset.mem_coe, Finset.mem_filter, mem_blockMonomials]
    obtain ⟨hcw, hac, hsupp⟩ := hc
    refine ⟨?_, hsupp⟩
    rw [← hcw, weight_mono' hac, add_tsub_cancel_right]
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter, mem_blockMonomials] at hx
    rw [Finset.mem_coe, Finset.mem_filter, mem_blockMonomials, truncate_eq_iff ha,
      add_tsub_cancel_right, map_add, hx.1, tsub_add_cancel_of_le hd]
    exact ⟨rfl, le_add_self, hx.2⟩
  · intro c hc
    rw [Finset.mem_coe, Finset.mem_filter, truncate_eq_iff ha] at hc
    exact tsub_add_cancel_of_le hc.2.1
  · intro x _
    exact add_tsub_cancel_right x a

theorem card_filter_truncate_eq_zero (b : σ → ι) {k : ℕ} {a : σ →₀ ℕ} (ha : a ∈ box k)
    {d : ι → ℕ} (hd : ¬Finsupp.weight (multiWeight b) a ≤ d) :
    #((blockMonomials b d).filter (truncate k · = a)) = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c hc h
  rw [mem_blockMonomials] at hc
  rw [truncate_eq_iff ha] at h
  exact hd (hc ▸ weight_mono h.1)

/-- **Stanley decomposition.** If every monomial of `G` has coordinates `≤ k`, the standard
monomials for `G` are the disjoint union of the cones of the standard truncations. -/
theorem card_filter_forall_not_le_eq_sum (b : σ → ι) {G : Finset (σ →₀ ℕ)} {k : ℕ}
    (hk : ∀ g ∈ G, ∀ s, g s ≤ k) (d : ι → ℕ) :
    #((blockMonomials b d).filter fun c ↦ ∀ g ∈ G, ¬g ≤ c) =
      ∑ a ∈ (box k).filter (fun a ↦ ∀ g ∈ G, ¬g ≤ a),
        #((blockMonomials b d).filter (truncate k · = a)) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := truncate k)]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.filter_filter]
    refine congrArg _ (Finset.filter_congr fun c _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩)
    intro g hg hgc
    exact (Finset.mem_filter.mp ha).2 g hg (h ▸ (le_truncate_iff (hk g hg)).mpr hgc)
  · intro c hc
    rw [Finset.mem_coe, Finset.mem_filter] at hc ⊢
    exact ⟨truncate_mem_box k c, fun g hg hgc ↦ hc.2 g hg ((le_truncate_iff (hk g hg)).mp hgc)⟩

omit [DecidableEq σ] [Fintype ι] in
theorem weight_le_of_mem_box (b : σ → ι) {k : ℕ} {a : σ →₀ ℕ} (ha : a ∈ box k) (i : ι) :
    Finsupp.weight (multiWeight b) a i ≤ k * Fintype.card σ := by
  rw [weight_multiWeight_apply]
  calc ∑ s with b s = i, a s ≤ ∑ s, a s := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ ∑ _ : σ, k := Finset.sum_le_sum fun s _ ↦ mem_box.mp ha s
    _ = k * Fintype.card σ := by simp [mul_comm]

/-- For `d` large, the number of monomials of multidegree `d` with truncation `a` is the value
of a cone polynomial, or zero if the free variables of `a` miss a block. -/
theorem card_filter_truncate_eq_eval (b : σ → ι) {k : ℕ} {a : σ →₀ ℕ} (ha : a ∈ box k)
    {d : ι → ℕ} (hd : ∀ i, k * Fintype.card σ < d i) :
    (#((blockMonomials b d).filter (truncate k · = a)) : ℚ) =
      if ∀ i, ∃ s ∈ coneVars k a, b s = i then
        eval (fun i ↦ (d i : ℚ)) (conePoly b (coneVars k a) (Finsupp.weight (multiWeight b) a))
      else 0 := by
  have hw : Finsupp.weight (multiWeight b) a ≤ d :=
    fun i ↦ (weight_le_of_mem_box b ha i).trans (hd i).le
  rw [card_filter_truncate_eq b ha hw, card_filter_support_subset]
  split_ifs with hV
  · rw [eval_conePoly _ _ hw, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    obtain ⟨s, hs, hsi⟩ := hV i
    have : 0 < #{s ∈ coneVars k a | b s = i} := Finset.card_pos.mpr ⟨s, by simp [hs, hsi]⟩
    rw [Pi.sub_apply, show #{s ∈ coneVars k a | b s = i} + (d i -
      Finsupp.weight (multiWeight b) a i) - 1 = d i - Finsupp.weight (multiWeight b) a i +
        (#{s ∈ coneVars k a | b s = i} - 1) by omega, Nat.choose_symm_add]
  · push Not at hV
    obtain ⟨i, hi⟩ := hV
    have h0 : #{s ∈ coneVars k a | b s = i} = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun s hs hsi ↦ hi s hs hsi)
    have hpos : 0 < d i - Finsupp.weight (multiWeight b) a i := by
      have := weight_le_of_mem_box b ha i
      have := hd i
      omega
    rw [Nat.cast_eq_zero]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [h0, Pi.sub_apply, zero_add]
    exact Nat.choose_eq_zero_of_lt (Nat.sub_lt hpos Nat.one_pos)

end Count

section HilbertPolynomial

variable [Field K] [Finite σ] [Fintype ι] [DecidableEq ι]

/-- **The Hilbert polynomial is a sum of cone polynomials**, for the lexicographic order of a
given order on the variables. Every cone `a + ℕ^{V a}` meets every block and consists of standard
monomials. A set `T` of variables meeting every block, all of whose monomials are standard, is the
set of free variables of one of the cones. -/
theorem exists_hilbertPoly_eq_sum_conePoly_lex [LinearOrder σ] {b : σ → ι}
    (hb : Function.Surjective b) {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsWeightedHomogeneous (multiWeight b)) :
    ∃ (A : Finset (σ →₀ ℕ)) (V : (σ →₀ ℕ) → Finset σ), (∀ a ∈ A, ∀ i, ∃ s ∈ V a, b s = i) ∧
      (∀ a ∈ A, ∀ c : σ →₀ ℕ, c.support ⊆ V a → a + c ∉ leadingMonomials MonomialOrder.lex I) ∧
      (∀ T : Finset σ, (∀ i, ∃ s ∈ T, b s = i) →
        (∀ c : σ →₀ ℕ, c.support ⊆ T → c ∉ leadingMonomials MonomialOrder.lex I) →
          ∃ a ∈ A, V a = T) ∧
      hilbertPoly b I = ∑ a ∈ A, conePoly b (V a) (Finsupp.weight (multiWeight b) a) := by
  classical
  have := Fintype.ofFinite σ
  obtain ⟨G, hG⟩ := exists_finset_leadingMonomials (MonomialOrder.lex (σ := σ)) I
  set k := ∑ g ∈ G, ∑ s, g s + 1
  have hk : ∀ g ∈ G, ∀ s, g s ≤ k := fun g hg s ↦ Nat.le_succ_of_le
    ((Finset.single_le_sum (f := fun s ↦ g s) (fun s _ ↦ Nat.zero_le _) (Finset.mem_univ s)).trans
      (Finset.single_le_sum (f := fun g ↦ ∑ s, g s) (fun _ _ ↦ Nat.zero_le _) hg))
  have hstd : ∀ c, c ∉ leadingMonomials MonomialOrder.lex I ↔ ∀ g ∈ G, ¬g ≤ c := by
    intro c
    rw [hG]
    push Not
    rfl
  refine ⟨((box k).filter fun a ↦ ∀ g ∈ G, ¬g ≤ a).filter
    fun a ↦ ∀ i, ∃ s ∈ coneVars k a, b s = i, coneVars k,
    fun a ha ↦ (Finset.mem_filter.mp ha).2, fun a ha c hc ↦ ?_, fun T hTb hT ↦ ?_, ?_⟩
  · obtain ⟨⟨hbox, ha⟩, -⟩ := Finset.mem_filter.mp ha |>.imp_left Finset.mem_filter.mp
    have htr : truncate k (a + c) = a := by
      rw [truncate_eq_iff hbox, add_tsub_cancel_left]
      exact ⟨le_self_add, hc⟩
    rw [hstd]
    intro g hg hgc
    exact ha g hg (htr ▸ (le_truncate_iff (hk g hg)).mpr hgc)
  · set a : σ →₀ ℕ := Finsupp.onFinset T (fun s ↦ if s ∈ T then k else 0) fun s hs ↦ by
      by_contra h
      simp [h] at hs
    have happ : ∀ s, a s = if s ∈ T then k else 0 := fun s ↦ Finsupp.onFinset_apply
    have hV : coneVars k a = T := by
      ext s
      simp only [coneVars, Finset.mem_filter, Finset.mem_univ, true_and, happ]
      split_ifs with hs <;> simp [hs, k]
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_box.mpr fun s ↦ ?_, ?_⟩,
      hV ▸ hTb⟩, hV⟩
    · rw [happ]
      split_ifs <;> simp
    · refine (hstd a).mp (hT a fun s hs ↦ ?_)
      by_contra h
      simp [happ, h] at hs
  · refine hilbertPoly_eq_of_forall_le hb hI (d₀ := fun _ ↦ k * Fintype.card σ + 1)
      fun d hd ↦ ?_
    have hd' : ∀ i, k * Fintype.card σ < d i := fun i ↦ hd i
    rw [hilbertFunction_eq_card_filter MonomialOrder.lex b hI d]
    have hfilter : ((blockMonomials b d).filter (· ∉ leadingMonomials MonomialOrder.lex I)) =
        (blockMonomials b d).filter fun c ↦ ∀ g ∈ G, ¬g ≤ c :=
      Finset.filter_congr fun c _ ↦ hstd c
    rw [hfilter, card_filter_forall_not_le_eq_sum b hk, Nat.cast_sum, map_sum]
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    exact card_filter_truncate_eq_eval b (Finset.mem_filter.mp ha).1 hd'

/-- **The Hilbert polynomial is a sum of cone polynomials.** Every cone meets every block. -/
theorem exists_hilbertPoly_eq_sum_conePoly {b : σ → ι} (hb : Function.Surjective b)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsWeightedHomogeneous (multiWeight b)) :
    ∃ (A : Finset (σ →₀ ℕ)) (V : (σ →₀ ℕ) → Finset σ), (∀ a ∈ A, ∀ i, ∃ s ∈ V a, b s = i) ∧
      hilbertPoly b I = ∑ a ∈ A, conePoly b (V a) (Finsupp.weight (multiWeight b) a) := by
  have := Fintype.ofFinite σ
  let : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  obtain ⟨A, V, hV, -, -, hH⟩ := exists_hilbertPoly_eq_sum_conePoly_lex hb hI
  exact ⟨A, V, hV, hH⟩

omit [Finite σ] in
/-- **The top coefficients of a sum of cone polynomials count cones.** The total degree is the
largest cone type, and for `|α| ≥` the total degree, `α! · [T^α]` is the number of cones of type
`α`. -/
theorem totalDegree_eq_sup_of_eq_sum_conePoly {τ : Type*} {b : σ → ι} {P : MvPolynomial ι ℚ}
    {A : Finset τ} {V : τ → Finset σ} {w : τ → ι → ℕ}
    (hP : P = ∑ a ∈ A, conePoly b (V a) (w a)) :
    P.totalDegree = A.sup (fun a ↦ (coneType b (V a)).degree) ∧
      ∀ α : ι →₀ ℕ, P.totalDegree ≤ α.degree →
        P.coeff α * ∏ i, ((α i).factorial : ℚ) = #(A.filter fun a ↦ coneType b (V a) = α) := by
  have hQ := fun a (_ : a ∈ A) ↦ (agreeAbove_conePoly b (V a) (w a)).1
  have hdeg := fun a (_ : a ∈ A) ↦ (agreeAbove_conePoly b (V a) (w a)).2
  have htot : P.totalDegree = A.sup (fun a ↦ (coneType b (V a)).degree) := by
    rw [hP]
    exact totalDegree_sum_of_agreeAbove hQ hdeg fun a _ ↦
      Finset.prod_pos fun i _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
  refine ⟨htot, fun α hα ↦ ?_⟩
  have hα' : ∀ a ∈ A, (coneType b (V a)).degree ≤ α.degree := fun a ha ↦
    (Finset.le_sup (f := fun a ↦ (coneType b (V a)).degree) ha).trans (htot ▸ hα)
  rw [hP, coeff_sum_of_agreeAbove hQ hα', Finset.sum_mul]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [(Finset.mem_filter.mp ha).2, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ ↦
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- **The top coefficients of the Hilbert polynomial count cones.** In a decomposition of the
standard monomials into cones meeting every block, the total degree of `H_I` is the largest cone
type, and for `|α| ≥ deg H_I`, `α! · [T^α] H_I` is the number of cones of type `α`. -/
theorem coeff_hilbertPoly_mul_factorial {b : σ → ι} (hb : Function.Surjective b)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsWeightedHomogeneous (multiWeight b)) :
    ∃ (A : Finset (σ →₀ ℕ)) (V : (σ →₀ ℕ) → Finset σ),
      (hilbertPoly b I).totalDegree = A.sup (fun a ↦ (coneType b (V a)).degree) ∧
      ∀ α : ι →₀ ℕ, (hilbertPoly b I).totalDegree ≤ α.degree →
        (hilbertPoly b I).coeff α * ∏ i, ((α i).factorial : ℚ) =
          #(A.filter fun a ↦ coneType b (V a) = α) := by
  obtain ⟨A, V, -, hH⟩ := exists_hilbertPoly_eq_sum_conePoly hb hI
  exact ⟨A, V, totalDegree_eq_sup_of_eq_sum_conePoly hH⟩

omit [Fintype ι] in
/-- **The top coefficients of the Hilbert polynomial are nonnegative.** -/
theorem coeff_hilbertPoly_nonneg [Finite ι] {b : σ → ι} (hb : Function.Surjective b)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsWeightedHomogeneous (multiWeight b))
    {α : ι →₀ ℕ} (hα : (hilbertPoly b I).totalDegree ≤ α.degree) :
    0 ≤ (hilbertPoly b I).coeff α := by
  have := Fintype.ofFinite ι
  obtain ⟨A, V, -, h⟩ := coeff_hilbertPoly_mul_factorial hb hI
  have hpos : (0 : ℚ) < ∏ i, ((α i).factorial : ℚ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  have := h α hα
  have hnn : (0 : ℚ) ≤ (hilbertPoly b I).coeff α * ∏ i, ((α i).factorial : ℚ) :=
    this ▸ Nat.cast_nonneg _
  exact nonneg_of_mul_nonneg_left hnn hpos

/-- The *multiprojective degree* `d_α(I) = α! · [T^α] H_I`. For `|α| = deg H_I` it is a natural
number (`MvPolynomial.exists_multidegree_eq_natCast`), the degree of type `α` of `V(I)`. -/
noncomputable def multidegree (b : σ → ι) (I : Ideal (MvPolynomial σ K)) (α : ι →₀ ℕ) : ℚ :=
  (∏ i, ((α i).factorial : ℚ)) * (hilbertPoly b I).coeff α

theorem exists_multidegree_eq_natCast {b : σ → ι} (hb : Function.Surjective b)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsWeightedHomogeneous (multiWeight b))
    {α : ι →₀ ℕ} (hα : (hilbertPoly b I).totalDegree ≤ α.degree) :
    ∃ n : ℕ, multidegree b I α = n := by
  obtain ⟨A, V, -, h⟩ := coeff_hilbertPoly_mul_factorial hb hI
  exact ⟨_, (mul_comm _ _).trans (h α hα)⟩

omit [DecidableEq ι] in
theorem prod_factorial_add_single (β : ι →₀ ℕ) (i : ι) :
    ∏ j, (((β + Finsupp.single i 1 : ι →₀ ℕ) j).factorial : ℚ) =
      (∏ j, ((β j).factorial : ℚ)) * (β i + 1) := by
  classical
  have : ∀ j, (((β + Finsupp.single i 1 : ι →₀ ℕ) j).factorial : ℚ) =
      ((β j).factorial : ℚ) * if j = i then (β i + 1 : ℚ) else 1 := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp [Nat.factorial_succ, mul_comm]
    · simp [hj]
  rw [Finset.prod_congr rfl fun j _ ↦ this j, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp

variable {J : Ideal (MvPolynomial σ K)} {b : σ → ι} {g : MvPolynomial σ K} {e : ι → ℕ}

/-- **The degrees of a section by a nonzerodivisor.** For a multihomogeneous ideal `J` and a
nonzero multihomogeneous `g` of multidegree `e` with `(J : g) = J`, in every degree
`|β| ≥ deg H_J - 1`: `d_β(J + (g)) = ∑ i, e i · d_{β + ε_i}(J)`. -/
theorem multidegree_sup_span_singleton_of_colon_eq (hb : Function.Surjective b)
    (hJ : J.IsWeightedHomogeneous (multiWeight b))
    (hg : IsWeightedHomogeneous (multiWeight b) g e) (hg0 : g ≠ 0) (hcol : J.colon {g} = J)
    {β : ι →₀ ℕ} (hβ : (hilbertPoly b J).totalDegree - 1 ≤ β.degree) :
    multidegree b (J ⊔ Ideal.span {g}) β =
      ∑ i, (e i : ℚ) * multidegree b J (β + Finsupp.single i 1) := by
  rw [multidegree, hilbertPoly_sup_span_singleton_of_colon_eq hb hJ hg hg0 hcol,
    coeff_sub_shiftPoly e _ hβ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [multidegree, prod_factorial_add_single]
  ring

omit [Fintype ι] in
/-- A section by a nonzerodivisor has dimension at most `dim V(J) - 1`. -/
theorem totalDegree_hilbertPoly_sup_span_singleton_le_of_colon_eq [Finite ι]
    (hb : Function.Surjective b) (hJ : J.IsWeightedHomogeneous (multiWeight b))
    (hg : IsWeightedHomogeneous (multiWeight b) g e) (hg0 : g ≠ 0) (hcol : J.colon {g} = J) :
    (hilbertPoly b (J ⊔ Ideal.span {g})).totalDegree ≤ (hilbertPoly b J).totalDegree - 1 := by
  have := Fintype.ofFinite ι
  rw [hilbertPoly_sup_span_singleton_of_colon_eq hb hJ hg hg0 hcol]
  exact totalDegree_sub_shiftPoly_le e _

omit [Fintype ι] in
/-- **A section by a nonzerodivisor drops the dimension by exactly one** when it has positive
degree in every block and `V(J)` has positive dimension. -/
theorem totalDegree_hilbertPoly_sup_span_singleton_of_colon_eq [Finite ι]
    (hb : Function.Surjective b) (hJ : J.IsWeightedHomogeneous (multiWeight b))
    (hg : IsWeightedHomogeneous (multiWeight b) g e) (hg0 : g ≠ 0) (hcol : J.colon {g} = J)
    (he : ∀ i, 0 < e i) (hpos : 1 ≤ (hilbertPoly b J).totalDegree) :
    (hilbertPoly b (J ⊔ Ideal.span {g})).totalDegree = (hilbertPoly b J).totalDegree - 1 := by
  have := Fintype.ofFinite ι
  refine le_antisymm
    (totalDegree_hilbertPoly_sup_span_singleton_le_of_colon_eq hb hJ hg hg0 hcol) ?_
  set H := hilbertPoly b J
  have hne : H.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    simp [totalDegree, h] at hpos
  obtain ⟨α, hα, hαdeg⟩ := Finset.exists_mem_eq_sup _ hne fun s ↦ s.sum fun _ e ↦ e
  have hαdeg' : α.degree = H.totalDegree := by
    rw [Finsupp.degree_apply, totalDegree, hαdeg]
    rfl
  have hαpos : 0 < H.coeff α :=
    lt_of_le_of_ne (coeff_hilbertPoly_nonneg hb hJ hαdeg'.ge) (mem_support_iff.mp hα).symm
  obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
    by_contra h
    push Not at h
    have : α = 0 := Finsupp.ext h
    rw [this, map_zero] at hαdeg'
    omega
  set β := α - Finsupp.single i 1
  have hβα : β + Finsupp.single i 1 = α :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  have hβdeg : β.degree = H.totalDegree - 1 := by
    have := congrArg Finsupp.degree hβα
    rw [map_add, Finsupp.degree_single] at this
    omega
  have hcoeff := coeff_sub_shiftPoly e H (β := β) hβdeg.ge
  have hterm : ∀ j ∈ (univ : Finset ι),
      0 ≤ (e j : ℚ) * (H.coeff (β + Finsupp.single j 1) * (β j + 1)) := by
    intro j _
    refine mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (coeff_hilbertPoly_nonneg hb hJ
      (?_ : H.totalDegree ≤ _)) (by positivity))
    rw [map_add, Finsupp.degree_single, hβdeg]
    omega
  have hlt : 0 < (H - shiftPoly e H).coeff β := by
    rw [hcoeff]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum hterm (Finset.mem_univ i))
    rw [hβα]
    exact mul_pos (Nat.cast_pos.mpr (he i)) (mul_pos hαpos (by positivity))
  rw [hilbertPoly_sup_span_singleton_of_colon_eq hb hJ hg hg0 hcol, ← hβdeg, Finsupp.degree_apply]
  exact le_totalDegree (mem_support_iff.mpr hlt.ne')


variable {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime]

/-- **The degrees of a hypersurface section** (Evertse 1995, Lemma 1(iv)). For a
multihomogeneous prime `𝔭` and a multihomogeneous `g ∉ 𝔭` of multidegree `e`, in every degree
`|β| ≥ deg H_𝔭 - 1`: `d_β(𝔭 + (g)) = ∑ i, e i · d_{β + ε_i}(𝔭)`. -/
theorem multidegree_sup_span_singleton_of_isPrime (hb : Function.Surjective b)
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b))
    (hg : IsWeightedHomogeneous (multiWeight b) g e) (hg𝔭 : g ∉ 𝔭) {β : ι →₀ ℕ}
    (hβ : (hilbertPoly b 𝔭).totalDegree - 1 ≤ β.degree) :
    multidegree b (𝔭 ⊔ Ideal.span {g}) β =
      ∑ i, (e i : ℚ) * multidegree b 𝔭 (β + Finsupp.single i 1) :=
  multidegree_sup_span_singleton_of_colon_eq hb h𝔭 hg (fun h ↦ hg𝔭 (h ▸ 𝔭.zero_mem))
    (Ideal.colon_singleton_eq_of_isPrime hg𝔭) hβ

omit [Fintype ι] in
/-- A hypersurface section of `V(𝔭)` has dimension at most `dim V(𝔭) - 1`. -/
theorem totalDegree_hilbertPoly_sup_span_singleton_le [Finite ι] (hb : Function.Surjective b)
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b))
    (hg : IsWeightedHomogeneous (multiWeight b) g e) (hg𝔭 : g ∉ 𝔭) :
    (hilbertPoly b (𝔭 ⊔ Ideal.span {g})).totalDegree ≤ (hilbertPoly b 𝔭).totalDegree - 1 :=
  totalDegree_hilbertPoly_sup_span_singleton_le_of_colon_eq hb h𝔭 hg
    (fun h ↦ hg𝔭 (h ▸ 𝔭.zero_mem)) (Ideal.colon_singleton_eq_of_isPrime hg𝔭)

omit [Fintype ι] in
/-- **A hypersurface section drops the dimension by exactly one.** If `g ∉ 𝔭` has positive
degree in every block and `V(𝔭)` has positive dimension, then
`dim V(𝔭 + (g)) = dim V(𝔭) - 1`. -/
theorem totalDegree_hilbertPoly_sup_span_singleton [Finite ι] (hb : Function.Surjective b)
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b))
    (hg : IsWeightedHomogeneous (multiWeight b) g e) (hg𝔭 : g ∉ 𝔭) (he : ∀ i, 0 < e i)
    (hpos : 1 ≤ (hilbertPoly b 𝔭).totalDegree) :
    (hilbertPoly b (𝔭 ⊔ Ideal.span {g})).totalDegree = (hilbertPoly b 𝔭).totalDegree - 1 :=
  totalDegree_hilbertPoly_sup_span_singleton_of_colon_eq hb h𝔭 hg
    (fun h ↦ hg𝔭 (h ▸ 𝔭.zero_mem)) (Ideal.colon_singleton_eq_of_isPrime hg𝔭) he hpos

end HilbertPolynomial

end MvPolynomial

end
end IntervalSource40

-- Upstream file STForMathlib/RingTheory/MvPolynomial/BaseChange.lean
section IntervalSource41
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.



/-!
# Multigraded ideals under extension of the coefficients

Extension of the coefficients `R → L` for multigraded ideals of `R[X]`, `X` in blocks.

* The homogeneous components of the elements of the extension `I L[X]` are spanned by the images
  of the homogeneous elements of `I`
  (`MvPolynomial.weightedHomogeneousComponent_mem_span_homogImage`).
* For a field extension `K → L` and a multihomogeneous ideal `I` of `K[X]`, the extension keeps
  the leading monomials and the dimensions `dim (I L[X])_d = dim_K I_d`, so it keeps the Hilbert
  function and the Hilbert polynomial (`MvPolynomial.hilbertFunction_map`,
  `MvPolynomial.hilbertPoly_map`). Rémond uses this for `L[X]/𝔭 L[X] ≅ (K[X]/𝔭) ⊗_K L` in the
  proof of Lemma 2.12 (G. Rémond, *Élimination multihomogène*, Chapter 5 of Nesterenko–Philippon
  (eds.), *Introduction to algebraic independence theory*, LNM 1752 (2001)).
-/



open Finset Module

namespace MvPolynomial

section Components

variable {σ M R S : Type*} [AddCommMonoid M] [CommSemiring R] [CommSemiring S] {w : σ → M}

/-- A polynomial is the sum of its homogeneous components, as a `Finset` sum. -/
theorem sum_weightedHomogeneousComponent_image [DecidableEq M] (p : MvPolynomial σ R) :
    ∑ e ∈ p.support.image (Finsupp.weight w), weightedHomogeneousComponent w e p = p := by
  ext c
  simp only [coeff_sum, coeff_weightedHomogeneousComponent]
  rw [Finset.sum_eq_single (Finsupp.weight w c)]
  · simp
  · intro e _ he
    simp [Ne.symm he]
  · intro hc
    simp only [mem_image, mem_support_iff, not_exists, not_and] at hc
    by_contra h
    exact hc c (by simpa using h) rfl

/-- Homogeneous components commute with maps of coefficients. -/
theorem weightedHomogeneousComponent_map (f : R →+* S) (e : M) (p : MvPolynomial σ R) :
    weightedHomogeneousComponent w e (map f p) = map f (weightedHomogeneousComponent w e p) := by
  classical
  ext c
  simp only [coeff_weightedHomogeneousComponent, coeff_map]
  split_ifs <;> simp

/-- The extension of a homogeneous ideal along a map of coefficients is homogeneous. -/
theorem _root_.Ideal.IsWeightedHomogeneous.map {I : Ideal (MvPolynomial σ R)}
    (hI : I.IsWeightedHomogeneous w) (f : R →+* S) :
    (I.map (MvPolynomial.map f)).IsWeightedHomogeneous w := by
  classical
  have heq : I.map (MvPolynomial.map f) = Ideal.span
      (MvPolynomial.map f '' {p | p ∈ I ∧ ∃ e, IsWeightedHomogeneous w p e}) := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun p hp ↦ ?_)
      (Ideal.span_le.mpr ?_)
    · rw [Ideal.mem_comap, ← sum_weightedHomogeneousComponent_image (w := w) p, map_sum]
      exact Ideal.sum_mem _ fun e _ ↦ Ideal.subset_span
        ⟨_, ⟨hI hp e, e, weightedHomogeneousComponent_isWeightedHomogeneous e p⟩, rfl⟩
    · rintro _ ⟨p, ⟨hp, -⟩, rfl⟩
      exact Ideal.mem_map_of_mem _ hp
  rw [heq]
  refine isWeightedHomogeneous_span fun g hg ↦ ?_
  obtain ⟨p, ⟨-, e, he⟩, rfl⟩ := hg
  refine ⟨e, fun c hc ↦ he fun h0 ↦ hc ?_⟩
  rw [coeff_map, h0, map_zero]


end Components

variable {σ ι : Type*} [DecidableEq ι] {b : σ → ι}

section Span

variable {A L : Type*} [CommRing A] [CommRing L] (ρ : A →+* L) (I' : Ideal (MvPolynomial σ A))

/-- The images under `ρ` of the elements of `I'` homogeneous of multidegree `k`. -/
def homogImage (k : ι → ℕ) : Set (MvPolynomial σ L) :=
  MvPolynomial.map ρ '' {Q | Q ∈ I' ∧ IsWeightedHomogeneous (multiWeight b) Q k}

theorem monomial_mul_mem_span_homogImage {k : ι → ℕ} {y : MvPolynomial σ L}
    (hy : y ∈ Submodule.span L (homogImage (b := b) ρ I' k)) (c : σ →₀ ℕ) (a : L) :
    monomial c a * y ∈ Submodule.span L
      (homogImage (b := b) ρ I' (k + Finsupp.weight (multiWeight b) c)) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨Q, ⟨hQ, hQk⟩, rfl⟩ := hy
    have : monomial c a * MvPolynomial.map ρ Q =
        a • MvPolynomial.map ρ (monomial c 1 * Q) := by
      rw [map_mul, map_monomial, map_one, smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one]
    rw [this]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨I'.mul_mem_left _ hQ, ?_⟩, rfl⟩)
    rw [add_comm]
    exact (isWeightedHomogeneous_monomial _ _ _ rfl).mul hQk
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul a' x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

theorem weightedHomogeneousComponent_monomial_mul [Fintype ι] (c : σ →₀ ℕ) (a : L)
    (x : MvPolynomial σ L) (k : ι → ℕ) :
    weightedHomogeneousComponent (multiWeight b) k (monomial c a * x) =
      if Finsupp.weight (multiWeight b) c ≤ k then
        monomial c a * weightedHomogeneousComponent (multiWeight b) (k - Finsupp.weight
          (multiWeight b) c) x
      else 0 := by
  split_ifs with h
  · conv_lhs => rw [← tsub_add_cancel_of_le h, mul_comm]
    rw [(isWeightedHomogeneous_monomial _ c a rfl).weightedHomogeneousComponent_add_mul,
      mul_comm]
  · refine weightedHomogeneousComponent_eq_zero' _ _ fun e he hek ↦ h ?_
    rw [mem_support_iff, mul_comm, coeff_mul_monomial'] at he
    split_ifs at he with hce
    · obtain ⟨e', rfl⟩ := le_iff_exists_add.mp hce
      rw [← hek, map_add]
      exact le_self_add
    · exact absurd rfl he

/-- The homogeneous components of the elements of the extension `I' L[X]` are spanned by the
images of the homogeneous elements of `I'`. -/
theorem weightedHomogeneousComponent_mem_span_homogImage [Finite ι]
    (hI' : I'.IsWeightedHomogeneous (multiWeight b)) {x : MvPolynomial σ L}
    (hx : x ∈ I'.map (MvPolynomial.map ρ)) (k : ι → ℕ) :
    weightedHomogeneousComponent (multiWeight b) k x ∈
      Submodule.span L (homogImage (b := b) ρ I' k) := by
  have := Fintype.ofFinite ι
  induction hx using Submodule.span_induction generalizing k with
  | mem x hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    rw [weightedHomogeneousComponent_map]
    exact Submodule.subset_span ⟨_, ⟨hI' hP k, weightedHomogeneousComponent_isWeightedHomogeneous
      _ _⟩, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ (hx k) (hy k)
  | smul a x _ hx =>
    rw [smul_eq_mul]
    induction a using MvPolynomial.induction_on' generalizing k with
    | monomial c a =>
      rw [weightedHomogeneousComponent_monomial_mul]
      split_ifs with h
      · have := monomial_mul_mem_span_homogImage ρ I' (hx (k - Finsupp.weight (multiWeight b) c))
          c a
        rwa [tsub_add_cancel_of_le h] at this
      · exact Submodule.zero_mem _
    | add p q hp hq => rw [add_mul, map_add]; exact Submodule.add_mem _ (hp k) (hq k)

end Span

section Field

variable {K L : Type*} [Field K] [Field L] (ρ : K →+* L)

/-- A map of coefficient fields keeps leading monomials. -/
theorem degree_map (m : MonomialOrder σ) (f : MvPolynomial σ K) :
    m.degree (MvPolynomial.map ρ f) = m.degree f := by
  rw [MonomialOrder.degree, MonomialOrder.degree, support_map_of_injective _ ρ.injective]

/-- The leading monomials of `I` are leading monomials of its extension `I L[X]`. -/
theorem leadingMonomials_subset_map (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ K)) :
    leadingMonomials m I ⊆ leadingMonomials m (I.map (MvPolynomial.map ρ)) := by
  rintro c ⟨f, hf, hf0, rfl⟩
  refine ⟨MvPolynomial.map ρ f, Ideal.mem_map_of_mem _ hf, fun h ↦ hf0 ?_, degree_map ρ m f⟩
  exact map_injective ρ ρ.injective (h.trans (map_zero _).symm)

variable [Finite σ] [Finite ι]

/-- **The homogeneous parts of an ideal keep their dimension under extension of the field of
coefficients.** The extension `(I L[X])_d` is spanned by the image of `I_d`, so its dimension is at
most `dim_K I_d`; leading monomials give the other inequality. -/
theorem finrank_map_inf_weightedHomogeneousSubmodule {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsWeightedHomogeneous (multiWeight b)) (d : ι → ℕ) :
    finrank L ↥((I.map (MvPolynomial.map ρ)).restrictScalars L ⊓
      weightedHomogeneousSubmodule L (multiWeight b) d) =
      finrank K ↥(I.restrictScalars K ⊓ weightedHomogeneousSubmodule K (multiWeight b) d) := by
  classical
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ι
  let : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  set m := MonomialOrder.lex (σ := σ)
  refine le_antisymm ?_ ?_
  · set V := I.restrictScalars K ⊓ weightedHomogeneousSubmodule K (multiWeight b) d
    have : FiniteDimensional K V := Submodule.finiteDimensional_of_le inf_le_right
    let v := Module.finBasis K V
    have hle : (I.map (MvPolynomial.map ρ)).restrictScalars L ⊓
        weightedHomogeneousSubmodule L (multiWeight b) d ≤
        Submodule.span L (Set.range fun i ↦ MvPolynomial.map ρ (v i : MvPolynomial σ K)) := by
      rintro x ⟨hxI, hxd⟩
      have hx := weightedHomogeneousComponent_mem_span_homogImage ρ I hI hxI d
      rw [IsWeightedHomogeneous.weightedHomogeneousComponent_same hxd] at hx
      refine Submodule.span_le.mpr ?_ hx
      rintro _ ⟨Q, ⟨hQI, hQd⟩, rfl⟩
      have hQ := congrArg (fun y : V ↦ MvPolynomial.map ρ (y : MvPolynomial σ K))
        (v.sum_repr ⟨Q, hQI, hQd⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, smul_eq_C_mul, map_mul,
        map_C] at hQ
      rw [← hQ]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have : FiniteDimensional L (Submodule.span L
        (Set.range fun i ↦ MvPolynomial.map ρ (v i : MvPolynomial σ K))) :=
      FiniteDimensional.span_of_finite L (Set.finite_range _)
    refine (Submodule.finrank_mono hle).trans ((finrank_range_le_card _).trans ?_)
    simp
  · rw [finrank_inf_weightedHomogeneousSubmodule m hI fun _ ↦ mem_blockMonomials,
      finrank_inf_weightedHomogeneousSubmodule m (hI.map _) fun _ ↦ mem_blockMonomials]
    exact Finset.card_le_card (Finset.monotone_filter_right _
      fun c _ hc ↦ leadingMonomials_subset_map ρ m I hc)

/-- **The Hilbert function does not change under extension of the field of coefficients.** -/
theorem hilbertFunction_map {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsWeightedHomogeneous (multiWeight b)) :
    hilbertFunction b (I.map (MvPolynomial.map ρ)) = hilbertFunction b I := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ι
  funext d
  rw [hilbertFunction, hilbertFunction, finrank_multiWeight, finrank_multiWeight,
    finrank_map_inf_weightedHomogeneousSubmodule ρ hI]

/-- **The Hilbert polynomial does not change under extension of the field of coefficients.** -/
theorem hilbertPoly_map {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsWeightedHomogeneous (multiWeight b)) :
    hilbertPoly b (I.map (MvPolynomial.map ρ)) = hilbertPoly b I := by
  rw [hilbertPoly, hilbertPoly, hilbertFunction_map ρ hI]

end Field

end MvPolynomial

end

end IntervalSource41

-- Upstream file STForMathlib/RingTheory/MvPolynomial/Elimination.lean
section IntervalSource42
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.





/-!
# Multihomogeneous elimination

This file starts G. Rémond's theory of multihomogeneous elimination (*Élimination
multihomogène*, Chapter 5 of Nesterenko–Philippon (eds.), *Introduction to algebraic independence
theory*, LNM 1752 (2001), §2.1), the basis of his multiprojective heights (Chapter 7).

The variables of `R[X]` are split into blocks by `b : σ → ι`, one block for each factor of
`ℙ^{n_1} × ⋯ × ℙ^{n_q}`. For an index `d = (d_l)_{l ∈ κ}` of multidegrees (Rémond's
`(d_1, …, d_r)`, indexed by any type `κ`), `A[d] = R[u]` is the polynomial ring in the
coefficients `u^{(l)}_m` of the generic forms `U_l = ∑_m u^{(l)}_m X^m` of multidegrees `d_l`.
For an ideal `I` of `R[X]`, `I[d]` is the ideal of `A[d][X]` generated by `I` and the `U_l`, the
*characteristic ideal* `𝔄_d(I)` is its saturation by the irrelevant ideal `𝔪_ε` (generated by
the monomials of multidegree `(1, …, 1)`), and the *eliminant ideal* is
`𝔈_d(I) = 𝔄_d(I) ∩ A[d]`. Specializing `u` in a field, `𝔈_d(I)` vanishes
exactly when the specialized forms have a common zero on `V(I)` with a nonzero coordinate in
every block (the elimination theorem).

## Main definitions

* `MvPolynomial.genericForm`, `MvPolynomial.genericIdeal`: `U_l` and `I[d]`.
* `MvPolynomial.irrelevantIdeal`: `𝔪_ε`.
* `MvPolynomial.charIdeal`, `MvPolynomial.elimIdeal`: `𝔄_d(I)` and `𝔈_d(I)` (Def. 2.1).
* `MvPolynomial.subst`: Rémond's substitution `δ`,
  `u^{(l)}_m ↦ ∑_{m'} (s_{m,m'} - s_{m',m}) X^{m'}`, which kills every `U_l`.

## Main statements

* `Submodule.exists_smul_single_mem_of_span_eq_top`: the determinant trick.
* `MvPolynomial.elimIdeal_le_ker_iff`: **the elimination theorem** (Thm 2.2) over an
  algebraically closed field, for a multihomogeneous `I`. The hard direction combines the
  Nullstellensatz with the determinant trick in one multidegree.
* `MvPolynomial.mem_charIdeal_iff_subst`: Rémond's Lemma 2.3, `f ∈ 𝔄_d(I)` if and only if `δ(f)`
  is in the saturation of `I 𝔖B[d]`. The proof inverts `∏_i X_{t_i}` and undoes `δ` modulo the
  `U_l`.
* `MvPolynomial.isPrime_charIdeal`, `MvPolynomial.isPrime_elimIdeal`,
  `MvPolynomial.comap_map_C_charIdeal`, `MvPolynomial.charIdeal_inf`,
  `MvPolynomial.elimIdeal_inf`: Lemma 2.4. For a prime `𝔭` not containing `𝔪_ε`, `𝔄_d(𝔭)` and
  `𝔈_d(𝔭)` are prime and `𝔄_d(𝔭) ∩ R[X] = 𝔭`; both ideals commute with intersections.
-/



open Module Finset

/-- **The determinant trick.** If the images under `ρ : R → L` of a submodule `N` of `R^ι` span
`L^ι`, then some `Δ` with `ρ Δ ≠ 0` multiplies every unit vector into `N`: take `Δ` the
determinant of `|ι|` vectors of `N` whose images are a basis, and use the adjugate. -/
theorem Submodule.exists_smul_single_mem_of_span_eq_top {R L ι : Type*} [CommRing R] [Field L]
    [Finite ι] [DecidableEq ι] (ρ : R →+* L) (N : Submodule R (ι → R))
    (hN : Submodule.span L ((fun v ↦ ρ ∘ v) '' (N : Set (ι → R))) = ⊤) :
    ∃ Δ : R, ρ Δ ≠ 0 ∧ ∀ i, Δ • Pi.single i 1 ∈ N := by
  have := Fintype.ofFinite ι
  obtain ⟨t, hts, hspan, hli⟩ :=
    exists_linearIndependent L ((fun v ↦ ρ ∘ v) '' (N : Set (ι → R)))
  rw [hN] at hspan
  let B : Basis t L (ι → L) := Basis.mk hli (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq,
    hspan])
  let e : ι ≃ t := (Pi.basisFun L ι).indexEquiv B
  have hv : ∀ i, ∃ v ∈ N, ρ ∘ v = (e i : ι → L) := fun i ↦ hts (e i).2
  choose v hvN hvρ using hv
  let A : Matrix ι ι R := fun i j ↦ v i j
  refine ⟨A.det, ?_, fun i ↦ ?_⟩
  · rw [RingHom.map_det]
    have hrows : LinearIndependent L (fun i ↦ (ρ.mapMatrix A) i) := by
      have : (fun i ↦ (ρ.mapMatrix A) i) = fun i ↦ ((e i : t) : ι → L) := by
        funext i
        rw [← hvρ i]
        rfl
      rw [this]
      exact hli.comp e e.injective
    exact (Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_row_iff_isUnit.mp hrows) |>.ne_zero
  · have hrow : A.det • (Pi.single i 1 : ι → R) = ∑ j, A.adjugate i j • v j := by
      funext k
      have := congrFun (congrFun (Matrix.adjugate_mul A) i) k
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
        mul_one, mul_zero]
      change _ = ∑ j, A.adjugate i j * A j k
      rw [this]
      by_cases hki : k = i
      · subst hki
        simp
      · simp [hki, Ne.symm hki]
    rw [hrow]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hvN j)

namespace MvPolynomial

section Extension

variable {σ R P : Type*} [CommRing R]

/-- Extending coefficients `R → R[P]` is, after commuting the variables, extending along
`C : R[X] → R[X][P]`. -/
theorem map_map_C_eq (I : Ideal (MvPolynomial σ R)) :
    I.map (map (C : R →+* MvPolynomial P R)) =
      (I.map (C : MvPolynomial σ R →+* MvPolynomial P (MvPolynomial σ R))).map
        ((commAlgEquiv R P σ).toRingEquiv : MvPolynomial P (MvPolynomial σ R) →+*
          MvPolynomial σ (MvPolynomial P R)) := by
  rw [Ideal.map_map]
  congr 1
  exact (RingHom.ext fun p ↦ commAlgEquiv_C p).symm

theorem mem_map_map_C_iff {I : Ideal (MvPolynomial σ R)}
    {p : MvPolynomial σ (MvPolynomial P R)} :
    p ∈ I.map (map (C : R →+* MvPolynomial P R)) ↔
      ∀ m, ((commAlgEquiv R P σ).symm p).coeff m ∈ I := by
  rw [map_map_C_eq, Ideal.map_comap_of_equiv, Ideal.mem_comap, MvPolynomial.mem_map_C_iff]
  rfl

theorem isPrime_map_map_C {S : Type*} [CommRing S] {I : Ideal (MvPolynomial σ S)} [I.IsPrime] :
    (I.map (map (C : S →+* MvPolynomial P S))).IsPrime := by
  rw [map_map_C_eq]
  have : (I.map (C : MvPolynomial σ S →+* MvPolynomial P (MvPolynomial σ S))).IsPrime := by
    rw [← Ideal.mk_ker (I := I), ← MvPolynomial.ker_map]
    exact RingHom.ker_isPrime _
  exact Ideal.map_isPrime_of_equiv _

theorem comap_map_C_map_map_C {I : Ideal (MvPolynomial σ R)} :
    (I.map (map (C : R →+* MvPolynomial P R))).comap (map C) = I := by
  ext p
  rw [Ideal.mem_comap, mem_map_map_C_iff]
  have : (commAlgEquiv R P σ).symm (map C p) = C p := by
    rw [AlgEquiv.symm_apply_eq, commAlgEquiv_C]
  simp only [this]
  classical
  constructor
  · intro h
    simpa using h 0
  · intro h m
    rw [coeff_C]
    split_ifs
    · exact h
    · exact I.zero_mem

theorem map_map_C_inf {I J : Ideal (MvPolynomial σ R)} :
    (I ⊓ J).map (map (C : R →+* MvPolynomial P R)) =
      I.map (map C) ⊓ J.map (map C) := by
  ext p
  simp only [Submodule.mem_inf, mem_map_map_C_iff]
  exact ⟨fun h ↦ ⟨fun m ↦ (h m).1, fun m ↦ (h m).2⟩, fun h m ↦ ⟨h.1 m, h.2 m⟩⟩

end Extension

section Generic

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι]
variable (R : Type*) [CommRing R] (b : σ → ι) {κ : Type*} (d : κ → ι → ℕ)

/-- The coefficient variables `u^{(l)}_m` (`l ∈ κ`, `m` a monomial of multidegree `d l`) of the
generic forms of multidegrees `d`. -/
abbrev GenericVar : Type _ := Σ l : κ, blockMonomials b (d l)

/-- The generic form `U_l = ∑_m u^{(l)}_m X^m` of multidegree `d l`, in `A[d][X]` with
`A[d] = R[u]`. -/
noncomputable def genericForm (l : κ) : MvPolynomial σ (MvPolynomial (GenericVar b d) R) :=
  ∑ m : blockMonomials b (d l), monomial (m : σ →₀ ℕ) (X ⟨l, m⟩)

/-- The ideal `I[d]` of `A[d][X]` generated by `I` and the generic forms `U_l`. -/
noncomputable def genericIdeal (I : Ideal (MvPolynomial σ R)) :
    Ideal (MvPolynomial σ (MvPolynomial (GenericVar b d) R)) :=
  I.map (map C) ⊔ Ideal.span (Set.range (genericForm R b d))

/-- The irrelevant ideal `𝔪_ε` of `ℙ^{n_1} × ⋯ × ℙ^{n_q}`, generated by the monomials of
multidegree `(1, …, 1)`. -/
noncomputable def irrelevantIdeal : Ideal (MvPolynomial σ R) :=
  Ideal.span ((fun c ↦ monomial c 1) '' (blockMonomials b 1 : Set (σ →₀ ℕ)))

/-- **The characteristic ideal** `𝔄_d(I)` of index `d` (LNM 1752, Ch. 5, Def. 2.1): the
saturation of `I[d]` by the irrelevant ideal. -/
noncomputable def charIdeal (I : Ideal (MvPolynomial σ R)) :
    Ideal (MvPolynomial σ (MvPolynomial (GenericVar b d) R)) :=
  ⨆ n : ℕ, (genericIdeal R b d I).colon
    (irrelevantIdeal (MvPolynomial (GenericVar b d) R) b ^ n : Set _)

/-- **The eliminant ideal** `𝔈_d(I) = 𝔄_d(I) ∩ A[d]` of index `d` (LNM 1752, Ch. 5,
Def. 2.1). -/
noncomputable def elimIdeal (I : Ideal (MvPolynomial σ R)) :
    Ideal (MvPolynomial (GenericVar b d) R) :=
  (charIdeal R b d I).comap C

variable {R b d}

theorem monomial_mem_irrelevantIdeal {S : Type*} [CommRing S] {c : σ →₀ ℕ}
    (hc : c ∈ blockMonomials b 1) : monomial c (1 : S) ∈ irrelevantIdeal S b :=
  Ideal.subset_span ⟨c, hc, rfl⟩

theorem irrelevantIdeal_fg (S : Type*) [CommRing S] : (irrelevantIdeal S b).FG := by
  classical
  exact ⟨(blockMonomials b 1).image fun c ↦ monomial c 1, by simp [irrelevantIdeal]⟩

theorem mem_charIdeal {I : Ideal (MvPolynomial σ R)} {f} :
    f ∈ charIdeal R b d I ↔ ∃ n, ∀ g ∈ irrelevantIdeal _ b ^ n, g * f ∈ genericIdeal R b d I := by
  rw [charIdeal, Submodule.mem_iSup_of_directed]
  · simp [Submodule.mem_colon, mul_comm]
  · refine Monotone.directed_le fun m n hmn ↦ Submodule.colon_mono le_rfl ?_
    exact Ideal.pow_le_pow_right hmn

theorem mem_elimIdeal {I : Ideal (MvPolynomial σ R)} {f} :
    f ∈ elimIdeal R b d I ↔
      ∃ n, ∀ g ∈ irrelevantIdeal _ b ^ n, g * C f ∈ genericIdeal R b d I := by
  rw [elimIdeal, Ideal.mem_comap, mem_charIdeal]

theorem isWeightedHomogeneous_genericForm (l : κ) :
    IsWeightedHomogeneous (multiWeight b) (genericForm R b d l) (d l) :=
  IsWeightedHomogeneous.sum _ _ _ fun m _ ↦
    isWeightedHomogeneous_monomial _ _ _ (mem_blockMonomials.mp m.2)

theorem isWeightedHomogeneous_genericIdeal {I : Ideal (MvPolynomial σ R)}
    (hI : I.IsWeightedHomogeneous (multiWeight b)) :
    (genericIdeal R b d I).IsWeightedHomogeneous (multiWeight b) := by
  refine (hI.map C).sup (isWeightedHomogeneous_span fun g hg ↦ ?_)
  obtain ⟨l, rfl⟩ := hg
  exact ⟨d l, isWeightedHomogeneous_genericForm l⟩

omit [Fintype σ] in
/-- A monomial of multidegree `(1, …, 1)`: one variable from each block. -/
theorem weight_sum_single_one {t : ι → σ} (ht : ∀ i, b (t i) = i) :
    Finsupp.weight (multiWeight b) (∑ i, Finsupp.single (t i) 1) = 1 := by
  classical
  simp only [map_sum, Finsupp.weight_single, one_smul, multiWeight, ht]
  exact Finset.univ_sum_single 1

variable (R b) in
/-- A monomial of multidegree `≥ (n, …, n)` lies in `𝔪_ε ^ n`. -/
theorem monomial_mem_irrelevantIdeal_pow_of_le (n : ℕ) {c : σ →₀ ℕ}
    (hc : ∀ i, n ≤ Finsupp.weight (multiWeight b) c i) :
    monomial c (1 : R) ∈ irrelevantIdeal R b ^ n := by
  classical
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    have hex : ∀ i, ∃ s, b s = i ∧ c s ≠ 0 := by
      intro i
      have h := hc i
      rw [weight_multiWeight_apply] at h
      have h0 : ∑ s with b s = i, c s ≠ 0 := by omega
      obtain ⟨s, hs, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
      exact ⟨s, (Finset.mem_filter.mp hs).2, hcs⟩
    choose t ht hct using hex
    set c' : σ →₀ ℕ := ∑ i, Finsupp.single (t i) 1 with hc'
    have hc'le : c' ≤ c := by
      intro s
      rw [hc', Finsupp.coe_finsetSum, Finset.sum_apply]
      rw [Finset.sum_eq_single (b s)]
      · rw [Finsupp.single_apply]
        split_ifs with h
        · rw [← h]
          exact Nat.one_le_iff_ne_zero.mpr (hct _)
        · exact Nat.zero_le _
      · intro i _ hi
        rw [Finsupp.single_apply]
        exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ ht i).symm hi
      · simp
    have hw' : Finsupp.weight (multiWeight b) c' = 1 := weight_sum_single_one ht
    have hsplit : c = c' + (c - c') := (add_tsub_cancel_of_le hc'le).symm
    have hw : ∀ i, n ≤ Finsupp.weight (multiWeight b) (c - c') i := by
      intro i
      have h := congrFun (congrArg (Finsupp.weight (multiWeight b)) hsplit) i
      rw [map_add, hw'] at h
      simp only [Pi.add_apply, Pi.one_apply] at h
      have := hc i
      omega
    rw [hsplit, ← mul_one (1 : R), ← monomial_mul_monomial, pow_succ']
    exact Ideal.mul_mem_mul (Ideal.subset_span ⟨c', mem_blockMonomials.mpr hw', rfl⟩) (ih hw)

variable (R b) in
/-- A monomial of multidegree `(n, …, n)` lies in `𝔪_ε ^ n`. -/
theorem monomial_mem_irrelevantIdeal_pow (n : ℕ) {c : σ →₀ ℕ}
    (hc : Finsupp.weight (multiWeight b) c = fun _ ↦ n) :
    monomial c (1 : R) ∈ irrelevantIdeal R b ^ n :=
  monomial_mem_irrelevantIdeal_pow_of_le R b n fun i ↦ (congrFun hc i).ge

variable (R b) in
/-- `𝔪_ε ^ n` is contained in the ideal generated by the monomials of multidegree
`(n, …, n)`. -/
theorem irrelevantIdeal_pow_le (n : ℕ) :
    irrelevantIdeal R b ^ n ≤ Ideal.span ((fun c ↦ monomial c (1 : R)) ''
      {c | Finsupp.weight (multiWeight b) c = fun _ ↦ n}) := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨0, by simp; rfl, rfl⟩
  | succ n ih =>
    rw [pow_succ, irrelevantIdeal]
    refine (Ideal.mul_mono_left ih).trans ?_
    rw [Ideal.span_mul_span]
    refine Ideal.span_mono ?_
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨a + c, ?_, by simp [monomial_mul_monomial]⟩
    simp only [Set.mem_ofPred_eq] at ha
    rw [Set.mem_ofPred_eq, map_add, ha, mem_blockMonomials.mp hc]
    rfl

/-- **The elimination theorem**, easy half (LNM 1752, Ch. 5, Thm 2.2, `2 ⟹ 1`): if the
specialization `ρ(I[d])` has a zero `z` with a nonzero coordinate in every block, then `ρ`
kills the eliminant ideal. -/
theorem elimIdeal_le_ker_of_eval_eq_zero {L : Type*} [CommRing L] [IsDomain L]
    {I : Ideal (MvPolynomial σ R)} (ρ : MvPolynomial (GenericVar b d) R →+* L) (z : σ → L)
    (hz : ∀ i, ∃ s, b s = i ∧ z s ≠ 0) (h : ∀ P ∈ genericIdeal R b d I, eval₂ ρ z P = 0) :
    elimIdeal R b d I ≤ RingHom.ker ρ := by
  intro f hf
  obtain ⟨n, hn⟩ := mem_elimIdeal.mp hf
  choose t ht hzt using hz
  have hmem : monomial (∑ i, Finsupp.single (t i) 1) 1 ∈
      irrelevantIdeal (MvPolynomial (GenericVar b d) R) b :=
    Ideal.subset_span ⟨_, mem_blockMonomials.mpr (weight_sum_single_one ht), rfl⟩
  have h0 := h _ (hn _ (Ideal.pow_mem_pow hmem n))
  rw [eval₂_mul, eval₂_pow, eval₂_C, monomial_sum_one] at h0
  have hprod : eval₂ ρ z (∏ i, monomial (Finsupp.single (t i) 1) 1) ≠ 0 := by
    rw [eval₂_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by simpa using hzt i
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero n hprod)

/-- **The elimination theorem** (LNM 1752, Ch. 5, Thm 2.2, `1 ⟹ 2`): if `ρ` into an
algebraically closed field kills the eliminant ideal of a multihomogeneous ideal `I`, then
`ρ(I[d])` has a zero with a nonzero coordinate in every block. The proof: otherwise the
Nullstellensatz puts a power of the irrelevant ideal into `ρ(I[d]) L[X]`, and the determinant
trick, in the multidegree of that power, gives an element of `𝔈_d(I)` not killed by `ρ`. -/
theorem exists_eval_eq_zero_of_elimIdeal_le_ker {L : Type*} [Field L] [IsAlgClosed L]
    {I : Ideal (MvPolynomial σ R)} (hI : I.IsWeightedHomogeneous (multiWeight b))
    (ρ : MvPolynomial (GenericVar b d) R →+* L) (h : elimIdeal R b d I ≤ RingHom.ker ρ) :
    ∃ z : σ → L, (∀ i, ∃ s, b s = i ∧ z s ≠ 0) ∧
      ∀ P ∈ genericIdeal R b d I, eval₂ ρ z P = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  set A := MvPolynomial (GenericVar b d) R
  set J : Ideal (MvPolynomial σ L) := (genericIdeal R b d I).map (MvPolynomial.map ρ) with hJ
  -- The Nullstellensatz: the irrelevant ideal is in the radical of `J`.
  have hrad : irrelevantIdeal L b ≤ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := L), irrelevantIdeal, Ideal.span_le]
    rintro _ ⟨c, hc, rfl⟩
    rw [SetLike.mem_coe, mem_vanishingIdeal_iff]
    intro x hx
    by_contra hne
    obtain ⟨P, hP, hPz⟩ := hcon x fun i ↦ by
      have h1 := congrFun (mem_blockMonomials.mp hc) i
      rw [weight_multiWeight_apply] at h1
      obtain ⟨s, hs, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
      refine ⟨s, (Finset.mem_filter.mp hs).2, fun hxs ↦ hne ?_⟩
      rw [aeval_monomial, map_one, one_mul]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hcs) (by simp [hxs, hcs])
    have := hx _ (Ideal.mem_map_of_mem (MvPolynomial.map ρ) hP)
    rw [aeval_def, eval₂_map, Algebra.algebraMap_self, RingHom.id_comp] at this
    exact hPz this
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad
    (⟨(blockMonomials b 1).image fun c ↦ monomial c 1, by simp [irrelevantIdeal]⟩)
  -- The multidegree `k = (n, …, n)` and the monomials of that multidegree.
  set k : ι → ℕ := fun _ ↦ n with hk
  set T := blockMonomials b k
  have hmonJ : ∀ c ∈ T, (monomial c 1 : MvPolynomial σ L) ∈ J := fun c hc ↦
    hn (monomial_mem_irrelevantIdeal_pow L b n (mem_blockMonomials.mp hc))
  -- Coefficient vectors.
  let cv : MvPolynomial σ A →ₗ[A] (T → A) := LinearMap.pi fun c ↦ lcoeff A (c : σ →₀ ℕ)
  let cvL : MvPolynomial σ L →ₗ[L] (T → L) := LinearMap.pi fun c ↦ lcoeff L (c : σ →₀ ℕ)
  let H : Submodule A (MvPolynomial σ A) :=
    (genericIdeal R b d I).restrictScalars A ⊓ weightedHomogeneousSubmodule A (multiWeight b) k
  have hspan : Submodule.span L ((fun v ↦ ρ ∘ v) '' (H.map cv : Set (T → A))) = ⊤ := by
    rw [eq_top_iff]
    rintro v -
    rw [pi_eq_sum_univ v]
    refine Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ ?_
    have hc : cvL (monomial c 1) = fun c' ↦ if c = c' then 1 else 0 := by
      funext c'
      change (monomial (c : σ →₀ ℕ) (1 : L)).coeff (c' : σ →₀ ℕ) = _
      rw [coeff_monomial]
      by_cases hcc : c = c'
      · simp [hcc]
      · simp [hcc, Subtype.coe_injective.ne hcc]
    rw [← hc]
    have hcomp := weightedHomogeneousComponent_mem_span_homogImage ρ _
      (isWeightedHomogeneous_genericIdeal hI) (hmonJ c c.2) k
    have hmh := isWeightedHomogeneous_monomial (multiWeight b) (c : σ →₀ ℕ) (1 : L)
      (mem_blockMonomials.mp c.2)
    rw [hmh.weightedHomogeneousComponent_same] at hcomp
    have := Submodule.mem_map_of_mem (f := cvL) hcomp
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨Q, ⟨hQ, hQk⟩, rfl⟩, rfl⟩
    refine ⟨cv Q, ⟨Q, ⟨hQ, hQk⟩, rfl⟩, ?_⟩
    funext c'
    simp [cv, cvL, coeff_map]
  obtain ⟨Δ, hΔ, hΔN⟩ := Submodule.exists_smul_single_mem_of_span_eq_top ρ _ hspan
  -- `Δ` times every monomial of multidegree `k` is in `I[d]`, so `Δ ∈ 𝔈_d(I)`.
  have hΔmon : ∀ c ∈ T, monomial c Δ ∈ genericIdeal R b d I := by
    intro c hc
    obtain ⟨Q, ⟨hQ, hQk⟩, hQc⟩ := hΔN ⟨c, hc⟩
    have hQhom : IsWeightedHomogeneous (multiWeight b) Q k := hQk
    have hQ' : Q ∈ genericIdeal R b d I := hQ
    have hQeq : Q = monomial c Δ := by
      refine MvPolynomial.ext _ _ fun c' ↦ ?_
      rw [coeff_monomial]
      by_cases hc' : Finsupp.weight (multiWeight b) c' = k
      · have := congrFun hQc ⟨c', mem_blockMonomials.mpr hc'⟩
        simp only [cv, LinearMap.pi_apply, lcoeff_apply, Pi.smul_apply, smul_eq_mul] at this
        rw [this]
        by_cases hcc : c = c'
        · subst hcc
          simp
        · simp [Subtype.ext_iff, hcc, Ne.symm hcc]
      · rw [hQhom.coeff_eq_zero c' hc']
        exact (ite_eq_right_iff.mpr fun (h : c = c') ↦
          absurd (h ▸ mem_blockMonomials.mp hc) hc').symm
    rwa [← hQeq]
  refine hΔ (h (mem_elimIdeal.mpr ⟨n, fun g hg ↦ ?_⟩))
  have hle := irrelevantIdeal_pow_le A b n hg
  refine (Ideal.span_le (I := (genericIdeal R b d I).colon {C Δ})).mpr ?_ hle |>
    Submodule.mem_colon_singleton.mp
  rintro _ ⟨c, hc, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm, C_mul_monomial,
    mul_one]
  exact hΔmon c (mem_blockMonomials.mpr hc)

/-- **The elimination theorem** (LNM 1752, Ch. 5, Thm 2.2) over an algebraically closed field:
`ρ` kills `𝔈_d(I)` if and only if `ρ(I[d])` has a zero with a nonzero coordinate in every
block. -/
theorem elimIdeal_le_ker_iff {L : Type*} [Field L] [IsAlgClosed L]
    {I : Ideal (MvPolynomial σ R)} (hI : I.IsWeightedHomogeneous (multiWeight b))
    (ρ : MvPolynomial (GenericVar b d) R →+* L) :
    elimIdeal R b d I ≤ RingHom.ker ρ ↔ ∃ z : σ → L, (∀ i, ∃ s, b s = i ∧ z s ≠ 0) ∧
      ∀ P ∈ genericIdeal R b d I, eval₂ ρ z P = 0 :=
  ⟨exists_eval_eq_zero_of_elimIdeal_le_ker hI ρ,
    fun ⟨z, hz, h⟩ ↦ elimIdeal_le_ker_of_eval_eq_zero ρ z hz h⟩

end Generic

section Subst

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι]
variable {R : Type*} [CommRing R] {b : σ → ι} {κ : Type*} {d : κ → ι → ℕ}

variable (R b d) in
/-- The variables `s^{(l)}_{m, m'}` of Rémond's substitution. -/
abbrev PairVar : Type _ := Σ l : κ, blockMonomials b (d l) × blockMonomials b (d l)

variable (R b d) in
/-- Rémond's substitution on the coefficients: `u^{(l)}_m ↦ ∑_{m'} (s_{m,m'} - s_{m',m}) X^{m'}`,
the general form of multidegree `d l` vanishing at `X` (LNM 1752, Ch. 5, before Lemma 2.3). -/
noncomputable def substCoeff :
    MvPolynomial (GenericVar b d) R →+* MvPolynomial σ (MvPolynomial (PairVar b d) R) :=
  eval₂Hom (C.comp C) fun v ↦ ∑ m' : blockMonomials b (d v.1),
    monomial (m' : σ →₀ ℕ) (X ⟨v.1, v.2, m'⟩ - X ⟨v.1, m', v.2⟩)

variable (R b d) in
/-- Rémond's substitution `δ : B[d] → 𝔖B[d]`, the identity on `X`. -/
noncomputable def subst :
    MvPolynomial σ (MvPolynomial (GenericVar b d) R) →+*
      MvPolynomial σ (MvPolynomial (PairVar b d) R) :=
  eval₂Hom (substCoeff R b d) X

theorem subst_map_C (p : MvPolynomial σ R) :
    subst R b d (map C p) = map C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [subst, substCoeff]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p s hp =>
    rw [map_mul (map C) p (X s), map_X, map_mul, hp, subst, eval₂Hom_X', map_mul, map_X]

theorem subst_genericForm (l : κ) : subst R b d (genericForm R b d l) = 0 := by
  simp only [subst, genericForm, map_sum, coe_eval₂Hom, eval₂_monomial, substCoeff,
    eval₂Hom_X', Finsupp.prod_pow]
  have : ∀ m : blockMonomials b (d l), (∏ s, (X s : MvPolynomial σ
      (MvPolynomial (PairVar b d) R)) ^ (m : σ →₀ ℕ) s) = monomial (m : σ →₀ ℕ) 1 := by
    intro m
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_pow]
  simp only [this, Finset.sum_mul, monomial_mul_monomial, mul_one]
  simp only [map_sub, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ ↦ Finset.univ) (by simp)]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [add_comm]

theorem subst_monomial_one (c : σ →₀ ℕ) :
    subst R b d (monomial c 1) = monomial c 1 := by
  have : (monomial c 1 : MvPolynomial σ (MvPolynomial (GenericVar b d) R)) =
      map C (monomial c 1) := by
    rw [map_monomial, C_1]
  rw [this, subst_map_C, map_monomial, C_1]

theorem map_subst_genericIdeal_le (I : Ideal (MvPolynomial σ R)) :
    (genericIdeal R b d I).map (subst R b d) ≤ I.map (map C) := by
  rw [genericIdeal, Ideal.map_sup, sup_le_iff]
  constructor
  · rw [Ideal.map_map, show (subst R b d).comp (map C) = map C from RingHom.ext subst_map_C]
  · rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, subst_genericForm]
    exact Ideal.zero_mem _

omit [Fintype σ] in
/-- A monomial of multidegree `(1, …, 1)` is a product of one variable from each block. -/
theorem exists_eq_sum_single_of_weight_eq_one [Finite σ] {c : σ →₀ ℕ}
    (hc : Finsupp.weight (multiWeight b) c = 1) :
    ∃ t : ι → σ, (∀ i, b (t i) = i) ∧ c = ∑ i, Finsupp.single (t i) 1 := by
  classical
  have := Fintype.ofFinite σ
  have hblock : ∀ i, ∃ s, b s = i ∧ c s = 1 ∧ ∀ s', b s' = i → s' ≠ s → c s' = 0 := by
    intro i
    have h := congrFun hc i
    rw [weight_multiWeight_apply, Pi.one_apply] at h
    obtain ⟨s, hs, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
    have hs' := (Finset.mem_filter.mp hs).2
    have hle : ∀ s' ∈ ({t | b t = i} : Finset σ), c s' ≤ 1 := fun s' hs' ↦
      h ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hs'
    refine ⟨s, hs', le_antisymm (hle s hs) (Nat.one_le_iff_ne_zero.mpr hcs), fun s' hbs' hne ↦ ?_⟩
    have h2 : c s + c s' ≤ ∑ t with b t = i, c t := by
      rw [← Finset.sum_pair (f := c) (Ne.symm hne)]
      exact Finset.sum_le_sum_of_subset (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [hs', hbs'])
    omega
  choose t ht hct hzero using hblock
  refine ⟨t, ht, ?_⟩
  ext s
  rw [Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single (b s)]
  · rw [Finsupp.single_apply]
    split_ifs with h
    · rw [← h, hct]
    · exact hzero _ s rfl (Ne.symm h)
  · intro i _ hi
    rw [Finsupp.single_apply]
    exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ ht i).symm hi
  · simp

omit [Fintype σ] [DecidableEq ι] in
theorem monomial_sum_single_eq_prod {S : Type*} [CommSemiring S] (t : ι → σ) (e : ι → ℕ) :
    (monomial (∑ i, Finsupp.single (t i) (e i)) 1 : MvPolynomial σ S) = ∏ i, X (t i) ^ e i := by
  rw [monomial_sum_one]
  exact Finset.prod_congr rfl fun i _ ↦ (X_pow_eq_monomial).symm

/-- The key step of Lemma 2.3 (`2 ⟹ 1`): after inverting `x = ∏_i X_{t_i}`, Rémond's
substitution followed by `s^{(l)}_{m,m'} ↦ [m' = m₀] u_m / X^{m₀}` is the identity modulo
`I[d]`, so `x` is in the radical of `I[d] : f`. -/
private theorem prod_X_mem_radical_colon {I : Ideal (MvPolynomial σ R)}
    {f : MvPolynomial σ (MvPolynomial (GenericVar b d) R)} {n : ℕ}
    (hn : ∀ g ∈ irrelevantIdeal (MvPolynomial (PairVar b d) R) b ^ n,
      g * subst R b d f ∈ I.map (map C))
    {t : ι → σ} (ht : ∀ i, b (t i) = i) :
    (∏ i, X (t i) : MvPolynomial σ (MvPolynomial (GenericVar b d) R)) ∈
      ((genericIdeal R b d I).colon {f}).radical := by
  classical
  set x : MvPolynomial σ (MvPolynomial (GenericVar b d) R) := ∏ i, X (t i) with hx
  let Loc := Localization.Away x
  let φ := algebraMap (MvPolynomial σ (MvPolynomial (GenericVar b d) R)) Loc
  have hunit : ∀ i, IsUnit (φ (X (t i))) := by
    intro i
    have h : φ (X (t i) * ∏ j ∈ Finset.univ.erase i, X (t j)) = φ x :=
      congrArg φ (Finset.mul_prod_erase _ (fun j ↦ X (t j)) (Finset.mem_univ i))
    have hxu : IsUnit (φ (X (t i) * ∏ j ∈ Finset.univ.erase i, X (t j))) := by
      rw [h]
      exact IsLocalization.Away.algebraMap_isUnit x
    rw [map_mul] at hxu
    exact isUnit_of_mul_isUnit_left hxu
  let m₀ : κ → σ →₀ ℕ := fun l ↦ ∑ i, Finsupp.single (t i) (d l i)
  have hm₀ : ∀ l, m₀ l ∈ blockMonomials b (d l) := by
    intro l
    rw [mem_blockMonomials]
    change Finsupp.weight (multiWeight b) (∑ i, Finsupp.single (t i) (d l i)) = d l
    simp only [map_sum, Finsupp.weight_single, multiWeight, ht]
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hm₀unit : ∀ l, IsUnit (φ (monomial (m₀ l) 1)) := by
    intro l
    rw [monomial_sum_single_eq_prod, map_prod]
    exact IsUnit.prod_univ_iff.mpr fun i ↦ by rw [map_pow]; exact (hunit i).pow _
  let inv : κ → Loc := fun l ↦ ↑(hm₀unit l).unit⁻¹
  have hinv : ∀ l, inv l * φ (monomial (m₀ l) 1) = 1 := fun l ↦ (hm₀unit l).val_inv_mul
  let τ : MvPolynomial (PairVar b d) R →+* Loc := eval₂Hom (φ.comp (C.comp C)) fun v ↦
    if (v.2.2 : σ →₀ ℕ) = m₀ v.1 then φ (C (X ⟨v.1, v.2.1⟩)) * inv v.1 else 0
  let σt : MvPolynomial σ (MvPolynomial (PairVar b d) R) →+* Loc := eval₂Hom τ fun s ↦ φ (X s)
  let 𝔟 : Ideal Loc := (genericIdeal R b d I).map φ
  have hσX : ∀ s, σt (X s) = φ (X s) := fun s ↦ eval₂Hom_X' _ _ _
  have hσmon : ∀ c : σ →₀ ℕ, σt (monomial c 1) = φ (monomial c 1) := by
    intro c
    rw [monomial_eq, C_1, one_mul, monomial_eq, C_1, one_mul, Finsupp.prod, Finsupp.prod, map_prod,
      map_prod]
    exact Finset.prod_congr rfl fun s _ ↦ by rw [map_pow, map_pow, hσX]
  have hσC : ∀ p : MvPolynomial σ R, σt (map C p) = φ (map C p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [σt, τ, φ]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p s hp => simp only [map_mul, hp, map_X, hσX]
  have hU : ∀ l, φ (genericForm R b d l) ∈ 𝔟 := fun l ↦
    Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.subset_span ⟨l, rfl⟩))
  -- On the generic coefficients the composite is the identity modulo `U_l`.
  have hcoeff : ∀ v : GenericVar b d, σt (substCoeff R b d (X v)) =
      φ (C (X v)) - if (v.2 : σ →₀ ℕ) = m₀ v.1 then inv v.1 * φ (genericForm R b d v.1)
        else 0 := by
    rintro ⟨l, m⟩
    simp only [substCoeff, eval₂Hom_X', map_sum]
    have hmon : ∀ (m' : blockMonomials b (d l)) (a : MvPolynomial (PairVar b d) R),
        σt (monomial (m' : σ →₀ ℕ) a) = τ a * φ (monomial (m' : σ →₀ ℕ) 1) := by
      intro m' a
      rw [← mul_one a, ← C_mul_monomial, map_mul, hσmon, mul_one]
      simp [σt]
    simp only [hmon, map_sub, Finset.sum_sub_distrib]
    simp only [τ, eval₂Hom_X']
    congr 1
    · rw [Finset.sum_eq_single ⟨m₀ l, hm₀ l⟩]
      · simp only [↓reduceIte]
        rw [mul_assoc, hinv, mul_one]
      · intro m' _ hm'
        simp only [show ¬((m' : σ →₀ ℕ) = m₀ l) from fun h ↦ hm' (Subtype.ext h), ↓reduceIte,
          zero_mul]
      · simp
    · split_ifs with hm
      · simp only [genericForm, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m' _ ↦ ?_
        rw [← mul_one (X _), ← C_mul_monomial, map_mul, C_1, mul_one, map_mul]
        ring
      · simp
  have key : ∀ g, σt (subst R b d g) - φ g ∈ 𝔟 := by
    intro g
    rw [← Ideal.Quotient.eq]
    change ((Ideal.Quotient.mk 𝔟).comp (σt.comp (subst R b d))) g =
      ((Ideal.Quotient.mk 𝔟).comp φ) g
    congr 1
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun s ↦ ?_
    · change ((Ideal.Quotient.mk 𝔟).comp ((σt.comp (subst R b d)).comp C)) a =
        ((Ideal.Quotient.mk 𝔟).comp (φ.comp C)) a
      congr 1
      refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun v ↦ ?_
      · simp [subst, substCoeff, σt, τ, φ]
      · simp only [RingHom.comp_apply, subst, eval₂Hom_C]
        rw [Ideal.Quotient.eq, hcoeff]
        split_ifs
        · rw [sub_sub_cancel_left]
          exact 𝔟.neg_mem (𝔟.mul_mem_left _ (hU _))
        · simp
    · simp [subst, hσX]
  have hxs : (∏ i, X (t i) : MvPolynomial σ (MvPolynomial (PairVar b d) R)) ^ n ∈
      irrelevantIdeal (MvPolynomial (PairVar b d) R) b ^ n :=
    by
    have hmem := monomial_mem_irrelevantIdeal (S := MvPolynomial (PairVar b d) R)
      (mem_blockMonomials.mpr (weight_sum_single_one ht))
    rw [monomial_sum_single_eq_prod t fun _ ↦ 1] at hmem
    simp only [pow_one] at hmem
    exact Ideal.pow_mem_pow hmem n
  have h2 : σt ((∏ i, X (t i)) ^ n * subst R b d f) ∈ 𝔟 := by
    have hle : (I.map (map C)).map σt ≤ 𝔟 := by
      rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro p hp
      rw [Ideal.mem_comap, Ideal.mem_comap, hσC]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hp))
    exact hle (Ideal.mem_map_of_mem _ (hn _ hxs))
  rw [map_mul, map_pow, map_prod] at h2
  simp only [hσX] at h2
  have h3 : φ (x ^ n * f) ∈ 𝔟 := by
    have hx' : φ x = ∏ i, φ (X (t i)) := map_prod _ _ _
    have : φ (x ^ n * f) = (∏ i, φ (X (t i))) ^ n * σt (subst R b d f) -
        φ x ^ n * (σt (subst R b d f) - φ f) := by
      rw [map_mul, map_pow, hx']
      ring
    rw [this]
    exact 𝔟.sub_mem h2 (𝔟.mul_mem_left _ (key f))
  obtain ⟨m, ⟨k, rfl⟩, hmI⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers x) Loc _ _).mp h3
  refine ⟨k + n, ?_⟩
  rw [Submodule.mem_colon_singleton, smul_eq_mul, pow_add, mul_assoc]
  exact hmI

/-- **Rémond's Lemma 2.3** (LNM 1752, Ch. 5): `f ∈ 𝔄_d(I)` if and only if `δ(f)` is in the
saturation of `I 𝔖B[d]` by the irrelevant ideal. -/
theorem mem_charIdeal_iff_subst {I : Ideal (MvPolynomial σ R)}
    {f : MvPolynomial σ (MvPolynomial (GenericVar b d) R)} :
    f ∈ charIdeal R b d I ↔ ∃ n, ∀ g ∈ irrelevantIdeal (MvPolynomial (PairVar b d) R) b ^ n,
      g * subst R b d f ∈ I.map (map C) := by
  constructor
  · rintro hf
    obtain ⟨n, hn⟩ := mem_charIdeal.mp hf
    refine ⟨n, fun g hg ↦ ?_⟩
    have hle := irrelevantIdeal_pow_le (MvPolynomial (PairVar b d) R) b n hg
    refine (Ideal.span_le (I := (I.map (map C)).colon {subst R b d f})).mpr ?_ hle |>
      Submodule.mem_colon_singleton.mp
    rintro _ ⟨c, hc, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, ← subst_monomial_one,
      ← map_mul]
    exact map_subst_genericIdeal_le I (Ideal.mem_map_of_mem _
      (hn _ (monomial_mem_irrelevantIdeal_pow _ b n hc)))
  · rintro ⟨n, hn⟩
    have hrad : irrelevantIdeal (MvPolynomial (GenericVar b d) R) b ≤
        ((genericIdeal R b d I).colon {f}).radical := by
      rw [irrelevantIdeal, Ideal.span_le]
      rintro _ ⟨c, hc, rfl⟩
      obtain ⟨t, ht, rfl⟩ := exists_eq_sum_single_of_weight_eq_one (mem_blockMonomials.mp hc)
      dsimp only
      rw [SetLike.mem_coe, monomial_sum_single_eq_prod t fun _ ↦ 1]
      simp only [pow_one]
      exact prod_X_mem_radical_colon hn ht
    obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (irrelevantIdeal_fg _)
    exact mem_charIdeal.mpr ⟨N, fun g hg ↦ by
      simpa [Submodule.mem_colon_singleton] using hN hg⟩

/-- **Rémond's Lemma 2.4 (2)** (LNM 1752, Ch. 5): for a prime `𝔭` not containing the irrelevant
ideal, `𝔄_d(𝔭)` is the prime `δ⁻¹(𝔭 𝔖B[d])`. -/
theorem charIdeal_eq_comap_subst {I : Ideal (MvPolynomial σ R)} [I.IsPrime]
    (hI : ¬irrelevantIdeal R b ≤ I) :
    charIdeal R b d I = (I.map (map C)).comap (subst R b d) := by
  have hP : (I.map (map (C : R →+* MvPolynomial (PairVar b d) R))).IsPrime := isPrime_map_map_C
  have hirr : ¬irrelevantIdeal (MvPolynomial (PairVar b d) R) b ≤ I.map (map C) := by
    intro h
    refine hI (Ideal.span_le.mpr ?_)
    rintro _ ⟨c, hc, rfl⟩
    have := h (monomial_mem_irrelevantIdeal hc)
    rw [← comap_map_C_map_map_C (P := PairVar b d) (I := I)]
    dsimp only
    rw [SetLike.mem_coe, Ideal.mem_comap, map_monomial, C_1]
    exact this
  ext f
  rw [mem_charIdeal_iff_subst, Ideal.mem_comap]
  constructor
  · rintro ⟨n, hn⟩
    have : ¬irrelevantIdeal (MvPolynomial (PairVar b d) R) b ^ n ≤ I.map (map C) :=
      fun h ↦ hirr (hP.le_of_pow_le h)
    obtain ⟨g, hg, hgI⟩ := Set.not_subset.mp this
    exact (hP.mem_or_mem (hn g hg)).resolve_left hgI
  · exact fun h ↦ ⟨0, fun g _ ↦ Ideal.mul_mem_left _ g h⟩

/-- **Rémond's Lemma 2.4 (2)**: `𝔄_d(𝔭)` is prime. -/
theorem isPrime_charIdeal {I : Ideal (MvPolynomial σ R)} [I.IsPrime]
    (hI : ¬irrelevantIdeal R b ≤ I) : (charIdeal R b d I).IsPrime := by
  have : (I.map (map (C : R →+* MvPolynomial (PairVar b d) R))).IsPrime := isPrime_map_map_C
  rw [charIdeal_eq_comap_subst hI]
  exact Ideal.comap_isPrime _ _

/-- **Rémond's Lemma 2.4 (2)**: `𝔈_d(𝔭)` is prime. -/
theorem isPrime_elimIdeal {I : Ideal (MvPolynomial σ R)} [I.IsPrime]
    (hI : ¬irrelevantIdeal R b ≤ I) : (elimIdeal R b d I).IsPrime := by
  have := isPrime_charIdeal (d := d) hI
  exact Ideal.comap_isPrime _ _

/-- **Rémond's Lemma 2.4 (2)**: `𝔄_d(𝔭) ∩ B = 𝔭`. -/
theorem comap_map_C_charIdeal {I : Ideal (MvPolynomial σ R)} [I.IsPrime]
    (hI : ¬irrelevantIdeal R b ≤ I) : (charIdeal R b d I).comap (map C) = I := by
  rw [charIdeal_eq_comap_subst hI, Ideal.comap_comap,
    show (subst R b d).comp (map C) = map C from RingHom.ext subst_map_C,
    comap_map_C_map_map_C]

/-- **Rémond's Lemma 2.4 (3)**: characteristic ideals commute with intersections. -/
theorem charIdeal_inf (I J : Ideal (MvPolynomial σ R)) :
    charIdeal R b d (I ⊓ J) = charIdeal R b d I ⊓ charIdeal R b d J := by
  ext f
  simp only [Submodule.mem_inf, mem_charIdeal_iff_subst, map_map_C_inf, Submodule.mem_inf]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨⟨n, fun g hg ↦ (hn g hg).1⟩, ⟨n, fun g hg ↦ (hn g hg).2⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    refine ⟨max m n, fun g hg ↦ ⟨hm g ?_, hn g ?_⟩⟩
    · exact Ideal.pow_le_pow_right (le_max_left m n) hg
    · exact Ideal.pow_le_pow_right (le_max_right m n) hg

/-- **Rémond's Lemma 2.4 (3)**: eliminant ideals commute with intersections. -/
theorem elimIdeal_inf (I J : Ideal (MvPolynomial σ R)) :
    elimIdeal R b d (I ⊓ J) = elimIdeal R b d I ⊓ elimIdeal R b d J := by
  rw [elimIdeal, charIdeal_inf, Ideal.comap_inf]
  rfl

end Subst

end MvPolynomial

end

end IntervalSource42

-- Upstream file STForMathlib/RingTheory/MvPolynomial/Saturation.lean
section IntervalSource43
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.




/-!
# Saturation by the irrelevant ideal

The saturation `J : 𝔪^∞ = ⋃_n (J : 𝔪^n)` of an ideal `J` of `R[X]` by the irrelevant ideal `𝔪` of
`ℙ^{n_1} × ⋯ × ℙ^{n_q}`. The characteristic ideal `𝔄_d(I)` of `MvPolynomial.charIdeal` is the
saturation of `I[d]`.

For a multihomogeneous `J` over a Noetherian ring, `J : 𝔪^∞` and `J` agree in all multidegrees
`d ≥ d₀` (`MvPolynomial.exists_forall_le_mem_of_mem_saturation`): the saturation is `J : 𝔪^k` for
one `k`, it is generated by finitely many homogeneous elements, and a homogeneous polynomial of
multidegree `≥ (k, …, k)` lies in `𝔪^k`. Over a field, `J` and `J : 𝔪^∞` therefore have the same
Hilbert polynomial (`MvPolynomial.hilbertPoly_saturation`). This is the step "`N` is killed by
a power of `𝔪`, so `H_{L[X]/(𝔭'', U_1)} = H_{L[X]/𝔮}`" of the proof of Rémond's Lemma 2.12
(G. Rémond, *Élimination multihomogène*, Chapter 5 of Nesterenko–Philippon (eds.), *Introduction
to algebraic independence theory*, LNM 1752 (2001)).

## Main statements

* `MvPolynomial.saturation`: `J : 𝔪^∞`.
* `MvPolynomial.mem_irrelevantIdeal_pow`: a homogeneous polynomial of multidegree `≥ (k, …, k)`
  lies in `𝔪^k`.
* `MvPolynomial.isWeightedHomogeneous_saturation`: the saturation of a multihomogeneous ideal is
  multihomogeneous.
* `MvPolynomial.exists_forall_le_mem_of_mem_saturation`: `J : 𝔪^∞` and `J` agree in large
  multidegrees.
* `MvPolynomial.hilbertPoly_saturation`: `H_{J : 𝔪^∞} = H_J`.
* `MvPolynomial.map_saturation`: saturation commutes with localization of the coefficients.
-/



open Finset Module

namespace MvPolynomial

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι}

section Ring

variable {R : Type*} [CommRing R]

variable (b) in
/-- The saturation `J : 𝔪^∞` of an ideal by the irrelevant ideal. -/
noncomputable def saturation (J : Ideal (MvPolynomial σ R)) : Ideal (MvPolynomial σ R) :=
  ⨆ n : ℕ, J.colon (irrelevantIdeal R b ^ n : Set _)

theorem charIdeal_eq_saturation {κ : Type*} (d : κ → ι → ℕ) (I : Ideal (MvPolynomial σ R)) :
    charIdeal R b d I = saturation b (genericIdeal R b d I) :=
  rfl

theorem mem_saturation {J : Ideal (MvPolynomial σ R)} {f : MvPolynomial σ R} :
    f ∈ saturation b J ↔ ∃ n, ∀ g ∈ irrelevantIdeal R b ^ n, g * f ∈ J := by
  rw [saturation, Submodule.mem_iSup_of_directed]
  · simp [Submodule.mem_colon, mul_comm]
  · refine Monotone.directed_le fun m n hmn ↦ Submodule.colon_mono le_rfl ?_
    exact Ideal.pow_le_pow_right hmn

theorem colon_le_saturation (J : Ideal (MvPolynomial σ R)) (n : ℕ) :
    J.colon (irrelevantIdeal R b ^ n : Set _) ≤ saturation b J :=
  le_iSup (fun n : ℕ ↦ J.colon (irrelevantIdeal R b ^ n : Set _)) n

theorem le_saturation (J : Ideal (MvPolynomial σ R)) : J ≤ saturation b J :=
  fun _ hf ↦ mem_saturation.mpr ⟨0, fun g _ ↦ J.mul_mem_left g hf⟩

/-- A homogeneous polynomial of multidegree `≥ (k, …, k)` lies in `𝔪^k`. -/
theorem mem_irrelevantIdeal_pow {k : ℕ} {e : ι → ℕ} (he : ∀ i, k ≤ e i)
    {p : MvPolynomial σ R} (hp : IsWeightedHomogeneous (multiWeight b) p e) :
    p ∈ irrelevantIdeal R b ^ k := by
  rw [p.as_sum]
  refine Ideal.sum_mem _ fun c hc ↦ ?_
  rw [← mul_one (p.coeff c), ← smul_eq_mul, ← smul_monomial, smul_eq_C_mul]
  refine Ideal.mul_mem_left _ _ (monomial_mem_irrelevantIdeal_pow_of_le R b k fun i ↦ ?_)
  rw [hp (mem_support_iff.mp hc)]
  exact he i

/-- `f ∈ J : 𝔪^k` if and only if `X^c f ∈ J` for every monomial `X^c` of multidegree
`(k, …, k)`. -/
theorem mem_colon_irrelevantIdeal_pow_iff {J : Ideal (MvPolynomial σ R)} {k : ℕ}
    {f : MvPolynomial σ R} :
    f ∈ J.colon (irrelevantIdeal R b ^ k : Set _) ↔
      ∀ c, Finsupp.weight (multiWeight b) c = (fun _ ↦ k) → monomial c 1 * f ∈ J := by
  rw [Submodule.mem_colon]
  refine ⟨fun h c hc ↦ ?_, fun h g hg ↦ ?_⟩
  · rw [mul_comm, ← smul_eq_mul]
    exact h _ (monomial_mem_irrelevantIdeal_pow R b k hc)
  · have hle : Ideal.span ((fun c ↦ monomial c (1 : R)) ''
        {c | Finsupp.weight (multiWeight b) c = fun _ ↦ k}) ≤ J.colon {f} := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨c, hc, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul]
      exact h c hc
    have := hle (irrelevantIdeal_pow_le R b k hg)
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at this
    rwa [smul_eq_mul]

/-- The colon ideal `J : 𝔪^k` of a multihomogeneous ideal is multihomogeneous. -/
theorem isWeightedHomogeneous_colon_irrelevantIdeal_pow {J : Ideal (MvPolynomial σ R)}
    (hJ : J.IsWeightedHomogeneous (multiWeight b)) (k : ℕ) :
    (J.colon (irrelevantIdeal R b ^ k : Set _)).IsWeightedHomogeneous (multiWeight b) := by
  intro f hf d
  rw [mem_colon_irrelevantIdeal_pow_iff] at hf ⊢
  intro c hc
  have h := hJ (hf c hc) (d + Finsupp.weight (multiWeight b) c)
  rwa [mul_comm, (isWeightedHomogeneous_monomial (multiWeight b) c (1 : R)
    rfl).weightedHomogeneousComponent_add_mul, mul_comm] at h

variable [IsNoetherianRing R]

/-- Over a Noetherian ring, the saturation is `J : 𝔪^k` for some `k`. -/
theorem exists_saturation_eq_colon (J : Ideal (MvPolynomial σ R)) :
    ∃ k : ℕ, saturation b J = J.colon (irrelevantIdeal R b ^ k : Set _) := by
  have hmono : Monotone fun n : ℕ ↦
      J.colon ((irrelevantIdeal R b ^ n : Ideal (MvPolynomial σ R)) : Set (MvPolynomial σ R)) :=
    fun m n hmn ↦ Submodule.colon_mono le_rfl (Ideal.pow_le_pow_right hmn)
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨_, hmono⟩
  refine ⟨k, le_antisymm (iSup_le fun n ↦ ?_) (le_iSup (fun n : ℕ ↦
    J.colon ((irrelevantIdeal R b ^ n : Ideal (MvPolynomial σ R)) : Set (MvPolynomial σ R))) k)⟩
  rcases le_total n k with h | h
  · exact hmono h
  · exact (hk n h).symm.le

/-- The saturation of a multihomogeneous ideal is multihomogeneous. -/
theorem isWeightedHomogeneous_saturation {J : Ideal (MvPolynomial σ R)}
    (hJ : J.IsWeightedHomogeneous (multiWeight b)) :
    (saturation b J).IsWeightedHomogeneous (multiWeight b) := by
  obtain ⟨k, hk⟩ := exists_saturation_eq_colon (b := b) J
  rw [hk]
  exact isWeightedHomogeneous_colon_irrelevantIdeal_pow hJ k

/-- **`J : 𝔪^∞` and `J` agree in large multidegrees.** -/
theorem exists_forall_le_mem_of_mem_saturation {J : Ideal (MvPolynomial σ R)}
    (hJ : J.IsWeightedHomogeneous (multiWeight b)) :
    ∃ d₀ : ι → ℕ, ∀ d, d₀ ≤ d → ∀ f ∈ saturation b J,
      IsWeightedHomogeneous (multiWeight b) f d → f ∈ J := by
  classical
  obtain ⟨k, hk⟩ := exists_saturation_eq_colon (b := b) J
  have hsat := isWeightedHomogeneous_saturation hJ
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (saturation b J) :
    (saturation b J).FG)
  set E := G.biUnion fun g ↦ g.support.image (Finsupp.weight (multiWeight b))
  refine ⟨fun i ↦ k + E.sup fun e ↦ e i, fun d hd f hf hfd ↦ ?_⟩
  rw [← hG, Submodule.mem_span_finset] at hf
  obtain ⟨a, -, rfl⟩ := hf
  rw [← hfd.weightedHomogeneousComponent_same, map_sum]
  refine J.sum_mem fun g hg ↦ ?_
  have hgsat : g ∈ saturation b J := hG ▸ Ideal.subset_span hg
  generalize a g = A
  rw [smul_eq_mul, ← sum_weightedHomogeneousComponent_image (w := multiWeight b) g,
    Finset.mul_sum, map_sum]
  refine J.sum_mem fun e he ↦ ?_
  have heE : e ∈ E := Finset.mem_biUnion.mpr ⟨g, hg, he⟩
  have hed : e ≤ d := fun i ↦ (Finset.le_sup (f := fun e ↦ e i) heE).trans
    ((Nat.le_add_left _ _).trans (hd i))
  rw [← tsub_add_cancel_of_le hed,
    (weightedHomogeneousComponent_isWeightedHomogeneous e g).weightedHomogeneousComponent_add_mul,
    mul_comm]
  have hcomp : weightedHomogeneousComponent (multiWeight b) e g ∈
      J.colon (irrelevantIdeal R b ^ k : Set _) := hk ▸ hsat hgsat e
  rw [Submodule.mem_colon] at hcomp
  rw [← smul_eq_mul]
  refine hcomp _ (mem_irrelevantIdeal_pow (fun i ↦ ?_)
    (weightedHomogeneousComponent_isWeightedHomogeneous _ _))
  have h1 : k + E.sup (fun e ↦ e i) ≤ d i := hd i
  have h2 : e i ≤ E.sup (fun e ↦ e i) := Finset.le_sup (f := fun e ↦ e i) heE
  change k ≤ d i - e i
  omega

end Ring

section Localization

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The irrelevant ideal is extended from the coefficients. -/
theorem map_irrelevantIdeal (f : R →+* S) :
    (irrelevantIdeal R b).map (MvPolynomial.map f : MvPolynomial σ R →+* MvPolynomial σ S) =
      irrelevantIdeal S b := by
  rw [irrelevantIdeal, irrelevantIdeal, Ideal.map_span, Set.image_image]
  simp [map_monomial]

variable [Algebra R S] (M : Submonoid R) [IsLocalization M S]

include M in
attribute [local instance] algebraMvPolynomial in
/-- **Saturation commutes with localization of the coefficients.** -/
theorem map_saturation (I : Ideal (MvPolynomial σ R)) :
    (saturation b I).map (MvPolynomial.map (algebraMap R S)) =
      saturation b (I.map (MvPolynomial.map (algebraMap R S))) := by
  classical
  have e : (MvPolynomial.map (algebraMap R S) : MvPolynomial σ R →+* MvPolynomial σ S) =
      algebraMap (MvPolynomial σ R) (MvPolynomial σ S) := rfl
  have hm : ∀ n, (irrelevantIdeal R b ^ n).map (algebraMap (MvPolynomial σ R)
      (MvPolynomial σ S)) = irrelevantIdeal S b ^ n := fun n ↦ by
    rw [Ideal.map_pow, ← e, map_irrelevantIdeal]
  rw [e]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro f hf
    obtain ⟨n, hn⟩ := mem_saturation.mp hf
    refine mem_saturation.mpr ⟨n, fun g hg ↦ ?_⟩
    have hle : (irrelevantIdeal R b ^ n).map (algebraMap (MvPolynomial σ R)
        (MvPolynomial σ S)) ≤ (I.map (algebraMap (MvPolynomial σ R) (MvPolynomial σ S))).colon
          {algebraMap (MvPolynomial σ R) (MvPolynomial σ S) f} := by
      rw [Ideal.map_le_iff_le_comap]
      intro g hg
      rw [Ideal.mem_comap, Submodule.mem_colon_singleton, smul_eq_mul, ← map_mul]
      exact Ideal.mem_map_of_mem _ (hn g hg)
    have := hle (hm n ▸ hg)
    rwa [Submodule.mem_colon_singleton, smul_eq_mul] at this
  · intro f hf
    obtain ⟨n, hn⟩ := mem_saturation.mp hf
    obtain ⟨⟨f₀, m⟩, rfl⟩ := IsLocalization.mk'_surjective (M.map (C (σ := σ))) f
    have hc : ∀ c ∈ blockMonomials b (fun _ ↦ n),
        ∃ s ∈ M.map (C (σ := σ)), s * (monomial c 1 * f₀) ∈ I := by
      intro c hc
      rw [← IsLocalization.mk'_mem_map_algebraMap_iff (M.map (C (σ := σ))) (MvPolynomial σ S)
        I _ m, ← IsLocalization.mul_mk'_eq_mk'_of_mul]
      have := hn (monomial c 1) (monomial_mem_irrelevantIdeal_pow S b n
        (mem_blockMonomials.mp hc))
      rwa [← e, map_monomial, map_one]
    choose s hsM hs using hc
    set t := ∏ c ∈ (blockMonomials b (fun _ ↦ n)).attach, s c.1 c.2
    have htM : t ∈ M.map (C (σ := σ)) := Submonoid.prod_mem _ fun c _ ↦ hsM c.1 c.2
    refine (IsLocalization.mk'_mem_map_algebraMap_iff (M.map (C (σ := σ))) (MvPolynomial σ S)
      _ f₀ m).mpr ⟨t, htM, ?_⟩
    refine colon_le_saturation I n (mem_colon_irrelevantIdeal_pow_iff.mpr fun c hc ↦ ?_)
    have hcb : c ∈ blockMonomials b (fun _ ↦ n) := mem_blockMonomials.mpr hc
    have := I.mul_mem_left (∏ x ∈ (blockMonomials b (fun _ ↦ n)).attach.erase ⟨c, hcb⟩,
      s x.1 x.2) (hs c hcb)
    convert this using 1
    simp only [t]
    rw [← Finset.mul_prod_erase _ (fun x : blockMonomials b (fun _ ↦ n) ↦ s x.1 x.2)
      (Finset.mem_attach _ ⟨c, hcb⟩)]
    ring

end Localization

section Field

variable {K : Type*} [Field K]

/-- `J : 𝔪^∞` and `J` have the same Hilbert function in large multidegrees. -/
theorem exists_forall_le_hilbertFunction_saturation {J : Ideal (MvPolynomial σ K)}
    (hJ : J.IsWeightedHomogeneous (multiWeight b)) :
    ∃ d₀ : ι → ℕ, ∀ d, d₀ ≤ d → hilbertFunction b (saturation b J) d = hilbertFunction b J d := by
  obtain ⟨d₀, hd₀⟩ := exists_forall_le_mem_of_mem_saturation hJ
  refine ⟨d₀, fun d hd ↦ ?_⟩
  have : (saturation b J).restrictScalars K ⊓ weightedHomogeneousSubmodule K (multiWeight b) d =
      J.restrictScalars K ⊓ weightedHomogeneousSubmodule K (multiWeight b) d :=
    le_antisymm (fun f ⟨hf, hfd⟩ ↦ ⟨hd₀ d hd f hf hfd, hfd⟩)
      (inf_le_inf_right _ (Submodule.restrictScalars_mono K (le_saturation J)))
  rw [hilbertFunction, hilbertFunction, this]

/-- **Saturation by the irrelevant ideal keeps the Hilbert polynomial.** -/
theorem hilbertPoly_saturation (hb : Function.Surjective b) {J : Ideal (MvPolynomial σ K)}
    (hJ : J.IsWeightedHomogeneous (multiWeight b)) :
    hilbertPoly b (saturation b J) = hilbertPoly b J := by
  obtain ⟨d₀, hd₀⟩ := exists_forall_le_hilbertFunction_saturation hJ
  obtain ⟨d₁, hd₁⟩ := exists_forall_le_hilbertFunction_eq_hilbertPoly hb hJ
  refine hilbertPoly_eq_of_forall_le hb (isWeightedHomogeneous_saturation hJ)
    (d₀ := d₀ ⊔ d₁) fun d hd ↦ ?_
  rw [hd₀ d (le_sup_left.trans hd), hd₁ d (le_sup_right.trans hd)]

end Field

end MvPolynomial

end

end IntervalSource43

-- Upstream file STForMathlib/RingTheory/MvPolynomial/GenericSection.lean
section IntervalSource44
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






-- Used only inside proofs.


/-!
# The generic hypersurface section

Let `𝔭` be a multihomogeneous prime of `K[X]`, `X` in blocks, not containing the irrelevant ideal
`𝔪`. Let `U = ∑_m u_m X^m` be the generic form of multidegree `e`, with coefficients in
`C = K[u]`, and `L = Frac(C)`. G. Rémond's Lemma 2.12 (*Élimination multihomogène*, Chapter 5 of
Nesterenko–Philippon (eds.), *Introduction to algebraic independence theory*, LNM 1752 (2001))
passes from `𝔭` to the extension `𝔮 = 𝔄_{(e)}(𝔭) L[X]` of the characteristic ideal of index
`(e)`, a section of `V(𝔭)` by the generic hypersurface `U = 0` over `L`:

* `𝔮` is prime when `𝔈_{(e)}(𝔭) = 0` (`MvPolynomial.isPrime_map_charIdeal`);
* `H_𝔮(T) = H_𝔭(T) - H_𝔭(T - e)` (`MvPolynomial.hilbertPoly_map_charIdeal`);
* `d_β(𝔮) = ∑_i e_i d_{β + ε_i}(𝔭)` (`MvPolynomial.multidegree_map_charIdeal`).

`𝔄_{(e)}(𝔭)` is the saturation of `𝔭 C[X] + (U)` by `𝔪`, and saturation commutes with the
localization `C[X] → L[X]` (`MvPolynomial.map_saturation`). So `𝔮` is the saturation of
`𝔭 L[X] + (U)`, which has the same Hilbert polynomial
(`MvPolynomial.hilbertPoly_saturation`). The ideal `𝔭 L[X]` is prime, it has the Hilbert
polynomial of `𝔭` (`MvPolynomial.hilbertPoly_map`), and it does not contain `U`: a monomial of
multidegree `e` lies outside `𝔭`. Then `H_{𝔭 L[X] + (U)} = H_𝔭(T) - H_𝔭(T - e)` by the exact
sequence of `MvPolynomial.hilbertPoly_sup_span_singleton_of_isPrime`.

## Main statements

* `MvPolynomial.exists_monomial_notMem_of_not_le`: if `𝔪 ⊄ 𝔭`, every multidegree has a monomial
  outside `𝔭`.
* `MvPolynomial.genericForm_notMem_map_map_C`: such a monomial keeps `U_l` outside `𝔭[u]`.
* `MvPolynomial.isPrime_map_map_fractionRing`: `𝔭 L[X]` is prime.
* `MvPolynomial.hilbertPoly_map_charIdeal`, `MvPolynomial.multidegree_map_charIdeal`: the Hilbert
  polynomial and the degrees of `𝔮`.
* `MvPolynomial.not_le_of_elimIdeal_eq_bot`, `MvPolynomial.isPrime_map_charIdeal`: if
  `𝔈_d(𝔭) = 0`, then `𝔪 ⊄ 𝔭` and `𝔄_d(𝔭) L[X]` is prime.
-/



open Finset

namespace MvPolynomial

variable {σ ι K : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι} [Field K]

section Prime

variable {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime]

omit [𝔭.IsPrime] in
/-- If the irrelevant ideal is not contained in the ideal `𝔭`, then every block has a variable
outside `𝔭`. -/
theorem exists_forall_X_notMem_of_not_le (h : ¬irrelevantIdeal K b ≤ 𝔭) :
    ∃ t : ι → σ, (∀ i, b (t i) = i) ∧ ∀ i, X (t i) ∉ 𝔭 := by
  classical
  rw [irrelevantIdeal, Ideal.span_le, Set.not_subset] at h
  obtain ⟨_, ⟨c, hc, rfl⟩, hc𝔭⟩ := h
  obtain ⟨t, ht, rfl⟩ := exists_eq_sum_single_of_weight_eq_one (mem_blockMonomials.mp hc)
  have hprod : (monomial (∑ i, Finsupp.single (t i) 1) 1 : MvPolynomial σ K) =
      ∏ i, X (t i) := by
    simpa using monomial_sum_single_eq_prod (S := K) t fun _ ↦ 1
  refine ⟨t, ht, fun i hi ↦ hc𝔭 ?_⟩
  change (monomial (∑ i, Finsupp.single (t i) 1) 1 : MvPolynomial σ K) ∈ 𝔭
  rw [hprod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact 𝔭.mul_mem_right _ hi

/-- If the irrelevant ideal is not contained in the prime `𝔭`, then in every multidegree `e`
there is a monomial outside `𝔭`. -/
theorem exists_monomial_notMem_of_not_le (h : ¬irrelevantIdeal K b ≤ 𝔭) (e : ι → ℕ) :
    ∃ m ∈ blockMonomials b e, monomial m (1 : K) ∉ 𝔭 := by
  classical
  obtain ⟨t, ht, hX⟩ := exists_forall_X_notMem_of_not_le h
  refine ⟨∑ i, Finsupp.single (t i) (e i), mem_blockMonomials.mpr ?_, ?_⟩
  · simp only [map_sum, Finsupp.weight_single, multiWeight, ht]
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  · rw [monomial_sum_single_eq_prod]
    intro hmem
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
    exact hX i (Ideal.IsPrime.mem_of_pow_mem inferInstance _ hi)

/-- If `𝔪 ⊄ 𝔭`, the Hilbert polynomial of the multihomogeneous prime `𝔭` is not zero. -/
theorem hilbertPoly_ne_zero_of_not_le (hb : Function.Surjective b)
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b)) (h : ¬irrelevantIdeal K b ≤ 𝔭) :
    hilbertPoly b 𝔭 ≠ 0 := by
  intro h0
  obtain ⟨d₀, hd₀⟩ := exists_forall_le_hilbertFunction_eq_hilbertPoly hb h𝔭
  have h1 := hd₀ d₀ le_rfl
  rw [h0, map_zero, Nat.cast_eq_zero, hilbertFunction] at h1
  obtain ⟨m, hm, hm𝔭⟩ := exists_monomial_notMem_of_not_le h d₀
  have hlt : 𝔭.restrictScalars K ⊓ weightedHomogeneousSubmodule K (multiWeight b) d₀ <
      weightedHomogeneousSubmodule K (multiWeight b) d₀ :=
    lt_of_le_of_ne inf_le_right fun heq ↦ hm𝔭 (by
      have : monomial m (1 : K) ∈ weightedHomogeneousSubmodule K (multiWeight b) d₀ :=
        isWeightedHomogeneous_monomial _ _ _ (mem_blockMonomials.mp hm)
      rw [← heq] at this
      exact this.1)
  have := Submodule.finrank_lt_finrank_of_lt hlt
  omega

end Prime

section Comm

variable {R S₁ S₂ : Type*} [CommSemiring R]

omit [DecidableEq ι] in
theorem commAlgEquiv_map_C (p : MvPolynomial S₁ R) :
    commAlgEquiv R S₁ S₂ (map C p) = C p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [map_C, commAlgEquiv_C, map_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p n hp => rw [map_mul, map_mul, hp, map_X, commAlgEquiv_X, map_mul]

end Comm

omit [Fintype σ] in
/-- The constants `C s`, `s ≠ 0`, of `K[u][X]` are not in `𝔭[u]` for a proper ideal `𝔭`. -/
theorem C_notMem_map_map_C {P : Type*} {I : Ideal (MvPolynomial σ K)} (hI : I ≠ ⊤)
    {s : MvPolynomial P K} (hs : s ≠ 0) :
    (C s : MvPolynomial σ (MvPolynomial P K)) ∉ I.map (map C) := by
  rw [mem_map_map_C_iff]
  push Not
  obtain ⟨m, hm⟩ := ne_zero_iff.mp hs
  refine ⟨m, fun h ↦ hI (Ideal.eq_top_of_isUnit_mem _ h ?_)⟩
  have : (commAlgEquiv K P σ).symm (C s) = map C s := by
    rw [AlgEquiv.symm_apply_eq, commAlgEquiv_map_C]
  rw [this, coeff_map]
  exact (isUnit_iff_ne_zero.mpr hm).map C

/-- A generic form is not in `𝔭[u]` if one of its monomials is not in `𝔭`. -/
theorem genericForm_notMem_map_map_C {κ : Type*} {d : κ → ι → ℕ} {I : Ideal (MvPolynomial σ K)}
    {l : κ} {m : σ →₀ ℕ} (hm : m ∈ blockMonomials b (d l)) (hmI : monomial m (1 : K) ∉ I) :
    genericForm K b d l ∉ I.map (map C) := by
  classical
  set ψ : MvPolynomial σ (MvPolynomial (GenericVar b d) K) →+* MvPolynomial σ K :=
    map (aeval fun v : GenericVar b d ↦ if v = ⟨l, ⟨m, hm⟩⟩ then (1 : K) else 0).toRingHom
  have hψC : ψ.comp (map C) = RingHom.id _ := by
    refine RingHom.ext fun p ↦ ?_
    rw [RingHom.comp_apply, map_map, RingHom.id_apply]
    convert map_id p
    exact RingHom.ext fun a ↦ by simp
  intro hU
  have h1 : ψ (genericForm K b d l) ∈ I := by
    have := Ideal.mem_map_of_mem ψ hU
    rwa [Ideal.map_map, hψC, Ideal.map_id] at this
  have h2 : ψ (genericForm K b d l) = monomial m 1 := by
    rw [genericForm, map_sum, Finset.sum_eq_single ⟨m, hm⟩]
    · simp [ψ]
    · intro m' _ hm'
      have hne : (⟨l, m'⟩ : GenericVar b d) ≠ ⟨l, ⟨m, hm⟩⟩ :=
        fun h ↦ hm' (eq_of_heq (Sigma.mk.inj h).2)
      simp [ψ, hne]
    · simp
  exact hmI (h2 ▸ h1)

section Section

variable (K b) in
/-- The coefficient ring `K[u]` of one generic form of multidegree `e`. -/
abbrev GenericRing (e : ι → ℕ) : Type _ := MvPolynomial (GenericVar b fun _ : Unit ↦ e) K

variable {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime] {e : ι → ℕ}

attribute [local instance] algebraMvPolynomial

omit [Fintype σ] in
/-- The nonzero constants of `K[u]` avoid `𝔭[u]`. -/
theorem disjoint_map_map_C {P : Type*} :
    Disjoint (((nonZeroDivisors (MvPolynomial P K)).map (C (σ := σ))) :
      Set (MvPolynomial σ (MvPolynomial P K)))
      ((𝔭.map (map (C : K →+* MvPolynomial P K)) : Ideal _) :
        Set (MvPolynomial σ (MvPolynomial P K))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨s, hs, rfl⟩
  exact C_notMem_map_map_C (Ideal.IsPrime.ne_top inferInstance) (nonZeroDivisors.ne_zero hs)

omit [Fintype σ] in
/-- The extension `𝔭 L[X]` of `𝔭` to `L = Frac(K[u])` is prime. -/
theorem isPrime_map_map_fractionRing {P : Type*} :
    ((𝔭.map (map (C : K →+* MvPolynomial P K))).map
      (map (algebraMap (MvPolynomial P K) (FractionRing (MvPolynomial P K))))).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint
    ((nonZeroDivisors (MvPolynomial P K)).map (C (σ := σ)))
    (MvPolynomial σ (FractionRing (MvPolynomial P K))) _ isPrime_map_map_C disjoint_map_map_C

omit [Fintype σ] in
theorem comap_map_map_fractionRing {P : Type*} :
    ((𝔭.map (map (C : K →+* MvPolynomial P K))).map
      (map (algebraMap (MvPolynomial P K) (FractionRing (MvPolynomial P K))))).comap
        (map (algebraMap (MvPolynomial P K) (FractionRing (MvPolynomial P K)))) =
      𝔭.map (map C) :=
  IsLocalization.under_map_of_isPrime_disjoint
    ((nonZeroDivisors (MvPolynomial P K)).map (C (σ := σ)))
    (MvPolynomial σ (FractionRing (MvPolynomial P K))) isPrime_map_map_C disjoint_map_map_C

omit [Fintype σ] [𝔭.IsPrime] in
theorem map_map_map_fractionRing {P : Type*} :
    (𝔭.map (map (C : K →+* MvPolynomial P K))).map
      (map (algebraMap (MvPolynomial P K) (FractionRing (MvPolynomial P K)))) =
      𝔭.map (map (algebraMap K (FractionRing (MvPolynomial P K)))) := by
  rw [Ideal.map_map]
  congr 1
  refine RingHom.ext fun p ↦ ?_
  rw [RingHom.comp_apply, map_map, IsScalarTower.algebraMap_eq K (MvPolynomial P K)
    (FractionRing (MvPolynomial P K)), algebraMap_eq]

/-- **The Hilbert polynomial of the generic hypersurface section** (Rémond, LNM 1752, Ch. 5,
Lemma 2.12, first assertion). Let `𝔭` be a multihomogeneous prime not containing the irrelevant
ideal, `U = ∑_m u_m X^m` the generic form of multidegree `e`, and `L = K(u)`. The extension
`𝔮 = 𝔄_{(e)}(𝔭) L[X]` of the characteristic ideal has `H_𝔮(T) = H_𝔭(T) - H_𝔭(T - e)`: it is the
saturation of `𝔭 L[X] + (U)`, and `U ∉ 𝔭 L[X]`. -/
theorem hilbertPoly_map_charIdeal (hb : Function.Surjective b)
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b)) (hm : ¬irrelevantIdeal K b ≤ 𝔭)
    (e : ι → ℕ) :
    hilbertPoly b ((charIdeal K b (fun _ : Unit ↦ e) 𝔭).map
      (map (algebraMap (GenericRing K b e) (FractionRing (GenericRing K b e))))) =
      hilbertPoly b 𝔭 - shiftPoly e (hilbertPoly b 𝔭) := by
  set φ : MvPolynomial σ (GenericRing K b e) →+*
    MvPolynomial σ (FractionRing (GenericRing K b e)) := map (algebraMap _ _)
  set 𝔭L := (𝔭.map (map (C : K →+* GenericRing K b e))).map φ
  have h𝔭L : 𝔭L.IsPrime := isPrime_map_map_fractionRing
  have hU : φ (genericForm K b (fun _ : Unit ↦ e) ()) ∉ 𝔭L := by
    obtain ⟨m, hm, hm𝔭⟩ := exists_monomial_notMem_of_not_le hm e
    intro h
    exact genericForm_notMem_map_map_C (d := fun _ : Unit ↦ e) (l := ()) hm hm𝔭
      ((comap_map_map_fractionRing (𝔭 := 𝔭) (P := GenericVar b fun _ : Unit ↦ e)).le h)
  have hUe : IsWeightedHomogeneous (multiWeight b) (φ (genericForm K b (fun _ : Unit ↦ e) ())) e :=
    fun c hc ↦ isWeightedHomogeneous_genericForm (R := K) (b := b) (d := fun _ : Unit ↦ e) ()
      (show (genericForm K b (fun _ : Unit ↦ e) ()).coeff c ≠ 0 from
        fun h ↦ hc (by simp only [φ, coeff_map, h, map_zero]))
  have h𝔭Lh : 𝔭L.IsWeightedHomogeneous (multiWeight b) := (h𝔭.map C).map _
  have hJ : (genericIdeal K b (fun _ : Unit ↦ e) 𝔭).map φ =
      𝔭L ⊔ Ideal.span {φ (genericForm K b (fun _ : Unit ↦ e) ())} := by
    rw [genericIdeal, Ideal.map_sup, Ideal.map_span, ← Set.range_comp, Set.range_unique]
    rfl
  have hJh : ((genericIdeal K b (fun _ : Unit ↦ e) 𝔭).map φ).IsWeightedHomogeneous
      (multiWeight b) := (isWeightedHomogeneous_genericIdeal h𝔭).map _
  rw [charIdeal_eq_saturation, map_saturation (nonZeroDivisors (GenericRing K b e)),
    hilbertPoly_saturation hb hJh, hJ,
    hilbertPoly_sup_span_singleton_of_isPrime hb h𝔭Lh hUe hU]
  have : 𝔭L = 𝔭.map (map (algebraMap K (FractionRing (GenericRing K b e)))) :=
    map_map_map_fractionRing
  rw [this, hilbertPoly_map _ h𝔭]

/-- **The degrees of the generic hypersurface section** (Rémond, LNM 1752, Ch. 5, Lemma 2.12,
second assertion: `deg 𝔮 = deg 𝔭 * e`). In every degree `|β| ≥ deg H_𝔭 - 1`:
`d_β(𝔮) = ∑ i, e i · d_{β + ε_i}(𝔭)`. -/
theorem multidegree_map_charIdeal (hb : Function.Surjective b)
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b)) (hm : ¬irrelevantIdeal K b ≤ 𝔭)
    (e : ι → ℕ) {β : ι →₀ ℕ} (hβ : (hilbertPoly b 𝔭).totalDegree - 1 ≤ β.degree) :
    multidegree b ((charIdeal K b (fun _ : Unit ↦ e) 𝔭).map
      (map (algebraMap (GenericRing K b e) (FractionRing (GenericRing K b e))))) β =
      ∑ i, (e i : ℚ) * multidegree b 𝔭 (β + Finsupp.single i 1) := by
  rw [multidegree, hilbertPoly_map_charIdeal hb h𝔭 hm e, coeff_sub_shiftPoly e _ hβ,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [multidegree, prod_factorial_add_single]
  ring

omit [𝔭.IsPrime] in
/-- If the eliminant ideal vanishes, `𝔭` does not contain the irrelevant ideal. -/
theorem not_le_of_elimIdeal_eq_bot {κ : Type*} {d : κ → ι → ℕ}
    (h : elimIdeal K b d 𝔭 = ⊥) : ¬irrelevantIdeal K b ≤ 𝔭 := by
  intro hle
  have h1 : (1 : MvPolynomial (GenericVar b d) K) ∈ elimIdeal K b d 𝔭 := by
    refine mem_elimIdeal.mpr ⟨1, fun g hg ↦ ?_⟩
    rw [pow_one, ← map_irrelevantIdeal C] at hg
    rw [map_one, mul_one]
    exact (le_sup_left : 𝔭.map (map C) ≤ genericIdeal K b d 𝔭) (Ideal.map_mono hle hg)
  rw [h, Ideal.mem_bot] at h1
  exact one_ne_zero h1

omit [𝔭.IsPrime] in
/-- The nonzero constants avoid `𝔄_d(𝔭)` when `𝔈_d(𝔭) = 0`. -/
theorem disjoint_charIdeal {κ : Type*} {d : κ → ι → ℕ} (h : elimIdeal K b d 𝔭 = ⊥) :
    Disjoint (((nonZeroDivisors (MvPolynomial (GenericVar b d) K)).map (C (σ := σ))) :
      Set (MvPolynomial σ (MvPolynomial (GenericVar b d) K))) (charIdeal K b d 𝔭 : Set _) := by
  rw [Set.disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ hmem
  have : s ∈ elimIdeal K b d 𝔭 := hmem
  rw [h, Ideal.mem_bot] at this
  exact nonZeroDivisors.ne_zero hs this

/-- **The generic hypersurface section is prime** (Rémond, LNM 1752, Ch. 5, Lemma 2.12): if
`𝔈_d(𝔭) = 0`, the extension of `𝔄_d(𝔭)` to `L[X]`, `L = Frac(K[u])`, is prime. -/
theorem isPrime_map_charIdeal {κ : Type*} {d : κ → ι → ℕ} (h : elimIdeal K b d 𝔭 = ⊥) :
    ((charIdeal K b d 𝔭).map (map (algebraMap (MvPolynomial (GenericVar b d) K)
      (FractionRing (MvPolynomial (GenericVar b d) K))))).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint
    ((nonZeroDivisors (MvPolynomial (GenericVar b d) K)).map (C (σ := σ))) _ _
    (isPrime_charIdeal (not_le_of_elimIdeal_eq_bot h)) (disjoint_charIdeal h)

/-- `𝔄_d(𝔭) L[X] ∩ K[X] = 𝔭` when `𝔈_d(𝔭) = 0` (Rémond, LNM 1752, Ch. 5, proof of
Lemma 2.12). -/
theorem comap_map_charIdeal {κ : Type*} {d : κ → ι → ℕ} (h : elimIdeal K b d 𝔭 = ⊥) :
    ((charIdeal K b d 𝔭).map (map (algebraMap (MvPolynomial (GenericVar b d) K)
      (FractionRing (MvPolynomial (GenericVar b d) K))))).comap
        (map (algebraMap K (FractionRing (MvPolynomial (GenericVar b d) K)))) = 𝔭 := by
  have hcomp : (map (algebraMap K (FractionRing (MvPolynomial (GenericVar b d) K))) :
      MvPolynomial σ K →+* _) = (map (algebraMap (MvPolynomial (GenericVar b d) K)
        (FractionRing (MvPolynomial (GenericVar b d) K)))).comp (map C) := by
    refine RingHom.ext fun p ↦ ?_
    rw [RingHom.comp_apply, map_map, IsScalarTower.algebraMap_eq K (MvPolynomial (GenericVar b d) K)
      (FractionRing (MvPolynomial (GenericVar b d) K)), algebraMap_eq]
  rw [hcomp, ← Ideal.comap_comap]
  have h2 := IsLocalization.under_map_of_isPrime_disjoint
    ((nonZeroDivisors (MvPolynomial (GenericVar b d) K)).map (C (σ := σ)))
    (MvPolynomial σ (FractionRing (MvPolynomial (GenericVar b d) K)))
    (isPrime_charIdeal (not_le_of_elimIdeal_eq_bot h)) (disjoint_charIdeal h)
  have h2' : ((charIdeal K b d 𝔭).map (map (algebraMap (MvPolynomial (GenericVar b d) K)
      (FractionRing (MvPolynomial (GenericVar b d) K))))).comap
        (map (algebraMap (MvPolynomial (GenericVar b d) K)
          (FractionRing (MvPolynomial (GenericVar b d) K)))) = charIdeal K b d 𝔭 := h2
  rw [h2', comap_map_C_charIdeal (not_le_of_elimIdeal_eq_bot h)]

omit [𝔭.IsPrime] in
/-- `𝔄_d(𝔭) L[X]` is multihomogeneous. -/
theorem isWeightedHomogeneous_map_charIdeal {κ : Type*} [Finite κ] {d : κ → ι → ℕ}
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b)) :
    ((charIdeal K b d 𝔭).map (map (algebraMap (MvPolynomial (GenericVar b d) K)
      (FractionRing (MvPolynomial (GenericVar b d) K))))).IsWeightedHomogeneous
        (multiWeight b) := by
  rw [charIdeal_eq_saturation]
  exact (isWeightedHomogeneous_saturation (isWeightedHomogeneous_genericIdeal h𝔭)).map _

end Section

end MvPolynomial

end

end IntervalSource44

-- Upstream file STForMathlib/RingTheory/MvPolynomial/Transversal.lean
section IntervalSource45
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/








-- Used only inside proofs.


/-!
# Transversal equations at the generic point of a prime

Let `𝔭` be a prime of `B = K[X_s : s ∈ σ]`, `K` a field of characteristic `0`, and `x_s` the image
of `X_s` in `B/𝔭`. This file finds a transcendence basis `(x_t)_{t ∈ T}` of `B/𝔭` over `K` and,
for every `s ∉ T`, an equation `Q_s ∈ 𝔭` with `∂Q_s/∂X_s ∉ 𝔭` and `∂Q_s/∂X_t = 0` for the other
`t ∉ T`. The Jacobian matrix `(∂Q_s/∂X_t)_{s, t ∉ T}` is therefore diagonal and invertible modulo
`𝔭`: these are the transversal equations the multiplicity estimate
(`MvPolynomial.prod_mul_pow_le_localLength`) asks for, `|σ| - trdeg_K (B/𝔭)` of them.

This is the Jacobian criterion at the generic point, which Rémond derives from exact sequences of
Kähler differentials (G. Rémond, *Sur le théorème du produit*, J. Théor. Nombres Bordeaux **13**
(2001), §4). In characteristic `0` it has an elementary proof: `x_s` is algebraic over `K[x_T]`,
a relation `f(x_s) = 0` of least degree has `f'(x_s) ≠ 0`, and lifting the coefficients of `f`
to `K[X_T]` gives `Q_s`.

The variables come in factors, `b : σ → ι` with `ι` linearly ordered, and Rémond needs the
equations adapted to the tower of the traces of `𝔭` on the last factors. The transcendence basis is
chosen greedily in order of decreasing factor, so `x_s` is algebraic over the `x_t`, `t ∈ T`, of
factor `≥ b s`, and `Q_s` involves only `X_s` and these `X_t`.

## Main statements

* `MvPolynomial.exists_mem_pderiv_notMem_of_isAlgebraic`: one equation `Q_s` from `x_s` algebraic
  over `K[x_W]`, `s ∉ W`.
* `MvPolynomial.mem_minimalPrimes_of_forall_isAlgebraic`: `𝔭` is minimal over an ideal `J` if
  modulo every prime between them the `X_s` stay algebraic over the `X_t`, `t ∈ T`.
* `MvPolynomial.exists_algebraicIndepOn_isAlgebraic`: the greedy transcendence basis.
* `MvPolynomial.exists_isTranscendenceBasis_isAlgebraic`: a transcendence basis adapted to ordered
  blocks: each `X_s`, `s ∉ T`, is algebraic over the `X_t`, `t ∈ T`, in blocks `≥ b s`.
* `MvPolynomial.exists_isTranscendenceBasis_transversal`: the transcendence basis `T` and the
  equations `Q_s`, `s ∉ T`; `𝔭` is minimal over the `Q_s`.
-/



namespace MvPolynomial

variable {σ K : Type*} [Field K]

section Derivative

/-- A polynomial in the variables `W` has no derivative in a variable outside `W`. -/
theorem pderiv_rename_val_eq_zero {W : Set σ} {t : σ} (ht : t ∉ W) (c : MvPolynomial W K) :
    pderiv t (rename Subtype.val c) = 0 := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p w hp =>
    have : (w : σ) ≠ t := fun h ↦ ht (h ▸ w.2)
    simp [hp, pderiv_X_of_ne this]

/-- The chain rule for `g(X_s)`, `g` a polynomial with coefficients in the variables `W`, against
a variable `t ∉ W`. -/
theorem pderiv_eval₂_rename_val {W : Set σ} {t : σ} (ht : t ∉ W) (s : σ)
    (g : Polynomial (MvPolynomial W K)) :
    pderiv t (g.eval₂ (rename Subtype.val).toRingHom (X s)) =
      (Polynomial.derivative g).eval₂ (rename Subtype.val).toRingHom (X s) * pderiv t (X s) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.derivative_add,
      Polynomial.eval₂_add, add_mul]
  | monomial n c =>
    rw [Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Polynomial.eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pderiv_rename_val_eq_zero ht,
      smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

end Derivative

section Lift

/-- The surjection `K[X_W] → K[x_W]`, `x_t = X_t mod 𝔮`. -/
noncomputable def adjoinLift (𝔮 : Ideal (MvPolynomial σ K)) (W : Set σ) :
    MvPolynomial W K →ₐ[K] Algebra.adjoin K ((fun t ↦ Ideal.Quotient.mk 𝔮 (X t)) '' W) :=
  (aeval fun w : W ↦ Ideal.Quotient.mk 𝔮 (X (w : σ))).codRestrict _ fun c ↦ by
    rw [Set.image_eq_range, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨c, rfl⟩

theorem adjoinLift_surjective (𝔮 : Ideal (MvPolynomial σ K)) (W : Set σ) :
    Function.Surjective (adjoinLift 𝔮 W) := by
  rintro ⟨r, hr⟩
  rw [Set.image_eq_range, Algebra.adjoin_range_eq_range_aeval] at hr
  obtain ⟨c, rfl⟩ := hr
  exact ⟨c, rfl⟩

theorem coe_adjoinLift (𝔮 : Ideal (MvPolynomial σ K)) (W : Set σ) (c : MvPolynomial W K) :
    (adjoinLift 𝔮 W c : MvPolynomial σ K ⧸ 𝔮) = Ideal.Quotient.mk 𝔮 (rename Subtype.val c) := by
  change aeval _ c = _
  induction c using MvPolynomial.induction_on with
  | C a => simp; rfl
  | add p q hp hq => simp [hp, hq]
  | mul_X p w hp => simp [hp]

/-- Reducing `g(X_s)`, `g` with coefficients in `K[X_W]`, modulo `𝔮` evaluates the reduced
polynomial at `x_s`. -/
theorem mk_eval₂_rename_val (𝔮 : Ideal (MvPolynomial σ K)) (W : Set σ) (s : σ)
    (p : Polynomial (MvPolynomial W K)) :
    Ideal.Quotient.mk 𝔮 (p.eval₂ (rename Subtype.val).toRingHom (X s)) =
      Polynomial.aeval (Ideal.Quotient.mk 𝔮 (X s))
        (p.map (adjoinLift 𝔮 W).toRingHom) := by
  rw [Polynomial.hom_eval₂, Polynomial.aeval_def, Polynomial.eval₂_map]
  congr 1
  refine RingHom.ext fun c ↦ ?_
  exact (coe_adjoinLift 𝔮 W c).symm

end Lift

section Equation

variable [CharZero K]

/-- **One transversal equation.** If `x_s = X_s mod 𝔭` is algebraic over `K[x_W]`, `s ∉ W`, then
some `Q ∈ 𝔭` has `∂Q/∂X_s ∉ 𝔭` and involves no variable outside `W` but `X_s`. Moreover `Q` is a
polynomial relation for `X_s mod 𝔮` over `K[X_W] mod 𝔮`, for every `𝔮 ⊆ 𝔭` containing it, and
`Q ∈ K[X_W, X_s]`. -/
theorem exists_mem_pderiv_notMem_of_isAlgebraic (𝔭 : Ideal (MvPolynomial σ K)) [𝔭.IsPrime]
    {W : Set σ} {s : σ} (hs : s ∉ W)
    (h : IsAlgebraic (Algebra.adjoin K ((fun t ↦ Ideal.Quotient.mk 𝔭 (X t)) '' W))
      (Ideal.Quotient.mk 𝔭 (X s))) :
    ∃ Q ∈ 𝔭, pderiv s Q ∉ 𝔭 ∧ (∀ t, t ≠ s → t ∉ W → pderiv t Q = 0) ∧
      (∀ 𝔮 : Ideal (MvPolynomial σ K), 𝔮 ≤ 𝔭 → Q ∈ 𝔮 →
        IsAlgebraic (Algebra.adjoin K ((fun t ↦ Ideal.Quotient.mk 𝔮 (X t)) '' W))
          (Ideal.Quotient.mk 𝔮 (X s))) ∧ Q ∈ supported K (insert s W) := by
  classical
  set R := Algebra.adjoin K ((fun t ↦ Ideal.Quotient.mk 𝔭 (X t)) '' W)
  set xs := Ideal.Quotient.mk 𝔭 (X s)
  -- A relation of least degree.
  have hex : ∃ n, ∃ f : Polynomial R, f ≠ 0 ∧ Polynomial.aeval xs f = 0 ∧ f.natDegree = n := by
    obtain ⟨f, hf0, hf⟩ := h
    exact ⟨_, f, hf0, hf, rfl⟩
  obtain ⟨f, hf0, hf, hfn⟩ := Nat.find_spec hex
  have hmin : ∀ g : Polynomial R, g ≠ 0 → Polynomial.aeval xs g = 0 →
      Nat.find hex ≤ g.natDegree := fun g hg0 hg ↦ Nat.find_min' hex ⟨g, hg0, hg, rfl⟩
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap K R).injective
  have hd : Polynomial.aeval xs (Polynomial.derivative f) ≠ 0 := by
    intro hd
    have hf1 : f.natDegree ≠ 0 := by
      intro h0
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.aeval_C] at hf
      have hc : f.coeff 0 = 0 := Subtype.ext hf
      apply hf0
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
    have := hmin _ (Polynomial.derivative_ne_zero.mpr hf1) hd
    rw [← hfn] at this
    exact absurd this (not_le.mpr (Polynomial.natDegree_derivative_lt hf1))
  -- Lift the coefficients to `K[X_W]`.
  obtain ⟨g, rfl⟩ := Polynomial.map_surjective _ (adjoinLift_surjective 𝔭 W) f
  set Q := g.eval₂ (rename Subtype.val).toRingHom (X s)
  have hdQ : ∀ 𝔮 : Ideal (MvPolynomial σ K), Ideal.Quotient.mk 𝔮 (pderiv s Q) =
      Polynomial.aeval (Ideal.Quotient.mk 𝔮 (X s))
        (Polynomial.derivative (g.map (adjoinLift 𝔮 W).toRingHom)) := fun 𝔮 ↦ by
    rw [pderiv_eval₂_rename_val hs, pderiv_X_self, mul_one, mk_eval₂_rename_val,
      Polynomial.derivative_map]
  have hd𝔭 : pderiv s Q ∉ 𝔭 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hdQ]
    exact hd
  have hsupp : ∀ g' : Polynomial (MvPolynomial W K),
      g'.eval₂ (rename Subtype.val).toRingHom (X s) ∈ supported K (insert s W) := by
    intro g'
    induction g' using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [Polynomial.eval₂_add]
      exact add_mem hp hq
    | monomial n c =>
      rw [Polynomial.eval₂_monomial]
      refine mul_mem (supported_mono (Set.subset_insert _ _) ?_)
        (pow_mem (X_mem_supported.mpr (Set.mem_insert _ _)) _)
      rw [supported_eq_range_rename]
      exact ⟨c, rfl⟩
  refine ⟨Q, ?_, hd𝔭, fun t hts htW ↦ ?_, fun 𝔮 h𝔮 hQ ↦
    ⟨g.map (adjoinLift 𝔮 W).toRingHom, fun h0 ↦ ?_, ?_⟩, hsupp g⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, mk_eval₂_rename_val]
    exact hf
  · rw [pderiv_eval₂_rename_val htW, pderiv_X_of_ne (Ne.symm hts), mul_zero]
  · apply hd𝔭
    apply h𝔮
    rw [← Ideal.Quotient.eq_zero_iff_mem, hdQ, h0, Polynomial.derivative_zero, map_zero]
  · rw [← mk_eval₂_rename_val, Ideal.Quotient.eq_zero_iff_mem]
    exact hQ

end Equation

section Minimal

/-- **`𝔭` is minimal over `J`** when `(x_t)_{t ∈ T}` is algebraically independent modulo `𝔭` and,
modulo every prime `J ⊆ 𝔮 ⊆ 𝔭`, every `X_s` is algebraic over `K[X_T]`: a proper `𝔮 ⊊ 𝔭` would
make an element of `𝔭 \ 𝔮` satisfy a relation whose constant term is a nonzero polynomial in the
`X_t` lying in `𝔭`. -/
theorem mem_minimalPrimes_of_forall_isAlgebraic (𝔭 : Ideal (MvPolynomial σ K)) [𝔭.IsPrime]
    {T : Set σ} (hT : AlgebraicIndepOn K (fun t ↦ Ideal.Quotient.mk 𝔭 (X t)) T)
    {J : Ideal (MvPolynomial σ K)} (hJ : J ≤ 𝔭)
    (halg : ∀ 𝔮 : Ideal (MvPolynomial σ K), 𝔮.IsPrime → J ≤ 𝔮 → 𝔮 ≤ 𝔭 → ∀ s,
      IsAlgebraic (Algebra.adjoin K ((fun t ↦ Ideal.Quotient.mk 𝔮 (X t)) '' T))
        (Ideal.Quotient.mk 𝔮 (X s))) :
    𝔭 ∈ J.minimalPrimes := by
  refine ⟨⟨inferInstance, hJ⟩, fun 𝔮 ⟨h𝔮, hJ𝔮⟩ h𝔮𝔭 a ha ↦ ?_⟩
  by_contra haq
  set y : σ → MvPolynomial σ K ⧸ 𝔮 := fun t ↦ Ideal.Quotient.mk 𝔮 (X t) with hy
  have hA : IsAlgebraic (Algebra.adjoin K (y '' T)) (Ideal.Quotient.mk 𝔮 a) := by
    refine IsAlgebraic.adjoin_of_forall_isAlgebraic (s := Set.range y) ?_ ?_
    · rintro _ ⟨⟨s, rfl⟩, -⟩
      exact halg 𝔮 h𝔮 hJ𝔮 h𝔮𝔭 s
    · have hP : Ideal.Quotient.mk 𝔮 a = aeval y a :=
        congrArg (· a) (MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ K 𝔮))
      have hmem : Ideal.Quotient.mk 𝔮 a ∈ Algebra.adjoin K (Set.range y) := by
        rw [hP, Algebra.adjoin_range_eq_range_aeval]
        exact ⟨a, rfl⟩
      exact isAlgebraic_algebraMap (⟨_, hmem⟩ : Algebra.adjoin K (Set.range y))
  have hne : Ideal.Quotient.mk 𝔮 a ∈ nonZeroDivisors (MvPolynomial σ K ⧸ 𝔮) :=
    mem_nonZeroDivisors_of_ne_zero (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
  obtain ⟨f, hf0, hf⟩ := hA.exists_coeff_ne_zero_and_aeval_eq_zero hne
  obtain ⟨p, hp⟩ := adjoinLift_surjective 𝔮 T (f.coeff 0)
  -- Reduce the relation modulo `𝔭`: only the constant term survives.
  set φ := Ideal.Quotient.factorₐ K h𝔮𝔭
  have hφa : (φ : MvPolynomial σ K ⧸ 𝔮 →+* MvPolynomial σ K ⧸ 𝔭) (Ideal.Quotient.mk 𝔮 a) = 0 := by
    simpa [φ, Ideal.Quotient.eq_zero_iff_mem] using ha
  have h1 : φ (f.coeff 0 : MvPolynomial σ K ⧸ 𝔮) = 0 := by
    have := congrArg (φ : MvPolynomial σ K ⧸ 𝔮 →+* MvPolynomial σ K ⧸ 𝔭) hf
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hφa, Polynomial.eval₂_at_zero] at this
    simpa using this
  have h2 : φ (f.coeff 0 : MvPolynomial σ K ⧸ 𝔮) =
      aeval (fun t : T ↦ Ideal.Quotient.mk 𝔭 (X (t : σ))) p := by
    rw [← hp, coe_adjoinLift]
    simp only [φ, Ideal.Quotient.factorₐ_apply, Ideal.Quotient.factor_mk]
    rw [← coe_adjoinLift 𝔭 T p]
    rfl
  rw [h2] at h1
  have hp0 : p = 0 := hT.eq_zero_of_aeval_eq_zero p h1
  apply hf0
  rw [← hp, hp0, map_zero]

end Minimal

section Basis

/-- **A greedy transcendence basis adapted to the factors.** For `x : σ → A`, `A` a domain, and
factors `b : σ → ι`, some `T ⊆ S` has `(x_t)_{t ∈ T}` algebraically independent and every `x_s`,
`s ∈ S \ T`, algebraic over the `x_t` with `t ∈ T` in a factor `≥ b s`. -/
theorem exists_algebraicIndepOn_isAlgebraic {A : Type*} [CommRing A] [IsDomain A] [Algebra K A]
    {ι : Type*} [LinearOrder ι] (x : σ → A) (b : σ → ι) (S : Finset σ) :
    ∃ T ⊆ S, AlgebraicIndepOn K x (T : Set σ) ∧ ∀ s ∈ S, s ∉ T →
      IsAlgebraic (Algebra.adjoin K (x '' {t | t ∈ T ∧ b s ≤ b t})) (x s) := by
  classical
  refine Finset.induction_on_max_value (fun s ↦ OrderDual.toDual (b s)) S ?_ ?_
  · refine ⟨∅, subset_rfl, ?_, by simp⟩
    rw [Finset.coe_empty]
    exact algebraicIndependent_empty_type_iff.mpr (algebraMap K A).injective
  · rintro a S haS hmax ⟨T, hTS, hT, halg⟩
    have hmax' : ∀ t ∈ S, b a ≤ b t := fun t ht ↦ OrderDual.toDual_le_toDual.mp (hmax t ht)
    by_cases ha : IsAlgebraic (Algebra.adjoin K (x '' T)) (x a)
    · refine ⟨T, hTS.trans (Finset.subset_insert _ _), hT, fun s hs hsT ↦ ?_⟩
      rcases Finset.mem_insert.mp hs with rfl | hs
      · have : {t | t ∈ T ∧ b s ≤ b t} = (T : Set σ) :=
          Set.ext fun t ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hmax' t (hTS h)⟩⟩
        rw [this]
        exact ha
      · exact halg s hs hsT
    · refine ⟨insert a T, Finset.insert_subset_insert _ hTS, ?_, fun s hs hsT ↦ ?_⟩
      · rw [Finset.coe_insert]
        exact hT.insert ha
      have hsT' : s ∉ T := fun h ↦ hsT (Finset.mem_insert_of_mem h)
      have hsS : s ∈ S := by
        rcases Finset.mem_insert.mp hs with rfl | h
        · exact absurd (Finset.mem_insert_self _ _) hsT
        · exact h
      refine (halg s hsS hsT').tower_top_of_subalgebra_le
        (Algebra.adjoin_mono (Set.image_mono fun t ht ↦ ?_))
      exact ⟨Finset.mem_insert_of_mem ht.1, ht.2⟩

variable [Finite σ]

/-- **An adapted transcendence basis of `B/𝔭`**: variables `(x_t)_{t ∈ T}` such that each `x_s`,
`s ∉ T`, is algebraic over the `x_t`, `t ∈ T`, with `b t ≥ b s`. -/
theorem exists_isTranscendenceBasis_isAlgebraic {ι : Type*} [LinearOrder ι] (b : σ → ι)
    (𝔭 : Ideal (MvPolynomial σ K)) [𝔭.IsPrime] :
    ∃ T : Finset σ,
      IsTranscendenceBasis K (fun t : (T : Set σ) ↦ Ideal.Quotient.mk 𝔭 (X (t : σ))) ∧
      ∀ s ∉ T, IsAlgebraic (Algebra.adjoin K
        ((fun t ↦ Ideal.Quotient.mk 𝔭 (X t)) '' {t | t ∈ T ∧ b s ≤ b t}))
          (Ideal.Quotient.mk 𝔭 (X s)) := by
  classical
  have := Fintype.ofFinite σ
  set x : σ → MvPolynomial σ K ⧸ 𝔭 := fun t ↦ Ideal.Quotient.mk 𝔭 (X t) with hx
  obtain ⟨T, -, hT, halg⟩ := exists_algebraicIndepOn_isAlgebraic (K := K) x b Finset.univ
  have halg' : ∀ s ∉ T, IsAlgebraic (Algebra.adjoin K (x '' T)) (x s) := fun s hs ↦
    (halg s (Finset.mem_univ s) hs).tower_top_of_subalgebra_le
      (Algebra.adjoin_mono (Set.image_mono (show {t | t ∈ T ∧ b s ≤ b t} ⊆ (T : Set σ) from fun _ ht ↦ ht.1)))
  refine ⟨T, isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hT, ?_⟩,
    fun s hs ↦ halg s (Finset.mem_univ s) hs⟩
  change Algebra.IsAlgebraic (Algebra.adjoin K (Set.range fun t : (T : Set σ) ↦ x t)) _
  rw [← Set.image_eq_range]
  constructor
  intro a
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine IsAlgebraic.adjoin_of_forall_isAlgebraic (s := Set.range x) ?_ ?_
  · rintro _ ⟨⟨s, rfl⟩, hs⟩
    exact halg' s fun h ↦ hs ⟨s, h, rfl⟩
  · have hP : Ideal.Quotient.mk 𝔭 P = aeval x P :=
      congrArg (· P) (MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ K 𝔭))
    have hmem : Ideal.Quotient.mk 𝔭 P ∈ Algebra.adjoin K (Set.range x) := by
      rw [hP, Algebra.adjoin_range_eq_range_aeval]
      exact ⟨P, rfl⟩
    exact isAlgebraic_algebraMap (⟨_, hmem⟩ : Algebra.adjoin K (Set.range x))

variable [CharZero K]

/-- **The transversal equations at the generic point of `𝔭`.** Let `b : σ → ι` sort the variables
into linearly ordered factors. There is a transcendence basis `(x_t)_{t ∈ T}` of `B/𝔭` over `K`,
`x_t = X_t mod 𝔭`, adapted to the factors (each `x_s`, `s ∉ T`, is algebraic over the `x_t` with
`t ∈ T` in a factor `≥ b s`), and for each `s ∉ T` an equation `Q_s ∈ 𝔭` with `∂Q_s/∂X_s ∉ 𝔭`
and `∂Q_s/∂X_t = 0` for every other `t` outside `T` or in a factor `< b s`. The prime `𝔭` is
minimal over the `Q_s`. -/
theorem exists_isTranscendenceBasis_transversal {ι : Type*} [LinearOrder ι] (b : σ → ι)
    (𝔭 : Ideal (MvPolynomial σ K)) [𝔭.IsPrime] :
    ∃ T : Finset σ,
      IsTranscendenceBasis K (fun t : (T : Set σ) ↦ Ideal.Quotient.mk 𝔭 (X (t : σ))) ∧
      (∀ s ∉ T, IsAlgebraic (Algebra.adjoin K
        ((fun t ↦ Ideal.Quotient.mk 𝔭 (X t)) '' {t | t ∈ T ∧ b s ≤ b t}))
          (Ideal.Quotient.mk 𝔭 (X s))) ∧
      ∃ Q : σ → MvPolynomial σ K, (∀ s ∉ T, Q s ∈ 𝔭 ∧ pderiv s (Q s) ∉ 𝔭 ∧
        ∀ t, t ≠ s → (t ∉ T ∨ b t < b s) → pderiv t (Q s) = 0) ∧
        𝔭 ∈ (Ideal.span (Q '' (T : Set σ)ᶜ)).minimalPrimes := by
  classical
  obtain ⟨T, hB, halg⟩ := exists_isTranscendenceBasis_isAlgebraic b 𝔭
  refine ⟨T, hB, halg, ?_⟩
  have hT := hB.1
  · have : ∀ s, ∃ Q : MvPolynomial σ K, s ∉ T → Q ∈ 𝔭 ∧ pderiv s Q ∉ 𝔭 ∧
        (∀ t, t ≠ s → (t ∉ T ∨ b t < b s) → pderiv t Q = 0) ∧
        ∀ 𝔮 : Ideal (MvPolynomial σ K), 𝔮 ≤ 𝔭 → Q ∈ 𝔮 →
          IsAlgebraic (Algebra.adjoin K ((fun t ↦ Ideal.Quotient.mk 𝔮 (X t)) '' T))
            (Ideal.Quotient.mk 𝔮 (X s)) := by
      intro s
      by_cases hs : s ∈ T
      · exact ⟨0, fun h ↦ absurd hs h⟩
      obtain ⟨Q, hQ, hd, h0, h𝔮, -⟩ := exists_mem_pderiv_notMem_of_isAlgebraic 𝔭
        (W := {t | t ∈ T ∧ b s ≤ b t}) (fun h ↦ hs h.1) (halg s hs)
      refine ⟨Q, fun _ ↦ ⟨hQ, hd, fun t hts ht ↦ h0 t hts fun hW ↦ ?_, fun 𝔮 hle hQ𝔮 ↦ ?_⟩⟩
      · rcases ht with ht | ht
        · exact ht hW.1
        · exact absurd hW.2 (not_le.mpr ht)
      · exact (h𝔮 𝔮 hle hQ𝔮).tower_top_of_subalgebra_le
          (Algebra.adjoin_mono (Set.image_mono (show {t | t ∈ T ∧ b s ≤ b t} ⊆ (T : Set σ) from fun _ ht ↦ ht.1)))
    choose Q hQ using this
    refine ⟨Q, fun s hs ↦ (hQ s hs).imp_right fun h ↦ h.imp_right fun h ↦ h.1, ?_⟩
    have hJ : Ideal.span (Q '' (T : Set σ)ᶜ) ≤ 𝔭 :=
      Ideal.span_le.mpr (Set.image_subset_iff.mpr fun s hs ↦ (hQ s hs).1)
    refine mem_minimalPrimes_of_forall_isAlgebraic 𝔭 hT hJ fun 𝔮 _ hJ𝔮 h𝔮𝔭 s ↦ ?_
    by_cases hs : s ∈ T
    · exact isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨s, Finset.mem_coe.mpr hs, rfl⟩⟩ :
        Algebra.adjoin K ((fun t ↦ Ideal.Quotient.mk 𝔮 (X t)) '' (T : Set σ)))
    · exact (hQ s hs).2.2.2 𝔮 h𝔮𝔭 (hJ𝔮 (Ideal.subset_span ⟨s, hs, rfl⟩))

end Basis

end MvPolynomial

end
end IntervalSource45

-- Upstream file STForMathlib/RingTheory/MvPolynomial/ProductStructure.lean
section IntervalSource46
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






/-!
# When a prime is a component of a product

Let `𝔭` be a prime of `B = K[X_s : s ∈ σ]` and `x_s = X_s mod 𝔭`. The sets of variables whose
classes are algebraically independent over `K` form a matroid on `σ` (`MvPolynomial.varMatroid`,
pulled back from Mathlib's algebraic matroid of `B/𝔭`); its rank function `r(S)` is the
transcendence degree of `K[x_S]`.

With the variables in blocks `b : σ → ι`, `𝔭` is a minimal prime of the ideal generated by its
traces `𝔭 ∩ K[X_s : b s = i]` on the blocks as soon as `∑_i r(block i) ≤ r(σ)`
(`MvPolynomial.mem_minimalPrimes_span_of_sum_eRk_le`): geometrically, the subvariety is a
component of the product of its projections. A transcendence basis of each block then makes a
transcendence basis of `B/𝔭`, and every `x_s` satisfies, over the basis of its block, a relation
lying in the trace of `𝔭` on that block, which persists modulo every prime between the traces and
`𝔭`.

For blocks indexed by `Fin m`, the inequality `∑_i r(block i) ≤ r(σ)` follows from
`r(P_k) + r(σ \ P_k) ≤ r(σ)` at every cut `P_k = {s | b s < k}`, by submodularity
(`MvPolynomial.sum_eRk_le_of_forall_cut`). This is how Rémond concludes the product theorem
(G. Rémond, *Sur le théorème du produit*, J. Théor. Nombres Bordeaux **13** (2001), proof of
Prop. 2.1), with heights of primes in place of ranks.

## Main definitions

* `MvPolynomial.varMatroid 𝔭`: the algebraic matroid of the variables modulo `𝔭`.

## Main statements

* `MvPolynomial.varMatroid_indep_iff`, `MvPolynomial.varMatroid_isBasis`,
  `MvPolynomial.eRk_varMatroid_eq`: independence, bases and ranks in terms of algebraic
  independence and algebraicity.
* `MvPolynomial.mem_minimalPrimes_span_of_sum_eRk_le`: `𝔭` is minimal over its block traces.
* `MvPolynomial.sum_eRk_le_of_forall_cut`: the block ranks from the cuts.
-/



open Finset

namespace MvPolynomial

variable {σ K : Type*} [Field K]

section Matroid

section Domain

variable {A : Type*} [CommRing A] [IsDomain A] [Algebra K A] (x : σ → A)

theorem comap_matroid_indep_iff {I : Set σ} :
    ((AlgebraicIndependent.matroid K A).comap x).Indep I ↔ AlgebraicIndepOn K x I := by
  rw [Matroid.comap_indep_iff, AlgebraicIndependent.matroid_indep_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨h.image, Set.injOn_iff_injective.mpr h.injective⟩⟩
  exact (algebraicIndependent_equiv' (Equiv.Set.imageOfInjOn _ I h.2)
    (f := fun y : x '' I ↦ (y : A)) (funext fun t ↦ rfl)).mpr h.1

theorem comap_matroid_isBasis {W S : Set σ} (hWS : W ⊆ S) (hW : AlgebraicIndepOn K x W)
    (hS : ∀ s ∈ S, IsAlgebraic (Algebra.adjoin K (x '' W)) (x s)) :
    ((AlgebraicIndependent.matroid K A).comap x).IsBasis W S := by
  have hI := (comap_matroid_indep_iff x).mpr hW
  rw [Matroid.comap_indep_iff] at hI
  rw [Matroid.comap_isBasis_iff, AlgebraicIndependent.matroid_isBasis_iff]
  refine ⟨⟨(AlgebraicIndependent.matroid_indep_iff).mp hI.1, Set.image_mono hWS, ?_⟩, hI.2, hWS⟩
  rintro _ ⟨s, hs, rfl⟩
  exact hS s hs

theorem mem_closure_comap_matroid {U : Set σ} {s : σ}
    (h : IsAlgebraic (Algebra.adjoin K (x '' U)) (x s)) :
    s ∈ ((AlgebraicIndependent.matroid K A).comap x).closure U := by
  rw [Matroid.comap_closure_eq, Set.mem_preimage, AlgebraicIndependent.matroid_closure_eq,
    SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
  exact h

end Domain

variable (𝔭 : Ideal (MvPolynomial σ K)) [𝔭.IsPrime]

/-- The algebraic matroid of the variables modulo `𝔭`: a set of variables is independent when
their classes in `B/𝔭` are algebraically independent over `K`. -/
noncomputable def varMatroid : Matroid σ :=
  (AlgebraicIndependent.matroid K (MvPolynomial σ K ⧸ 𝔭)).comap
    fun s ↦ Ideal.Quotient.mk 𝔭 (X s)

variable {𝔭}

theorem varMatroid_indep_iff {I : Set σ} :
    (varMatroid 𝔭).Indep I ↔ AlgebraicIndepOn K (fun s ↦ Ideal.Quotient.mk 𝔭 (X s)) I :=
  comap_matroid_indep_iff _

/-- A basis of `S`: independent variables `W ⊆ S` over which every `x_s`, `s ∈ S`, is
algebraic. -/
theorem varMatroid_isBasis {W S : Set σ} (hWS : W ⊆ S)
    (hW : AlgebraicIndepOn K (fun s ↦ Ideal.Quotient.mk 𝔭 (X s)) W)
    (hS : ∀ s ∈ S, IsAlgebraic (Algebra.adjoin K ((fun t ↦ Ideal.Quotient.mk 𝔭 (X t)) '' W))
      (Ideal.Quotient.mk 𝔭 (X s))) :
    (varMatroid 𝔭).IsBasis W S :=
  comap_matroid_isBasis _ hWS hW hS

theorem eRk_varMatroid_eq [Finite σ] {W S : Set σ} (hWS : W ⊆ S)
    (hW : AlgebraicIndepOn K (fun s ↦ Ideal.Quotient.mk 𝔭 (X s)) W)
    (hS : ∀ s ∈ S, IsAlgebraic (Algebra.adjoin K ((fun t ↦ Ideal.Quotient.mk 𝔭 (X t)) '' W))
      (Ideal.Quotient.mk 𝔭 (X s))) :
    (varMatroid 𝔭).eRk S = W.ncard := by
  rw [(varMatroid_isBasis hWS hW hS).eRk_eq_encard, (Set.toFinite W).cast_ncard_eq]

/-- Every variable algebraic over `K[x_U]` lies in the closure of `U`. -/
theorem mem_closure_varMatroid {U : Set σ} {s : σ}
    (h : IsAlgebraic (Algebra.adjoin K ((fun t ↦ Ideal.Quotient.mk 𝔭 (X t)) '' U))
      (Ideal.Quotient.mk 𝔭 (X s))) :
    s ∈ (varMatroid 𝔭).closure U :=
  mem_closure_comap_matroid _ h

end Matroid

section Blocks

variable {ι : Type*} [Fintype ι] (b : σ → ι) (𝔭 : Ideal (MvPolynomial σ K)) [𝔭.IsPrime]

/-- **`𝔭` is minimal over its traces on the blocks** when the ranks of the blocks add up to at
most the rank of `σ`: geometrically, `V(𝔭)` is a component of the product of its projections to
the factors. -/
theorem mem_minimalPrimes_span_of_sum_eRk_le [CharZero K] [Finite σ]
    (h : ∑ i, (varMatroid 𝔭).eRk {s | b s = i} ≤ (varMatroid 𝔭).eRk Set.univ) :
    𝔭 ∈ (Ideal.span {f | f ∈ 𝔭 ∧ ∃ i, f ∈ supported K {s | b s = i}}).minimalPrimes := by
  classical
  have := Fintype.ofFinite σ
  set x : σ → MvPolynomial σ K ⧸ 𝔭 := fun t ↦ Ideal.Quotient.mk 𝔭 (X t) with hx
  -- A transcendence basis `W i` of each block.
  have hW : ∀ i, ∃ W : Finset σ, (W : Set σ) ⊆ {s | b s = i} ∧ AlgebraicIndepOn K x W ∧
      ∀ s, b s = i → s ∉ W → IsAlgebraic (Algebra.adjoin K (x '' W)) (x s) := by
    intro i
    obtain ⟨W, hWS, hW, halg⟩ := exists_algebraicIndepOn_isAlgebraic (K := K) x
      (fun _ ↦ (0 : ℕ)) (univ.filter (b · = i))
    refine ⟨W, fun s hs ↦ by simpa using hWS hs, hW, fun s hs hsW ↦ ?_⟩
    have : {t | t ∈ W ∧ (0 : ℕ) ≤ 0} = (W : Set σ) := Set.ext fun t ↦ by simp
    rw [← this]
    exact halg s (by simp [hs]) hsW
  choose W hWb hWi hWa using hW
  have hWalg : ∀ i, ∀ s, b s = i →
      IsAlgebraic (Algebra.adjoin K (x '' (W i : Set σ))) (x s) := by
    intro i s hs
    by_cases hsW : s ∈ W i
    · exact isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨s, hsW, rfl⟩⟩ :
        Algebra.adjoin K (x '' (W i : Set σ)))
    · exact hWa i s hs hsW
  set U := univ.biUnion W
  have hWU : ∀ i, (W i : Set σ) ⊆ U := fun i s hs ↦ by
    simp only [U, coe_biUnion, coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion]
    exact ⟨i, hs⟩
  have hspan : ∀ s, IsAlgebraic (Algebra.adjoin K (x '' (U : Set σ))) (x s) := fun s ↦
    (hWalg (b s) s rfl).tower_top_of_subalgebra_le
      (Algebra.adjoin_mono (Set.image_mono (hWU (b s))))
  have hrk : ∀ i, (varMatroid 𝔭).eRk {s | b s = i} = #(W i) := by
    intro i
    rw [eRk_varMatroid_eq (hWb i) (hWi i) fun s hs ↦ hWalg i s hs, Set.ncard_coe_finset]
  -- `U` is independent: it spans, and it is no larger than the rank.
  have hU : (varMatroid 𝔭).Indep (U : Set σ) := by
    rw [Matroid.indep_iff_eRk_eq_encard_of_finite (Set.toFinite _)]
    refine le_antisymm (Matroid.eRk_le_encard _ _) ?_
    have hcl : Set.univ ⊆ (varMatroid 𝔭).closure (U : Set σ) := fun s _ ↦
      mem_closure_varMatroid (hspan s)
    calc (U : Set σ).encard = (#U : ℕ∞) := Set.encard_coe_eq_coe_finsetCard U
      _ ≤ ∑ i, (#(W i) : ℕ∞) := by exact_mod_cast card_biUnion_le
      _ = ∑ i, (varMatroid 𝔭).eRk {s | b s = i} := by simp only [hrk]
      _ ≤ (varMatroid 𝔭).eRk Set.univ := h
      _ ≤ (varMatroid 𝔭).eRk ((varMatroid 𝔭).closure (U : Set σ)) := Matroid.eRk_mono _ hcl
      _ = (varMatroid 𝔭).eRk (U : Set σ) := Matroid.eRk_closure_eq _ _
  rw [varMatroid_indep_iff] at hU
  set J := Ideal.span {f | f ∈ 𝔭 ∧ ∃ i, f ∈ supported K {s | b s = i}}
  have hJ : J ≤ 𝔭 := Ideal.span_le.mpr fun f hf ↦ hf.1
  refine mem_minimalPrimes_of_forall_isAlgebraic 𝔭 hU hJ fun 𝔮 _ hJ𝔮 h𝔮𝔭 s ↦ ?_
  by_cases hs : s ∈ W (b s)
  · exact isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨s, hWU (b s) hs, rfl⟩⟩ :
      Algebra.adjoin K ((fun t ↦ Ideal.Quotient.mk 𝔮 (X t)) '' (U : Set σ)))
  obtain ⟨Q, hQ, -, -, h𝔮, hQs⟩ := exists_mem_pderiv_notMem_of_isAlgebraic 𝔭
    (W := (W (b s) : Set σ)) hs (hWa (b s) s rfl hs)
  have hsub : insert s (W (b s) : Set σ) ⊆ {t | b t = b s} :=
    Set.insert_subset_iff.mpr ⟨(rfl : b s = b s), hWb (b s)⟩
  have hQJ : Q ∈ J := by
    refine Ideal.subset_span ?_
    rw [Set.mem_ofPred_eq]
    exact ⟨hQ, b s, supported_mono hsub hQs⟩
  exact (h𝔮 𝔮 h𝔮𝔭 (hJ𝔮 hQJ)).tower_top_of_subalgebra_le
    (Algebra.adjoin_mono (Set.image_mono (hWU (b s))))

end Blocks

section Cuts

variable {m : ℕ} (b : σ → Fin m) (M : Matroid σ)

/-- **Block ranks from the cuts.** If `r(P_k) + r(σ \ P_k) ≤ r(σ)` for the cuts
`P_k = {s | b s < k}`, then `∑_i r(block i) ≤ r(σ)`: by submodularity
`r(block k) + r(σ) ≤ r(P_{k+1}) + r(σ \ P_k)`, so `r(block k) + r(σ \ P_{k+1}) ≤ r(σ \ P_k)`. -/
theorem sum_eRk_le_of_forall_cut (hfin : M.eRk Set.univ ≠ ⊤)
    (h : ∀ k : ℕ, M.eRk {s | (b s : ℕ) < k} + M.eRk {s | k ≤ (b s : ℕ)} ≤ M.eRk Set.univ) :
    ∑ i, M.eRk {s | b s = i} ≤ M.eRk Set.univ := by
  classical
  have hstep : ∀ k : ℕ, M.eRk {s | (b s : ℕ) = k} + M.eRk {s | k + 1 ≤ (b s : ℕ)} ≤
      M.eRk {s | k ≤ (b s : ℕ)} := by
    intro k
    have hsub := M.eRk_inter_add_eRk_union_le {s | (b s : ℕ) < k + 1} {s | k ≤ (b s : ℕ)}
    have hinter : {s | (b s : ℕ) < k + 1} ∩ {s | k ≤ (b s : ℕ)} = {s | (b s : ℕ) = k} := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      omega
    have hunion : {s | (b s : ℕ) < k + 1} ∪ {s | k ≤ (b s : ℕ)} = Set.univ := by
      ext s
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      omega
    rw [hinter, hunion] at hsub
    have hcut := h (k + 1)
    have : M.eRk {s | (b s : ℕ) = k} + M.eRk {s | k + 1 ≤ (b s : ℕ)} + M.eRk Set.univ ≤
        M.eRk {s | k ≤ (b s : ℕ)} + M.eRk Set.univ :=
      calc M.eRk {s | (b s : ℕ) = k} + M.eRk {s | k + 1 ≤ (b s : ℕ)} + M.eRk Set.univ
          = (M.eRk {s | (b s : ℕ) = k} + M.eRk Set.univ) + M.eRk {s | k + 1 ≤ (b s : ℕ)} := by
            ring
        _ ≤ (M.eRk {s | (b s : ℕ) < k + 1} + M.eRk {s | k ≤ (b s : ℕ)}) +
            M.eRk {s | k + 1 ≤ (b s : ℕ)} := add_le_add hsub le_rfl
        _ = (M.eRk {s | (b s : ℕ) < k + 1} + M.eRk {s | k + 1 ≤ (b s : ℕ)}) +
            M.eRk {s | k ≤ (b s : ℕ)} := by ring
        _ ≤ M.eRk Set.univ + M.eRk {s | k ≤ (b s : ℕ)} := add_le_add hcut le_rfl
        _ = M.eRk {s | k ≤ (b s : ℕ)} + M.eRk Set.univ := add_comm _ _
    exact (ENat.add_le_add_iff_right hfin).mp this
  -- Induction along the cuts.
  have hind : ∀ k : ℕ, ∑ i ∈ univ.filter (fun i : Fin m ↦ (i : ℕ) < k), M.eRk {s | b s = i} +
      M.eRk {s | k ≤ (b s : ℕ)} ≤ M.eRk Set.univ := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      by_cases hk : k < m
      · have hfilter : univ.filter (fun i : Fin m ↦ (i : ℕ) < k + 1) =
            insert ⟨k, hk⟩ (univ.filter fun i : Fin m ↦ (i : ℕ) < k) := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
          omega
        rw [hfilter, sum_insert (by simp)]
        have hblock : {s | b s = (⟨k, hk⟩ : Fin m)} = {s | (b s : ℕ) = k} := by
          ext s
          simp [Fin.ext_iff]
        rw [hblock, add_comm (M.eRk _), add_assoc]
        exact (add_le_add le_rfl (hstep k)).trans ih
      · have hfilter : univ.filter (fun i : Fin m ↦ (i : ℕ) < k + 1) =
            univ.filter fun i : Fin m ↦ (i : ℕ) < k := by
          ext i
          simp only [mem_filter, mem_univ, true_and]
          omega
        have hempty : {s | k + 1 ≤ (b s : ℕ)} = (∅ : Set σ) := by
          ext s
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          omega
        rw [hfilter, hempty, Matroid.eRk_empty, add_zero]
        exact le_self_add.trans ih
  have := hind m
  have hfilter : univ.filter (fun i : Fin m ↦ (i : ℕ) < m) = univ := by
    ext i
    simp
  rw [hfilter] at this
  exact le_self_add.trans this

end Cuts

end MvPolynomial

end
end IntervalSource46

-- Upstream file STForMathlib/RingTheory/MvPolynomial/PointIdeal.lean
section IntervalSource47
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.




/-!
# The ideal of a point of a multiprojective space

Let the variables of `K[X]` be in blocks `b : σ → ι`, and let `P : σ → K` be the coordinates of a
point of `∏_i ℙ^{n_i}(K)`, nonzero in every block. `MvPolynomial.pointIdeal b P` is the kernel of
`X_s ↦ P_s Y_{b s}`, `K[X] → K[Y]`. It is a multihomogeneous prime
(`MvPolynomial.isWeightedHomogeneous_pointIdeal`) with nonzero Hilbert polynomial
(`MvPolynomial.hilbertPoly_pointIdeal_ne_zero`), and a multihomogeneous polynomial lies in it iff
it vanishes at `P` (`MvPolynomial.mem_pointIdeal_iff`). A multihomogeneous prime `𝔭` defines a
subvariety through `P` iff `𝔭 ≤ pointIdeal b P`.

`MvPolynomial.sub_mem_of_not_algebraicIndepOn`: if `𝔭 ≤ pointIdeal b P` and the variables
`x_{s₀}`, `x_u` of one block, `P_{s₀} ≠ 0`, are algebraically dependent modulo `𝔭`, then
`P_{s₀} X_u - P_u X_{s₀} ∈ 𝔭`. So if the projection of `V(𝔭)` to a factor `ℙ¹` is a point, it is
the projection of `P`. The proof: `y = P_{s₀} x_u - P_u x_{s₀}` is algebraic over `K[x_{s₀}]`, so
if `y ≠ 0` it divides a nonzero `r ∈ K[x_{s₀}]`; but `y` vanishes at `P` while `x_{s₀}` maps to
the transcendental `P_{s₀} Y_i`.

This is used for Evertse's Roth lemma (Evertse 1995, §5) in Layer Q1.4 of the
`QuantitativeSubspace` roadmap.
-/



open Finset

namespace MvPolynomial

variable {σ ι K : Type*} [Field K] (b : σ → ι) (P : σ → K)

/-- The map `X_s ↦ P_s Y_{b s}`. -/
noncomputable def pointMap : MvPolynomial σ K →ₐ[K] MvPolynomial ι K :=
  aeval fun s ↦ C (P s) * X (b s)

/-- **The ideal of the point `P`**: the kernel of `X_s ↦ P_s Y_{b s}`. -/
noncomputable def pointIdeal : Ideal (MvPolynomial σ K) :=
  RingHom.ker (pointMap b P)

instance : (pointIdeal b P).IsPrime :=
  RingHom.ker_isPrime _

variable {b P}

theorem mem_pointIdeal {g : MvPolynomial σ K} : g ∈ pointIdeal b P ↔ pointMap b P g = 0 :=
  RingHom.mem_ker

theorem pointMap_X (s : σ) : pointMap b P (X s) = C (P s) * X (b s) := by
  simp [pointMap]

theorem pointMap_monomial (μ : σ →₀ ℕ) (c : K) :
    pointMap b P (monomial μ c) =
      monomial (μ.mapDomain b) (c * μ.prod fun s e ↦ P s ^ e) := by
  have hX : (μ.prod fun s e ↦ (X (b s) : MvPolynomial ι K) ^ e) = monomial (μ.mapDomain b) 1 := by
    rw [← rename_monomial, monomial_eq, C_1, one_mul, map_finsuppProd]
    simp
  have hprod : (μ.prod fun s e ↦ (C (P s) * X (b s) : MvPolynomial ι K) ^ e) =
      C (μ.prod fun s e ↦ P s ^ e) * monomial (μ.mapDomain b) 1 := by
    simp_rw [mul_pow]
    rw [Finsupp.prod_mul, hX, map_finsuppProd]
    simp
  rw [pointMap, aeval_monomial, algebraMap_eq, hprod, ← mul_assoc, ← C_mul, C_mul_monomial,
    mul_one]

omit [Field K] in
/-- `|μ|_b = b_* μ`: the multidegree of a monomial is its image under the blocks. -/
theorem weight_multiWeight_eq_mapDomain [Finite σ] [DecidableEq ι] (μ : σ →₀ ℕ) :
    Finsupp.weight (multiWeight b) μ = ⇑(μ.mapDomain b) := by
  classical
  have := Fintype.ofFinite σ
  funext i
  rw [weight_multiWeight_apply, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine (Finset.sum_subset (fun s hs ↦ ?_) (fun s hs' hs ↦ ?_)).symm
  · simp only [Finset.mem_filter] at hs ⊢
    exact ⟨mem_univ s, hs.2⟩
  · simp only [Finset.mem_filter, Finsupp.mem_support_iff, not_and', not_not] at hs
    exact hs (by simpa using hs')

theorem coeff_pointMap [Finite σ] [DecidableEq ι] (g : MvPolynomial σ K) (ν : ι →₀ ℕ) :
    (pointMap b P g).coeff ν = eval P (weightedHomogeneousComponent (multiWeight b) ν g) := by
  classical
  conv_lhs => rw [g.as_sum]
  rw [map_sum, coeff_sum, weightedHomogeneousComponent_apply, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [pointMap_monomial, coeff_monomial, eval_monomial]
  exact if_congr (by rw [weight_multiWeight_eq_mapDomain, DFunLike.coe_fn_eq]) rfl rfl

/-- A multihomogeneous `g` of multidegree `ν` maps to `g(P) Y^ν`. -/
theorem pointMap_eq_monomial [Finite σ] [DecidableEq ι] {g : MvPolynomial σ K} {ν : ι →₀ ℕ}
    (hg : IsWeightedHomogeneous (multiWeight b) g ⇑ν) :
    pointMap b P g = monomial ν (eval P g) := by
  classical
  ext ν'
  rw [coeff_pointMap, coeff_monomial, weightedHomogeneousComponent_of_mem hg]
  by_cases h : ν = ν'
  · subst h
    simp
  · have h' : ¬(⇑ν' = ⇑ν) := fun h' ↦ h (DFunLike.coe_fn_eq.mp h').symm
    simp only [h, h', ↓reduceIte, map_zero]

/-- A multihomogeneous polynomial lies in `pointIdeal b P` iff it vanishes at `P`. -/
theorem mem_pointIdeal_iff [Finite σ] [DecidableEq ι] {g : MvPolynomial σ K} {ν : ι →₀ ℕ}
    (hg : IsWeightedHomogeneous (multiWeight b) g ⇑ν) : g ∈ pointIdeal b P ↔ eval P g = 0 := by
  rw [mem_pointIdeal, pointMap_eq_monomial hg, monomial_eq_zero]

theorem isWeightedHomogeneous_pointIdeal [Finite σ] [Finite ι] [DecidableEq ι] :
    (pointIdeal b P).IsWeightedHomogeneous (multiWeight b) := by
  intro g hg d
  have := Fintype.ofFinite ι
  set ν : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm d
  have hν : ⇑ν = d := Finsupp.coe_equivFunOnFinite_symm d
  have hd := weightedHomogeneousComponent_isWeightedHomogeneous (w := multiWeight b) d g
  rw [← hν] at hd ⊢
  rw [mem_pointIdeal_iff hd, ← coeff_pointMap, mem_pointIdeal.mp hg]
  rfl

theorem X_notMem_pointIdeal {s : σ} (hs : P s ≠ 0) : X s ∉ pointIdeal b P := by
  rw [mem_pointIdeal, pointMap_X]
  exact mul_ne_zero (C_ne_zero.mpr hs) (X_ne_zero _)

/-- The point ideal of a point with a nonzero coordinate in every block has nonzero Hilbert
polynomial. -/
theorem hilbertPoly_pointIdeal_ne_zero [Finite σ] [Finite ι] [DecidableEq ι]
    (hb : Function.Surjective b) (hP : ∀ i, ∃ s, b s = i ∧ P s ≠ 0) :
    hilbertPoly b (pointIdeal b P) ≠ 0 := by
  classical
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ι
  choose t ht hPt using hP
  refine hilbertPoly_ne_zero_of_not_le hb isWeightedHomogeneous_pointIdeal fun hle ↦ ?_
  have hmem : (monomial (∑ i, Finsupp.single (t i) 1) 1 : MvPolynomial σ K) ∈
      irrelevantIdeal K b := by
    refine Ideal.subset_span ⟨_, ?_, rfl⟩
    rw [Finset.mem_coe, mem_blockMonomials]
    funext i
    rw [weight_multiWeight_apply]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · simp [ht]
    · intro j _ hji
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      simp only [Finset.mem_filter] at hs
      rw [ite_eq_right_iff]
      rintro rfl
      exact (hji (by rw [← hs.2, ht])).elim
    · simp
  have h := hle hmem
  rw [monomial_sum_single_eq_prod, mem_pointIdeal, map_prod] at h
  refine Finset.prod_ne_zero_iff.mpr (fun i _ ↦ ?_) h
  rw [pow_one, pointMap_X]
  exact mul_ne_zero (C_ne_zero.mpr (hPt i)) (X_ne_zero _)

/-- **A projection which is a point is the projection of `P`.** Let `𝔭 ≤ pointIdeal b P` be a
prime, i.e. `P ∈ V(𝔭)`, and let `x_{s₀}`, `x_u` be variables of the same block, `P_{s₀} ≠ 0`,
algebraically dependent modulo `𝔭`. Then `P_{s₀} X_u - P_u X_{s₀} ∈ 𝔭`. -/
theorem sub_mem_of_not_algebraicIndepOn {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime]
    (h𝔭 : 𝔭 ≤ pointIdeal b P) {s₀ u : σ} (hu : b u = b s₀) (hP₀ : P s₀ ≠ 0)
    (hdep : ¬AlgebraicIndepOn K (fun s ↦ Ideal.Quotient.mk 𝔭 (X s)) {s₀, u}) :
    C (P s₀) * X u - C (P u) * X s₀ ∈ 𝔭 := by
  classical
  by_cases hus : u = s₀
  · subst hus
    rw [sub_self]
    exact 𝔭.zero_mem
  set A := MvPolynomial σ K ⧸ 𝔭
  set x : σ → A := fun s ↦ Ideal.Quotient.mk 𝔭 (X s)
  set φ : A →ₐ[K] MvPolynomial ι K := Ideal.Quotient.liftₐ 𝔭 (pointMap b P)
    fun a ha ↦ mem_pointIdeal.mp (h𝔭 ha)
  have hφ : ∀ g, φ (Ideal.Quotient.mk 𝔭 g) = pointMap b P g := fun g ↦ rfl
  -- `φ(x_{s₀}) = P_{s₀} Y_i` is transcendental, hence so is `x_{s₀}`.
  have htr : Transcendental K (φ (x s₀)) := by
    have h := (transcendental_X K (b s₀)).aeval (Polynomial.C (P s₀) * Polynomial.X)
      (by rw [Polynomial.natDegree_C_mul_X _ hP₀]; exact one_ne_zero)
      (by rw [Polynomial.leadingCoeff_C_mul_X]; exact mem_nonZeroDivisors_of_ne_zero hP₀)
    rwa [show φ (x s₀) = Polynomial.aeval (X (b s₀) : MvPolynomial ι K)
      (Polynomial.C (P s₀) * Polynomial.X) by simp [x, hφ, pointMap_X, algebraMap_eq]]
  have htr₀ : Transcendental K (x s₀) := fun h ↦ htr (h.algHom φ)
  -- `x_u` is algebraic over `K[x_{s₀}]`.
  set R := Algebra.adjoin K {x s₀}
  have halg : IsAlgebraic R (x u) := by
    have hpair : ({s₀, u} : Set σ) = insert u {s₀} := Set.pair_comm s₀ u
    rw [hpair, AlgebraicIndepOn.insert_iff (by simpa using hus)] at hdep
    have hind : AlgebraicIndepOn K x {s₀} := by
      rw [AlgebraicIndepOn, algebraicIndependent_singleton_iff ⟨s₀, rfl⟩]
      exact htr₀
    have h := not_and.mp hdep hind
    rw [Set.image_singleton] at h
    exact not_not.mp h
  -- `y = P_{s₀} x_u - P_u x_{s₀}` is algebraic over `K[x_{s₀}]` and vanishes at `P`.
  by_contra hy
  set y : A := Ideal.Quotient.mk 𝔭 (C (P s₀) * X u - C (P u) * X s₀)
  have hy0 : y ≠ 0 := fun h ↦ hy (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hx₀R : IsAlgebraic R (x s₀) :=
    isAlgebraic_algebraMap (⟨x s₀, Algebra.subset_adjoin rfl⟩ : R)
  have hcR : ∀ c : K, IsAlgebraic R (algebraMap K A c) := fun c ↦
    isAlgebraic_algebraMap (algebraMap K R c)
  have hyalg : IsAlgebraic R y := by
    have : y = algebraMap K A (P s₀) * x u + algebraMap K A (-P u) * x s₀ := by
      simp only [y, x, map_sub, map_mul, map_neg, ← algebraMap_eq, Ideal.Quotient.mk_algebraMap]
      ring
    rw [this]
    exact ((hcR _).mul halg).add ((hcR _).mul hx₀R)
  have hφy : φ y = 0 := by
    simp only [y, hφ, map_sub, map_mul, pointMap_X, hu, algHom_C, algebraMap_eq]
    ring
  obtain ⟨r, hr0, c, hc⟩ := hyalg.exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero hy0)
  have hφr : φ (r : A) = 0 := by
    change φ (algebraMap R A r) = 0
    rw [hc, map_mul, hφy, zero_mul]
  obtain ⟨q, hq⟩ : ∃ q : Polynomial K, Polynomial.aeval (x s₀) q = r := by
    have h := r.2
    simp only [R, Algebra.adjoin_singleton_eq_range_aeval] at h
    exact h
  have hq0 : q = 0 := by
    refine transcendental_iff.mp htr q ?_
    rw [Polynomial.aeval_algHom_apply, hq, hφr]
  exact hr0 (Subtype.ext (by rw [← hq, hq0, map_zero]; rfl))

/-- **A projection of rank one is the projection of `P`.** If `𝔭 ≤ pointIdeal b P` is a prime and
the variables of block `k` have rank at most `1` modulo `𝔭`, then `P_s X_t - P_t X_s ∈ 𝔭` for all
`s`, `t` in block `k`: the projection of `V(𝔭)` to the factor `k` is the point `P_k`. -/
theorem sub_mem_of_eRk_le_one {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime]
    (h𝔭 : 𝔭 ≤ pointIdeal b P) {k : ι} {s₀ : σ} (hs₀ : b s₀ = k) (hP₀ : P s₀ ≠ 0)
    (hrk : (varMatroid 𝔭).eRk {s | b s = k} ≤ 1) {s t : σ} (hs : b s = k) (ht : b t = k) :
    C (P s) * X t - C (P t) * X s ∈ 𝔭 := by
  classical
  have hℓ : ∀ u, b u = k → C (P s₀) * X u - C (P u) * X s₀ ∈ 𝔭 := by
    intro u hu
    by_cases hus : s₀ = u
    · subst hus
      rw [sub_self]
      exact 𝔭.zero_mem
    refine sub_mem_of_not_algebraicIndepOn h𝔭 (hu.trans hs₀.symm) hP₀ fun hind ↦ ?_
    have hle := (varMatroid_indep_iff.mpr hind).encard_le_eRk_of_subset (X := {s | b s = k})
      (Set.pair_subset hs₀ hu)
    rw [Set.encard_pair hus] at hle
    exact absurd (hle.trans hrk) (by decide)
  have hmul : C (P s₀) * (C (P s) * X t - C (P t) * X s) ∈ 𝔭 := by
    have h := 𝔭.sub_mem (𝔭.mul_mem_left (C (P s)) (hℓ t ht)) (𝔭.mul_mem_left (C (P t)) (hℓ s hs))
    convert h using 1
    ring
  refine (Ideal.IsPrime.mem_or_mem ‹_› hmul).resolve_left fun hC ↦ ?_
  exact Ideal.IsPrime.ne_top ‹_› (Ideal.eq_top_of_isUnit_mem _ hC (hP₀.isUnit.map C))

end MvPolynomial

end
end IntervalSource47
