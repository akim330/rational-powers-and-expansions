import Proofs.NumberTheory.SubspacePolynomials
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.NumberTheory.Height.MvPolynomial
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Standalone adaptation for Lean 4.36.0 of selected proofs from
rwst/Subspace-Theorems at e345643c2531c6902c38d316c3490f5b55b182cc.
Original authors and licenses are indicated at each source boundary.
Changes include regrouping imports and delimiting module scopes.
-/

-- Upstream file DiophantineApproximation/HeightTransport.lean
section Upstream53
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/



/-!
# Transport from local factors to heights, one object at a time

`ArithmeticHeights`'s `Finsupp.mulHeight_le_of_forall_iSup_le` compares the local factor of one
finitely supported family with the *product* of the local factors of two others, and demands an
**equality** at the nonarchimedean absolute values — which is what Gauss's lemma supplies for a
product of polynomials. Roth's lemma compares a single family with a *power* of a single other
one, and at the nonarchimedean places it has only an inequality: a Hasse derivative does not
increase the local factor, and nothing says it preserves it.

This file proves that transport. The obstruction is that `Height.mulHeight` is a `finprod` over
the nonarchimedean absolute values, and `finprod_le_finprod₀` needs both sides to have finite
multiplicative support — a fact Mathlib has for a single field element
(`AdmissibleAbsValues.hasFiniteMulSupport`) and only privately for the local factor of a family.
`Finsupp.hasFiniteMulSupport_iSup_apply` recovers it in three lines: off the finitely many
absolute values where some coefficient is not a unit, every coefficient has absolute value `1`
and so does their supremum.

## Main results

* `Finsupp.hasFiniteMulSupport_iSup_apply`: the local factor of a nonzero family is `1` at all
  but finitely many nonarchimedean absolute values.
* `Finsupp.mulHeight_le_pow_of_forall_iSup_le`: the transport, with a constant at the archimedean
  absolute values and a one-sided bound at the others.
* `MvPolynomial.mulHeight_le_pow_of_forall_iSup_le`: its form for polynomials.

## Implementation notes

⚠ **The general two-input form with an inequality at the nonarchimedean places is not what is
proved here.** One input suffices for every consumer in Layer 2.7, because a *power* of a local
factor is what the determinant estimate produces, and `Finsupp.mulHeight` has
`finprod_pow` available once the support is known to be finite. A two-input form would need the
same support lemma twice and nothing else.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
§1.6.

This is part of Layer 2.7 of the `DiophantineApproximation` roadmap.
-/

section

open Height AdmissibleAbsValues

namespace Finsupp

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {α γ : Type*}

/-- **The local factor of a nonzero family is `1` at all but finitely many nonarchimedean
absolute values.** The multiplicative support is contained in the union, over the finitely many
coefficients in the support, of the multiplicative supports of the coefficients themselves. -/
theorem hasFiniteMulSupport_iSup_apply {x : α →₀ K} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := K) ↦ ⨆ i : α, v.val (x i)).HasFiniteMulSupport := by
  classical
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hx
  have hne : Nonempty x.support := ⟨⟨i₀, hi₀⟩⟩
  refine Set.Finite.subset (Set.Finite.biUnion x.support.finite_toSet fun i hi ↦
    AdmissibleAbsValues.hasFiniteMulSupport (Finsupp.mem_support_iff.mp hi)) ?_
  intro v hv
  by_contra hmem
  refine hv ?_
  have h1 : ∀ i : x.support, v.val (x i.val) = 1 := fun i ↦ by
    by_contra hne'
    exact hmem (Set.mem_biUnion (Finset.mem_coe.mpr i.prop) hne')
  change (⨆ i : α, v.val (x i)) = 1
  rw [iSup_apply_eq_iSup_support x v.val]
  simp only [h1, ciSup_const]

/-- **The transport, one object against a power of another.** If the local factor of `z` is at
most `C` times the `p`-th power of that of `x` at every archimedean absolute value and at most
that power at every nonarchimedean one, then `mulHeight z ≤ C ^ totalWeight K * mulHeight x ^ p`.

No hypothesis is needed on `z`: at `z = 0` the height is the junk value `1`, which the right-hand
side dominates. -/
theorem mulHeight_le_pow_of_forall_iSup_le {x : α →₀ K} {z : γ →₀ K} {C : ℝ} {p : ℕ}
    (hx : x ≠ 0) (hC : 1 ≤ C)
    (harch : ∀ v ∈ archAbsVal (K := K), (⨆ i : γ, v (z i)) ≤ C * (⨆ i : α, v (x i)) ^ p)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), (⨆ i : γ, v (z i)) ≤ (⨆ i : α, v (x i)) ^ p) :
    z.mulHeight ≤ C ^ totalWeight K * x.mulHeight ^ p := by
  have hCtw : (1 : ℝ) ≤ C ^ totalWeight K := one_le_pow₀ hC
  have hxh : (1 : ℝ) ≤ x.mulHeight ^ p := one_le_pow₀ x.one_le_mulHeight
  rcases eq_or_ne z 0 with rfl | hz
  · rw [Finsupp.mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le hCtw hxh
  have hzc : ⇑z ≠ 0 := fun h ↦ hz (DFunLike.coe_injective h)
  have hxc : ⇑x ≠ 0 := fun h ↦ hx (DFunLike.coe_injective h)
  have hFnn : ∀ v : AbsoluteValue K ℝ, 0 ≤ ⨆ i : α, v (x i) :=
    fun v ↦ Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hGnn : ∀ v : AbsoluteValue K ℝ, 0 ≤ ⨆ i : γ, v (z i) :=
    fun v ↦ Real.iSup_nonneg fun _ ↦ v.nonneg _
  rw [← Finsupp.mulHeight_coe_eq z, ← Finsupp.mulHeight_coe_eq x, Height.mulHeight_eq hzc,
    Height.mulHeight_eq hxc]
  have harchprod :
      (archAbsVal.map fun v ↦ ⨆ i : γ, v (z i)).prod
        ≤ C ^ totalWeight K * (archAbsVal.map fun v ↦ ⨆ i : α, v (x i)).prod ^ p := by
    calc (archAbsVal.map fun v ↦ ⨆ i : γ, v (z i)).prod
        ≤ (archAbsVal.map fun v ↦ C * (⨆ i : α, v (x i)) ^ p).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun v _ ↦ hGnn v) harch
      _ = (archAbsVal.map fun _ : AbsoluteValue K ℝ ↦ C).prod
            * (archAbsVal.map fun v ↦ (⨆ i : α, v (x i)) ^ p).prod := Multiset.prod_map_mul
      _ = C ^ totalWeight K * (archAbsVal.map fun v ↦ ⨆ i : α, v (x i)).prod ^ p := by
          rw [Multiset.map_const', Multiset.prod_replicate, ← Multiset.prod_map_pow]
          rfl
  have hnonprod :
      (∏ᶠ v : nonarchAbsVal (K := K), ⨆ i : γ, v.val (z i))
        ≤ (∏ᶠ v : nonarchAbsVal (K := K), ⨆ i : α, v.val (x i)) ^ p := by
    have hFp : (fun v : nonarchAbsVal (K := K) ↦ (⨆ i : α, v.val (x i)) ^ p).HasFiniteMulSupport :=
      Set.Finite.subset (hasFiniteMulSupport_iSup_apply hx) fun v hv ↦ by
        simp only [Function.mem_mulSupport] at hv ⊢
        exact fun h ↦ hv (by rw [h, one_pow])
    rw [finprod_pow (hasFiniteMulSupport_iSup_apply hx)]
    exact finprod_le_finprod₀ (hasFiniteMulSupport_iSup_apply hz) (fun v ↦ hGnn v.val)
      hFp fun v ↦ hnon v.val v.prop
  have hXnn : (0 : ℝ) ≤ (archAbsVal.map fun v ↦ ⨆ i : α, v (x i)).prod :=
    Multiset.prod_nonneg fun a ha ↦ by
      obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp ha
      exact hFnn v
  calc (archAbsVal.map fun v ↦ ⨆ i : γ, v (z i)).prod
          * ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i : γ, v.val (z i)
      ≤ (C ^ totalWeight K * (archAbsVal.map fun v ↦ ⨆ i : α, v (x i)).prod ^ p)
          * (∏ᶠ v : nonarchAbsVal (K := K), ⨆ i : α, v.val (x i)) ^ p :=
        mul_le_mul harchprod hnonprod (finprod_nonneg fun v ↦ hGnn v.val)
          (mul_nonneg (by positivity) (pow_nonneg hXnn p))
    _ = C ^ totalWeight K * ((archAbsVal.map fun v ↦ ⨆ i : α, v (x i)).prod
          * ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i : α, v.val (x i)) ^ p := by
        rw [mul_pow, mul_assoc]

end Finsupp

namespace MvPolynomial

open Height AdmissibleAbsValues

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {σ : Type*}

/-- **The transport for polynomials**: `Finsupp.mulHeight_le_pow_of_forall_iSup_le` read through
`MvPolynomial.mulHeight`. -/
theorem mulHeight_le_pow_of_forall_iSup_le {P Q : MvPolynomial σ K} {C : ℝ} {p : ℕ}
    (hP : P ≠ 0) (hC : 1 ≤ C)
    (harch : ∀ v ∈ archAbsVal (K := K),
      (⨆ ν, v (Q.coeff ν)) ≤ C * (⨆ ν, v (P.coeff ν)) ^ p)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K),
      (⨆ ν, v (Q.coeff ν)) ≤ (⨆ ν, v (P.coeff ν)) ^ p) :
    Q.mulHeight ≤ C ^ totalWeight K * P.mulHeight ^ p :=
  Finsupp.mulHeight_le_pow_of_forall_iSup_le
    (fun h ↦ hP (by ext ν; exact congrFun (congrArg DFunLike.coe h) ν)) hC harch hnon

end MvPolynomial

end
end Upstream53

-- Upstream file DiophantineApproximation/MvPolynomialEvalBound.lean
section Upstream54
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# Local bounds on the value of a polynomial

Step III of Roth's proof bounds `|Q(β)|_v` at every place, twice: trivially away from `S`, and
through the Taylor expansion at the target at the places of `S`. Both bounds are inequalities
between an absolute value and the local factor `⨆ μ, v (Q.coeff μ)` of the height, and this file
proves them for an arbitrary absolute value on an arbitrary field — no number field and no place
appears.

The trivial bound is the triangle inequality: a polynomial with partial degrees at most `d` has
at most `∏ j, (d j + 1)` monomials, and each of them is at most `‖Q‖_v ∏ j, max (|x j|_v) 1 ^ d j`.
At a nonarchimedean absolute value the number of monomials drops out, and that is what makes the
product over all the nonarchimedean places converge.

The Taylor bound is the same inequality applied twice more. Writing `β = α + (β − α)` and
expanding, `Q(β) = ∑_μ (∂_μ Q)(α) ∏ j (β j − α j) ^ μ j`; one surviving term dominates the sum, its
coefficient is bounded by the trivial estimate applied to `∂_μ Q`, and each distance splits as
`|β j − α j|_v = min 1 (|β j − α j|_v) · max (|β j − α j|_v) 1` with the second factor bounded by
`2 max (|β j|_v) 1 max (|α j|_v) 1`. What is left is the truncated product
`∏ j, min 1 (|β j − α j|_v) ^ μ j`, which is what the approximation class of Layer 3.1 makes small.

## Main results

* `MvPolynomial.apply_eval_le` and `MvPolynomial.apply_eval_le_of_isNonarchimedean`: the trivial
  bound, with and without the count of monomials.
* `MvPolynomial.exists_apply_eval_le_taylor`: the Taylor expansion with one surviving term chosen.
* `MvPolynomial.apply_eval_hasseDeriv_le` and `MvPolynomial.prod_apply_sub_le`: the two estimates
  the surviving term is made of.
* `MvPolynomial.exists_apply_eval_le_of_sub`: the three combined — **the local bound at a place
  carrying a target**.
* `MvPolynomial.card_support_le`, `MvPolynomial.totalDegree_le_sum` and
  `MvPolynomial.iSup_coeff_boxMonomial`: the box bookkeeping the estimates run on.
* `MvPolynomial.map_hasseDeriv`: a Hasse derivative commutes with a change of coefficient ring,
  which is how the index at a target in the extension survives differentiation.

## Implementation notes

⚠ **The surviving term is an existential, not a maximum.** `v (∑ …) ≤ #s · max …` needs the
maximum, and the caller needs to know *which* order attains it, because the order is what the
index bound of Layer 2.3 constrains. Returning the order is strictly more informative and costs
nothing.

⚠ **The Taylor bound is proved once, with the archimedean constants, and used at both kinds of
place of `S`.** A constant-free version at the nonarchimedean places is not needed: `S` is finite,
so the constants there are charged a bounded number of times. Only the *trivial* bound has to be
constant-free, because it is used at all but finitely many places.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
§6.4.8, displays (6.14) to (6.17).

This is part of Layer 3.2 of the `DiophantineApproximation` roadmap.
-/

section

open Finset

namespace MvPolynomial

variable {σ : Type*} [Fintype σ] {K : Type*} [Field K]


omit [Fintype σ] in
/-- **A Hasse derivative commutes with a change of coefficient ring.** -/
theorem map_hasseDeriv {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (μ : σ →₀ ℕ) (P : MvPolynomial σ R) :
    map f (hasseDeriv μ P) = hasseDeriv μ (map f P) := by
  ext n
  rw [coeff_map, hasseDeriv_coeff, hasseDeriv_coeff, coeff_map, map_mul, map_natCast]

/-- The number of monomials of a polynomial with partial degrees at most `d` is at most the
number of points of the box. -/
theorem card_support_le {d : σ → ℕ} {P : MvPolynomial σ K} (hP : ∀ j, P.degreeOf j ≤ d j) :
    #P.support ≤ ∏ j, (d j + 1) := by
  classical
  have hsub : P.support ⊆ Finset.image (boxMonomial d) Finset.univ := fun ν hν ↦ by
    obtain ⟨I, rfl⟩ := mem_range_boxMonomial_of_mem_support hP hν
    exact Finset.mem_image_of_mem _ (Finset.mem_univ I)
  calc #P.support ≤ #(Finset.image (boxMonomial d) (Finset.univ : Finset (∀ j, Fin (d j + 1)))) :=
        Finset.card_le_card hsub
    _ ≤ #(Finset.univ : Finset (∀ j, Fin (d j + 1))) := Finset.card_image_le
    _ = ∏ j, (d j + 1) := by simp [Fintype.card_pi]

/-- The total degree of a polynomial with partial degrees at most `d` is at most `∑ j, d j`. -/
theorem totalDegree_le_sum {d : σ → ℕ} {P : MvPolynomial σ K} (hP : ∀ j, P.degreeOf j ≤ d j) :
    P.totalDegree ≤ ∑ j, d j := by
  refine Finset.sup_le fun ν hν ↦ ?_
  rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
  exact Finset.sum_le_sum fun j _ ↦ le_trans (degreeOf_le_iff.mp le_rfl ν hν) (hP j)

/-- The term of the monomial `ν` is bounded by the local factor of `P` times the box. -/
private theorem apply_term_le (v : AbsoluteValue K ℝ) {d : σ → ℕ} {P : MvPolynomial σ K}
    (hP : ∀ j, P.degreeOf j ≤ d j) (x : σ → K) {ν : σ →₀ ℕ} (hν : ν ∈ P.support) :
    v (P.coeff ν * ∏ j, x j ^ ν j)
      ≤ (⨆ μ, v (P.coeff μ)) * ∏ j, max (v (x j)) 1 ^ d j := by
  have hle : ∀ j, ν j ≤ d j := fun j ↦ le_trans (degreeOf_le_iff.mp le_rfl ν hν) (hP j)
  have hcoeff : v (P.coeff ν) ≤ ⨆ μ, v (P.coeff μ) :=
    le_ciSup (Finsupp.bddAbove_range_apply P.coeff v) ν
  have hprod : (∏ j, v (x j) ^ ν j) ≤ ∏ j, max (v (x j)) 1 ^ d j := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (v.nonneg _) _) fun j _ ↦ ?_
    calc v (x j) ^ ν j ≤ max (v (x j)) 1 ^ ν j :=
          pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _
      _ ≤ max (v (x j)) 1 ^ d j := pow_le_pow_right₀ (le_max_right _ _) (hle j)
  rw [map_mul, map_prod]
  simp only [map_pow]
  exact mul_le_mul hcoeff hprod (Finset.prod_nonneg fun j _ ↦ by positivity)
    (Real.iSup_nonneg fun _ ↦ v.nonneg _)

/-- **The trivial bound on a value, at an arbitrary absolute value.** -/
theorem apply_eval_le (v : AbsoluteValue K ℝ) {d : σ → ℕ} {P : MvPolynomial σ K}
    (hP : ∀ j, P.degreeOf j ≤ d j) (x : σ → K) :
    v (eval x P) ≤ (∏ j, ((d j : ℝ) + 1)) * (⨆ ν, v (P.coeff ν))
      * ∏ j, max (v (x j)) 1 ^ d j := by
  have hnn : (0 : ℝ) ≤ (⨆ ν, v (P.coeff ν)) * ∏ j, max (v (x j)) 1 ^ d j :=
    mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _)
      (Finset.prod_nonneg fun j _ ↦ by positivity)
  rw [eval_eq', mul_assoc]
  calc v (∑ ν ∈ P.support, P.coeff ν * ∏ j, x j ^ ν j)
      ≤ ∑ ν ∈ P.support, v (P.coeff ν * ∏ j, x j ^ ν j) := v.sum_le _ _
    _ ≤ ∑ _ν ∈ P.support, (⨆ μ, v (P.coeff μ)) * ∏ j, max (v (x j)) 1 ^ d j :=
        Finset.sum_le_sum fun ν hν ↦ apply_term_le v hP x hν
    _ = (#P.support : ℝ) * ((⨆ μ, v (P.coeff μ)) * ∏ j, max (v (x j)) 1 ^ d j) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∏ j, ((d j : ℝ) + 1)) * ((⨆ μ, v (P.coeff μ)) * ∏ j, max (v (x j)) 1 ^ d j) := by
        refine mul_le_mul_of_nonneg_right ?_ hnn
        calc (#P.support : ℝ) ≤ ((∏ j, (d j + 1) : ℕ) : ℝ) := by
              exact_mod_cast card_support_le hP
          _ = ∏ j, ((d j : ℝ) + 1) := by push_cast; ring

/-- **The trivial bound on a value, at a nonarchimedean absolute value**, with no constant. -/
theorem apply_eval_le_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {d : σ → ℕ} {P : MvPolynomial σ K} (hP : ∀ j, P.degreeOf j ≤ d j) (x : σ → K) :
    v (eval x P) ≤ (⨆ ν, v (P.coeff ν)) * ∏ j, max (v (x j)) 1 ^ d j := by
  have hnn : (0 : ℝ) ≤ (⨆ ν, v (P.coeff ν)) * ∏ j, max (v (x j)) 1 ^ d j :=
    mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _)
      (Finset.prod_nonneg fun j _ ↦ by positivity)
  rcases eq_or_ne P 0 with rfl | hP0
  · rw [map_zero, AbsoluteValue.map_zero]
    exact hnn
  rw [eval_eq']
  obtain ⟨ν, hν, hle⟩ :=
    hv.finset_image_add_of_nonempty (fun ν ↦ P.coeff ν * ∏ j, x j ^ ν j)
      (support_nonempty.mpr hP0)
  exact le_trans hle (apply_term_le v hP x hν)


/-- **The local factor of a polynomial with partial degrees at most `d` is computed on the
box.** Off the box every coefficient vanishes, and the supremum is nonnegative. -/
theorem iSup_coeff_boxMonomial (v : AbsoluteValue K ℝ) {d : σ → ℕ} {P : MvPolynomial σ K}
    (hP : ∀ j, P.degreeOf j ≤ d j) :
    (⨆ I : (∀ j, Fin (d j + 1)), v (P.coeff (boxMonomial d I))) = ⨆ ν, v (P.coeff ν) := by
  refine le_antisymm (Real.iSup_le (fun I ↦ le_ciSup (Finsupp.bddAbove_range_apply P.coeff v) _)
    (Real.iSup_nonneg fun _ ↦ v.nonneg _)) ?_
  refine Real.iSup_le (fun ν ↦ ?_) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
  rcases eq_or_ne (P.coeff ν) 0 with h | h
  · rw [h, AbsoluteValue.map_zero]
    exact Real.iSup_nonneg fun _ ↦ v.nonneg _
  · obtain ⟨I, rfl⟩ := mem_range_boxMonomial_of_mem_support hP (mem_support_iff.mpr h)
    exact le_ciSup (Set.Finite.bddAbove (Set.finite_range
      fun I : (∀ j, Fin (d j + 1)) ↦ v (P.coeff (boxMonomial d I)))) I

/-! ### The Taylor expansion at a target -/

section Taylor

variable {F : Type*} [Field F]

/-- **The Taylor expansion of `Q` at `a`, with one surviving term chosen.** -/
theorem exists_apply_eval_le_taylor (W : AbsoluteValue F ℝ) {d : σ → ℕ}
    {Q : MvPolynomial σ F} (hQ : ∀ j, Q.degreeOf j ≤ d j) (a b : σ → F)
    (hb : eval b Q ≠ 0) :
    ∃ ν : σ →₀ ℕ, (∀ j, ν j ≤ d j) ∧ eval a (hasseDeriv ν Q) ≠ 0 ∧
      W (eval b Q) ≤ (∏ j, ((d j : ℝ) + 1))
        * (W (eval a (hasseDeriv ν Q)) * ∏ j, W (b j - a j) ^ ν j) := by
  classical
  set s : Finset (σ →₀ ℕ) := Finset.image (boxMonomial d) Finset.univ with hsdef
  have hmem : ∀ μ : σ →₀ ℕ, hasseDeriv μ Q ≠ 0 → μ ∈ s := by
    intro μ hμ
    have hle : ∀ j, μ j ≤ d j := fun j ↦ by
      by_contra hlt
      exact hμ (hasseDeriv_eq_zero_of_lt (lt_of_le_of_lt (hQ j) (not_le.mp hlt)))
    obtain ⟨I, rfl⟩ := exists_boxMonomial_eq hle
    exact Finset.mem_image_of_mem _ (Finset.mem_univ I)
  have hbox : ∀ μ ∈ s, ∀ j, μ j ≤ d j := by
    intro μ hμ j
    obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hμ
    exact boxMonomial_le d I j
  have hexp : eval b Q = ∑ μ ∈ s, eval a (hasseDeriv μ Q) * ∏ j, (b j - a j) ^ μ j := by
    have hab : a + (b - a) = b := by
      funext j
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    have := eval_add_eq_sum_hasseDeriv Q a (b - a) hmem
    rw [hab] at this
    rw [this]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    congr 1
    exact Finsupp.prod_of_support_subset μ (Finset.subset_univ _) _ fun j _ ↦ pow_zero _
  set s' : Finset (σ →₀ ℕ) := s.filter fun μ ↦ eval a (hasseDeriv μ Q) ≠ 0 with hs'def
  have hexp' : eval b Q = ∑ μ ∈ s', eval a (hasseDeriv μ Q) * ∏ j, (b j - a j) ^ μ j := by
    rw [hexp]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun μ hμ hμ' ↦ ?_).symm
    simp only [Finset.mem_filter, not_and, not_not] at hμ'
    rw [hμ' hμ, zero_mul]
  have hne : s'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h
    rw [h, Finset.sum_empty] at hexp'
    exact hb hexp'
  obtain ⟨ν, hν, hmax⟩ := s'.exists_max_image
    (fun μ ↦ W (eval a (hasseDeriv μ Q)) * ∏ j, W (b j - a j) ^ μ j) hne
  have hνs : ν ∈ s := Finset.mem_of_mem_filter _ hν
  have hνne : eval a (hasseDeriv ν Q) ≠ 0 := (Finset.mem_filter.mp hν).2
  refine ⟨ν, hbox ν hνs, hνne, ?_⟩
  have hnn : (0 : ℝ) ≤ W (eval a (hasseDeriv ν Q)) * ∏ j, W (b j - a j) ^ ν j :=
    mul_nonneg (W.nonneg _) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (W.nonneg _) _)
  calc W (eval b Q)
      = W (∑ μ ∈ s', eval a (hasseDeriv μ Q) * ∏ j, (b j - a j) ^ μ j) := by rw [← hexp']
    _ ≤ ∑ μ ∈ s', W (eval a (hasseDeriv μ Q) * ∏ j, (b j - a j) ^ μ j) := W.sum_le _ _
    _ ≤ ∑ _μ ∈ s', W (eval a (hasseDeriv ν Q)) * ∏ j, W (b j - a j) ^ ν j := by
        refine Finset.sum_le_sum fun μ hμ ↦ ?_
        rw [map_mul, map_prod]
        simp only [map_pow]
        exact hmax μ hμ
    _ = (#s' : ℝ) * (W (eval a (hasseDeriv ν Q)) * ∏ j, W (b j - a j) ^ ν j) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∏ j, ((d j : ℝ) + 1)) * (W (eval a (hasseDeriv ν Q)) * ∏ j, W (b j - a j) ^ ν j) := by
        refine mul_le_mul_of_nonneg_right ?_ hnn
        have h1 : #s' ≤ ∏ j, (d j + 1) := by
          calc #s' ≤ #s := Finset.card_filter_le _ _
            _ ≤ #(Finset.univ : Finset (∀ j, Fin (d j + 1))) := Finset.card_image_le
            _ = ∏ j, (d j + 1) := by simp [Fintype.card_pi]
        calc (#s' : ℝ) ≤ ((∏ j, (d j + 1) : ℕ) : ℝ) := by exact_mod_cast h1
          _ = ∏ j, ((d j : ℝ) + 1) := by push_cast; ring

/-- **The value of a Hasse derivative**, in terms of the local factor of `Q`. -/
theorem apply_eval_hasseDeriv_le (W : AbsoluteValue F ℝ) {d : σ → ℕ} {Q : MvPolynomial σ F}
    (hQ : ∀ j, Q.degreeOf j ≤ d j) (a : σ → F) (ν : σ →₀ ℕ) :
    W (eval a (hasseDeriv ν Q))
      ≤ (∏ j, ((d j : ℝ) + 1)) * (2 ^ (∑ j, d j) * ⨆ μ, W (Q.coeff μ))
        * ∏ j, max (W (a j)) 1 ^ d j := by
  have hdeg : ∀ j, (hasseDeriv ν Q).degreeOf j ≤ d j := fun j ↦
    le_trans (le_trans (degreeOf_hasseDeriv_le ν Q j) (Nat.sub_le _ _)) (hQ j)
  refine le_trans (apply_eval_le W hdeg a) ?_
  have hstep : (⨆ μ, W ((hasseDeriv ν Q).coeff μ)) ≤ 2 ^ (∑ j, d j) * ⨆ μ, W (Q.coeff μ) := by
    refine le_trans (iSup_coeff_hasseDeriv_le W ν Q) ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.iSup_nonneg fun _ ↦ W.nonneg _)
    exact pow_le_pow_right₀ one_le_two (totalDegree_le_sum hQ)
  have hM : (0 : ℝ) ≤ ∏ j, ((d j : ℝ) + 1) := Finset.prod_nonneg fun j _ ↦ by positivity
  have hP : (0 : ℝ) ≤ ∏ j, max (W (a j)) 1 ^ d j :=
    Finset.prod_nonneg fun j _ ↦ pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep hM) hP

/-- **Splitting the distances into a truncated part and a bounded part.** -/
theorem prod_apply_sub_le (W : AbsoluteValue F ℝ) {d : σ → ℕ} {ν : σ →₀ ℕ}
    (hν : ∀ j, ν j ≤ d j) (a b : σ → F) :
    (∏ j, W (b j - a j) ^ ν j)
      ≤ 2 ^ (∑ j, d j) * (∏ j, max (W (a j)) 1 ^ d j) * (∏ j, max (W (b j)) 1 ^ d j)
        * ∏ j, min 1 (W (b j - a j)) ^ ν j := by
  have key : ∀ j, W (b j - a j) ^ ν j
      ≤ 2 ^ d j * max (W (a j)) 1 ^ d j * max (W (b j)) 1 ^ d j
        * min 1 (W (b j - a j)) ^ ν j := by
    intro j
    have ha1 : (1 : ℝ) ≤ max (W (a j)) 1 := le_max_right _ _
    have hb1 : (1 : ℝ) ≤ max (W (b j)) 1 := le_max_right _ _
    have hsplit : W (b j - a j) = min 1 (W (b j - a j)) * max (W (b j - a j)) 1 := by
      rw [max_comm, min_mul_max, one_mul]
    have htri : W (b j - a j) ≤ W (b j) + W (a j) := by
      simpa using W.sub_le (b j) 0 (a j)
    have h2 : max (W (b j - a j)) 1 ≤ 2 * max (W (a j)) 1 * max (W (b j)) 1 := by
      refine max_le (le_trans htri ?_) ?_
      · calc W (b j) + W (a j) ≤ max (W (b j)) 1 + max (W (a j)) 1 := by
              gcongr <;> exact le_max_left _ _
          _ ≤ 2 * max (W (a j)) 1 * max (W (b j)) 1 := by nlinarith
      · nlinarith
    have hmin0 : (0 : ℝ) ≤ min 1 (W (b j - a j)) := le_min zero_le_one (W.nonneg _)
    have hpow : W (b j - a j) ^ ν j
        = min 1 (W (b j - a j)) ^ ν j * max (W (b j - a j)) 1 ^ ν j := by
      rw [← mul_pow, ← hsplit]
    calc W (b j - a j) ^ ν j
        = min 1 (W (b j - a j)) ^ ν j * max (W (b j - a j)) 1 ^ ν j := hpow
      _ ≤ min 1 (W (b j - a j)) ^ ν j * (2 * max (W (a j)) 1 * max (W (b j)) 1) ^ d j := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hmin0 _)
          calc max (W (b j - a j)) 1 ^ ν j
              ≤ (2 * max (W (a j)) 1 * max (W (b j)) 1) ^ ν j :=
                pow_le_pow_left₀ (le_trans zero_le_one (le_max_right _ _)) h2 _
            _ ≤ (2 * max (W (a j)) 1 * max (W (b j)) 1) ^ d j :=
                pow_le_pow_right₀ (by nlinarith) (hν j)
      _ = 2 ^ d j * max (W (a j)) 1 ^ d j * max (W (b j)) 1 ^ d j
            * min 1 (W (b j - a j)) ^ ν j := by
          rw [mul_pow, mul_pow]
          ring
  calc (∏ j, W (b j - a j) ^ ν j)
      ≤ ∏ j, (2 ^ d j * max (W (a j)) 1 ^ d j * max (W (b j)) 1 ^ d j
          * min 1 (W (b j - a j)) ^ ν j) :=
        Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (W.nonneg _) _) fun j _ ↦ key j
    _ = 2 ^ (∑ j, d j) * (∏ j, max (W (a j)) 1 ^ d j) * (∏ j, max (W (b j)) 1 ^ d j)
          * ∏ j, min 1 (W (b j - a j)) ^ ν j := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum]

/-- **The local bound at a place carrying a target.** -/
theorem exists_apply_eval_le_of_sub (W : AbsoluteValue F ℝ) {d : σ → ℕ} {Q : MvPolynomial σ F}
    (hQ : ∀ j, Q.degreeOf j ≤ d j) (a b : σ → F) (hb : eval b Q ≠ 0) :
    ∃ ν : σ →₀ ℕ, (∀ j, ν j ≤ d j) ∧ eval a (hasseDeriv ν Q) ≠ 0 ∧
      W (eval b Q) ≤ (∏ j, ((d j : ℝ) + 1)) ^ 2 * 4 ^ (∑ j, d j) * (⨆ μ, W (Q.coeff μ))
        * (∏ j, max (W (a j)) 1 ^ d j) ^ 2 * (∏ j, max (W (b j)) 1 ^ d j)
        * ∏ j, min 1 (W (b j - a j)) ^ ν j := by
  obtain ⟨ν, hν, hνne, hbound⟩ := exists_apply_eval_le_taylor W hQ a b hb
  refine ⟨ν, hν, hνne, le_trans hbound ?_⟩
  have hM : (0 : ℝ) ≤ ∏ j, ((d j : ℝ) + 1) := Finset.prod_nonneg fun j _ ↦ by positivity
  have hPa : (0 : ℝ) ≤ ∏ j, max (W (a j)) 1 ^ d j :=
    Finset.prod_nonneg fun j _ ↦ pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
  have hPb : (0 : ℝ) ≤ ∏ j, max (W (b j)) 1 ^ d j :=
    Finset.prod_nonneg fun j _ ↦ pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
  have hPm : (0 : ℝ) ≤ ∏ j, min 1 (W (b j - a j)) ^ ν j :=
    Finset.prod_nonneg fun j _ ↦ pow_nonneg (le_min zero_le_one (W.nonneg _)) _
  have hQn : (0 : ℝ) ≤ ⨆ μ, W (Q.coeff μ) := Real.iSup_nonneg fun _ ↦ W.nonneg _
  have h1 := apply_eval_hasseDeriv_le W hQ a ν
  have h2 := prod_apply_sub_le W hν a b
  have hfour : (4 : ℝ) ^ (∑ j, d j) = 2 ^ (∑ j, d j) * 2 ^ (∑ j, d j) := by
    rw [← mul_pow]; norm_num
  calc (∏ j, ((d j : ℝ) + 1)) * (W (eval a (hasseDeriv ν Q)) * ∏ j, W (b j - a j) ^ ν j)
      ≤ (∏ j, ((d j : ℝ) + 1))
          * (((∏ j, ((d j : ℝ) + 1)) * (2 ^ (∑ j, d j) * ⨆ μ, W (Q.coeff μ))
              * ∏ j, max (W (a j)) 1 ^ d j)
            * (2 ^ (∑ j, d j) * (∏ j, max (W (a j)) 1 ^ d j)
              * (∏ j, max (W (b j)) 1 ^ d j) * ∏ j, min 1 (W (b j - a j)) ^ ν j)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 ?_ ?_) hM
        · exact Finset.prod_nonneg fun j _ ↦ pow_nonneg (W.nonneg _) _
        · positivity
    _ = (∏ j, ((d j : ℝ) + 1)) ^ 2 * 4 ^ (∑ j, d j) * (⨆ μ, W (Q.coeff μ))
          * (∏ j, max (W (a j)) 1 ^ d j) ^ 2 * (∏ j, max (W (b j)) 1 ^ d j)
          * ∏ j, min 1 (W (b j - a j)) ^ ν j := by
        rw [hfour]; ring

end Taylor

end MvPolynomial

end

end Upstream54

-- Upstream file DiophantineApproximation/DisjointVariables.lean
section Upstream55
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# Polynomials in disjoint sets of variables

The height of a product is not the product of the heights — Gelfond's inequality has a constant
in it, and the constant is not removable. In **one** situation it is: when the two factors use
disjoint sets of variables. Then no cancellation and no addition can happen between coefficients,
because the antidiagonal of an exponent of `σ ⊕ τ` meets the two supports in exactly one point,
so the coefficients of the product are precisely the pairwise products of the coefficients of the
factors. That makes the height of the product the height of a *multiplication table*, which is
Mathlib's Segre relation `Height.mulHeight_fun_mul_eq`, and the identity is exact at every
absolute value at once.

This is the identity `h(U · V) = h(U) + h(V)` on which Roth's lemma turns: the induction there
splits an auxiliary polynomial as `∑ f_j(x_1, …, x_{m-1}) g_j(x_m)` and multiplies two
generalized Wronskians in disjoint variables, and a constant lost at that step would accumulate
over the `m` steps of the induction and destroy the bound.

## Main results

* `Finsupp.iSup_apply_eq_iSup_mul_iSup` and `Finsupp.mulHeight_eq_mulHeight_mul_mulHeight`: the
  statement with nothing about polynomials in it. A finitely supported family that is the
  multiplication table of two others along an injection has, at every absolute value, the product
  of their local factors, and its height is the product of their heights.
* `MvPolynomial.coeff_sumElim_rename_mul_rename`: **the coefficients of a product in disjoint
  variables are the pairwise products of the coefficients**, an identity over any commutative
  semiring.
* `MvPolynomial.iSup_coeff_rename_inl_mul_rename_inr`: the local factor is multiplicative at
  **every** absolute value, archimedean or not, with no hypothesis on either factor.
* `MvPolynomial.mulHeight_rename_inl_mul_rename_inr` and its logarithmic form: **Bombieri–Gubler,
  Proposition 1.6.2**, the exact height identity.
* `MvPolynomial.mulHeight_rename_of_injective`: renaming the variables injectively leaves the
  height alone — the coefficients are permuted and nothing else happens.
* `MvPolynomial.mulHeight_rename_mul_rename_of_disjoint`: the form Layer 2.7 consumes, with the
  two factors embedded into one variable set along injections with disjoint ranges.

## Implementation notes

⚠ **The local factor needs no hypothesis; the height needs two.** At an absolute value the
identity `⨆ v (coeff (F G)) = (⨆ v (coeff F)) (⨆ v (coeff G))` holds for all `f` and `g`,
including `f = 0`, where both sides are `0`. The height identity does not: `mulHeight 0 = 1` is a
junk value, so at `f = 0` the left side is `1` and the right side is `mulHeight g`, which is
anything at all. This is the same asymmetry as in Gauss's lemma, and it is pinned by a rejection
test below.

⚠ **No ultrametric hypothesis appears anywhere.** Gauss's lemma —
`MvPolynomial.iSup_coeff_mul` of the `ArithmeticHeights` roadmap — needs `IsNonarchimedean` and
is false without it. Here the archimedean places behave exactly as the finite ones do, because
there is no sum of several terms to which a triangle inequality could be applied: the
antidiagonal contributes one term.

⚠ **Nothing needs `NoZeroDivisors`, and nothing needs a field until a height is mentioned.** The
coefficient identity holds over a commutative semiring, so the support of the product is the
image of the product of the supports as soon as the ring has no zero divisors — that statement is
not made here, because no consumer needs it and the coefficient identity is strictly stronger.

⚠ **The first section belongs to the other roadmap.** `Finsupp.iSup_apply_eq_iSup_mul_iSup` and
`Finsupp.mulHeight_eq_mulHeight_mul_mulHeight` say nothing about polynomials; they are the
companion of `ArithmeticHeights`'s `Finsupp.mulHeight_le_of_forall_iSup_le` for the case where
the comparison is an equality on the nose, and they are written so that they can move into
`ArithmeticHeights/Polynomial.lean` unchanged if that roadmap wants them.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Proposition 1.6.2 and §1.5.14 for the Segre relation behind it.

This is Layer 2.2 of the `DiophantineApproximation` roadmap.
-/

section

noncomputable section

namespace Finsupp

open Height

variable {K : Type*} [Field K] {α β γ : Type*}

/-!
### A multiplication table, abstractly

A family `z : γ →₀ K` is a multiplication table of `x` and `y` when an injection
`e : α × β → γ` carries `(a, b)` to an index where `z` is `x a * y b`, and `z` vanishes off the
range of `e`. Nothing below is special to polynomials.
-/

/-- The restriction of a nonzero `Finsupp` to its support is a nonzero tuple. -/
theorem restrict_ne_zero {x : α →₀ K} (hx : x ≠ 0) : (fun i : x.support ↦ x i.val) ≠ 0 := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
  exact Function.ne_iff.mpr ⟨⟨i, hi⟩, Finsupp.mem_support_iff.mp hi⟩

/-- **The local factor of a multiplication table is the product of the local factors.** No
absolute value is assumed nonarchimedean and no family is assumed nonzero: at `x = 0` both sides
are `0`. -/
theorem iSup_apply_eq_iSup_mul_iSup {x : α →₀ K} {y : β →₀ K} {z : γ →₀ K} {e : α × β → γ}
    (hmul : ∀ p : α × β, z (e p) = x p.1 * y p.2) (hzero : ∀ c, c ∉ Set.range e → z c = 0)
    (v : AbsoluteValue K ℝ) :
    (⨆ c : γ, v (z c)) = (⨆ a : α, v (x a)) * ⨆ b : β, v (y b) := by
  have hx0 : (0 : ℝ) ≤ ⨆ a : α, v (x a) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hy0 : (0 : ℝ) ≤ ⨆ b : β, v (y b) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  refine le_antisymm (Real.iSup_le (fun c ↦ ?_) (by positivity)) ?_
  · rcases em (c ∈ Set.range e) with ⟨p, rfl⟩ | hc
    · rw [hmul p, map_mul]
      exact mul_le_mul (le_ciSup (bddAbove_range_apply x v) p.1)
        (le_ciSup (bddAbove_range_apply y v) p.2) (v.nonneg _) hx0
    · rw [hzero c hc, map_zero]
      positivity
  · rw [iSup_apply_eq_iSup_support x v, iSup_apply_eq_iSup_support y v,
      ← Real.iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg v (fun i : x.support ↦ x i.val)
        (fun i : y.support ↦ y i.val)]
    refine Real.iSup_le (fun p ↦ ?_) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
    rw [← hmul (p.1.val, p.2.val)]
    exact le_ciSup (bddAbove_range_apply z v) _

variable [AdmissibleAbsValues K]

/-- **The height of a multiplication table is the product of the heights.** The nonvanishing
hypotheses are not removable: at `x = 0` the left side is the junk value `1` and the right side
is `y.mulHeight`. -/
theorem mulHeight_eq_mulHeight_mul_mulHeight {x : α →₀ K} {y : β →₀ K} {z : γ →₀ K}
    {e : α × β → γ} (he : Function.Injective e) (hmul : ∀ p : α × β, z (e p) = x p.1 * y p.2)
    (hzero : ∀ c, c ∉ Set.range e → z c = 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    z.mulHeight = x.mulHeight * y.mulHeight := by
  have hinj : Function.Injective fun p : x.support × y.support ↦ e (p.1.val, p.2.val) := by
    intro p q h
    have h' := he h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h')) (Subtype.ext (congrArg Prod.snd h'))
  have hcov : ∀ c ∈ z.support,
      c ∈ Set.range fun p : x.support × y.support ↦ e (p.1.val, p.2.val) := by
    intro c hc
    have hc' : z c ≠ 0 := Finsupp.mem_support_iff.mp hc
    obtain ⟨p, rfl⟩ : c ∈ Set.range e := by
      by_contra h
      exact hc' (hzero c h)
    rw [hmul p] at hc'
    exact ⟨⟨⟨p.1, mem_support_iff.mpr (left_ne_zero_of_mul hc')⟩,
      ⟨p.2, mem_support_iff.mpr (right_ne_zero_of_mul hc')⟩⟩, rfl⟩
  have h1 : z.mulHeight
      = Height.mulHeight fun p : x.support × y.support ↦ z (e (p.1.val, p.2.val)) :=
    mulHeight_eq_mulHeight_comp z _ hinj hcov
  have h2 : (fun p : x.support × y.support ↦ z (e (p.1.val, p.2.val)))
      = fun p : x.support × y.support ↦ x p.1.val * y p.2.val :=
    funext fun p ↦ hmul _
  have h3 : Height.mulHeight (fun p : x.support × y.support ↦ x p.1.val * y p.2.val)
      = Height.mulHeight (fun i : x.support ↦ x i.val)
        * Height.mulHeight (fun i : y.support ↦ y i.val) :=
    Height.mulHeight_fun_mul_eq (restrict_ne_zero hx) (restrict_ne_zero hy)
  rw [h1, h2, h3, ← mulHeight_eq_mulHeight_subtype x (Finset.Subset.refl _),
    ← mulHeight_eq_mulHeight_subtype y (Finset.Subset.refl _)]

/-- The logarithmic form of `Finsupp.mulHeight_eq_mulHeight_mul_mulHeight`. -/
theorem logHeight_eq_logHeight_add_logHeight {x : α →₀ K} {y : β →₀ K} {z : γ →₀ K}
    {e : α × β → γ} (he : Function.Injective e) (hmul : ∀ p : α × β, z (e p) = x p.1 * y p.2)
    (hzero : ∀ c, c ∉ Set.range e → z c = 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    z.logHeight = x.logHeight + y.logHeight := by
  rw [logHeight_eq, logHeight_eq, logHeight_eq,
    mulHeight_eq_mulHeight_mul_mulHeight he hmul hzero hx hy,
    Real.log_mul (mulHeight_ne_zero x) (mulHeight_ne_zero y)]

end Finsupp

namespace Finsupp

variable {M : Type*} [AddCommMonoid M] {α β : Type*}

/-- An exponent carried by the left variables is not one carried by the right variables. -/
theorem mapDomain_inl_apply_inr (m : α →₀ M) (b : β) :
    Finsupp.mapDomain (Sum.inl : α → α ⊕ β) m (Sum.inr b) = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨a, ha⟩; simp at ha)

/-- An exponent carried by the right variables is not one carried by the left variables. -/
theorem mapDomain_inr_apply_inl (n : β →₀ M) (a : α) :
    Finsupp.mapDomain (Sum.inr : β → α ⊕ β) n (Sum.inl a) = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨b, hb⟩; simp at hb)

/-- The family that is `m` on the left indices and `n` on the right ones is the sum of the two
transported separately. This is the additive content of `Finsupp.sumFinsuppAddEquivProdFinsupp`,
in the form the antidiagonal of a product of polynomials needs. -/
theorem sumElim_eq_mapDomain_add (m : α →₀ M) (n : β →₀ M) :
    Finsupp.sumElim m n
      = Finsupp.mapDomain (Sum.inl : α → α ⊕ β) m + Finsupp.mapDomain (Sum.inr : β → α ⊕ β) n := by
  ext c
  cases c with
  | inl a =>
      rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        mapDomain_inr_apply_inl, add_zero]
      rfl
  | inr b =>
      rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
        mapDomain_inl_apply_inr, zero_add]
      rfl

/-- A pairing of two halves determines both halves. -/
theorem sumElim_inj {m m' : α →₀ M} {n n' : β →₀ M}
    (h : Finsupp.sumElim m n = Finsupp.sumElim m' n') : m = m' ∧ n = n' :=
  ⟨by ext a; exact congrArg (fun t : α ⊕ β →₀ M ↦ t (Sum.inl a)) h,
    by ext b; exact congrArg (fun t : α ⊕ β →₀ M ↦ t (Sum.inr b)) h⟩

/-- The pairing of the two halves of an index is injective. -/
theorem sumElim_injective :
    Function.Injective fun p : (α →₀ M) × (β →₀ M) ↦ Finsupp.sumElim p.1 p.2 :=
  fun _ _ h ↦ Prod.ext (sumElim_inj h).1 (sumElim_inj h).2

/-- Every index of `α ⊕ β` splits into its two halves. -/
theorem sumElim_surjective :
    Function.Surjective fun p : (α →₀ M) × (β →₀ M) ↦ Finsupp.sumElim p.1 p.2 := by
  intro k
  refine ⟨⟨k.comapDomain Sum.inl Sum.inl_injective.injOn,
    k.comapDomain Sum.inr Sum.inr_injective.injOn⟩, ?_⟩
  ext c
  cases c <;> simp

end Finsupp

namespace MvPolynomial

open Height

variable {σ τ υ : Type*}

section Coeff

variable {R : Type*} [CommSemiring R]

/-- **The coefficients of a product in disjoint variables are the pairwise products of the
coefficients.** The antidiagonal of `Finsupp.sumElim m n` meets the two supports in the single
point `(mapDomain Sum.inl m, mapDomain Sum.inr n)`, so no sum survives. -/
theorem coeff_sumElim_rename_mul_rename (f : MvPolynomial σ R) (g : MvPolynomial τ R)
    (m : σ →₀ ℕ) (n : τ →₀ ℕ) :
    (rename Sum.inl f * rename Sum.inr g).coeff (Finsupp.sumElim m n) = f.coeff m * g.coeff n := by
  classical
  have hsum : Finsupp.mapDomain (Sum.inl : σ → σ ⊕ τ) m
      + Finsupp.mapDomain (Sum.inr : τ → σ ⊕ τ) n = Finsupp.sumElim m n :=
    (Finsupp.sumElim_eq_mapDomain_add m n).symm
  have key : ∀ p ∈ Finset.antidiagonal (Finsupp.sumElim m n),
      p ≠ (Finsupp.mapDomain (Sum.inl : σ → σ ⊕ τ) m,
        Finsupp.mapDomain (Sum.inr : τ → σ ⊕ τ) n) →
      (rename Sum.inl f).coeff p.1 * (rename Sum.inr g).coeff p.2 = 0 := by
    intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    by_contra hc
    obtain ⟨u, hu, -⟩ := coeff_rename_ne_zero (Sum.inl : σ → σ ⊕ τ) f p.1 (left_ne_zero_of_mul hc)
    obtain ⟨w, hw, -⟩ := coeff_rename_ne_zero (Sum.inr : τ → σ ⊕ τ) g p.2 (right_ne_zero_of_mul hc)
    rw [← hu, ← hw, ← Finsupp.sumElim_eq_mapDomain_add] at hp
    obtain ⟨rfl, rfl⟩ := Finsupp.sumElim_inj hp
    exact hne (Prod.ext hu.symm hw.symm)
  rw [coeff_mul, Finset.sum_eq_single_of_mem
      (f := fun p : (σ ⊕ τ →₀ ℕ) × (σ ⊕ τ →₀ ℕ) ↦
        (rename Sum.inl f).coeff p.1 * (rename Sum.inr g).coeff p.2)
      _ (Finset.mem_antidiagonal.mpr hsum) key,
    coeff_rename_mapDomain _ Sum.inl_injective, coeff_rename_mapDomain _ Sum.inr_injective]

/-- A nonzero polynomial has a nonzero coefficient `Finsupp`. -/
theorem coeff_ne_zero_of_ne_zero {p : MvPolynomial σ R} (hp : p ≠ 0) : p.coeff ≠ 0 :=
  fun h ↦ hp (MvPolynomial.ext _ _ fun m ↦ by rw [h]; simp)

/-- Embedding two disjoint sets of variables into one is the same as embedding `σ ⊕ τ`. -/
theorem rename_mul_rename_eq_rename_sumElim {u : σ → υ} {w : τ → υ} (f : MvPolynomial σ R)
    (g : MvPolynomial τ R) :
    rename u f * rename w g = rename (Sum.elim u w) (rename Sum.inl f * rename Sum.inr g) := by
  rw [map_mul, rename_rename, rename_rename, Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- Two injections with disjoint ranges are one injection of the disjoint union. -/
theorem sumElim_injective_of_disjoint {u : σ → υ} {w : τ → υ} (hu : Function.Injective u)
    (hw : Function.Injective w) (hd : Disjoint (Set.range u) (Set.range w)) :
    Function.Injective (Sum.elim u w) :=
  Sum.elim_injective.mpr ⟨hu, hw, fun a b h ↦ Set.disjoint_left.mp hd ⟨a, rfl⟩ ⟨b, h.symm⟩⟩

end Coeff

section LocalFactor

variable {K : Type*} [Field K]

/-- **At every absolute value the local factor is multiplicative in disjoint variables.** No
factor is assumed nonzero and no absolute value is assumed nonarchimedean. -/
theorem iSup_coeff_rename_inl_mul_rename_inr (f : MvPolynomial σ K) (g : MvPolynomial τ K)
    (v : AbsoluteValue K ℝ) :
    (⨆ k : σ ⊕ τ →₀ ℕ, v ((rename Sum.inl f * rename Sum.inr g).coeff k))
      = (⨆ m : σ →₀ ℕ, v (f.coeff m)) * ⨆ n : τ →₀ ℕ, v (g.coeff n) :=
  Finsupp.iSup_apply_eq_iSup_mul_iSup (x := f.coeff) (y := g.coeff)
    (z := (rename Sum.inl f * rename Sum.inr g).coeff)
    (e := fun p : (σ →₀ ℕ) × (τ →₀ ℕ) ↦ Finsupp.sumElim p.1 p.2)
    (fun p ↦ coeff_sumElim_rename_mul_rename f g p.1 p.2)
    (fun c hc ↦ absurd (Finsupp.sumElim_surjective c) (by simpa using hc)) v

/-- **Renaming the variables injectively permutes the coefficients**, so it leaves the local
factor alone. -/
theorem iSup_coeff_rename_of_injective {e : σ → τ} (he : Function.Injective e)
    (v : AbsoluteValue K ℝ) (P : MvPolynomial σ K) :
    (⨆ d : τ →₀ ℕ, v ((rename e P).coeff d)) = ⨆ m : σ →₀ ℕ, v (P.coeff m) := by
  refine le_antisymm (Real.iSup_le (fun d ↦ ?_) (Real.iSup_nonneg fun _ ↦ v.nonneg _))
    (Real.iSup_le (fun m ↦ ?_) (Real.iSup_nonneg fun _ ↦ v.nonneg _))
  · rcases eq_or_ne ((rename e P).coeff d) 0 with h | h
    · rw [h, map_zero]
      exact Real.iSup_nonneg fun _ ↦ v.nonneg _
    · obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero e P d h
      rw [coeff_rename_mapDomain e he P u]
      exact le_ciSup (Finsupp.bddAbove_range_apply P.coeff v) u
  · rw [← coeff_rename_mapDomain e he P m]
    exact le_ciSup (Finsupp.bddAbove_range_apply (rename e P).coeff v) _

/-- **The local factor, in the form with two injections of disjoint range.** -/
theorem iSup_coeff_rename_mul_rename_of_disjoint {u : σ → υ} {w : τ → υ}
    (hu : Function.Injective u) (hw : Function.Injective w)
    (hd : Disjoint (Set.range u) (Set.range w)) (f : MvPolynomial σ K) (g : MvPolynomial τ K)
    (v : AbsoluteValue K ℝ) :
    (⨆ k : υ →₀ ℕ, v ((rename u f * rename w g).coeff k))
      = (⨆ m : σ →₀ ℕ, v (f.coeff m)) * ⨆ n : τ →₀ ℕ, v (g.coeff n) := by
  rw [rename_mul_rename_eq_rename_sumElim,
    iSup_coeff_rename_of_injective (sumElim_injective_of_disjoint hu hw hd),
    iSup_coeff_rename_inl_mul_rename_inr]

end LocalFactor

section Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

/-- **Bombieri–Gubler, Proposition 1.6.2.** The height of a product of polynomials in disjoint
sets of variables is the product of the heights, exactly. -/
theorem mulHeight_rename_inl_mul_rename_inr {f : MvPolynomial σ K} {g : MvPolynomial τ K}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (rename Sum.inl f * rename Sum.inr g).mulHeight = f.mulHeight * g.mulHeight := by
  change Finsupp.mulHeight (rename Sum.inl f * rename Sum.inr g).coeff
    = Finsupp.mulHeight f.coeff * Finsupp.mulHeight g.coeff
  exact Finsupp.mulHeight_eq_mulHeight_mul_mulHeight
    (e := fun p : (σ →₀ ℕ) × (τ →₀ ℕ) ↦ Finsupp.sumElim p.1 p.2) Finsupp.sumElim_injective
    (fun p ↦ coeff_sumElim_rename_mul_rename f g p.1 p.2)
    (fun c hc ↦ absurd (Finsupp.sumElim_surjective c) (by simpa using hc))
    (coeff_ne_zero_of_ne_zero hf) (coeff_ne_zero_of_ne_zero hg)

/-- The logarithmic form of `MvPolynomial.mulHeight_rename_inl_mul_rename_inr`: the identity
`h(U · V) = h(U) + h(V)` that Roth's lemma uses. -/
theorem logHeight_rename_inl_mul_rename_inr {f : MvPolynomial σ K} {g : MvPolynomial τ K}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (rename Sum.inl f * rename Sum.inr g).logHeight = f.logHeight + g.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    mulHeight_rename_inl_mul_rename_inr hf hg,
    Real.log_mul (mulHeight_ne_zero f) (mulHeight_ne_zero g)]

/-- **Renaming the variables injectively leaves the height alone.** -/
theorem mulHeight_rename_of_injective {e : σ → τ} (he : Function.Injective e)
    (P : MvPolynomial σ K) : (rename e P).mulHeight = P.mulHeight := by
  have hinj : Function.Injective fun m : P.coeff.support ↦ Finsupp.mapDomain e m.val :=
    fun m n h ↦ Subtype.ext (Finsupp.mapDomain_injective he h)
  have hcov : ∀ d ∈ (rename e P).coeff.support,
      d ∈ Set.range fun m : P.coeff.support ↦ Finsupp.mapDomain e m.val := by
    intro d hd
    obtain ⟨u, hu, hu0⟩ := coeff_rename_ne_zero e P d (Finsupp.mem_support_iff.mp hd)
    exact ⟨⟨u, Finsupp.mem_support_iff.mpr hu0⟩, hu⟩
  have hfun : (fun m : P.coeff.support ↦ (rename e P).coeff (Finsupp.mapDomain e m.val))
      = fun m : P.coeff.support ↦ P.coeff m.val :=
    funext fun m ↦ coeff_rename_mapDomain e he P m.val
  change Finsupp.mulHeight (rename e P).coeff = Finsupp.mulHeight P.coeff
  rw [Finsupp.mulHeight_eq_mulHeight_comp _ _ hinj hcov, hfun,
    Finsupp.mulHeight_eq_mulHeight_subtype P.coeff (Finset.Subset.refl _)]

/-- The logarithmic form of `MvPolynomial.mulHeight_rename_of_injective`. -/
theorem logHeight_rename_of_injective {e : σ → τ} (he : Function.Injective e)
    (P : MvPolynomial σ K) : (rename e P).logHeight = P.logHeight :=
  congrArg Real.log (mulHeight_rename_of_injective he P)

/-- **The form Layer 2.7 consumes.** Two polynomials embedded into one set of variables along
injections with disjoint ranges have the product of their heights. -/
theorem mulHeight_rename_mul_rename_of_disjoint {u : σ → υ} {w : τ → υ}
    (hu : Function.Injective u) (hw : Function.Injective w)
    (hd : Disjoint (Set.range u) (Set.range w)) {f : MvPolynomial σ K} {g : MvPolynomial τ K}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (rename u f * rename w g).mulHeight = f.mulHeight * g.mulHeight := by
  rw [rename_mul_rename_eq_rename_sumElim,
    mulHeight_rename_of_injective (sumElim_injective_of_disjoint hu hw hd),
    mulHeight_rename_inl_mul_rename_inr hf hg]

/-- The logarithmic form of `MvPolynomial.mulHeight_rename_mul_rename_of_disjoint`. -/
theorem logHeight_rename_mul_rename_of_disjoint {u : σ → υ} {w : τ → υ}
    (hu : Function.Injective u) (hw : Function.Injective w)
    (hd : Disjoint (Set.range u) (Set.range w)) {f : MvPolynomial σ K} {g : MvPolynomial τ K}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (rename u f * rename w g).logHeight = f.logHeight + g.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    mulHeight_rename_mul_rename_of_disjoint hu hw hd hf hg,
    Real.log_mul (mulHeight_ne_zero f) (mulHeight_ne_zero g)]

end Height

end MvPolynomial

/-!
### Acceptance criteria

The tests the roadmap pins for this layer: the coefficient identity, the exactness of the height
identity at a numerical instance, and the two hypotheses that are not decoration.
-/

section Examples

open Height MvPolynomial

/-- The zero exponent is not the exponent of `x`. -/
private theorem zero_ne_single_one : (0 : Unit →₀ ℕ) ≠ Finsupp.single () 1 :=
  fun h ↦ by simpa using h.symm

/-- Over `ℚ`, the one-variable polynomial `x + a` has the height of `a`. The tests below need a
polynomial whose height is not the junk value `1`. -/
private theorem mulHeight_X_add_C_unit (a : ℚ) :
    (X () + C a : MvPolynomial Unit ℚ).mulHeight = Height.mulHeight₁ a := by
  have h01 := zero_ne_single_one
  have hinj : Function.Injective (![0, Finsupp.single () 1] : Fin 2 → (Unit →₀ ℕ)) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  have hcov : ∀ k ∈ (X () + C a : MvPolynomial Unit ℚ).coeff.support,
      k ∈ Set.range (![0, Finsupp.single () 1] : Fin 2 → (Unit →₀ ℕ)) := by
    intro k hk
    by_cases h0 : (0 : Unit →₀ ℕ) = k
    · exact ⟨0, by simp [h0]⟩
    by_cases h1 : (Finsupp.single () 1 : Unit →₀ ℕ) = k
    · exact ⟨1, by simp [h1]⟩
    · exact absurd (by simp [coeff_X, coeff_C, h0, h1]) (Finsupp.mem_support_iff.mp hk)
  have hfun : (fun i : Fin 2 ↦ (X () + C a : MvPolynomial Unit ℚ).coeff
      (![0, Finsupp.single () 1] i)) = ![a, 1] := by
    funext i
    fin_cases i <;> simp [coeff_X, coeff_C, h01, Ne.symm h01]
  change Finsupp.mulHeight (X () + C a : MvPolynomial Unit ℚ).coeff = Height.mulHeight₁ a
  rw [Finsupp.mulHeight_eq_mulHeight_comp _ _ hinj hcov, hfun,
    ← Height.mulHeight₁_eq_mulHeight]

/-- **Acceptance test: the coefficient identity.** -/
example {σ τ R : Type*} [CommSemiring R] (f : MvPolynomial σ R) (g : MvPolynomial τ R)
    (m : σ →₀ ℕ) (n : τ →₀ ℕ) :
    (rename Sum.inl f * rename Sum.inr g).coeff (Finsupp.sumElim m n) = f.coeff m * g.coeff n :=
  coeff_sumElim_rename_mul_rename f g m n

/-- **Acceptance test: at every place, with no hypothesis at all.** -/
example {σ τ K : Type*} [Field K] (f : MvPolynomial σ K) (g : MvPolynomial τ K)
    (v : AbsoluteValue K ℝ) :
    (⨆ k : σ ⊕ τ →₀ ℕ, v ((rename Sum.inl f * rename Sum.inr g).coeff k))
      = (⨆ m : σ →₀ ℕ, v (f.coeff m)) * ⨆ n : τ →₀ ℕ, v (g.coeff n) :=
  iSup_coeff_rename_inl_mul_rename_inr f g v

/-- **Acceptance test: Proposition 1.6.2 itself.** -/
example {σ τ K : Type*} [Field K] [AdmissibleAbsValues K] {f : MvPolynomial σ K}
    {g : MvPolynomial τ K} (hf : f ≠ 0) (hg : g ≠ 0) :
    (rename Sum.inl f * rename Sum.inr g).mulHeight = f.mulHeight * g.mulHeight :=
  mulHeight_rename_inl_mul_rename_inr hf hg

/-- **Acceptance test, numerical.** Over `ℚ`, `(x + 2)(y + 3)` in two disjoint variables has
height `6`, which is `2 * 3` on the nose. Compare `ArithmeticHeights/Gelfond.lean`, where the same
product in *one* variable is allowed a factor `2 ^ (deg p + deg q)`. -/
example : ((rename Sum.inl (X () + C 2 : MvPolynomial Unit ℚ)) *
    rename Sum.inr (X () + C 3 : MvPolynomial Unit ℚ)).mulHeight = 6 := by
  have h2 : (X () + C 2 : MvPolynomial Unit ℚ).mulHeight = 2 := by
    rw [mulHeight_X_add_C_unit]
    simpa using Rat.mulHeight₁_natCast 2
  have h3 : (X () + C 3 : MvPolynomial Unit ℚ).mulHeight = 3 := by
    rw [mulHeight_X_add_C_unit]
    simpa using Rat.mulHeight₁_natCast 3
  have hne2 : (X () + C 2 : MvPolynomial Unit ℚ) ≠ 0 := by
    intro h
    rw [h, MvPolynomial.mulHeight_zero] at h2
    norm_num at h2
  have hne3 : (X () + C 3 : MvPolynomial Unit ℚ) ≠ 0 := by
    intro h
    rw [h, MvPolynomial.mulHeight_zero] at h3
    norm_num at h3
  rw [mulHeight_rename_inl_mul_rename_inr hne2 hne3, h2, h3]
  norm_num

/-- **Rejection test: the nonvanishing hypotheses are not decoration.** At `f = 0` the left side
of Proposition 1.6.2 is the junk value `1` and the right side is the height of `g`, here `2`. The
*local* identity is unaffected — it reads `0 = 0 * 2` — which is why only the height statement
carries the hypotheses. -/
example : ((rename Sum.inl (0 : MvPolynomial Unit ℚ)) *
      rename Sum.inr (X () + C 2 : MvPolynomial Unit ℚ)).mulHeight = 1 ∧
    (0 : MvPolynomial Unit ℚ).mulHeight * (X () + C 2 : MvPolynomial Unit ℚ).mulHeight = 2 := by
  refine ⟨by rw [map_zero, zero_mul, MvPolynomial.mulHeight_zero], ?_⟩
  rw [MvPolynomial.mulHeight_zero, one_mul, mulHeight_X_add_C_unit]
  simpa using Rat.mulHeight₁_natCast 2

/-- **Rejection test: the variables must be disjoint.** In one variable the coefficients of a
product are *sums* over the antidiagonal, not single products: `(x + 1) ^ 2` has middle
coefficient `2`, while `coeff (single () 1)` of each factor is `1`. This is the whole reason the
exact identity is restricted to disjoint variable sets, and what it costs in height is the
rejection test of `ArithmeticHeights/Polynomial.lean`: `x + 1` has height `1` over `ℚ` and its
square has height `2`. -/
example : ((X () + 1 : MvPolynomial Unit ℚ) * (X () + 1)).coeff (Finsupp.single () 1) = 2 ∧
    (X () + 1 : MvPolynomial Unit ℚ).coeff (Finsupp.single () 1) *
      (X () + 1 : MvPolynomial Unit ℚ).coeff (Finsupp.single () 1) = 1 := by
  have h01 := zero_ne_single_one
  have h21 : (Finsupp.single () 2 : Unit →₀ ℕ) ≠ Finsupp.single () 1 := by
    intro h
    have h' := congrArg (fun t : Unit →₀ ℕ ↦ t ()) h
    simp at h'
  refine ⟨?_, by simp [coeff_X, coeff_one, h01]⟩
  have h : (X () + 1 : MvPolynomial Unit ℚ) * (X () + 1)
      = monomial (Finsupp.single () 2) 1 + (X () + X ()) + 1 := by
    rw [← X_pow_eq_monomial]
    ring
  rw [h]
  simp [coeff_monomial, coeff_X, coeff_one, h01, h21]
  norm_num

end Examples

end

end
end Upstream55

-- Upstream file ArithmeticHeights/GaussLemma.lean
section Upstream56
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






/-!
# Gauss's lemma for heights

At a nonarchimedean absolute value the local factor of the height of a polynomial — the supremum
of the absolute values of its coefficients — is exactly multiplicative:
`⨆ n, v ((p * q).coeff n) = (⨆ n, v (p.coeff n)) * ⨆ n, v (q.coeff n)`. This is Gauss's lemma,
and it is the only place in the theory where the ultrametric inequality is used sharply. Its
consequence for the height itself is that the discrepancy between `mulHeight (p * q)` and
`mulHeight p * mulHeight q` is *purely archimedean*: a bound on the local factors at the
archimedean places alone already bounds the height of the product, with the exponent
`Height.totalWeight K`. Supplying that archimedean bound is Gelfond's inequality, Layer 2.3;
this file supplies everything else.

## Main results

* `Polynomial.iSup_coeff_mul` and `MvPolynomial.iSup_coeff_mul`: **Gauss's lemma**, the
  multiplicativity of the local factor at a nonarchimedean absolute value.
* `Finsupp.mulHeight_le_of_forall_iSup_le` and
  `Finsupp.mulHeight_mul_mulHeight_le_of_forall_le_iSup`: the transport, in both directions. A
  comparison of local factors that is an *equality* at the nonarchimedean places and holds up to
  a factor `C` at the archimedean ones compares the heights up to `C ^ totalWeight K`.
* `Polynomial.mulHeight_mul_le_of_forall_iSup_le` and
  `Polynomial.mulHeight_mul_mulHeight_le_of_forall_le_iSup`, with their `MvPolynomial` forms: the
  same statement for polynomials, with Gauss's lemma already discharging the nonarchimedean half.
  This is the shape Layer 2.3 instantiates at `C = 2 ^ (natDegree p + natDegree q)`.
* `Polynomial.mulHeight_mul` and `MvPolynomial.mulHeight_mul`: the height of a product is the
  product of the heights when there are no archimedean places at all.
* `Polynomial.iSup_coeff_eq_gaussNorm`: the local factor is Mathlib's Gauss norm at `c = 1`, and
  `Polynomial.iSup_coeff_eq_iSup_fin`: it is the supremum over `Fin (natDegree p + 1)`, the local
  form of `Polynomial.mulHeight_eq_mulHeight_coeff`.
* `Finsupp.exists_min_eq_iSup_apply`: the supremum of `v ∘ x` is attained, and attained at an
  index minimal for any given linear order. This is what the multivariate Gauss lemma needs.

Every multiplicative statement is accompanied by its logarithmic form.

## Implementation notes

The univariate half is Mathlib's: `Polynomial.gaussNorm_mul` is Gauss's lemma, and all that is
missing is the identification of the local factor `⨆ n : ℕ, v (p.coeff n)` with
`Polynomial.gaussNorm v 1 p`, which is `Polynomial.iSup_coeff_eq_gaussNorm`.

The multivariate half is not. Mathlib has `MvPowerSeries.gaussNorm_mul_eq_mul`, but it takes as a
hypothesis exactly the hard part — the existence of a pair of exponents `i`, `j` dominating the
antidiagonal of `i + j` — and nothing supplies it. Producing it needs a linear order on
`σ →₀ ℕ` compatible with addition, so that "the least exponent among those where `v (coeff ·)` is
largest" makes sense. Mathlib's `MonomialOrder` is *not* usable: its only construction is
`MonomialOrder.lex`, which requires `[WellFoundedGT σ]` — false already for `σ = ℕ` — and the
structure demands a well-founded order, which the argument does not need. What it needs is only
`Lex (σ →₀ ℕ)`, a `LinearOrder` and an `IsOrderedCancelAddMonoid` for every `[LinearOrder σ]`; and
any `σ` carries a linear order classically. The minimum is taken over a *finite* set — the set of
exponents realising the supremum, a subset of the support — so no well-foundedness is involved.

The transport from local factors to heights goes through
`Height.mulHeight_fun_mul_eq`, the Segre relation, applied to the multiplication table
`fun a ↦ x a.1 * y a.2` on `x.support × y.support`. That lemma already contains the splitting of
the nonarchimedean `finprod` over a product, which is otherwise unavailable here: Mathlib's
`Height.hasFiniteMulSupport_iSup_nonarchAbsVal` is `private` and assumes a finite index type,
while the index type of a polynomial's coefficients is `ℕ`.

The junk value `mulHeight 0 = 1` makes the two directions asymmetric. The upper bound holds with
no hypotheses; the lower bound is false at `p = 0` — over `ℚ`, `mulHeight 0 * mulHeight (X - 100)`
is `100` while `mulHeight (0 * (X - 100))` is `1` — so `p ≠ 0` and `q ≠ 0` are not removable
there. Both are among the examples at the end of the file.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Lemma 1.6.3. M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*, Springer
(2000), §B.7.

This is Layer 2.2 of the `ArithmeticHeights` roadmap.
-/

section

namespace Finsupp

open Height AdmissibleAbsValues

variable {K : Type*} [Field K] {α β γ : Type*}

/-!
### The supremum of an absolute value on a finitely supported function

The supremum is attained, and can be taken at an index minimal for any prescribed linear order.
This is the ingredient the multivariate Gauss lemma needs: the "leading" exponent of a polynomial
for Gauss's lemma is not the one of largest degree, but the least one among those of largest
coefficient.
-/

/-- The supremum of `v ∘ x` over the index type is attained, and is attained at an index that is
minimal for a prescribed order: all indices strictly below it give a strictly smaller value. -/
lemma exists_min_eq_iSup_apply {δ : Type*} [LinearOrder δ] (f : α → δ) {x : α →₀ K} (hx : x ≠ 0)
    (v : AbsoluteValue K ℝ) :
    ∃ i, v (x i) = (⨆ m : α, v (x m)) ∧ ∀ a, f a < f i → v (x a) < ⨆ m : α, v (x m) := by
  classical
  obtain ⟨i₁, hi₁⟩ := Finsupp.support_nonempty_iff.mpr hx
  have hpos : 0 < ⨆ m : α, v (x m) :=
    lt_of_lt_of_le (v.pos (Finsupp.mem_support_iff.mp hi₁))
      (le_ciSup (bddAbove_range_apply x v) i₁)
  have hne : Nonempty x.support := ⟨⟨i₁, hi₁⟩⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i : x.support, v (x i.val) = ⨆ i : x.support, v (x i.val) :=
    exists_eq_ciSup_of_finite
  have hSne : (x.support.filter fun m ↦ v (x m) = ⨆ m : α, v (x m)).Nonempty :=
    ⟨i₀.val, by simp [i₀.prop, hi₀, iSup_apply_eq_iSup_support x]⟩
  obtain ⟨i, hiS, hmin⟩ := Finset.exists_min_image _ f hSne
  refine ⟨i, (Finset.mem_filter.mp hiS).2, fun a ha ↦ ?_⟩
  rcases eq_or_lt_of_le (le_ciSup (bddAbove_range_apply x v) a) with h | h
  · refine absurd (hmin a (Finset.mem_filter.mpr ⟨?_, h⟩)) ha.not_ge
    refine Finsupp.mem_support_iff.mpr fun hc ↦ ?_
    rw [hc, map_zero] at h
    exact hpos.ne h
  · exact h

/-!
### Transport from local factors to heights

A comparison of local factors that is an equality at every nonarchimedean absolute value and
holds up to a constant `C` at every archimedean one compares the heights up to
`C ^ Height.totalWeight K`. Nothing here is special to polynomials.
-/

variable [AdmissibleAbsValues K]

private lemma prod_le_prod_of_forall {F G : AbsoluteValue K ℝ → ℝ} {C : ℝ}
    (hF : ∀ v, 0 ≤ F v) (hG : ∀ v, 0 ≤ G v)
    (harch : ∀ v ∈ archAbsVal (K := K), G v ≤ C * F v)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), G v = F v) :
    (archAbsVal.map G).prod * ∏ᶠ v : nonarchAbsVal (K := K), G v.val
      ≤ C ^ totalWeight K * ((archAbsVal.map F).prod * ∏ᶠ v : nonarchAbsVal (K := K), F v.val) := by
  have hfin : ∏ᶠ v : nonarchAbsVal (K := K), G v.val = ∏ᶠ v : nonarchAbsVal (K := K), F v.val :=
    finprod_congr fun v ↦ hnon v.val v.prop
  have harch' : (archAbsVal.map G).prod ≤ C ^ totalWeight K * (archAbsVal.map F).prod := by
    calc (archAbsVal.map G).prod
        ≤ (archAbsVal.map fun v ↦ C * F v).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun v _ ↦ hG v) harch
      _ = (archAbsVal.map fun _ : AbsoluteValue K ℝ ↦ C).prod * (archAbsVal.map F).prod :=
          Multiset.prod_map_mul
      _ = C ^ totalWeight K * (archAbsVal.map F).prod := by
          rw [Multiset.map_const', Multiset.prod_replicate]
          rfl
  rw [hfin, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right harch' (finprod_nonneg fun v ↦ hF v.val)

omit [AdmissibleAbsValues K] in
private lemma iSup_fun_mul_eq (x : α →₀ K) (y : β →₀ K) (v : AbsoluteValue K ℝ) :
    (⨆ a : x.support × y.support, v (x a.1.val * y a.2.val))
      = (⨆ i : α, v (x i)) * ⨆ i : β, v (y i) := by
  rw [Real.iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg v (fun i : x.support ↦ x i.val)
    (fun i : y.support ↦ y i.val), ← iSup_apply_eq_iSup_support x v,
    ← iSup_apply_eq_iSup_support y v]

omit [AdmissibleAbsValues K] in
private lemma ne_zero_restrict {x : α →₀ K} (hx : x ≠ 0) : (fun i : x.support ↦ x i.val) ≠ 0 := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
  exact Function.ne_iff.mpr ⟨⟨i, hi⟩, Finsupp.mem_support_iff.mp hi⟩

omit [AdmissibleAbsValues K] in
private lemma ne_zero_table {x : α →₀ K} {y : β →₀ K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (fun a : x.support × y.support ↦ x a.1.val * y a.2.val) ≠ 0 := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hy
  exact Function.ne_iff.mpr ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩,
    mul_ne_zero (Finsupp.mem_support_iff.mp hi) (Finsupp.mem_support_iff.mp hj)⟩

/-- **The loss is purely archimedean, upper half.** If the local factor of `z` is at most `C`
times the product of those of `x` and `y` at every archimedean absolute value, and is *equal* to
it at every nonarchimedean one, then the height of `z` is at most `C ^ totalWeight K` times the
product of the heights. -/
theorem mulHeight_le_of_forall_iSup_le {x : α →₀ K} {y : β →₀ K} {z : γ →₀ K} {C : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (harch : ∀ v ∈ archAbsVal (K := K),
      (⨆ i : γ, v (z i)) ≤ C * ((⨆ i : α, v (x i)) * ⨆ i : β, v (y i)))
    (hnon : ∀ v ∈ nonarchAbsVal (K := K),
      (⨆ i : γ, v (z i)) = (⨆ i : α, v (x i)) * ⨆ i : β, v (y i)) :
    z.mulHeight ≤ C ^ totalWeight K * (x.mulHeight * y.mulHeight) := by
  have hzc : ⇑z ≠ 0 := fun h ↦ hz (DFunLike.coe_injective h)
  rw [← Finsupp.mulHeight_coe_eq z, Height.mulHeight_eq hzc, Finsupp.mulHeight, Finsupp.mulHeight,
    ← Height.mulHeight_fun_mul_eq (ne_zero_restrict hx) (ne_zero_restrict hy),
    Height.mulHeight_eq (ne_zero_table hx hy)]
  simp only [iSup_fun_mul_eq x y]
  exact prod_le_prod_of_forall
    (fun v ↦ mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _)
      (Real.iSup_nonneg fun _ ↦ v.nonneg _))
    (fun v ↦ Real.iSup_nonneg fun _ ↦ v.nonneg _) harch hnon

/-- **The loss is purely archimedean, lower half.** The companion of
`Finsupp.mulHeight_le_of_forall_iSup_le`, bounding the product of the heights by the height of
the object whose local factors they multiply to. -/
theorem mulHeight_mul_mulHeight_le_of_forall_le_iSup {x : α →₀ K} {y : β →₀ K} {z : γ →₀ K}
    {C : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (harch : ∀ v ∈ archAbsVal (K := K),
      ((⨆ i : α, v (x i)) * ⨆ i : β, v (y i)) ≤ C * ⨆ i : γ, v (z i))
    (hnon : ∀ v ∈ nonarchAbsVal (K := K),
      (⨆ i : γ, v (z i)) = (⨆ i : α, v (x i)) * ⨆ i : β, v (y i)) :
    x.mulHeight * y.mulHeight ≤ C ^ totalWeight K * z.mulHeight := by
  have hzc : ⇑z ≠ 0 := fun h ↦ hz (DFunLike.coe_injective h)
  rw [← Finsupp.mulHeight_coe_eq z, Height.mulHeight_eq hzc, Finsupp.mulHeight, Finsupp.mulHeight,
    ← Height.mulHeight_fun_mul_eq (ne_zero_restrict hx) (ne_zero_restrict hy),
    Height.mulHeight_eq (ne_zero_table hx hy)]
  simp only [iSup_fun_mul_eq x y]
  exact prod_le_prod_of_forall (fun v ↦ Real.iSup_nonneg fun _ ↦ v.nonneg _)
    (fun v ↦ mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _)
      (Real.iSup_nonneg fun _ ↦ v.nonneg _)) harch fun v hv ↦ (hnon v hv).symm

end Finsupp

namespace Polynomial

open Height AdmissibleAbsValues

section LocalFactor

variable {K : Type*} [Field K]

/-!
### Gauss's lemma, univariate

The local factor of the height at an absolute value `v` is Mathlib's Gauss norm at `c = 1`, and
Gauss's lemma is `Polynomial.gaussNorm_mul`.
-/

/-- The local factor of the height at `v` is Mathlib's Gauss norm at `c = 1`. -/
theorem iSup_coeff_eq_gaussNorm (v : AbsoluteValue K ℝ) (p : K[X]) :
    (⨆ n : ℕ, v (p.coeff n)) = p.gaussNorm v 1 := by
  rw [← Polynomial.gaussNorm_coe_powerSeries v p zero_le_one, PowerSeries.gaussNorm_eq]
  simp

/-- The local factor only sees the coefficients up to the degree: it is the supremum over
`Fin (natDegree p + 1)`, the local form of `Polynomial.mulHeight_eq_mulHeight_coeff`. -/
theorem iSup_coeff_eq_iSup_fin (v : AbsoluteValue K ℝ) (p : K[X]) :
    (⨆ n : ℕ, v (p.coeff n)) = ⨆ i : Fin (p.natDegree + 1), v (p.coeff i.val) := by
  refine le_antisymm (Real.iSup_le (fun n ↦ ?_) (Real.iSup_nonneg fun _ ↦ v.nonneg _))
    (Real.iSup_le (fun i ↦ le_ciSup (Finsupp.bddAbove_range_apply p.coeff v) i.val)
      (Real.iSup_nonneg fun _ ↦ v.nonneg _))
  rcases le_or_gt n p.natDegree with h | h
  · exact Finite.le_ciSup_of_le (⟨n, Nat.lt_succ_of_le h⟩ : Fin (p.natDegree + 1)) le_rfl
  · rw [p.coeff_eq_zero_of_natDegree_lt h, map_zero]
    exact Real.iSup_nonneg fun _ ↦ v.nonneg _

/-- The local factor of a nonzero polynomial is positive. -/
theorem iSup_coeff_pos {v : AbsoluteValue K ℝ} {p : K[X]} (hp : p ≠ 0) :
    0 < ⨆ n : ℕ, v (p.coeff n) := by
  obtain ⟨n, hn⟩ := Polynomial.support_nonempty.mpr hp
  exact lt_of_lt_of_le (v.pos (Polynomial.mem_support_iff.mp hn))
    (le_ciSup (Finsupp.bddAbove_range_apply p.coeff v) n)

/-- **Gauss's lemma for heights** (Bombieri–Gubler, Lemma 1.6.3; Hindry–Silverman, §B.7). At a
nonarchimedean absolute value the local factor of the height is exactly multiplicative. This is
the only place in the theory where the ultrametric inequality is used sharply, and it is what
makes the loss in Gelfond's inequality purely archimedean. -/
theorem iSup_coeff_mul {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (p q : K[X]) :
    (⨆ n : ℕ, v ((p * q).coeff n)) = (⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n) := by
  simp only [iSup_coeff_eq_gaussNorm]
  exact Polynomial.gaussNorm_mul hv one_pos p q

/-- The logarithmic form of Gauss's lemma: the local log-factors add. -/
theorem log_iSup_coeff_mul {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) {p q : K[X]}
    (hp : p ≠ 0) (hq : q ≠ 0) :
    Real.log (⨆ n : ℕ, v ((p * q).coeff n))
      = Real.log (⨆ n : ℕ, v (p.coeff n)) + Real.log (⨆ n : ℕ, v (q.coeff n)) := by
  rw [iSup_coeff_mul hv, Real.log_mul (iSup_coeff_pos hp).ne' (iSup_coeff_pos hq).ne']

end LocalFactor

section Heights

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

/-!
### From Gauss's lemma to the height of a product

Gauss's lemma discharges the nonarchimedean half of the transport lemmas of the first section.
What remains is a hypothesis at the archimedean places only; Layer 2.3 supplies it with
`C = 2 ^ (natDegree p + natDegree q)`.
-/

omit [AdmissibleAbsValues K] in
private lemma coeff_ne_zero {p : K[X]} (hp : p ≠ 0) : p.coeff ≠ 0 :=
  Finsupp.support_nonempty_iff.mp (Polynomial.support_nonempty.mpr hp)

/-- **The height of a product, upper half.** A bound on the local factors at the *archimedean*
absolute values alone bounds the height of `p * q`: Gauss's lemma makes the nonarchimedean
contribution exact. No nonvanishing hypothesis is needed — at `p = 0` both sides are governed by
the junk value. -/
theorem mulHeight_mul_le_of_forall_iSup_le {p q : K[X]} {C : ℝ} (hC : 1 ≤ C)
    (harch : ∀ v ∈ archAbsVal (K := K),
      (⨆ n : ℕ, v ((p * q).coeff n)) ≤ C * ((⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n))) :
    (p * q).mulHeight ≤ C ^ totalWeight K * (p.mulHeight * q.mulHeight) := by
  have hCw : (1 : ℝ) ≤ C ^ totalWeight K := one_le_pow₀ hC
  rcases eq_or_ne p 0 with rfl | hp
  · rw [zero_mul, Polynomial.mulHeight_zero, one_mul]
    exact one_le_mul_of_one_le_of_one_le hCw q.one_le_mulHeight
  rcases eq_or_ne q 0 with rfl | hq
  · rw [mul_zero, Polynomial.mulHeight_zero, mul_one]
    exact one_le_mul_of_one_le_of_one_le hCw p.one_le_mulHeight
  exact Finsupp.mulHeight_le_of_forall_iSup_le (coeff_ne_zero hp) (coeff_ne_zero hq)
    (coeff_ne_zero (mul_ne_zero hp hq)) harch
    fun v hv ↦ iSup_coeff_mul (AdmissibleAbsValues.isNonarchimedean v hv) p q

/-- The logarithmic form of `Polynomial.mulHeight_mul_le_of_forall_iSup_le`. -/
theorem logHeight_mul_le_of_forall_iSup_le {p q : K[X]} {C : ℝ} (hC : 1 ≤ C)
    (harch : ∀ v ∈ archAbsVal (K := K),
      (⨆ n : ℕ, v ((p * q).coeff n)) ≤ C * ((⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n))) :
    (p * q).logHeight ≤ totalWeight K * Real.log C + (p.logHeight + q.logHeight) := by
  have hC₀ : (0 : ℝ) < C := lt_of_lt_of_le zero_lt_one hC
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    ← Real.log_pow, ← Real.log_mul (mulHeight_ne_zero p) (mulHeight_ne_zero q),
    ← Real.log_mul (pow_ne_zero _ hC₀.ne')
      (mul_ne_zero (mulHeight_ne_zero p) (mulHeight_ne_zero q))]
  exact Real.log_le_log (mulHeight_pos _) (mulHeight_mul_le_of_forall_iSup_le hC harch)

/-- **The height of a product, lower half.** The junk value makes the nonvanishing hypotheses
necessary here: over `ℚ`, `mulHeight 0 * mulHeight (X - C 100) = 100` while
`mulHeight (0 * (X - C 100)) = 1`. -/
theorem mulHeight_mul_mulHeight_le_of_forall_le_iSup {p q : K[X]} {C : ℝ} (hp : p ≠ 0)
    (hq : q ≠ 0)
    (harch : ∀ v ∈ archAbsVal (K := K),
      ((⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n)) ≤ C * ⨆ n : ℕ, v ((p * q).coeff n)) :
    p.mulHeight * q.mulHeight ≤ C ^ totalWeight K * (p * q).mulHeight :=
  Finsupp.mulHeight_mul_mulHeight_le_of_forall_le_iSup (coeff_ne_zero hp) (coeff_ne_zero hq)
    (coeff_ne_zero (mul_ne_zero hp hq)) harch
    fun v hv ↦ iSup_coeff_mul (AdmissibleAbsValues.isNonarchimedean v hv) p q

/-- The logarithmic form of `Polynomial.mulHeight_mul_mulHeight_le_of_forall_le_iSup`. -/
theorem logHeight_add_logHeight_le_of_forall_le_iSup {p q : K[X]} {C : ℝ} (hC : 0 < C)
    (hp : p ≠ 0) (hq : q ≠ 0)
    (harch : ∀ v ∈ archAbsVal (K := K),
      ((⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n)) ≤ C * ⨆ n : ℕ, v ((p * q).coeff n)) :
    p.logHeight + q.logHeight ≤ totalWeight K * Real.log C + (p * q).logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    ← Real.log_pow, ← Real.log_mul (mulHeight_ne_zero p) (mulHeight_ne_zero q),
    ← Real.log_mul (pow_ne_zero _ hC.ne') (mulHeight_ne_zero (p * q))]
  exact Real.log_le_log (mul_pos (mulHeight_pos p) (mulHeight_pos q))
    (mulHeight_mul_mulHeight_le_of_forall_le_iSup hp hq harch)

/-- **The height of a product is the product of the heights when there are no archimedean
places.** Gauss's lemma is then the whole story, and there is no loss at all. Over a number field
`totalWeight K = [K : ℚ] ≠ 0`, so this is a statement about function fields. -/
theorem mulHeight_mul (h : totalWeight K = 0) {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).mulHeight = p.mulHeight * q.mulHeight := by
  have harch : archAbsVal (K := K) = 0 := Multiset.card_eq_zero.mp h
  refine le_antisymm ?_ ?_
  · simpa [h] using mulHeight_mul_le_of_forall_iSup_le (C := 1) le_rfl (by simp [harch])
  · simpa [h] using
      mulHeight_mul_mulHeight_le_of_forall_le_iSup (C := 1) hp hq (by simp [harch])

/-- The logarithmic form of `Polynomial.mulHeight_mul`. -/
theorem logHeight_mul (h : totalWeight K = 0) {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).logHeight = p.logHeight + q.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    mulHeight_mul h hp hq, Real.log_mul (mulHeight_ne_zero p) (mulHeight_ne_zero q)]

end Heights

end Polynomial

namespace MvPolynomial

open Height AdmissibleAbsValues

section LocalFactor

variable {K : Type*} [Field K] {σ : Type*}

/-!
### Gauss's lemma, multivariate

Mathlib has no multivariate Gauss's lemma: `MvPowerSeries.gaussNorm_mul_eq_mul` assumes the
existence of a dominant pair of exponents, which is the whole content. It is produced here from
the lexicographic order on `σ →₀ ℕ`, which needs only a linear order on `σ` — available
classically for any `σ` — and none of the well-foundedness that `MonomialOrder` demands.
-/

omit [Field K] in
private lemma coeff_ne_zero [CommSemiring K] {p : MvPolynomial σ K} (hp : p ≠ 0) :
    p.coeff ≠ 0 :=
  Finsupp.support_nonempty_iff.mp (MvPolynomial.support_nonempty.mpr hp)

/-- The local factor of a nonzero polynomial is positive. -/
theorem iSup_coeff_pos {v : AbsoluteValue K ℝ} {p : MvPolynomial σ K} (hp : p ≠ 0) :
    0 < ⨆ m : σ →₀ ℕ, v (p.coeff m) := by
  obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.mpr (coeff_ne_zero hp)
  exact lt_of_lt_of_le (v.pos (Finsupp.mem_support_iff.mp hm))
    (le_ciSup (Finsupp.bddAbove_range_apply p.coeff v) m)

private lemma iSup_coeff_mul_le {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (p q : MvPolynomial σ K) :
    (⨆ m : σ →₀ ℕ, v ((p * q).coeff m))
      ≤ (⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m) := by
  classical
  have hbp := Finsupp.bddAbove_range_apply p.coeff v
  have hbq := Finsupp.bddAbove_range_apply q.coeff v
  have hnp : (0 : ℝ) ≤ ⨆ m : σ →₀ ℕ, v (p.coeff m) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hnq : (0 : ℝ) ≤ ⨆ m : σ →₀ ℕ, v (q.coeff m) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  refine Real.iSup_le (fun m ↦ ?_) (by positivity)
  rw [MvPolynomial.coeff_mul]
  refine hv.apply_sum_le.trans (Real.iSup_le ?_ (by positivity))
  rintro ⟨⟨a, b⟩, hab⟩
  rw [map_mul]
  exact mul_le_mul (le_ciSup hbp a) (le_ciSup hbq b) (v.nonneg _) hnp

private lemma le_iSup_coeff_mul [LinearOrder σ] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {p q : MvPolynomial σ K} (hp : p ≠ 0) (hq : q ≠ 0) :
    (⨆ m : σ →₀ ℕ, v (p.coeff m)) * (⨆ m : σ →₀ ℕ, v (q.coeff m))
      ≤ ⨆ m : σ →₀ ℕ, v ((p * q).coeff m) := by
  classical
  have hbp := Finsupp.bddAbove_range_apply p.coeff v
  have hbq := Finsupp.bddAbove_range_apply q.coeff v
  have hbpq := Finsupp.bddAbove_range_apply (p * q).coeff v
  obtain ⟨i, hi, hilt⟩ :=
    Finsupp.exists_min_eq_iSup_apply (toLex : (σ →₀ ℕ) → Lex (σ →₀ ℕ)) (coeff_ne_zero hp) v
  obtain ⟨j, hj, hjlt⟩ :=
    Finsupp.exists_min_eq_iSup_apply (toLex : (σ →₀ ℕ) → Lex (σ →₀ ℕ)) (coeff_ne_zero hq) v
  have key : v ((p * q).coeff (i + j)) = v (p.coeff i * q.coeff j) := by
    rw [MvPolynomial.coeff_mul]
    refine hv.apply_sum_eq_of_lt (fun x : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ p.coeff x.1 * q.coeff x.2)
      v.map_neg (k := (i, j)) (Finset.mem_antidiagonal.mpr rfl) ?_
    rintro ⟨a, b⟩ hab hne
    have hsum : a + b = i + j := Finset.mem_antidiagonal.mp hab
    have hane : a ≠ i := by
      rintro rfl
      exact hne (by simp [add_left_cancel hsum])
    rw [map_mul, map_mul, hi, hj]
    rcases lt_or_gt_of_ne (fun h ↦ hane (toLex.injective h)) with h | h
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_ciSup hbq b) (v.nonneg _))
        (mul_lt_mul_of_pos_right (hilt a h) (iSup_coeff_pos hq))
    · have hb : toLex b < toLex j := by
        have heq : toLex a + toLex b = toLex i + toLex j := by
          rw [← toLex_add, ← toLex_add, hsum]
        by_contra hcon
        exact absurd heq (ne_of_gt (add_lt_add_of_lt_of_le h (not_lt.mp hcon)))
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_ciSup hbp a) (v.nonneg _))
        (mul_lt_mul_of_pos_left (hjlt b hb) (iSup_coeff_pos hp))
  calc (⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m)
      = v ((p * q).coeff (i + j)) := by rw [key, map_mul, hi, hj]
    _ ≤ ⨆ m : σ →₀ ℕ, v ((p * q).coeff m) := le_ciSup hbpq _

/-- **Gauss's lemma for heights, multivariate.** At a nonarchimedean absolute value the local
factor of the height is exactly multiplicative. The dominant exponent is the one *least* in a
monomial order among those realising the supremum, which is why a linear order on `σ →₀ ℕ`
compatible with addition — and no more — is what the proof needs. -/
theorem iSup_coeff_mul {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (p q : MvPolynomial σ K) :
    (⨆ m : σ →₀ ℕ, v ((p * q).coeff m))
      = (⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  classical
  let _ : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  exact le_antisymm (iSup_coeff_mul_le hv p q) (le_iSup_coeff_mul hv hp hq)

/-- The logarithmic form of the multivariate Gauss lemma. -/
theorem log_iSup_coeff_mul {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {p q : MvPolynomial σ K} (hp : p ≠ 0) (hq : q ≠ 0) :
    Real.log (⨆ m : σ →₀ ℕ, v ((p * q).coeff m))
      = Real.log (⨆ m : σ →₀ ℕ, v (p.coeff m)) + Real.log (⨆ m : σ →₀ ℕ, v (q.coeff m)) := by
  rw [iSup_coeff_mul hv, Real.log_mul (iSup_coeff_pos hp).ne' (iSup_coeff_pos hq).ne']

end LocalFactor

section Heights

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {σ : Type*}

/-- **The height of a product, upper half, multivariate.** -/
theorem mulHeight_mul_le_of_forall_iSup_le {p q : MvPolynomial σ K} {C : ℝ} (hC : 1 ≤ C)
    (harch : ∀ v ∈ archAbsVal (K := K), (⨆ m : σ →₀ ℕ, v ((p * q).coeff m))
      ≤ C * ((⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m))) :
    (p * q).mulHeight ≤ C ^ totalWeight K * (p.mulHeight * q.mulHeight) := by
  have hCw : (1 : ℝ) ≤ C ^ totalWeight K := one_le_pow₀ hC
  rcases eq_or_ne p 0 with rfl | hp
  · rw [zero_mul, MvPolynomial.mulHeight_zero, one_mul]
    exact one_le_mul_of_one_le_of_one_le hCw q.one_le_mulHeight
  rcases eq_or_ne q 0 with rfl | hq
  · rw [mul_zero, MvPolynomial.mulHeight_zero, mul_one]
    exact one_le_mul_of_one_le_of_one_le hCw p.one_le_mulHeight
  exact Finsupp.mulHeight_le_of_forall_iSup_le (coeff_ne_zero hp) (coeff_ne_zero hq)
    (coeff_ne_zero (mul_ne_zero hp hq)) harch
    fun v hv ↦ iSup_coeff_mul (AdmissibleAbsValues.isNonarchimedean v hv) p q

/-- The logarithmic form of `MvPolynomial.mulHeight_mul_le_of_forall_iSup_le`. -/
theorem logHeight_mul_le_of_forall_iSup_le {p q : MvPolynomial σ K} {C : ℝ} (hC : 1 ≤ C)
    (harch : ∀ v ∈ archAbsVal (K := K), (⨆ m : σ →₀ ℕ, v ((p * q).coeff m))
      ≤ C * ((⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m))) :
    (p * q).logHeight ≤ totalWeight K * Real.log C + (p.logHeight + q.logHeight) := by
  have hC₀ : (0 : ℝ) < C := lt_of_lt_of_le zero_lt_one hC
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    ← Real.log_pow, ← Real.log_mul (mulHeight_ne_zero p) (mulHeight_ne_zero q),
    ← Real.log_mul (pow_ne_zero _ hC₀.ne')
      (mul_ne_zero (mulHeight_ne_zero p) (mulHeight_ne_zero q))]
  exact Real.log_le_log (mulHeight_pos _) (mulHeight_mul_le_of_forall_iSup_le hC harch)

/-- **The height of a product, lower half, multivariate.** -/
theorem mulHeight_mul_mulHeight_le_of_forall_le_iSup {p q : MvPolynomial σ K} {C : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0)
    (harch : ∀ v ∈ archAbsVal (K := K),
      ((⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m))
        ≤ C * ⨆ m : σ →₀ ℕ, v ((p * q).coeff m)) :
    p.mulHeight * q.mulHeight ≤ C ^ totalWeight K * (p * q).mulHeight :=
  Finsupp.mulHeight_mul_mulHeight_le_of_forall_le_iSup (coeff_ne_zero hp) (coeff_ne_zero hq)
    (coeff_ne_zero (mul_ne_zero hp hq)) harch
    fun v hv ↦ iSup_coeff_mul (AdmissibleAbsValues.isNonarchimedean v hv) p q

/-- The logarithmic form of `MvPolynomial.mulHeight_mul_mulHeight_le_of_forall_le_iSup`. -/
theorem logHeight_add_logHeight_le_of_forall_le_iSup {p q : MvPolynomial σ K} {C : ℝ} (hC : 0 < C)
    (hp : p ≠ 0) (hq : q ≠ 0)
    (harch : ∀ v ∈ archAbsVal (K := K),
      ((⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m))
        ≤ C * ⨆ m : σ →₀ ℕ, v ((p * q).coeff m)) :
    p.logHeight + q.logHeight ≤ totalWeight K * Real.log C + (p * q).logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    ← Real.log_pow, ← Real.log_mul (mulHeight_ne_zero p) (mulHeight_ne_zero q),
    ← Real.log_mul (pow_ne_zero _ hC.ne') (mulHeight_ne_zero (p * q))]
  exact Real.log_le_log (mul_pos (mulHeight_pos p) (mulHeight_pos q))
    (mulHeight_mul_mulHeight_le_of_forall_le_iSup hp hq harch)

/-- **The multivariate height is multiplicative when there are no archimedean places.** -/
theorem mulHeight_mul (h : totalWeight K = 0) {p q : MvPolynomial σ K} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).mulHeight = p.mulHeight * q.mulHeight := by
  have harch : archAbsVal (K := K) = 0 := Multiset.card_eq_zero.mp h
  refine le_antisymm ?_ ?_
  · simpa [h] using mulHeight_mul_le_of_forall_iSup_le (C := 1) le_rfl (by simp [harch])
  · simpa [h] using
      mulHeight_mul_mulHeight_le_of_forall_le_iSup (C := 1) hp hq (by simp [harch])

/-- The logarithmic form of `MvPolynomial.mulHeight_mul`. -/
theorem logHeight_mul (h : totalWeight K = 0) {p q : MvPolynomial σ K} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).logHeight = p.logHeight + q.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    mulHeight_mul h hp hq, Real.log_mul (mulHeight_ne_zero p) (mulHeight_ne_zero q)]

end Heights

end MvPolynomial

/-!
### Examples

The tests that fix the shape of the statements above: that the ultrametric hypothesis in Gauss's
lemma is not decoration, that the junk value forces the nonvanishing hypotheses on the lower half,
and that the archimedean loss can be nil.
-/

section Examples

open Height Polynomial

/-- **Rejection test, first half.** The local factor of `X + 1` at the ordinary absolute value
on `ℝ` is `1`. -/
example : (⨆ n : ℕ, AbsoluteValue.abs (((X : ℝ[X]) + 1).coeff n)) = 1 := by
  refine le_antisymm (Real.iSup_le (fun n ↦ ?_) zero_le_one)
    (le_ciSup_of_le (Finsupp.bddAbove_range_apply _ _) 0 (by simp))
  match n with
  | 0 => simp
  | 1 => simp [coeff_one]
  | (k + 2) => simp [coeff_X, coeff_one]

/-- **Rejection test, second half.** The local factor of `(X + 1) ^ 2` at the same absolute value
is `2`, not `1`: the ordinary absolute value on `ℝ` is archimedean, and `Polynomial.iSup_coeff_mul`
is false without `IsNonarchimedean`. The gap is exactly what Gelfond's inequality has to pay for,
and it is why the constant there is a power of two. -/
example : (⨆ n : ℕ, AbsoluteValue.abs ((((X : ℝ[X]) + 1) ^ 2).coeff n)) = 2 := by
  have hexp : ((X : ℝ[X]) + 1) ^ 2 = X ^ 2 + C 2 * X + C 1 := by
    simp only [map_ofNat, map_one]; ring
  refine le_antisymm (Real.iSup_le (fun n ↦ ?_) zero_le_two)
    (le_ciSup_of_le (Finsupp.bddAbove_range_apply _ _) 1 (by simp [hexp, coeff_one]))
  match n with
  | 0 => simp [hexp]
  | 1 => simp [hexp, coeff_one]
  | 2 => simp [hexp, coeff_one]
  | (k + 3) => simp [hexp, coeff_one]

/-- **Rejection test.** `Polynomial.mulHeight_mul_mulHeight_le_of_forall_le_iSup` cannot drop the
hypothesis `p ≠ 0`: at `p = 0` the left side is the junk value `1` times the height of `q`, which
is unbounded, while the right side collapses to a constant times `1`. Over `ℚ` with
`q = X - C 100` the two sides are `100` and `1`. -/
example : (0 : ℚ[X]).mulHeight * ((X : ℚ[X]) - C 100).mulHeight = 100 ∧
    ((0 : ℚ[X]) * ((X : ℚ[X]) - C 100)).mulHeight = 1 := by
  refine ⟨?_, by rw [zero_mul, Polynomial.mulHeight_zero]⟩
  rw [Polynomial.mulHeight_zero, one_mul, mulHeight_X_sub_C]
  simpa using Rat.mulHeight₁_natCast 100

/-- **Acceptance test.** The archimedean loss really can be nil: over `ℚ`,
`(X - 2)(X - 3) = X ^ 2 - 5X + 6` has height `6`, which is exactly `2 * 3`. So the factor
`2 ^ (deg p + deg q)` of Layer 2.3 is far from attained, which is the point of recording the
sharp Mahler-measure statement alongside it. -/
example : (((X : ℚ[X]) - C 2) * ((X : ℚ[X]) - C 3)).mulHeight
    = ((X : ℚ[X]) - C 2).mulHeight * ((X : ℚ[X]) - C 3).mulHeight := by
  have hdeg : (((X : ℚ[X]) - C 2) * ((X : ℚ[X]) - C 3)).natDegree = 2 := by
    rw [natDegree_mul (X_sub_C_ne_zero 2) (X_sub_C_ne_zero 3), natDegree_X_sub_C,
      natDegree_X_sub_C]
  have hexp : ((X : ℚ[X]) - C 2) * ((X : ℚ[X]) - C 3) = X ^ 2 - C 5 * X + C 6 := by
    simp only [map_ofNat]; ring
  have hcoeff : (fun i : Fin 3 ↦ (((X : ℚ[X]) - C 2) * ((X : ℚ[X]) - C 3)).coeff i.val)
      = (Int.cast : ℤ → ℚ) ∘ (![6, -5, 1] : Fin 3 → ℤ) := by
    funext i
    fin_cases i <;> simp [hexp]
  have hcov : ∀ m ∈ (((X : ℚ[X]) - C 2) * ((X : ℚ[X]) - C 3)).coeff.support,
      m ∈ Set.range (Fin.val : Fin 3 → ℕ) := by
    intro m hm
    have hm2 : m ∈ (((X : ℚ[X]) - C 2) * ((X : ℚ[X]) - C 3)).support := hm
    have h1 := le_natDegree_of_mem_supp m hm2
    rw [hdeg] at h1
    exact ⟨⟨m, by omega⟩, rfl⟩
  have hsup : (⨆ i : Fin 3, |(![6, -5, 1] : Fin 3 → ℤ) i|) = 6 := by
    refine le_antisymm (ciSup_le fun i ↦ ?_) (Finite.le_ciSup_of_le 0 (by decide))
    fin_cases i <;> decide
  rw [Polynomial.mulHeight, Finsupp.mulHeight_eq_mulHeight_comp _ _ Fin.val_injective hcov,
    hcoeff, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hsup, mulHeight_X_sub_C,
    mulHeight_X_sub_C, show ((2 : ℚ)) = ((2 : ℕ) : ℚ) by norm_num,
    show ((3 : ℚ)) = ((3 : ℕ) : ℚ) by norm_num, Rat.mulHeight₁_natCast, Rat.mulHeight₁_natCast]
  norm_num

/-- **Conformance.** Multiplying by a nonzero constant is exactly multiplicative, since a constant
has height `1`: the general bound is an equality here, at every place at once. -/
example {K : Type*} [Field K] [AdmissibleAbsValues K] (p : K[X]) {c : K} (hc : c ≠ 0) :
    (C c * p).mulHeight = (C c).mulHeight * p.mulHeight := by
  rw [mulHeight_C_mul p hc, mulHeight_C, one_mul]

end Examples

end
end Upstream56

-- Upstream file ArithmeticHeights/Gelfond.lean
section Upstream57
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/







/-!
# Gelfond's inequality

The height of a product of polynomials differs from the product of the heights by a factor that is
*purely archimedean*: Gauss's lemma, Layer 2.2, makes the nonarchimedean local factors exactly
multiplicative, so all that is left is a local estimate at the archimedean absolute values. This
file supplies that estimate, in both directions, and transports it.

Upwards the estimate is elementary. It is the triangle inequality applied to the convolution
`(p * q).coeff n = ∑_{i + j = n} p_i q_j`, and it holds at *every* absolute value, so the resulting
bound on the height holds over every field with `Height.AdmissibleAbsValues`, with no hypothesis at
all — not even `p ≠ 0`, since there the junk value sits on the side being bounded.

Downwards it is Gelfond's inequality proper, and it is not elementary: the proof runs through the
Mahler measure, which lives on `ℂ[X]`. `Height.AdmissibleAbsValues` records *no* structure on the
archimedean absolute values — `archAbsVal` is an arbitrary multiset, and only the nonarchimedean
ones are required to be nonarchimedean — so over a general field there is no complex embedding to
run the argument through and the lower half is simply unavailable. It is proved here for number
fields, where every member of `archAbsVal` is `NumberField.place φ` for a complex embedding `φ`.

## Main results

* `Polynomial.mulHeight_mul_le` and `Polynomial.logHeight_mul_le`: **Gelfond's inequality, upper
  half**, `mulHeight (p * q) ≤ 2 ^ ((natDegree p + natDegree q) * totalWeight K) * mulHeight p *
  mulHeight q`, over any field with `AdmissibleAbsValues`.
* `Polynomial.mulHeight_mul_le_min_natDegree`: the same bound with the sharp elementary constant
  `min (natDegree p) (natDegree q) + 1`, the number of terms of the convolution that can be
  nonzero. It is attained, which `2 ^ (natDegree p + natDegree q)` is not.
* `Polynomial.mulHeight_mul_mulHeight_le` and `Polynomial.logHeight_add_logHeight_le`: **Gelfond's
  inequality, lower half**, over a number field and for `p ≠ 0`, `q ≠ 0`.
* `MvPolynomial.mulHeight_mul_le` and `MvPolynomial.logHeight_mul_le`: the upper half in several
  variables, with the total degree in the exponent and no finiteness assumption on `σ`.
* `Polynomial.supNorm_mul_supNorm_le_two_pow`: the local archimedean statement, on `ℂ[X]`.
* `Polynomial.iSup_coeff_mul_le_card_support`, `Polynomial.iSup_coeff_mul_le_min_natDegree`,
  `Polynomial.iSup_coeff_mul_le_two_pow` and their `MvPolynomial` forms: the local upper estimates
  at an arbitrary absolute value.
* `Nat.choose_middle_mul_sqrt_le_two_pow`: `n.choose (n / 2) * √(n + 1) ≤ 2 ^ n`, the combinatorial
  input that makes the constant of the lower half a power of two on the nose.

Every multiplicative statement is accompanied by its logarithmic form.

## Implementation notes

The local upper estimate is proved once, for a convolution of two `Finsupp`s over any additive
cancellative index monoid with an antidiagonal, and used for `Polynomial` and `MvPolynomial`
alike. Two counts of the antidiagonal are needed, and they are not interchangeable: bounding the
number of nonzero terms by `#p.support` gives the sharp constant for a univariate polynomial, where
`#p.support ≤ natDegree p + 1`, but says nothing about the total degree in several variables, since
that comparison needs `σ` finite. Bounding instead by `#(antidiagonal m) ≤ ∏ i, (m i + 1) ≤ 2 ^ |m|`
gives the total-degree constant for every `σ`.

The lower half over `ℂ` is assembled from three Mathlib lemmas — `mahlerMeasure_mul`,
`supNorm_le_choose_natDegree_div_two_mul_mahlerMeasure` and
`mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm` — and what they give directly is the constant
`2 ^ (natDegree p + natDegree q) * √(natDegree p + natDegree q + 1)`, not the literature's power of
two. The square root is removed by `Nat.choose_middle_mul_sqrt_le_two_pow`, proved here because
Mathlib has only `Nat.centralBinom_le_four_pow`, which is too weak; the content is the central
binomial estimate `centralBinom n ^ 2 * (3 * n + 1) ≤ 16 ^ n`, an induction whose step is the
inequality `(2 * n + 1) ^ 2 * (3 * n + 4) ≤ 4 * (n + 1) ^ 2 * (3 * n + 1)`.

Several variables are out of reach downwards: Mathlib's Mahler measure is univariate, and there is
no multivariate Gelfond inequality to transport. `MvPolynomial` therefore gets the upper half only.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Lemma 1.6.11. M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*, Springer
(2000), Proposition B.7.3, where the name is spelled *Gelfand's inequality*; the attribution is to
A. O. Gelfond and both spellings are in print. Their Proposition B.7.2 is the elementary converse.

This is Layer 2.3 of the `ArithmeticHeights` roadmap.
-/

section

namespace Nat

/-!
### A central binomial estimate

`Nat.choose_middle_mul_sqrt_le_two_pow` is what makes the constant of Gelfond's inequality a power
of two rather than a power of two times a square root. Mathlib has the two-sided crude bounds on
`Nat.centralBinom` but not this one.
-/

private lemma centralBinom_sq_mul_le (n : ℕ) : n.centralBinom ^ 2 * (3 * n + 1) ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hkey : (n + 1) ^ 2 * Nat.centralBinom (n + 1) ^ 2
        = 4 * (2 * n + 1) ^ 2 * n.centralBinom ^ 2 := by
      have h := Nat.succ_mul_centralBinom_succ n
      calc (n + 1) ^ 2 * Nat.centralBinom (n + 1) ^ 2
          = ((n + 1) * Nat.centralBinom (n + 1)) ^ 2 := by ring
        _ = (2 * (2 * n + 1) * n.centralBinom) ^ 2 := by rw [h]
        _ = 4 * (2 * n + 1) ^ 2 * n.centralBinom ^ 2 := by ring
    have h4 : 4 * (2 * n + 1) ^ 2 * (3 * n + 4) ≤ 16 * ((n + 1) ^ 2 * (3 * n + 1)) := by nlinarith
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (n + 1) ^ 2 * (3 * n + 1) by positivity)
    calc (n + 1) ^ 2 * (3 * n + 1) * (Nat.centralBinom (n + 1) ^ 2 * (3 * (n + 1) + 1))
        = ((n + 1) ^ 2 * Nat.centralBinom (n + 1) ^ 2) * ((3 * n + 1) * (3 * n + 4)) := by ring
      _ = 4 * (2 * n + 1) ^ 2 * (3 * n + 4) * (n.centralBinom ^ 2 * (3 * n + 1)) := by
          rw [hkey]; ring
      _ ≤ 4 * (2 * n + 1) ^ 2 * (3 * n + 4) * 16 ^ n := Nat.mul_le_mul_left _ ih
      _ ≤ 16 * ((n + 1) ^ 2 * (3 * n + 1)) * 16 ^ n := Nat.mul_le_mul_right _ h4
      _ = (n + 1) ^ 2 * (3 * n + 1) * 16 ^ (n + 1) := by ring

private lemma two_mul_choose_eq_centralBinom (m : ℕ) :
    2 * (2 * m + 1).choose m = Nat.centralBinom (m + 1) := by
  have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    rw [← Nat.choose_symm (by omega)]
    congr 1
    omega
  rw [Nat.centralBinom, show 2 * (m + 1) = 2 * m + 2 by ring,
    Nat.choose_succ_succ (2 * m + 1) m, hsymm]
  ring

/-- The square of the largest binomial coefficient of order `n`, times `n + 1`, is at most `4 ^ n`.
Equivalently `n.choose (n / 2) ≤ 2 ^ n / √(n + 1)`: the trivial bound `n.choose k ≤ 2 ^ n` loses
exactly this square root. -/
theorem choose_middle_sq_mul_le (n : ℕ) : n.choose (n / 2) ^ 2 * (n + 1) ≤ 4 ^ n := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    rw [show (m + m) / 2 = m by omega, show m + m = 2 * m by ring, ← Nat.centralBinom]
    calc Nat.centralBinom m ^ 2 * (2 * m + 1)
        ≤ Nat.centralBinom m ^ 2 * (3 * m + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 16 ^ m := centralBinom_sq_mul_le m
      _ = 4 ^ (2 * m) := by rw [pow_mul]; norm_num
  · subst hm
    rw [show (2 * m + 1) / 2 = m by omega]
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 4 by norm_num)
    calc 4 * ((2 * m + 1).choose m ^ 2 * (2 * m + 1 + 1))
        = Nat.centralBinom (m + 1) ^ 2 * (2 * m + 2) := by
          rw [← two_mul_choose_eq_centralBinom m]; ring
      _ ≤ Nat.centralBinom (m + 1) ^ 2 * (3 * (m + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 16 ^ (m + 1) := centralBinom_sq_mul_le (m + 1)
      _ = 4 * 4 ^ (2 * m + 1) := by
          have h16 : (16 : ℕ) ^ (m + 1) = 4 ^ (2 * (m + 1)) := by rw [pow_mul]; norm_num
          rw [h16, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, pow_succ]
          ring

/-- The real form of `Nat.choose_middle_sq_mul_le`: `n.choose (n / 2) * √(n + 1) ≤ 2 ^ n`. This is
what turns the constant `2 ^ (deg p + deg q) * √(deg p + deg q + 1)` that Mathlib's Mahler measure
lemmas produce into the classical `2 ^ (deg p + deg q)`. -/
theorem choose_middle_mul_sqrt_le_two_pow (n : ℕ) :
    (n.choose (n / 2) : ℝ) * Real.sqrt (n + 1) ≤ 2 ^ n := by
  have hnn : (0 : ℝ) ≤ (n.choose (n / 2) : ℝ) * Real.sqrt (n + 1) := by positivity
  have hsq : ((n.choose (n / 2) : ℝ) * Real.sqrt (n + 1)) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm n 2, pow_mul,
      show ((2 : ℝ) ^ 2) = 4 by norm_num]
    exact_mod_cast choose_middle_sq_mul_le n
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hnn, Real.sqrt_sq (by positivity)] at h

end Nat

namespace Finsupp

open Finset

variable {K : Type*} [Field K]

/-!
### The convolution bound

Both polynomial local estimates come from one bound on `v (∑_{a + b = m} x a * y b)`, proved for
`Finsupp`s over any index monoid with an antidiagonal. The two versions differ only in how the
antidiagonal is counted.
-/

private lemma sum_antidiagonal_le {α : Type*} [AddCommMonoid α] [IsCancelAdd α]
    [HasAntidiagonal α] (v : AbsoluteValue K ℝ) (x y : α →₀ K) (m : α) :
    v (∑ a ∈ antidiagonal m, x a.1 * y a.2)
      ≤ x.support.card * ((⨆ i : α, v (x i)) * ⨆ i : α, v (y i)) := by
  classical
  calc v (∑ a ∈ antidiagonal m, x a.1 * y a.2)
      ≤ ∑ a ∈ antidiagonal m, v (x a.1 * y a.2) := v.sum_le _ _
    _ = ∑ a ∈ (antidiagonal m).filter (fun a ↦ a.1 ∈ x.support), v (x a.1 * y a.2) :=
        (Finset.sum_filter_of_ne fun a _ ha ↦ by
          refine Finsupp.mem_support_iff.mpr fun hc ↦ ha ?_
          rw [hc, zero_mul, map_zero]).symm
    _ ≤ ∑ _a ∈ (antidiagonal m).filter (fun a ↦ a.1 ∈ x.support),
          (⨆ i : α, v (x i)) * ⨆ i : α, v (y i) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [map_mul]
        exact mul_le_mul (le_ciSup (bddAbove_range_apply x v) a.1)
          (le_ciSup (bddAbove_range_apply y v) a.2) (v.nonneg _)
          (Real.iSup_nonneg fun _ ↦ v.nonneg _)
    _ ≤ x.support.card * ((⨆ i : α, v (x i)) * ⨆ i : α, v (y i)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        · exact mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _)
            (Real.iSup_nonneg fun _ ↦ v.nonneg _)
        · exact_mod_cast Finset.card_le_card_of_injOn Prod.fst
            (fun a ha ↦ (Finset.mem_filter.mp ha).2)
            (fun a ha b hb hab ↦ Prod.ext hab (by
              have ha' := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
              have hb' := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hb).1
              rw [← hab] at hb'
              exact add_left_cancel (ha'.trans hb'.symm)))

private lemma sum_antidiagonal_card_le {α : Type*} [AddCommMonoid α] [HasAntidiagonal α]
    (v : AbsoluteValue K ℝ) (x y : α →₀ K) (m : α) :
    v (∑ a ∈ antidiagonal m, x a.1 * y a.2)
      ≤ (antidiagonal m).card * ((⨆ i : α, v (x i)) * ⨆ i : α, v (y i)) := by
  refine (v.sum_le _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun a _ ↦ ?_
  rw [map_mul]
  exact mul_le_mul (le_ciSup (bddAbove_range_apply x v) a.1)
    (le_ciSup (bddAbove_range_apply y v) a.2) (v.nonneg _)
    (Real.iSup_nonneg fun _ ↦ v.nonneg _)

end Finsupp

namespace Polynomial

open Height AdmissibleAbsValues Finset

section LocalFactor

variable {K : Type*} [Field K]

/-!
### The local estimate, upper half

At *any* absolute value the local factor of a product is at most the number of terms of the
convolution that can be nonzero times the product of the local factors. Nothing archimedean is
used — only the triangle inequality — so these hold at the nonarchimedean places too, where
Gauss's lemma gives the better constant `1`.
-/

/-- The sharpest elementary bound on the local factor of a product: the constant is the number of
terms of the convolution that can be nonzero. -/
theorem iSup_coeff_mul_le_card_support (v : AbsoluteValue K ℝ) (p q : K[X]) :
    (⨆ n : ℕ, v ((p * q).coeff n))
      ≤ (min #p.support #q.support : ℕ)
        * ((⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n)) := by
  have hnn : (0 : ℝ) ≤ (⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n) :=
    mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
  refine Real.iSup_le (fun n ↦ ?_) (by positivity)
  rw [Nat.cast_min, min_mul_of_nonneg _ _ hnn]
  refine le_min ?_ ?_
  · rw [coeff_mul]
    exact Finsupp.sum_antidiagonal_le v p.coeff q.coeff n
  · rw [mul_comm p q, coeff_mul, mul_comm (⨆ n : ℕ, v (p.coeff n))]
    exact Finsupp.sum_antidiagonal_le v q.coeff p.coeff n

/-- The local estimate in terms of the degrees: the constant `min (natDegree p) (natDegree q) + 1`
is the length of the shorter side of the convolution. -/
theorem iSup_coeff_mul_le_min_natDegree (v : AbsoluteValue K ℝ) (p q : K[X]) :
    (⨆ n : ℕ, v ((p * q).coeff n))
      ≤ (min p.natDegree q.natDegree + 1 : ℕ)
        * ((⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n)) := by
  refine (iSup_coeff_mul_le_card_support v p q).trans ?_
  gcongr
  · exact mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
  · have hp := p.card_supp_le_succ_natDegree
    have hq := q.card_supp_le_succ_natDegree
    have h : min #p.support #q.support ≤ min p.natDegree q.natDegree + 1 := by omega
    exact_mod_cast h

/-- The local estimate with the constant of the literature. It is weaker than
`Polynomial.iSup_coeff_mul_le_min_natDegree` — already at degrees `1` and `1` it reads `4` where
the truth is `2` — but it is the shape that matches the multivariate statement. -/
theorem iSup_coeff_mul_le_two_pow (v : AbsoluteValue K ℝ) (p q : K[X]) :
    (⨆ n : ℕ, v ((p * q).coeff n))
      ≤ 2 ^ (p.natDegree + q.natDegree)
        * ((⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n)) := by
  refine (iSup_coeff_mul_le_min_natDegree v p q).trans ?_
  gcongr
  · exact mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
  · have h : min p.natDegree q.natDegree + 1 ≤ 2 ^ (p.natDegree + q.natDegree) :=
      Nat.succ_le_of_lt (lt_of_le_of_lt ((Nat.min_le_left _ _).trans (Nat.le_add_right _ _))
        Nat.lt_two_pow_self)
    exact_mod_cast h

end LocalFactor

section Complex

/-!
### The local estimate, lower half

Over `ℂ` the supremum of the absolute values of the coefficients is `Polynomial.supNorm`, and the
lower estimate is Gelfond's inequality at one archimedean place. It is not elementary: the Mahler
measure is what is multiplicative, and the two comparisons between it and the sup norm — each a
factor `2 ^ deg` in effect — are what the constant pays for.
-/

/-- **Gelfond's inequality at a complex place**, with the constant that Mathlib's comparisons
between the sup norm and the Mahler measure give directly. -/
theorem supNorm_mul_supNorm_le (p q : ℂ[X]) :
    p.supNorm * q.supNorm
      ≤ (p.natDegree.choose (p.natDegree / 2) * q.natDegree.choose (q.natDegree / 2)
          * Real.sqrt ((p * q).natDegree + 1)) * (p * q).supNorm := by
  calc p.supNorm * q.supNorm
      ≤ (p.natDegree.choose (p.natDegree / 2) * p.mahlerMeasure)
          * (q.natDegree.choose (q.natDegree / 2) * q.mahlerMeasure) :=
        mul_le_mul p.supNorm_le_choose_natDegree_div_two_mul_mahlerMeasure
          q.supNorm_le_choose_natDegree_div_two_mul_mahlerMeasure q.supNorm_nonneg
          (mul_nonneg (by positivity) p.mahlerMeasure_nonneg)
    _ = (p.natDegree.choose (p.natDegree / 2) * q.natDegree.choose (q.natDegree / 2))
          * (p * q).mahlerMeasure := by rw [mahlerMeasure_mul]; ring
    _ ≤ (p.natDegree.choose (p.natDegree / 2) * q.natDegree.choose (q.natDegree / 2))
          * (Real.sqrt ((p * q).natDegree + 1) * (p * q).supNorm) := by
        gcongr
        exact mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm _
    _ = _ := by ring

/-- **Gelfond's inequality at a complex place**, with the classical constant. The square root of
`Polynomial.supNorm_mul_supNorm_le` is absorbed by `Nat.choose_middle_mul_sqrt_le_two_pow`, after
splitting it as `√(d₁ + d₂ + 1) ≤ √(d₁ + 1) * √(d₂ + 1)`. -/
theorem supNorm_mul_supNorm_le_two_pow (p q : ℂ[X]) :
    p.supNorm * q.supNorm ≤ 2 ^ (p.natDegree + q.natDegree) * (p * q).supNorm := by
  refine (supNorm_mul_supNorm_le p q).trans (mul_le_mul_of_nonneg_right ?_ (supNorm_nonneg _))
  have hs : Real.sqrt ((p * q).natDegree + 1)
      ≤ Real.sqrt (p.natDegree + 1) * Real.sqrt (q.natDegree + 1) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hd : ((p * q).natDegree : ℝ) ≤ p.natDegree + q.natDegree := by
      exact_mod_cast natDegree_mul_le (p := p) (q := q)
    nlinarith [Nat.cast_nonneg (α := ℝ) p.natDegree, Nat.cast_nonneg (α := ℝ) q.natDegree]
  calc (p.natDegree.choose (p.natDegree / 2) : ℝ) * q.natDegree.choose (q.natDegree / 2)
        * Real.sqrt ((p * q).natDegree + 1)
      ≤ (p.natDegree.choose (p.natDegree / 2) : ℝ) * q.natDegree.choose (q.natDegree / 2)
        * (Real.sqrt (p.natDegree + 1) * Real.sqrt (q.natDegree + 1)) := by gcongr
    _ = ((p.natDegree.choose (p.natDegree / 2) : ℝ) * Real.sqrt (p.natDegree + 1))
        * ((q.natDegree.choose (q.natDegree / 2) : ℝ) * Real.sqrt (q.natDegree + 1)) := by ring
    _ ≤ 2 ^ p.natDegree * 2 ^ q.natDegree :=
        mul_le_mul (Nat.choose_middle_mul_sqrt_le_two_pow _)
          (Nat.choose_middle_mul_sqrt_le_two_pow _) (by positivity) (by positivity)
    _ = 2 ^ (p.natDegree + q.natDegree) := (pow_add 2 _ _).symm

end Complex

section Heights

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

/-!
### The height of a product, upper half

Gauss's lemma discharges the nonarchimedean places, the local estimate above the archimedean ones,
and `Polynomial.mulHeight_mul_le_of_forall_iSup_le` puts the two together. No hypothesis on `p` or
`q` is needed.
-/

/-- **The height of a product is at most `(min (deg p) (deg q) + 1) ^ totalWeight K` times the
product of the heights.** This is sharp: over `ℚ`, `p = q = X + 1` attains it. -/
theorem mulHeight_mul_le_min_natDegree (p q : K[X]) :
    (p * q).mulHeight
      ≤ ((min p.natDegree q.natDegree + 1 : ℕ) : ℝ) ^ totalWeight K
        * (p.mulHeight * q.mulHeight) :=
  mulHeight_mul_le_of_forall_iSup_le (by exact_mod_cast Nat.le_add_left 1 _)
    fun v _ ↦ iSup_coeff_mul_le_min_natDegree v p q

/-- The logarithmic form of `Polynomial.mulHeight_mul_le_min_natDegree`. -/
theorem logHeight_mul_le_min_natDegree (p q : K[X]) :
    (p * q).logHeight
      ≤ totalWeight K * Real.log ((min p.natDegree q.natDegree + 1 : ℕ) : ℝ)
        + (p.logHeight + q.logHeight) :=
  logHeight_mul_le_of_forall_iSup_le (by exact_mod_cast Nat.le_add_left 1 _)
    fun v _ ↦ iSup_coeff_mul_le_min_natDegree v p q

/-- **Gelfond's inequality, upper half** (Bombieri–Gubler, Lemma 1.6.11; Hindry–Silverman,
Proposition B.7.3). In Mathlib's relative height the constant of the absolute statement,
`2 ^ (deg p + deg q)`, is raised to the power `totalWeight K`. No nonvanishing hypothesis is
needed: at `p = 0` the junk value sits on the side being bounded. -/
theorem mulHeight_mul_le (p q : K[X]) :
    (p * q).mulHeight
      ≤ 2 ^ ((p.natDegree + q.natDegree) * totalWeight K) * (p.mulHeight * q.mulHeight) := by
  rw [pow_mul]
  exact mulHeight_mul_le_of_forall_iSup_le (one_le_pow₀ one_le_two)
    fun v _ ↦ iSup_coeff_mul_le_two_pow v p q

/-- The logarithmic form of `Polynomial.mulHeight_mul_le`. -/
theorem logHeight_mul_le (p q : K[X]) :
    (p * q).logHeight
      ≤ (p.natDegree + q.natDegree) * totalWeight K * Real.log 2
        + (p.logHeight + q.logHeight) := by
  refine (logHeight_mul_le_of_forall_iSup_le (one_le_pow₀ one_le_two)
    fun v _ ↦ iSup_coeff_mul_le_two_pow v p q).trans_eq ?_
  rw [Real.log_pow]
  push_cast
  ring

end Heights

section NumberField

variable {K : Type*} [Field K] [NumberField K]

/-!
### The height of a product, lower half

Here the archimedean places must be more than a list of absolute values: the local estimate is a
statement about the Mahler measure of a complex polynomial, and it is reached by pushing `p` and
`q` through the complex embedding that defines the place. Over a number field every member of
`archAbsVal` is such a place, and that is all this section uses.
-/

omit [NumberField K] in
/-- The local factor of `p` at the place attached to a complex embedding `φ` is the sup norm of
the image of `p` under `φ`. This is the bridge between `Height.mulHeight` and Mathlib's Mahler
measure theory, which lives on `ℂ[X]`. -/
theorem iSup_coeff_place_eq_supNorm (φ : K →+* ℂ) (p : K[X]) :
    (⨆ n : ℕ, NumberField.place φ (p.coeff n)) = (p.map φ).supNorm := by
  rw [supNorm_eq_iSup]
  exact iSup_congr fun n ↦ by rw [NumberField.place_apply, coeff_map]

/-- **Gelfond's inequality, lower half** (Bombieri–Gubler, Lemma 1.6.11; Hindry–Silverman,
Proposition B.7.3). The nonvanishing hypotheses are not removable: the junk value
`mulHeight 0 = 1` breaks the statement at `p = 0`, where the left side is `mulHeight q`, which is
unbounded, and the right side is a constant.

Unlike the upper half this is stated for a number field, not for an arbitrary field with
`AdmissibleAbsValues`: that class puts no condition on `archAbsVal` beyond its members being
absolute values, so in general there is no complex embedding to run the Mahler measure through. -/
theorem mulHeight_mul_mulHeight_le {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    p.mulHeight * q.mulHeight
      ≤ 2 ^ ((p.natDegree + q.natDegree) * totalWeight K) * (p * q).mulHeight := by
  rw [pow_mul]
  refine mulHeight_mul_mulHeight_le_of_forall_le_iSup hp hq fun v hv ↦ ?_
  obtain ⟨φ, rfl⟩ := NumberField.mem_multisetInfinitePlace.mp hv
  have hdp : (p.map φ).natDegree = p.natDegree := natDegree_map_eq_of_injective φ.injective p
  have hdq : (q.map φ).natDegree = q.natDegree := natDegree_map_eq_of_injective φ.injective q
  rw [iSup_coeff_place_eq_supNorm, iSup_coeff_place_eq_supNorm, iSup_coeff_place_eq_supNorm,
    Polynomial.map_mul]
  have h := supNorm_mul_supNorm_le_two_pow (p.map φ) (q.map φ)
  rwa [hdp, hdq] at h

/-- The logarithmic form of `Polynomial.mulHeight_mul_mulHeight_le`. -/
theorem logHeight_add_logHeight_le {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    p.logHeight + q.logHeight
      ≤ (p.natDegree + q.natDegree) * totalWeight K * Real.log 2 + (p * q).logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    ← Real.log_mul (mulHeight_ne_zero p) (mulHeight_ne_zero q)]
  have hlog : (p.natDegree + q.natDegree : ℝ) * totalWeight K * Real.log 2
      = Real.log (2 ^ ((p.natDegree + q.natDegree) * totalWeight K)) := by
    rw [Real.log_pow]
    push_cast
    ring
  rw [hlog, ← Real.log_mul (by positivity) (mulHeight_ne_zero (p * q))]
  exact Real.log_le_log (mul_pos (mulHeight_pos p) (mulHeight_pos q))
    (mulHeight_mul_mulHeight_le hp hq)

end NumberField

end Polynomial

namespace MvPolynomial

open Height AdmissibleAbsValues Finset

section LocalFactor

variable {K : Type*} [Field K] {σ : Type*}

/-!
### The local estimate in several variables

The support count still gives the sharpest constant, but it no longer converts into a statement
about degrees: the number of monomials of total degree at most `d` in `σ` variables is finite only
when `σ` is. The antidiagonal count does convert, for every `σ`, because the antidiagonal of an
exponent `m` has `∏ i, (m i + 1) ≤ 2 ^ |m|` elements.
-/

/-- The multivariate form of `Polynomial.iSup_coeff_mul_le_card_support`. -/
theorem iSup_coeff_mul_le_card_support (v : AbsoluteValue K ℝ) (p q : MvPolynomial σ K) :
    (⨆ m : σ →₀ ℕ, v ((p * q).coeff m))
      ≤ (min #p.support #q.support : ℕ)
        * ((⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m)) := by
  classical
  have hnn : (0 : ℝ) ≤ (⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m) :=
    mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
  refine Real.iSup_le (fun m ↦ ?_) (by positivity)
  rw [Nat.cast_min, min_mul_of_nonneg _ _ hnn]
  refine le_min ?_ ?_
  · rw [coeff_mul]
    exact Finsupp.sum_antidiagonal_le v p.coeff q.coeff m
  · rw [mul_comm p q, coeff_mul, mul_comm (⨆ m : σ →₀ ℕ, v (p.coeff m))]
    exact Finsupp.sum_antidiagonal_le v q.coeff p.coeff m

/-- The multivariate form of `Polynomial.iSup_coeff_mul_le_two_pow`, with the total degree in the
exponent. The index type `σ` is arbitrary. -/
theorem iSup_coeff_mul_le_two_pow (v : AbsoluteValue K ℝ) (p q : MvPolynomial σ K) :
    (⨆ m : σ →₀ ℕ, v ((p * q).coeff m))
      ≤ 2 ^ (p.totalDegree + q.totalDegree)
        * ((⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m)) := by
  classical
  have hnn : (0 : ℝ) ≤ (⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m) :=
    mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
  refine Real.iSup_le (fun m ↦ ?_) (by positivity)
  rcases eq_or_ne ((p * q).coeff m) 0 with h | h
  · rw [h, map_zero]
    positivity
  have hdeg : (∑ i ∈ m.support, m i) ≤ p.totalDegree + q.totalDegree :=
    (MvPolynomial.le_totalDegree (Finsupp.mem_support_iff.mpr h)).trans
      (MvPolynomial.totalDegree_mul p q)
  rw [coeff_mul]
  refine (Finsupp.sum_antidiagonal_card_le v p.coeff q.coeff m).trans ?_
  gcongr
  · have hcard : #(antidiagonal m) ≤ 2 ^ (p.totalDegree + q.totalDegree) := by
      refine le_trans (Finset.card_le_card_of_injOn (t := Finset.Iic m) Prod.fst
        (fun a ha ↦ Finset.mem_Iic.mpr ?_) (fun a ha b hb hab ↦ Prod.ext hab ?_)) ?_
      · rw [← Finset.mem_antidiagonal.mp ha]
        exact le_self_add
      · have ha' := Finset.mem_antidiagonal.mp ha
        have hb' := Finset.mem_antidiagonal.mp hb
        rw [← hab] at hb'
        exact add_left_cancel (ha'.trans hb'.symm)
      · rw [Finsupp.card_Iic]
        calc ∏ i ∈ m.support, #(Finset.Iic (m i))
            = ∏ i ∈ m.support, (m i + 1) := by simp
          _ ≤ ∏ i ∈ m.support, 2 ^ (m i) := by
              gcongr with i hi
              exact Nat.lt_two_pow_self
          _ = 2 ^ (∑ i ∈ m.support, m i) := Finset.prod_pow_eq_pow_sum _ _ _
          _ ≤ 2 ^ (p.totalDegree + q.totalDegree) := Nat.pow_le_pow_right (by norm_num) hdeg
    exact_mod_cast hcard

end LocalFactor

section Heights

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {σ : Type*}

/-- **Gelfond's inequality, upper half, in several variables**, with the total degree in the
exponent. The lower half has no multivariate counterpart here: Mathlib's Mahler measure is
univariate. -/
theorem mulHeight_mul_le (p q : MvPolynomial σ K) :
    (p * q).mulHeight
      ≤ 2 ^ ((p.totalDegree + q.totalDegree) * totalWeight K) * (p.mulHeight * q.mulHeight) := by
  rw [pow_mul]
  exact mulHeight_mul_le_of_forall_iSup_le (one_le_pow₀ one_le_two)
    fun v _ ↦ iSup_coeff_mul_le_two_pow v p q

/-- The logarithmic form of `MvPolynomial.mulHeight_mul_le`. -/
theorem logHeight_mul_le (p q : MvPolynomial σ K) :
    (p * q).logHeight
      ≤ (p.totalDegree + q.totalDegree) * totalWeight K * Real.log 2
        + (p.logHeight + q.logHeight) := by
  refine (logHeight_mul_le_of_forall_iSup_le (one_le_pow₀ one_le_two)
    fun v _ ↦ iSup_coeff_mul_le_two_pow v p q).trans_eq ?_
  rw [Real.log_pow]
  push_cast
  ring

end Heights

end MvPolynomial

/-!
### Examples

The tests that fix the constants: that the elementary constant of the upper half is attained and
the classical one is not, and that over `ℚ` the two halves read as the inequalities of the book.
-/

section Examples

open Height Polynomial

/-- **Sharpness.** Over `ℚ`, `X + 1` has height `1` and `(X + 1) ^ 2` has height `2`, so the bound
`Polynomial.mulHeight_mul_le_min_natDegree` — here `(min 1 1 + 1) ^ totalWeight ℚ = 2` — is an
equality, while `Polynomial.mulHeight_mul_le` gives `2 ^ ((1 + 1) * totalWeight ℚ) = 4`. The height
is not multiplicative, and the loss is exactly a factor `2`. -/
example : ((X : ℚ[X]) + 1).mulHeight = 1
    ∧ (((X : ℚ[X]) + 1) * ((X : ℚ[X]) + 1)).mulHeight = 2
    ∧ ((min ((X : ℚ[X]) + 1).natDegree ((X : ℚ[X]) + 1).natDegree + 1 : ℕ) : ℝ)
        ^ totalWeight ℚ = 2 := by
  have hexp : ((X : ℚ[X]) + 1) * ((X : ℚ[X]) + 1) = X ^ 2 + C 2 * X + C 1 := by
    rw [map_ofNat, map_one]; ring
  have hdeg : (((X : ℚ[X]) + 1) * ((X : ℚ[X]) + 1)).natDegree = 2 := by
    rw [← C_1, natDegree_mul (X_add_C_ne_zero 1) (X_add_C_ne_zero 1), natDegree_X_add_C]
  have hcoeff : (fun i : Fin 3 ↦ (((X : ℚ[X]) + 1) * ((X : ℚ[X]) + 1)).coeff i.val)
      = (Int.cast : ℤ → ℚ) ∘ (![1, 2, 1] : Fin 3 → ℤ) := by
    funext i
    fin_cases i <;> simp [hexp, coeff_one]
  have hcov : ∀ m ∈ (((X : ℚ[X]) + 1) * ((X : ℚ[X]) + 1)).coeff.support,
      m ∈ Set.range (Fin.val : Fin 3 → ℕ) := by
    intro m hm
    have hm2 : m ∈ (((X : ℚ[X]) + 1) * ((X : ℚ[X]) + 1)).support := hm
    have h1 := le_natDegree_of_mem_supp m hm2
    rw [hdeg] at h1
    exact ⟨⟨m, by omega⟩, rfl⟩
  have hsup : (⨆ i : Fin 3, |(![1, 2, 1] : Fin 3 → ℤ) i|) = 2 := by
    refine le_antisymm (ciSup_le fun i ↦ ?_) (Finite.le_ciSup_of_le 1 (by decide))
    fin_cases i <;> decide
  refine ⟨by rw [show ((X : ℚ[X]) + 1) = X - C (-1) by simp, mulHeight_X_sub_C,
    Height.mulHeight₁_neg, Height.mulHeight₁_one], ?_, ?_⟩
  · rw [Polynomial.mulHeight, Finsupp.mulHeight_eq_mulHeight_comp _ _ Fin.val_injective hcov,
      hcoeff, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hsup]
    norm_num
  · have hd1 : ((X : ℚ[X]) + 1).natDegree = 1 := by rw [← C_1, natDegree_X_add_C]
    rw [hd1, NumberField.totalWeight_eq_finrank, Module.finrank_self]
    norm_num

/-- **Conformance.** Over `ℚ` the two halves are the inequalities of the book, since
`totalWeight ℚ = 1`: the height of a product is within a factor `2 ^ (deg p + deg q)` of the
product of the heights, in both directions. -/
example {p q : ℚ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).mulHeight ≤ 2 ^ (p.natDegree + q.natDegree) * (p.mulHeight * q.mulHeight)
      ∧ p.mulHeight * q.mulHeight
          ≤ 2 ^ (p.natDegree + q.natDegree) * (p * q).mulHeight := by
  have hw : totalWeight ℚ = 1 := by
    rw [NumberField.totalWeight_eq_finrank, Module.finrank_self]
  exact ⟨by simpa [hw] using Polynomial.mulHeight_mul_le p q,
    by simpa [hw] using Polynomial.mulHeight_mul_mulHeight_le hp hq⟩

end Examples

end
end Upstream57

-- Upstream file DiophantineApproximation/IndexRename.lean
section Upstream58
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# The index under renaming, and the index of a sum, a product and a determinant

Roth's lemma factors a polynomial in `m + 1` variables through two polynomials in disjoint
variable sets: a generalized Wronskian in the first `m` variables and one in the last. Both come
back into `MvPolynomial (Fin (m + 1)) K` along `MvPolynomial.rename`, and the induction is
applied to them *before* the renaming. This file is the dictionary: a Hasse derivative commutes
with an injective renaming, and so does the index.

It also collects the three shapes of the index that the determinant of a matrix of derivatives
needs — a finite sum, a finite product and the bound `index ≤ card σ` that says a polynomial of
partial degrees at most `d` cannot vanish to weighted order more than the number of variables.

## Main results

* `MvPolynomial.hasseDeriv_rename`: `∂_(mapDomain e μ) (rename e P) = rename e (∂_μ P)`.
* `MvPolynomial.hasseDeriv_rename_eq_zero`: an order that is not carried by `e` kills a renamed
  polynomial, and `MvPolynomial.degreeOf_rename_eq_zero`: a variable outside the range does not
  occur.
* `MvPolynomial.index_rename`: the index of a renamed polynomial, against renamed weights and a
  renamed point.
* `MvPolynomial.le_index_sum` and `MvPolynomial.index_prod`: the valuation properties of Layer
  2.3 over a `Finset`.
* `MvPolynomial.index_le_card`: with `degreeOf j P ≤ d j` the index is at most the number of
  variables.

## Implementation notes

⚠ **The bound `index ≤ card σ` is a statement about the *translate*, and it needs Layer 2.6's
`MvPolynomial.hasseDeriv_eq_zero_of_lt` rather than a degree bound on `MvPolynomial.taylorAt`.**
A monomial `μ` occurring in the translate has `coeff μ (taylorAt α P) = eval α (∂_μ P)`, and the
right-hand side vanishes as soon as `μ j` exceeds `degreeOf j P` in one variable. So the support
of the translate lies in the same box as the support of `P`, with no statement about the degrees
of `taylorAt α P` proved along the way.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Definition 6.3.2 and Lemma 6.3.7.

This is part of Layer 2.7 of the `DiophantineApproximation` roadmap.
-/

section

open Finsupp Function

open scoped ENNReal

namespace MvPolynomial

/-! ### Hasse derivatives and renaming -/

section Rename

variable {σ τ R : Type*} [CommSemiring R] {e : σ → τ}

omit [CommSemiring R] in
/-- An exponent whose support is not carried by `e` has a coordinate off the range of `e`. -/
theorem exists_ne_zero_notMem_range {n : τ →₀ ℕ}
    (hn : ¬ ((n.support : Set τ) ⊆ Set.range e)) : ∃ j, n j ≠ 0 ∧ j ∉ Set.range e := by
  by_contra h
  refine hn fun j hj ↦ ?_
  by_contra hjr
  exact h ⟨j, Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hj), hjr⟩

/-- A coefficient of a renamed polynomial vanishes unless its exponent is carried by `e`. -/
theorem coeff_rename_eq_zero_of_not_subset {P : MvPolynomial σ R} {n : τ →₀ ℕ}
    (hn : ¬ ((n.support : Set τ) ⊆ Set.range e)) : (rename e P).coeff n = 0 := by
  classical
  refine coeff_rename_eq_zero _ _ _ fun u hu ↦ absurd (fun t ht ↦ ?_) hn
  rw [← hu] at ht
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (mapDomain_support (Finset.mem_coe.mp ht))
  exact ⟨a, rfl⟩

/-- **A Hasse derivative commutes with an injective renaming**, once the order is renamed too. -/
theorem hasseDeriv_rename (he : Injective e) (μ : σ →₀ ℕ) (P : MvPolynomial σ R) :
    hasseDeriv (μ.mapDomain e) (rename e P) = rename e (hasseDeriv μ P) := by
  classical
  refine MvPolynomial.ext _ _ fun n ↦ ?_
  by_cases hn : (n.support : Set τ) ⊆ Set.range e
  · obtain ⟨n', rfl⟩ : ∃ n' : σ →₀ ℕ, n'.mapDomain e = n :=
      ⟨comapDomain e n (he.injOn), mapDomain_comapDomain e he n hn⟩
    rw [hasseDeriv_coeff, coeff_rename_mapDomain _ he, hasseDeriv_coeff,
      ← mapDomain_add, coeff_rename_mapDomain _ he]
    congr 1
    rw [Finsupp.prod_mapDomain_index_inj he]
    exact congrArg _ (Finsupp.prod_congr fun j _ ↦
      congrArg (fun t ↦ (t + μ j).choose (μ j)) (Finsupp.mapDomain_apply_of_injective he n' j))
  · obtain ⟨j, hj, hjr⟩ := exists_ne_zero_notMem_range hn
    have hns : ¬ (((n + μ.mapDomain e).support : Set τ) ⊆ Set.range e) := fun hs ↦
      hjr (hs (by simp only [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply]; omega))
    rw [hasseDeriv_coeff, coeff_rename_eq_zero_of_not_subset hns, mul_zero,
      coeff_rename_eq_zero_of_not_subset hn]

/-- **A variable outside the range of the renaming does not occur in a renamed polynomial.** -/
theorem degreeOf_rename_eq_zero {j : τ} (hj : j ∉ Set.range e) (P : MvPolynomial σ R) :
    (rename e P).degreeOf j = 0 := by
  rw [← Nat.le_zero, degreeOf_le_iff]
  intro ν hν
  by_contra hc
  refine absurd ?_ hj
  have hsub : (ν.support : Set τ) ⊆ Set.range e := by
    by_contra hs
    exact absurd (coeff_rename_eq_zero_of_not_subset hs) (mem_support_iff.mp hν)
  exact hsub (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (by omega)))

/-- **An order not carried by `e` kills a renamed polynomial.** -/
theorem hasseDeriv_rename_eq_zero {ρ : τ →₀ ℕ} {j : τ} (hj : ρ j ≠ 0) (hrange : j ∉ Set.range e)
    (P : MvPolynomial σ R) : hasseDeriv ρ (rename e P) = 0 := by
  refine MvPolynomial.ext _ _ fun n ↦ ?_
  have hns : ¬ (((n + ρ).support : Set τ) ⊆ Set.range e) := fun hs ↦
    hrange (hs (by simp only [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply]; omega))
  rw [hasseDeriv_coeff, coeff_rename_eq_zero_of_not_subset hns, mul_zero]
  simp

end Rename

/-! ### The index under renaming -/

section IndexRename

variable {σ τ R : Type*} [CommRing R] {e : σ → τ}

omit [CommRing R] in
/-- The weight of a renamed order against the original weights. -/
theorem sum_mapDomain_div (he : Injective e) (d : τ → ℝ) (μ : σ →₀ ℕ) :
    ((μ.mapDomain e).sum fun j k ↦ (k : ℝ) / d j) = μ.sum fun j k ↦ (k : ℝ) / d (e j) :=
  sum_mapDomain_index_inj he

/-- **The index of a renamed polynomial.** -/
theorem index_rename (he : Injective e) (d : τ → ℝ) (ξ : τ → R) (Q : MvPolynomial σ R) :
    index d ξ (rename e Q) = index (fun j ↦ d (e j)) (fun j ↦ ξ (e j)) Q := by
  classical
  refine le_antisymm (le_iInf fun μ ↦ le_iInf fun hμ ↦ ?_) (le_index d fun ρ hρ ↦ ?_)
  · refine le_of_le_of_eq (index_le d (μ := μ.mapDomain e) ?_) (by rw [sum_mapDomain_div he])
    rwa [hasseDeriv_rename he, eval_rename]
  · by_cases hs : (ρ.support : Set τ) ⊆ Set.range e
    · obtain ⟨μ, rfl⟩ : ∃ μ : σ →₀ ℕ, μ.mapDomain e = ρ :=
        ⟨comapDomain e ρ (he.injOn), mapDomain_comapDomain e he ρ hs⟩
      rw [sum_mapDomain_div he]
      refine index_le (fun j ↦ d (e j)) ?_
      rwa [hasseDeriv_rename he, eval_rename] at hρ
    · obtain ⟨j, hj, hjr⟩ := exists_ne_zero_notMem_range hs
      exact absurd (by rw [hasseDeriv_rename_eq_zero hj hjr, map_zero]) hρ

end IndexRename

/-! ### The index of a sum, a product and a determinant -/

section Shapes

variable {σ R : Type*} [CommRing R] (d : σ → ℝ)

/-- The index is unchanged by a sign. -/
theorem index_neg (α : σ → R) (P : MvPolynomial σ R) : index d α (-P) = index d α P := by
  have h : ∀ Q : MvPolynomial σ R, index d α (-Q) ≤ index d α Q := fun Q ↦
    le_index d fun μ hμ ↦ index_le d (μ := μ)
      (by rw [map_neg, map_neg]; exact neg_ne_zero.mpr hμ)
  refine le_antisymm (h P) ?_
  have hb := h (-P)
  rwa [neg_neg] at hb

/-- **The ultrametric inequality over a `Finset`.** -/
theorem le_index_sum (hd : ∀ j, 0 ≤ d j) (α : σ → R) {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ R) {c : ℝ≥0∞} (h : ∀ a ∈ s, c ≤ index d α (f a)) :
    c ≤ index d α (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [index_zero, le_top]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine le_trans (le_min (h a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)))
        (le_index_add d hd α _ _)

/-- **The index of a finite product is the sum of the indices.** -/
theorem index_prod [NoZeroDivisors R] [Nontrivial R] (hd : ∀ j, 0 ≤ d j) (α : σ → R)
    {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    index d α (∏ a ∈ s, f a) = ∑ a ∈ s, index d α (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [index_eq_weightedOrder d hd, map_one, weightedOrder_one]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, index_mul d hd, ih]

end Shapes

/-! ### The index is at most the number of variables -/

section Card

variable {σ R : Type*} [Fintype σ] [CommRing R] {d : σ → ℝ}

/-- **A polynomial of partial degrees at most `d` has index at most the number of variables.**
The bound is what keeps the conclusion of Roth's lemma non-vacuous once the parameter `σ` of the
lemma is close to `1`. -/
theorem index_le_card (hd : ∀ j, 0 < d j) {P : MvPolynomial σ R} (hP : P ≠ 0)
    (hdeg : ∀ j, (P.degreeOf j : ℝ) ≤ d j) (α : σ → R) :
    index d α P ≤ (Fintype.card σ : ℝ≥0∞) := by
  classical
  have ht : taylorAt α P ≠ 0 := fun h ↦ hP (taylorAt_eq_zero_iff.mp h)
  obtain ⟨μ, hμ⟩ : ∃ μ, (taylorAt α P).coeff μ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact ht (MvPolynomial.ext _ _ fun ν ↦ by simp [hc ν])
  have hne : eval α (hasseDeriv μ P) ≠ 0 := by rwa [← coeff_taylorAt]
  have hbound : ∀ j, (μ j : ℝ) ≤ d j := fun j ↦ by
    by_contra hlt
    exact hne (by rw [hasseDeriv_eq_zero_of_lt (j := j)
      (by exact_mod_cast lt_of_le_of_lt (hdeg j) (not_le.mp hlt)), map_zero])
  refine le_trans (index_le d hne) ?_
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (μ.sum fun j k ↦ (k : ℝ) / d j) = ∑ j ∈ μ.support, (μ j : ℝ) / d j := rfl
    _ ≤ ∑ _j ∈ μ.support, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ (div_le_one (hd j)).mpr (hbound j)
    _ ≤ (Fintype.card σ : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast Finset.card_le_univ μ.support

end Card

end MvPolynomial

end
end Upstream58

-- Upstream file DiophantineApproximation/RothBaseCase.lean
section Upstream59
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# Roth's lemma in one variable

The base case of Roth's lemma (Bombieri–Gubler, Lemma 6.3.9) is an inequality about a *root*:
if `P` has a zero of multiplicity `k` at `ξ`, then `(X - ξ) ^ k` divides `P`, and Gelfond's
inequality in its lower half bounds the height of a factor by the height of the product. The
height of `(X - ξ) ^ k` is at least `mulHeight₁ ξ ^ k`, because its coefficient vector contains
both `(-ξ) ^ k` and `1` — the leading coefficient of a monic polynomial — so the two-element
vector `![ξ ^ k, 1]` whose height *is* `mulHeight₁ ξ ^ k` is a subfamily of it.

The result is `index * d * h(ξ) ≤ h(P) + d * totalWeight K * log 2`, the book's constant `log 2`
exactly, and the layer's statement asks for `4` in that place — which is the room the induction
needs at every later step.

## Main results

* `Polynomial.mulHeight₁_pow_le_mulHeight_X_sub_C_pow`: the height of `(X - C a) ^ k`.
* `Polynomial.rootMultiplicity_mul_logHeight₁_le`: the estimate, for a univariate polynomial.
* `MvPolynomial.index_le_base`: the estimate in the shape the induction of Roth's lemma consumes,
  for a polynomial in one variable and weight `e`.

## Implementation notes

⚠ **The `4` in the hypothesis is what makes the base case usable, and the reason is not the
`log 2`.** The hypothesis of Roth's lemma reads `h(P) + 4 m d ≤ σ d h(ξ)`, and the base case
needs `h(P) + d h(ξ) log 2 ≤ σ d h(ξ)`: any constant at least `log 2` in the hypothesis would
do here. The constant `4` is fixed by the *inductive* step, where the height of the determinant
of derivatives costs `log p! + 2 (∑ j, d j) log 2 ≤ 4 d` per row.

⚠ **`0 < totalWeight K` is not decoration.** At `totalWeight K = 0` the hypothesis is
`h(P) ≤ σ d h(ξ)` with both sides allowed to vanish, and nothing bounds the multiplicity. That is
why this layer is stated over a number field rather than over an arbitrary field with
`AdmissibleAbsValues`: Roth's theorem is false over function fields.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Lemma 6.3.9.

This is part of Layer 2.7 of the `DiophantineApproximation` roadmap.
-/

section

open Height AdmissibleAbsValues

open scoped ENNReal

namespace Polynomial

variable {K : Type*} [Field K] [NumberField K]

/-- **The height of `(X - C a) ^ k` is at least `mulHeight₁ a ^ k`.** Its coefficient vector
contains `(-a) ^ k` in degree `0` and `1` in degree `k`, so `![(-a) ^ k, 1]` is a subfamily. -/
theorem mulHeight₁_pow_le_mulHeight_X_sub_C_pow (a : K) (k : ℕ) :
    mulHeight₁ a ^ k ≤ ((X - C a) ^ k).mulHeight := by
  have hmonic : (((X : K[X]) - C a) ^ k).Monic := (monic_X_sub_C a).pow k
  have hc0 : (((X : K[X]) - C a) ^ k).coeff 0 = (-a) ^ k := by
    rw [coeff_zero_eq_eval_zero]
    simp
  have hck : (((X : K[X]) - C a) ^ k).coeff (((X : K[X]) - C a) ^ k).natDegree = 1 :=
    hmonic.coeff_natDegree
  have hcomp : ![(-a) ^ k, (1 : K)]
      = (fun i : Fin ((((X : K[X]) - C a) ^ k).natDegree + 1) ↦
          (((X : K[X]) - C a) ^ k).coeff (i : ℕ))
        ∘ ![0, Fin.last _] := by
    funext i
    fin_cases i
    · simpa using hc0.symm
    · simpa using hck.symm
  have hle : Height.mulHeight ![(-a) ^ k, (1 : K)] ≤ ((X - C a) ^ k).mulHeight := by
    rw [mulHeight_eq_mulHeight_coeff, hcomp]
    exact Height.mulHeight_comp_le _ _
  refine le_of_eq_of_le ?_ hle
  rw [← mulHeight₁_eq_mulHeight, mulHeight₁_pow, mulHeight₁_neg]

/-- **Roth's lemma in one variable** (Bombieri–Gubler, Lemma 6.3.9). -/
theorem rootMultiplicity_mul_logHeight₁_le {q : K[X]} (hq : q ≠ 0) (a : K) :
    (q.rootMultiplicity a : ℝ) * logHeight₁ a
      ≤ q.logHeight + (q.natDegree : ℝ) * totalWeight K * Real.log 2 := by
  obtain ⟨R, hR⟩ := pow_rootMultiplicity_dvd q a
  have hp0 : (((X : K[X]) - C a) ^ q.rootMultiplicity a) ≠ 0 :=
    pow_ne_zero _ (X_sub_C_ne_zero a)
  have hR0 : R ≠ 0 := fun h ↦ hq (by rw [hR, h, mul_zero])
  have hdegsum : (((X : K[X]) - C a) ^ q.rootMultiplicity a).natDegree + R.natDegree
      = q.natDegree := by
    conv_rhs => rw [hR]
    rw [natDegree_mul hp0 hR0]
  have hgel := mulHeight_mul_mulHeight_le hp0 hR0
  rw [hdegsum, ← hR] at hgel
  have hstep : mulHeight₁ a ^ q.rootMultiplicity a
      ≤ 2 ^ (q.natDegree * totalWeight K) * q.mulHeight := by
    refine le_trans (mulHeight₁_pow_le_mulHeight_X_sub_C_pow a _) (le_trans ?_ hgel)
    exact le_mul_of_one_le_right (mulHeight_pos _).le R.one_le_mulHeight
  have hlog := Real.log_le_log (by positivity) hstep
  rw [Real.log_pow, ← logHeight₁_eq_log_mulHeight₁, ← logHeight₁_pow,
    Real.log_mul (by positivity) (mulHeight_ne_zero q), Real.log_pow,
    ← logHeight_eq_log_mulHeight] at hlog
  refine le_trans (le_of_eq ?_) (le_of_le_of_eq hlog (by push_cast; ring))
  rw [logHeight₁_pow]

end Polynomial

namespace MvPolynomial

variable {σ : Type*} [Unique σ] {K : Type*} [Field K] [NumberField K]

/-- The exponents of a polynomial in one variable are its degrees. -/
noncomputable def uniqueSingleEquiv (σ : Type*) [Unique σ] : ℕ ≃ (σ →₀ ℕ) where
  toFun n := Finsupp.single default n
  invFun ν := ν default
  left_inv n := by simp
  right_inv ν := (Finsupp.unique_single ν).symm

/-- The height of a polynomial in one variable is the height of the univariate polynomial it
corresponds to. -/
theorem mulHeight_uniqueAlgEquiv (P : MvPolynomial σ K) :
    (uniqueAlgEquiv K σ P).mulHeight = P.mulHeight := by
  rw [Polynomial.mulHeight, MvPolynomial.mulHeight, ← Finsupp.mulHeight_coe_eq,
    ← Finsupp.mulHeight_coe_eq, ← Height.mulHeight_comp_equiv (uniqueSingleEquiv σ)]
  exact congrArg Height.mulHeight (funext fun n ↦ coeff_uniqueAlgEquiv (R := K) (σ := σ) P n)

omit [NumberField K] in
/-- The degree of the univariate polynomial corresponding to a polynomial in one variable. -/
theorem natDegree_uniqueAlgEquiv_le {P : MvPolynomial σ K} {e : ℕ} (hdeg : P.degreeOf default ≤ e) :
    (uniqueAlgEquiv K σ P).natDegree ≤ e := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
  rw [coeff_uniqueAlgEquiv]
  by_contra hc
  have hle := degreeOf_le_iff.mp (le_refl (P.degreeOf default)) _ (mem_support_iff.mpr hc)
  rw [Finsupp.single_eq_same] at hle
  omega

/-- **The base case of Roth's lemma**, in the shape the induction consumes. -/
theorem index_le_base {P : MvPolynomial σ K} (hP : P ≠ 0) {e : ℕ} (he : 1 ≤ e)
    (hdeg : P.degreeOf default ≤ e) (ξ : σ → K) {s : ℝ} (hs : 0 < s)
    (hheight : P.logHeight + 4 * e * totalWeight K ≤ s * (e * logHeight₁ (ξ default))) :
    index (fun _ ↦ (e : ℝ)) ξ P ≤ ENNReal.ofReal s := by
  set q : Polynomial K := uniqueAlgEquiv K σ P with hqdef
  have hq0 : q ≠ 0 := fun h ↦ hP ((uniqueAlgEquiv K σ).injective (by rw [← hqdef, h, map_zero]))
  have hep : (0 : ℝ) < e := by exact_mod_cast he
  have htw : (0 : ℝ) < totalWeight K := by
    rw [NumberField.totalWeight_eq_finrank]
    exact_mod_cast Module.finrank_pos
  have hL : 0 ≤ P.logHeight := MvPolynomial.logHeight_nonneg P
  have h4 : (0 : ℝ) < 4 * e * totalWeight K := by positivity
  have hh1 : 0 < logHeight₁ (ξ default) := by
    by_contra hle
    push Not at hle
    nlinarith [hheight, hL, h4, mul_pos hs hep, hle]
  have hbase := Polynomial.rootMultiplicity_mul_logHeight₁_le hq0 (ξ default)
  rw [Polynomial.logHeight_eq_log_mulHeight, mulHeight_uniqueAlgEquiv,
    ← MvPolynomial.logHeight_eq_log_mulHeight] at hbase
  have hdq : (q.natDegree : ℝ) ≤ e := by exact_mod_cast natDegree_uniqueAlgEquiv_le hdeg
  have hlog2 : Real.log 2 ≤ 4 := le_trans (Real.log_le_sub_one_of_pos two_pos) (by norm_num)
  have hk : (q.rootMultiplicity (ξ default) : ℝ) ≤ s * e := by
    have h1 : (q.rootMultiplicity (ξ default) : ℝ) * logHeight₁ (ξ default)
        ≤ s * (e * logHeight₁ (ξ default)) := by
      refine le_trans hbase (le_trans ?_ hheight)
      have hlog0 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hstep : (q.natDegree : ℝ) * Real.log 2 ≤ (e : ℝ) * 4 :=
        mul_le_mul hdq hlog2 hlog0 (by positivity)
      have hfin : (q.natDegree : ℝ) * totalWeight K * Real.log 2 ≤ 4 * e * totalWeight K := by
        nlinarith [hstep, htw.le]
      linarith
    nlinarith [h1, hh1]
  have hidx : index (fun _ ↦ (e : ℝ)) ξ P
      = ENNReal.ofReal (e : ℝ)⁻¹ * (q.rootMultiplicity (ξ default) : ℝ≥0∞) := by
    have hξ : ξ = fun _ ↦ ξ default := funext fun j ↦ by rw [Subsingleton.elim j default]
    rw [show (fun _ : σ ↦ (e : ℝ)) = fun _ : σ ↦ (e : ℝ) * 1 by funext; ring,
      index_const_mul_weights _ hep (fun _ ↦ zero_le_one), hξ, index_of_unique _ hP]
  rw [hidx, ← ENNReal.ofReal_natCast]
  calc ENNReal.ofReal (e : ℝ)⁻¹ * ENNReal.ofReal (q.rootMultiplicity (ξ default) : ℝ)
      ≤ ENNReal.ofReal (e : ℝ)⁻¹ * ENNReal.ofReal (s * e) := by
        gcongr
    _ = ENNReal.ofReal s := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

end MvPolynomial

end
end Upstream59

-- Upstream file DiophantineApproximation/Wronskian.lean
section Upstream60
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/










-- Used only by the acceptance criteria.


/-!
# The Wronskian of several polynomials

The **Wronskian** of `n` polynomials in one variable is the determinant of the matrix whose
`i`-th row is the `i`-th derivative of each of them. Mathlib has the case `n = 2` as
`Polynomial.wronskian`; this file has the determinant for every `n`, in the two normalisations
that differ by the factor `∏ i, i !` — ordinary derivatives and Hasse derivatives — and the
criterion they exist for: over a field of characteristic zero the Wronskian is nonzero **exactly**
when the polynomials are linearly independent over the field.

The proof of the hard half is by leading coefficients, not by the classical argument that
differentiates a relation with coefficients in the field of rational functions. Every term of the
Leibniz expansion of the Wronskian has the same degree, namely `∑ j, deg ψ j - ∑ i, i`, because
differentiating `i` times lowers the degree by `i` whichever column it happens in. So the top
coefficient of the Wronskian is a determinant of *numbers*: replace the family by one with
pairwise distinct degrees `d j`, which spans the same space, and that determinant is the matrix
of binomial coefficients `(d j).choose i`. It is nonzero because a polynomial with `n` terms
cannot vanish to order `n` at `1` — apply the Euler operator `p ↦ X p'`, which lowers the order of
vanishing at `1` by at most one and acts on `X ^ d` by the scalar `d`, and read off a Vandermonde
determinant in the exponents.

## Main results

* `Polynomial.wronskianDet` and `Polynomial.hasseWronskianDet`: the two determinants, and
  `Polynomial.wronskianDet_eq_C_mul` between them.
* `Polynomial.wronskianDet_fin_two`: Mathlib's `Polynomial.wronskian` is the case `n = 2`.
* `Polynomial.linearIndependent_iff_wronskianDet_ne_zero` and its Hasse form: **the criterion**,
  over a field of characteristic zero.
* `Polynomial.det_choose_ne_zero`: the binomial determinant of `n` distinct exponents is nonzero
  — the arithmetic content of the milestone.
* `Polynomial.exists_natDegree_injective`: a linearly independent family spans the same space as
  one with pairwise distinct degrees.
* `Polynomial.coeff_mul_of_natDegree_le` and `Polynomial.coeff_prod_of_natDegree_le'`: the
  coefficient of a product at the sum of individual degree bounds. Mathlib's
  `Polynomial.coeff_prod_of_natDegree_le` is the case of one bound shared by all the factors,
  which is not the case that arises here.

## Implementation notes

⚠ **Characteristic zero is essential, and the rejection test is one line.** Over `ZMod 2` the
polynomials `1` and `X ^ 2` are linearly independent and both Wronskians vanish; the same happens
over `ZMod p` with `1` and `X ^ p`. Characteristic zero enters twice, in the binomial determinant
and in the passage between the two normalisations, and both uses are essential.

⚠ **The easy half needs no hypothesis on the characteristic and no derivative property.** A
linear relation over the field is a relation between the *columns* of the matrix, which is enough
to kill the determinant over the integral domain `K[X]`; the proof never differentiates anything.

⚠ **The Hasse normalisation is the one that generalises.** Layer 2.4's several-variable statement
differentiates with `MvPolynomial.hasseDeriv`, because that is the derivative that survives in
positive characteristic and the one Layer 2.1 builds; the ordinary determinant is `∏ i, i !` times
it, so in characteristic zero the two criteria are the same statement. The `n = 2` compatibility
with Mathlib is in the ordinary normalisation, where `hasseDeriv 1 = derivative` makes it an
identity.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Proposition 6.3.10, of which this is the one-variable case that the Kronecker substitution reduces
the several-variable statement to.

This is Layer 2.4 of the `DiophantineApproximation` roadmap.
-/

section

noncomputable section

namespace Polynomial

/-! ### The coefficient of a product at the sum of the degree bounds -/

variable {R : Type*} [CommSemiring R] {ι : Type*}

/-- If `p` has degree at most `a` and `q` degree at most `b`, the coefficient of `p * q` at
`a + b` is the product of the two coefficients there. -/
theorem coeff_mul_of_natDegree_le {p q : R[X]} {a b : ℕ} (hp : p.natDegree ≤ a)
    (hq : q.natDegree ≤ b) : (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_single (a, b) (fun x hx hne ↦ ?_) fun h ↦ ?_
  · rcases le_or_gt x.1 a with h1 | h1
    · have hx' := Finset.mem_antidiagonal.mp hx
      have hne' : ¬(x.1 = a ∧ x.2 = b) := fun h ↦ hne (Prod.ext_iff.mpr ⟨h.1, h.2⟩)
      rw [coeff_eq_zero_of_natDegree_lt (hq.trans_lt (by omega)), mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt h1), zero_mul]
  · exact absurd (by simp : ((a, b) : ℕ × ℕ) ∈ Finset.antidiagonal (a + b)) h

/-- The coefficient of a product at the sum of individual degree bounds is the product of the
coefficients there. Mathlib's `Polynomial.coeff_prod_of_natDegree_le` is the case of one bound
shared by every factor. -/
theorem coeff_prod_of_natDegree_le' (s : Finset ι) (f : ι → R[X]) (m : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ m i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, m i) = ∏ i ∈ s, (f i).coeff (m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
        coeff_mul_of_natDegree_le (h a (Finset.mem_insert_self a s))
          ((Polynomial.natDegree_prod_le s f).trans (Finset.sum_le_sum fun i hi ↦
            h i (Finset.mem_insert_of_mem hi))),
        ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]

/-! ### The two Wronskian determinants -/

variable {S : Type*} [CommRing S] {n : ℕ}

/-- The **Wronskian matrix** of a family of polynomials: the entry `(i, j)` is the `i`-th
derivative of `ψ j`. -/
def wronskianMatrix (ψ : Fin n → S[X]) : Matrix (Fin n) (Fin n) S[X] :=
  .of fun i j ↦ derivative^[i] (ψ j)

/-- The **Wronskian** of a family of polynomials, the determinant of `wronskianMatrix`. -/
def wronskianDet (ψ : Fin n → S[X]) : S[X] := (wronskianMatrix ψ).det

/-- The **Hasse–Wronskian matrix**: the entry `(i, j)` is the `i`-th Hasse derivative of `ψ j`. -/
def hasseWronskianMatrix (ψ : Fin n → S[X]) : Matrix (Fin n) (Fin n) S[X] :=
  .of fun i j ↦ hasseDeriv i (ψ j)

/-- The **Hasse–Wronskian** of a family of polynomials, the determinant of
`hasseWronskianMatrix`. It differs from `wronskianDet` by the factor `∏ i, i !`. -/
def hasseWronskianDet (ψ : Fin n → S[X]) : S[X] := (hasseWronskianMatrix ψ).det

@[simp]
theorem wronskianMatrix_apply (ψ : Fin n → S[X]) (i j : Fin n) :
    wronskianMatrix ψ i j = derivative^[i] (ψ j) := rfl

@[simp]
theorem hasseWronskianMatrix_apply (ψ : Fin n → S[X]) (i j : Fin n) :
    hasseWronskianMatrix ψ i j = hasseDeriv i (ψ j) := rfl

/-- **Mathlib's Wronskian is the case `n = 2`.** -/
theorem wronskianDet_fin_two (a b : S[X]) : wronskianDet ![a, b] = wronskian a b := by
  simp [wronskianDet, wronskianMatrix, Matrix.det_fin_two, wronskian]
  ring

/-- The two normalisations differ by the factor `∏ i, i !`. -/
theorem wronskianDet_eq_C_mul (ψ : Fin n → S[X]) :
    wronskianDet ψ = C (∏ i : Fin n, (Nat.factorial (i : ℕ) : S)) * hasseWronskianDet ψ := by
  have hrow : wronskianMatrix ψ
      = Matrix.diagonal (fun i : Fin n ↦ (C (Nat.factorial (i : ℕ) : S) : S[X]))
        * hasseWronskianMatrix ψ := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.diagonal_mul, wronskianMatrix_apply, hasseWronskianMatrix_apply,
      ← factorial_smul_hasseDeriv (k := (i : ℕ))]
    simp [nsmul_eq_mul]
  rw [wronskianDet, hrow, Matrix.det_mul, Matrix.det_diagonal, hasseWronskianDet, map_prod]

/-! ### The binomial determinant -/

variable {K : Type*} [Field K]

/-- If `(X - a) ^ (m + 1)` divides `p`, then `(X - a) ^ m` divides its derivative. -/
theorem dvd_derivative_of_pow_succ_dvd {a : K} {m : ℕ} {p : K[X]}
    (h : ((X : K[X]) - C a) ^ (m + 1) ∣ p) : ((X : K[X]) - C a) ^ m ∣ derivative p := by
  obtain ⟨q, rfl⟩ := h
  rw [derivative_mul, derivative_pow, derivative_X_sub_C, mul_one, Nat.add_sub_cancel]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) q)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ m)) _)

/-- **A polynomial with `n` terms does not vanish to order `n` at `1`.** The Euler operator
`p ↦ X p'` lowers the order of vanishing at `1` by at most one and multiplies `X ^ d` by `d`, so
`n` applications of it turn the hypothesis into a Vandermonde system in the exponents. -/
theorem eq_zero_of_pow_dvd_sum [CharZero K] {n : ℕ} {c : Fin n → K} {d : Fin n → ℕ}
    (hd : Function.Injective d)
    (hdvd : ((X : K[X]) - C 1) ^ n ∣ ∑ j, C (c j) * X ^ d j) : c = 0 := by
  classical
  set f : K[X] := ∑ j, C (c j) * X ^ d j with hf
  have hterm : ∀ (u : K) (k : ℕ),
      (X : K[X]) * derivative (C u * X ^ k) = C (u * (k : K)) * X ^ k := by
    intro u k
    cases k with
    | zero => simp
    | succ k => rw [derivative_C_mul, derivative_X_pow, C_mul, Nat.add_sub_cancel]; ring
  have hstep : ∀ b : Fin n → K, (X : K[X]) * derivative (∑ j, C (b j) * X ^ d j)
      = ∑ j, C (b j * (d j : K)) * X ^ d j := fun b ↦ by
    rw [derivative_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hterm (b j) (d j)
  have hiter : ∀ i : ℕ, (fun p ↦ (X : K[X]) * derivative p)^[i] f
      = ∑ j, C (c j * (d j : K) ^ i) * X ^ d j := by
    intro i
    induction i with
    | zero => simp [hf]
    | succ i ih =>
        rw [Function.iterate_succ_apply', ih, hstep]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ, mul_assoc]
  have hdvd' : ∀ i, i ≤ n → ((X : K[X]) - C 1) ^ (n - i)
      ∣ (fun p ↦ (X : K[X]) * derivative p)^[i] f := by
    intro i
    induction i with
    | zero => simpa using hdvd
    | succ i ih =>
        intro hi
        have h2 := ih (by omega)
        rw [show n - i = (n - (i + 1)) + 1 by omega] at h2
        rw [Function.iterate_succ_apply']
        exact (dvd_derivative_of_pow_succ_dvd h2).mul_left X
  have hroot : ∀ i : Fin n, ∑ j, c j * (d j : K) ^ (i : ℕ) = 0 := by
    intro i
    have h1 : ((X : K[X]) - C 1) ∣ (fun p ↦ (X : K[X]) * derivative p)^[(i : ℕ)] f :=
      dvd_trans (dvd_pow_self _ (by have := i.isLt; omega)) (hdvd' i i.isLt.le)
    obtain ⟨q, hq⟩ := h1
    have h2 : ((fun p ↦ (X : K[X]) * derivative p)^[(i : ℕ)] f).eval 1 = 0 := by
      rw [hq]; simp
    rw [hiter, eval_finsetSum] at h2
    simpa using h2
  have hvan : (Matrix.vandermonde fun j ↦ (d j : K)).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr fun x y h ↦ hd (Nat.cast_injective h)
  have hker : (Matrix.vandermonde fun j ↦ (d j : K)).transpose.mulVec c = 0 := by
    funext i
    have h := hroot i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  exact Matrix.eq_zero_of_mulVec_eq_zero (by rwa [Matrix.det_transpose]) hker

/-- **The binomial determinant.** For `n` pairwise distinct exponents `d j`, the matrix of
binomial coefficients `(d j).choose i` with `i < n` is invertible over a field of characteristic
zero. Its columns are the first `n` coefficients of `(X + 1) ^ d j`, so a kernel vector is a
polynomial with `n` terms vanishing to order `n` at `1`. -/
theorem det_choose_ne_zero [CharZero K] {n : ℕ} {d : Fin n → ℕ} (hd : Function.Injective d) :
    (Matrix.of fun (i j : Fin n) ↦ (((d j).choose (i : ℕ) : ℕ) : K)).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine hc0 (eq_zero_of_pow_dvd_sum hd ?_)
  have htaylor : taylor (1 : K) (∑ j, C (c j) * X ^ d j)
      = ∑ j, C (c j) * (X + C 1) ^ d j := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [taylor_apply, mul_comp, C_comp, X_pow_comp]
  have hcoeff : ∀ i < n, (taylor (1 : K) (∑ j, C (c j) * X ^ d j)).coeff i = 0 := by
    intro i hi
    have h := congrFun hc ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h
    rw [htaylor, finsetSum_coeff]
    simp only [coeff_C_mul, C_1, coeff_X_add_one_pow]
    rw [← h]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  obtain ⟨g, hg⟩ := (X_pow_dvd_iff (n := n)).mpr hcoeff
  refine ⟨g.comp ((X : K[X]) - C 1), ?_⟩
  have h := congrArg (fun p ↦ p.comp ((X : K[X]) - C 1)) hg
  simp only [taylor_apply, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X,
    mul_comp, pow_comp] at h
  exact h

/-! ### A family with pairwise distinct degrees -/

/-- **Echelon basis.** A linearly independent family of polynomials over a field spans the same
space as a family with pairwise distinct degrees: one element of each degree occurring in the span
already spans it, so there are at least `n` such degrees. -/
theorem exists_natDegree_injective {n : ℕ} {ψ : Fin n → K[X]} (hψ : LinearIndependent K ψ) :
    ∃ g : Fin n → K[X], (∀ i, g i ∈ Submodule.span K (Set.range ψ)) ∧ (∀ i, g i ≠ 0) ∧
      Function.Injective fun i ↦ (g i).natDegree := by
  classical
  set V : Submodule K K[X] := Submodule.span K (Set.range ψ) with hV
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ f ∈ V, f.natDegree ≤ B := by
    refine ⟨Finset.univ.sup fun j ↦ (ψ j).natDegree, fun f hf ↦ ?_⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hf
    refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    rw [smul_eq_C_mul]
    exact (natDegree_C_mul_le _ _).trans
      (Finset.le_sup (f := fun j ↦ (ψ j).natDegree) (Finset.mem_univ j))
  set D : Finset ℕ := (Finset.range (B + 1)).filter
    (fun m ↦ ∃ f ∈ V, f ≠ 0 ∧ f.natDegree = m) with hD
  have hex : ∀ m : ℕ, ∃ f : K[X], m ∈ D → (f ∈ V ∧ f ≠ 0 ∧ f.natDegree = m) := by
    intro m
    by_cases hm : m ∈ D
    · obtain ⟨f, hf1, hf2, hf3⟩ := (Finset.mem_filter.mp hm).2
      exact ⟨f, fun _ ↦ ⟨hf1, hf2, hf3⟩⟩
    · exact ⟨0, fun h ↦ absurd h hm⟩
  choose g hg using hex
  have hmemD : ∀ f ∈ V, f ≠ 0 → f.natDegree ∈ D := fun f hf hf0 ↦
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hB f hf)), f, hf, hf0, rfl⟩
  have hspan : ∀ m : ℕ, ∀ f ∈ V, f.natDegree = m → f ∈ Submodule.span K (g '' ↑D) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro f hf hfdeg
      rcases eq_or_ne f 0 with rfl | hf0
      · exact Submodule.zero_mem _
      have hmD : m ∈ D := hfdeg ▸ hmemD f hf hf0
      obtain ⟨hgV, hg0, hgdeg⟩ := hg m hmD
      set c : K := f.leadingCoeff / (g m).leadingCoeff with hc
      have hcne : c ≠ 0 :=
        div_ne_zero (leadingCoeff_ne_zero.mpr hf0) (leadingCoeff_ne_zero.mpr hg0)
      have hmem : C c * g m ∈ Submodule.span K (g '' ↑D) := by
        rw [← smul_eq_C_mul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hmD, rfl⟩)
      have hCmemV : C c * g m ∈ V := by
        rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ hgV
      have hdeg : (f - C c * g m).degree < f.degree := by
        refine degree_sub_lt_left ?_ hf0 ?_
        · rw [degree_C_mul hcne, degree_eq_natDegree hf0, degree_eq_natDegree hg0, hfdeg, hgdeg]
        · rw [leadingCoeff_mul, leadingCoeff_C, hc,
            div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hg0)]
      rcases eq_or_ne (f - C c * g m) 0 with h0 | h0
      · rw [sub_eq_zero] at h0
        exact h0 ▸ hmem
      · have hlt : (f - C c * g m).natDegree < m := by
          have h := natDegree_lt_natDegree h0 hdeg
          rwa [hfdeg] at h
        have hsub := ih _ hlt (f - C c * g m) (Submodule.sub_mem _ hf hCmemV) rfl
        have hfeq : f = (f - C c * g m) + C c * g m := by ring
        rw [hfeq]
        exact Submodule.add_mem _ hsub hmem
  have hcard : n ≤ D.card := by
    have h1 : Module.finrank K V = n := by
      rw [hV, finrank_span_eq_card hψ, Fintype.card_fin]
    have : FiniteDimensional K (Submodule.span K ((D.image g : Finset K[X]) : Set K[X])) :=
      FiniteDimensional.span_of_finite _ (Finset.finite_toSet _)
    have h2 : V ≤ Submodule.span K ((D.image g : Finset K[X]) : Set K[X]) := by
      intro f hf
      refine Submodule.span_mono ?_ (hspan _ f hf rfl)
      rintro x ⟨m, hm, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, hm, rfl⟩)
    calc n = Module.finrank K V := h1.symm
      _ ≤ Module.finrank K (Submodule.span K ((D.image g : Finset K[X]) : Set K[X])) :=
          Submodule.finrank_mono h2
      _ ≤ (D.image g).card := finrank_span_finset_le_card _
      _ ≤ D.card := Finset.card_image_le
  obtain ⟨t, htD, htcard⟩ := Finset.exists_subset_card_eq hcard
  have hmem : ∀ i : Fin n, ((t.orderIsoOfFin htcard i : ℕ)) ∈ D :=
    fun i ↦ htD (t.orderIsoOfFin htcard i).2
  refine ⟨fun i ↦ g (t.orderIsoOfFin htcard i), fun i ↦ (hg _ (hmem i)).1,
    fun i ↦ (hg _ (hmem i)).2.1, fun i₁ i₂ h ↦ ?_⟩
  have h1 := (hg _ (hmem i₁)).2.2
  have h2 := (hg _ (hmem i₂)).2.2
  exact (t.orderIsoOfFin htcard).injective (Subtype.ext (by rw [← h1, ← h2]; exact h))

/-! ### The top coefficient of the Wronskian -/

/-- Every term of the Leibniz expansion of the Hasse–Wronskian sits in the same degree, and its
coefficient there is a product of binomial coefficients: differentiating `i` times lowers a degree
by `i`, whichever column it is done in. -/
theorem coeff_prod_hasseDeriv {n : ℕ} (g : Fin n → K[X]) (τ : Equiv.Perm (Fin n)) :
    (∏ i, hasseDeriv (τ i : ℕ) (g i)).coeff ((∑ i, (g i).natDegree) - ∑ i : Fin n, (i : ℕ))
      = (∏ i, (g i).leadingCoeff) * ∏ i, (((g i).natDegree.choose (τ i : ℕ) : ℕ) : K) := by
  classical
  by_cases hgood : ∀ i, (τ i : ℕ) ≤ (g i).natDegree
  · have hsum : ∑ i, ((g i).natDegree - (τ i : ℕ))
        = (∑ i, (g i).natDegree) - ∑ i : Fin n, (i : ℕ) := by
      have h1 : (∑ i, ((g i).natDegree - (τ i : ℕ))) + ∑ i, ((τ i : ℕ))
          = ∑ i, (g i).natDegree := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hgood i)
      have h2 : ∑ i, ((τ i : ℕ)) = ∑ i : Fin n, (i : ℕ) := Equiv.sum_comp τ fun i ↦ (i : ℕ)
      omega
    rw [← hsum, coeff_prod_of_natDegree_le' _ _ _ fun i _ ↦ natDegree_hasseDeriv_le _ _,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hasseDeriv_coeff, Nat.sub_add_cancel (hgood i), coeff_natDegree, mul_comm]
  · simp only [not_forall, not_le] at hgood
    obtain ⟨i₀, hi₀⟩ := hgood
    have h1 : hasseDeriv (τ i₀ : ℕ) (g i₀) = 0 := hasseDeriv_eq_zero_of_lt_natDegree _ _ hi₀
    have h2 : (((g i₀).natDegree.choose (τ i₀ : ℕ) : ℕ) : K) = 0 := by
      rw [Nat.choose_eq_zero_of_lt hi₀, Nat.cast_zero]
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) h1, coeff_zero,
      show (∏ i, (((g i).natDegree.choose (τ i : ℕ) : ℕ) : K)) = 0 from
        Finset.prod_eq_zero (Finset.mem_univ i₀) h2, mul_zero]

/-- **The top coefficient of the Hasse–Wronskian is a binomial determinant.** -/
theorem coeff_hasseWronskianDet {n : ℕ} (g : Fin n → K[X]) :
    (hasseWronskianDet g).coeff ((∑ i, (g i).natDegree) - ∑ i : Fin n, (i : ℕ))
      = (∏ i, (g i).leadingCoeff)
        * (Matrix.of fun (i j : Fin n) ↦ (((g j).natDegree.choose (i : ℕ) : ℕ) : K)).det := by
  classical
  rw [hasseWronskianDet, Matrix.det_apply', finsetSum_coeff, Matrix.det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hc : ((Equiv.Perm.sign τ : ℤ) : K[X]) = C ((Equiv.Perm.sign τ : ℤ) : K) := by simp
  simp only [hasseWronskianMatrix, Matrix.of_apply]
  rw [hc, coeff_C_mul, coeff_prod_hasseDeriv]
  ring

/-! ### The criterion -/

/-- **The hard half.** Over a field of characteristic zero the Hasse–Wronskian of a linearly
independent family is not the zero polynomial: pass to a family with pairwise distinct degrees,
whose Wronskian has a nonzero top coefficient. -/
theorem hasseWronskianDet_ne_zero [CharZero K] {n : ℕ} {ψ : Fin n → K[X]}
    (hψ : LinearIndependent K ψ) : hasseWronskianDet ψ ≠ 0 := by
  classical
  obtain ⟨g, hgV, hg0, hginj⟩ := exists_natDegree_injective hψ
  have hgdet : hasseWronskianDet g ≠ 0 := by
    intro h
    have hco := coeff_hasseWronskianDet g
    rw [h, coeff_zero] at hco
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ leadingCoeff_ne_zero.mpr (hg0 i))
      (det_choose_ne_zero hginj) hco.symm
  choose M hM using fun i ↦ (Submodule.mem_span_range_iff_exists_fun K).mp (hgV i)
  have hmat : hasseWronskianMatrix g
      = hasseWronskianMatrix ψ * Matrix.of fun k i ↦ C (M i k) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [hasseWronskianMatrix_apply, ← hM j, map_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [hasseWronskianMatrix_apply, Matrix.of_apply, map_smul, smul_eq_C_mul, mul_comm]
  intro h
  refine hgdet ?_
  rw [hasseWronskianDet, hmat, Matrix.det_mul, ← hasseWronskianDet, h, zero_mul]

/-- **The easy half**, in any characteristic: a linear relation between the polynomials is a
linear relation between the columns of the matrix, which kills the determinant over the integral
domain `K[X]`. No derivative property is used. -/
theorem hasseWronskianDet_eq_zero_of_not_linearIndependent {n : ℕ} {ψ : Fin n → K[X]}
    (hψ : ¬ LinearIndependent K ψ) : hasseWronskianDet ψ = 0 := by
  classical
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hψ
  have hker : (hasseWronskianMatrix ψ).mulVec (fun j ↦ C (c j)) = 0 := by
    funext i
    have hz : (hasseDeriv (i : ℕ)) (∑ j, c j • ψ j) = 0 := by rw [hc, map_zero]
    rw [map_sum] at hz
    simp only [Matrix.mulVec, dotProduct, hasseWronskianMatrix_apply, Pi.zero_apply]
    rw [← hz]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_C_mul, mul_comm]
  exact Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨fun j ↦ C (c j), fun h ↦ hi₀ (by simpa using congrFun h i₀), hker⟩

/-- **The Wronskian criterion, Hasse normalisation.** -/
theorem linearIndependent_iff_hasseWronskianDet_ne_zero [CharZero K] {n : ℕ} (ψ : Fin n → K[X]) :
    LinearIndependent K ψ ↔ hasseWronskianDet ψ ≠ 0 :=
  ⟨hasseWronskianDet_ne_zero, fun h ↦ by
    by_contra hn
    exact h (hasseWronskianDet_eq_zero_of_not_linearIndependent hn)⟩

/-- **The Wronskian criterion** (Bombieri–Gubler, Proposition 6.3.10 in one variable): `n`
polynomials over a field of characteristic zero are linearly independent exactly when the
determinant of their first `n` derivatives is not the zero polynomial. -/
theorem linearIndependent_iff_wronskianDet_ne_zero [CharZero K] {n : ℕ} (ψ : Fin n → K[X]) :
    LinearIndependent K ψ ↔ wronskianDet ψ ≠ 0 := by
  have hfac : (C (∏ i : Fin n, (Nat.factorial (i : ℕ) : K)) : K[X]) ≠ 0 := by
    rw [Ne, C_eq_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [linearIndependent_iff_hasseWronskianDet_ne_zero, wronskianDet_eq_C_mul]
  exact ⟨fun h ↦ mul_ne_zero hfac h, fun h hz ↦ h (by rw [hz, mul_zero])⟩

/-! ### Acceptance criteria -/

/-- **Acceptance test: Mathlib's two-polynomial Wronskian is the case `n = 2`.** -/
example (a b : ℚ[X]) : wronskianDet ![a, b] = wronskian a b := wronskianDet_fin_two a b

/-- **Acceptance test: the Wronskian of `1, X, X ^ 2` is `2`.** -/
example : wronskianDet ![(1 : ℚ[X]), X, X ^ 2] = 2 := by
  simp [wronskianDet, wronskianMatrix, Matrix.det_fin_three, Function.iterate_succ_apply']
  ring

/-- **Rejection test: characteristic zero is not decoration.** Over `ZMod 2` the polynomials `1`
and `X ^ 2` are linearly independent and every Wronskian of them vanishes, in either
normalisation; over `ZMod p` the same happens with `1` and `X ^ p`. -/
example : LinearIndependent (ZMod 2) ![(1 : (ZMod 2)[X]), X ^ 2] ∧
    wronskianDet ![(1 : (ZMod 2)[X]), X ^ 2] = 0 ∧
    hasseWronskianDet ![(1 : (ZMod 2)[X]), X ^ 2] = 0 := by
  have hd : derivative (X ^ 2 : (ZMod 2)[X]) = 0 := by
    rw [derivative_X_pow, show ((2 : ℕ) : ZMod 2) = 0 by decide, map_zero, zero_mul]
  refine ⟨LinearIndependent.pair_iff.mpr fun s t h ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · simpa [Polynomial.coeff_one] using congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) h
  · simpa [Polynomial.coeff_one] using congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 2) h
  · rw [wronskianDet_fin_two, wronskian, hd]
    simp
  · simp only [hasseWronskianDet, hasseWronskianMatrix, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.val_zero,
      Fin.val_one, hasseDeriv_zero', hasseDeriv_one', derivative_one, hd, mul_zero, sub_zero]

end Polynomial

end

end

end Upstream60

-- Upstream file DiophantineApproximation/GeneralizedWronskian.lean
section Upstream61
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






-- Used only by the acceptance criteria.


/-!
# Generalized Wronskians

A **generalized Wronskian** of `φ 1, …, φ n : MvPolynomial σ K` is a determinant
`det (∂_(μ i) (φ j))` of Hasse derivatives in which the `i`-th row differentiates at total order
at most `i`. Bombieri–Gubler's Proposition 6.3.10 says that over a field of characteristic zero
some generalized Wronskian is nonzero **exactly** when the `φ j` are linearly independent over
the field. It is what Roth's lemma differentiates with: the bound on the orders is what keeps the
degrees of the Wronskian under control, so it is part of the statement and not an afterthought.

The proof of the hard half is the Kronecker substitution, and the chain rule it needs is the
Taylor formula of Layer 2.1 rather than a Faà di Bruno formula. Substituting `X s ↦ T ^ e s` for
weights `e` that separate the finitely many exponent vectors occurring in the `φ j` — a choice
that exists because the weights `e t = x ^ ι t` fail only when `x` is a root of one of finitely
many nonzero integer polynomials — is injective on their span, so the images are linearly
independent in `K[T]` and the one-variable criterion of
`DiophantineApproximation/Wronskian.lean` applies to them. Evaluating that one-variable Wronskian
at a point `a` where it survives, and writing `T` as `a + U`, turns the substitution into
`X s ↦ (a + U) ^ e s - a ^ e s`, a family of polynomials **with zero constant term**; so the
coefficient of `U ^ i` in the image of a monomial `X ^ ν` vanishes as soon as `i < |ν|`. Reading
the `i`-th row of the one-variable Wronskian matrix through the Taylor expansion of `φ j` at the
point `a ^ e` therefore expresses it as a `K`-linear combination of the vectors
`(∂_ν φ j)(a ^ e)` with `|ν| ≤ i`, and expanding the determinant multilinearly in its rows
produces a nonzero generalized Wronskian of admissible orders.

## Main results

* `MvPolynomial.genWronskianMatrix` and `MvPolynomial.genWronskian`: the definitions.
* `MvPolynomial.linearIndependent_iff_exists_genWronskian_ne_zero`: **the criterion**
  (Bombieri–Gubler, Proposition 6.3.10), with the two halves
  `MvPolynomial.exists_genWronskian_ne_zero` and
  `MvPolynomial.genWronskian_eq_zero_of_not_linearIndependent` separately.
* `Finsupp.exists_weight_injOn`: **Kronecker's choice of weights**, for an arbitrary finite set
  of exponent vectors in an arbitrary number of variables.
* `MvPolynomial.kroneckerHom` and `MvPolynomial.eq_zero_of_kroneckerHom_eq_zero`: the
  substitution and its injectivity, and `MvPolynomial.linearIndependent_kroneckerHom` with it.
* `MvPolynomial.kroneckerShift` and `MvPolynomial.eval_hasseDeriv_kroneckerHom`: **the chain
  rule** for the substitution, as a finite sum over orders of total degree at most the order of
  differentiation.

## Implementation notes

⚠ **Nothing is assumed about `σ`.** The variables are not finite in number, not ordered and not
well-ordered. The Kronecker weights only have to separate the finitely many exponent vectors that
actually occur, and they are produced by avoiding the roots of finitely many nonzero polynomials
over `ℤ` — an argument that never mentions the variable type. The usual base-`B` digit
construction would be no shorter and would need the variables enumerated.

⚠ **The order bound `|μ i| ≤ i` is not imposed, it falls out.** It is the statement that the
translated substitution has zero constant term in every variable, so that the coefficient of
`T ^ i` cannot see a derivative of order higher than `i`. This is the only place the *shape* of
the Kronecker substitution matters; any substitution by polynomials vanishing at the point would
do as well.

⚠ **Characteristic zero is used once**, in the one-variable criterion. The easy half holds over
any field, at every family of orders, and uses no property of the derivative at all — only that
`MvPolynomial σ K` is an integral domain. The rejection test is `1` and `X ^ 2` over `ZMod 2`:
independent, and every admissible generalized Wronskian vanishes.

⚠ **Hasse derivatives, not iterated `pderiv`.** In characteristic zero the two differ by the
factor `∏ j, (μ j)!` and the criterion is the same; the Hasse form is the one Layer 2.1 builds
and the one whose coefficient formula the chain rule above is a statement about.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Proposition 6.3.10, used in the proof of Roth's lemma (Lemma 6.3.7).

This is Layer 2.4 of the `DiophantineApproximation` roadmap.
-/

section

noncomputable section

namespace Finsupp

/-- **Kronecker's choice of weights.** Any finite set of exponent vectors is separated by a single
`ℕ`-valued weight. The weights `e t = x ^ ι t`, for an `ι` injective on the variables that occur,
separate `μ` from `ν` unless `x` is a root of `∑ t, (μ t - ν t) X ^ ι t`, which is not the zero
polynomial; finitely many nonzero polynomials have finitely many roots between them. -/
theorem exists_weight_injOn {σ : Type*} (T : Finset (σ →₀ ℕ)) :
    ∃ e : σ → ℕ, ∀ μ ∈ T, ∀ ν ∈ T, weight e μ = weight e ν → μ = ν := by
  classical
  obtain ⟨V, hV⟩ : ∃ V : Finset σ, V = T.biUnion fun μ ↦ μ.support := ⟨_, rfl⟩
  have hsupp : ∀ μ ∈ T, ∀ t : σ, t ∉ V → μ t = 0 := by
    intro μ hμ t ht
    by_contra hc
    exact ht (hV ▸ Finset.mem_biUnion.mpr ⟨μ, hμ, Finsupp.mem_support_iff.mpr hc⟩)
  obtain ⟨ι, hι⟩ : ∃ ι : σ → ℕ,
      ∀ t₁ ∈ V, ∀ t₂ ∈ V, ι t₁ = ι t₂ → t₁ = t₂ := by
    refine ⟨fun t ↦ if h : t ∈ V then ((Fintype.equivFin V) ⟨t, h⟩ : ℕ) else 0,
      fun t₁ h₁ t₂ h₂ h ↦ ?_⟩
    simp only [h₁, h₂, dite_true] at h
    exact congrArg Subtype.val ((Fintype.equivFin V).injective (Fin.val_injective h))
  obtain ⟨P, hP⟩ : ∃ P : (σ →₀ ℕ) → (σ →₀ ℕ) → Polynomial ℤ, P = fun μ ν ↦
      ∑ t ∈ V, Polynomial.C ((μ t : ℤ) - (ν t : ℤ)) * Polynomial.X ^ ι t := ⟨_, rfl⟩
  have hcoeff : ∀ μ ν : σ →₀ ℕ, ∀ t ∈ V, (P μ ν).coeff (ι t) = (μ t : ℤ) - (ν t : ℤ) := by
    intro μ ν t ht
    rw [hP]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single t (fun b hb hbt ↦ ?_) fun h ↦ absurd ht h]
    · simp
    · have hne : ι t ≠ ι b := fun h ↦ hbt (hι b hb t ht h.symm)
      simp [hne]
  have hPne : ∀ μ ∈ T, ∀ ν ∈ T, μ ≠ ν → P μ ν ≠ 0 := by
    intro μ hμ ν hν hne h
    refine hne (Finsupp.ext fun t ↦ ?_)
    by_cases ht : t ∈ V
    · have hc := hcoeff μ ν t ht
      rw [h, Polynomial.coeff_zero] at hc
      omega
    · rw [hsupp μ hμ t ht, hsupp ν hν t ht]
  obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial ℤ,
      Q = ∏ p ∈ (T ×ˢ T).filter fun p ↦ p.1 ≠ p.2, P p.1 p.2 := ⟨_, rfl⟩
  have hQne : Q ≠ 0 := hQ ▸ Finset.prod_ne_zero_iff.mpr fun p hp ↦ by
    obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
    exact hPne _ h1 _ h2 hne
  obtain ⟨x, hx⟩ : ∃ x : ℕ, ¬ Q.IsRoot (x : ℤ) := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    refine hQne (Polynomial.eq_zero_of_infinite_isRoot Q ?_)
    exact Set.Infinite.mono (fun y hy ↦ by obtain ⟨m, rfl⟩ := hy; exact hcon m)
      (Set.infinite_range_of_injective fun a b h ↦ Nat.cast_injective h)
  have hw : ∀ μ ∈ T, ((weight (fun t ↦ x ^ ι t) μ : ℕ) : ℤ)
      = ∑ t ∈ V, (μ t : ℤ) * (x : ℤ) ^ ι t := by
    intro μ hμ
    rw [Finsupp.weight_apply, Finsupp.sum]
    push_cast
    refine Finset.sum_subset (fun t ht ↦ hV ▸ Finset.mem_biUnion.mpr ⟨μ, hμ, ht⟩) fun t _ ht ↦ ?_
    rw [Finsupp.notMem_support_iff.mp ht]
    simp
  refine ⟨fun t ↦ x ^ ι t, fun μ hμ ν hν h ↦ ?_⟩
  by_contra hne
  have hdvd : P μ ν ∣ Q :=
    hQ ▸ Finset.dvd_prod_of_mem (fun p ↦ P p.1 p.2)
      (show ((μ, ν) : (σ →₀ ℕ) × (σ →₀ ℕ)) ∈ _ from
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hμ, hν⟩, hne⟩)
  refine hx (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd ?_)
  have hev : (P μ ν).eval (x : ℤ) = ∑ t ∈ V, ((μ t : ℤ) - (ν t : ℤ)) * (x : ℤ) ^ ι t := by
    rw [hP]
    simp [Polynomial.eval_finsetSum]
  rw [hev]
  simp only [sub_mul]
  rw [Finset.sum_sub_distrib, ← hw μ hμ, ← hw ν hν, h, sub_self]

end Finsupp

namespace MvPolynomial

variable {σ R : Type*} [CommRing R] {n : ℕ}

/-! ### The Kronecker substitution -/

/-- The **Kronecker substitution** `X s ↦ T ^ e s`, which turns several variables into one. -/
def kroneckerHom (e : σ → ℕ) : MvPolynomial σ R →ₐ[R] Polynomial R :=
  aeval fun s ↦ (Polynomial.X : Polynomial R) ^ e s

/-- The **translated Kronecker substitution** `X s ↦ (T + a) ^ e s - a ^ e s`. Each image has zero
constant term, which is what bounds the orders of differentiation that can appear. -/
def kroneckerShift (e : σ → ℕ) (a : R) : MvPolynomial σ R →ₐ[R] Polynomial R :=
  aeval fun s ↦ (Polynomial.X + Polynomial.C a) ^ e s - Polynomial.C (a ^ e s)

@[simp]
theorem kroneckerHom_X (e : σ → ℕ) (s : σ) :
    kroneckerHom (R := R) e (X s) = Polynomial.X ^ e s := aeval_X _ _

-- Not a `simp` lemma: `simp` proves it from `algHom_C` and `Polynomial.algebraMap_eq`.
theorem kroneckerShift_C (e : σ → ℕ) (a r : R) :
    kroneckerShift e a (C r) = Polynomial.C r := by
  rw [kroneckerShift, aeval_C, Polynomial.algebraMap_eq]

/-- A monomial goes to a single power of `T`, with exponent the weight of its exponent vector. -/
theorem kroneckerHom_monomial (e : σ → ℕ) (μ : σ →₀ ℕ) (a : R) :
    kroneckerHom e (monomial μ a)
      = Polynomial.C a * Polynomial.X ^ Finsupp.weight e μ := by
  rw [kroneckerHom, aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod, Finsupp.weight_apply,
    Finsupp.sum]
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun s _ ↦ by rw [← pow_mul, smul_eq_mul, mul_comm]

/-- **The Kronecker substitution is injective** on polynomials supported in a set of exponent
vectors whose weights it separates. -/
theorem eq_zero_of_kroneckerHom_eq_zero {e : σ → ℕ} {T : Finset (σ →₀ ℕ)}
    (hT : ∀ μ ∈ T, ∀ ν ∈ T, Finsupp.weight e μ = Finsupp.weight e ν → μ = ν)
    {f : MvPolynomial σ R} (hf : f.support ⊆ T) (h : kroneckerHom e f = 0) : f = 0 := by
  classical
  by_contra h0
  obtain ⟨ν, hν⟩ := support_nonempty.mpr h0
  have hcoeff : (kroneckerHom e f).coeff (Finsupp.weight e ν) = f.coeff ν := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum, Polynomial.finsetSum_coeff,
      Finset.sum_eq_single ν (fun μ hμ hne ↦ ?_) fun h ↦ absurd hν h]
    · rw [kroneckerHom_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp
    · have hw : Finsupp.weight e ν ≠ Finsupp.weight e μ := fun hw ↦
        hne (hT μ (hf hμ) ν (hf hν) hw.symm)
      rw [kroneckerHom_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [hw]
  rw [h, Polynomial.coeff_zero] at hcoeff
  exact mem_support_iff.mp hν hcoeff.symm

/-- The Kronecker substitution preserves linear independence of a family it separates. -/
theorem linearIndependent_kroneckerHom {K : Type*} [Field K] {e : σ → ℕ} {T : Finset (σ →₀ ℕ)}
    (hT : ∀ μ ∈ T, ∀ ν ∈ T, Finsupp.weight e μ = Finsupp.weight e ν → μ = ν)
    {φ : Fin n → MvPolynomial σ K} (hsupp : ∀ j, (φ j).support ⊆ T)
    (hφ : LinearIndependent K φ) : LinearIndependent K fun j ↦ kroneckerHom e (φ j) := by
  classical
  rw [Fintype.linearIndependent_iff] at hφ ⊢
  intro c hc
  refine hφ c (eq_zero_of_kroneckerHom_eq_zero hT (fun μ hμ ↦ ?_) ?_)
  · by_contra hnot
    refine mem_support_iff.mp hμ ?_
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [smul_eq_C_mul, coeff_C_mul, notMem_support_iff.mp fun h ↦ hnot (hsupp j h), mul_zero]
  · rw [map_sum]
    simpa using hc

/-! ### The chain rule through the Kronecker substitution -/

/-- Substituting `T ^ e s` and then translating `T` is the same as translating the variables and
then substituting `(T + a) ^ e s - a ^ e s`. -/
theorem kroneckerShift_taylorAt (e : σ → ℕ) (a : R) (f : MvPolynomial σ R) :
    kroneckerShift e a (taylorAt (fun s ↦ a ^ e s) f)
      = Polynomial.taylor a (kroneckerHom e f) := by
  have h : (kroneckerShift e a).comp (taylorAt fun s ↦ a ^ e s)
      = (Polynomial.aeval (Polynomial.X + Polynomial.C a)).comp (kroneckerHom (R := R) e) := by
    refine algHom_ext fun s ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, taylorAt_X, map_add, kroneckerShift_C,
      kroneckerShift, aeval_X, sub_add_cancel, kroneckerHom_X, map_pow, Polynomial.aeval_X]
  rw [Polynomial.taylor_apply, Polynomial.comp_eq_aeval, ← AlgHom.comp_apply, h,
    AlgHom.comp_apply]

/-- The image of a monomial under the translated substitution is divisible by `T ^ degree`, so it
has no coefficient below that degree: differentiating `i` times in one variable can only see
derivatives of total order at most `i` in several. -/
theorem coeff_kroneckerShift_monomial_eq_zero (e : σ → ℕ) (a : R) (ν : σ →₀ ℕ) {i : ℕ}
    (hi : i < ν.degree) : (kroneckerShift e a (monomial ν (1 : R))).coeff i = 0 := by
  refine Polynomial.X_pow_dvd_iff.mp ?_ i hi
  rw [kroneckerShift, aeval_monomial, map_one, one_mul, Finsupp.prod, Finsupp.degree_apply,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun s _ ↦ pow_dvd_pow_of_dvd ?_ _
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
  simp

/-- **The chain rule.** A one-variable Hasse derivative of the Kronecker substitution, evaluated at
`a`, is a fixed linear combination of the several-variable Hasse derivatives of total order at
most `i`, evaluated at the point `a ^ e`. -/
theorem eval_hasseDeriv_kroneckerHom (e : σ → ℕ) (a : R) (f : MvPolynomial σ R)
    (s : Finset (σ →₀ ℕ)) (hs : (taylorAt (fun t ↦ a ^ e t) f).support ⊆ s) (i : ℕ) :
    Polynomial.eval a (Polynomial.hasseDeriv i (kroneckerHom e f))
      = ∑ ν ∈ s.filter fun ν ↦ ν.degree ≤ i,
          (kroneckerShift e a (monomial ν (1 : R))).coeff i
            * eval (fun t ↦ a ^ e t) (hasseDeriv ν f) := by
  classical
  rw [Finset.sum_filter_of_ne fun ν _ hne ↦ ?_]
  · rw [← Polynomial.taylor_coeff, ← kroneckerShift_taylorAt]
    conv_lhs => rw [show taylorAt (fun t ↦ a ^ e t) f
      = ∑ ν ∈ s, monomial ν ((taylorAt (fun t ↦ a ^ e t) f).coeff ν) from
        ((taylorAt (fun t ↦ a ^ e t) f).as_sum).trans
          (Finset.sum_subset hs fun ν _ hν ↦ by
            rw [notMem_support_iff.mp hν, monomial_zero])]
    rw [map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [← coeff_taylorAt, show (monomial ν ((taylorAt (fun t ↦ a ^ e t) f).coeff ν) :
        MvPolynomial σ R) = C ((taylorAt (fun t ↦ a ^ e t) f).coeff ν) * monomial ν 1 from by
      rw [C_mul_monomial, mul_one], map_mul, kroneckerShift_C, Polynomial.coeff_C_mul, mul_comm]
  · by_contra hdeg
    exact hne (by rw [coeff_kroneckerShift_monomial_eq_zero e a ν (by omega), zero_mul])

/-! ### The generalized Wronskian -/

/-- The **generalized Wronskian matrix** (Bombieri–Gubler, Proposition 6.3.10): the entry
`(i, j)` is the `μ i`-th Hasse derivative of `φ j`. -/
def genWronskianMatrix (μ : Fin n → (σ →₀ ℕ)) (φ : Fin n → MvPolynomial σ R) :
    Matrix (Fin n) (Fin n) (MvPolynomial σ R) := .of fun i j ↦ hasseDeriv (μ i) (φ j)

/-- The **generalized Wronskian** of a family of polynomials at a family of orders. -/
def genWronskian (μ : Fin n → (σ →₀ ℕ)) (φ : Fin n → MvPolynomial σ R) : MvPolynomial σ R :=
  (genWronskianMatrix μ φ).det

@[simp]
theorem genWronskianMatrix_apply (μ : Fin n → (σ →₀ ℕ)) (φ : Fin n → MvPolynomial σ R)
    (i j : Fin n) : genWronskianMatrix μ φ i j = hasseDeriv (μ i) (φ j) := rfl

/-- **The easy half**, in any characteristic and at every family of orders: a linear relation
between the polynomials is a linear relation between the columns of the matrix, which kills the
determinant over the integral domain `MvPolynomial σ K`. -/
theorem genWronskian_eq_zero_of_not_linearIndependent {K : Type*} [Field K]
    {φ : Fin n → MvPolynomial σ K} (hφ : ¬ LinearIndependent K φ) (μ : Fin n → (σ →₀ ℕ)) :
    genWronskian μ φ = 0 := by
  classical
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hφ
  have hker : (genWronskianMatrix μ φ).mulVec (fun j ↦ C (c j)) = 0 := by
    funext i
    have hz : (hasseDeriv (μ i)) (∑ j, c j • φ j) = 0 := by rw [hc, map_zero]
    rw [map_sum] at hz
    simp only [Matrix.mulVec, dotProduct, genWronskianMatrix_apply, Pi.zero_apply]
    rw [← hz]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_C_mul, mul_comm]
  exact Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨fun j ↦ C (c j), fun h ↦ hi₀ (by simpa using congrFun h i₀), hker⟩

/-- **The hard half.** A linearly independent family over a field of characteristic zero has a
nonzero generalized Wronskian of admissible orders: substitute `X s ↦ T ^ e s` for weights that
separate the exponents occurring, apply the one-variable criterion to the images, evaluate at a
point where that Wronskian survives, and expand each row in the several-variable Hasse derivatives
the chain rule produces — all of total order at most the row index. -/
theorem exists_genWronskian_ne_zero {K : Type*} [Field K] [CharZero K]
    {φ : Fin n → MvPolynomial σ K} (hφ : LinearIndependent K φ) :
    ∃ μ : Fin n → (σ →₀ ℕ), (∀ i, (μ i).degree ≤ (i : ℕ)) ∧ genWronskian μ φ ≠ 0 := by
  classical
  obtain ⟨e, he⟩ := Finsupp.exists_weight_injOn (Finset.univ.biUnion fun j ↦ (φ j).support)
  have hsupp : ∀ j, (φ j).support ⊆ Finset.univ.biUnion fun j ↦ (φ j).support :=
    fun j μ hμ ↦ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hμ⟩
  have hW := Polynomial.hasseWronskianDet_ne_zero (linearIndependent_kroneckerHom he hsupp hφ)
  obtain ⟨a, ha⟩ : ∃ a : K, Polynomial.eval a
      (Polynomial.hasseWronskianDet fun j ↦ kroneckerHom e (φ j)) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
    refine hW (Polynomial.eq_zero_of_infinite_isRoot _ ?_)
    have huniv : {x : K | (Polynomial.hasseWronskianDet fun j ↦ kroneckerHom e (φ j)).IsRoot x}
        = Set.univ := Set.eq_univ_of_forall fun x ↦ hcon x
    rw [huniv]
    exact Set.infinite_univ
  obtain ⟨S, hS⟩ : ∃ S : Finset (σ →₀ ℕ),
      S = Finset.univ.biUnion fun j ↦ (taylorAt (fun t ↦ a ^ e t) (φ j)).support := ⟨_, rfl⟩
  obtain ⟨Sf, hSf⟩ : ∃ Sf : Fin n → Finset (σ →₀ ℕ),
      Sf = fun (i : Fin n) ↦ S.filter fun ν ↦ ν.degree ≤ (i : ℕ) := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : Fin n → (σ →₀ ℕ) → K,
      lam = fun (i : Fin n) ν ↦ (kroneckerShift e a (monomial ν (1 : K))).coeff (i : ℕ) :=
    ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : (σ →₀ ℕ) → (Fin n → K),
      v = fun ν j ↦ eval (fun t ↦ a ^ e t) (hasseDeriv ν (φ j)) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin n) (Fin n) K, A = (Polynomial.hasseWronskianMatrix
      fun j ↦ kroneckerHom e (φ j)).map (Polynomial.evalRingHom a) := ⟨_, rfl⟩
  have hAdet : A.det ≠ 0 := by
    rw [hA, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ha
  have hrows : (fun i ↦ A i) = fun i ↦ ∑ ν ∈ Sf i, lam i ν • v ν := by
    funext i
    funext j
    rw [hA]
    simp only [Matrix.map_apply, Polynomial.hasseWronskianMatrix_apply,
      Polynomial.coe_evalRingHom]
    rw [eval_hasseDeriv_kroneckerHom e a (φ j) S (hS ▸ fun ν hν ↦
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hν⟩) (i : ℕ)]
    rw [hSf, hlam, hv, Finset.sum_apply]
    rfl
  have hexp : A.det = ∑ p ∈ Fintype.piFinset Sf,
      (∏ i, lam i (p i)) * (Matrix.of fun i j ↦ v (p i) j).det := by
    calc A.det
        = Matrix.detRowAlternating.toMultilinearMap (fun i ↦ ∑ ν ∈ Sf i, lam i ν • v ν) := by
          rw [← hrows]; rfl
      _ = ∑ p ∈ Fintype.piFinset Sf,
            Matrix.detRowAlternating.toMultilinearMap (fun i ↦ lam i (p i) • v (p i)) :=
          MultilinearMap.map_sum_finset _ _ _
      _ = _ := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [MultilinearMap.map_smul_univ]
          rfl
  rw [hexp] at hAdet
  obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hAdet
  refine ⟨p, fun i ↦ ?_, fun hz ↦ right_ne_zero_of_mul hpne ?_⟩
  · rw [hSf] at hp
    exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hp i)).2
  · have hmat : (Matrix.of fun i j ↦ v (p i) j)
        = (genWronskianMatrix p φ).map (eval fun t ↦ a ^ e t) := by
      refine Matrix.ext fun i j ↦ ?_
      rw [hv]
      rfl
    rw [hmat, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← genWronskian, hz, map_zero]

/-- **The generalized Wronskian criterion** (Bombieri–Gubler, Proposition 6.3.10). Over a field of
characteristic zero, polynomials in any number of variables are linearly independent over the
field exactly when some generalized Wronskian, the `i`-th row differentiating at total order at
most `i`, is not the zero polynomial. -/
theorem linearIndependent_iff_exists_genWronskian_ne_zero {K : Type*} [Field K] [CharZero K]
    (φ : Fin n → MvPolynomial σ K) :
    LinearIndependent K φ ↔
      ∃ μ : Fin n → (σ →₀ ℕ), (∀ i, (μ i).degree ≤ (i : ℕ)) ∧ genWronskian μ φ ≠ 0 := by
  refine ⟨exists_genWronskian_ne_zero, fun ⟨μ, _, hμ⟩ ↦ ?_⟩
  by_contra hn
  exact hμ (genWronskian_eq_zero_of_not_linearIndependent hn μ)

/-! ### Acceptance criteria -/

/-- **Acceptance test (the roadmap's): `1, X, Y` have a nonzero generalized Wronskian**, namely
the determinant of `id, ∂_X, ∂_Y`, which is `1`. -/
example : genWronskian ![0, Finsupp.single 0 1, Finsupp.single 1 1]
      (![1, X 0, X 1] : Fin 3 → MvPolynomial (Fin 2) ℚ) = 1 ∧
    ∀ i, ((![0, Finsupp.single 0 1, Finsupp.single 1 1] : Fin 3 → (Fin 2 →₀ ℕ)) i).degree
      ≤ (i : ℕ) := by
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [genWronskian, Matrix.det_fin_three]
    simp [genWronskianMatrix, hasseDeriv_single_one, pderiv_X]
  · fin_cases i <;> simp [Finsupp.degree_single]

/-- **Acceptance test (the roadmap's): every generalized Wronskian of `X, Y, X + Y` vanishes**,
at every family of orders, because the three are linearly dependent. -/
example (μ : Fin 3 → (Fin 2 →₀ ℕ)) :
    genWronskian μ (![X 0, X 1, X 0 + X 1] : Fin 3 → MvPolynomial (Fin 2) ℚ) = 0 := by
  refine genWronskian_eq_zero_of_not_linearIndependent (Fintype.not_linearIndependent_iff.mpr
    ⟨![1, 1, -1], ?_, 0, by norm_num⟩) μ
  simp [Fin.sum_univ_three]
  ring

/-- **Rejection test (the roadmap's): characteristic zero is not decoration.** Over `ZMod 2` the
polynomials `1` and `X ^ 2` are linearly independent, and every generalized Wronskian of them
with admissible orders vanishes — the second row is either a repeat of the first or zero. -/
example : LinearIndependent (ZMod 2) (![1, X () ^ 2] : Fin 2 → MvPolynomial Unit (ZMod 2)) ∧
    ∀ μ : Fin 2 → (Unit →₀ ℕ), (∀ i, (μ i).degree ≤ (i : ℕ)) →
      genWronskian μ (![1, X () ^ 2] : Fin 2 → MvPolynomial Unit (ZMod 2)) = 0 := by
  have hX : (X () ^ 2 : MvPolynomial Unit (ZMod 2)) = monomial (Finsupp.single () 2) 1 := by
    rw [X_pow_eq_monomial]
  have hpd : pderiv () (X () ^ 2 : MvPolynomial Unit (ZMod 2)) = 0 := by
    have h2 : (X () + X () : MvPolynomial Unit (ZMod 2)) = 0 := by
      calc (X () + X () : MvPolynomial Unit (ZMod 2))
          = C (1 + 1) * X () := by rw [C_add, add_mul, C_1, one_mul]
        _ = 0 := by rw [show (1 + 1 : ZMod 2) = 0 from by decide, C_0, zero_mul]
    rw [pow_two, pderiv_mul, pderiv_X_self, one_mul, mul_one, h2]
  refine ⟨LinearIndependent.pair_iff.mpr fun s t h ↦ ⟨?_, ?_⟩, fun μ hμ ↦ ?_⟩
  · have := congrArg (fun p ↦ p.coeff 0) h
    simpa [hX, smul_eq_C_mul, coeff_monomial, Finsupp.single_eq_zero] using this
  · have hne : ¬ (0 : Unit →₀ ℕ) = Finsupp.single () 2 := fun hc ↦ by
      simpa using Finsupp.single_eq_zero.mp hc.symm
    have := congrArg (fun p ↦ p.coeff (Finsupp.single () 2)) h
    simpa [hX, smul_eq_C_mul, coeff_monomial, coeff_C, hne] using this
  · have h0 : μ 0 = 0 := by
      have := hμ 0
      simp only [Fin.isValue, Fin.val_zero, Nat.le_zero] at this
      exact (Finsupp.degree_eq_zero_iff (μ 0)).mp this
    rw [genWronskian, Matrix.det_fin_two]
    rcases eq_or_ne (μ 1) 0 with h1 | h1
    · simp [genWronskianMatrix, h0, h1, mul_comm]
    · have hval : μ 1 = Finsupp.single () 1 := by
        have hu := Finsupp.unique_single (μ 1)
        have hle : (μ 1) default ≤ 1 := by
          have := hμ 1
          rwa [hu, Finsupp.degree_single, Fin.val_one] at this
        have hne : (μ 1) default ≠ 0 := fun h ↦ h1 (by rw [hu, h, Finsupp.single_zero])
        rw [hu, show (μ 1) default = 1 by omega]
      simp [genWronskianMatrix, h0, hval, hasseDeriv_single_one, hpd]

end MvPolynomial

end

end

end Upstream61

-- Upstream file DiophantineApproximation/RothDecomposition.lean
section Upstream62
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/







/-!
# The separation of the last variable, and the two Wronskians

Roth's lemma is an induction on the number of variables, and the inductive step splits off one
variable. The split is a *tensor decomposition*: a nonzero `P` in `Fin (m + 1)` variables is
`∑ l, f l * g l` with `f l` in the first `m` variables, `g l` in the last, and **both** families
linearly independent over `K`. The number `p` of terms is the rank of the space spanned by the
coefficients of `P` read as a polynomial in the separated variable, so `p ≤ degreeOf 0 P + 1`.

The matrix of Hasse derivatives `∂_(μ i + ν j) P` then factors as a product of two matrices, one
carrying only the `f`'s and one only the `g`'s, so its determinant is the product of a
generalized Wronskian of the `f`'s and one of the `g`'s. That is the whole of Bombieri–Gubler's
proof of Lemma 6.3.7 that is not an estimate.

## Main results

* `MvPolynomial.exists_tensor_decomposition`: the decomposition, with both families independent.
* `MvPolynomial.det_hasseDeriv_eq_mul`: the determinant of the matrix of Hasse derivatives is the
  product of the two generalized Wronskians.

## Implementation notes

⚠ **The separated variable is `0` and not the last one.** Mathlib's `MvPolynomial.finSuccEquiv`
splits off `X 0`, and Roth's lemma separates the variable of *smallest* degree; so the induction
runs with the degrees **increasing**, `d j ≤ σ * d (j + 1)`, and the book's decreasing statement
is obtained once at the end by renaming along `Fin.rev`.

⚠ **The independence of the second family is not an extra construction but a consequence of
choosing the first one to be a basis.** If `∑ l, λ l * g l = 0` then the functional
`∑ l, λ l * (b.coord l)` kills every coefficient of `P`, hence the whole span, hence each basis
vector, so `λ = 0`.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Lemma 6.3.7.

This is part of Layer 2.7 of the `DiophantineApproximation` roadmap.
-/

section

noncomputable section

open Finset Finsupp Function

/-! ### A finite family, its independent core and the coefficients that express it -/

namespace Module

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- **A finite family is expressed by a linearly independent one of no greater size, and the
coefficients that do it are jointly nondegenerate.** The last clause is what makes the second
family of Roth's decomposition linearly independent: a linear relation among the coefficient
*columns* is a linear functional killing every member of the family, hence the span, hence every
basis vector. -/
theorem exists_basis_repr {n : ℕ} (c : Fin n → M) :
    ∃ (p : ℕ) (f : Fin p → M) (a : Fin n → Fin p → K),
      p ≤ n ∧ LinearIndependent K f ∧ (∀ k, c k = ∑ l, a k l • f l) ∧
      ∀ lam : Fin p → K, (∀ k, ∑ l, lam l * a k l = 0) → lam = 0 := by
  classical
  set W := Submodule.span K (Set.range c) with hW
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range c)
  set p := Module.finrank K W with hp
  set b : Module.Basis (Fin p) K W := Module.finBasis K W with hb
  set c' : Fin n → W := fun k ↦ ⟨c k, Submodule.subset_span ⟨k, rfl⟩⟩ with hc'
  have hspan : Submodule.span K (Set.range c') = ⊤ := by
    refine Submodule.map_injective_of_injective W.injective_subtype ?_
    rw [Submodule.map_span, Submodule.map_subtype_top]
    congr 1
    rw [← Set.range_comp]
    rfl
  refine ⟨p, fun l ↦ (b l : M), fun k l ↦ b.repr (c' k) l,
    le_of_le_of_eq (finrank_range_le_card c) (Fintype.card_fin n),
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W), fun k ↦ ?_, fun lam hlam ↦ ?_⟩
  · have := congrArg (W.subtype) (b.sum_repr (c' k))
    rw [map_sum] at this
    simpa using this.symm
  · set ψ : W →ₗ[K] K := (Finsupp.linearCombination K lam).comp b.repr.toLinearMap with hψ
    have hker : ∀ k, c' k ∈ LinearMap.ker ψ := by
      intro k
      simp only [LinearMap.mem_ker, hψ, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Finsupp.linearCombination_apply]
      rw [Finsupp.sum_fintype _ _ (fun i ↦ zero_smul K (lam i))]
      simp only [smul_eq_mul]
      simpa [mul_comm] using hlam k
    have htop : LinearMap.ker ψ = ⊤ :=
      top_le_iff.mp (hspan ▸ Submodule.span_le.mpr (Set.range_subset_iff.mpr hker))
    funext l
    have hbl : ψ (b l) = lam l := by
      simp [hψ, Module.Basis.repr_self, Finsupp.linearCombination_single]
    rw [← hbl]
    exact LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)

end Module

namespace MvPolynomial

variable {K : Type*} [Field K] {m : ℕ}

/-- The embedding of the separated variable: `Fin 1` onto the index `0`. -/
def lastVar (m : ℕ) : Fin 1 → Fin (m + 1) := fun _ ↦ 0

theorem lastVar_injective (m : ℕ) : Injective (lastVar m) :=
  fun a b _ ↦ Subsingleton.elim a b

@[simp]
theorem lastVar_apply (m : ℕ) (i : Fin 1) : lastVar m i = 0 := rfl

theorem range_lastVar (m : ℕ) : Set.range (lastVar m) = {0} := by
  ext j
  exact ⟨fun ⟨_, h⟩ ↦ h ▸ rfl, fun h ↦ ⟨0, h ▸ rfl⟩⟩

theorem notMem_range_lastVar {j : Fin (m + 1)} (hj : j ≠ 0) : j ∉ Set.range (lastVar m) := by
  rw [range_lastVar]
  simpa using hj

theorem zero_notMem_range_succ : (0 : Fin (m + 1)) ∉ Set.range (Fin.succ : Fin m → Fin (m + 1)) :=
  fun ⟨i, hi⟩ ↦ absurd hi (Fin.succ_ne_zero i)

/-! ### The tensor decomposition -/

section Decomposition

/-- The image of a polynomial in the first `m` variables under `MvPolynomial.finSuccEquiv` is a
constant. -/
theorem finSuccEquiv_rename_succ (q : MvPolynomial (Fin m) K) :
    finSuccEquiv K m (rename Fin.succ q) = Polynomial.C q := by
  induction q using MvPolynomial.induction_on with
  | C r => rw [rename_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
      Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | mul_X a j ha => rw [map_mul, rename_X, map_mul, ha, finSuccEquiv_X_succ, ← map_mul]

/-- `P` is the sum of its coefficients along the separated variable. -/
theorem eq_sum_rename_succ_mul_pow (P : MvPolynomial (Fin (m + 1)) K) (N : ℕ)
    (hN : (finSuccEquiv K m P).natDegree < N + 1) :
    P = ∑ k ∈ Finset.range (N + 1),
      rename Fin.succ ((finSuccEquiv K m P).coeff k)
        * (X 0 : MvPolynomial (Fin (m + 1)) K) ^ k := by
  refine (finSuccEquiv K m).injective ?_
  rw [map_sum]
  simp only [map_mul, map_pow, finSuccEquiv_rename_succ, finSuccEquiv_X_zero]
  simp only [Polynomial.C_mul_X_pow_eq_monomial]
  exact Polynomial.as_sum_range' _ _ hN

/-- A monomial in the separated variable, renamed into the big polynomial ring. -/
theorem rename_lastVar_monomial (k : ℕ) (x : K) :
    rename (lastVar m) (monomial (Finsupp.single 0 k) x : MvPolynomial (Fin 1) K)
      = C x * (X 0 : MvPolynomial (Fin (m + 1)) K) ^ k := by
  rw [rename_monomial, Finsupp.mapDomain_single, lastVar_apply, monomial_eq,
    Finsupp.prod_single_index (by rw [pow_zero])]

/-- The coefficients of a polynomial in one variable written as a sum of monomials. -/
theorem coeff_sum_monomial_single {n : ℕ} (u : Fin n → K) (k : Fin n) :
    (∑ j : Fin n, monomial (Finsupp.single (0 : Fin 1) (j : ℕ)) (u j)).coeff
        (Finsupp.single 0 (k : ℕ)) = u k := by
  classical
  rw [coeff_sum, Finset.sum_eq_single k]
  · rw [coeff_monomial, ite_eq_left rfl]
  · intro j _ hj
    refine (coeff_monomial _ _ _).trans (ite_eq_right fun h ↦ hj ?_)
    exact Fin.val_injective (Finsupp.single_injective 0 h)
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- **The tensor decomposition of a polynomial along the variable `X 0`.** -/
theorem exists_tensor_decomposition {P : MvPolynomial (Fin (m + 1)) K} (hP : P ≠ 0) :
    ∃ (p : ℕ) (f : Fin p → MvPolynomial (Fin m) K) (g : Fin p → MvPolynomial (Fin 1) K),
      0 < p ∧ p ≤ P.degreeOf 0 + 1 ∧ LinearIndependent K f ∧ LinearIndependent K g ∧
      P = ∑ l, rename Fin.succ (f l) * rename (lastVar m) (g l) := by
  classical
  obtain ⟨p, f, a, hple, hf, hrepr, hnd⟩ := Module.exists_basis_repr (K := K)
    (fun k : Fin (P.degreeOf 0 + 1) ↦ (finSuccEquiv K m P).coeff (k : ℕ))
  set g : Fin p → MvPolynomial (Fin 1) K :=
    fun l ↦ ∑ k : Fin (P.degreeOf 0 + 1), monomial (Finsupp.single 0 (k : ℕ)) (a k l) with hg
  have hgrename : ∀ l, rename (lastVar m) (g l)
      = ∑ k : Fin (P.degreeOf 0 + 1),
        C (a k l) * (X 0 : MvPolynomial (Fin (m + 1)) K) ^ (k : ℕ) := by
    intro l
    rw [hg, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ rename_lastVar_monomial _ _
  have hdecomp : P = ∑ l, rename Fin.succ (f l) * rename (lastVar m) (g l) := by
    rw [eq_sum_rename_succ_mul_pow P (P.degreeOf 0) (by rw [natDegree_finSuccEquiv]; omega),
      ← Fin.sum_univ_eq_sum_range (fun k ↦ rename Fin.succ ((finSuccEquiv K m P).coeff k)
        * (X 0 : MvPolynomial (Fin (m + 1)) K) ^ k)]
    simp only [hgrename, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hrepr k, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, MvPolynomial.smul_eq_C_mul]
    ring
  have hp0 : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h
      exact absurd (by simpa using hdecomp) hP
    · exact h
  refine ⟨p, f, g, hp0, hple, hf, ?_, hdecomp⟩
  refine Fintype.linearIndependent_iff.mpr fun lam hlam ↦ ?_
  have hcoeff : ∀ k : Fin (P.degreeOf 0 + 1), ∑ l, lam l * a k l = 0 := by
    intro k
    have := congrArg (fun Q : MvPolynomial (Fin 1) K ↦ Q.coeff (Finsupp.single 0 (k : ℕ))) hlam
    simp only [coeff_sum, coeff_smul, smul_eq_mul] at this
    have h2 : ∑ l, lam l * (g l).coeff (Finsupp.single 0 (k : ℕ)) = 0 := by simpa using this
    rw [← h2]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [hg, coeff_sum_monomial_single]
  exact congrFun (hnd lam hcoeff)

end Decomposition

/-! ### The determinant of the matrix of Hasse derivatives -/

section Determinant

/-- A renamed order does not reach the variables outside the range of the renaming. -/
theorem mapDomain_succ_apply_zero (ρ : Fin m →₀ ℕ) :
    (ρ.mapDomain (Fin.succ : Fin m → Fin (m + 1))) 0 = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ zero_notMem_range_succ

theorem mapDomain_lastVar_apply_ne (τ : Fin 1 →₀ ℕ) {j : Fin (m + 1)} (hj : j ≠ 0) :
    (τ.mapDomain (lastVar m)) j = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (notMem_range_lastVar hj)

/-- Every term of the Leibniz expansion other than the split one vanishes: its order reaches
into the wrong variable set. -/
theorem hasseDeriv_rename_mul_eq_zero_of_ne {ρ : Fin m →₀ ℕ} {τ : Fin 1 →₀ ℕ}
    (u : MvPolynomial (Fin m) K) (w : MvPolynomial (Fin 1) K) {x y : Fin (m + 1) →₀ ℕ}
    (hxy : x + y = ρ.mapDomain Fin.succ + τ.mapDomain (lastVar m))
    (hne : (x, y) ≠ (ρ.mapDomain Fin.succ, τ.mapDomain (lastVar m))) :
    hasseDeriv x (rename Fin.succ u) * hasseDeriv y (rename (lastVar m) w) = 0 := by
  by_cases hx0 : x 0 = 0
  swap
  · rw [hasseDeriv_rename_eq_zero hx0 zero_notMem_range_succ, zero_mul]
  by_cases hy : ∃ j, j ≠ 0 ∧ y j ≠ 0
  · obtain ⟨j, hj, hyj⟩ := hy
    rw [hasseDeriv_rename_eq_zero hyj (notMem_range_lastVar hj), mul_zero]
  · refine absurd ?_ hne
    push Not at hy
    have hyt : y = τ.mapDomain (lastVar m) := by
      refine Finsupp.ext fun j ↦ ?_
      rcases eq_or_ne j 0 with rfl | hj
      · have h0 : x 0 + y 0 = (ρ.mapDomain Fin.succ) 0 + (τ.mapDomain (lastVar m)) 0 := by
          rw [← Finsupp.add_apply, ← Finsupp.add_apply, hxy]
        rw [hx0, mapDomain_succ_apply_zero] at h0
        omega
      · rw [hy j hj, mapDomain_lastVar_apply_ne τ hj]
    exact Prod.ext (add_right_cancel (hxy.trans (by rw [hyt]))) hyt

/-- **A Hasse derivative of an order split between two disjoint variable sets acts factor by
factor.** -/
theorem hasseDeriv_add_rename_mul (ρ : Fin m →₀ ℕ) (τ : Fin 1 →₀ ℕ)
    (u : MvPolynomial (Fin m) K) (w : MvPolynomial (Fin 1) K) :
    hasseDeriv (ρ.mapDomain Fin.succ + τ.mapDomain (lastVar m))
        (rename Fin.succ u * rename (lastVar m) w)
      = rename Fin.succ (hasseDeriv ρ u) * rename (lastVar m) (hasseDeriv τ w) := by
  rw [hasseDeriv_mul]
  have hmem : (ρ.mapDomain Fin.succ, τ.mapDomain (lastVar m))
      ∈ Finset.antidiagonal (ρ.mapDomain Fin.succ + τ.mapDomain (lastVar m)) :=
    Finset.mem_antidiagonal.mpr rfl
  refine (Finset.sum_eq_single_of_mem _ hmem ?_).trans ?_
  · rintro ⟨x, y⟩ hxy hne
    exact hasseDeriv_rename_mul_eq_zero_of_ne u w (Finset.mem_antidiagonal.mp hxy) hne
  · rw [hasseDeriv_rename (Fin.succ_injective m), hasseDeriv_rename (lastVar_injective m)]

/-- The matrix of Hasse derivatives of `P` at the orders `μ i` in the first `m` variables and
`ν j` in the last. -/
def hasseDerivMatrix {p : ℕ} (μ : Fin p → (Fin m →₀ ℕ)) (ν : Fin p → (Fin 1 →₀ ℕ))
    (P : MvPolynomial (Fin (m + 1)) K) :
    Matrix (Fin p) (Fin p) (MvPolynomial (Fin (m + 1)) K) :=
  .of fun i j ↦ hasseDeriv ((μ i).mapDomain Fin.succ + (ν j).mapDomain (lastVar m)) P

@[simp]
theorem hasseDerivMatrix_apply {p : ℕ} (μ : Fin p → (Fin m →₀ ℕ)) (ν : Fin p → (Fin 1 →₀ ℕ))
    (P : MvPolynomial (Fin (m + 1)) K) (i j : Fin p) :
    hasseDerivMatrix μ ν P i j
      = hasseDeriv ((μ i).mapDomain Fin.succ + (ν j).mapDomain (lastVar m)) P := rfl

/-- **The determinant of the matrix of Hasse derivatives is the product of the two generalized
Wronskians.** This is Cauchy's formula for the determinant of a product: the matrix is the
product of the Wronskian matrix of the `f` family and the transpose of the one of the `g`
family. -/
theorem det_hasseDerivMatrix {p : ℕ} {P : MvPolynomial (Fin (m + 1)) K}
    (f : Fin p → MvPolynomial (Fin m) K) (g : Fin p → MvPolynomial (Fin 1) K)
    (hP : P = ∑ l, rename Fin.succ (f l) * rename (lastVar m) (g l))
    (μ : Fin p → (Fin m →₀ ℕ)) (ν : Fin p → (Fin 1 →₀ ℕ)) :
    (hasseDerivMatrix μ ν P).det
      = rename Fin.succ (genWronskian μ f) * rename (lastVar m) (genWronskian ν g) := by
  have hmat : hasseDerivMatrix μ ν P
      = (genWronskianMatrix μ f).map (rename Fin.succ)
        * Matrix.transpose ((genWronskianMatrix ν g).map (rename (lastVar m))) := by
    ext i j
    have hij : hasseDerivMatrix μ ν P i j
        = ∑ l, rename Fin.succ (hasseDeriv (μ i) (f l))
            * rename (lastVar m) (hasseDeriv (ν j) (g l)) := by
      rw [hasseDerivMatrix_apply, hP, map_sum]
      exact Finset.sum_congr rfl fun l _ ↦ hasseDeriv_add_rename_mul _ _ _ _
    rw [hij, Matrix.mul_apply]
    rfl
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, genWronskian, genWronskian,
    AlgHom.map_det, AlgHom.map_det]
  rfl

end Determinant

end MvPolynomial


end
end
end Upstream62

-- Upstream file DiophantineApproximation/PolynomialDeterminantHeight.lean
section Upstream63
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# The height of a determinant of polynomials

The polynomial Roth's lemma runs on is the determinant of a `p × p` matrix whose entries are
Hasse derivatives of one polynomial `P`. Its height has to be bounded by `p` times the height of
`P` plus a constant, and there is no projective bound on the height of a *sum* of polynomials
that could be applied term by term to the Leibniz expansion: `H(N X + 1)` is `N` while both
summands have height `1`. The estimate has to be made at each absolute value and transported
once, which is what `Finsupp.mulHeight_le_pow_of_forall_iSup_le` is for.

Locally there is nothing to it. A product of `n` polynomials costs one factor
`#(support)` per multiplication at an archimedean absolute value — Gelfond's local estimate with
the *smaller* support, so that the constant stays `B ^ n` and does not grow quadratically with
`n` — and nothing at all at a nonarchimedean one, by Gauss's lemma. A sum of `n!` terms costs
`n!` at an archimedean absolute value and nothing at a nonarchimedean one.

## Main results

* `MvPolynomial.iSup_coeff_prod_le` and
  `MvPolynomial.iSup_coeff_prod_le_of_isNonarchimedean`: the local factor of a finite product.
* `MvPolynomial.iSup_coeff_sum_le` and `MvPolynomial.iSup_coeff_sum_le_of_isNonarchimedean`:
  the local factor of a finite sum.
* `MvPolynomial.iSup_coeff_det_le` and `MvPolynomial.iSup_coeff_det_le_of_isNonarchimedean`:
  the local factor of a determinant.
* `MvPolynomial.mulHeight_det_le`: the height of a determinant of polynomials whose local
  factors are bounded against those of one polynomial `P`.
* `MvPolynomial.card_support_le_prod` and `MvPolynomial.card_support_le_two_pow`: a polynomial
  of partial degrees at most `d` has at most `∏ j, (d j + 1) ≤ 2 ^ ∑ j, d j` monomials.

## Implementation notes

⚠ **The support count, not the total degree, is what keeps the constant linear in `n`.**
`MvPolynomial.iSup_coeff_mul_le_two_pow` charges `2 ^ (totalDegree p + totalDegree q)`, and the
accumulated product in a `n`-fold product has total degree `n` times the individual one, so
iterating it costs `2 ^ (D n (n+1) / 2)`. `MvPolynomial.iSup_coeff_mul_le_card_support` charges
the *minimum* of the two support counts, which is always the new factor's, so iterating it costs
`B ^ n` with `B` a bound on one factor's support. In Roth's lemma `n` is the number of columns
and can be as large as the smallest degree, so the difference is the whole estimate.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Lemma 1.6.11 and Lemma 6.3.7.

This is part of Layer 2.7 of the `DiophantineApproximation` roadmap.
-/

section

open Finset Height AdmissibleAbsValues

namespace MvPolynomial

/-! ### Counting the monomials in a box -/

section Support

variable {σ : Type*} [Fintype σ] {R : Type*} [CommSemiring R]

/-- **A polynomial of partial degrees at most `d` has at most `∏ j, (d j + 1)` monomials.** -/
theorem card_support_le_prod {d : σ → ℕ} {P : MvPolynomial σ R} (h : ∀ j, P.degreeOf j ≤ d j) :
    #P.support ≤ ∏ j, (d j + 1) := by
  classical
  have hsub : P.support ⊆ Finset.image (boxMonomial d) Finset.univ := fun ν hν ↦ by
    obtain ⟨I, rfl⟩ := mem_range_boxMonomial_of_mem_support h hν
    exact Finset.mem_image.mpr ⟨I, Finset.mem_univ I, rfl⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_image_le) ?_)
  rw [Finset.card_univ, Fintype.card_pi]
  simp

/-- The crude form of `MvPolynomial.card_support_le_prod`. -/
theorem card_support_le_two_pow {d : σ → ℕ} {P : MvPolynomial σ R} (h : ∀ j, P.degreeOf j ≤ d j) :
    #P.support ≤ 2 ^ ∑ j, d j := by
  refine le_trans (card_support_le_prod h) ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun j _ ↦ Nat.lt_two_pow_self

end Support

/-! ### Local estimates for sums and products -/

section Local

variable {K : Type*} [Field K] {σ ι : Type*} {v : AbsoluteValue K ℝ}

/-- The local factors of a polynomial are bounded. -/
theorem bddAbove_range_coeff (P : MvPolynomial σ K) (v : AbsoluteValue K ℝ) :
    BddAbove (Set.range fun ν ↦ v (P.coeff ν)) :=
  Finsupp.bddAbove_range_apply P.coeff v

/-- Each local factor is at most the supremum. -/
theorem le_iSup_coeff (P : MvPolynomial σ K) (v : AbsoluteValue K ℝ) (ν : σ →₀ ℕ) :
    v (P.coeff ν) ≤ ⨆ ρ, v (P.coeff ρ) :=
  le_ciSup (bddAbove_range_coeff P v) ν

/-- The local factor of a supremum is nonnegative. -/
theorem iSup_coeff_nonneg (P : MvPolynomial σ K) (v : AbsoluteValue K ℝ) :
    0 ≤ ⨆ ν, v (P.coeff ν) :=
  Real.iSup_nonneg fun _ ↦ v.nonneg _

/-- The local factor of a sign is the local factor. -/
theorem iSup_coeff_neg (P : MvPolynomial σ K) (v : AbsoluteValue K ℝ) :
    (⨆ ν, v ((-P).coeff ν)) = ⨆ ν, v (P.coeff ν) := by
  simp

/-- The local factor of the polynomial `1`. -/
theorem iSup_coeff_one (v : AbsoluteValue K ℝ) :
    (⨆ ν : σ →₀ ℕ, v ((1 : MvPolynomial σ K).coeff ν)) = 1 := by
  classical
  have h0 : v ((1 : MvPolynomial σ K).coeff 0) = 1 := by
    rw [MvPolynomial.coeff_one, ite_eq_left rfl, map_one]
  refine le_antisymm (Real.iSup_le (fun ν ↦ ?_) zero_le_one) (le_of_eq_of_le h0.symm
    (le_iSup_coeff _ v 0))
  rcases eq_or_ne ν 0 with rfl | h
  · exact le_of_eq h0
  · rw [MvPolynomial.coeff_one, ite_eq_right (Ne.symm h), map_zero]
    exact zero_le_one

/-- **The local factor of a finite product**, with one support count per factor. -/
theorem iSup_coeff_prod_le (s : Finset ι) (f : ι → MvPolynomial σ K) {B C : ℝ} (hB : 1 ≤ B)
    (hC : 0 ≤ C) (hsupp : ∀ a ∈ s, (#(f a).support : ℝ) ≤ B)
    (hf : ∀ a ∈ s, (⨆ ν, v ((f a).coeff ν)) ≤ C) :
    (⨆ ν, v ((∏ a ∈ s, f a).coeff ν)) ≤ (B * C) ^ #s := by
  classical
  induction s using Finset.induction with
  | empty => simpa using le_of_eq (iSup_coeff_one v)
  | insert a s ha ih =>
      have hBC : (0 : ℝ) ≤ B * C := mul_nonneg (le_trans zero_le_one hB) hC
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      refine le_trans (iSup_coeff_mul_le_card_support v (f a) (∏ b ∈ s, f b)) ?_
      refine le_trans (mul_le_mul (le_trans (by exact_mod_cast Nat.cast_le.mpr (min_le_left _ _))
        (hsupp a (Finset.mem_insert_self a s)))
        (mul_le_mul (hf a (Finset.mem_insert_self a s))
          (ih (fun b hb ↦ hsupp b (Finset.mem_insert_of_mem hb))
            fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
          (iSup_coeff_nonneg _ v) hC)
        (mul_nonneg (iSup_coeff_nonneg _ v) (iSup_coeff_nonneg _ v))
        (le_trans zero_le_one hB)) (le_of_eq (by ring)) |>.trans (le_of_eq rfl)

/-- **The local factor of a finite product at a nonarchimedean absolute value**, by Gauss's
lemma, with no constant. -/
theorem iSup_coeff_prod_le_of_isNonarchimedean (hv : IsNonarchimedean v) (s : Finset ι)
    (f : ι → MvPolynomial σ K) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ a ∈ s, (⨆ ν, v ((f a).coeff ν)) ≤ C) :
    (⨆ ν, v ((∏ a ∈ s, f a).coeff ν)) ≤ C ^ #s := by
  classical
  induction s using Finset.induction with
  | empty => simpa using le_of_eq (iSup_coeff_one v)
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ',
        iSup_coeff_mul hv]
      exact mul_le_mul (hf a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) (iSup_coeff_nonneg _ v) hC

/-- **The local factor of a finite sum**, at the cost of the number of terms. -/
theorem iSup_coeff_sum_le (s : Finset ι) (f : ι → MvPolynomial σ K) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ a ∈ s, (⨆ ν, v ((f a).coeff ν)) ≤ C) :
    (⨆ ν, v ((∑ a ∈ s, f a).coeff ν)) ≤ #s * C := by
  refine Real.iSup_le (fun ν ↦ ?_) (by positivity)
  rw [coeff_sum]
  refine le_trans (v.sum_le _ _) ?_
  calc ∑ a ∈ s, v ((f a).coeff ν) ≤ ∑ _a ∈ s, C :=
        Finset.sum_le_sum fun a ha ↦ le_trans (le_iSup_coeff _ v ν) (hf a ha)
    _ = #s * C := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **The local factor of a finite sum at a nonarchimedean absolute value**, with no constant. -/
theorem iSup_coeff_sum_le_of_isNonarchimedean (hv : IsNonarchimedean v) (s : Finset ι)
    (f : ι → MvPolynomial σ K) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ a ∈ s, (⨆ ν, v ((f a).coeff ν)) ≤ C) :
    (⨆ ν, v ((∑ a ∈ s, f a).coeff ν)) ≤ C := by
  refine Real.iSup_le (fun ν ↦ ?_) hC
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hC
  rw [coeff_sum]
  obtain ⟨b, hb, hble⟩ := hv.finset_image_add_of_nonempty (g := fun a ↦ (f a).coeff ν) hs
  exact le_trans hble (le_trans (le_iSup_coeff _ v ν) (hf b hb))

end Local

/-! ### The determinant -/

section Det

variable {K : Type*} [Field K] {σ : Type*} {v : AbsoluteValue K ℝ} {n : ℕ}

/-- **The local factor of a determinant.** -/
theorem iSup_coeff_det_le (A : Matrix (Fin n) (Fin n) (MvPolynomial σ K)) {B C : ℝ} (hB : 1 ≤ B)
    (hC : 0 ≤ C) (hsupp : ∀ i j, (#(A i j).support : ℝ) ≤ B)
    (hA : ∀ i j, (⨆ ν, v ((A i j).coeff ν)) ≤ C) :
    (⨆ ν, v (A.det.coeff ν)) ≤ (n.factorial : ℝ) * (B * C) ^ n := by
  classical
  rw [Matrix.det_apply']
  refine le_trans (iSup_coeff_sum_le (C := (B * C) ^ n) _ _ (by positivity) fun τ _ ↦ ?_)
    (le_of_eq ?_)
  · have hprod : (⨆ ν, v ((∏ i, A (τ i) i).coeff ν)) ≤ (B * C) ^ n := by
      simpa using iSup_coeff_prod_le Finset.univ (fun i ↦ A (τ i) i) hB hC
        (fun i _ ↦ hsupp _ _) fun i _ ↦ hA _ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h] <;> simpa using hprod
  · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- **The local factor of a determinant at a nonarchimedean absolute value.** -/
theorem iSup_coeff_det_le_of_isNonarchimedean (hv : IsNonarchimedean v)
    (A : Matrix (Fin n) (Fin n) (MvPolynomial σ K)) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ i j, (⨆ ν, v ((A i j).coeff ν)) ≤ C) :
    (⨆ ν, v (A.det.coeff ν)) ≤ C ^ n := by
  classical
  rw [Matrix.det_apply']
  refine iSup_coeff_sum_le_of_isNonarchimedean hv _ _ (by positivity) fun τ _ ↦ ?_
  have hprod : (⨆ ν, v ((∏ i, A (τ i) i).coeff ν)) ≤ C ^ n := by
    simpa using iSup_coeff_prod_le_of_isNonarchimedean hv Finset.univ (fun i ↦ A (τ i) i) hC
      fun i _ ↦ hA _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h] <;> simpa using hprod

variable [AdmissibleAbsValues K]

/-- **The height of a determinant of polynomials.** The entries are compared with one polynomial
`P`, up to a constant at the archimedean absolute values and with no constant at the others,
which is exactly what a Hasse derivative satisfies. -/
theorem mulHeight_det_le (A : Matrix (Fin n) (Fin n) (MvPolynomial σ K))
    {P : MvPolynomial σ K} (hP : P ≠ 0) {B C : ℝ} (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hsupp : ∀ i j, (#(A i j).support : ℝ) ≤ B)
    (harch : ∀ v ∈ archAbsVal (K := K), ∀ i j,
      (⨆ ν, v ((A i j).coeff ν)) ≤ C * ⨆ ν, v (P.coeff ν))
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), ∀ i j,
      (⨆ ν, v ((A i j).coeff ν)) ≤ ⨆ ν, v (P.coeff ν)) :
    A.det.mulHeight ≤ ((n.factorial : ℝ) * (B * C) ^ n) ^ totalWeight K * P.mulHeight ^ n := by
  have hone : (1 : ℝ) ≤ (n.factorial : ℝ) * (B * C) ^ n := by
    have h1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
    have h2 : (1 : ℝ) ≤ (B * C) ^ n := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hB hC)
    exact one_le_mul_of_one_le_of_one_le h1 h2
  refine mulHeight_le_pow_of_forall_iSup_le hP hone (fun v hv ↦ ?_) fun v hv ↦ ?_
  · refine le_trans (iSup_coeff_det_le A hB
      (mul_nonneg (le_trans zero_le_one hC) (iSup_coeff_nonneg P v)) hsupp (harch v hv))
      (le_of_eq ?_)
    rw [mul_pow]
    ring
  · exact iSup_coeff_det_le_of_isNonarchimedean (AdmissibleAbsValues.isNonarchimedean v hv) A
      (iSup_coeff_nonneg P v) (hnon v hv)

end Det

end MvPolynomial

end
end Upstream63

-- Upstream file DiophantineApproximation/RothDeterminant.lean
section Upstream64
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# The determinant of a matrix of Hasse derivatives

The inductive step of Roth's lemma runs on one polynomial: the determinant of the `p × p` matrix
whose `(i, j)` entry is a Hasse derivative of `P` at an order `ρ i j`. Three things have to be
known about it, and all three are uniform in the orders.

* Its partial degrees are at most `p` times those of `P`, because a determinant is a sum of
  products of `p` entries and a Hasse derivative does not raise a degree.
* Its height is at most `p` times that of `P`, plus `totalWeight K` times an explicit constant:
  `log p!` from the Leibniz expansion and `2 (∑ j, d j) p log 2` from the `p` multiplications and
  the `p` differentiations, each of which costs a factor `2 ^ (∑ j, d j)` at an archimedean
  absolute value and nothing at a nonarchimedean one.
* Its index at `ξ` is at least the sum over the columns of the index of `P` minus the weight of
  the order, because the index is a valuation.

## Main results

* `MvPolynomial.degreeOf_det_le`: the degree bound for a determinant of polynomials.
* `MvPolynomial.totalDegree_le_sum_degreeOf`: the total degree against the partial degrees.
* `MvPolynomial.logHeight_det_hasseDeriv_le`: the height bound.
* `MvPolynomial.le_index_det`: the index bound.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Lemma 6.3.7.

This is part of Layer 2.7 of the `DiophantineApproximation` roadmap.
-/

section

open Finset Height AdmissibleAbsValues

open scoped ENNReal

namespace MvPolynomial

/-! ### Degrees -/

section Degrees

variable {σ R : Type*} [CommRing R]

/-- **The degree of a determinant of polynomials.** -/
theorem degreeOf_det_le {n : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) (j : σ) {D : ℕ}
    (h : ∀ i l, (A i l).degreeOf j ≤ D) : (A.det).degreeOf j ≤ n * D := by
  classical
  rw [Matrix.det_apply']
  refine le_trans (degreeOf_sum_le j _ _) (Finset.sup_le fun τ _ ↦ ?_)
  refine le_trans (degreeOf_mul_le j _ _) ?_
  have hsign : ((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ R).degreeOf j = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> rw [hs] <;> simp
  rw [hsign, zero_add]
  refine le_trans (degreeOf_prod_le j _ _) ?_
  calc ∑ i, (A (τ i) i).degreeOf j ≤ ∑ _i : Fin n, D := Finset.sum_le_sum fun i _ ↦ h _ _
    _ = n * D := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

variable [Fintype σ]

/-- The total degree is at most the sum of the partial degrees. -/
theorem totalDegree_le_sum_degreeOf (P : MvPolynomial σ R) :
    P.totalDegree ≤ ∑ j, P.degreeOf j := by
  rw [totalDegree]
  refine Finset.sup_le fun ν hν ↦ ?_
  have hsum : (ν.sum fun _ e ↦ e) = ∑ j, ν j :=
    Finsupp.sum_of_support_subset ν (Finset.subset_univ _) (fun _ e ↦ e) fun _ _ ↦ rfl
  rw [hsum]
  exact Finset.sum_le_sum fun j _ ↦ degreeOf_le_iff.mp (le_refl (P.degreeOf j)) ν hν

end Degrees

/-! ### The height of a determinant of Hasse derivatives -/

section HeightDet

variable {σ K : Type*} [Fintype σ] [Field K] [AdmissibleAbsValues K]

/-- **The height of a determinant of Hasse derivatives of one polynomial.** -/
theorem logHeight_det_hasseDeriv_le {n : ℕ} {d : σ → ℕ} {P : MvPolynomial σ K} (hP : P ≠ 0)
    (hdeg : ∀ j, P.degreeOf j ≤ d j) (ρ : Fin n → Fin n → (σ →₀ ℕ)) :
    (Matrix.of fun i j ↦ hasseDeriv (ρ i j) P).det.logHeight
      ≤ (totalWeight K : ℝ) * (Real.log n.factorial + 2 * (∑ j, (d j : ℝ)) * n * Real.log 2)
        + n * P.logHeight := by
  set D : ℕ := ∑ j, d j with hD
  have hdD : P.totalDegree ≤ D := le_trans (totalDegree_le_sum_degreeOf P)
    (Finset.sum_le_sum fun j _ ↦ hdeg j)
  have hentrydeg : ∀ i j (l : σ), ((Matrix.of fun i j ↦ hasseDeriv (ρ i j) P) i j).degreeOf l
      ≤ d l := fun i j l ↦ le_trans (le_trans (degreeOf_hasseDeriv_le _ _ _)
        (Nat.sub_le _ _)) (hdeg l)
  have hsupp : ∀ i j, (#((Matrix.of fun i j ↦ hasseDeriv (ρ i j) P) i j).support : ℝ)
      ≤ (2 : ℝ) ^ D := by
    intro i j
    exact_mod_cast card_support_le_two_pow (d := d) (hentrydeg i j)
  have hB : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ one_le_two
  have hpowle : (2 : ℝ) ^ P.totalDegree ≤ (2 : ℝ) ^ D :=
    pow_le_pow_right₀ one_le_two hdD
  have hbound := mulHeight_det_le (Matrix.of fun i j ↦ hasseDeriv (ρ i j) P) hP hB hB hsupp
    (fun v _ i j ↦ le_trans (iSup_coeff_hasseDeriv_le v (ρ i j) P)
      (mul_le_mul_of_nonneg_right hpowle (iSup_coeff_nonneg P v)))
    (fun v hv i j ↦ iSup_coeff_hasseDeriv_le_of_isNonarchimedean
      (AdmissibleAbsValues.isNonarchimedean v hv) (ρ i j) P)
  have hC : ((n.factorial : ℝ) * ((2 : ℝ) ^ D * (2 : ℝ) ^ D) ^ n)
      = (n.factorial : ℝ) * (2 : ℝ) ^ (2 * D * n) := by
    rw [← pow_add, ← pow_mul]
    ring_nf
  rw [hC] at hbound
  have hlog := Real.log_le_log (MvPolynomial.mulHeight_pos _) hbound
  rw [← MvPolynomial.logHeight_eq_log_mulHeight,
    Real.log_mul (by positivity) (pow_ne_zero _ (MvPolynomial.mulHeight_ne_zero P)),
    Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    ← MvPolynomial.logHeight_eq_log_mulHeight] at hlog
  refine le_trans hlog (le_of_eq ?_)
  have hDcast : (D : ℝ) = ∑ j, (d j : ℝ) := by rw [hD]; push_cast; ring
  push_cast
  rw [← hDcast]

end HeightDet

/-! ### The index of a determinant -/

section IndexDet

variable {σ R : Type*} [CommRing R] [IsDomain R]

/-- **The index of a determinant from below.** A column bound transfers to the determinant,
because the index is a valuation: the index of the Leibniz sum is at least the minimum over the
permutations of the sum of the indices of the entries, and each permutation picks one entry from
every column. -/
theorem le_index_det {n : ℕ} (d : σ → ℝ) (hd : ∀ j, 0 ≤ d j) (α : σ → R)
    (A : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) {c : Fin n → ℝ≥0∞}
    (h : ∀ i j, c j ≤ index d α (A i j)) :
    ∑ j, c j ≤ index d α A.det := by
  classical
  rw [Matrix.det_apply']
  refine le_index_sum d hd α _ _ fun τ _ ↦ ?_
  have hsign : index d α (((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ R) * ∏ i, A (τ i) i)
      = index d α (∏ i, A (τ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs
    · rw [hs]
      norm_num
    · rw [hs]
      push_cast
      rw [neg_one_mul, index_neg]
  rw [hsign, index_prod d hd α]
  exact Finset.sum_le_sum fun i _ ↦ h (τ i) i

end IndexDet

end MvPolynomial

end
end Upstream64

-- Upstream file DiophantineApproximation/RothEstimates.lean
section Upstream65
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# The three elementary estimates behind Roth's lemma

Roth's lemma is an induction whose step is one inequality between real numbers, and the
inequality has three separable parts.

*The degrees sum to twice the largest.* With `2 * d j ≤ d (j + 1)` the degrees at least double,
so `∑ j, d j ≤ 2 * d (last)` — which is why the constant `4 m d` of the hypothesis can absorb
`2 (∑ j, d j) log 2`.

*The index of the determinant is quadratic in the index of `P`.* Summing
`max 0 (x - i / e)` over `i < p` with `p ≤ e + 1` gives at least `p * min (x/2) (x²/4)`: for
large `x` all `p` terms survive and the sum is about `p x`, for small `x` only about `x e` of
them do and the sum is about `x² e / 2`. The *square* is the whole reason Roth's lemma has the
exponent `2 ^ (1 - m)`.

*The two ends meet.* `min (x/2) (x²/4) ≤ (c + 1) θ²` with `x > (2 m + 3.5) θ` and `θ < 1/2` is a
contradiction as soon as `c ≤ 2 m + 2`, which is what the constant `2 m` of the conclusion is
chosen for.

## Main results

* `Fin.sum_le_two_mul_last`: the geometric sum of the degrees.
* `Real.le_sum_max_sub_div`: the quadratic lower bound.
* `Real.roth_numeric`: the closing contradiction.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Lemma 6.3.7.

This is part of Layer 2.7 of the `DiophantineApproximation` roadmap.
-/

section

namespace Fin

/-- **A sequence that at least doubles sums to at most twice its last term.** -/
theorem sum_le_two_mul_last : ∀ {n : ℕ} (D : Fin (n + 1) → ℝ), (∀ j, 0 ≤ D j) →
    (∀ j : Fin n, 2 * D j.castSucc ≤ D j.succ) → ∑ j, D j ≤ 2 * D (Fin.last n) := by
  intro n
  induction n with
  | zero =>
      intro D hnn _
      rw [Fin.sum_univ_one]
      have h0 : (0 : Fin 1) = Fin.last 0 := rfl
      rw [h0]
      linarith [hnn (Fin.last 0)]
  | succ n ih =>
      intro D hnn h
      rw [Fin.sum_univ_castSucc]
      have hIH := ih (fun j ↦ D j.castSucc) (fun j ↦ hnn _)
        (fun j ↦ by rw [← Fin.succ_castSucc]; exact h j.castSucc)
      have hlast := h (Fin.last n)
      rw [Fin.succ_last] at hlast
      linarith [hnn (Fin.last (n + 1))]

end Fin

namespace Real

/-- The sum of the first `n` natural numbers, as a real number. -/
theorem sum_range_cast_id (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- The sum of `max 0 (x - i / e)` over a prefix, from below. -/
theorem le_sum_max_sub_div_aux {p e n : ℕ} (hn : n ≤ p) {x : ℝ} :
    (n : ℝ) * x - (n : ℝ) * ((n : ℝ) - 1) / 2 / e
      ≤ ∑ i ∈ Finset.range p, max 0 (x - (i : ℕ) / (e : ℝ)) := by
  have hstep : ∑ i ∈ Finset.range n, (x - (i : ℕ) / (e : ℝ))
      ≤ ∑ i ∈ Finset.range p, max 0 (x - (i : ℕ) / (e : ℝ)) := by
    refine le_trans (Finset.sum_le_sum fun i _ ↦ le_max_right 0 _) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hn))
      fun i _ _ ↦ le_max_left _ _
  refine le_trans (le_of_eq ?_) hstep
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, sum_range_cast_id]

/-- **The quadratic lower bound.** -/
theorem le_sum_max_sub_div {p e : ℕ} (hp : 0 < p) (hple : p ≤ e + 1) (he : 1 ≤ e) {x : ℝ}
    (hx : 0 ≤ x) :
    (p : ℝ) * min (x / 2) (x ^ 2 / 4)
      ≤ ∑ i ∈ Finset.range p, max 0 (x - (i : ℕ) / (e : ℝ)) := by
  have hep : (0 : ℝ) < e := by exact_mod_cast he
  have hpp : (0 : ℝ) < p := by exact_mod_cast hp
  have hple' : (p : ℝ) ≤ (e : ℝ) + 1 := by exact_mod_cast hple
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  rcases le_or_gt ((p : ℝ) - 1) (x * e) with hcase | hcase
  · refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hpp.le) ?_
    refine le_trans ?_ (le_sum_max_sub_div_aux (le_refl p) (e := e) (x := x))
    have hd1 : ((p : ℝ) - 1) / e ≤ x := (div_le_iff₀ hep).mpr hcase
    have hd2 : (p : ℝ) * ((p : ℝ) - 1) / 2 / e = (p : ℝ) * (((p : ℝ) - 1) / e) / 2 := by
      field_simp
    rw [hd2]
    have := mul_le_mul_of_nonneg_left hd1 hpp.le
    linarith
  · set N : ℕ := ⌊x * e⌋₊ with hN
    have hfl : (N : ℝ) ≤ x * e := Nat.floor_le (by positivity)
    have hfl' : x * e < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    have hNp : N + 1 ≤ p := by
      have h1 : (N : ℝ) + 1 < (p : ℝ) := by linarith
      have h2 : N + 1 < p := by exact_mod_cast h1
      omega
    have hkey := le_sum_max_sub_div_aux (n := N + 1) (e := e) hNp (x := x)
    have hkey' : ((N : ℝ) + 1) * x - ((N : ℝ) + 1) * (N : ℝ) / 2 / e
        ≤ ∑ i ∈ Finset.range p, max 0 (x - (i : ℕ) / (e : ℝ)) := by
      refine le_trans (le_of_eq ?_) hkey
      push_cast
      ring
    refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hpp.le) (le_trans ?_ hkey')
    have h2e : (p : ℝ) ≤ 2 * e := by linarith
    have hNe : (N : ℝ) / e ≤ x := (div_le_iff₀ hep).mpr hfl
    have hA : ((N : ℝ) + 1) * (N : ℝ) / 2 / e = ((N : ℝ) + 1) * ((N : ℝ) / e) / 2 := by
      field_simp
    have hstep1 : ((N : ℝ) + 1) * x / 2
        ≤ ((N : ℝ) + 1) * x - ((N : ℝ) + 1) * (N : ℝ) / 2 / e := by
      rw [hA]
      have := mul_le_mul_of_nonneg_left hNe (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)
      linarith
    have hstep2 : x * e * x / 2 ≤ ((N : ℝ) + 1) * x / 2 := by
      have := mul_le_mul_of_nonneg_right hfl'.le hx
      linarith
    have hstep3 : (p : ℝ) * (x ^ 2 / 4) ≤ x * e * x / 2 := by
      nlinarith [mul_le_mul_of_nonneg_right h2e (sq_nonneg x)]
    linarith

/-- **The closing contradiction of the inductive step of Roth's lemma.** -/
theorem roth_numeric {mm θ t x s c : ℝ} (hmm : 0 ≤ mm) (hθ0 : 0 < θ) (hθ : θ < 1 / 2)
    (hs : s ≤ θ ^ 2) (hx : x = t - s) (hc : c ≤ 2 * mm + 2)
    (ht : 2 * (mm + 2) * θ < t) (hmin : min (x / 2) (x ^ 2 / 4) ≤ c * θ ^ 2 + s) : False := by
  have hθ2 : θ ^ 2 < θ / 2 := by nlinarith
  have hxlb : (2 * mm + 3.5) * θ < x := by nlinarith
  have hub : c * θ ^ 2 + s ≤ (2 * mm + 3) * θ ^ 2 := by nlinarith
  have hx0 : 0 < x := by nlinarith
  rcases min_cases (x / 2) (x ^ 2 / 4) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h] at hmin
    have hgap : (0 : ℝ) < (2 * mm + 3) * (θ / 2 - θ ^ 2) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [hgap]
  · rw [h] at hmin
    have hpos : (0 : ℝ) < (2 * mm + 3.5) * θ := mul_pos (by linarith) hθ0
    have hsq : ((2 * mm + 3.5) * θ) ^ 2 < x ^ 2 := by
      rw [sq, sq]
      exact mul_self_lt_mul_self hpos.le hxlb
    have hfin : (2 * mm + 3) * θ ^ 2 * 4 ≤ ((2 * mm + 3.5) * θ) ^ 2 := by
      nlinarith [sq_nonneg θ, mul_nonneg (mul_nonneg hmm hmm) (sq_nonneg θ),
        mul_nonneg hmm (sq_nonneg θ)]
    linarith

end Real

end
end Upstream65

-- Upstream file DiophantineApproximation/RothLemma.lean
section Upstream66
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/









/-!
# Roth's lemma

**Roth's lemma** (Bombieri–Gubler, Lemma 6.3.7): for a nonzero `P` in `m` variables over a number
field, with `degreeOf j P ≤ d j`, degrees that drop by a factor at least `σ ≤ 1/2` at each step,
and a point `ξ` whose coordinates are high enough against the height of `P`, the index of `P` at
`ξ` is at most `2 m σ ^ (2 ^ (1 - m))`.

The proof is the induction the roadmap describes, and this file is only its bookkeeping: the
decomposition and the determinant identity are `DiophantineApproximation/RothDecomposition.lean`,
the three estimates on the determinant are `DiophantineApproximation/RothDeterminant.lean`, the
one-variable case is `DiophantineApproximation/RothBaseCase.lean`, and the real inequalities are
`DiophantineApproximation/RothEstimates.lean`.

## Main results

* `MvPolynomial.rothProp`: the induction, in the normalization in which the separated variable is
  `X 0` and the degrees **increase**.
* `MvPolynomial.index_le_of_degree_ratio`: Roth's lemma in the book's normalization, with
  decreasing degrees and the exponent `(1 / 2) ^ (m - 1)`.

## Implementation notes

⚠ **The parameter of the induction is `θ`, not `σ`.** Written with `σ` the inductive step would
have to replace `σ` by `√σ`, a real power; written with `θ` and `σ = θ ^ (2 ^ m)` it replaces `θ`
by `θ ^ 2` and *leaves `σ` alone*, so the hypotheses on the degrees carry over unchanged and no
`Real.rpow` appears anywhere inside the induction. The book's statement is recovered once, at the
end, by taking `θ = σ ^ ((1 / 2) ^ (m - 1))`.

⚠ **The reduction to `θ < 1/2` is what makes the constant uniform.** At `θ ≥ 1/2` the conclusion
`index ≤ 2 m θ` is free, because the index of a polynomial of partial degrees at most `d` is at
most the number of variables; so the inductive step may assume `θ < 1/2`, and it is that
assumption — through `θ ^ 2 < θ / 2` — that closes the two cases of the quadratic estimate with
room to spare. Without it the base case would have to be carried at the sharper constant `1`.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Lemma 6.3.7 and Lemma 6.3.9.

This is Layer 2.7 of the `DiophantineApproximation` roadmap.
-/

section

open Finset Height AdmissibleAbsValues

open scoped ENNReal

namespace MvPolynomial

/-- **The constant of Roth's lemma** in `m + 1` variables. -/
def rothConst (m : ℕ) : ℝ := 2 * (m + 1)

theorem rothConst_le (m : ℕ) : rothConst m ≤ 2 * m + 2 := le_of_eq (by rw [rothConst]; ring)

theorem rothConst_nonneg (m : ℕ) : 0 ≤ rothConst m := by
  rw [rothConst]
  positivity

theorem rothConst_succ (m : ℕ) : rothConst (m + 1) = 2 * (m + 2) := by
  rw [rothConst]
  push_cast
  ring

/-- **The statement of Roth's lemma in `m + 1` variables**, in the normalization in which the
separated variable is `X 0` and the degrees increase. -/
def RothProp (K : Type*) [Field K] [NumberField K] (m : ℕ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ ^ 2 ^ m ≤ 1 / 2 →
    ∀ d : Fin (m + 1) → ℕ, (∀ j, 1 ≤ d j) →
      (∀ j : Fin m, (d j.castSucc : ℝ) ≤ θ ^ 2 ^ m * d j.succ) →
      ∀ P : MvPolynomial (Fin (m + 1)) K, P ≠ 0 → (∀ j, P.degreeOf j ≤ d j) →
        ∀ ξ : Fin (m + 1) → K,
          (∀ j, P.logHeight + 4 * (m + 1) * d (Fin.last m) * totalWeight K
                  ≤ θ ^ 2 ^ m * (d j * logHeight₁ (ξ j))) →
          index (fun j ↦ (d j : ℝ)) ξ P ≤ ENNReal.ofReal (rothConst m * θ)

variable {K : Type*} [Field K] [NumberField K]

/-- **Roth's lemma in one variable.** -/
theorem rothProp_zero : RothProp K 0 := by
  let _ : Unique (Fin (0 + 1)) := ⟨⟨0⟩, fun j ↦ Fin.ext (by omega)⟩
  intro θ hθ0 hθ1 d hd1 _ P hP hdeg ξ hheight
  simp only [pow_zero, pow_one] at hθ1 hheight
  have hlast : (Fin.last 0 : Fin (0 + 1)) = default := Fin.ext (by omega)
  have hfun : (fun j : Fin (0 + 1) ↦ (d j : ℝ))
      = fun _ : Fin (0 + 1) ↦ ((d default : ℕ) : ℝ) :=
    funext fun j ↦ by rw [show j = default from Fin.ext (by omega)]
  rw [hfun]
  refine le_trans (index_le_base hP (hd1 default) (hdeg default) ξ hθ0 ?_) ?_
  · have h := hheight default
    rw [hlast] at h
    push_cast at h ⊢
    linarith
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [rothConst]
    push_cast
    linarith

/-- **The height of the determinant of the matrix of Hasse derivatives**, in the form the
induction consumes: `p` times the height of `P` plus `p` times `4 d`, where `d` is the largest
degree. The three contributions are `log p!` from the Leibniz expansion, `2 (∑ j, d j) p log 2`
from the multiplications and the differentiations, and nothing else. -/
theorem logHeight_det_le_roth {m p : ℕ} {d : Fin (m + 2) → ℕ} {P : MvPolynomial (Fin (m + 2)) K}
    (hP : P ≠ 0) (hdeg : ∀ j, P.degreeOf j ≤ d j)
    (hdd : ∀ j : Fin (m + 1), 2 * (d j.castSucc : ℝ) ≤ d j.succ)
    (hple : p ≤ d 0 + 1) (ρ : Fin p → Fin p → (Fin (m + 2) →₀ ℕ)) :
    (Matrix.of fun i j ↦ hasseDeriv (ρ i j) P).det.logHeight
      ≤ p * (P.logHeight + 4 * (d (Fin.last (m + 1)) : ℝ) * totalWeight K) := by
  have hmono : Monotone fun j ↦ (d j : ℝ) := Fin.monotone_iff_le_succ.mpr fun j ↦ by
    have h := hdd j
    have h0 : (0 : ℝ) ≤ (d j.castSucc : ℝ) := Nat.cast_nonneg _
    linarith
  set M : ℝ := (d (Fin.last (m + 1)) : ℝ) with hM
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hd0M : (d 0 : ℝ) ≤ M := hmono (Fin.zero_le _)
  have hDsum : ∑ j, (d j : ℝ) ≤ 2 * M :=
    Fin.sum_le_two_mul_last _ (fun j ↦ Nat.cast_nonneg _) hdd
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hplereal : (p : ℝ) ≤ M + 1 := by
    have hpd : (p : ℝ) ≤ (d 0 : ℝ) + 1 := by exact_mod_cast hple
    linarith
  have hlogp : Real.log p ≤ M := by
    rcases Nat.eq_zero_or_pos p with rfl | hpp
    · simpa using hM0
    · refine le_trans (Real.log_le_log (by exact_mod_cast hpp) hplereal) ?_
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < M + 1 by linarith)
      linarith
  have hfact : Real.log (p.factorial : ℝ) ≤ (p : ℝ) * M := by
    have h1 : ((p.factorial : ℕ) : ℝ) ≤ ((p ^ p : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_le_pow p
    refine le_trans (Real.log_le_log (by exact_mod_cast p.factorial_pos) h1) ?_
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left hlogp hp0
  have hlog2' : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hA : 2 * (∑ j, (d j : ℝ)) * p * Real.log 2 ≤ 4 * M * p * Real.log 2 := by
    nlinarith [hDsum, mul_nonneg hp0 hlog2']
  have hB : 4 * M * p * Real.log 2 ≤ 4 * M * p * 0.6931471808 := by
    nlinarith [Real.log_two_lt_d9, mul_nonneg hM0 hp0]
  have hkey : Real.log (p.factorial : ℝ) + 2 * (∑ j, (d j : ℝ)) * p * Real.log 2
      ≤ 4 * (p : ℝ) * M := by
    nlinarith [hfact, hA, hB, mul_nonneg hp0 hM0]
  have htw : (0 : ℝ) ≤ (totalWeight K : ℝ) := Nat.cast_nonneg _
  refine le_trans (logHeight_det_hasseDeriv_le hP hdeg ρ) ?_
  nlinarith [hkey, htw]

/-- A weighted sum of an order against weights bounded below. -/
theorem _root_.Finsupp.sum_div_le_degree_div {σ : Type*} (μ : σ →₀ ℕ) {D : σ → ℝ} {e : ℝ}
    (he : 0 < e) (hD : ∀ l, e ≤ D l) :
    (μ.sum fun l k ↦ (k : ℝ) / D l) ≤ ((μ.degree : ℕ) : ℝ) / e := by
  have hDpos : ∀ l, 0 < D l := fun l ↦ lt_of_lt_of_le he (hD l)
  rw [Finsupp.degree_apply, Nat.cast_sum, Finset.sum_div, Finsupp.sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) he (hD l)

/-- **The inductive step of Roth's lemma.** -/
theorem rothProp_succ {m : ℕ} (ih : RothProp K m) : RothProp K (m + 1) := by
  intro θ hθ0 hθ1 d hd1 hratio P hP hdeg ξ hheight
  set s : ℝ := θ ^ 2 ^ (m + 1) with hsdef
  obtain ⟨dr, hdrf⟩ : ∃ dr : Fin (m + 2) → ℝ, dr = fun j ↦ (d j : ℝ) := ⟨_, rfl⟩
  have hdr : ∀ j, dr j = (d j : ℝ) := fun j ↦ by rw [hdrf]
  rw [← hdrf]
  have hdrpos : ∀ j, 0 < dr j := fun j ↦ by
    rw [hdr]
    exact_mod_cast hd1 j
  have hdrnn : ∀ j, 0 ≤ dr j := fun j ↦ (hdrpos j).le
  have hθlt1 : θ < 1 := by
    by_contra hc
    push Not at hc
    exact absurd hθ1 (by nlinarith [one_le_pow₀ hc (n := 2 ^ (m + 1))])
  have hs0 : 0 < s := by
    rw [hsdef]
    positivity
  have hsθ2 : s ≤ θ ^ 2 := by
    rw [hsdef]
    exact pow_le_pow_of_le_one hθ0.le hθlt1.le
      (by simpa using Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) (show 1 ≤ m + 1 by omega))
  have hshalf : s ≤ 1 / 2 := hθ1
  have hdd : ∀ j : Fin (m + 1), 2 * dr j.castSucc ≤ dr j.succ := by
    intro j
    have h := hratio j
    have h2 : s * dr j.succ ≤ (1 / 2) * dr j.succ :=
      mul_le_mul_of_nonneg_right hshalf (hdrnn _)
    rw [hdr, hdr]
    rw [hdr] at h2
    linarith
  have hTcard : index dr ξ P ≤ ((m + 2 : ℕ) : ℝ≥0∞) := by
    have h := index_le_card hdrpos hP (fun j ↦ by rw [hdr]; exact_mod_cast hdeg j) ξ
    simpa using h
  rcases le_or_gt (1 / 2 : ℝ) θ with hbig | hsmall
  · refine le_trans hTcard ?_
    rw [← ENNReal.ofReal_natCast, rothConst_succ]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    nlinarith
  by_contra hcon
  push Not at hcon
  have hTne : index dr ξ P ≠ ⊤ := ne_top_of_le_ne_top (by simp) hTcard
  set t : ℝ := (index dr ξ P).toReal with htdef
  have hTeq : index dr ξ P = ENNReal.ofReal t := (ENNReal.ofReal_toReal hTne).symm
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have htlb : rothConst (m + 1) * θ < t := by
    by_contra hle
    push Not at hle
    have hbad : index dr ξ P ≤ ENNReal.ofReal (rothConst (m + 1) * θ) := by
      rw [hTeq]
      exact ENNReal.ofReal_le_ofReal hle
    exact absurd hbad (not_le.mpr hcon)
  obtain ⟨p, f, g, hp0, hple, hfind, hgind, hdecomp⟩ := exists_tensor_decomposition hP
  obtain ⟨μ, hμord, hWf0⟩ := exists_genWronskian_ne_zero hfind
  obtain ⟨ν, hνord, hWg0⟩ := exists_genWronskian_ne_zero hgind
  set Wf := genWronskian μ f with hWfd
  set Wg := genWronskian ν g with hWgd
  set U := (hasseDerivMatrix μ ν P).det with hUd
  have hple' : p ≤ d 0 + 1 := le_trans hple (Nat.add_le_add_right (hdeg 0) 1)
  have hUeq : U = rename Fin.succ Wf * rename (lastVar (m + 1)) Wg :=
    det_hasseDerivMatrix f g hdecomp μ ν
  have hrenWf0 : rename (Fin.succ : Fin (m + 1) → Fin (m + 2)) Wf ≠ 0 :=
    fun h ↦ hWf0 (rename_injective _ (Fin.succ_injective _) (by rw [h, map_zero]))
  have hrenWg0 : rename (lastVar (m + 1)) Wg ≠ 0 :=
    fun h ↦ hWg0 (rename_injective _ (lastVar_injective _) (by rw [h, map_zero]))
  have hU0 : U ≠ 0 := by
    rw [hUeq]
    exact mul_ne_zero hrenWf0 hrenWg0
  have hdisj : Disjoint (Set.range (Fin.succ : Fin (m + 1) → Fin (m + 2)))
      (Set.range (lastVar (m + 1))) := by
    rw [range_lastVar, Set.disjoint_singleton_right]
    exact zero_notMem_range_succ
  have hEdeg : ∀ (i j : Fin p) (l : Fin (m + 2)),
      (hasseDerivMatrix μ ν P i j).degreeOf l ≤ d l := fun i j l ↦
    le_trans (le_trans (degreeOf_hasseDeriv_le _ _ _) (Nat.sub_le _ _)) (hdeg l)
  have hUdeg : ∀ l, U.degreeOf l ≤ p * d l := fun l ↦
    degreeOf_det_le _ l fun i j ↦ hEdeg i j l
  have hWfdeg : ∀ j : Fin (m + 1), Wf.degreeOf j ≤ p * d j.succ := by
    intro j
    have h1 : U.degreeOf j.succ = (rename Fin.succ Wf).degreeOf j.succ
        + (rename (lastVar (m + 1)) Wg).degreeOf j.succ := by
      rw [hUeq, degreeOf_mul_eq hrenWf0 hrenWg0]
    rw [degreeOf_rename_eq_zero (notMem_range_lastVar (Fin.succ_ne_zero j)),
      degreeOf_rename_of_injective (Fin.succ_injective _), add_zero] at h1
    rw [← h1]
    exact hUdeg j.succ
  have hWgdeg : Wg.degreeOf default ≤ p * d 0 := by
    have hdf : (default : Fin 1) = 0 := Subsingleton.elim _ _
    have h2 : (rename (lastVar (m + 1)) Wg).degreeOf 0 = Wg.degreeOf 0 :=
      degreeOf_rename_of_injective (lastVar_injective (m + 1)) (0 : Fin 1)
    have h1 : U.degreeOf 0 = (rename (Fin.succ : Fin (m + 1) → Fin (m + 2)) Wf).degreeOf 0
        + (rename (lastVar (m + 1)) Wg).degreeOf 0 := by
      rw [hUeq, degreeOf_mul_eq hrenWf0 hrenWg0]
    rw [degreeOf_rename_eq_zero zero_notMem_range_succ, zero_add, h2] at h1
    rw [hdf, ← h1]
    exact hUdeg 0
  have hdd' : ∀ j : Fin (m + 1), 2 * (d j.castSucc : ℝ) ≤ (d j.succ : ℝ) := fun j ↦ by
    rw [← hdr, ← hdr]
    exact hdd j
  have hUheight : U.logHeight
      ≤ p * (P.logHeight + 4 * (d (Fin.last (m + 1)) : ℝ) * totalWeight K) :=
    logHeight_det_le_roth hP hdeg hdd' hple'
      (fun i j ↦ (μ i).mapDomain Fin.succ + (ν j).mapDomain (lastVar (m + 1)))
  have hsplit : Wf.logHeight + Wg.logHeight = U.logHeight := by
    rw [hUeq]
    exact (logHeight_rename_mul_rename_of_disjoint (Fin.succ_injective _)
      (lastVar_injective _) hdisj hWf0 hWg0).symm
  have hWfh : Wf.logHeight ≤ U.logHeight := by
    have h := MvPolynomial.logHeight_nonneg Wg
    linarith [hsplit]
  have hWgh : Wg.logHeight ≤ U.logHeight := by
    have h := MvPolynomial.logHeight_nonneg Wf
    linarith [hsplit]
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
  have htw : (0 : ℝ) ≤ (totalWeight K : ℝ) := Nat.cast_nonneg _
  have hpow : (θ ^ 2) ^ 2 ^ m = s := by
    rw [hsdef, ← pow_mul, pow_succ]
    ring_nf
  have hmono : Monotone dr := Fin.monotone_iff_le_succ.mpr fun j ↦ by
    have h := hdd j
    have h0 := hdrnn j.castSucc
    linarith
  have hIHf : index (fun j : Fin (m + 1) ↦ ((p * d j.succ : ℕ) : ℝ)) (fun j ↦ ξ j.succ) Wf
      ≤ ENNReal.ofReal (rothConst m * θ ^ 2) := by
    refine ih (θ ^ 2) (by positivity) (by rw [hpow]; exact hθ1) (fun j ↦ p * d j.succ)
      (fun j ↦ Nat.mul_pos hp0 (hd1 j.succ)) (fun j ↦ ?_) Wf hWf0 hWfdeg
      (fun j ↦ ξ j.succ) (fun j ↦ ?_)
    · rw [hpow]
      have h := hratio j.succ
      rw [← Fin.succ_castSucc] at h
      push_cast
      nlinarith [h, hpr]
    · rw [hpow, Fin.succ_last]
      have hh := mul_le_mul_of_nonneg_left (hheight j.succ) hpr.le
      push_cast at hh ⊢
      nlinarith [hWfh, hUheight, hh]
  have hIHg : index (fun _ : Fin 1 ↦ ((p * d 0 : ℕ) : ℝ)) (fun _ ↦ ξ 0) Wg
      ≤ ENNReal.ofReal s := by
    refine index_le_base hWg0 (Nat.mul_pos hp0 (hd1 0)) hWgdeg (fun _ ↦ ξ 0) hs0 ?_
    have hh := mul_le_mul_of_nonneg_left (hheight 0) hpr.le
    have hd0M : (d 0 : ℝ) ≤ (d (Fin.last (m + 1)) : ℝ) := by
      rw [← hdr, ← hdr]
      exact hmono (Fin.zero_le _)
    have hmm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    push_cast at hh ⊢
    have hWgU : Wg.logHeight ≤ (p : ℝ) * P.logHeight
        + 4 * (p : ℝ) * (d (Fin.last (m + 1)) : ℝ) * (totalWeight K : ℝ) := by
      nlinarith [hWgh, hUheight]
    have hA : 4 * ((p : ℝ) * (d 0 : ℝ)) * (totalWeight K : ℝ)
        ≤ 4 * ((p : ℝ) * (d (Fin.last (m + 1)) : ℝ)) * (totalWeight K : ℝ) := by
      have h1 : (0 : ℝ) ≤ 4 * (p : ℝ) * (totalWeight K : ℝ) := by positivity
      nlinarith [hd0M, h1]
    have hB : (8 : ℝ) * (p : ℝ) * (d (Fin.last (m + 1)) : ℝ) * (totalWeight K : ℝ)
        ≤ 4 * ((m : ℝ) + 1 + 1) * ((p : ℝ) * (d (Fin.last (m + 1)) : ℝ))
          * (totalWeight K : ℝ) := by
      have h2 : (0 : ℝ) ≤ (p : ℝ) * (d (Fin.last (m + 1)) : ℝ) * (totalWeight K : ℝ) := by
        positivity
      nlinarith [hmm, h2]
    linarith [hWgU, hA, hB, hh]
  have hcastf : (fun j : Fin (m + 1) ↦ ((p * d j.succ : ℕ) : ℝ))
      = fun j : Fin (m + 1) ↦ (p : ℝ) * dr j.succ := by
    funext j
    rw [hdr]
    push_cast
    ring
  have hcastg : (fun _ : Fin 1 ↦ ((p * d 0 : ℕ) : ℝ)) = fun _ : Fin 1 ↦ (p : ℝ) * dr 0 := by
    funext j
    rw [hdr]
    push_cast
    ring
  rw [hcastf] at hIHf
  rw [hcastg] at hIHg
  have hUup : index (fun l ↦ (p : ℝ) * dr l) ξ U
      ≤ ENNReal.ofReal (rothConst m * θ ^ 2 + s) := by
    rw [hUeq, index_mul _ (fun l ↦ mul_nonneg hpr.le (hdrnn l)) ξ,
      index_rename (Fin.succ_injective _), index_rename (lastVar_injective _),
      ENNReal.ofReal_add (mul_nonneg (rothConst_nonneg m) (sq_nonneg θ)) hs0.le]
    exact add_le_add hIHf hIHg
  have hdr0succ : dr 0 ≤ s * dr (Fin.succ 0) := by
    have h := hratio 0
    rw [Fin.castSucc_zero] at h
    rw [hdr, hdr]
    exact h
  have hμbound : ∀ i : Fin p, ((μ i).sum fun l k ↦ (k : ℝ) / dr l.succ) ≤ s := by
    intro i
    have hminw : ∀ l : Fin (m + 1), dr (Fin.succ 0) ≤ dr l.succ := fun l ↦
      hmono (Fin.succ_le_succ_iff.mpr (Fin.zero_le l))
    refine le_trans (Finsupp.sum_div_le_degree_div (μ i) (hdrpos _) hminw) ?_
    rw [div_le_iff₀ (hdrpos _)]
    have h1 : (((μ i).degree : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hμord i
    have hi : ((i : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast i.isLt
    have h2 : (p : ℝ) ≤ dr 0 + 1 := by
      rw [hdr]
      exact_mod_cast hple'
    linarith [hdr0succ]
  have hνbound : ∀ j : Fin p, ((ν j).sum fun _ k ↦ (k : ℝ) / dr 0) ≤ ((j : ℕ) : ℝ) / dr 0 := by
    intro j
    refine le_trans (Finsupp.sum_div_le_degree_div (ν j) (hdrpos 0) fun _ ↦ le_refl _) ?_
    have h1 : (((ν j).degree : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hνord j
    gcongr
    exact hdrnn 0
  have hweight : ∀ i j : Fin p,
      (((μ i).mapDomain Fin.succ + (ν j).mapDomain (lastVar (m + 1))).sum
          fun l k ↦ (k : ℝ) / dr l)
        ≤ s + ((j : ℕ) : ℝ) / dr 0 := by
    intro i j
    rw [Finsupp.sum_add_index' (fun l ↦ by simp) (fun l k₁ k₂ ↦ by push_cast; ring),
      sum_mapDomain_div (Fin.succ_injective _), sum_mapDomain_div (lastVar_injective _)]
    exact add_le_add (hμbound i) (hνbound j)
  have hentry : ∀ i j : Fin p,
      index dr ξ P - ENNReal.ofReal (s + ((j : ℕ) : ℝ) / dr 0)
        ≤ index dr ξ (hasseDerivMatrix μ ν P i j) := by
    intro i j
    rw [tsub_le_iff_right, hasseDerivMatrix_apply]
    exact le_trans (index_le_hasseDeriv_add dr hdrnn ξ P
        ((μ i).mapDomain Fin.succ + (ν j).mapDomain (lastVar (m + 1))))
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (hweight i j)))
  have hlow : ∑ j : Fin p, (index dr ξ P - ENNReal.ofReal (s + ((j : ℕ) : ℝ) / dr 0))
      ≤ index dr ξ U := by
    rw [hUd]
    exact le_index_det dr hdrnn ξ _ hentry
  have hSum : ∑ j : Fin p, (index dr ξ P - ENNReal.ofReal (s + ((j : ℕ) : ℝ) / dr 0))
      = ENNReal.ofReal (∑ j : Fin p, max 0 (t - s - ((j : ℕ) : ℝ) / dr 0)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ le_max_left _ _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnn : (0 : ℝ) ≤ s + ((j : ℕ) : ℝ) / dr 0 :=
      add_nonneg hs0.le (div_nonneg (Nat.cast_nonneg _) (hdrnn 0))
    have hcg : t - (s + ((j : ℕ) : ℝ) / dr 0) = t - s - ((j : ℕ) : ℝ) / dr 0 := by ring
    rw [hTeq, ← ENNReal.ofReal_sub _ hnn, hcg]
    rcases le_or_gt 0 (t - s - ((j : ℕ) : ℝ) / dr 0) with hge | hlt
    · rw [max_eq_right hge]
    · rw [max_eq_left hlt.le, ENNReal.ofReal_of_nonpos hlt.le, ENNReal.ofReal_zero]
  have hcomb : (p : ℝ)⁻¹ * (∑ j : Fin p, max 0 (t - s - ((j : ℕ) : ℝ) / dr 0))
      ≤ rothConst m * θ ^ 2 + s := by
    have h1 : ENNReal.ofReal ((p : ℝ)⁻¹)
        * ENNReal.ofReal (∑ j : Fin p, max 0 (t - s - ((j : ℕ) : ℝ) / dr 0))
        ≤ ENNReal.ofReal (rothConst m * θ ^ 2 + s) := by
      calc ENNReal.ofReal ((p : ℝ)⁻¹)
            * ENNReal.ofReal (∑ j : Fin p, max 0 (t - s - ((j : ℕ) : ℝ) / dr 0))
          ≤ ENNReal.ofReal ((p : ℝ)⁻¹) * index dr ξ U := by
            gcongr
            exact hSum ▸ hlow
        _ = index (fun l ↦ (p : ℝ) * dr l) ξ U :=
            (index_const_mul_weights dr hpr hdrnn ξ U).symm
        _ ≤ ENNReal.ofReal (rothConst m * θ ^ 2 + s) := hUup
    rw [← ENNReal.ofReal_mul (by positivity)] at h1
    refine (ENNReal.ofReal_le_ofReal_iff ?_).mp h1
    exact add_nonneg (mul_nonneg (rothConst_nonneg m) (sq_nonneg θ)) hs0.le
  have hrc : rothConst (m + 1) * θ = 2 * ((m : ℝ) + 2) * θ := by
    rw [rothConst_succ]
  rw [hrc] at htlb
  have hts : (0 : ℝ) ≤ t - s := by
    have h2 : θ ^ 2 < θ := by nlinarith
    have hmm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    nlinarith [htlb, hsθ2, hθ0]
  have hS : (p : ℝ) * min ((t - s) / 2) ((t - s) ^ 2 / 4)
      ≤ ∑ j : Fin p, max 0 (t - s - ((j : ℕ) : ℝ) / dr 0) := by
    have heq : ∑ j : Fin p, max 0 (t - s - ((j : ℕ) : ℝ) / dr 0)
        = ∑ j ∈ Finset.range p, max 0 (t - s - (j : ℝ) / ((d 0 : ℕ) : ℝ)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ max 0 (t - s - (j : ℝ) / ((d 0 : ℕ) : ℝ))) p]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hdr]
    rw [heq]
    exact Real.le_sum_max_sub_div hp0 hple' (hd1 0) hts
  have hmin : min ((t - s) / 2) ((t - s) ^ 2 / 4) ≤ rothConst m * θ ^ 2 + s := by
    refine le_of_mul_le_mul_left ?_ hpr
    refine le_trans hS ?_
    have h := mul_le_mul_of_nonneg_left hcomb hpr.le
    rw [← mul_assoc, mul_inv_cancel₀ hpr.ne', one_mul] at h
    exact h
  exact Real.roth_numeric (Nat.cast_nonneg m) hθ0 hsmall hsθ2 rfl (rothConst_le m) htlb hmin


theorem rothConst_le_two_mul (m : ℕ) : rothConst m ≤ 2 * ((m : ℝ) + 1) :=
  le_of_eq (by rw [rothConst])

/-- **Roth's lemma, in the normalization of the induction**: the separated variable is `X 0`, the
degrees increase, and the parameter is `θ` with `σ = θ ^ (2 ^ m)`. -/
theorem rothProp_of (m : ℕ) : RothProp K m := by
  induction m with
  | zero => exact rothProp_zero
  | succ m ih => exact rothProp_succ ih

/-- **Roth's lemma** (Bombieri–Gubler, Lemma 6.3.7). For a nonzero polynomial in `m + 1`
variables over a number field whose partial degrees are bounded by `d`, whose degrees drop by a
factor at least `σ ≤ 1 / 2` at every step, and whose point `ξ` has coordinates high enough
against the height of `P`, the index is at most `2 (m + 1) σ ^ ((1 / 2) ^ m)`.

Heights are the relative ones of Mathlib, so the constant term `4 (m + 1) d 0` of the hypothesis
carries the factor `totalWeight K`; dividing every height by `totalWeight K = [K : ℚ]` gives the
statement in absolute logarithmic heights. -/
theorem index_le_of_degree_ratio {m : ℕ} {d : Fin (m + 1) → ℕ} (hd1 : ∀ j, 1 ≤ d j)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (hratio : ∀ j : Fin m, (d j.succ : ℝ) ≤ σ * d j.castSucc)
    {P : MvPolynomial (Fin (m + 1)) K} (hP : P ≠ 0) (hdeg : ∀ j, P.degreeOf j ≤ d j)
    (ξ : Fin (m + 1) → K)
    (hheight : ∀ j, P.logHeight + 4 * (m + 1) * d 0 * totalWeight K
        ≤ σ * (d j * logHeight₁ (ξ j))) :
    index (fun j ↦ (d j : ℝ)) ξ P
      ≤ ENNReal.ofReal (2 * ((m : ℝ) + 1) * σ ^ ((1 / 2 : ℝ) ^ m)) := by
  set θ : ℝ := σ ^ ((1 / 2 : ℝ) ^ m) with hθdef
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hσ0 _
  have hθpow : θ ^ 2 ^ m = σ := by
    rw [hθdef, ← Real.rpow_natCast (σ ^ ((1 / 2 : ℝ) ^ m)) (2 ^ m), ← Real.rpow_mul hσ0.le]
    rw [show ((1 / 2 : ℝ) ^ m) * ((2 ^ m : ℕ) : ℝ) = 1 by
      push_cast
      rw [div_pow, one_pow, div_mul_cancel₀]
      positivity]
    exact Real.rpow_one σ
  have hkey := rothProp_of (K := K) m θ hθ0 (by rw [hθpow]; exact hσ1)
    (fun j ↦ d j.rev) (fun j ↦ hd1 _) (fun j ↦ ?_) (rename Fin.rev P)
    (fun h ↦ hP (rename_injective _ Fin.rev_injective (by rw [h, map_zero]))) (fun j ↦ ?_)
    (fun j ↦ ξ j.rev) (fun j ↦ ?_)
  · rw [index_rename Fin.rev_injective] at hkey
    simp only [Fin.rev_rev] at hkey
    refine le_trans hkey (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (rothConst_le_two_mul m) hθ0.le
  · rw [hθpow]
    have h := hratio j.rev
    rw [← Fin.rev_castSucc, ← Fin.rev_succ] at h
    exact h
  · have h := hdeg j.rev
    have h2 : (rename Fin.rev P).degreeOf j = P.degreeOf j.rev := by
      have := degreeOf_rename_of_injective (p := P) Fin.rev_injective j.rev
      rwa [Fin.rev_rev] at this
    rw [h2]
    exact h
  · rw [hθpow, Fin.rev_last, logHeight_rename_of_injective Fin.rev_injective]
    exact hheight j.rev

/-! ### Acceptance criteria -/

section Acceptance

/-- **Acceptance test: in one variable the lemma reads `index ≤ 2 σ`.** The exponent
`(1 / 2) ^ 0` is `1`, so the conclusion is linear in `σ` and the lemma is Bombieri–Gubler's
Lemma 6.3.9 at a worse constant. -/
example {d : Fin 1 → ℕ} (hd1 : ∀ j, 1 ≤ d j) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    {P : MvPolynomial (Fin 1) K} (hP : P ≠ 0) (hdeg : ∀ j, P.degreeOf j ≤ d j) (ξ : Fin 1 → K)
    (hheight : ∀ j, P.logHeight + 4 * (((0 : ℕ) : ℝ) + 1) * (d 0 : ℝ) * (totalWeight K : ℝ)
        ≤ σ * ((d j : ℝ) * logHeight₁ (ξ j))) :
    index (fun j ↦ (d j : ℝ)) ξ P ≤ ENNReal.ofReal (2 * σ) := by
  simpa using index_le_of_degree_ratio hd1 hσ0 hσ1 (fun j ↦ j.elim0) hP hdeg ξ hheight

/-- **Acceptance test: in two variables the exponent is a square root.** This is the case that
fixes the shape of the induction: the quadratic lower bound on the index of the determinant
turns `σ` into `√σ`, and every further variable squares the exponent again. -/
example {d : Fin 2 → ℕ} (hd1 : ∀ j, 1 ≤ d j) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (hratio : ∀ j : Fin 1, (d j.succ : ℝ) ≤ σ * (d j.castSucc : ℝ))
    {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0) (hdeg : ∀ j, P.degreeOf j ≤ d j) (ξ : Fin 2 → K)
    (hheight : ∀ j, P.logHeight + 4 * (((1 : ℕ) : ℝ) + 1) * (d 0 : ℝ) * (totalWeight K : ℝ)
        ≤ σ * ((d j : ℝ) * logHeight₁ (ξ j))) :
    index (fun j ↦ (d j : ℝ)) ξ P ≤ ENNReal.ofReal (4 * Real.sqrt σ) := by
  refine le_trans (index_le_of_degree_ratio hd1 hσ0 hσ1 hratio hP hdeg ξ hheight)
    (le_of_eq (congrArg ENNReal.ofReal ?_))
  rw [Real.sqrt_eq_rpow]
  norm_num

/-- **Rejection test: the closing inequality needs `θ < 1/2`.** At `θ = 1` every other hypothesis
of `Real.roth_numeric` holds and there is no contradiction, so the reduction to small `θ` — free
because the index of a polynomial of partial degrees at most `d` is at most the number of
variables — is what the uniform constant `2 m` rests on. -/
example : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ (1 : ℝ) ^ 2 ∧ (3.5 : ℝ) = 4.5 - 1
    ∧ (2 : ℝ) ≤ 2 * 0 + 2 ∧ 2 * ((0 : ℝ) + 2) * 1 < 4.5
    ∧ min ((3.5 : ℝ) / 2) ((3.5 : ℝ) ^ 2 / 4) ≤ 2 * (1 : ℝ) ^ 2 + 1 := by
  norm_num

/-- **Rejection test: the `min` of `Real.le_sum_max_sub_div` is not decoration.** With `p = 3`,
`e = 2` and `x = 1/2` the sum is `1/2`, which is *less* than the linear half `p x / 2 = 3/4`;
only the quadratic half `p x ^ 2 / 4 = 3/16` survives. -/
example :
    (∑ i ∈ Finset.range 3, max 0 ((1 : ℝ) / 2 - (i : ℕ) / (2 : ℝ)) < 3 * ((1 : ℝ) / 2) / 2)
      ∧ 3 * ((1 : ℝ) / 2) ^ 2 / 4
          ≤ ∑ i ∈ Finset.range 3, max 0 ((1 : ℝ) / 2 - (i : ℕ) / (2 : ℝ)) := by
  norm_num [Finset.sum_range_succ]

end Acceptance

end MvPolynomial

end
end Upstream66
