import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Proofs.NumberTheory.EFPolynomials
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Depth.Rees
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Square
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.Height
import Mathlib.GroupTheory.CosetCover
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.NumberTheory.Height.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Sum

/-!
Adapted for Lean 4.36 from rwst/Subspace-Theorems at commit
30cdebcd87e4d990b3f08e1b3828b3bda7883c06. See Subspace-LICENSE.txt.
The original copyright and authorship are recorded at each source
boundary. The port reuses the local qualitative development, groups
imports and encloses the source files in individual Lean sections.
-/

-- Upstream file STForMathlib/RingTheory/Ideal/LocalLength.lean
section IntervalSource48
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






-- Used only inside proofs.


/-!
# Lengths of localized quotients

For a prime `𝔭` of a commutative ring `A` and an ideal `I`, `Ideal.localLength 𝔭 I` is the length
`ℓ(A_𝔭 / I A_𝔭)` of the localized quotient over the local ring `A_𝔭`. These lengths are the
multiplicities in the associativity formula for degrees.

The basic identity is the exact sequence `0 → A/(I : f) → A/I → A/(I + (f)) → 0`, whose first
map is multiplication by `f`. It survives localization, since colon ideals by one element commute
with localization (`Ideal.map_colon_singleton`).

## Main definitions

* `Ideal.colonMulMap I f`: multiplication by `f`, as a map `A/(I : f) → A/I`.
* `Ideal.localLength 𝔭 I`: the length of `A_𝔭 / I A_𝔭` over `A_𝔭`.

## Main statements

* `Ideal.exact_colonMulMap`: the exact sequence `0 → A/(I : f) → A/I → A/(I + (f)) → 0`.
* `Ideal.length_quotient_eq_add_colon`: `ℓ(A/I) = ℓ(A/(I : f)) + ℓ(A/(I + (f)))`.
* `Ideal.localLength_eq_add_colon`: the same for localized quotients.
* `Ideal.localLength_self`, `Ideal.localLength_of_not_le`, `Ideal.localLength_top`: the values
  `1` and `0` on the prime itself, on ideals not inside it, and on the unit ideal.
-/



variable {A : Type*} [CommRing A]

namespace Ideal

/-- Multiplication by `f`, as a map `A/(I : f) → A/I`. -/
noncomputable def colonMulMap (I : Ideal A) (f : A) : (A ⧸ I.colon {f}) →ₗ[A] A ⧸ I :=
  (I.colon {f}).liftQ (I.mkQ ∘ₗ LinearMap.mulRight A f) fun x hx ↦ by
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hx
    exact (Submodule.Quotient.mk_eq_zero I).mpr hx

theorem colonMulMap_mk (I : Ideal A) (f x : A) :
    colonMulMap I f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (x * f) :=
  rfl

theorem colonMulMap_injective (I : Ideal A) (f : A) : Function.Injective (colonMulMap I f) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [LinearMap.mem_ker, Submodule.mkQ_apply, colonMulMap_mk, Submodule.Quotient.mk_eq_zero] at hx
  rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_colon_singleton, smul_eq_mul]
  exact hx

/-- **The exact sequence of a colon ideal.** `0 → A/(I : f) → A/I → A/(I + (f)) → 0`, the first
map being multiplication by `f`. -/
theorem exact_colonMulMap (I : Ideal A) (f : A) :
    Function.Exact (colonMulMap I f) (Submodule.factor (le_sup_left : I ≤ I ⊔ span {f})) := by
  intro y
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  have hh : Submodule.factor (le_sup_left : I ≤ I ⊔ span {f}) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk y := rfl
  rw [Submodule.mkQ_apply, hh, Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hy
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨c, rfl⟩ := mem_span_singleton'.mp hc
    refine ⟨Submodule.Quotient.mk c, ?_⟩
    rw [colonMulMap_mk, Submodule.Quotient.eq]
    simpa using I.neg_mem ha
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [Submodule.mkQ_apply, colonMulMap_mk, Submodule.Quotient.eq] at hx
    have : y = x * f - (x * f - y) := by ring
    rw [this]
    exact Submodule.sub_mem _ (mem_sup_right (mem_span_singleton'.mpr ⟨x, rfl⟩))
      (mem_sup_left hx)

/-- The lengths along the exact sequence of a colon ideal:
`ℓ(A/I) = ℓ(A/(I : f)) + ℓ(A/(I + (f)))`. -/
theorem length_quotient_eq_add_colon (I : Ideal A) (f : A) :
    Module.length A (A ⧸ I) =
      Module.length A (A ⧸ I.colon {f}) + Module.length A (A ⧸ (I ⊔ span {f})) :=
  Module.length_eq_add_of_exact _ _ (colonMulMap_injective I f) (Submodule.factor_surjective _)
    (exact_colonMulMap I f)

/-- Colon ideals by one element commute with localization. -/
theorem map_colon_singleton (M : Submonoid A) {S : Type*} [CommRing S] [Algebra A S]
    [IsLocalization M S] (I : Ideal A) (f : A) :
    (I.colon {f}).map (algebraMap A S) = (I.map (algebraMap A S)).colon {algebraMap A S f} := by
  apply le_antisymm
  · rw [map_le_iff_le_comap]
    intro x hx
    rw [mem_comap, Submodule.mem_colon_singleton, smul_eq_mul, ← map_mul]
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hx
    exact mem_map_of_mem _ hx
  · intro y hy
    obtain ⟨x, s, rfl⟩ := IsLocalization.mk'_surjective M y
    rw [Submodule.mem_colon_singleton, smul_eq_mul, ← IsLocalization.mk'_one (M := M) S f,
      ← IsLocalization.mk'_mul, mul_one, IsLocalization.mk'_mem_map_algebraMap_iff] at hy
    obtain ⟨m, hm, hmx⟩ := hy
    rw [IsLocalization.mk'_mem_map_algebraMap_iff]
    refine ⟨m, hm, ?_⟩
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_assoc]
    exact hmx

variable (𝔭 : Ideal A) [𝔭.IsPrime]

/-- The length `ℓ(A_𝔭 / I A_𝔭)` over the local ring `A_𝔭`. -/
noncomputable def localLength (I : Ideal A) : ℕ∞ :=
  Module.length (Localization.AtPrime 𝔭)
    (Localization.AtPrime 𝔭 ⧸ I.map (algebraMap A (Localization.AtPrime 𝔭)))

/-- **Localized lengths along a colon ideal.**
`ℓ(A_𝔭/I_𝔭) = ℓ(A_𝔭/(I : f)_𝔭) + ℓ(A_𝔭/(I + (f))_𝔭)`. -/
theorem localLength_eq_add_colon (I : Ideal A) (f : A) :
    localLength 𝔭 I = localLength 𝔭 (I.colon {f}) + localLength 𝔭 (I ⊔ span {f}) := by
  rw [localLength, localLength, localLength, map_colon_singleton 𝔭.primeCompl, map_sup,
    map_span, Set.image_singleton]
  exact length_quotient_eq_add_colon _ _

variable {𝔭} in
/-- A larger ideal has a smaller localized length. -/
theorem localLength_le_of_le {I J : Ideal A} (h : I ≤ J) : localLength 𝔭 J ≤ localLength 𝔭 I :=
  Module.length_le_of_surjective (Submodule.factor (map_mono h)) (Submodule.factor_surjective _)

theorem localLength_top : localLength 𝔭 ⊤ = 0 := by
  rw [localLength, map_top, Module.length_eq_zero_iff]
  infer_instance

variable {𝔭} in
theorem localLength_of_not_le {I : Ideal A} (h : ¬ I ≤ 𝔭) : localLength 𝔭 I = 0 := by
  obtain ⟨x, hxI, hx𝔭⟩ := Set.not_subset.mp h
  have : I.map (algebraMap A (Localization.AtPrime 𝔭)) = ⊤ :=
    eq_top_of_isUnit_mem _ (mem_map_of_mem _ hxI)
      (IsLocalization.map_units (Localization.AtPrime 𝔭) (⟨x, hx𝔭⟩ : 𝔭.primeCompl))
  rw [localLength, this, Module.length_eq_zero_iff]
  infer_instance

theorem localLength_self : localLength 𝔭 𝔭 = 1 := by
  rw [localLength, Localization.AtPrime.map_eq_maximalIdeal]
  have : IsSimpleModule (Localization.AtPrime 𝔭)
      (Localization.AtPrime 𝔭 ⧸ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭)) :=
    isSimpleModule_iff_isCoatom.mpr (isMaximal_def.mp inferInstance)
  exact Module.length_eq_one _ _

variable {𝔭} in
theorem localLength_ne_zero {I : Ideal A} (h : I ≤ 𝔭) : localLength 𝔭 I ≠ 0 := by
  rw [localLength, ne_eq, Module.length_eq_zero_iff, not_subsingleton_iff_nontrivial,
    Quotient.nontrivial_iff, ← lt_top_iff_ne_top]
  refine lt_of_le_of_lt (map_mono h) ?_
  rw [Localization.AtPrime.map_eq_maximalIdeal, lt_top_iff_ne_top]
  exact IsPrime.ne_top inferInstance

end Ideal

end
end IntervalSource48

-- Upstream file STForMathlib/RingTheory/MvPolynomial/Associativity.lean
section IntervalSource49
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.





/-!
# The associativity formula for multiprojective degrees

For a multihomogeneous ideal `I` of `K[X]`, the top form of the Hilbert polynomial is a sum over
the multihomogeneous primes `𝔭 ⊇ I` of maximal dimension, weighted by the lengths
`ℓ(K[X]_𝔭 / I_𝔭)`:
`[T^α] H_I = ∑_𝔭 ℓ(K[X]_𝔭 / I_𝔭) · [T^α] H_𝔭` for `|α| ≥ deg H_I`. In terms of degrees,
`d_α(I) = ∑_𝔭 ℓ_𝔭 · d_α(𝔭)`. See G. Rémond, *Élimination multihomogène*, Chapter 5 of
Nesterenko–Philippon (eds.), *Introduction to algebraic independence theory*, LNM 1752 (2001),
§2.3, and J.-H. Evertse, Acta Arith. **73** (1995), §2.

The proof goes through a *prime filtration*
`I = J_0 ⊂ J_1 ⊂ ⋯ ⊂ J_r = K[X]` with `J_k = J_{k-1} + (f_k)` for multihomogeneous `f_k`, and
`(J_{k-1} : f_k) = 𝔮_k` a multihomogeneous prime (`MvPolynomial.exists_primeFiltration`). A
maximal colon ideal `(J : f)` is prime by the graded primality criterion, which needs a total
order on the grading: we use `Lex (ι → ℕ)`. Each step gives
`H_{J_{k-1}} = H_{J_k} + H_{𝔮_k}(T - deg f_k)` and
`ℓ((K[X]/J_{k-1})_𝔭) = ℓ((K[X]/𝔮_k)_𝔭) + ℓ((K[X]/J_k)_𝔭)`.

Summing up, `H_I = ∑_k H_{𝔮_k}(T - a_k)`. Every summand has nonnegative top coefficients, so there
is no cancellation (`MvPolynomial.totalDegree_le_totalDegree_sum`): `deg H_I` is the largest
`deg H_{𝔮_k}`, and the top form of `H_I` is the sum of the top forms of the `H_{𝔮_k}` of that
degree. The same argument shows that a strictly larger multihomogeneous prime has strictly smaller
dimension (`MvPolynomial.totalDegree_hilbertPoly_lt_of_lt`), so a prime `𝔭` of maximal dimension
meets the filtration only in the factors `𝔮_k = 𝔭`, and `ℓ((K[X]/I)_𝔭)` counts them.

As in `STForMathlib.RingTheory.MvPolynomial.MultiprojectiveDegree`, dimension means `deg H_I`.

## Main statements

* `Ideal.IsWeightedHomogeneous.isPrime_of_mem_or_mem`: the graded primality criterion for the
  multigrading.
* `Ideal.IsWeightedHomogeneous.of_mem_minimalPrimes`: minimal primes of multihomogeneous ideals
  are multihomogeneous.
* `MvPolynomial.exists_primeFiltration`: prime filtrations between multihomogeneous ideals, with
  their effect on Hilbert polynomials and on localized lengths.
* `MvPolynomial.hilbertPoly_ne_zero_of_le`, `MvPolynomial.totalDegree_hilbertPoly_le_of_le`:
  a smaller ideal has a larger dimension.
* `MvPolynomial.coeff_hilbertPoly_le_of_le`, `MvPolynomial.multidegree_le_of_le`: a larger ideal
  has smaller top coefficients and degrees.
* `MvPolynomial.totalDegree_hilbertPoly_lt_of_lt`: a strictly larger prime has a strictly smaller
  dimension.
* `MvPolynomial.coeff_hilbertPoly_eq_sum_localLength` and
  `MvPolynomial.multidegree_eq_sum_localLength`: **the associativity formula**.
-/



open Finset

variable {σ ι K : Type*}

namespace MvPolynomial

section NonnegTop

variable {τ : Type*}

theorem exists_coeff_ne_zero_degree_eq {R : Type*} [CommSemiring R] {P : MvPolynomial ι R}
    (hP : P ≠ 0) : ∃ α : ι →₀ ℕ, P.coeff α ≠ 0 ∧ α.degree = P.totalDegree := by
  have hne : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
    exact hP
  obtain ⟨α, hα, hαdeg⟩ := Finset.exists_mem_eq_sup _ hne fun s ↦ s.sum fun _ e ↦ e
  refine ⟨α, mem_support_iff.mp hα, ?_⟩
  rw [Finsupp.degree_apply, totalDegree, hαdeg]
  rfl

/-- **Nonnegative top forms do not cancel.** If every `P t` has nonnegative coefficients in all
degrees `≥ deg P t`, a nonzero summand survives in the sum, with its degree. -/
theorem totalDegree_le_totalDegree_sum {s : Finset τ} {P : τ → MvPolynomial ι ℚ}
    (h : ∀ t ∈ s, ∀ α : ι →₀ ℕ, (P t).totalDegree ≤ α.degree → 0 ≤ (P t).coeff α)
    {t₀ : τ} (ht₀ : t₀ ∈ s) (hne : P t₀ ≠ 0) :
    (P t₀).totalDegree ≤ (∑ t ∈ s, P t).totalDegree ∧ ∑ t ∈ s, P t ≠ 0 := by
  classical
  set u := s.filter (P · ≠ 0)
  obtain ⟨t₁, ht₁, hmax⟩ := u.exists_max_image (fun t ↦ (P t).totalDegree)
    ⟨t₀, Finset.mem_filter.mpr ⟨ht₀, hne⟩⟩
  obtain ⟨ht₁s, ht₁0⟩ := Finset.mem_filter.mp ht₁
  obtain ⟨α, hα, hαdeg⟩ := exists_coeff_ne_zero_degree_eq ht₁0
  have hnn : ∀ t ∈ s, 0 ≤ (P t).coeff α := by
    intro t ht
    by_cases ht0 : P t = 0
    · simp [ht0]
    · exact h t ht α (hαdeg ▸ hmax t (Finset.mem_filter.mpr ⟨ht, ht0⟩))
  have hpos : 0 < (∑ t ∈ s, P t).coeff α := by
    rw [coeff_sum]
    exact lt_of_lt_of_le (lt_of_le_of_ne (hnn t₁ ht₁s) hα.symm)
      (Finset.single_le_sum hnn ht₁s)
  have hle : α.degree ≤ (∑ t ∈ s, P t).totalDegree := by
    rw [Finsupp.degree_apply]
    exact le_totalDegree (mem_support_iff.mpr hpos.ne')
  refine ⟨?_, fun h0 ↦ by simp [h0] at hpos⟩
  exact (hmax t₀ (Finset.mem_filter.mpr ⟨ht₀, hne⟩)).trans (hαdeg ▸ hle)

theorem totalDegree_shiftPoly (a : ι → ℕ) (P : MvPolynomial ι ℚ) :
    (shiftPoly a P).totalDegree = P.totalDegree := by
  refine le_antisymm (totalDegree_shiftPoly_le a P) ?_
  by_cases hP : P = 0
  · simp [hP]
  obtain ⟨α, hα, hαdeg⟩ := exists_coeff_ne_zero_degree_eq hP
  rw [← hαdeg, Finsupp.degree_apply]
  refine le_totalDegree (mem_support_iff.mpr ?_)
  rwa [agreeAbove_shiftPoly a P α hαdeg.ge]

theorem coeff_shiftPoly_nonneg {a : ι → ℕ} {P : MvPolynomial ι ℚ}
    (h : ∀ α : ι →₀ ℕ, P.totalDegree ≤ α.degree → 0 ≤ P.coeff α) (α : ι →₀ ℕ)
    (hα : (shiftPoly a P).totalDegree ≤ α.degree) : 0 ≤ (shiftPoly a P).coeff α := by
  rw [totalDegree_shiftPoly] at hα
  rw [agreeAbove_shiftPoly a P α hα]
  exact h α hα

theorem shiftPoly_ne_zero (a : ι → ℕ) {P : MvPolynomial ι ℚ} (hP : P ≠ 0) :
    shiftPoly a P ≠ 0 := by
  obtain ⟨α, hα, hαdeg⟩ := exists_coeff_ne_zero_degree_eq hP
  intro h
  apply hα
  rw [← agreeAbove_shiftPoly a P α hαdeg.ge, h]
  simp

theorem shiftPoly_C (a : ι → ℕ) (c : ℚ) : shiftPoly a (C c) = C c := by
  simp [shiftPoly]

end NonnegTop

section Graded

variable [Field K]

theorem exists_isWeightedHomogeneous_mem_notMem {M : Type*} [AddCommMonoid M] {w : σ → M}
    {J L : Ideal (MvPolynomial σ K)} (hL : L.IsWeightedHomogeneous w) (h : ¬ L ≤ J) :
    ∃ f e, IsWeightedHomogeneous w f e ∧ f ∈ L ∧ f ∉ J := by
  classical
  obtain ⟨y, hyL, hyJ⟩ := Set.not_subset.mp h
  by_contra! H
  apply hyJ
  rw [← sum_weightedHomogeneousComponent w y,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp y)]
  exact J.sum_mem fun d _ ↦
    H _ d (weightedHomogeneousComponent_isWeightedHomogeneous d y) (hL hyL d)

attribute [local instance] weightedGradedAlgebra in
theorem _root_.Ideal.IsWeightedHomogeneous.isPrime_of_mem_or_mem_lex [LinearOrder ι] [Finite ι]
    {w : σ → Lex (ι → ℕ)} {P : Ideal (MvPolynomial σ K)} (hP : P.IsWeightedHomogeneous w)
    (hne : P ≠ ⊤)
    (h : ∀ {x y d e}, IsWeightedHomogeneous w x d → IsWeightedHomogeneous w y e → x * y ∈ P →
      x ∈ P ∨ y ∈ P) : P.IsPrime := by
  rw [isWeightedHomogeneous_iff_isHomogeneous] at hP
  refine hP.isPrime_of_homogeneous_mem_or_mem hne ?_
  intro x y hx hy hxy
  obtain ⟨d, hx⟩ := hx
  obtain ⟨e, hy⟩ := hy
  exact h hx hy hxy

variable [DecidableEq ι] {b : σ → ι}

/-- **The graded primality criterion.** A multihomogeneous ideal is prime as soon as it satisfies
the primality condition for multihomogeneous elements. -/
theorem _root_.Ideal.IsWeightedHomogeneous.isPrime_of_mem_or_mem [Finite ι]
    {P : Ideal (MvPolynomial σ K)} (hP : P.IsWeightedHomogeneous (multiWeight b)) (hne : P ≠ ⊤)
    (h : ∀ {x y d e}, IsWeightedHomogeneous (multiWeight b) x d →
      IsWeightedHomogeneous (multiWeight b) y e → x * y ∈ P → x ∈ P ∨ y ∈ P) : P.IsPrime := by
  have := Fintype.ofFinite ι
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have hc : ∀ (d : Lex (ι → ℕ)) (p : MvPolynomial σ K),
      weightedHomogeneousComponent (fun s ↦ toLex (multiWeight b s)) d p =
        weightedHomogeneousComponent (multiWeight b) (ofLex d) p := by
    intro d p
    classical
    ext c
    rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
    rfl
  refine Ideal.IsWeightedHomogeneous.isPrime_of_mem_or_mem_lex
    (w := fun s ↦ toLex (multiWeight b s)) (fun p hp d ↦ ?_) hne
    fun {x y d e} hx hy hxy ↦ h (d := ofLex d) (e := ofLex e) hx hy hxy
  rw [hc]
  exact hP hp _

/-- **Minimal primes of multihomogeneous ideals are multihomogeneous.** The ideal generated by
the multihomogeneous elements of a prime `𝔭 ⊇ I` is prime by the graded primality criterion and
contains `I`, so it is `𝔭` when `𝔭` is minimal. -/
theorem _root_.Ideal.IsWeightedHomogeneous.of_mem_minimalPrimes [Finite ι]
    {I 𝔭 : Ideal (MvPolynomial σ K)} (hI : I.IsWeightedHomogeneous (multiWeight b))
    (h𝔭 : 𝔭 ∈ I.minimalPrimes) : 𝔭.IsWeightedHomogeneous (multiWeight b) := by
  classical
  set J := Ideal.span {f | f ∈ 𝔭 ∧ ∃ e, IsWeightedHomogeneous (multiWeight b) f e}
  have hJ : J.IsWeightedHomogeneous (multiWeight b) :=
    isWeightedHomogeneous_span fun g hg ↦ hg.2
  have hJ𝔭 : J ≤ 𝔭 := Ideal.span_le.mpr fun f hf ↦ hf.1
  have hJp : J.IsPrime := by
    refine hJ.isPrime_of_mem_or_mem (ne_top_of_le_ne_top h𝔭.1.1.ne_top hJ𝔭) ?_
    intro x y d e hx hy hxy
    refine (h𝔭.1.1.mem_or_mem (hJ𝔭 hxy)).imp (fun h ↦ ?_) fun h ↦ ?_
    · exact Ideal.subset_span ⟨h, d, hx⟩
    · exact Ideal.subset_span ⟨h, e, hy⟩
  have hIJ : I ≤ J := by
    intro p hp
    rw [← sum_weightedHomogeneousComponent (multiWeight b) p,
      finsum_eq_sum _ (weightedHomogeneousComponent_finsupp p)]
    exact J.sum_mem fun d _ ↦ Ideal.subset_span
      ⟨h𝔭.1.2 (hI hp d), d, weightedHomogeneousComponent_isWeightedHomogeneous d p⟩
  rwa [le_antisymm hJ𝔭 (h𝔭.2 ⟨hJp, hIJ⟩ hJ𝔭)] at hJ

/-- **Maximal colon ideals are prime.** Between multihomogeneous ideals `J` and `L ⊄ J` there is a
multihomogeneous `f ∈ L \ J` with `(J : f)` prime. -/
theorem exists_isPrime_colon [Finite σ] [Finite ι] {J L : Ideal (MvPolynomial σ K)}
    (hJ : J.IsWeightedHomogeneous (multiWeight b)) (hL : L.IsWeightedHomogeneous (multiWeight b))
    (h : ¬ L ≤ J) :
    ∃ f e, IsWeightedHomogeneous (multiWeight b) f e ∧ f ∈ L ∧ f ∉ J ∧
      (J.colon {f}).IsPrime := by
  set S : Set (Ideal (MvPolynomial σ K)) :=
    {Q | ∃ f e, IsWeightedHomogeneous (multiWeight b) f e ∧ f ∈ L ∧ f ∉ J ∧ Q = J.colon {f}}
  obtain ⟨f₀, e₀, hf₀, hf₀L, hf₀J⟩ := exists_isWeightedHomogeneous_mem_notMem hL h
  obtain ⟨Q, ⟨f, e, hf, hfL, hfJ, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr inferInstance S ⟨_, f₀, e₀, hf₀, hf₀L, hf₀J, rfl⟩
  refine ⟨f, e, hf, hfL, hfJ, (hJ.colon hf).isPrime_of_mem_or_mem ?_ fun {x y d d'} hx _ hxy ↦ ?_⟩
  · intro htop
    apply hfJ
    have : (1 : MvPolynomial σ K) ∈ J.colon {f} := htop ▸ Submodule.mem_top
    rwa [Submodule.mem_colon_singleton, one_smul] at this
  · by_cases hxQ : x ∈ J.colon {f}
    · exact Or.inl hxQ
    right
    have hxf : x * f ∉ J := by rwa [Submodule.mem_colon_singleton, smul_eq_mul] at hxQ
    have hle : J.colon {f} ≤ J.colon {x * f} := fun z hz ↦ by
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at hz ⊢
      rw [mul_left_comm]
      exact J.mul_mem_left x hz
    have heq := (lt_or_eq_of_le hle).resolve_left
      (hmax _ ⟨x * f, d + e, hx.mul hf, L.mul_mem_left x hfL, hxf, rfl⟩)
    rw [heq]
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hxy ⊢
    rwa [← mul_assoc, mul_comm y x]

theorem le_colon_singleton (J : Ideal (MvPolynomial σ K)) (f : MvPolynomial σ K) :
    J ≤ J.colon {f} := fun x hx ↦ by
  rw [Submodule.mem_colon_singleton, smul_eq_mul]
  exact J.mul_mem_right f hx

/-- **Prime filtrations.** Between multihomogeneous ideals `J ≤ L` there is a chain
`J = J_0 ⊂ ⋯ ⊂ J_n = L` whose steps are `J_k = J_{k-1} + (f_k)` with `(J_{k-1} : f_k) = 𝔮_k` a
multihomogeneous prime. So `H_J = H_L + ∑ k, H_{𝔮_k}(T - a_k)` with `a_k = deg f_k`, and
`ℓ((K[X]/J)_𝔭) = ℓ((K[X]/L)_𝔭) + ∑ k, ℓ((K[X]/𝔮_k)_𝔭)` for every prime `𝔭`. -/
theorem exists_primeFiltration [Finite σ] [Finite ι] (hb : Function.Surjective b)
    {L : Ideal (MvPolynomial σ K)} (hL : L.IsWeightedHomogeneous (multiWeight b))
    {J : Ideal (MvPolynomial σ K)} (hJ : J.IsWeightedHomogeneous (multiWeight b))
    (hJL : J ≤ L) :
    ∃ (n : ℕ) (a : Fin n → ι → ℕ) (𝔮 : Fin n → Ideal (MvPolynomial σ K)),
      (∀ k, (𝔮 k).IsPrime ∧ (𝔮 k).IsWeightedHomogeneous (multiWeight b) ∧ J ≤ 𝔮 k) ∧
      hilbertPoly b J = hilbertPoly b L + ∑ k, shiftPoly (a k) (hilbertPoly b (𝔮 k)) ∧
      ∀ (𝔭 : Ideal (MvPolynomial σ K)) [𝔭.IsPrime],
        Ideal.localLength 𝔭 J = Ideal.localLength 𝔭 L + ∑ k, Ideal.localLength 𝔭 (𝔮 k) := by
  induction J using IsNoetherian.induction with
  | hgt J IH =>
  by_cases hLJ : L ≤ J
  · obtain rfl := le_antisymm hJL hLJ
    exact ⟨0, Fin.elim0, Fin.elim0, fun k ↦ k.elim0, by simp, fun 𝔭 _ ↦ by simp⟩
  obtain ⟨f, e, hf, hfL, hfJ, hprime⟩ := exists_isPrime_colon hJ hL hLJ
  have hJ' : Ideal.IsWeightedHomogeneous (multiWeight b) (J ⊔ Ideal.span {f}) :=
    hJ.sup (isWeightedHomogeneous_span fun x hx ↦ ⟨e, (Set.mem_singleton_iff.mp hx) ▸ hf⟩)
  have hlt : J < J ⊔ Ideal.span {f} := lt_of_le_of_ne le_sup_left fun h ↦
    hfJ (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))
  obtain ⟨n, a, 𝔮, h𝔮, hH, hℓ⟩ := IH _ hlt hJ'
    (sup_le hJL (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfL)))
  refine ⟨n + 1, Fin.cons e a, Fin.cons (J.colon {f}) 𝔮, fun k ↦ ?_, ?_, fun 𝔭 _ ↦ ?_⟩
  · refine Fin.cases ⟨hprime, hJ.colon hf, le_colon_singleton J f⟩ (fun k ↦ ?_) k
    exact ⟨(h𝔮 k).1, (h𝔮 k).2.1, le_sup_left.trans (h𝔮 k).2.2⟩
  · have hf0 : f ≠ 0 := fun h ↦ hfJ (h ▸ J.zero_mem)
    have := hilbertPoly_sup_span_singleton hb hJ hf hf0
    rw [hH] at this
    rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [add_left_comm, this, add_sub_cancel]
  · rw [Fin.sum_univ_succ, Fin.cons_zero, Ideal.localLength_eq_add_colon 𝔭 J f, hℓ 𝔭]
    simp only [Fin.cons_succ]
    ring

theorem hilbertPoly_top [Finite σ] [Finite ι] (hb : Function.Surjective b) :
    hilbertPoly b (⊤ : Ideal (MvPolynomial σ K)) = 0 := by
  refine hilbertPoly_eq_of_forall_le hb (isWeightedHomogeneous_top _) (d₀ := 0) fun d _ ↦ ?_
  rw [hilbertFunction, Submodule.restrictScalars_top, top_inf_eq, Nat.sub_self]
  simp

/-- The Hilbert polynomial along a prime filtration, as a sum with nonnegative top forms. -/
private theorem nonneg_filtration [Finite σ] [Finite ι] (hb : Function.Surjective b)
    {L : Ideal (MvPolynomial σ K)} (hL : L.IsWeightedHomogeneous (multiWeight b)) {n : ℕ}
    {a : Fin n → ι → ℕ} {𝔮 : Fin n → Ideal (MvPolynomial σ K)}
    (h𝔮 : ∀ k, (𝔮 k).IsWeightedHomogeneous (multiWeight b)) :
    ∀ t ∈ (univ : Finset (Option (Fin n))), ∀ α : ι →₀ ℕ,
      (t.elim (hilbertPoly b L) fun k ↦ shiftPoly (a k) (hilbertPoly b (𝔮 k))).totalDegree ≤
        α.degree →
      0 ≤ (t.elim (hilbertPoly b L) fun k ↦ shiftPoly (a k) (hilbertPoly b (𝔮 k))).coeff α := by
  rintro (_ | k) _ α hα
  · exact coeff_hilbertPoly_nonneg hb hL hα
  · exact coeff_shiftPoly_nonneg (fun α hα ↦ coeff_hilbertPoly_nonneg hb (h𝔮 k) hα) α hα

/-- A multihomogeneous ideal inside one with nonzero Hilbert polynomial has nonzero Hilbert
polynomial. -/
theorem hilbertPoly_ne_zero_of_le [Finite σ] [Finite ι] (hb : Function.Surjective b)
    {J L : Ideal (MvPolynomial σ K)} (hJ : J.IsWeightedHomogeneous (multiWeight b))
    (hL : L.IsWeightedHomogeneous (multiWeight b)) (hJL : J ≤ L) (hne : hilbertPoly b L ≠ 0) :
    hilbertPoly b J ≠ 0 := by
  obtain ⟨n, a, 𝔮, h𝔮, hH, -⟩ := exists_primeFiltration hb hL hJ hJL
  have := (totalDegree_le_totalDegree_sum (nonneg_filtration hb hL (a := a)
    fun k ↦ (h𝔮 k).2.1) (mem_univ none) hne).2
  rw [Fintype.sum_option] at this
  simp only [Option.elim_none, Option.elim_some] at this
  rwa [← hH] at this

/-- **A smaller ideal has a larger dimension.** -/
theorem totalDegree_hilbertPoly_le_of_le [Finite σ] [Finite ι] (hb : Function.Surjective b)
    {J L : Ideal (MvPolynomial σ K)} (hJ : J.IsWeightedHomogeneous (multiWeight b))
    (hL : L.IsWeightedHomogeneous (multiWeight b)) (hJL : J ≤ L) :
    (hilbertPoly b L).totalDegree ≤ (hilbertPoly b J).totalDegree := by
  by_cases hne : hilbertPoly b L = 0
  · simp [hne]
  obtain ⟨n, a, 𝔮, h𝔮, hH, -⟩ := exists_primeFiltration hb hL hJ hJL
  have := (totalDegree_le_totalDegree_sum (nonneg_filtration hb hL (a := a)
    fun k ↦ (h𝔮 k).2.1) (mem_univ none) hne).1
  rw [Fintype.sum_option] at this
  simp only [Option.elim_none, Option.elim_some] at this
  rwa [← hH] at this

/-- **A larger ideal has smaller top coefficients.** For multihomogeneous `J ≤ L`,
`[T^α] H_L ≤ [T^α] H_J` in every degree `|α| ≥ deg H_J`. -/
theorem coeff_hilbertPoly_le_of_le [Finite σ] [Finite ι] (hb : Function.Surjective b)
    {J L : Ideal (MvPolynomial σ K)} (hJ : J.IsWeightedHomogeneous (multiWeight b))
    (hL : L.IsWeightedHomogeneous (multiWeight b)) (hJL : J ≤ L) {α : ι →₀ ℕ}
    (hα : (hilbertPoly b J).totalDegree ≤ α.degree) :
    (hilbertPoly b L).coeff α ≤ (hilbertPoly b J).coeff α := by
  obtain ⟨n, a, 𝔮, h𝔮, hH, -⟩ := exists_primeFiltration hb hL hJ hJL
  have hnn := nonneg_filtration hb hL (a := a) fun k ↦ (h𝔮 k).2.1
  rw [hH, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum, le_add_iff_nonneg_right]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  by_cases h0 : shiftPoly (a k) (hilbertPoly b (𝔮 k)) = 0
  · simp [h0]
  have := (totalDegree_le_totalDegree_sum hnn (mem_univ (some k)) h0).1
  rw [Fintype.sum_option] at this
  simp only [Option.elim_none, Option.elim_some] at this
  rw [← hH] at this
  exact hnn (some k) (mem_univ _) α (this.trans hα)

/-- **A larger ideal has smaller degrees**: `d_α(L) ≤ d_α(J)` for multihomogeneous `J ≤ L` and
`|α| ≥ deg H_J`. -/
theorem multidegree_le_of_le [Finite σ] [Fintype ι] (hb : Function.Surjective b)
    {J L : Ideal (MvPolynomial σ K)} (hJ : J.IsWeightedHomogeneous (multiWeight b))
    (hL : L.IsWeightedHomogeneous (multiWeight b)) (hJL : J ≤ L) {α : ι →₀ ℕ}
    (hα : (hilbertPoly b J).totalDegree ≤ α.degree) :
    multidegree b L α ≤ multidegree b J α :=
  mul_le_mul_of_nonneg_left (coeff_hilbertPoly_le_of_le hb hJ hL hJL hα)
    (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- **A strictly larger prime has a strictly smaller dimension.** For multihomogeneous primes
`𝔮 < 𝔭` with `H_𝔭 ≠ 0`, `deg H_𝔭 < deg H_𝔮`. -/
theorem totalDegree_hilbertPoly_lt_of_lt [Finite σ] [Finite ι] (hb : Function.Surjective b)
    {𝔮 𝔭 : Ideal (MvPolynomial σ K)} [𝔮.IsPrime] (h𝔮 : 𝔮.IsWeightedHomogeneous (multiWeight b))
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b)) (hlt : 𝔮 < 𝔭) (hne : hilbertPoly b 𝔭 ≠ 0) :
    (hilbertPoly b 𝔭).totalDegree < (hilbertPoly b 𝔮).totalDegree := by
  obtain ⟨g, e, hg, hg𝔭, hg𝔮⟩ := exists_isWeightedHomogeneous_mem_notMem h𝔭 (not_le_of_gt hlt)
  have hJ : (𝔮 ⊔ Ideal.span {g}).IsWeightedHomogeneous (multiWeight b) :=
    h𝔮.sup (isWeightedHomogeneous_span fun x hx ↦ ⟨e, (Set.mem_singleton_iff.mp hx) ▸ hg⟩)
  have hJ𝔭 : 𝔮 ⊔ Ideal.span {g} ≤ 𝔭 :=
    sup_le hlt.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hg𝔭))
  have hne' := hilbertPoly_ne_zero_of_le hb hJ h𝔭 hJ𝔭 hne
  have h1 := totalDegree_hilbertPoly_le_of_le hb hJ h𝔭 hJ𝔭
  have h2 := totalDegree_hilbertPoly_sup_span_singleton_le hb h𝔮 hg hg𝔮
  have hpos : 1 ≤ (hilbertPoly b 𝔮).totalDegree := by
    by_contra h0
    push Not at h0
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.lt_one_iff.mp h0)
    apply hne'
    rw [hilbertPoly_sup_span_singleton_of_isPrime hb h𝔮 hg hg𝔮, hc, shiftPoly_C, sub_self]
  omega

/-- **The associativity formula.** Let `I` be multihomogeneous, and let `P` be the set of
multihomogeneous primes `𝔭 ⊇ I` of maximal dimension: `H_𝔭 ≠ 0` and `deg H_𝔭 = deg H_I`. Then `P`
is finite, the lengths `ℓ_𝔭 = ℓ(K[X]_𝔭 / I_𝔭)` are finite, and in every degree `|α| ≥ deg H_I`,
`[T^α] H_I = ∑_{𝔭 ∈ P} ℓ_𝔭 · [T^α] H_𝔭`. -/
theorem coeff_hilbertPoly_eq_sum_localLength [Finite σ] [Finite ι] (hb : Function.Surjective b)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsWeightedHomogeneous (multiWeight b)) :
    ∃ (P : Finset (Ideal (MvPolynomial σ K))) (ℓ : Ideal (MvPolynomial σ K) → ℕ),
      (∀ 𝔭, 𝔭 ∈ P ↔ 𝔭.IsPrime ∧ 𝔭.IsWeightedHomogeneous (multiWeight b) ∧ I ≤ 𝔭 ∧
        hilbertPoly b 𝔭 ≠ 0 ∧ (hilbertPoly b 𝔭).totalDegree = (hilbertPoly b I).totalDegree) ∧
      (∀ 𝔭 ∈ P, ∀ [𝔭.IsPrime], Ideal.localLength 𝔭 I = ℓ 𝔭) ∧
      ∀ α : ι →₀ ℕ, (hilbertPoly b I).totalDegree ≤ α.degree →
        (hilbertPoly b I).coeff α = ∑ 𝔭 ∈ P, (ℓ 𝔭 : ℚ) * (hilbertPoly b 𝔭).coeff α := by
  classical
  obtain ⟨m, a, 𝔮, h𝔮, hH, hℓ⟩ :=
    exists_primeFiltration hb (isWeightedHomogeneous_top _) hI le_top
  rw [hilbertPoly_top hb, zero_add] at hH
  set n := (hilbertPoly b I).totalDegree
  have hdeg : ∀ k, (hilbertPoly b (𝔮 k)).totalDegree ≤ n := by
    intro k
    by_cases h0 : hilbertPoly b (𝔮 k) = 0
    · simp [h0]
    have := (totalDegree_le_totalDegree_sum (s := univ) (fun k _ α hα ↦ coeff_shiftPoly_nonneg
      (fun α hα ↦ coeff_hilbertPoly_nonneg hb (h𝔮 k).2.1 hα) α hα) (mem_univ k)
      (shiftPoly_ne_zero (a k) h0)).1
    rwa [totalDegree_shiftPoly, ← hH] at this
  have hcoeff : ∀ α : ι →₀ ℕ, n ≤ α.degree →
      (hilbertPoly b I).coeff α = ∑ k, (hilbertPoly b (𝔮 k)).coeff α := by
    intro α hα
    rw [hH, coeff_sum]
    exact sum_congr rfl fun k _ ↦ agreeAbove_shiftPoly _ _ α ((hdeg k).trans hα)
  have hkey : ∀ 𝔭 : Ideal (MvPolynomial σ K), 𝔭.IsWeightedHomogeneous (multiWeight b) →
      hilbertPoly b 𝔭 ≠ 0 → (hilbertPoly b 𝔭).totalDegree = n → ∀ k, 𝔮 k ≤ 𝔭 → 𝔮 k = 𝔭 := by
    intro 𝔭 h𝔭 hne hn k hk
    by_contra hk'
    have := (h𝔮 k).1
    have := totalDegree_hilbertPoly_lt_of_lt hb (h𝔮 k).2.1 h𝔭 (lt_of_le_of_ne hk hk') hne
    have := hdeg k
    omega
  have hlen : ∀ (𝔭 : Ideal (MvPolynomial σ K)) [𝔭.IsPrime],
      𝔭.IsWeightedHomogeneous (multiWeight b) → hilbertPoly b 𝔭 ≠ 0 →
      (hilbertPoly b 𝔭).totalDegree = n → Ideal.localLength 𝔭 I = (#{k | 𝔮 k = 𝔭} : ℕ) := by
    intro 𝔭 _ h𝔭 hne hn
    rw [hℓ 𝔭, Ideal.localLength_top, zero_add, Finset.card_filter, Nat.cast_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    by_cases hk : 𝔮 k = 𝔭
    · subst hk
      simp [Ideal.localLength_self]
    · rw [Ideal.localLength_of_not_le fun h ↦ hk (hkey 𝔭 h𝔭 hne hn k h)]
      simp [hk]
  refine ⟨(univ.image 𝔮).filter fun 𝔭 ↦ hilbertPoly b 𝔭 ≠ 0 ∧
    (hilbertPoly b 𝔭).totalDegree = n, fun 𝔭 ↦ #{k | 𝔮 k = 𝔭}, fun 𝔭 ↦ ?_, fun 𝔭 h𝔭 _ ↦ ?_,
    fun α hα ↦ ?_⟩
  · simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨k, rfl⟩, hne, hn⟩
      exact ⟨(h𝔮 k).1, (h𝔮 k).2.1, (h𝔮 k).2.2, hne, hn⟩
    · rintro ⟨hprime, h𝔭, hI𝔭, hne, hn⟩
      refine ⟨?_, hne, hn⟩
      have hpos := Ideal.localLength_ne_zero hI𝔭
      rw [hℓ 𝔭, Ideal.localLength_top, zero_add] at hpos
      obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
      by_cases hk' : 𝔮 k ≤ 𝔭
      · exact ⟨k, hkey 𝔭 h𝔭 hne hn k hk'⟩
      · exact absurd (Ideal.localLength_of_not_le hk') hk
  · simp only [mem_filter, mem_image, mem_univ, true_and] at h𝔭
    obtain ⟨⟨k, rfl⟩, hne, hn⟩ := h𝔭
    exact hlen _ (h𝔮 k).2.1 hne hn
  · rw [hcoeff α hα, Finset.sum_comp (f := fun 𝔭 ↦ (hilbertPoly b 𝔭).coeff α) (g := 𝔮),
      Finset.sum_filter_of_ne]
    · exact sum_congr rfl fun 𝔭 _ ↦ nsmul_eq_mul _ _
    · intro 𝔭 h𝔭 h0
      obtain ⟨k, -, rfl⟩ := mem_image.mp h𝔭
      refine ⟨fun h ↦ h0 (by simp [h]), ?_⟩
      by_contra hn
      exact h0 (by rw [coeff_eq_zero_of_totalDegree_lt_degree
        ((lt_of_le_of_ne (hdeg k) hn).trans_le hα), mul_zero])

/-- **The associativity formula for degrees.** In every degree `|α| ≥ deg H_I`,
`d_α(I) = ∑_{𝔭 ∈ P} ℓ(K[X]_𝔭 / I_𝔭) · d_α(𝔭)`, the sum over the multihomogeneous primes
`𝔭 ⊇ I` of maximal dimension. -/
theorem multidegree_eq_sum_localLength [Finite σ] [Fintype ι] (hb : Function.Surjective b)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsWeightedHomogeneous (multiWeight b)) :
    ∃ (P : Finset (Ideal (MvPolynomial σ K))) (ℓ : Ideal (MvPolynomial σ K) → ℕ),
      (∀ 𝔭, 𝔭 ∈ P ↔ 𝔭.IsPrime ∧ 𝔭.IsWeightedHomogeneous (multiWeight b) ∧ I ≤ 𝔭 ∧
        hilbertPoly b 𝔭 ≠ 0 ∧ (hilbertPoly b 𝔭).totalDegree = (hilbertPoly b I).totalDegree) ∧
      (∀ 𝔭 ∈ P, ∀ [𝔭.IsPrime], Ideal.localLength 𝔭 I = ℓ 𝔭) ∧
      ∀ α : ι →₀ ℕ, (hilbertPoly b I).totalDegree ≤ α.degree →
        multidegree b I α = ∑ 𝔭 ∈ P, (ℓ 𝔭 : ℚ) * multidegree b 𝔭 α := by
  obtain ⟨P, ℓ, hP, hℓ, h⟩ := coeff_hilbertPoly_eq_sum_localLength hb hI
  refine ⟨P, ℓ, hP, hℓ, fun α hα ↦ ?_⟩
  rw [multidegree, h α hα, Finset.mul_sum]
  refine sum_congr rfl fun 𝔭 _ ↦ ?_
  rw [multidegree]
  ring

end Graded

end MvPolynomial

end
end IntervalSource49

-- Upstream file STForMathlib/RingTheory/MvPolynomial/Bezout.lean
section IntervalSource50
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.


/-!
# Bézout's theorem for multiprojective complete intersections

Cutting a multihomogeneous ideal `J` by a multihomogeneous nonzerodivisor `g` of multidegree `e`
changes the degrees by `d_β(J + (g)) = ∑ i, e i · d_{β + ε_i}(J)`
(`MvPolynomial.multidegree_sup_span_singleton_of_colon_eq`). Iterating along a regular sequence
`g_1, …, g_t` gives
`d_β(J + (g_1, …, g_t)) = ∑_{f : Fin t → ι} ∏ j, e_j (f j) · d_{β + ε_{f 1} + ⋯ + ε_{f t}}(J)`,
the coefficient extraction from `∏ j, (∑ i, e_j i T_i)`.

On the whole space `ℙ^{n_1} × ⋯ × ℙ^{n_q}` the degrees are `d_α = 1` for `α = n` and `0`
otherwise (`MvPolynomial.multidegree_bot`). Combined with the associativity formula this is
**Bézout's theorem with multiplicities**: for a regular sequence in `K[X]`,
`∑_𝔭 ℓ(K[X]_𝔭 / I_𝔭) · d_β(𝔭)` over the multihomogeneous primes of maximal dimension containing
`I = (g_1, …, g_t)` is the number of `f : Fin t → ι` with `β + ∑ j, ε_{f j} = n`, each weighted by
`∏ j, e_j (f j)`. When every `g_j` has positive degree in every block, `dim I = |n| - t`.

The hypothesis of regularity is what makes the lengths exact. Evertse's Lemma 4 (Acta Arith. 73
(1995)) is an inequality for arbitrary systems of equations, counting only the components of the
expected codimension; it needs in addition that the local rings of `K[X]` are Cohen–Macaulay, and
is in `STForMathlib.RingTheory.MvPolynomial.ExcessBezout`.

## Main definitions

* `MvPolynomial.IsRegularSeq b J g`: `g 0, g 1, …` is a sequence of nonzerodivisors modulo `J`,
  `J + (g 0)`, ….
* `MvPolynomial.bottomType b`: the exponent `n = (n_i)` with `n_i + 1` variables in block `i`.

## Main statements

* `MvPolynomial.multidegree_sup_span_range_of_isRegularSeq`: the degrees of a section by a
  regular sequence.
* `MvPolynomial.totalDegree_hilbertPoly_sup_span_range_of_isRegularSeq`: its dimension, exactly
  `dim J - t` when all degrees are positive.
* `MvPolynomial.multidegree_bot`: the degrees of the whole space.
* `MvPolynomial.sum_localLength_mul_multidegree_eq_bezout`: **Bézout's theorem with
  multiplicities** for complete intersections.
-/



open Finset

variable {σ ι K : Type*}

namespace MvPolynomial

variable [Field K] [DecidableEq ι]

/-- `g 0, g 1, …, g (t - 1)` is a regular sequence modulo `J`: each `g j` is nonzero and a
nonzerodivisor modulo `J + (g 0, …, g (j - 1))`. -/
def IsRegularSeq : (t : ℕ) → Ideal (MvPolynomial σ K) → (Fin t → MvPolynomial σ K) → Prop
  | 0, _, _ => True
  | t + 1, J, g => g 0 ≠ 0 ∧ J.colon {g 0} = J ∧ IsRegularSeq t (J ⊔ Ideal.span {g 0}) (Fin.tail g)

theorem sup_span_range_succ {t : ℕ} (J : Ideal (MvPolynomial σ K))
    (g : Fin (t + 1) → MvPolynomial σ K) :
    J ⊔ Ideal.span (Set.range g) = J ⊔ Ideal.span {g 0} ⊔ Ideal.span (Set.range (Fin.tail g)) := by
  conv_lhs => rw [← Fin.cons_self_tail g, Fin.range_cons, Ideal.span_insert, ← sup_assoc]

theorem isWeightedHomogeneous_sup_span_range {b : σ → ι} {t : ℕ}
    {J : Ideal (MvPolynomial σ K)} (hJ : J.IsWeightedHomogeneous (multiWeight b))
    {g : Fin t → MvPolynomial σ K} {e : Fin t → ι → ℕ}
    (hg : ∀ j, IsWeightedHomogeneous (multiWeight b) (g j) (e j)) :
    Ideal.IsWeightedHomogeneous (multiWeight b) (J ⊔ Ideal.span (Set.range g)) :=
  hJ.sup (isWeightedHomogeneous_span fun _ ⟨j, hj⟩ ↦ ⟨e j, hj ▸ hg j⟩)

section Degrees

variable [Finite σ] [Finite ι] {b : σ → ι}

/-- **Sections by a regular sequence lower the dimension by at least the length.** -/
theorem totalDegree_hilbertPoly_sup_span_range_le (hb : Function.Surjective b) :
    ∀ (t : ℕ) (J : Ideal (MvPolynomial σ K)) (g : Fin t → MvPolynomial σ K)
      (e : Fin t → ι → ℕ), J.IsWeightedHomogeneous (multiWeight b) →
      (∀ j, IsWeightedHomogeneous (multiWeight b) (g j) (e j)) → IsRegularSeq t J g →
      (hilbertPoly b (J ⊔ Ideal.span (Set.range g))).totalDegree ≤
        (hilbertPoly b J).totalDegree - t
  | 0, J, g, _, _, _, _ => by simp [Set.range_eq_empty]
  | t + 1, J, g, e, hJ, hg, ⟨hg0, hcol, hreg⟩ => by
    have hJ' : Ideal.IsWeightedHomogeneous (multiWeight b) (J ⊔ Ideal.span {g 0}) :=
      hJ.sup (isWeightedHomogeneous_span fun x hx ↦ ⟨e 0, (Set.mem_singleton_iff.mp hx) ▸ hg 0⟩)
    have h1 := totalDegree_hilbertPoly_sup_span_singleton_le_of_colon_eq hb hJ (hg 0) hg0 hcol
    have h2 := totalDegree_hilbertPoly_sup_span_range_le hb t _ (Fin.tail g) (Fin.tail e) hJ'
      (fun j ↦ hg j.succ) hreg
    rw [sup_span_range_succ]
    omega

/-- **Sections by a regular sequence of positive degrees lower the dimension by exactly the
length.** -/
theorem totalDegree_hilbertPoly_sup_span_range_of_isRegularSeq (hb : Function.Surjective b) :
    ∀ (t : ℕ) (J : Ideal (MvPolynomial σ K)) (g : Fin t → MvPolynomial σ K)
      (e : Fin t → ι → ℕ), J.IsWeightedHomogeneous (multiWeight b) →
      (∀ j, IsWeightedHomogeneous (multiWeight b) (g j) (e j)) → IsRegularSeq t J g →
      (∀ j i, 0 < e j i) → t ≤ (hilbertPoly b J).totalDegree →
      (hilbertPoly b (J ⊔ Ideal.span (Set.range g))).totalDegree =
        (hilbertPoly b J).totalDegree - t
  | 0, J, g, _, _, _, _, _, _ => by simp [Set.range_eq_empty]
  | t + 1, J, g, e, hJ, hg, ⟨hg0, hcol, hreg⟩, he, ht => by
    have hJ' : Ideal.IsWeightedHomogeneous (multiWeight b) (J ⊔ Ideal.span {g 0}) :=
      hJ.sup (isWeightedHomogeneous_span fun x hx ↦ ⟨e 0, (Set.mem_singleton_iff.mp hx) ▸ hg 0⟩)
    have h1 := totalDegree_hilbertPoly_sup_span_singleton_of_colon_eq hb hJ (hg 0) hg0 hcol
      (he 0) (by omega)
    have h2 := totalDegree_hilbertPoly_sup_span_range_of_isRegularSeq hb t _ (Fin.tail g)
      (Fin.tail e) hJ' (fun j ↦ hg j.succ) hreg (fun j ↦ he j.succ) (by omega)
    rw [sup_span_range_succ, h2, h1]
    omega

/-- **The degrees of a section by a regular sequence.** For a regular sequence `g_j` of
multidegrees `e_j` modulo `J`, in every degree `|β| ≥ dim J - t`,
`d_β(J + (g_1, …, g_t)) = ∑_{f : Fin t → ι} ∏ j, e_j (f j) · d_{β + ∑ j, ε_{f j}}(J)`. -/
theorem multidegree_sup_span_range_of_isRegularSeq [Fintype ι] (hb : Function.Surjective b) :
    ∀ (t : ℕ) (J : Ideal (MvPolynomial σ K)) (g : Fin t → MvPolynomial σ K)
      (e : Fin t → ι → ℕ), J.IsWeightedHomogeneous (multiWeight b) →
      (∀ j, IsWeightedHomogeneous (multiWeight b) (g j) (e j)) → IsRegularSeq t J g →
      ∀ β : ι →₀ ℕ, (hilbertPoly b J).totalDegree - t ≤ β.degree →
      multidegree b (J ⊔ Ideal.span (Set.range g)) β =
        ∑ f : Fin t → ι, (∏ j, (e j (f j) : ℚ)) *
          multidegree b J (β + ∑ j, Finsupp.single (f j) 1)
  | 0, J, g, _, _, _, _, β, _ => by simp [Set.range_eq_empty]
  | t + 1, J, g, e, hJ, hg, ⟨hg0, hcol, hreg⟩, β, hβ => by
    have hJ' : Ideal.IsWeightedHomogeneous (multiWeight b) (J ⊔ Ideal.span {g 0}) :=
      hJ.sup (isWeightedHomogeneous_span fun x hx ↦ ⟨e 0, (Set.mem_singleton_iff.mp hx) ▸ hg 0⟩)
    have h1 := totalDegree_hilbertPoly_sup_span_singleton_le_of_colon_eq hb hJ (hg 0) hg0 hcol
    rw [sup_span_range_succ, multidegree_sup_span_range_of_isRegularSeq hb t _ (Fin.tail g)
      (Fin.tail e) hJ' (fun j ↦ hg j.succ) hreg β (by omega)]
    have hstep : ∀ f : Fin t → ι, multidegree b (J ⊔ Ideal.span {g 0})
        (β + ∑ j, Finsupp.single (f j) 1) = ∑ i, (e 0 i : ℚ) *
          multidegree b J (β + ∑ j, Finsupp.single (f j) 1 + Finsupp.single i 1) := by
      intro f
      refine multidegree_sup_span_singleton_of_colon_eq hb hJ (hg 0) hg0 hcol ?_
      rw [map_add, map_sum]
      simp only [Finsupp.degree_single, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one]
      omega
    simp_rw [hstep, Finset.mul_sum]
    rw [Finset.sum_comm, ← (Fin.consEquiv fun _ : Fin (t + 1) ↦ ι).sum_comp,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun f _ ↦ ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, Fin.tail]
    rw [add_assoc β, add_comm (Finsupp.single i 1)]
    ring

/-- The exponent `n` of the whole space `ℙ^{n_1} × ⋯ × ℙ^{n_q}`: `n_i + 1` is the number of
variables of block `i`. -/
noncomputable def bottomType (b : σ → ι) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ Nat.card {s // b s = i} - 1

omit [Finite σ] in
theorem bottomType_eq_coneType [Fintype σ] [Fintype ι] (b : σ → ι) :
    bottomType b = coneType b univ := by
  classical
  ext i
  simp [bottomType, coneType, Nat.card_eq_fintype_card, Fintype.card_subtype]

omit [Finite σ] [Finite ι] in
theorem blockCountPoly_eq_conePoly [Fintype σ] [Fintype ι] (b : σ → ι) :
    blockCountPoly b = conePoly b univ 0 := by
  simp [blockCountPoly, conePoly, shiftPoly, aeval_X_left_apply]

/-- **The degrees of the whole space**: `d_α = 1` for `α = n` and `0` otherwise, in every degree
`|α| ≥ |n|`. -/
theorem multidegree_bot [Fintype ι] (hb : Function.Surjective b) {α : ι →₀ ℕ}
    (hα : (bottomType b).degree ≤ α.degree) :
    multidegree (K := K) b ⊥ α = if α = bottomType b then 1 else 0 := by
  classical
  have := Fintype.ofFinite σ
  rw [bottomType_eq_coneType] at hα ⊢
  rw [multidegree, hilbertPoly_bot hb, blockCountPoly_eq_conePoly,
    (agreeAbove_conePoly b univ 0).1 α hα, coeff_monomial]
  by_cases hαn : α = coneType b univ
  · subst hαn
    simp only [↓reduceIte]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦
      mul_inv_cancel₀ ((Nat.cast_ne_zero (R := ℚ)).mpr (Nat.factorial_ne_zero _))
  · simp [Ne.symm hαn, hαn]

/-- The whole space has dimension `|n|`. -/
theorem totalDegree_hilbertPoly_bot (hb : Function.Surjective b) :
    (hilbertPoly (K := K) b ⊥).totalDegree = (bottomType b).degree := by
  classical
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ι
  have h := agreeAbove_conePoly b univ 0
  rw [bottomType_eq_coneType, hilbertPoly_bot hb, blockCountPoly_eq_conePoly]
  refine le_antisymm h.2 ?_
  have hc := h.1 (coneType b univ) le_rfl
  simp only [coeff_monomial, ↓reduceIte] at hc
  have hne : (conePoly b univ 0).coeff (coneType b univ) ≠ 0 := by
    rw [hc]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
      inv_ne_zero ((Nat.cast_ne_zero (R := ℚ)).mpr (Nat.factorial_ne_zero _))
  rw [Finsupp.degree_apply]
  exact le_totalDegree (mem_support_iff.mpr hne)

/-- **Bézout's theorem with multiplicities** for multiprojective complete intersections. Let
`g_1, …, g_t` be a regular sequence in `K[X]` of multidegrees `e_j`, `I = (g_1, …, g_t)`, and `P`
the multihomogeneous primes `𝔭 ⊇ I` of maximal dimension. For every `β` with `|β| = |n| - t`,
`∑_{𝔭 ∈ P} ℓ(K[X]_𝔭 / I_𝔭) · d_β(𝔭) = ∑_{f : β + ∑ j, ε_{f j} = n} ∏ j, e_j (f j)`. -/
theorem sum_localLength_mul_multidegree_eq_bezout [Fintype ι] (hb : Function.Surjective b)
    {t : ℕ} {g : Fin t → MvPolynomial σ K} {e : Fin t → ι → ℕ}
    (hg : ∀ j, IsWeightedHomogeneous (multiWeight b) (g j) (e j)) (hreg : IsRegularSeq t ⊥ g) :
    ∃ (P : Finset (Ideal (MvPolynomial σ K))) (ℓ : Ideal (MvPolynomial σ K) → ℕ),
      (∀ 𝔭, 𝔭 ∈ P ↔ 𝔭.IsPrime ∧ 𝔭.IsWeightedHomogeneous (multiWeight b) ∧
        Ideal.span (Set.range g) ≤ 𝔭 ∧ hilbertPoly b 𝔭 ≠ 0 ∧ (hilbertPoly b 𝔭).totalDegree =
          (hilbertPoly b (Ideal.span (Set.range g))).totalDegree) ∧
      (∀ 𝔭 ∈ P, ∀ [𝔭.IsPrime], Ideal.localLength 𝔭 (Ideal.span (Set.range g)) = ℓ 𝔭) ∧
      ∀ β : ι →₀ ℕ, β.degree = (bottomType b).degree - t →
        ∑ 𝔭 ∈ P, (ℓ 𝔭 : ℚ) * multidegree b 𝔭 β =
          ∑ f : Fin t → ι with β + ∑ j, Finsupp.single (f j) 1 = bottomType b,
            ∏ j, (e j (f j) : ℚ) := by
  classical
  have hI := isWeightedHomogeneous_sup_span_range (isWeightedHomogeneous_bot (R := K) _) hg
  rw [bot_sup_eq] at hI
  obtain ⟨P, ℓ, hP, hℓ, h⟩ := multidegree_eq_sum_localLength hb hI
  refine ⟨P, ℓ, hP, hℓ, fun β hβ ↦ ?_⟩
  have hdim := totalDegree_hilbertPoly_sup_span_range_le hb t ⊥ g e
    (isWeightedHomogeneous_bot _) hg hreg
  rw [bot_sup_eq, totalDegree_hilbertPoly_bot hb] at hdim
  rw [← h β (by omega)]
  have := multidegree_sup_span_range_of_isRegularSeq hb t ⊥ g e
    (isWeightedHomogeneous_bot _) hg hreg β (by rw [totalDegree_hilbertPoly_bot hb]; omega)
  rw [bot_sup_eq] at this
  rw [this, Finset.sum_filter]
  refine sum_congr rfl fun f _ ↦ ?_
  have hdeg : (bottomType b).degree ≤ (β + ∑ j, Finsupp.single (f j) 1).degree := by
    rw [map_add, map_sum]
    simp only [Finsupp.degree_single, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
    omega
  rw [multidegree_bot hb hdeg]
  split_ifs <;> simp

end Degrees

end MvPolynomial

end
end IntervalSource50

-- Upstream file STForMathlib/RingTheory/RegularLocalRing/RegularSequence.lean
section IntervalSource51
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.




/-!
# Regular sequences in regular local rings

A regular local ring `R` of dimension `d` is a domain, and its maximal ideal contains an
`R`-regular sequence of length `d` (a regular system of parameters); so `R` is Cohen–Macaulay.
On a finite module over a Noetherian local ring, a regular element of the maximal ideal lowers the
length of the regular sequences in the maximal ideal by at most one (by the Rees theorem).

## Main statements

* `IsLocalRing.exists_isRegular_quotSMulTop`: if `M` has a regular sequence of length `n + 1` in
  the maximal ideal and `x` in the maximal ideal is `M`-regular, then `M / x M` has one of
  length `n`.
* `IsRegularLocalRing.quotient`: `R / (x)` is regular local, of dimension one less, for `x` in
  the maximal ideal but not in its square.
* `IsRegularLocalRing.isDomain`: a regular local ring is a domain.
* `IsRegularLocalRing.exists_isRegular`: the maximal ideal contains an `R`-regular sequence of
  length `dim R`.

## References

* H. Matsumura, *Commutative ring theory*, Thms. 14.3 and 17.4.
-/



open IsLocalRing RingTheory.Sequence CategoryTheory Abelian Pointwise

universe u v

/-- `(R / I) / x (R / I) = R / (I + (x))`, as `R`-modules. -/
noncomputable def Ideal.quotSMulTopQuotientEquiv {R : Type u} [CommRing R] (I : Ideal R) (x : R) :
    QuotSMulTop x (R ⧸ I) ≃ₗ[R] R ⧸ (I ⊔ Ideal.span {x}) :=
  (Submodule.quotEquivOfEq _ _ (by
    rw [show (Ideal.span {x} : Submodule R R) = x • ⊤ by
        rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top],
      Submodule.map_pointwise_smul, Submodule.map_top, Submodule.range_mkQ])).trans
    (Submodule.quotientQuotientEquivQuotientSup (I : Submodule R R) (Ideal.span {x}))

namespace Ideal

variable {R : Type u} [CommRing R]

/-- The dimension of `R / Q` is the coheight of `Q` in the prime spectrum. -/
theorem ringKrullDim_quotient_eq_coheight (Q : Ideal R) [Q.IsPrime] :
    ringKrullDim (R ⧸ Q) = Order.coheight (⟨Q, ‹_›⟩ : PrimeSpectrum R) := by
  rw [ringKrullDim_quotient, Order.coheight_eq_krullDim_Ici]
  congr 2

/-- `ht Q + dim R / Q ≤ dim R` for a prime `Q`. -/
theorem height_add_ringKrullDim_quotient_le (Q : Ideal R) [Q.IsPrime] :
    (Q.height : WithBot ℕ∞) + ringKrullDim (R ⧸ Q) ≤ ringKrullDim R := by
  set p : PrimeSpectrum R := ⟨Q, ‹_›⟩
  have hp : Q.height = Order.height p := PrimeSpectrum.height_eq_orderHeight p
  have : Nonempty (PrimeSpectrum R) := ⟨p⟩
  rw [ringKrullDim_quotient_eq_coheight, hp, ← WithBot.coe_add, ringKrullDim,
    Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
  exact WithBot.coe_le_coe.mpr (le_iSup (fun a ↦ Order.height a + Order.coheight a) p)

/-- The dimension of `R / Q` drops along a strict inclusion of primes. -/
theorem ringKrullDim_quotient_add_one_le_of_lt {Q Q' : Ideal R} [Q.IsPrime] [Q'.IsPrime]
    (h : Q < Q') : ringKrullDim (R ⧸ Q') + 1 ≤ ringKrullDim (R ⧸ Q) := by
  rw [ringKrullDim_quotient_eq_coheight, ringKrullDim_quotient_eq_coheight]
  exact_mod_cast Order.coheight_add_one_le (α := PrimeSpectrum R) (a := ⟨Q', ‹_›⟩) (b := ⟨Q, ‹_›⟩) h

end Ideal

namespace IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- Nakayama: the maximal ideal does not fill a nonzero finite module. -/
theorem maximalIdeal_smul_top_lt_top {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Nontrivial M] : maximalIdeal R • (⊤ : Submodule R M) < ⊤ :=
  lt_top_iff_ne_top.mpr (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
    (le_of_eq_of_le (jacobson_eq_maximalIdeal _ bot_ne_top).symm
      (Ideal.jacobson_mono bot_le))).symm

/-- **The depth drops by at most one.** If `M` has a regular sequence of length `n + 1` in the
maximal ideal and `x` in the maximal ideal is `M`-regular, then `M / x M` has a regular sequence
of length `n` in the maximal ideal. By the Rees theorem, from the long exact `Ext` sequence of
`0 → M → M → M / x M → 0`. -/
theorem exists_isRegular_quotSMulTop [IsNoetherianRing R] [Small.{v} R] (M : ModuleCat.{v} R)
    [Module.Finite R M] {n : ℕ} {rs : List R} (hlen : rs.length = n + 1)
    (hmem : ∀ r ∈ rs, r ∈ maximalIdeal R) (hrs : IsRegular M rs) {x : R}
    (hx : x ∈ maximalIdeal R) (hreg : IsSMulRegular M x) :
    ∃ rs' : List R, rs'.length = n ∧ (∀ r ∈ rs', r ∈ maximalIdeal R) ∧
      IsRegular (QuotSMulTop x M) rs' := by
  have : Nontrivial M := hrs.nontrivial
  have h1 := ((ModuleCat.exists_isRegular_tfae (maximalIdeal R) (n + 1) M
    maximalIdeal_smul_top_lt_top).out 2 4).mpr (by exact ⟨rs, hlen, hmem, hrs⟩)
  have : Nontrivial (QuotSMulTop x M) := by
    rw [Submodule.Quotient.nontrivial_iff, ← lt_top_iff_ne_top]
    exact lt_of_le_of_lt (Submodule.smul_mono_left (Ideal.span_singleton_le_iff_mem _ |>.mpr hx)
      |>.trans_eq' (Submodule.ideal_span_singleton_smul x ⊤)) maximalIdeal_smul_top_lt_top
  refine ((ModuleCat.exists_isRegular_tfae (maximalIdeal R) n (ModuleCat.of R (QuotSMulTop x M))
    maximalIdeal_smul_top_lt_top).out 2 4).mp fun i hi ↦ ?_
  have zero1 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h1 i (by omega))
  have zero2 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h1 (i + 1) (by omega))
  exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
    ((Ext.covariant_sequence_exact₃' _ hreg.smulShortComplex_shortExact) i (i + 1) rfl)
    (zero1.eq_zero_of_src _) (zero2.eq_zero_of_tgt _)

/-- The ring-quotient form of `exists_isRegular_quotSMulTop`: if `R / I` has a regular sequence
of length `n + 1` in the maximal ideal and `x` in the maximal ideal is `R / I`-regular, then
`R / (I + (x))` has one of length `n`. -/
theorem exists_isRegular_quotient_sup [IsNoetherianRing R] (I : Ideal R) {n : ℕ} {rs : List R}
    (hlen : rs.length = n + 1) (hmem : ∀ r ∈ rs, r ∈ maximalIdeal R) (hrs : IsRegular (R ⧸ I) rs)
    {x : R} (hx : x ∈ maximalIdeal R) (hreg : IsSMulRegular (R ⧸ I) x) :
    ∃ rs' : List R, rs'.length = n ∧ (∀ r ∈ rs', r ∈ maximalIdeal R) ∧
      IsRegular (R ⧸ (I ⊔ Ideal.span {x})) rs' := by
  obtain ⟨rs', hlen', hmem', hrs'⟩ :=
    exists_isRegular_quotSMulTop (ModuleCat.of R (R ⧸ I)) hlen hmem hrs hx hreg
  exact ⟨rs', hlen', hmem', (Ideal.quotSMulTopQuotientEquiv I x).isRegular_congr rs' |>.mp hrs'⟩

/-- **Associated primes and depth** (Matsumura, Thm. 17.2): if `M` has a regular sequence of
length `r` in the maximal ideal, then `dim R / Q ≥ r` for every associated prime `Q` of `M`. -/
theorem length_le_ringKrullDim_quotient_of_mem_associatedPrimes [IsNoetherianRing R]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M] {rs : List R}
    (hmem : ∀ r ∈ rs, r ∈ maximalIdeal R) (hrs : IsRegular M rs) {Q : Ideal R}
    (hQ : Q ∈ associatedPrimes R M) : (rs.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ Q) := by
  induction rs generalizing M Q with
  | nil =>
    have := hQ.isPrime
    exact_mod_cast ringKrullDim_nonneg_of_nontrivial
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := (isRegular_cons_iff M y ys).mp hrs
    have hym : y ∈ maximalIdeal R := hmem y List.mem_cons_self
    obtain ⟨hQp, x, hx⟩ := (isAssociatedPrime_iff).mp hQ
    have := hQp
    set N := Submodule.torsionBySet R M Q
    have hxN : x ∈ N := by
      refine (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨q, hq⟩ ↦ ?_
      rw [hx] at hq
      simpa using Submodule.mem_colon_singleton.mp hq
    have hx0 : x ≠ 0 := by
      rintro rfl
      apply hQp.ne_top
      rw [hx, eq_top_iff]
      intro r _
      simp [Submodule.mem_colon_singleton]
    -- Some element of `N` is not in `y M`, by Nakayama.
    obtain ⟨v, hvN, hvy⟩ : ∃ v ∈ N, v ∉ y • (⊤ : Submodule R M) := by
      by_contra! H
      have hNy : N ≤ maximalIdeal R • N := by
        intro v hv
        obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (H v hv)
        have hw : w ∈ N := by
          refine (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨q, hq⟩ ↦ hy ?_
          have := (Submodule.mem_torsionBySet_iff _ _).mp hv ⟨q, hq⟩
          simp only at this ⊢
          rw [smul_comm, this, smul_zero]
        exact Submodule.smul_mem_smul hym hw
      have := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) N
        (IsNoetherian.noetherian N) hNy (maximalIdeal_le_jacobson _)
      exact hx0 ((Submodule.mem_bot R).mp (this ▸ hxN))
    set v' : QuotSMulTop y M := Submodule.Quotient.mk v
    have hv' : v' ≠ 0 := by
      rwa [Ne, Submodule.Quotient.mk_eq_zero]
    obtain ⟨Q', hQ', hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R v' hv'
    have := hQ'.isPrime
    have hQQ' : Q < Q' := by
      refine lt_of_le_of_ne (fun q hq ↦ hle ?_) fun h ↦ ?_
      · rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
          (Submodule.mem_torsionBySet_iff _ _).mp hvN ⟨q, hq⟩, Submodule.Quotient.mk_zero]
      · have hyQ : y ∈ Q := h ▸ hle (by
          rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
            Submodule.Quotient.mk_eq_zero]
          exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
        have := (Submodule.mem_torsionBySet_iff _ _).mp hxN ⟨y, hyQ⟩
        exact hx0 (hy (by simpa using this))
    have h1 := ih (fun r hr ↦ hmem r (List.mem_cons_of_mem _ hr)) hys hQ'
    have h2 := Ideal.ringKrullDim_quotient_add_one_le_of_lt hQQ'
    calc ((y :: ys).length : WithBot ℕ∞) = (ys.length : WithBot ℕ∞) + 1 := by simp
      _ ≤ ringKrullDim (R ⧸ Q') + 1 := by gcongr
      _ ≤ ringKrullDim (R ⧸ Q) := h2

/-- **Unmixedness from depth** (Matsumura, Thm. 17.4): if `dim R = t`, `ht I = k` and `R / I` has
a regular sequence of length `t - k` in the maximal ideal, then every associated prime of `R / I`
has height `k`. -/
theorem height_eq_of_mem_associatedPrimes [IsNoetherianRing R] {I : Ideal R} {k t : ℕ}
    (hdim : ringKrullDim R = t) (hI : I.height = k) {rs : List R} (hlen : rs.length + k = t)
    (hmem : ∀ r ∈ rs, r ∈ maximalIdeal R) (hrs : IsRegular (R ⧸ I) rs) {Q : Ideal R}
    (hQ : Q ∈ associatedPrimes R (R ⧸ I)) : Q.height = k := by
  have := hQ.isPrime
  have hIQ : I ≤ Q := by
    simpa [Submodule.annihilator_top, Ideal.annihilator_quotient] using hQ.annihilator_le
  have h1 : (k : ℕ∞) ≤ Q.height := hI ▸ Ideal.height_mono hIQ
  have h2 := length_le_ringKrullDim_quotient_of_mem_associatedPrimes hmem hrs hQ
  have h3 := Ideal.height_add_ringKrullDim_quotient_le Q
  rw [hdim] at h3
  have h4 : (Q.height : WithBot ℕ∞) + rs.length ≤ t :=
    (by gcongr : (Q.height : WithBot ℕ∞) + rs.length ≤ Q.height + ringKrullDim (R ⧸ Q)).trans h3
  refine le_antisymm ?_ h1
  have hfin : Q.height ≠ ⊤ := by
    rintro h
    rw [h] at h4
    norm_cast at h4
  obtain ⟨q, hq⟩ := ENat.ne_top_iff_exists.mp hfin
  rw [← hq] at h4 ⊢
  norm_cast at h4 ⊢
  omega

/-- An element of the maximal ideal outside its square is part of a minimal system of
generators: the maximal ideal is generated by `x` and fewer than `spanFinrank 𝔪` other
elements. -/
theorem exists_span_insert_eq_maximalIdeal [IsNoetherianRing R] {x : R}
    (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    ∃ s : Set R, s.Finite ∧ s.ncard + 1 ≤ (maximalIdeal R).spanFinrank ∧
      Ideal.span (insert x s) = maximalIdeal R := by
  set V := CotangentSpace R
  set v : V := (maximalIdeal R).toCotangent ⟨x, hx⟩
  have hv : v ≠ 0 := by
    rw [Ne, Ideal.toCotangent_eq_zero]; exact hx2
  set U := Submodule.span (ResidueField R) {v}
  set W := V ⧸ U
  have hW : Module.finrank (ResidueField R) W + 1 = Module.finrank (ResidueField R) V := by
    rw [← Submodule.finrank_quotient_add_finrank U, finrank_span_singleton hv]
  set b := Module.finBasis (ResidueField R) W
  have hmk : ∀ w : W, ∃ y : maximalIdeal R, U.mkQ ((maximalIdeal R).toCotangent y) = w :=
    fun w ↦ by
      obtain ⟨u, rfl⟩ := U.mkQ_surjective w
      obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ u
      exact ⟨y, rfl⟩
  choose y hy using hmk
  set t : Set (maximalIdeal R) := insert ⟨x, hx⟩ (Set.range (y ∘ b))
  have ht : Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent '' t) = ⊤ := by
    set S := Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent '' t)
    have hvS : U ≤ S :=
      Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨_, Set.mem_insert _ _, rfl⟩)
    have hmap : S.map U.mkQ = ⊤ := by
      rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨_, Submodule.subset_span ⟨_, Set.mem_insert_of_mem _ ⟨i, rfl⟩, rfl⟩, hy (b i)⟩
    have := Submodule.comap_map_mkQ U S
    rw [hmap, Submodule.comap_top, sup_eq_right.mpr hvS] at this
    exact this.symm
  have hspan := (CotangentSpace.span_image_eq_top_iff).mp ht
  refine ⟨Set.range (fun i ↦ (y (b i) : R)), Set.finite_range _, ?_, ?_⟩
  · rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, ← hW]
    gcongr
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])
  · have := congrArg (Submodule.map (maximalIdeal R).subtype) hspan
    rw [Submodule.map_top, Submodule.range_subtype, ← Submodule.span_image] at this
    refine Eq.trans ?_ this
    simp only [t, Set.image_insert_eq, Submodule.coe_subtype]
    congr 2
    ext; simp

end IsLocalRing

namespace IsRegularLocalRing

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]

/-- The quotient by an element of the maximal ideal outside its square is local. -/
theorem isLocalRing_quotient {x : R} (hx : x ∈ maximalIdeal R) :
    IsLocalRing (R ⧸ Ideal.span {x}) :=
  have : Nontrivial (R ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr hx))
  IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective

/-- **Cutting a regular local ring by a minimal generator** (Matsumura, Thm. 14.2): for `x` in
the maximal ideal but not in its square, `R / (x)` is regular local, its maximal ideal needs one
generator less, and its dimension is one less. -/
theorem quotient {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    letI := isLocalRing_quotient hx
    IsRegularLocalRing (R ⧸ Ideal.span {x}) ∧
      (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 = (maximalIdeal R).spanFinrank ∧
      ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R := by
  have := isLocalRing_quotient hx
  set f := Ideal.Quotient.mk (Ideal.span {x})
  obtain ⟨s, hs, hcard, hspan⟩ := exists_span_insert_eq_maximalIdeal hx hx2
  have hm : maximalIdeal (R ⧸ Ideal.span {x}) = Ideal.span (f '' s) := by
    rw [← map_maximalIdeal_of_surjective f Ideal.Quotient.mk_surjective, ← hspan, Ideal.map_span,
      Set.image_insert_eq, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x),
      Ideal.span_insert_zero]
  have h1 : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank ≤ s.ncard := by
    rw [hm]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (hs.image _)).trans
      (Set.ncard_image_le hs)
  have h2 : ringKrullDim R ≤ ringKrullDim (R ⧸ Ideal.span {x}) + 1 := by
    refine (ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank (Ideal.span {x}) ?_).trans ?_
    · exact ringJacobson_eq_maximalIdeal R ▸ (Ideal.span_singleton_le_iff_mem _).mpr hx
    · gcongr
      exact_mod_cast (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton x)).trans
        (by simp)
  have h3 := ringKrullDim_le_spanFinrank_maximalIdeal (R ⧸ Ideal.span {x})
  have h4 := (isRegularLocalRing_iff R).mp ‹_›
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ringKrullDim (R ⧸ Ideal.span {x}) = k := by
    have h0 := ringKrullDim_nonneg_of_nontrivial (R := R ⧸ Ideal.span {x})
    generalize ringKrullDim (R ⧸ Ideal.span {x}) = d at h0 h3
    induction d using WithBot.recBotCoe with
    | bot => simp at h0
    | coe d => induction d using ENat.recTopCoe with
      | top => exact absurd h3 (by exact_mod_cast (ENat.natCast_lt_top _).not_ge)
      | coe k => exact ⟨k, rfl⟩
  rw [hk] at h2 h3 ⊢
  rw [← h4] at h2 ⊢
  norm_cast at h2 h3 ⊢
  refine ⟨(isRegularLocalRing_iff _).mpr ?_, by omega, by omega⟩
  rw [hk]
  norm_cast
  omega

/-- In a regular local ring of positive dimension there is an element of the maximal ideal
outside its square and outside every minimal prime (prime avoidance). -/
theorem exists_mem_maximalIdeal_notMem {n : ℕ} (hn : (maximalIdeal R).spanFinrank = n + 1) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ ∀ P ∈ minimalPrimes R, x ∉ P := by
  classical
  have h4 := (isRegularLocalRing_iff R).mp ‹_›
  have hdim : ringKrullDim R ≠ 0 := by
    rw [← h4, hn]; exact_mod_cast Nat.succ_ne_zero n
  have hsq := maximalIdeal_sq_lt_of_ringKrullDim_ne_zero hdim
  have hP : ∀ P ∈ minimalPrimes R, ¬ maximalIdeal R ≤ P := by
    intro P hP hle
    have := hP.1.1
    have hPm : P = maximalIdeal R := le_antisymm (le_maximalIdeal this.ne_top) hle
    have h0 := Ideal.height_eq_zero_iff.mpr hP
    rw [hPm] at h0
    apply hdim
    rw [← maximalIdeal_height_eq_ringKrullDim, h0]
    rfl
  have hfin := minimalPrimes.finite_of_isNoetherianRing R
  set f : Option (Ideal R) → Ideal R := fun o ↦ o.elim (maximalIdeal R ^ 2) id
  set s : Finset (Option (Ideal R)) := insert none (hfin.toFinset.image some)
  have hprime : ∀ i ∈ s, i ≠ none → i ≠ none → (f i).IsPrime := by
    intro i hi hne _
    obtain ⟨P, hP, rfl⟩ : ∃ P ∈ hfin.toFinset, some P = i := by
      simpa [s, hne] using hi
    exact (hfin.mem_toFinset.mp hP).1.1
  by_contra! H
  have hsub : (maximalIdeal R : Set R) ⊆ ⋃ i ∈ (s : Set (Option (Ideal R))), (f i : Set R) := by
    intro x hx
    by_cases hx2 : x ∈ maximalIdeal R ^ 2
    · exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)) hx2
    · obtain ⟨P, hP, hxP⟩ := H x hx hx2
      exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hP)))) hxP
  obtain ⟨i, hi, hle⟩ := (Ideal.subset_union_prime none none hprime).mp hsub
  cases i with
  | none => exact hsq.not_ge hle
  | some P =>
    have hPs : P ∈ hfin.toFinset := by simpa [s] using hi
    exact hP P (hfin.mem_toFinset.mp hPs) hle

/-- **A regular local ring is a domain** (Matsumura, Thm. 14.3). By induction on the dimension:
for `x` in the maximal ideal, outside its square and outside the minimal primes, `R / (x)` is a
domain, so a minimal prime `P ⊆ (x)` satisfies `P = x P`, and `P = 0` by Nakayama. -/
theorem isDomain : IsDomain R := by
  suffices ∀ n : ℕ, ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R],
      (maximalIdeal R).spanFinrank = n → IsDomain R from this _ R rfl
  intro n
  induction n with
  | zero =>
    intro R _ _ hn
    exact (isField_iff_maximalIdeal_eq.mpr ((Submodule.spanFinrank_eq_zero_iff_eq_bot
      (maximalIdeal R).fg_of_isNoetherianRing).mp hn)).isDomain
  | succ n ih =>
    intro R _ _ hn
    obtain ⟨x, hx, hx2, hxP⟩ := exists_mem_maximalIdeal_notMem hn
    have := isLocalRing_quotient hx
    obtain ⟨hreg, hrank, -⟩ := quotient hx hx2
    have : (Ideal.span {x}).IsPrime :=
      (Ideal.Quotient.isDomain_iff_prime _).mp (ih _ (by omega))
    obtain ⟨P, hP, hPx⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ Ideal.span {x})
    have := hP.1.1
    have hPbot : P = ⊥ := by
      refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) P
        (IsNoetherian.noetherian P) (fun y hy ↦ ?_) (maximalIdeal_le_jacobson _)
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp (hPx hy)
      have ha : a ∈ P := (this.mem_or_mem hy).resolve_right (hxP P hP)
      rw [mul_comm]
      exact Submodule.smul_mem_smul hx ha
    have : (⊥ : Ideal R).IsPrime := hPbot ▸ this
    exact IsDomain.of_bot_isPrime R

/-- **A regular system of parameters is a regular sequence** (Matsumura, Thm. 14.3, 17.8): the
maximal ideal of a regular local ring `R` contains an `R`-regular sequence of length
`spanFinrank 𝔪 = dim R`. -/
theorem exists_isRegular : ∃ rs : List R, rs.length = (maximalIdeal R).spanFinrank ∧
    (∀ r ∈ rs, r ∈ maximalIdeal R) ∧ IsRegular R rs := by
  suffices ∀ n : ℕ, ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R],
      (maximalIdeal R).spanFinrank = n → ∃ rs : List R, rs.length = n ∧
        (∀ r ∈ rs, r ∈ maximalIdeal R) ∧ IsRegular R rs from this _ R rfl
  intro n
  induction n with
  | zero => exact fun R _ _ _ ↦ ⟨[], rfl, by simp, IsRegular.nil R R⟩
  | succ n ih =>
    intro R _ _ hn
    obtain ⟨x, hx, hx2, -⟩ := exists_mem_maximalIdeal_notMem hn
    have := isLocalRing_quotient hx
    obtain ⟨hreg, hrank, -⟩ := quotient hx hx2
    obtain ⟨rs', hlen, hmem, hrs'⟩ := ih (R ⧸ Ideal.span {x}) (by omega)
    have := isDomain (R := R)
    have hx0 : x ≠ 0 := by
      rintro rfl; exact hx2 (zero_mem _)
    set g := Function.surjInv (Ideal.Quotient.mk_surjective (I := Ideal.span {x}))
    have hg : ∀ r, Ideal.Quotient.mk (Ideal.span {x}) (g r) = r :=
      Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := Ideal.span {x}))
    have hspan : (Ideal.span {x} : Submodule R R) = x • (⊤ : Submodule R R) := by
      rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
    set e : (R ⧸ Ideal.span {x}) ≃+ QuotSMulTop x R :=
      (Submodule.quotEquivOfEq _ _ hspan).toAddEquiv
    refine ⟨x :: rs'.map g, by simp [hlen], ?_, IsRegular.cons (IsSMulRegular.of_ne_zero hx0) ?_⟩
    · simp only [List.mem_cons, List.mem_map, forall_eq_or_imp]
      refine ⟨hx, ?_⟩
      rintro _ ⟨r, hr, rfl⟩
      by_contra h
      have hu := (IsLocalRing.notMem_maximalIdeal.mp h).map (Ideal.Quotient.mk (Ideal.span {x}))
      rw [hg] at hu
      exact (IsLocalRing.mem_maximalIdeal _ |>.mp (hmem r hr)) hu
    · refine (e.isRegular_congr ?_).mp hrs'
      refine List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ y ↦ ?_)
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
      have : r • Ideal.Quotient.mk (Ideal.span {x}) z = g r • Ideal.Quotient.mk _ z := by
        rw [smul_eq_mul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, hg]
      rw [this]
      exact (Submodule.quotEquivOfEq _ _ hspan).map_smul (g r) (Ideal.Quotient.mk _ z)

end IsRegularLocalRing

end
end IntervalSource51

-- Upstream file STForMathlib/RingTheory/MvPolynomial/ExcessBezout.lean
section IntervalSource52
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






-- Used only inside proofs.








/-!
# The excess Bézout inequality

Let `I ⊆ K[X]` be generated by multihomogeneous polynomials of one multidegree `e`, and let `𝔭` be
a multihomogeneous prime minimal over `I`, of height `t`. Then
`ℓ(K[X]_𝔭 / I_𝔭) · d_β(𝔭) ≤ ∑_{f : β + ∑ j, ε_{f j} = n} ∏ j, e (f j)` for `|β| ≥ |n| - t`: the
Bézout bound holds at each component of the expected codimension, however many equations cut out
`V(I)`. This is the degree part of G. Rémond, *Sur le théorème du produit*, J. Théor. Nombres
Bordeaux **13** (2001), Prop. 3.2, and Evertse's Lemma 4 at one component (J.-H. Evertse, Acta
Arith. **73** (1995), Lemmas 4 and 5).

With lengths as multiplicities the inequality needs `K[X]_𝔭` to be Cohen–Macaulay: in general,
`J = (x², xy)` and `g = y` give `ℓ = 2 > 1`. `K[X]_𝔭` is a regular local ring (Mathlib), so its
maximal ideal contains a regular sequence of length `ht 𝔭`
(`IsRegularLocalRing.exists_isRegular`), and this depth is what the proof uses.

The proof follows Philippon's scheme (see also LNM 1752, Ch. 11, Prop. 2.2):
* Choose `P_1, …, P_t` in the `K`-span of the generators so that `P_{k+1}` avoids the associated
  primes of `(P_1, …, P_k)_𝔭`; over an infinite field this is prime avoidance in a vector space
  (`MvPolynomial.exists_mem_span_forall_notMem`). Then `P_{k+1}` is a nonzerodivisor modulo
  `(P_1, …, P_k)_𝔭`, so `K[X]_𝔭/(P_1, …, P_k)_𝔭` keeps a regular sequence of length `t - k`
  (`IsLocalRing.exists_isRegular_quotient_sup`, by the Rees theorem). For `k < t` its maximal
  ideal is therefore not associated, so the associated primes do not contain `I`, and
  `(P_1, …, P_{k+1})_𝔭` has height `k + 1`.
* The contraction `J_k` of `(P_1, …, P_k)_𝔭` is multihomogeneous
  (`MvPolynomial.isWeightedHomogeneous_comap_map`, because associated primes of multihomogeneous
  quotients are multihomogeneous), `P_{k+1}` is a nonzerodivisor modulo `J_k`, and
  `J_{k+1} ⊇ J_k + (P_{k+1})`. Hence `d_β(J_{k+1}) ≤ ∑ i, e i · d_{β + ε_i}(J_k)`
  (`MvPolynomial.multidegree_le_of_le`), and the Bézout bound for `J_t` follows.
* `J_t` is `𝔭`-primary, so `d_β(J_t) = ℓ(K[X]_𝔭/(P)_𝔭) · d_β(𝔭)` by the associativity formula.
  Finally `(P) ⊆ I` makes `ℓ(K[X]_𝔭/I_𝔭)` smaller.

## Main statements

* `MvPolynomial.isWeightedHomogeneous_of_mem_associatedPrimes`: associated primes of multigraded
  quotients are multihomogeneous.
* `MvPolynomial.isWeightedHomogeneous_comap_map`: contractions of localized multihomogeneous ideals
  are multihomogeneous.
* `MvPolynomial.exists_localLength_mul_multidegree_le`: the Bézout bound for
  `ℓ(K[X]_𝔭/(P_1, …, P_t)_𝔭) · d_β(𝔭)`, with `P_j` in the span of the generators.
* `MvPolynomial.exists_localLength_span_mul_multidegree_le`: **the excess Bézout inequality**,
  for `ℓ(K[X]_𝔭/I_𝔭) · d_β(𝔭)`.
-/



open Finset

variable {σ ι K : Type*}

namespace MvPolynomial

variable [Field K] [DecidableEq ι] {b : σ → ι}

section Saturation

variable [Finite σ] [Finite ι]

/-- **Associated primes of multigraded quotients are multihomogeneous.** -/
theorem isWeightedHomogeneous_of_mem_associatedPrimes {J : Ideal (MvPolynomial σ K)}
    (hJ : J.IsWeightedHomogeneous (multiWeight b)) {Q : Ideal (MvPolynomial σ K)}
    (hQ : Q ∈ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ J)) :
    Q.IsWeightedHomogeneous (multiWeight b) := by
  induction J using IsNoetherian.induction with
  | hgt J IH =>
  by_cases htop : J = ⊤
  · subst htop
    rw [associatedPrimes.eq_empty_of_subsingleton] at hQ
    exact hQ.elim
  obtain ⟨f, e, hf, -, hfJ, hprime⟩ :=
    exists_isPrime_colon hJ (isWeightedHomogeneous_top _) fun h ↦ htop (top_le_iff.mp h)
  rcases associatedPrimes.subset_union_of_exact (Ideal.colonMulMap_injective J f)
    (Ideal.exact_colonMulMap J f) hQ with h | h
  · rw [associatedPrimes.eq_singleton_of_isPrimary hprime.isPrimary, hprime.radical,
      Set.mem_singleton_iff] at h
    subst h
    exact hJ.colon hf
  · have hlt : J < J ⊔ Ideal.span {f} := lt_of_le_of_ne le_sup_left fun h ↦
      hfJ (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))
    exact IH _ hlt
      (hJ.sup (isWeightedHomogeneous_span fun x hx ↦ ⟨e, (Set.mem_singleton_iff.mp hx) ▸ hf⟩)) h

variable (b) in
/-- The saturation of `L` by the multihomogeneous elements outside `𝔭`. -/
private def homSat (𝔭 : Ideal (MvPolynomial σ K)) [𝔭.IsPrime] (L : Ideal (MvPolynomial σ K)) :
    Ideal (MvPolynomial σ K) where
  carrier := {x | ∃ s e, IsWeightedHomogeneous (multiWeight b) s e ∧ s ∉ 𝔭 ∧ s * x ∈ L}
  add_mem' := by
    rintro x y ⟨s, e, hs, hs𝔭, hx⟩ ⟨s', e', hs', hs'𝔭, hy⟩
    refine ⟨s * s', e + e', hs.mul hs', fun h ↦ ?_, ?_⟩
    · rcases Ideal.IsPrime.mem_or_mem inferInstance h with h | h
      exacts [hs𝔭 h, hs'𝔭 h]
    · have : s * s' * (x + y) = s' * (s * x) + s * (s' * y) := by ring
      rw [this]
      exact L.add_mem (L.mul_mem_left _ hx) (L.mul_mem_left _ hy)
  zero_mem' := ⟨1, 0, isWeightedHomogeneous_one _ _, fun h ↦
    Ideal.IsPrime.ne_top inferInstance ((Ideal.eq_top_iff_one _).mpr h), by simp⟩
  smul_mem' := by
    rintro c x ⟨s, e, hs, hs𝔭, hx⟩
    refine ⟨s, e, hs, hs𝔭, ?_⟩
    rw [smul_eq_mul, mul_left_comm]
    exact L.mul_mem_left c hx

omit [Finite σ] [Finite ι] in
private theorem mem_homSat {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime]
    {L : Ideal (MvPolynomial σ K)} {x : MvPolynomial σ K} :
    x ∈ homSat b 𝔭 L ↔
      ∃ s e, IsWeightedHomogeneous (multiWeight b) s e ∧ s ∉ 𝔭 ∧ s * x ∈ L :=
  Iff.rfl

/-- **Localized ideals of multihomogeneous ideals are multihomogeneous.** For a multihomogeneous
`L` and any prime `𝔭`, the contraction of `L K[X]_𝔭` to `K[X]` is multihomogeneous: it is the
saturation of `L` by the multihomogeneous elements outside `𝔭`, since the associated primes of a
multihomogeneous quotient are multihomogeneous. -/
theorem isWeightedHomogeneous_comap_map {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime]
    {L : Ideal (MvPolynomial σ K)}
    (hL : L.IsWeightedHomogeneous (multiWeight b)) :
    ((L.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime 𝔭))).comap
      (algebraMap (MvPolynomial σ K) (Localization.AtPrime 𝔭))).IsWeightedHomogeneous
        (multiWeight b) := by
  set J := homSat b 𝔭 L
  have hJ : J.IsWeightedHomogeneous (multiWeight b) := by
    rintro x ⟨s, e, hs, hs𝔭, hx⟩ d
    refine ⟨s, e, hs, hs𝔭, ?_⟩
    rw [mul_comm, ← hs.weightedHomogeneousComponent_add_mul]
    rw [mul_comm] at hx
    exact hL hx _
  have hsat : ∀ q e z, IsWeightedHomogeneous (multiWeight b) q e → q ∉ 𝔭 → q * z ∈ J →
      z ∈ J := by
    rintro q e z hq hq𝔭 ⟨s, e', hs, hs𝔭, hz⟩
    refine ⟨s * q, e' + e, hs.mul hq, fun h ↦ ?_, by rwa [mul_assoc]⟩
    rcases Ideal.IsPrime.mem_or_mem inferInstance h with h | h
    exacts [hs𝔭 h, hq𝔭 h]
  have hLJ : L ≤ J := fun x hx ↦ ⟨1, 0, isWeightedHomogeneous_one _ _, fun h ↦
    Ideal.IsPrime.ne_top inferInstance ((Ideal.eq_top_iff_one _).mpr h), by rwa [one_mul]⟩
  suffices h : (L.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime 𝔭))).comap
      (algebraMap (MvPolynomial σ K) (Localization.AtPrime 𝔭)) = J by
    rw [h]
    exact hJ
  apply le_antisymm
  · intro x hx
    rw [Ideal.mem_comap, IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔭.primeCompl] at hx
    obtain ⟨s, hs, hsx⟩ := hx
    by_contra hxJ
    have hx0 : (Submodule.Quotient.mk x : MvPolynomial σ K ⧸ J) ≠ 0 := by
      rwa [Ne, Submodule.Quotient.mk_eq_zero]
    obtain ⟨P, hP, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing (MvPolynomial σ K) _ hx0
    have hsP : s ∈ P := hle (by
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero, smul_eq_mul]
      exact hLJ hsx)
    obtain ⟨q, e, hq, hqP, hq𝔭⟩ := exists_isWeightedHomogeneous_mem_notMem (J := 𝔭)
      (isWeightedHomogeneous_of_mem_associatedPrimes hJ hP) fun h ↦ hs (h hsP)
    obtain ⟨hPprime, y, rfl⟩ := (isAssociatedPrime_iff (R := MvPolynomial σ K)).mp hP
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Submodule.mkQ_apply,
      ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul] at hqP
    have hz := hsat q e z hq hq𝔭 hqP
    apply hPprime.ne_top
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hz]
    exact Submodule.eq_top_iff'.mpr fun r ↦ by
      rw [Submodule.mem_colon_singleton, smul_zero]
      exact Submodule.zero_mem _
  · rintro x ⟨s, e, hs, hs𝔭, hx⟩
    rw [Ideal.mem_comap, IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔭.primeCompl]
    exact ⟨s, hs𝔭, hx⟩

end Saturation

section Excess

/-- **Prime avoidance in a vector space.** Over an infinite field, if no ideal of a finite family
contains `R`, some element of the `K`-span of `R` lies in none of them. -/
theorem exists_mem_span_forall_notMem [Infinite K] {R : Set (MvPolynomial σ K)}
    {S : Set (Ideal (MvPolynomial σ K))} (hS : S.Finite) (h : ∀ Q ∈ S, ¬ R ⊆ Q) :
    ∃ v ∈ Submodule.span K R, ∀ Q ∈ S, v ∉ Q := by
  by_contra! H
  set V := Submodule.span K R
  have := hS.to_subtype
  let p : S → Subspace K V := fun Q ↦ (Q.1.restrictScalars K).comap V.subtype
  obtain ⟨Q, hQ⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := p) (by
    refine Set.eq_univ_of_forall fun v ↦ ?_
    obtain ⟨Q, hQS, hvQ⟩ := H v v.2
    exact Set.mem_iUnion.mpr ⟨⟨Q, hQS⟩, hvQ⟩)
  refine h Q.1 Q.2 fun r hr ↦ ?_
  have : (⟨r, Submodule.subset_span hr⟩ : V) ∈ p Q := hQ ▸ Submodule.mem_top
  exact this

variable [Finite σ] [Fintype ι] {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime]

/-- The sequence of Evertse's Lemma 5: `P_1, …, P_k` in the `K`-span of the generators, of height
`k` at `𝔭`, whose localized ideals `J_k` satisfy the Bézout bound in dimension `|n| - k`. -/
private theorem exists_seq [Infinite K] (hb : Function.Surjective b)
    {e : ι → ℕ} {R : Set (MvPolynomial σ K)}
    (hR : ∀ r ∈ R, IsWeightedHomogeneous (multiWeight b) r e)
    (h𝔭R : 𝔭 ∈ (Ideal.span R).minimalPrimes) {t : ℕ} (ht : 𝔭.height = t) :
    ∀ k ≤ t, ∃ P : Fin k → MvPolynomial σ K, (∀ j, P j ∈ Submodule.span K R) ∧
      ((Ideal.span (Set.range P)).map
        (algebraMap (MvPolynomial σ K) (Localization.AtPrime 𝔭))).height = k ∧
      (∃ rs : List (Localization.AtPrime 𝔭), rs.length + k = t ∧
        (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭)) ∧
        RingTheory.Sequence.IsRegular (Localization.AtPrime 𝔭 ⧸ (Ideal.span (Set.range P)).map
          (algebraMap (MvPolynomial σ K) (Localization.AtPrime 𝔭))) rs) ∧
      (hilbertPoly b (((Ideal.span (Set.range P)).map
        (algebraMap (MvPolynomial σ K) (Localization.AtPrime 𝔭))).comap
          (algebraMap (MvPolynomial σ K) (Localization.AtPrime 𝔭)))).totalDegree ≤
        (bottomType b).degree - k ∧
      ∀ β : ι →₀ ℕ, (bottomType b).degree - k ≤ β.degree →
        multidegree b (((Ideal.span (Set.range P)).map
          (algebraMap (MvPolynomial σ K) (Localization.AtPrime 𝔭))).comap
            (algebraMap (MvPolynomial σ K) (Localization.AtPrime 𝔭))) β ≤
          ∑ f : Fin k → ι, (∏ j, (e (f j) : ℚ)) *
            multidegree b (⊥ : Ideal (MvPolynomial σ K)) (β + ∑ j, Finsupp.single (f j) 1) := by
  set A := Localization.AtPrime 𝔭
  set φ := algebraMap (MvPolynomial σ K) A
  have hinj : Function.Injective φ :=
    IsLocalization.injective A 𝔭.primeCompl_le_nonZeroDivisors
  have hVhom : ∀ v ∈ Submodule.span K R, IsWeightedHomogeneous (multiWeight b) v e := by
    intro v hv
    have : Submodule.span K R ≤ weightedHomogeneousSubmodule K (multiWeight b) e :=
      Submodule.span_le.mpr fun r hr ↦ (mem_weightedHomogeneousSubmodule _ _ _ _).mpr (hR r hr)
    exact (mem_weightedHomogeneousSubmodule _ _ _ _).mp (this hv)
  have hVI : ∀ v ∈ Submodule.span K R, v ∈ Ideal.span R := by
    intro v hv
    have : Submodule.span K R ≤ (Ideal.span R).restrictScalars K :=
      Submodule.span_le.mpr fun r hr ↦ Ideal.subset_span hr
    exact this hv
  have hI𝔭 : Ideal.span R ≤ 𝔭 := h𝔭R.1.2
  have hmax : 𝔭.map φ = IsLocalRing.maximalIdeal A := Localization.AtPrime.map_eq_maximalIdeal
  have hcomax : (IsLocalRing.maximalIdeal A).comap φ = 𝔭 := Localization.AtPrime.under_maximalIdeal
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Fin.elim0, fun j ↦ j.elim0, ?_, ?_, ?_, fun β _ ↦ ?_⟩
    · simp [Ideal.height_bot]
    · obtain ⟨rs, hlen, hmem, hrs⟩ := IsRegularLocalRing.exists_isRegular (R := A)
      refine ⟨rs, ?_, hmem, ?_⟩
      · have h1 := (isRegularLocalRing_iff A).mp inferInstance
        rw [IsLocalization.AtPrime.ringKrullDim_eq_height 𝔭 A, ht] at h1
        rw [hlen, add_zero]
        exact_mod_cast h1
      · rw [show (Ideal.span (Set.range (Fin.elim0 : Fin 0 → MvPolynomial σ K))).map φ = ⊥ by
          simp]
        exact (Submodule.quotEquivOfEqBot ⊥ rfl).isRegular_congr rs |>.mpr hrs
    · simp only [Set.range_eq_empty, Ideal.span_empty, Ideal.map_bot,
        Ideal.comap_bot_of_injective _ hinj, totalDegree_hilbertPoly_bot hb]
      omega
    · simp [Ideal.comap_bot_of_injective _ hinj]
  | succ k IH =>
  intro hk
  obtain ⟨P, hPV, hht, ⟨rs, hrslen, hrsmem, hrs⟩, hdeg, hbound⟩ := IH (by omega)
  set L := Ideal.span (Set.range P)
  set 𝔞 := L.map φ
  set J := 𝔞.comap φ
  have hL : L.IsWeightedHomogeneous (multiWeight b) :=
    isWeightedHomogeneous_span fun _ ⟨j, hj⟩ ↦ ⟨e, hj ▸ hVhom _ (hPV j)⟩
  have hJ : J.IsWeightedHomogeneous (multiWeight b) := isWeightedHomogeneous_comap_map hL
  have hL𝔭 : L ≤ 𝔭 :=
    (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ hVI _ (hPV j))).trans hI𝔭
  have h𝔞m : 𝔞 ≤ IsLocalRing.maximalIdeal A := hmax ▸ Ideal.map_mono hL𝔭
  have hJ𝔭 : J ≤ 𝔭 := hcomax ▸ Ideal.comap_mono h𝔞m
  have h𝔞span : 𝔞 = Ideal.span (Set.range (φ ∘ P)) := by
    rw [Set.range_comp, ← Ideal.map_span]
  set S := associatedPrimes A (A ⧸ 𝔞)
  have hzd : ∀ y : A, y ∉ ⋃ Q ∈ S, (Q : Set A) → IsSMulRegular (A ⧸ 𝔞) y := by
    intro y hy v w hvw
    rw [← sub_eq_zero]
    by_contra hne
    refine hy ?_
    rw [biUnion_associatedPrimes_eq_zero_divisors]
    exact ⟨v - w, hne, by simp only [smul_sub, hvw, sub_self]⟩
  -- The depth of `A / 𝔞` is positive, so the maximal ideal is not associated.
  have hmS : IsLocalRing.maximalIdeal A ∉ S := by
    intro hm
    obtain ⟨y, ys, rfl⟩ : ∃ y ys, rs = y :: ys :=
      List.exists_cons_of_length_pos (by omega)
    have hy := ((RingTheory.Sequence.isRegular_cons_iff _ _ _).mp hrs).1
    obtain ⟨v, hv, hyv⟩ : y ∈ {r : A | ∃ v : A ⧸ 𝔞, v ≠ 0 ∧ r • v = 0} := by
      rw [← biUnion_associatedPrimes_eq_zero_divisors]
      exact Set.mem_biUnion hm (hrsmem y List.mem_cons_self)
    exact hv (hy (show y • v = y • 0 by rw [hyv, smul_zero]))
  have havoid : ∀ Q ∈ (fun Q : Ideal A ↦ Q.comap φ) '' S, ¬ R ⊆ (Q : Set (MvPolynomial σ K)) := by
    rintro _ ⟨Q, hQ, rfl⟩ hRQ
    have := hQ.isPrime
    have hQ𝔭 : Q.comap φ ≤ 𝔭 :=
      (Ideal.comap_mono (IsLocalRing.le_maximalIdeal this.ne_top)).trans hcomax.le
    have heq : Q.comap φ = 𝔭 := le_antisymm hQ𝔭 (h𝔭R.2 ⟨inferInstance,
      Ideal.span_le.mpr hRQ⟩ hQ𝔭)
    have hQm : Q = IsLocalRing.maximalIdeal A := by
      rw [← IsLocalization.map_under 𝔭.primeCompl A Q]
      change (Q.comap φ).map φ = _
      rw [heq, hmax]
    exact hmS (hQm ▸ hQ)
  obtain ⟨p, hpV, hpQ⟩ := exists_mem_span_forall_notMem
    ((associatedPrimes.finite A (A ⧸ 𝔞)).image _) havoid
  have hpS : ∀ Q ∈ S, φ p ∉ Q := fun Q hQ h ↦ hpQ _ ⟨Q, hQ, rfl⟩ h
  have hp : IsWeightedHomogeneous (multiWeight b) p e := hVhom p hpV
  have hcol : J.colon {p} = J := by
    refine le_antisymm (fun y hy ↦ ?_) (le_colon_singleton J p)
    rw [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_comap, map_mul] at hy
    rw [Ideal.mem_comap]
    by_contra hy'
    have hx : (Submodule.Quotient.mk (φ y) : A ⧸ 𝔞) ≠ 0 := by
      rwa [Ne, Submodule.Quotient.mk_eq_zero]
    have hmem : φ p ∈ ⋃ Q ∈ S, (Q : Set A) := by
      rw [biUnion_associatedPrimes_eq_zero_divisors]
      refine ⟨_, hx, ?_⟩
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_comm, Submodule.Quotient.mk_eq_zero]
      exact hy
    obtain ⟨Q, hQ, hpQ'⟩ := Set.mem_iUnion₂.mp hmem
    exact hpS Q hQ hpQ'
  have hp0 : p ≠ 0 := by
    rintro rfl
    apply Ideal.IsPrime.ne_top (inferInstance : 𝔭.IsPrime)
    rw [eq_top_iff]
    refine le_trans ?_ hJ𝔭
    rw [← hcol]
    intro x _
    rw [Submodule.mem_colon_singleton, smul_zero]
    exact J.zero_mem
  set P' : Fin (k + 1) → MvPolynomial σ K := Fin.cons p P
  set L' := Ideal.span (Set.range P')
  set 𝔞' := L'.map φ
  set J' := 𝔞'.comap φ
  have hLL' : L' = Ideal.span {p} ⊔ L := by
    rw [← Ideal.span_insert]
    exact congrArg Ideal.span (Fin.range_cons p P)
  have hpL' : p ∈ L' := by
    rw [hLL']
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self p)
  have hLL'le : L ≤ L' := by
    rw [hLL']
    exact le_sup_right
  have hL' : L'.IsWeightedHomogeneous (multiWeight b) :=
    isWeightedHomogeneous_span fun _ ⟨j, hj⟩ ↦ ⟨e, hj ▸ hVhom _ (by
      refine Fin.cases hpV (fun j ↦ ?_) j
      exact hPV j)⟩
  have hJ' : J'.IsWeightedHomogeneous (multiWeight b) := isWeightedHomogeneous_comap_map hL'
  have hJp : (J ⊔ Ideal.span {p}).IsWeightedHomogeneous (multiWeight b) :=
    hJ.sup (isWeightedHomogeneous_span fun x hx ↦ ⟨e, (Set.mem_singleton_iff.mp hx) ▸ hp⟩)
  have hJJ' : J ⊔ Ideal.span {p} ≤ J' := by
    refine sup_le (Ideal.comap_mono (Ideal.map_mono hLL'le)) ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.le_comap_map hpL'
  have h1 := totalDegree_hilbertPoly_sup_span_singleton_le_of_colon_eq hb hJ hp hp0 hcol
  have h2 := totalDegree_hilbertPoly_le_of_le hb hJp hJ' hJJ'
  have hPV' : ∀ j, P' j ∈ Submodule.span K R := fun j ↦ Fin.cases hpV (fun j ↦ hPV j) j
  refine ⟨P', hPV', ?_, ?_, h2.trans (h1.trans (by omega)), fun β hβ ↦ ?_⟩
  · have h𝔞'span : 𝔞' = Ideal.span (Set.range (φ ∘ P')) := by
      rw [Set.range_comp, ← Ideal.map_span]
    have hL'𝔭 : L' ≤ 𝔭 :=
      (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ hVI _ (hPV' j))).trans hI𝔭
    have h𝔞'm : 𝔞' ≤ IsLocalRing.maximalIdeal A := hmax ▸ Ideal.map_mono hL'𝔭
    have h𝔞'top : 𝔞' ≠ ⊤ := ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal A).ne_top h𝔞'm
    refine le_antisymm ?_ ?_
    · classical
      have hs : ((univ.image (φ ∘ P') : Finset A) : Set A) = Set.range (φ ∘ P') := by
        rw [coe_image, coe_univ, Set.image_univ]
      have := Ideal.height_span_le_card_of_span_ne_top (s := univ.image (φ ∘ P'))
        (by rw [hs, ← h𝔞'span]; exact h𝔞'top)
      rw [hs, ← h𝔞'span] at this
      refine this.trans ?_
      have hc : (univ.image (φ ∘ P')).card ≤ k + 1 :=
        card_image_le.trans (by simp)
      exact_mod_cast hc
    · rw [Ideal.height_eq_inf_minimalPrimes]
      refine le_iInf₂ fun Q' hQ' ↦ ?_
      have := hQ'.1.1
      have h𝔞Q' : 𝔞 ≤ Q' :=
        (Ideal.map_mono hLL'le).trans hQ'.1.2
      obtain ⟨Q, hQ, hQQ'⟩ := Ideal.exists_minimalPrimes_le h𝔞Q'
      have := hQ.1.1
      have hQS : Q ∈ S :=
        Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes A (A ⧸ 𝔞)
        (by rwa [Ideal.annihilator_quotient])
      have hpQ' : φ p ∈ Q' := hQ'.1.2 (Ideal.mem_map_of_mem φ hpL')
      have hlt : Q < Q' := lt_of_le_of_ne hQQ' fun h ↦ hpS Q hQS (h ▸ hpQ')
      have := Ideal.height_add_one_le_of_lt_of_isPrime hlt
      have hQk : (k : ℕ∞) ≤ Q.height := hht ▸ Ideal.height_mono hQ.1.2
      exact_mod_cast (by gcongr : (k : ℕ∞) + 1 ≤ Q.height + 1).trans this
  · have h𝔞' : 𝔞' = 𝔞 ⊔ Ideal.span {φ p} := by
      change L'.map φ = _
      rw [hLL', Ideal.map_sup, Ideal.map_span, Set.image_singleton, sup_comm]
    have hpm : φ p ∈ IsLocalRing.maximalIdeal A :=
      hmax ▸ Ideal.mem_map_of_mem φ (hI𝔭 (hVI p hpV))
    have hpreg : IsSMulRegular (A ⧸ 𝔞) (φ p) := hzd _ fun h ↦ by
      obtain ⟨Q, hQ, hpQ⟩ := Set.mem_iUnion₂.mp h
      exact hpS Q hQ hpQ
    obtain ⟨rs', hlen', hmem', hrs'⟩ := IsLocalRing.exists_isRegular_quotient_sup 𝔞
      (n := rs.length - 1) (by omega) hrsmem hrs hpm hpreg
    refine ⟨rs', by omega, hmem', ?_⟩
    change RingTheory.Sequence.IsRegular (A ⧸ 𝔞') rs'
    rw [h𝔞']
    exact hrs'
  · calc multidegree b J' β ≤ multidegree b (J ⊔ Ideal.span {p}) β :=
          multidegree_le_of_le hb hJp hJ' hJJ' (by omega)
      _ = ∑ i, (e i : ℚ) * multidegree b J (β + Finsupp.single i 1) :=
          multidegree_sup_span_singleton_of_colon_eq hb hJ hp hp0 hcol (by omega)
      _ ≤ ∑ i, (e i : ℚ) * ∑ f : Fin k → ι, (∏ j, (e (f j) : ℚ)) *
            multidegree b ⊥ (β + Finsupp.single i 1 + ∑ j, Finsupp.single (f j) 1) := by
          refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hbound _ ?_) (Nat.cast_nonneg _)
          rw [map_add, Finsupp.degree_single]
          omega
      _ = ∑ f : Fin (k + 1) → ι, (∏ j, (e (f j) : ℚ)) *
            multidegree b ⊥ (β + ∑ j, Finsupp.single (f j) 1) := by
          simp_rw [Finset.mul_sum]
          rw [← (Fin.consEquiv fun _ : Fin (k + 1) ↦ ι).sum_comp, Fintype.sum_prod_type]
          refine sum_congr rfl fun i _ ↦ sum_congr rfl fun f _ ↦ ?_
          simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero,
            Fin.cons_succ]
          rw [add_assoc β]
          ring

/-- **The excess Bézout inequality** (Rémond 2001, Prop. 3.2, degree part; Evertse 1995, Lemmas 4
and 5). Let `I` be generated by a set `R` of multihomogeneous polynomials of multidegree `e`, and
let `𝔭` be a multihomogeneous prime of positive-dimensional type (`H_𝔭 ≠ 0`), minimal over `I`,
of height `t`. Then there are `P_1, …, P_t` in the `K`-span of `R` such that `dim 𝔭 ≤ |n| - t`
and, in every degree `|β| ≥ |n| - t`,
`ℓ(K[X]_𝔭/(P_1, …, P_t)_𝔭) · d_β(𝔭) ≤ ∑_{f : β + ∑ j, ε_{f j} = n} ∏ j, e (f j)`.

The proof follows Philippon's scheme: `P_{k+1}` avoids the associated primes of
`(P_1, …, P_k)_𝔭`, none of which is maximal for `k < t` because `K[X]_𝔭` has depth `t` (it is
regular local), so it is a nonzerodivisor on the contraction `J_k` of `(P_1, …, P_k)_𝔭`, and
`J_{k+1} ⊇ J_k + (P_{k+1})`. The degrees along the chain obey the Bézout bound, and `J_t` is
`𝔭`-primary, so its degree is `ℓ_𝔭 · d_β(𝔭)` by the associativity formula. -/
theorem exists_localLength_mul_multidegree_le [Infinite K] (hb : Function.Surjective b)
    {e : ι → ℕ} {R : Set (MvPolynomial σ K)}
    (hR : ∀ r ∈ R, IsWeightedHomogeneous (multiWeight b) r e)
    (h𝔭R : 𝔭 ∈ (Ideal.span R).minimalPrimes) (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b))
    (hne : hilbertPoly b 𝔭 ≠ 0) {t : ℕ} (ht : 𝔭.height = t) :
    ∃ P : Fin t → MvPolynomial σ K, (∀ j, P j ∈ Submodule.span K R) ∧
      ∃ ℓ : ℕ, Ideal.localLength 𝔭 (Ideal.span (Set.range P)) = ℓ ∧
        (hilbertPoly b 𝔭).totalDegree ≤ (bottomType b).degree - t ∧
        ∀ β : ι →₀ ℕ, (bottomType b).degree - t ≤ β.degree →
          ℓ * multidegree b 𝔭 β ≤
            ∑ f : Fin t → ι with β + ∑ j, Finsupp.single (f j) 1 = bottomType b,
              ∏ j, (e (f j) : ℚ) := by
  classical
  obtain ⟨P, hPV, hht, -, hdeg, hbound⟩ := exists_seq hb hR h𝔭R ht t le_rfl
  set A := Localization.AtPrime 𝔭
  set φ := algebraMap (MvPolynomial σ K) A
  set L := Ideal.span (Set.range P)
  set 𝔞 := L.map φ
  set J := 𝔞.comap φ
  have hVhom : ∀ v ∈ Submodule.span K R, IsWeightedHomogeneous (multiWeight b) v e := by
    intro v hv
    have : Submodule.span K R ≤ weightedHomogeneousSubmodule K (multiWeight b) e :=
      Submodule.span_le.mpr fun r hr ↦ (mem_weightedHomogeneousSubmodule _ _ _ _).mpr (hR r hr)
    exact (mem_weightedHomogeneousSubmodule _ _ _ _).mp (this hv)
  have hVI : ∀ v ∈ Submodule.span K R, v ∈ Ideal.span R := by
    intro v hv
    have : Submodule.span K R ≤ (Ideal.span R).restrictScalars K :=
      Submodule.span_le.mpr fun r hr ↦ Ideal.subset_span hr
    exact this hv
  have hcomax : (IsLocalRing.maximalIdeal A).comap φ = 𝔭 := Localization.AtPrime.under_maximalIdeal
  have hmax : 𝔭.map φ = IsLocalRing.maximalIdeal A := Localization.AtPrime.map_eq_maximalIdeal
  have hL : L.IsWeightedHomogeneous (multiWeight b) :=
    isWeightedHomogeneous_span fun _ ⟨j, hj⟩ ↦ ⟨e, hj ▸ hVhom _ (hPV j)⟩
  have hJ : J.IsWeightedHomogeneous (multiWeight b) := isWeightedHomogeneous_comap_map hL
  have hL𝔭 : L ≤ 𝔭 :=
    (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ hVI _ (hPV j))).trans h𝔭R.1.2
  have hJ𝔭 : J ≤ 𝔭 := (Ideal.comap_mono (hmax ▸ Ideal.map_mono hL𝔭)).trans hcomax.le
  -- `J` is `𝔭`-primary: every minimal prime of `𝔞` lies over `𝔭`.
  have hmin : ∀ Q' ∈ 𝔞.minimalPrimes, Q'.comap φ = 𝔭 := by
    intro Q' hQ'
    have := hQ'.1.1
    have hle : Q'.comap φ ≤ 𝔭 :=
      (Ideal.comap_mono (IsLocalRing.le_maximalIdeal this.ne_top)).trans hcomax.le
    refine (Ideal.comap φ Q').eq_of_le_of_height_le hle ?_
    have h1 := IsLocalization.height_under 𝔭.primeCompl Q'
    rw [Ideal.under] at h1
    rw [h1, ht, ← hht, Ideal.height_eq_inf_minimalPrimes 𝔞]
    exact iInf₂_le Q' hQ'
  have hrad : ∀ x ∈ 𝔭, ∃ n : ℕ, x ^ n ∈ J := by
    intro x hx
    have : φ x ∈ 𝔞.radical := by
      rw [← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
      intro Q' hQ'
      have : x ∈ Ideal.comap φ Q' := (hmin Q' hQ').symm ▸ hx
      exact this
    obtain ⟨n, hn⟩ := (Ideal.mem_radical_iff).mp this
    exact ⟨n, by rw [Ideal.mem_comap, map_pow]; exact hn⟩
  have hprimes : ∀ 𝔮 : Ideal (MvPolynomial σ K), 𝔮.IsPrime → J ≤ 𝔮 → 𝔭 ≤ 𝔮 := by
    intro 𝔮 h𝔮 hJ𝔮 x hx
    obtain ⟨n, hn⟩ := hrad x hx
    exact h𝔮.mem_of_pow_mem n (hJ𝔮 hn)
  have hD := totalDegree_hilbertPoly_le_of_le hb hJ h𝔭 hJ𝔭
  obtain ⟨Pr, ℓ, hPr, hℓ, hsum⟩ := multidegree_eq_sum_localLength hb hJ
  have hPr𝔭 : ∀ 𝔮 ∈ Pr, 𝔮 = 𝔭 := by
    intro 𝔮 h𝔮
    obtain ⟨h𝔮p, h𝔮h, hJ𝔮, h𝔮0, h𝔮d⟩ := (hPr 𝔮).mp h𝔮
    have h𝔭𝔮 := hprimes 𝔮 h𝔮p hJ𝔮
    by_contra hne𝔮
    have := totalDegree_hilbertPoly_lt_of_lt hb h𝔭 h𝔮h (lt_of_le_of_ne h𝔭𝔮 (Ne.symm hne𝔮)) h𝔮0
    omega
  have hmem : 𝔭 ∈ Pr := by
    refine (hPr 𝔭).mpr ⟨inferInstance, h𝔭, hJ𝔭, hne, le_antisymm hD ?_⟩
    by_contra hlt
    have hempty : Pr = ∅ := Finset.eq_empty_of_forall_notMem fun 𝔮 h𝔮 ↦ by
      obtain ⟨-, -, -, -, h𝔮d⟩ := (hPr 𝔮).mp h𝔮
      rw [hPr𝔭 𝔮 h𝔮] at h𝔮d
      omega
    obtain ⟨α, hα, hαdeg⟩ :=
      exists_coeff_ne_zero_degree_eq (hilbertPoly_ne_zero_of_le hb hJ h𝔭 hJ𝔭 hne)
    have := hsum α hαdeg.ge
    rw [hempty, sum_empty, multidegree] at this
    exact hα ((mul_eq_zero.mp this).resolve_left
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  have hPr1 : Pr = {𝔭} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, hPr𝔭⟩
  have hlen : Ideal.localLength 𝔭 L = ℓ 𝔭 := by
    rw [← hℓ 𝔭 hmem]
    unfold Ideal.localLength
    rw [IsLocalization.map_under 𝔭.primeCompl]
  refine ⟨P, hPV, ℓ 𝔭, hlen, hD.trans hdeg, fun β hβ ↦ ?_⟩
  have h1 := hsum β (by omega)
  rw [hPr1, sum_singleton] at h1
  rw [← h1]
  refine (hbound β hβ).trans_eq ?_
  rw [Finset.sum_filter]
  refine sum_congr rfl fun f _ ↦ ?_
  have hdeg' : (bottomType b).degree ≤ (β + ∑ j, Finsupp.single (f j) 1).degree := by
    rw [map_add, map_sum]
    simp only [Finsupp.degree_single, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
    omega
  rw [multidegree_bot hb hdeg']
  split_ifs <;> simp

/-- **Evertse's Lemma 4 at one component.** Under the hypotheses of
`MvPolynomial.exists_localLength_mul_multidegree_le`, the length `ℓ(K[X]_𝔭/I_𝔭)` itself is finite
and `ℓ(K[X]_𝔭/I_𝔭) · d_β(𝔭)` is at most the Bézout number, for every `|β| ≥ |n| - t`. -/
theorem exists_localLength_span_mul_multidegree_le [Infinite K] (hb : Function.Surjective b)
    {e : ι → ℕ} {R : Set (MvPolynomial σ K)}
    (hR : ∀ r ∈ R, IsWeightedHomogeneous (multiWeight b) r e)
    (h𝔭R : 𝔭 ∈ (Ideal.span R).minimalPrimes) (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b))
    (hne : hilbertPoly b 𝔭 ≠ 0) {t : ℕ} (ht : 𝔭.height = t) :
    ∃ m : ℕ, Ideal.localLength 𝔭 (Ideal.span R) = m ∧
      (hilbertPoly b 𝔭).totalDegree ≤ (bottomType b).degree - t ∧
      ∀ β : ι →₀ ℕ, (bottomType b).degree - t ≤ β.degree →
        m * multidegree b 𝔭 β ≤
          ∑ f : Fin t → ι with β + ∑ j, Finsupp.single (f j) 1 = bottomType b,
            ∏ j, (e (f j) : ℚ) := by
  obtain ⟨P, hPV, ℓ, hℓ, hdeg, h⟩ := exists_localLength_mul_multidegree_le hb hR h𝔭R h𝔭 hne ht
  have hle : Ideal.localLength 𝔭 (Ideal.span R) ≤ ℓ := by
    rw [← hℓ]
    refine Ideal.localLength_le_of_le (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ ?_))
    have : Submodule.span K R ≤ (Ideal.span R).restrictScalars K :=
      Submodule.span_le.mpr fun r hr ↦ Ideal.subset_span hr
    exact this (hPV j)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top ℓ) hle)
  refine ⟨m, hm.symm, hdeg, fun β hβ ↦ (mul_le_mul_of_nonneg_right ?_ ?_).trans (h β hβ)⟩
  · rw [← hm] at hle
    exact_mod_cast hle
  · exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (coeff_hilbertPoly_nonneg hb h𝔭 (hdeg.trans hβ))

end Excess

end MvPolynomial

end
end IntervalSource52

-- Upstream file STForMathlib/RingTheory/MvPolynomial/BlockMultinomial.lean
section IntervalSource53
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# Block multinomial coefficients

For blocks `b : σ → ι` and a monomial `m` of multidegree `δ`, the block multinomial coefficient
is `C(δ, m) = ∏_i δ_i! / ∏_{b s = i} m_s!`. The **block multinomial theorem** is
`∑_{|m| = δ} C(δ, m) x^m = ∏_i (∑_{b s = i} x_s)^{δ_i}`. With `x_s = |z_s|²` it says that the
`ℓ²` norm of `(√C(δ, m) z^m)_m` is `∏_i ‖z^{(i)}‖^{δ_i}` (Rémond's remodeled Veronese
embedding, LNM 1752, Ch. 7, §2.2).
-/



open Finset

namespace Finset

variable {α R : Type*} [DecidableEq α] [CommSemiring R]

/-- The **multinomial theorem** over `finsuppAntidiag`. -/
theorem sum_pow_eq_sum_finsuppAntidiag (s : Finset α) (f : α → R) (n : ℕ) :
    (∑ i ∈ s, f i) ^ n =
      ∑ k ∈ finsuppAntidiag s n, Nat.multinomial s k * ∏ i ∈ s, f i ^ k i := by
  rw [sum_pow_eq_sum_piAntidiag, finsuppAntidiag, sum_map, ← sum_attach (piAntidiag s n)]
  rfl

end Finset

namespace MvPolynomial

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι]

/-- The multinomial coefficient `C(δ, m) = ∏_i δ_i! / ∏_{b s = i} m_s!` of a monomial `m`, where
`δ_i` is its degree in block `i`. -/
noncomputable def blockMultinomial (b : σ → ι) (m : σ →₀ ℕ) : ℕ :=
  ∏ i, Nat.multinomial {s | b s = i} m

theorem blockMultinomial_pos (b : σ → ι) (m : σ →₀ ℕ) : 0 < blockMultinomial b m :=
  Finset.prod_pos fun _ _ ↦ Nat.multinomial_pos _ _

/-- The **block multinomial theorem**:
`∑_{m ∈ M_δ} C(δ, m) x^m = ∏_i (∑_{b s = i} x_s)^{δ_i}`. -/
theorem sum_blockMultinomial_mul_prod_pow {R : Type*} [CommSemiring R] (b : σ → ι)
    (δ : ι → ℕ) (x : σ → R) :
    ∑ m ∈ blockMonomials b δ, (blockMultinomial b m : R) * ∏ s, x s ^ m s =
      ∏ i, (∑ s ∈ ({s | b s = i} : Finset σ), x s) ^ δ i := by
  classical
  simp_rw [sum_pow_eq_sum_finsuppAntidiag, prod_univ_sum, sum_blockMonomials]
  refine sum_congr rfl fun f hf ↦ ?_
  rw [Fintype.mem_piFinset] at hf
  have hsupp : ∀ j, (f j).support ⊆ ({s | b s = j} : Finset σ) :=
    fun j ↦ (mem_finsuppAntidiag.mp (hf j)).2
  have happ := sum_apply_of_support_subset b hsupp
  have hmult : ∀ i, Nat.multinomial {s | b s = i} ⇑(∑ j, f j) =
      Nat.multinomial {s | b s = i} ⇑(f i) := fun i ↦
    Nat.multinomial_congr fun s hs ↦ by
      rw [happ s]
      simp only [mem_filter, mem_univ, true_and] at hs
      rw [hs]
  have hpow : ∏ s, x s ^ (∑ j, f j) s = ∏ i, ∏ s ∈ ({s | b s = i} : Finset σ), x s ^ f i s := by
    rw [← prod_fiberwise univ b]
    refine prod_congr rfl fun i _ ↦ prod_congr rfl fun s hs ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hs
    rw [happ s, hs]
  rw [blockMultinomial, Nat.cast_prod, hpow, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ by rw [hmult]

end MvPolynomial

end
end IntervalSource53

-- Upstream file STForMathlib/NumberTheory/Height/BombieriHeight.lean
section IntervalSource54
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# The polynomial height `h_m`

The height `h_m` of LNM 1752 (G. Rémond, *Géométrie diophantienne multiprojective*, Chapter 7 of
Nesterenko–Philippon (eds.), *Introduction to algebraic independence theory*), Ch. 7, §3.2: the
maximum of the coefficients at the finite places, and the norm
`(∑_m |p_m|_v² / C(δ, m))^{1/2}` at the infinite ones, with the multinomial coefficients
`C(δ, m) = ∏_i δ_i! / ∏_s m_s!` (`MvPolynomial.blockMultinomial`). Heights are relative to `K`,
in Mathlib's normalization (`Height.AdmissibleAbsValues`).

## Main definitions

* `MvPolynomial.bombieriNorm`, `MvPolynomial.bombieriLogHeight`: the polynomial height `h_m`.
-/



open Height Height.AdmissibleAbsValues

namespace MvPolynomial

variable {σ ι K : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] [Field K]

/-- The local norm `‖P‖_{v,2} = (∑_m |p_m|_v² / C(δ, m))^{1/2}` at an archimedean place (LNM 1752,
Ch. 7, §3.2). -/
noncomputable def bombieriNorm (b : σ → ι) (v : AbsoluteValue K ℝ) (P : MvPolynomial σ K) : ℝ :=
  √(∑ m ∈ P.support, v (P.coeff m) ^ 2 / blockMultinomial b m)

open Classical in
/-- **The polynomial height `h_m(P)`** of LNM 1752, Ch. 7, §3.2, relative to `K`: the logarithm of
`∏_{v | ∞} ‖P‖_{v,2} · ∏_{v ∤ ∞} max_m |p_m|_v`, and `0` for `P = 0`. -/
noncomputable def bombieriLogHeight [AdmissibleAbsValues K] (b : σ → ι) (P : MvPolynomial σ K) :
    ℝ :=
  if P = 0 then 0 else
    Real.log ((archAbsVal.map fun v ↦ bombieriNorm b v P).prod *
      ∏ᶠ v : nonarchAbsVal, ⨆ m : P.support, v.val (P.coeff m))

theorem bombieriNorm_pos (b : σ → ι) (v : AbsoluteValue K ℝ) {P : MvPolynomial σ K} (hP : P ≠ 0) :
    0 < bombieriNorm b v P :=
  Real.sqrt_pos.2 <| Finset.sum_pos (fun m hm ↦ div_pos (pow_pos (v.pos (mem_support_iff.1 hm)) _)
    (Nat.cast_pos.2 (blockMultinomial_pos b m))) (support_nonempty.2 hP)

@[simp]
theorem bombieriLogHeight_zero [AdmissibleAbsValues K] (b : σ → ι) :
    bombieriLogHeight b (0 : MvPolynomial σ K) = 0 := by
  simp [bombieriLogHeight]

theorem bombieriLogHeight_of_ne_zero [AdmissibleAbsValues K] (b : σ → ι) {P : MvPolynomial σ K}
    (hP : P ≠ 0) :
    bombieriLogHeight b P = Real.log ((archAbsVal.map fun v ↦ bombieriNorm b v P).prod *
      ∏ᶠ v : nonarchAbsVal, ⨆ m : P.support, v.val (P.coeff m)) := by
  simp [bombieriLogHeight, hP]

end MvPolynomial

end
end IntervalSource54

-- Upstream file STForMathlib/RingTheory/Ideal/LengthPow.lean
section IntervalSource55
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.



/-!
# Lengths of quotients by powers of an ideal

Two elementary inequalities for lengths, which together replace Samuel multiplicities in the
multiplicity estimate of the product theorem (Rémond 2001, Lemma 3.1 and Prop. 3.1).

* **Upper bound.** If `J = (x_1, …, x_d)`, then `J^k / J^{k+1}` is a quotient of `(A/J)^N`, with
  `N` the number of monomials of degree `k` in `d` variables. Hence
  `ℓ(A/J^n) ≤ ℓ(A/J) · ∑_{k < n} multichoose d k = ℓ(A/J) · C(n - 1 + d, d)`. This is the
  inequality `e_J(A) ≤ ℓ(A/J)` for parameter ideals, before passing to the limit.
* **Lower bound.** A chain `L = L_0 ⊆ L_1 ⊆ ⋯ ⊆ L_r`, `L_{k+1} = L_k + (f_k)`, all of whose colon
  ideals `(L_k : f_k)` lie in `𝔭`, gives `r ≤ ℓ(A_𝔭/L_𝔭)`: each step contributes at least one to
  the localized length, by the exact sequence of a colon ideal.

## Main statements

* `Ideal.span_range_pow_eq`: `(x_1, …, x_d)^k` is spanned by the monomials `∏ x_{m_i}`, `m` a
  multiset of size `k`.
* `Ideal.length_quotient_span_range_pow_le`: `ℓ(A/J^n) ≤ (∑_{k < n} multichoose d k) · ℓ(A/J)`.
* `Ideal.localLength_span_range_pow_le`: the same for localized lengths.
* `Ideal.localLength_sup_span_singleton_add_one_le`: `ℓ((L + (f))_𝔭) + 1 ≤ ℓ(L_𝔭)` when
  `(L : f) ⊆ 𝔭`.
* `Ideal.le_localLength_of_colon_le`: the chain bound.
* `Ideal.localLength_ne_top_of_mem_minimalPrimes`: `ℓ(A_𝔭/L_𝔭)` is finite when `𝔭` is a minimal
  prime of `L` and `A` is Noetherian.
-/



variable {A : Type*} [CommRing A]

namespace Ideal

open Set

section Pow

variable {d : ℕ} (x : Fin d → A)

/-- The monomial `∏_{i ∈ m} x_i` of a multiset `m` of indices. -/
def symProd {k : ℕ} (m : Sym (Fin d) k) : A :=
  (m.1.map x).prod

theorem symProd_cons {k : ℕ} (a : Fin d) (m : Sym (Fin d) k) :
    symProd x (a ::ₛ m) = x a * symProd x m := by
  simp [symProd, Sym.coe_cons]

/-- `(x_1, …, x_d)^k` is spanned by the monomials of degree `k` in the `x_i`. -/
theorem span_range_pow_eq (k : ℕ) :
    span (range x) ^ k = span (range (symProd x (k := k))) := by
  classical
  induction k with
  | zero =>
    rw [pow_zero, one_eq_top, eq_comm, eq_top_iff_one]
    refine subset_span ⟨Sym.nil, ?_⟩
    simp [symProd, Sym.coe_nil]
  | succ k ih =>
    rw [pow_succ, ih, span_mul_span]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
      exact ⟨a ::ₛ m, by rw [symProd_cons, mul_comm]⟩
    · rintro ⟨m, rfl⟩
      obtain ⟨a, ha⟩ : ∃ a, a ∈ m := Multiset.exists_mem_of_ne_zero (by
        intro h
        have := congrArg Multiset.card h
        simp at this)
      refine ⟨_, ⟨m.erase a ha, rfl⟩, _, ⟨a, rfl⟩, ?_⟩
      conv_rhs => rw [← Sym.cons_erase ha]
      rw [symProd_cons, mul_comm]

theorem symProd_mem_pow {k : ℕ} (m : Sym (Fin d) k) : symProd x m ∈ span (range x) ^ k := by
  rw [span_range_pow_eq]
  exact subset_span ⟨m, rfl⟩

/-- Multiplication by the monomials of degree `k`, as a map `(A/J)^N → A/J^{k+1}`. Its range is
`J^k / J^{k+1}`. -/
noncomputable def symProdMap (k : ℕ) :
    (Sym (Fin d) k → A ⧸ span (range x)) →ₗ[A] A ⧸ span (range x) ^ (k + 1) :=
  LinearMap.lsum A (fun _ ↦ A ⧸ span (range x)) A fun m ↦
    (span (range x)).liftQ ((span (range x) ^ (k + 1)).mkQ ∘ₗ LinearMap.mulRight A (symProd x m))
      fun y hy ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, LinearMap.mulRight_apply, pow_succ']
        exact mul_mem_mul hy (symProd_mem_pow x m)

theorem symProdMap_mk (k : ℕ) (c : Sym (Fin d) k → A) :
    symProdMap x k (fun m ↦ Submodule.Quotient.mk (c m)) =
      Submodule.Quotient.mk (∑ m, c m * symProd x m) := by
  rw [← Submodule.mkQ_apply, map_sum]
  simp only [symProdMap, LinearMap.lsum_apply]
  rw [LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun m _ ↦ rfl

theorem exact_symProdMap (k : ℕ) :
    Function.Exact (symProdMap x k)
      (Submodule.factor (pow_le_pow_right (Nat.le_succ k) : span (range x) ^ (k + 1) ≤ _)) := by
  classical
  intro y
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  have hh : Submodule.factor (pow_le_pow_right (Nat.le_succ k) : span (range x) ^ (k + 1) ≤ _)
      (Submodule.Quotient.mk y) = Submodule.Quotient.mk y := rfl
  rw [Submodule.mkQ_apply, hh, Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hy
    rw [span_range_pow_eq, Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨c, rfl⟩ := hy
    refine ⟨fun m ↦ Submodule.Quotient.mk (c m), ?_⟩
    rw [symProdMap_mk]
    simp only [smul_eq_mul]
  · rintro ⟨c, hc⟩
    have hc' : ∀ m, ∃ a : A, Submodule.Quotient.mk a = c m := fun m ↦
      Submodule.mkQ_surjective _ (c m)
    choose a ha using hc'
    have hsum : symProdMap x k c =
        Submodule.Quotient.mk (∑ m, a m * symProd x m) := by
      rw [← symProdMap_mk]
      exact congrArg _ (funext fun m ↦ (ha m).symm)
    rw [hsum, Submodule.Quotient.eq] at hc
    have hmem : ∑ m, a m * symProd x m ∈ span (range x) ^ k :=
      _root_.sum_mem fun m _ ↦ mul_mem_left _ _ (symProd_mem_pow x m)
    have := sub_mem hmem (pow_le_pow_right (Nat.le_succ k) hc)
    simpa using this

/-- **Lengths of quotients by powers.** For `J = (x_1, …, x_d)`,
`ℓ(A/J^n) ≤ (∑_{k < n} multichoose d k) · ℓ(A/J)`. -/
theorem length_quotient_span_range_pow_le (n : ℕ) :
    Module.length A (A ⧸ span (range x) ^ n) ≤
      ((∑ k ∈ Finset.range n, d.multichoose k : ℕ) : ℕ∞) *
        Module.length A (A ⧸ span (range x)) := by
  classical
  induction n with
  | zero =>
    rw [pow_zero, one_eq_top, Module.length_eq_zero_iff.mpr inferInstance]
    simp
  | succ n ih =>
    have hex := exact_symProdMap x n
    have hN := Module.length_eq_add_of_exact (LinearMap.range (symProdMap x n)).subtype
      (Submodule.factor (pow_le_pow_right (Nat.le_succ n) : span (range x) ^ (n + 1) ≤ _))
      (Submodule.injective_subtype _) (Submodule.factor_surjective _)
      (by
        intro y
        rw [hex y]
        exact ⟨fun ⟨c, hc⟩ ↦ ⟨⟨y, c, hc⟩, rfl⟩, fun ⟨⟨_, c, hc⟩, h⟩ ↦ ⟨c, hc.trans h⟩⟩)
    have hle : Module.length A (LinearMap.range (symProdMap x n)) ≤
        (d.multichoose n : ℕ∞) * Module.length A (A ⧸ span (range x)) := by
      refine (Module.length_le_of_surjective _ (symProdMap x n).surjective_rangeRestrict).trans ?_
      rw [Module.length_pi, ENat.card_eq_coe_fintype_card, Sym.card_sym_eq_multichoose,
        Fintype.card_fin]
    rw [hN, Finset.sum_range_succ, Nat.cast_add, add_mul,
      add_comm (Module.length A (LinearMap.range _))]
    exact add_le_add ih hle

end Pow

section Local

variable (𝔭 : Ideal A) [𝔭.IsPrime]

/-- **Localized lengths of quotients by powers.** For `J = (x_1, …, x_d)`,
`ℓ(A_𝔭/J^n_𝔭) ≤ (∑_{k < n} multichoose d k) · ℓ(A_𝔭/J_𝔭)`. -/
theorem localLength_span_range_pow_le {d : ℕ} (x : Fin d → A) (n : ℕ) :
    localLength 𝔭 (span (range x) ^ n) ≤
      ((∑ k ∈ Finset.range n, d.multichoose k : ℕ) : ℕ∞) * localLength 𝔭 (span (range x)) := by
  rw [localLength, localLength, Ideal.map_pow, map_span, ← range_comp]
  exact length_quotient_span_range_pow_le _ n

variable {𝔭} in
/-- One step of a chain: if `(L : f) ⊆ 𝔭`, then adding `f` lowers the localized length by at
least one. -/
theorem localLength_sup_span_singleton_add_one_le {L : Ideal A} {f : A}
    (h : L.colon {f} ≤ 𝔭) : localLength 𝔭 (L ⊔ span {f}) + 1 ≤ localLength 𝔭 L := by
  rw [localLength_eq_add_colon 𝔭 L f, add_comm (localLength 𝔭 (L.colon {f}))]
  gcongr
  exact Order.one_le_iff_ne_zero.mpr (localLength_ne_zero h)

variable {𝔭} in
/-- **Chains give lengths.** If `f_0, …, f_{r-1}` satisfy `(L + (f_j)_{j < k} : f_k) ⊆ 𝔭` for every
`k < r`, then `r ≤ ℓ(A_𝔭/L_𝔭)`. -/
theorem le_localLength_of_colon_le (L : Ideal A) (f : ℕ → A) (r : ℕ)
    (h : ∀ k < r, (L ⊔ span (f '' Iio k)).colon {f k} ≤ 𝔭) : (r : ℕ∞) ≤ localLength 𝔭 L := by
  suffices localLength 𝔭 (L ⊔ span (f '' Iio r)) + r ≤ localLength 𝔭 L from
    le_trans (by simp) this
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep := localLength_sup_span_singleton_add_one_le (h r (Nat.lt_succ_self r))
    have hI : L ⊔ span (f '' Iio (r + 1)) = L ⊔ span (f '' Iio r) ⊔ span {f r} := by
      have : Iio (r + 1) = insert r (Iio r) := by
        ext k
        simp
      rw [this, image_insert_eq, span_insert, sup_comm (span {f r}), sup_assoc]
    rw [hI, Nat.cast_succ, ← add_assoc, add_right_comm]
    exact (add_le_add hstep le_rfl).trans (ih fun k hk ↦ h k (hk.trans (Nat.lt_succ_self r)))

variable {𝔭} in
/-- At a minimal prime `𝔭` of `L` in a Noetherian ring, `A_𝔭/L_𝔭` is Artinian, so its length is
finite. -/
theorem localLength_ne_top_of_mem_minimalPrimes [IsNoetherianRing A] {L : Ideal A}
    (h : 𝔭 ∈ L.minimalPrimes) : localLength 𝔭 L ≠ ⊤ := by
  set Ap := Localization.AtPrime 𝔭
  have hm : IsLocalRing.maximalIdeal Ap ∈ (L.map (algebraMap A Ap)).minimalPrimes := by
    rw [IsLocalization.minimalPrimes_map 𝔭.primeCompl Ap L, Set.mem_preimage,
      Localization.AtPrime.under_maximalIdeal]
    exact h
  have hA := IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing _ hm
  have : IsArtinian Ap (Ap ⧸ L.map (algebraMap A Ap)) :=
    isArtinian_of_surjective_algebraMap (R := Ap ⧸ L.map (algebraMap A Ap))
      Ideal.Quotient.mk_surjective
  exact Module.length_ne_top

end Local

end Ideal

end
end IntervalSource55
