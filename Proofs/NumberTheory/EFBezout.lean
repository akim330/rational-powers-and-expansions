import Proofs.NumberTheory.EFIntersection
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.NumberTheory.Height.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Proofs.NumberTheory.EFPolynomials
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.NumberTheory.Height.MvPolynomial
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Submodule
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.LinearAlgebra.Dimension.Free

/-!
Adapted for Lean 4.36 from rwst/Subspace-Theorems at commit
30cdebcd87e4d990b3f08e1b3828b3bda7883c06. See Subspace-LICENSE.txt.
The original copyright and authorship are recorded at each source
boundary. The port reuses the local qualitative development, groups
imports and encloses the source files in individual Lean sections.
-/

-- Upstream file QuantitativeSubspace/MultiprojectiveHeight.lean
section IntervalSource56
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/











-- Used only inside proofs.


/-!
# Multiprojective heights: the interface

The height bounds of the product theorem (G. Rémond, *Sur le théorème du produit*, J. Théor.
Nombres Bordeaux **13** (2001), Thm 1.1 and Cor. 1.1) use the heights `h_β(V)` of subvarieties `V`
of `ℙ^{n_1} × ⋯ × ℙ^{n_m}` defined by Rémond in *Géométrie diophantienne multiprojective*,
Chapter 7 of Nesterenko–Philippon (eds.), *Introduction to algebraic independence theory*, LNM
**1752** (2001). They are the heights of resultant forms, with Philippon's sphere Mahler measure at
the infinite places. `MvPolynomial.MultiprojectiveHeight` records the properties of them that the
product theorem uses, as the fields of a structure; the height bounds are then proved for every
such structure. `MvPolynomial.resultantHeight` (`QuantitativeSubspace/ResultantHeights.lean`)
instantiates it with the heights of resultant forms, a Gaussian Mahler measure replacing the
sphere measure. The fields are:

* `height_nonneg`: heights of (relevant) varieties are nonnegative. Rémond's heights agree with
  the Faltings multiheights of the closures in `ℙ_{O_K}` for the Fubini–Study metrics (LNM 1752,
  Ch. 7, Prop. 2.5), which are nonnegative because the coordinates are sections of sup norm `≤ 1`
  (J.-B. Bost, H. Gillet, C. Soulé, J. Amer. Math. Soc. **7** (1994), Prop. 3.2.4).
* `height_bot_single_le`, `height_bot_of_ne`: the heights of `ℙ^{n_1} × ⋯ × ℙ^{n_m}` itself are at
  most `[K : ℚ] botBound n_l` in the indices `n + ε_l`, and `0` otherwise. For Rémond's heights
  `botBound` is the Stoll number `h(ℙ^n) = ∑_{j ≤ n} ∑_{i ≤ j} 1/(2i)`
  (LNM 1752, Ch. 7, Cor. 2.4).
* `cycleHeight_sup_le`: **the arithmetic intersection inequality**. For a multihomogeneous `p` of
  multidegree `δ`, a nonzerodivisor modulo `J`, and `|β| = dim V(J)`,
  `h_β(V(J) · div p) ≤ ∑_i δ_i h_{β + ε_i}(V(J)) + d_β(V(J)) h_m(p)`. For `J` prime this is
  Rémond's exact intersection formula (LNM 1752, Ch. 7, Thm 3.4) with his estimate
  `h_{V,β}(p) ≤ h_m(p)` (ibid., Cor. 3.6). For general `J` it follows by summing over the
  components of maximal dimension, by the length formula
  `ℓ_𝔯(J + (p)) = ∑_𝔮 ℓ_𝔮(J) ℓ_𝔯(𝔮 + (p))` for a nonzerodivisor `p` (Rémond 2001, proof of
  Prop. 3.2, §5).
* `logHeight_mul_le_cycleHeight`: **the point bound** used by Evertse's Roth lemma (J.-H. Evertse,
  *An explicit version of Faltings' Product theorem and an improvement of Roth's lemma*, Acta
  Arith. **73** (1995), §5, p. 247). If `V(J)` projects to a point `P` in the block `h`, then
  `h_{β + ε_h}(V(J)) ≥ d_β(V(J)) log H(P)`: the resultant form is `λ (u · P)^{d_β} g` up to a
  constant, and `u · P` has height at least `log H(P)`.

Heights of cycles (`MvPolynomial.cycleHeight`) are defined here from the heights of primes: the
height of index `β` of `V(J)` is `∑_𝔮 ℓ(K[X]_𝔮/J_𝔮) h_β(𝔮)`, over the minimal primes `𝔮` of `J`
of dimension `|β| - 1` with `H_𝔮 ≠ 0`. The polynomial height `h_m` of LNM 1752, Ch. 7, §3.2 is
also concrete (`MvPolynomial.bombieriLogHeight`, in `STForMathlib`): the maximum of the
coefficients at the finite places, and the norm `(∑_m |p_m|_v² / C(δ, m))^{1/2}` at the infinite
ones, with the multinomial coefficients `C(δ, m) = ∏_i δ_i! / ∏_s m_s!`
(`MvPolynomial.blockMultinomial`).

All heights are relative to `K`, in Mathlib's normalization (`Height.AdmissibleAbsValues`): they
are `[K : ℚ]` times Rémond's absolute heights, so that theirs satisfy `height_bot_single_le` with
`h(ℙ^n) = [K : ℚ] s_n` (with `[K : ℚ] = Height.totalWeight K`).

## Main definitions

* `MvPolynomial.stollNumber`: `s_n = ∑_{j ≤ n} ∑_{i ≤ j} 1/(2i)`.
* `MvPolynomial.components`, `MvPolynomial.primeMult`, `MvPolynomial.cycleHeight`: the components
  of dimension `d`, their multiplicities, and the heights of cycles.
* `MvPolynomial.MultiprojectiveHeight`: the interface.

## Main statements

* `MvPolynomial.cycleHeight_bot`: `h_β(ℙ) = h(⊥, β)`.
* `MvPolynomial.components_subset_of_le`, `MvPolynomial.cycleHeight_le_of_le`: a larger ideal of
  no larger dimension has fewer components and smaller heights.
* `MvPolynomial.cycleHeight_eq_of_forall_le`: the height of a `𝔭`-primary ideal is
  `ℓ_𝔭 · h_β(𝔭)`.
-/



open Finset Height Height.AdmissibleAbsValues

variable {σ ι K : Type*}

namespace MvPolynomial

/-- The Stoll number `s_n = ∑_{j=1}^{n} ∑_{i=1}^{j} 1/(2i)`, the height of `ℙ^n`. -/
noncomputable def stollNumber (n : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 n, ∑ i ∈ Icc 1 j, 1 / (2 * (i : ℝ))

section Cycles

variable [Finite σ] [DecidableEq ι] [Field K]

open Classical in
/-- The components of dimension `d` of `V(J)`: the minimal primes `𝔮` of `J` with `H_𝔮 ≠ 0` and
`deg H_𝔮 = d`. -/
noncomputable def components (b : σ → ι) (J : Ideal (MvPolynomial σ K)) (d : ℕ) :
    Finset (Ideal (MvPolynomial σ K)) :=
  (Ideal.finite_minimalPrimes_of_isNoetherianRing _ J).toFinset.filter
    fun 𝔮 ↦ hilbertPoly b 𝔮 ≠ 0 ∧ (hilbertPoly b 𝔮).totalDegree = d

open Classical in
/-- The multiplicity `ℓ(K[X]_𝔮 / J_𝔮)` of `𝔮` in `J`, as a natural number (`0` if `𝔮` is not
prime or the length is infinite). -/
noncomputable def primeMult (𝔮 J : Ideal (MvPolynomial σ K)) : ℕ :=
  if h : 𝔮.IsPrime then (@Ideal.localLength _ _ 𝔮 h J).toNat else 0

/-- **The height of a cycle.** For a function `h` on primes, the height of index `β` of `V(J)` is
`∑_𝔮 ℓ(K[X]_𝔮/J_𝔮) h(𝔮, β)`, over the components `𝔮` of dimension `|β| - 1`. -/
noncomputable def cycleHeight (b : σ → ι) (h : Ideal (MvPolynomial σ K) → (ι →₀ ℕ) → ℝ)
    (J : Ideal (MvPolynomial σ K)) (β : ι →₀ ℕ) : ℝ :=
  ∑ 𝔮 ∈ components b J (β.degree - 1), (primeMult 𝔮 J : ℝ) * h 𝔮 β

theorem mem_components {b : σ → ι} {J 𝔮 : Ideal (MvPolynomial σ K)} {d : ℕ} :
    𝔮 ∈ components b J d ↔
      𝔮 ∈ J.minimalPrimes ∧ hilbertPoly b 𝔮 ≠ 0 ∧ (hilbertPoly b 𝔮).totalDegree = d := by
  classical
  simp [components]

theorem components_top (b : σ → ι) (d : ℕ) :
    components b (⊤ : Ideal (MvPolynomial σ K)) d = ∅ :=
  eq_empty_of_forall_notMem fun _ h ↦ (mem_components.1 h).1.1.1.ne_top
    (top_le_iff.1 (mem_components.1 h).1.1.2)

omit [Finite σ] [DecidableEq ι] in
theorem primeMult_eq {𝔮 J : Ideal (MvPolynomial σ K)} [h : 𝔮.IsPrime] :
    primeMult 𝔮 J = (Ideal.localLength 𝔮 J).toNat := by
  simp [primeMult, h]

end Cycles

section Interface

variable [Fintype σ] [Fintype ι] [DecidableEq ι] [Field K] [AdmissibleAbsValues K]

/-- **A multiprojective height theory** on `ℙ^{n_1} × ⋯ × ℙ^{n_m}` over `K`, for the blocks of
variables `b`: heights `h_β(𝔮)` of multihomogeneous primes, with the properties of Rémond's
heights (LNM 1752, Ch. 7) that the product theorem uses. See the module docstring for the
sources. -/
structure MultiprojectiveHeight (b : σ → ι) where
  /-- The height `h_β(𝔮)` of index `β` (meaningful for `|β| = dim 𝔮 + 1`) of a prime. -/
  height : Ideal (MvPolynomial σ K) → (ι →₀ ℕ) → ℝ
  /-- Heights of varieties are nonnegative. -/
  height_nonneg : ∀ 𝔮 : Ideal (MvPolynomial σ K), 𝔮.IsPrime →
    𝔮.IsWeightedHomogeneous (multiWeight b) → hilbertPoly b 𝔮 ≠ 0 → ∀ β, 0 ≤ height 𝔮 β
  /-- A bound for the heights of `ℙ^n`, per unit of `[K : ℚ]`. For Rémond's heights it is the
  Stoll number `stollNumber n` (LNM 1752, Ch. 7, Cor. 2.4). -/
  botBound : ℕ → ℝ
  /-- The height of `ℙ` in the index `n + ε_l` is at most `[K : ℚ] botBound n_l`. -/
  height_bot_single_le : ∀ l : ι,
    height ⊥ (bottomType b + Finsupp.single l 1) ≤ totalWeight K * botBound (bottomType b l)
  /-- The other heights of `ℙ` vanish. -/
  height_bot_of_ne : ∀ β : ι →₀ ℕ, β.degree = (bottomType b).degree + 1 →
    (∀ l, β ≠ bottomType b + Finsupp.single l 1) → height ⊥ β = 0
  /-- **The arithmetic intersection inequality** (LNM 1752, Ch. 7, Thm 3.4 and Cor. 3.6, summed
  over the components). -/
  cycleHeight_sup_le : ∀ (J : Ideal (MvPolynomial σ K)) (p : MvPolynomial σ K) (δ : ι → ℕ),
    J.IsWeightedHomogeneous (multiWeight b) → IsWeightedHomogeneous (multiWeight b) p δ →
    J.colon {p} = J → ∀ β : ι →₀ ℕ, 1 ≤ β.degree → β.degree = (hilbertPoly b J).totalDegree →
    cycleHeight b height (J ⊔ Ideal.span {p}) β ≤
      ∑ i, (δ i : ℝ) * cycleHeight b height J (β + Finsupp.single i 1) +
        (multidegree b J β : ℝ) * bombieriLogHeight b p
  /-- **The point bound** (Evertse 1995, §5, p. 247): if `V(J)` projects to the point `P` in the
  block `h`, i.e. `J` contains the `P_s X_t - P_t X_s` (`b s = b t = h`), then
  `h_{β + ε_h}(V(J)) ≥ d_β(V(J)) log H(P)`. -/
  logHeight_mul_le_cycleHeight : ∀ (J : Ideal (MvPolynomial σ K)) (h : ι) (P : σ → K) (s₀ : σ),
    J.IsWeightedHomogeneous (multiWeight b) → b s₀ = h → P s₀ ≠ 0 →
    (∀ s t, b s = h → b t = h → C (P s) * X t - C (P t) * X s ∈ J) →
    ∀ β : ι →₀ ℕ, (hilbertPoly b J).totalDegree ≤ β.degree →
    (multidegree b J β : ℝ) * Height.logHeight (fun t : {t // b t = h} ↦ P t) ≤
      cycleHeight b height J (β + Finsupp.single h 1)

end Interface

section CycleLemmas

variable [Finite σ] [Finite ι] [DecidableEq ι] [Field K] {b : σ → ι}

/-- The only component of `ℙ` is `⊥`, with multiplicity `1`: `h_β(ℙ) = h(⊥, β)` for
`|β| = |n| + 1`. -/
theorem cycleHeight_bot (hb : Function.Surjective b) (h : Ideal (MvPolynomial σ K) → (ι →₀ ℕ) → ℝ)
    {β : ι →₀ ℕ} (hβ : β.degree = (bottomType b).degree + 1) :
    cycleHeight b h ⊥ β = h ⊥ β := by
  have := Fintype.ofFinite ι
  have hmin : (⊥ : Ideal (MvPolynomial σ K)).minimalPrimes = {⊥} :=
    Ideal.minimalPrimes_eq_subsingleton_self
  have hne : hilbertPoly (K := K) b ⊥ ≠ 0 := by
    intro h0
    have := multidegree_bot (K := K) hb (α := bottomType b) le_rfl
    rw [multidegree, h0] at this
    simp at this
  have hcomp : components b (⊥ : Ideal (MvPolynomial σ K)) (β.degree - 1) = {⊥} := by
    ext 𝔮
    rw [mem_components, hmin, Set.mem_singleton_iff, mem_singleton]
    constructor
    · exact fun h ↦ h.1
    · rintro rfl
      exact ⟨rfl, hne, by rw [totalDegree_hilbertPoly_bot hb, hβ, Nat.add_sub_cancel]⟩
  rw [cycleHeight, hcomp, sum_singleton, primeMult_eq, Ideal.localLength_self]
  simp


/-- The components of dimension `d` of a larger ideal `L ⊇ J` are components of `J`, when `V(J)`
has dimension at most `d`. -/
theorem components_subset_of_le (hb : Function.Surjective b) {J L : Ideal (MvPolynomial σ K)}
    (hJ : J.IsWeightedHomogeneous (multiWeight b)) (hL : L.IsWeightedHomogeneous (multiWeight b))
    (hJL : J ≤ L) {d : ℕ} (hd : (hilbertPoly b J).totalDegree ≤ d) :
    components b L d ⊆ components b J d := by
  intro 𝔮 h𝔮
  rw [mem_components] at h𝔮 ⊢
  obtain ⟨h𝔮L, hne, hdeg⟩ := h𝔮
  have := h𝔮L.1.1
  have h𝔮h := hL.of_mem_minimalPrimes h𝔮L
  refine ⟨⟨⟨this, hJL.trans h𝔮L.1.2⟩, fun 𝔮' h𝔮' h𝔮'𝔮 ↦ ?_⟩, hne, hdeg⟩
  have := h𝔮'.1
  obtain ⟨𝔮'', h𝔮'', h𝔮''𝔮'⟩ := Ideal.exists_minimalPrimes_le h𝔮'.2
  have := h𝔮''.1.1
  by_cases heq : 𝔮'' = 𝔮
  · exact heq ▸ h𝔮''𝔮'
  have hlt : 𝔮'' < 𝔮 := lt_of_le_of_ne (h𝔮''𝔮'.trans h𝔮'𝔮) heq
  have h1 := totalDegree_hilbertPoly_lt_of_lt hb (hJ.of_mem_minimalPrimes h𝔮'') h𝔮h hlt hne
  have h2 := totalDegree_hilbertPoly_le_of_le hb hJ (hJ.of_mem_minimalPrimes h𝔮'') h𝔮''.1.2
  omega

/-- **A larger ideal of no larger dimension has smaller heights**, for nonnegative heights of
primes: `h_β(L) ≤ h_β(J)` for multihomogeneous `J ≤ L` with `dim V(J) < |β|`. -/
theorem cycleHeight_le_of_le (hb : Function.Surjective b)
    {h : Ideal (MvPolynomial σ K) → (ι →₀ ℕ) → ℝ}
    (hnn : ∀ 𝔮 : Ideal (MvPolynomial σ K), 𝔮.IsPrime → 𝔮.IsWeightedHomogeneous (multiWeight b) →
      hilbertPoly b 𝔮 ≠ 0 → ∀ β, 0 ≤ h 𝔮 β)
    {J L : Ideal (MvPolynomial σ K)} (hJ : J.IsWeightedHomogeneous (multiWeight b))
    (hL : L.IsWeightedHomogeneous (multiWeight b)) (hJL : J ≤ L) {β : ι →₀ ℕ}
    (hβ : (hilbertPoly b J).totalDegree + 1 ≤ β.degree) :
    cycleHeight b h L β ≤ cycleHeight b h J β := by
  have hsub := components_subset_of_le hb hJ hL hJL (d := β.degree - 1) (by omega)
  have hnn' : ∀ 𝔮 ∈ components b J (β.degree - 1), 0 ≤ h 𝔮 β := by
    intro 𝔮 h𝔮
    rw [mem_components] at h𝔮
    exact hnn 𝔮 h𝔮.1.1.1 (hJ.of_mem_minimalPrimes h𝔮.1) h𝔮.2.1 β
  refine (sum_le_sum fun 𝔮 h𝔮 ↦ ?_).trans
    (sum_le_sum_of_subset_of_nonneg hsub fun 𝔮 h𝔮 _ ↦
      mul_nonneg (Nat.cast_nonneg _) (hnn' 𝔮 h𝔮))
  have h𝔮J := (mem_components.mp (hsub h𝔮)).1
  have := h𝔮J.1.1
  refine mul_le_mul_of_nonneg_right ?_ (hnn' 𝔮 (hsub h𝔮))
  rw [primeMult_eq, primeMult_eq, Nat.cast_le]
  exact ENat.toNat_le_toNat (Ideal.localLength_le_of_le hJL)
    (Ideal.localLength_ne_top_of_mem_minimalPrimes h𝔮J)

omit [Finite ι] in
/-- **The height of a `𝔭`-primary ideal.** If `J ≤ 𝔭` and every prime containing `J` contains `𝔭`,
then `h_β(J) = ℓ(K[X]_𝔭/J_𝔭) · h(𝔭, β)` for `|β| = dim 𝔭 + 1`. -/
theorem cycleHeight_eq_of_forall_le (h : Ideal (MvPolynomial σ K) → (ι →₀ ℕ) → ℝ)
    {J 𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime] (hJ𝔭 : J ≤ 𝔭)
    (hall : ∀ 𝔮 : Ideal (MvPolynomial σ K), 𝔮.IsPrime → J ≤ 𝔮 → 𝔭 ≤ 𝔮)
    (hne : hilbertPoly b 𝔭 ≠ 0) {β : ι →₀ ℕ} (hβ : (hilbertPoly b 𝔭).totalDegree + 1 = β.degree) :
    cycleHeight b h J β = (primeMult 𝔭 J : ℝ) * h 𝔭 β := by
  have hmin : J.minimalPrimes = {𝔭} := by
    ext 𝔮
    rw [Set.mem_singleton_iff]
    constructor
    · intro h𝔮
      exact le_antisymm (h𝔮.2 ⟨inferInstance, hJ𝔭⟩ (hall 𝔮 h𝔮.1.1 h𝔮.1.2))
        (hall 𝔮 h𝔮.1.1 h𝔮.1.2)
    · rintro rfl
      exact ⟨⟨inferInstance, hJ𝔭⟩, fun 𝔮' h𝔮' _ ↦ hall 𝔮' h𝔮'.1 h𝔮'.2⟩
  have hcomp : components b J (β.degree - 1) = {𝔭} := by
    ext 𝔮
    rw [mem_components, hmin, Set.mem_singleton_iff, mem_singleton]
    constructor
    · exact fun h ↦ h.1
    · rintro rfl
      exact ⟨rfl, hne, by omega⟩
  rw [cycleHeight, hcomp, sum_singleton]

end CycleLemmas

end MvPolynomial

end
end IntervalSource56

-- Upstream file STForMathlib/LinearAlgebra/SmallCombination.lean
section IntervalSource57
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.




/-!
# Small natural combinations avoiding finitely many subspaces

Over a field of characteristic `0`, let `v_r` (`r ∈ R`) be vectors and `W_t` (`t ∈ T`) subspaces,
none of which contains all the `v_r`. Then some combination `∑ a_r v_r` with natural coefficients
of total size `∑ a_r ≤ |T|` lies in none of the `W_t`
(`Submodule.exists_sum_nsmul_forall_notMem`).

This is G. Rémond, *Sur le théorème du produit*, J. Théor. Nombres Bordeaux **13** (2001),
Lemma 5.1, which chooses the polynomials of the excess Bézout inequality with small integer
coefficients, so that their heights are controlled. The proof here differs from Rémond's
induction on the dimension: for each `t` a linear form `λ_t` on `K^R` vanishes on the
combinations in `W_t` but not on all of `K^R`, and the Combinatorial Nullstellensatz
(`MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero`) finds a point of the simplex
`{a ∈ ℕ^R : ∑ a_r ≤ |T|}` where `∏_t λ_t`, of degree `|T|`, does not vanish.
-/



open Finset MvPolynomial

variable {K V R T : Type*} [Field K] [AddCommGroup V] [Module K V]

namespace Submodule

/-- **Rémond's Lemma 5.1.** Over a field of characteristic `0`, if no subspace `W t` contains all
the vectors `v r`, then a natural combination `∑ a_r v_r` with `∑ a_r ≤ |T|` lies in none of
them. -/
theorem exists_sum_nsmul_forall_notMem [CharZero K] [Fintype R] [Fintype T] (v : R → V)
    (W : T → Submodule K V) (h : ∀ t, ∃ r, v r ∉ W t) :
    ∃ a : R → ℕ, ∑ r, a r ≤ Fintype.card T ∧ ∀ t, ∑ r, a r • v r ∉ W t := by
  classical
  -- A linear form on `V ⧸ W t` that does not vanish at some `v r`.
  have hφ : ∀ t, ∃ φ : Module.Dual K (V ⧸ W t), ∃ r, φ ((W t).mkQ (v r)) ≠ 0 := by
    intro t
    obtain ⟨r, hr⟩ := h t
    have hne : (W t).mkQ (v r) ≠ 0 := by
      rwa [Ne, mkQ_apply, Quotient.mk_eq_zero]
    obtain ⟨φ, hφ⟩ := not_forall.mp ((Module.forall_dual_apply_eq_zero_iff K _).not.mpr hne)
    exact ⟨φ, r, hφ⟩
  choose φ r₀ hr₀ using hφ
  -- The linear polynomial `λ_t = ∑_r φ_t(v_r) X_r`, and its value at a point.
  set lam : T → MvPolynomial R K := fun t ↦ ∑ r, φ t ((W t).mkQ (v r)) • X r
  have heval : ∀ (x : R → K) t, eval x (lam t) = φ t ((W t).mkQ (∑ r, x r • v r)) := by
    intro x t
    simp [lam, map_sum, smul_eval, mul_comm]
  have hlam0 : ∀ t, lam t ≠ 0 := by
    intro t h0
    have := congrArg (fun p : MvPolynomial R K ↦ p.coeff (Finsupp.single (r₀ t) 1)) h0
    simp only [mkQ_apply, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul,
      Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, coeff_X,
      Finsupp.single_left_inj one_ne_zero, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq',
      mem_univ, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
      lam] at this
    exact hr₀ t this
  have hdeg : ∀ t, (lam t).totalDegree ≤ 1 := by
    intro t
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun r _ ↦ ?_)
    exact (totalDegree_smul_le _ _).trans (totalDegree_X _).le
  set F : MvPolynomial R K := ∏ t, lam t
  have hF0 : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ ↦ hlam0 t
  have hFdeg : F.totalDegree ≤ Fintype.card T := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ t, (lam t).totalDegree ≤ ∑ _t : T, 1 := sum_le_sum fun t _ ↦ hdeg t
      _ = Fintype.card T := by simp
  -- A monomial of top degree, and the Combinatorial Nullstellensatz on the box below it.
  obtain ⟨m, hm, hmdeg⟩ : ∃ m, F.coeff m ≠ 0 ∧ m.degree = F.totalDegree := by
    obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup F.support (support_nonempty.mpr hF0)
      (fun s ↦ s.sum fun _ e ↦ e)
    exact ⟨m, mem_support_iff.mp hm, hmeq.symm⟩
  set S : R → Finset K := fun r ↦ (range (m r + 1)).image (fun k : ℕ ↦ (k : K))
  have hS : ∀ r, m r < #(S r) := by
    intro r
    rw [card_image_of_injective _ Nat.cast_injective, card_range]
    exact Nat.lt_succ_self _
  obtain ⟨x, hxS, hx⟩ :=
    combinatorial_nullstellensatz_exists_eval_ne_zero F m hm hmdeg.symm S hS
  have hxa : ∀ r, ∃ k ≤ m r, x r = k := by
    intro r
    obtain ⟨k, hk, hkx⟩ := mem_image.mp (hxS r)
    exact ⟨k, Nat.lt_succ_iff.mp (mem_range.mp hk), hkx.symm⟩
  choose a ha hax using hxa
  refine ⟨a, ?_, fun t ht ↦ ?_⟩
  · calc ∑ r, a r ≤ ∑ r, m r := sum_le_sum fun r _ ↦ ha r
      _ = m.degree := by rw [Finsupp.degree_eq_sum]
      _ ≤ Fintype.card T := hmdeg ▸ hFdeg
  · apply hx
    rw [eval_prod]
    refine Finset.prod_eq_zero (mem_univ t) ?_
    rw [heval]
    have : ∑ r, x r • v r = ∑ r, a r • v r := by
      refine sum_congr rfl fun r _ ↦ ?_
      rw [hax r, Nat.cast_smul_eq_nsmul]
    rw [this, mkQ_apply, (Quotient.mk_eq_zero _).mpr ht, map_zero]

end Submodule

end
end IntervalSource57

-- Upstream file STForMathlib/RingTheory/MvPolynomial/Multiplicity.lean
section IntervalSource58
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/








-- Used only inside proofs.





/-!
# The multiplicity estimate of the product theorem

This file proves the multiplicity side of the product theorem, Rémond 2001 (*Sur le théorème du
produit*), Prop. 3.1 and Lemma 3.1, in one inequality between lengths and without Samuel
multiplicities.

Let `B = R[X_σ]`, let `𝔭` be a prime of `B`, and let `Q_1, …, Q_d ∈ 𝔭` and variables
`X_{v_1}, …, X_{v_d}` be such that `∂Q_β/∂X_{v_α} ∈ 𝔭` exactly when `α ≠ β`. Rémond obtains these
from the exact sequences of Kähler differentials, with `d = ht 𝔭`; they make the completion of
`B_𝔭` a power series ring in the `Q_α`. Give the direction `v_α` the weight `1/δ_α`. If every
`P ∈ I` vanishes at the generic point of `𝔭` to weighted order `> ε` in the directions `v_α`, then
for any `x_1, …, x_d ∈ I`
`ε^d ∏_α δ_α ≤ ℓ(B_𝔭/(x_1, …, x_d)B_𝔭)`.

With `d = ht 𝔭` this is Rémond's `e_{I B_𝔭}(B_𝔭) ≥ ε^{ht 𝔭} ∏ δ` combined with his Lemma 3.1
`e_{I B_𝔭}(B_𝔭) ≤ ℓ(B_𝔭/(x)B_𝔭)`, which is how the two are used.

## The Taylor map

The vanishing is expressed through the **Taylor map at the generic point of `𝔭`**,
`taylorAtPrime 𝔭 v : B → (B/𝔭)[Z_1, …, Z_d]`, `X_s ↦ (X_s mod 𝔭) + ∑_{v_α = s} Z_α`. This is a
ring homomorphism, so Leibniz rules come for free. The coefficient of `Z^μ` in
`taylorAtPrime 𝔭 v P` is the Hasse derivative `Δ^{v μ} P = ∂^{v μ} P / μ!` modulo `𝔭` (compare
`MvPolynomial.coeff_taylorAt` in `DiophantineApproximation.PolynomialIndex`, the translation to a
point of `R^σ`). Only degrees `≤ 1` are needed here:
the constant term is `P mod 𝔭` (`constantCoeff_taylorAtPrime`) and the coefficient of `Z_α` is
`∂P/∂X_{v_α} mod 𝔭` (`coeff_single_taylorAtPrime`). The hypothesis on `I` reads
`taylorAtPrime 𝔭 v (I) ⊆ (Z^μ : ∑ μ_α/δ_α > ε)`.

## The argument

* **Upper bound** (`Ideal.localLength_span_range_pow_le`): `ℓ(B_𝔭/(x)^n) ≤ C(n - 1 + d, d) ℓ`.
* **Lower bound.** `I^n` maps into the monomials of weight `> nε`. The monomials `Q^γ` with
  `∑ γ_α/δ_α ≤ nε`, taken in order of decreasing degree, form a chain with colon ideals in `𝔭`:
  the coefficient of `Z^γ` in `taylorAtPrime 𝔭 v (y Q^γ)` is `y ∏ (∂Q_α/∂X_{v_α})^{γ_α} ≠ 0`
  modulo `𝔭` for `y ∉ 𝔭`, and it vanishes on everything earlier in the chain
  (`card_le_localLength_comap_weightIdeal`). There are at least `C(K + d, d) ∏ δ_α` such `γ`,
  `K = ⌊nε⌋ - d` (`exists_finset_weight_le`).
* Comparing and letting `n → ∞` gives `ε^d ∏ δ_α ≤ ℓ` (`prod_mul_pow_le_localLength`).

Nothing uses the characteristic: in characteristic `0` Rémond's hypothesis `∂^κ P ∈ 𝔭` is the
same as the vanishing of the Hasse derivatives, and the characteristic enters only through the
existence of the `Q_α` (Kähler differentials), which is not formalized here.

## Main definitions

* `MvPolynomial.monomialSpan T`: the ideal spanned by the monomials with exponents in `T`.
* `MvPolynomial.degIdeal t`, `MvPolynomial.weightIdeal c a`: the monomials of degree `≥ t`, and
  of `c`-weight `> a`.
* `MvPolynomial.taylorAtPrime 𝔭 v`: the Taylor map at the generic point of `𝔭`.

## Main statements

* `MvPolynomial.card_le_localLength_comap_weightIdeal`: the chain bound.
* `MvPolynomial.prod_mul_pow_le_localLength`: `ε^d ∏ δ_α ≤ ℓ(B_𝔭/(x)B_𝔭)`.
-/



open Finset Set

namespace MvPolynomial

section MonomialIdeal

variable {τ S : Type*} [CommRing S]

/-- The ideal spanned by the monomials `Z^μ` with `μ ∈ T`. -/
noncomputable def monomialSpan (T : Set (τ →₀ ℕ)) : Ideal (MvPolynomial τ S) :=
  Ideal.span ((fun μ ↦ monomial μ (1 : S)) '' T)

theorem monomial_mem_monomialSpan {T : Set (τ →₀ ℕ)} {μ : τ →₀ ℕ} (hμ : μ ∈ T) (a : S) :
    monomial μ a ∈ (monomialSpan T : Ideal (MvPolynomial τ S)) := by
  have : monomial μ a = C a * monomial μ 1 := by rw [C_mul_monomial, mul_one]
  rw [this]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨μ, hμ, rfl⟩)

theorem monomialSpan_mul_le {T U V : Set (τ →₀ ℕ)} (h : ∀ μ ∈ T, ∀ ν ∈ U, μ + ν ∈ V) :
    monomialSpan T * monomialSpan U ≤ (monomialSpan V : Ideal (MvPolynomial τ S)) := by
  rw [monomialSpan, monomialSpan, Ideal.span_mul_span, Ideal.span_le]
  rintro _ ⟨_, ⟨μ, hμ, rfl⟩, _, ⟨ν, hν, rfl⟩, rfl⟩
  exact Ideal.subset_span ⟨μ + ν, h μ hμ ν hν, by simp [monomial_mul_monomial]⟩

theorem monomialSpan_mono {T U : Set (τ →₀ ℕ)} (h : T ⊆ U) :
    (monomialSpan T : Ideal (MvPolynomial τ S)) ≤ monomialSpan U :=
  Ideal.span_mono (image_mono h)

theorem coeff_eq_zero_of_mem_monomialSpan {T : Set (τ →₀ ℕ)} {F : MvPolynomial τ S}
    (hF : F ∈ monomialSpan T) {μ : τ →₀ ℕ} (hμ : ∀ ν ∈ T, ¬ ν ≤ μ) : F.coeff μ = 0 := by
  by_contra h
  obtain ⟨ν, hν, hle⟩ := mem_ideal_span_monomial_image.mp hF μ (mem_support_iff.mpr h)
  exact hμ ν hν hle

/-- The ideal of the monomials of degree `≥ t`, i.e. `(Z_1, …, Z_d)^t`. -/
noncomputable abbrev degIdeal (t : ℕ) : Ideal (MvPolynomial τ S) :=
  monomialSpan {μ | t ≤ μ.degree}

theorem degIdeal_mul_le (a b : ℕ) :
    degIdeal a * degIdeal b ≤ (degIdeal (a + b) : Ideal (MvPolynomial τ S)) :=
  monomialSpan_mul_le fun μ hμ ν hν ↦ by
    simp only [mem_ofPred_eq, map_add] at hμ hν ⊢
    omega

theorem degIdeal_anti {a b : ℕ} (h : a ≤ b) :
    (degIdeal b : Ideal (MvPolynomial τ S)) ≤ degIdeal a :=
  monomialSpan_mono fun _ hμ ↦ h.trans hμ

theorem degIdeal_zero : (degIdeal 0 : Ideal (MvPolynomial τ S)) = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← C_1, C_apply]
  exact monomial_mem_monomialSpan (by simp) 1

theorem sub_C_constantCoeff_mem_degIdeal_one (F : MvPolynomial τ S) :
    F - C (constantCoeff F) ∈ (degIdeal 1 : Ideal (MvPolynomial τ S)) := by
  classical
  refine mem_ideal_span_monomial_image.mpr fun μ hμ ↦ ⟨μ, ?_, le_rfl⟩
  rw [mem_ofPred_eq, Nat.one_le_iff_ne_zero]
  intro h0
  rw [(Finsupp.degree_eq_zero_iff μ).mp h0, mem_support_iff, coeff_sub, coeff_zero_C,
    ← constantCoeff_eq, sub_self] at hμ
  exact hμ rfl

theorem mem_degIdeal_one_of_constantCoeff {F : MvPolynomial τ S} (hF : constantCoeff F = 0) :
    F ∈ (degIdeal 1 : Ideal (MvPolynomial τ S)) := by
  simpa [hF] using sub_C_constantCoeff_mem_degIdeal_one F

/-- A nonzero exponent of degree `≤ 1` is a unit vector. -/
theorem eq_single_of_degree_le_one {μ : τ →₀ ℕ} (h : μ.degree ≤ 1) (h0 : μ ≠ 0) :
    ∃ β, μ = Finsupp.single β 1 := by
  obtain ⟨β, hβ⟩ := Finsupp.ne_iff.mp h0
  refine ⟨β, ?_⟩
  have hle : Finsupp.single β 1 ≤ μ := by
    intro i
    by_cases hi : i = β
    · subst hi
      simp only [Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at hβ ⊢
      omega
    · simp [Finsupp.single_eq_of_ne hi]
  have hdeg : (μ - Finsupp.single β 1).degree = 0 := by
    have := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
    rw [map_add, Finsupp.degree_single] at this
    omega
  rw [Finsupp.degree_eq_zero_iff, tsub_eq_zero_iff_le] at hdeg
  exact le_antisymm hdeg hle

/-- A polynomial with no constant term whose linear part is `u Z_α` agrees with `u Z_α` up to
degree `≥ 2`. -/
theorem sub_C_mul_X_mem_degIdeal_two [DecidableEq τ] {F : MvPolynomial τ S} {α : τ} {u : S}
    (h0 : constantCoeff F = 0)
    (h1 : ∀ β, F.coeff (Finsupp.single β 1) = if β = α then u else 0) :
    F - C u * X α ∈ (degIdeal 2 : Ideal (MvPolynomial τ S)) := by
  refine mem_ideal_span_monomial_image.mpr fun μ hμ ↦ ⟨μ, ?_, le_rfl⟩
  rw [mem_ofPred_eq]
  by_contra hlt
  rw [mem_support_iff] at hμ
  apply hμ
  by_cases hμ0 : μ = 0
  · subst hμ0
    rw [coeff_sub, ← constantCoeff_eq, h0, ← constantCoeff_eq]
    simp
  · obtain ⟨β, rfl⟩ := eq_single_of_degree_le_one (by omega) hμ0
    rw [coeff_sub, h1, coeff_C_mul, coeff_X]
    by_cases hβ : β = α
    · subst hβ
      simp
    · simp [hβ, Finsupp.single_left_inj one_ne_zero, Ne.symm hβ]

/-- `A` and `B` agree to order `t`: both lie in `(Z)^t` and their difference in `(Z)^{t+1}`. -/
def AgreeToOrder (t : ℕ) (A B : MvPolynomial τ S) : Prop :=
  A ∈ (degIdeal t : Ideal (MvPolynomial τ S)) ∧ B ∈ (degIdeal t : Ideal (MvPolynomial τ S)) ∧
    A - B ∈ (degIdeal (t + 1) : Ideal (MvPolynomial τ S))

theorem AgreeToOrder.mul {a b : ℕ} {A B A' B' : MvPolynomial τ S} (h : AgreeToOrder a A B)
    (h' : AgreeToOrder b A' B') : AgreeToOrder (a + b) (A * A') (B * B') := by
  refine ⟨degIdeal_mul_le a b (Ideal.mul_mem_mul h.1 h'.1),
    degIdeal_mul_le a b (Ideal.mul_mem_mul h.2.1 h'.2.1), ?_⟩
  have : A * A' - B * B' = A * (A' - B') + (A - B) * B' := by ring
  rw [this]
  refine Ideal.add_mem _ ?_ ?_
  · have := degIdeal_mul_le (S := S) a (b + 1) (Ideal.mul_mem_mul h.1 h'.2.2)
    rwa [← add_assoc] at this
  · have := degIdeal_mul_le (S := S) (a + 1) b (Ideal.mul_mem_mul h.2.2 h'.2.1)
    rwa [add_right_comm] at this

theorem AgreeToOrder.pow {a : ℕ} {A B : MvPolynomial τ S} (h : AgreeToOrder a A B) (n : ℕ) :
    AgreeToOrder (n * a) (A ^ n) (B ^ n) := by
  induction n with
  | zero =>
    simp only [zero_mul, pow_zero]
    exact ⟨by simp [degIdeal_zero], by simp [degIdeal_zero], by simp⟩
  | succ n ih =>
    rw [pow_succ, pow_succ, add_mul, one_mul]
    exact ih.mul h

theorem AgreeToOrder.prod {ι : Type*} (s : Finset ι) {t : ι → ℕ} {A B : ι → MvPolynomial τ S}
    (h : ∀ i ∈ s, AgreeToOrder (t i) (A i) (B i)) :
    AgreeToOrder (∑ i ∈ s, t i) (∏ i ∈ s, A i) (∏ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨by simp [degIdeal_zero], by simp [degIdeal_zero], by simp⟩
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, prod_insert hi]
    exact (h i (mem_insert_self i s)).mul (ih fun j hj ↦ h j (mem_insert_of_mem hj))

/-- The largest ideal on which the coefficient of `Z^γ` vanishes. -/
noncomputable def annCoeff (γ : τ →₀ ℕ) : Ideal (MvPolynomial τ S) where
  carrier := {H | ∀ G, (G * H).coeff γ = 0}
  add_mem' {a b} ha hb G := by
    rw [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb, add_zero]
  zero_mem' G := by simp
  smul_mem' c H hH G := by rw [smul_eq_mul, ← mul_assoc]; exact hH _

theorem coeff_eq_zero_of_mem_annCoeff {γ : τ →₀ ℕ} {H : MvPolynomial τ S}
    (hH : H ∈ (annCoeff γ : Ideal (MvPolynomial τ S))) : H.coeff γ = 0 := by
  simpa using (hH : ∀ G, (G * H).coeff γ = 0) 1

theorem monomialSpan_le_annCoeff {T : Set (τ →₀ ℕ)} {γ : τ →₀ ℕ} (h : ∀ ν ∈ T, ¬ ν ≤ γ) :
    (monomialSpan T : Ideal (MvPolynomial τ S)) ≤ annCoeff γ := fun _ hH ↦ by
  change ∀ G, _
  exact fun G ↦ coeff_eq_zero_of_mem_monomialSpan (Ideal.mul_mem_left _ G hH) h

theorem degIdeal_le_annCoeff {t : ℕ} {γ : τ →₀ ℕ} (h : γ.degree < t) :
    (degIdeal t : Ideal (MvPolynomial τ S)) ≤ annCoeff γ :=
  monomialSpan_le_annCoeff fun ν hν hle ↦ by
    have := Finsupp.degree_mono hle
    simp only [mem_ofPred_eq] at hν
    omega

theorem monomial_mem_annCoeff {γ μ : τ →₀ ℕ} (h : ¬ μ ≤ γ) (a : S) :
    monomial μ a ∈ (annCoeff γ : Ideal (MvPolynomial τ S)) := by
  change ∀ G, _
  intro G
  simp [coeff_mul_monomial', h]

/-- The ideal of the monomials of weight `> a` for the weights `c`. -/
noncomputable abbrev weightIdeal (c : τ → ℝ) (a : ℝ) : Ideal (MvPolynomial τ S) :=
  monomialSpan {μ | a < Finsupp.weight c μ}

theorem weightIdeal_mul_le (c : τ → ℝ) (a b : ℝ) :
    weightIdeal c a * weightIdeal c b ≤ (weightIdeal c (a + b) : Ideal (MvPolynomial τ S)) :=
  monomialSpan_mul_le fun μ hμ ν hν ↦ by
    simp only [mem_ofPred_eq, map_add] at hμ hν ⊢
    linarith

theorem weight_mono_of_nonneg {c : τ → ℝ} (hc : ∀ i, 0 ≤ c i) {μ ν : τ →₀ ℕ} (h : μ ≤ ν) :
    Finsupp.weight c μ ≤ Finsupp.weight c ν := by
  rw [← tsub_add_cancel_of_le h, map_add, le_add_iff_nonneg_left, Finsupp.weight_apply]
  exact Finsupp.sum_nonneg fun i _ ↦ smul_nonneg (Nat.zero_le _) (hc i)

theorem weightIdeal_le_annCoeff {c : τ → ℝ} (hc : ∀ i, 0 ≤ c i) {a : ℝ} {γ : τ →₀ ℕ}
    (h : Finsupp.weight c γ ≤ a) :
    (weightIdeal c a : Ideal (MvPolynomial τ S)) ≤ annCoeff γ :=
  monomialSpan_le_annCoeff fun ν hν hle ↦ by
    have := weight_mono_of_nonneg hc hle
    simp only [mem_ofPred_eq] at hν
    linarith

theorem pow_succ_le_weightIdeal (c : τ → ℝ) {a : ℝ} {J : Ideal (MvPolynomial τ S)}
    (hJ : J ≤ weightIdeal c a) (n : ℕ) : J ^ (n + 1) ≤ weightIdeal c ((n + 1) * a) := by
  induction n with
  | zero => simpa using hJ
  | succ n ih =>
    rw [pow_succ]
    refine (Ideal.mul_mono ih hJ).trans ((weightIdeal_mul_le c _ _).trans ?_)
    refine monomialSpan_mono fun μ hμ ↦ ?_
    simp only [mem_ofPred_eq, Nat.cast_add, Nat.cast_one] at hμ ⊢
    linarith

end MonomialIdeal

section Taylor

variable {σ R : Type*} [CommRing R] [DecidableEq σ] {d : ℕ}

/-- **The Taylor map at the generic point of `𝔭`** in the directions `v_1, …, v_d`:
`X_s ↦ (X_s mod 𝔭) + ∑_{v_α = s} Z_α`, into polynomials in `Z_1, …, Z_d` over `B/𝔭`. The
coefficient of `Z^μ` in the image of `P` is the Hasse derivative `Δ^{v μ} P` modulo `𝔭`. -/
noncomputable def taylorAtPrime (𝔭 : Ideal (MvPolynomial σ R)) (v : Fin d → σ) :
    MvPolynomial σ R →ₐ[R] MvPolynomial (Fin d) (MvPolynomial σ R ⧸ 𝔭) :=
  aeval fun s ↦ C (Ideal.Quotient.mk 𝔭 (X s)) + ∑ α with v α = s, X α

variable (𝔭 : Ideal (MvPolynomial σ R)) (v : Fin d → σ)

theorem taylorAtPrime_X (s : σ) :
    taylorAtPrime 𝔭 v (X s) = C (Ideal.Quotient.mk 𝔭 (X s)) + ∑ α with v α = s, X α :=
  aeval_X _ _

/-- The constant term of the Taylor map is reduction modulo `𝔭`. -/
theorem constantCoeff_taylorAtPrime (P : MvPolynomial σ R) :
    constantCoeff (taylorAtPrime 𝔭 v P) = Ideal.Quotient.mk 𝔭 P := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [taylorAtPrime, aeval_C, MvPolynomial.algebraMap_apply, constantCoeff_C]
    rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p s hp =>
    rw [map_mul, map_mul, hp, taylorAtPrime_X, map_add, constantCoeff_C, map_sum]
    simp

omit [DecidableEq σ] in
theorem coeff_single_one_mul (α : Fin d) (F G : MvPolynomial (Fin d) (MvPolynomial σ R ⧸ 𝔭)) :
    (F * G).coeff (Finsupp.single α 1) =
      constantCoeff F * G.coeff (Finsupp.single α 1) +
        F.coeff (Finsupp.single α 1) * constantCoeff G := by
  rw [coeff_mul, Finsupp.antidiagonal_single, sum_map]
  simp [Finset.Nat.antidiagonal_succ, constantCoeff_eq]

/-- The linear part of the Taylor map is the gradient modulo `𝔭`. -/
theorem coeff_single_taylorAtPrime (α : Fin d) (P : MvPolynomial σ R) :
    (taylorAtPrime 𝔭 v P).coeff (Finsupp.single α 1) =
      Ideal.Quotient.mk 𝔭 (pderiv (v α) P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [taylorAtPrime, aeval_C, MvPolynomial.algebraMap_apply,
      coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero), pderiv_C, map_zero]
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, map_add, map_add]
  | mul_X p s hp =>
    rw [show taylorAtPrime 𝔭 v (p * X s) = taylorAtPrime 𝔭 v p * taylorAtPrime 𝔭 v (X s) from
        map_mul _ _ _, coeff_single_one_mul, hp, constantCoeff_taylorAtPrime,
      constantCoeff_taylorAtPrime, taylorAtPrime_X, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply,
      coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero), zero_add, coeff_sum,
      Derivation.leibniz, pderiv_X]
    simp only [coeff_X, Finsupp.single_left_inj one_ne_zero, sum_ite_eq', mem_filter,
      smul_eq_mul, map_add, map_mul, Pi.single_apply]
    by_cases h : v α = s
    · subst h
      simp [mul_comm]
    · simp [h, Ne.symm h, mul_comm]

variable {𝔭 v}

/-- `taylorAtPrime 𝔭 v (Q)` agrees with `u Z_α` to first order, where `u = ∂Q/∂X_{v_α} mod 𝔭`,
when `Q ∈ 𝔭` and `∂Q/∂X_{v_β} ∈ 𝔭` for `β ≠ α`. -/
theorem agreeToOrder_taylorAtPrime {Q : MvPolynomial σ R} {α : Fin d} (hQ : Q ∈ 𝔭)
    (hoff : ∀ β, β ≠ α → pderiv (v β) Q ∈ 𝔭) :
    AgreeToOrder 1 (taylorAtPrime 𝔭 v Q)
      (C (Ideal.Quotient.mk 𝔭 (pderiv (v α) Q)) * X α) := by
  refine ⟨mem_degIdeal_one_of_constantCoeff ?_, ?_, sub_C_mul_X_mem_degIdeal_two ?_ fun β ↦ ?_⟩
  · rw [constantCoeff_taylorAtPrime, Ideal.Quotient.eq_zero_iff_mem]
    exact hQ
  · rw [X, C_mul_monomial, mul_one]
    exact monomial_mem_monomialSpan (by simp) _
  · rw [constantCoeff_taylorAtPrime, Ideal.Quotient.eq_zero_iff_mem]
    exact hQ
  · rw [coeff_single_taylorAtPrime]
    split_ifs with h
    · rw [h]
    · rw [Ideal.Quotient.eq_zero_iff_mem]
      exact hoff β h

end Taylor

section Chain

variable {σ R : Type*} [CommRing R] [DecidableEq σ] {d : ℕ}
  {𝔭 : Ideal (MvPolynomial σ R)} [𝔭.IsPrime] {v : Fin d → σ} {Q : Fin d → MvPolynomial σ R}

omit [𝔭.IsPrime] in
/-- The image of a monomial `Q^γ` agrees with `(∏ u_α^{γ_α}) Z^γ` to order `|γ|`, where
`u_α = ∂Q_α/∂X_{v_α} mod 𝔭`. -/
theorem agreeToOrder_taylorAtPrime_prod (hQ : ∀ α, Q α ∈ 𝔭)
    (hoff : ∀ α β, α ≠ β → pderiv (v α) (Q β) ∈ 𝔭) (γ : Fin d →₀ ℕ) :
    AgreeToOrder γ.degree (taylorAtPrime 𝔭 v (∏ α, Q α ^ γ α))
      (C (∏ α, Ideal.Quotient.mk 𝔭 (pderiv (v α) (Q α)) ^ γ α) * monomial γ 1) := by
  have h := AgreeToOrder.prod (univ : Finset (Fin d)) (t := fun α ↦ γ α * 1)
    (A := fun α ↦ taylorAtPrime 𝔭 v (Q α) ^ γ α)
    (B := fun α ↦ (C (Ideal.Quotient.mk 𝔭 (pderiv (v α) (Q α))) * X α) ^ γ α)
    fun α _ ↦ (agreeToOrder_taylorAtPrime (hQ α) fun β hβ ↦ hoff β α hβ).pow (γ α)
  simp only [mul_one] at h
  rw [Finsupp.degree_eq_sum, map_prod]
  simp only [map_pow]
  convert h using 2
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, map_prod,
    ← prod_mul_distrib]
  simp only [map_pow, mul_pow]

theorem eq_of_le_of_degree_le {τ : Type*} {μ ν : τ →₀ ℕ} (h : μ ≤ ν) (hd : ν.degree ≤ μ.degree) :
    μ = ν := by
  have := congrArg Finsupp.degree (tsub_add_cancel_of_le h)
  rw [map_add] at this
  have h0 : (ν - μ).degree = 0 := by omega
  rw [Finsupp.degree_eq_zero_iff, tsub_eq_zero_iff_le] at h0
  exact le_antisymm h h0

/-- **The chain bound.** Suppose `Q_α ∈ 𝔭`, with `∂Q_β/∂X_{v_α} ∈ 𝔭` exactly when `α ≠ β`. For
nonnegative weights `c` and any finite set `T` of exponents of weight `≤ N`, the ideal of the
polynomials whose Taylor expansion at `𝔭` has only terms of weight `> N` has localized length
`≥ #T`. -/
theorem card_le_localLength_comap_weightIdeal (hQ : ∀ α, Q α ∈ 𝔭)
    (hoff : ∀ α β, α ≠ β → pderiv (v α) (Q β) ∈ 𝔭) (hdiag : ∀ α, pderiv (v α) (Q α) ∉ 𝔭)
    {c : Fin d → ℝ} (hc : ∀ α, 0 ≤ c α) {N : ℝ} (T : Finset (Fin d →₀ ℕ))
    (hT : ∀ γ ∈ T, Finsupp.weight c γ ≤ N) :
    (T.card : ℕ∞) ≤ Ideal.localLength 𝔭 ((weightIdeal c N).comap (taylorAtPrime 𝔭 v)) := by
  classical
  set Ψ := taylorAtPrime 𝔭 v
  set u : Fin d → MvPolynomial σ R ⧸ 𝔭 := fun α ↦ Ideal.Quotient.mk 𝔭 (pderiv (v α) (Q α))
  set l := T.toList.mergeSort fun a b ↦ decide (b.degree ≤ a.degree)
  have hperm : l.Perm T.toList := List.mergeSort_perm _ _
  have hsort : l.Pairwise fun a b ↦ decide (b.degree ≤ a.degree) := List.pairwise_mergeSort
    (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at *; omega)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  have hnodup : l.Nodup := hperm.nodup_iff.mpr (nodup_toList T)
  have hlen : l.length = T.card := hperm.length_eq.trans (length_toList T)
  have hmem : ∀ k (hk : k < l.length), l[k] ∈ T := fun k hk ↦
    mem_toList.mp (hperm.mem_iff.mp (List.getElem_mem hk))
  let f : ℕ → MvPolynomial σ R := fun k ↦ ∏ α, Q α ^ (l.getD k 0) α
  rw [← hlen]
  refine Ideal.le_localLength_of_colon_le _ f l.length fun k hk y hy ↦ ?_
  by_contra hy𝔭
  set γ := l[k]
  have hfk : f k = ∏ α, Q α ^ γ α := by
    simp [f, γ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  -- Everything before `f k` in the chain lies in the ideal where the coefficient of `Z^γ`
  -- vanishes.
  have hZ : (weightIdeal c N).comap Ψ ⊔ Ideal.span (f '' Set.Iio k) ≤
      (annCoeff γ).comap Ψ := by
    refine sup_le (Ideal.comap_mono (weightIdeal_le_annCoeff hc (hT γ (hmem k hk))))
      (Ideal.span_le.mpr ?_)
    rintro _ ⟨j, hj, rfl⟩
    have hjk : j < l.length := (Set.mem_Iio.mp hj).trans hk
    have hj' : f j = ∏ α, Q α ^ l[j] α := by
      simp [f, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjk]
    have hdeg : γ.degree ≤ (l[j]).degree := by
      have := List.pairwise_iff_getElem.mp hsort j k hjk hk (Set.mem_Iio.mp hj)
      simpa using this
    have hne : l[j] ≠ γ := fun h ↦ (Set.mem_Iio.mp hj).ne
      ((List.Nodup.getElem_inj_iff hnodup).mp h)
    obtain ⟨-, -, hdiff⟩ := agreeToOrder_taylorAtPrime_prod hQ hoff l[j]
    rw [SetLike.mem_coe, Ideal.mem_comap, hj']
    have hsplit : Ψ (∏ α, Q α ^ l[j] α) =
        (Ψ (∏ α, Q α ^ l[j] α) - C (∏ α, u α ^ l[j] α) * monomial l[j] 1) +
          monomial l[j] (∏ α, u α ^ l[j] α) := by
      rw [C_mul_monomial, mul_one, sub_add_cancel]
    rw [hsplit]
    refine Ideal.add_mem _ (degIdeal_le_annCoeff (t := (l[j]).degree + 1) (by omega) hdiff)
      (monomial_mem_annCoeff (fun hle ↦ hne (eq_of_le_of_degree_le hle hdeg)) _)
  have hyf := hZ (Submodule.mem_colon_singleton.mp hy)
  rw [Ideal.mem_comap, smul_eq_mul, map_mul, hfk] at hyf
  have hcoeff := coeff_eq_zero_of_mem_annCoeff hyf
  -- On the other hand the coefficient of `Z^γ` in `Ψ (y Q^γ)` is `y ∏ u^γ ≠ 0` modulo `𝔭`.
  obtain ⟨hΨ, -, hdiff⟩ := agreeToOrder_taylorAtPrime_prod hQ hoff γ
  have hsplit : Ψ y * Ψ (∏ α, Q α ^ γ α) =
      C (Ideal.Quotient.mk 𝔭 y) * (C (∏ α, u α ^ γ α) * monomial γ 1) +
        (C (Ideal.Quotient.mk 𝔭 y) *
            (Ψ (∏ α, Q α ^ γ α) - C (∏ α, u α ^ γ α) * monomial γ 1) +
          (Ψ y - C (constantCoeff (Ψ y))) * Ψ (∏ α, Q α ^ γ α)) := by
    rw [constantCoeff_taylorAtPrime]
    ring
  have hrest : C (Ideal.Quotient.mk 𝔭 y) *
        (Ψ (∏ α, Q α ^ γ α) - C (∏ α, u α ^ γ α) * monomial γ 1) +
      (Ψ y - C (constantCoeff (Ψ y))) * Ψ (∏ α, Q α ^ γ α) ∈
        (degIdeal (γ.degree + 1) : Ideal (MvPolynomial (Fin d) (MvPolynomial σ R ⧸ 𝔭))) := by
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ hdiff) ?_
    have := degIdeal_mul_le (S := MvPolynomial σ R ⧸ 𝔭) 1 γ.degree
      (Ideal.mul_mem_mul (sub_C_constantCoeff_mem_degIdeal_one (Ψ y)) hΨ)
    rwa [add_comm] at this
  rw [hsplit, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_eq_zero_of_mem_annCoeff
    (degIdeal_le_annCoeff (Nat.lt_succ_self _) hrest), add_zero, ← mul_assoc, ← map_mul,
    coeff_C_mul, coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one] at hcoeff
  refine mul_ne_zero ?_ (prod_ne_zero_iff.mpr fun α _ ↦ pow_ne_zero _ ?_) hcoeff
  · rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  · rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact hdiag α

end Chain

section Count

/-- **Counting exponents of bounded weight.** For positive integers `δ_α` there are at least
`C(K + d, d) ∏ δ_α` exponents `γ ∈ ℕ^d` with `∑ γ_α/δ_α ≤ K + d`: write `γ_α = δ_α q_α + r_α`
with `|q| ≤ K` and `0 ≤ r_α < δ_α`. -/
theorem exists_finset_weight_le {d : ℕ} (δ : Fin d → ℕ) (hδ : ∀ α, 0 < δ α) (K : ℕ) :
    ∃ T : Finset (Fin d →₀ ℕ), T.card = (K + d).choose d * ∏ α, δ α ∧
      ∀ γ ∈ T, Finsupp.weight (fun α ↦ ((δ α : ℝ))⁻¹) γ ≤ K + d := by
  classical
  let M : Finset (Multiset (Fin d)) := (range (K + 1)).biUnion fun i ↦
    (univ : Finset (Sym (Fin d) i)).map ⟨fun m ↦ m.1, Sym.coe_injective⟩
  have hM : ∀ m ∈ M, Multiset.card m ≤ K := by
    intro m hm
    simp only [M, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map, Finset.mem_univ,
      true_and] at hm
    obtain ⟨i, hi, s, rfl⟩ := hm
    change Multiset.card s.1 ≤ K
    rw [s.2]
    omega
  have hMcard : M.card = (K + d).choose d := by
    rw [card_biUnion]
    · simp only [card_map, card_univ, Sym.card_sym_eq_multichoose, Fintype.card_fin]
      exact Nat.sum_range_multichoose K d
    · intro i _ j _ hij
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro m hi hj
      simp only [Finset.mem_map, Finset.mem_univ, true_and] at hi hj
      obtain ⟨s, rfl⟩ := hi
      obtain ⟨t, ht⟩ := hj
      have : Multiset.card t.1 = Multiset.card s.1 := congrArg Multiset.card ht
      rw [s.2, t.2] at this
      exact hij this.symm
  let g : Multiset (Fin d) × (Fin d → ℕ) → Fin d →₀ ℕ := fun p ↦
    Finsupp.equivFunOnFinite.symm fun α ↦ δ α * p.1.count α + p.2 α
  let D := M ×ˢ Fintype.piFinset fun α ↦ range (δ α)
  refine ⟨D.image g, ?_, ?_⟩
  · rw [card_image_of_injOn, card_product, hMcard, Fintype.card_piFinset]
    · simp
    rintro ⟨m, r⟩ hmr ⟨m', r'⟩ hmr' h
    simp only [D, coe_product, Set.mem_prod, mem_coe, Fintype.mem_piFinset, Finset.mem_range]
      at hmr hmr'
    have hα : ∀ α, δ α * m.count α + r α = δ α * m'.count α + r' α := fun α ↦ by
      simpa [g] using congrArg (· α) h
    have hdiv : ∀ α, m.count α = m'.count α ∧ r α = r' α := fun α ↦ by
      have h1 := congrArg (· / δ α) (hα α)
      have h2 := congrArg (· % δ α) (hα α)
      simp only [Nat.mul_add_div (hδ α), Nat.div_eq_of_lt (hmr.2 α),
        Nat.div_eq_of_lt (hmr'.2 α), Nat.mul_add_mod, Nat.mod_eq_of_lt (hmr.2 α),
        Nat.mod_eq_of_lt (hmr'.2 α), add_zero] at h1 h2
      exact ⟨h1, h2⟩
    simp only [Prod.mk.injEq]
    exact ⟨Multiset.ext.mpr fun α ↦ (hdiv α).1, funext fun α ↦ (hdiv α).2⟩
  · simp only [Finset.mem_image, Prod.exists]
    rintro _ ⟨m, r, hmr, rfl⟩
    simp only [D, mem_product, Fintype.mem_piFinset, Finset.mem_range] at hmr
    rw [Finsupp.weight_eq_sum]
    have hterm : ∀ α, (g (m, r)) α • ((δ α : ℝ))⁻¹ ≤ m.count α + 1 := fun α ↦ by
      have hδα : (0 : ℝ) < δ α := Nat.cast_pos.mpr (hδ α)
      have e : ((g (m, r) α : ℕ) : ℝ) = δ α * m.count α + r α := by simp [g]
      have h2 : (r α : ℝ) * (δ α : ℝ)⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ hδα, one_mul]
        exact_mod_cast (hmr.2 α).le
      rw [nsmul_eq_mul, e, add_mul, mul_comm (δ α : ℝ), mul_assoc, mul_inv_cancel₀ hδα.ne',
        mul_one]
      exact add_le_add_right h2 _
    refine (sum_le_sum fun α _ ↦ hterm α).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hsum : ∑ α, (m.count α : ℝ) = Multiset.card m := by
      rw [← Nat.cast_sum, Multiset.sum_count_eq_card (fun a _ ↦ mem_univ a)]
    rw [hsum]
    have := hM m hmr.1
    linarith [(Nat.cast_le (α := ℝ)).mpr this]

end Count

section Main

variable {σ R : Type*} [CommRing R] [DecidableEq σ] {d : ℕ}
  {𝔭 : Ideal (MvPolynomial σ R)} [𝔭.IsPrime] {v : Fin d → σ} {Q : Fin d → MvPolynomial σ R}

/-- **The multiplicity estimate** (Rémond 2001, Prop. 3.1 with Lemma 3.1). Let `Q_α ∈ 𝔭` with
`∂Q_β/∂X_{v_α} ∈ 𝔭` exactly when `α ≠ β`, and give the direction `v_α` the weight `1/δ_α`. If the
Taylor expansion at `𝔭` of every element of `I` has only terms of weight `> ε`, then for any
`x_1, …, x_d ∈ I`, `ε^d ∏_α δ_α ≤ ℓ(B_𝔭/(x_1, …, x_d)B_𝔭)`. -/
theorem prod_mul_pow_le_localLength (hQ : ∀ α, Q α ∈ 𝔭)
    (hoff : ∀ α β, α ≠ β → pderiv (v α) (Q β) ∈ 𝔭) (hdiag : ∀ α, pderiv (v α) (Q α) ∉ 𝔭)
    {δ : Fin d → ℕ} (hδ : ∀ α, 0 < δ α) {ε : ℝ} (hε : 0 < ε) {I : Ideal (MvPolynomial σ R)}
    (hI : I ≤ (weightIdeal (fun α ↦ ((δ α : ℝ))⁻¹) ε).comap (taylorAtPrime 𝔭 v))
    {x : Fin d → MvPolynomial σ R} (hx : ∀ α, x α ∈ I) {ℓ : ℕ}
    (hℓ : Ideal.localLength 𝔭 (Ideal.span (Set.range x)) = ℓ) :
    (∏ α, (δ α : ℝ)) * ε ^ d ≤ ℓ := by
  set c : Fin d → ℝ := fun α ↦ ((δ α : ℝ))⁻¹
  have hc : ∀ α, 0 ≤ c α := fun α ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
  -- The comparison for one exponent `n + 1` with `d ≤ (n + 1) ε`.
  have key : ∀ n : ℕ, (d : ℝ) ≤ (n + 1) * ε →
      (∏ α, (δ α : ℝ)) * ((n + 1) * ε - d) ^ d ≤ ℓ * ((n : ℝ) + d) ^ d := by
    intro n hn
    set N : ℝ := (n + 1) * ε
    have hfloor : d ≤ ⌊N⌋₊ := Nat.le_floor hn
    obtain ⟨T, hTcard, hTw⟩ := exists_finset_weight_le δ hδ (⌊N⌋₊ - d)
    have hTw' : ∀ γ ∈ T, Finsupp.weight c γ ≤ N := fun γ hγ ↦ by
      refine (hTw γ hγ).trans ?_
      rw [← Nat.cast_add, Nat.sub_add_cancel hfloor]
      exact Nat.floor_le (mul_nonneg (by positivity) hε.le)
    have hchain := card_le_localLength_comap_weightIdeal hQ hoff hdiag hc T hTw'
    have hpow : I ^ (n + 1) ≤ (weightIdeal c N).comap (taylorAtPrime 𝔭 v) := by
      have := pow_succ_le_weightIdeal c (Ideal.map_le_iff_le_comap.mpr hI) n
      rw [← Ideal.map_pow] at this
      exact Ideal.map_le_iff_le_comap.mp this
    have hJ : Ideal.span (Set.range x) ^ (n + 1) ≤ I ^ (n + 1) :=
      Ideal.pow_right_mono (Ideal.span_le.mpr (Set.range_subset_iff.mpr hx)) _
    have hup := Ideal.localLength_span_range_pow_le 𝔭 x (n + 1)
    rw [hℓ, Nat.sum_range_multichoose n d] at hup
    have hall := hchain.trans ((Ideal.localLength_le_of_le hpow).trans
      ((Ideal.localLength_le_of_le hJ).trans hup))
    rw [hTcard] at hall
    have hnat : (⌊N⌋₊ - d + d).choose d * ∏ α, δ α ≤ (n + d).choose d * ℓ := by
      exact_mod_cast hall
    have hreal : ((⌊N⌋₊ - d + d).choose d : ℝ) * ∏ α, (δ α : ℝ) ≤ ((n + d).choose d) * ℓ := by
      exact_mod_cast hnat
    have hlow : ((⌊N⌋₊ - d + 1 : ℕ) : ℝ) ^ d / d.factorial ≤ (⌊N⌋₊ - d + d).choose d := by
      have := Nat.pow_le_choose (α := ℝ) d (⌊N⌋₊ - d + d)
      rwa [show ⌊N⌋₊ - d + d + 1 - d = ⌊N⌋₊ - d + 1 by omega] at this
    have hupc : ((n + d).choose d : ℝ) ≤ ((n + d : ℕ) : ℝ) ^ d / d.factorial :=
      Nat.choose_le_pow_div d (n + d)
    have hfac : (0 : ℝ) < d.factorial := by positivity
    have hK : N - d ≤ ((⌊N⌋₊ - d + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hfloor, Nat.cast_one]
      linarith [Nat.lt_floor_add_one N]
    have hNd : 0 ≤ N - d := by linarith
    have hprod : (0 : ℝ) ≤ ∏ α, (δ α : ℝ) := by positivity
    calc (∏ α, (δ α : ℝ)) * (N - d) ^ d
        ≤ (∏ α, (δ α : ℝ)) * ((⌊N⌋₊ - d + 1 : ℕ) : ℝ) ^ d := by gcongr
      _ = d.factorial * (((⌊N⌋₊ - d + 1 : ℕ) : ℝ) ^ d / d.factorial * ∏ α, (δ α : ℝ)) := by
        field_simp
      _ ≤ d.factorial * (((n + d).choose d) * ℓ) :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hlow hprod).trans hreal)
          hfac.le
      _ ≤ d.factorial * ((((n + d : ℕ) : ℝ) ^ d / d.factorial) * ℓ) := by gcongr
      _ = ℓ * ((n : ℝ) + d) ^ d := by
        push_cast
        field_simp
  -- Divide by `(n + 1)^d` and let `n → ∞`.
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (d : ℝ)
  have hlim1 : Filter.Tendsto (fun n : ℕ ↦ (∏ α, (δ α : ℝ)) * (ε - d * (1 / ((n : ℝ) + 1))) ^ d)
      Filter.atTop (nhds ((∏ α, (δ α : ℝ)) * (ε - d * 0) ^ d)) :=
    ((tendsto_const_nhds.sub h0).pow d).const_mul _
  have hlim2 : Filter.Tendsto (fun n : ℕ ↦ (ℓ : ℝ) * (1 + d * (1 / ((n : ℝ) + 1))) ^ d)
      Filter.atTop (nhds ((ℓ : ℝ) * (1 + d * 0) ^ d)) :=
    ((tendsto_const_nhds.add h0).pow d).const_mul _
  simp only [mul_zero, sub_zero, add_zero, one_pow, mul_one] at hlim1 hlim2
  refine le_of_tendsto_of_tendsto hlim1 hlim2 ?_
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt ((d : ℝ) / ε)
  refine Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hdn : (d : ℝ) ≤ (n + 1) * ε := by
    rw [div_lt_iff₀ hε] at hn₀
    have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have h := key n hdn
  have e1 : (n + 1) * ε - d = (n + 1) * (ε - d * (1 / ((n : ℝ) + 1))) := by field_simp
  have e2 : ((n : ℝ) + d) ≤ (n + 1) * (1 + d * (1 / ((n : ℝ) + 1))) := by
    field_simp
    linarith
  rw [e1, mul_pow] at h
  have h2 : (ℓ : ℝ) * ((n : ℝ) + d) ^ d ≤
      ℓ * (((n : ℝ) + 1) ^ d * (1 + d * (1 / ((n : ℝ) + 1))) ^ d) := by
    rw [← mul_pow]
    gcongr
  have h3 := h.trans h2
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ d := by positivity
  nlinarith [h3, hpos]

theorem weight_one_eq_degree {τ : Type*} (γ : τ →₀ ℕ) :
    Finsupp.weight (fun _ ↦ (1 : ℝ)) γ = γ.degree := by
  simp [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]

omit [DecidableEq σ] in
/-- **At most `ht 𝔭` transversal equations.** If `Q_1, …, Q_d ∈ 𝔭` and directions `v_α` satisfy
`∂Q_β/∂X_{v_α} ∈ 𝔭` exactly when `α ≠ β`, and `x_1, …, x_e ∈ 𝔭` have `ℓ(B_𝔭/(x)B_𝔭)` finite, then
`d ≤ e`: the chain of the monomials `Q^γ` of degree `≤ n` gives `ℓ(B_𝔭/(x)^{2(n+d)+2}B_𝔭)` at least
`C(n + d, d)`, which grows like `n^d`, while it is at most `ℓ · C(2(n+d)+1+e, e)`. -/
theorem le_of_localLength_eq (hQ : ∀ α, Q α ∈ 𝔭)
    (hoff : ∀ α β, α ≠ β → pderiv (v α) (Q β) ∈ 𝔭) (hdiag : ∀ α, pderiv (v α) (Q α) ∉ 𝔭)
    {e : ℕ} {x : Fin e → MvPolynomial σ R} (hx : ∀ α, x α ∈ 𝔭) {ℓ : ℕ}
    (hℓ : Ideal.localLength 𝔭 (Ideal.span (Set.range x)) = ℓ) : d ≤ e := by
  classical
  set c : Fin d → ℝ := fun _ ↦ 1
  have hc : ∀ α, 0 ≤ c α := fun _ ↦ zero_le_one
  have hJ : (Ideal.span (Set.range x)).map (taylorAtPrime 𝔭 v) ≤ weightIdeal c (1 / 2) := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le, Set.range_subset_iff]
    intro α
    have h1 := mem_degIdeal_one_of_constantCoeff (F := taylorAtPrime 𝔭 v (x α))
      (by rw [constantCoeff_taylorAtPrime, Ideal.Quotient.eq_zero_iff_mem]; exact hx α)
    refine monomialSpan_mono (T := {μ : Fin d →₀ ℕ | 1 ≤ μ.degree}) (U := {μ | (1 / 2 : ℝ) < Finsupp.weight c μ}) (fun μ (hμ : 1 ≤ μ.degree) ↦ ?_) h1
    change (1 / 2 : ℝ) < Finsupp.weight c μ
    rw [weight_one_eq_degree]
    have : (1 : ℝ) ≤ μ.degree := by exact_mod_cast hμ
    linarith
  -- The comparison for one `n`.
  have key : ∀ n : ℕ, (n + d).choose d ≤ (2 * (n + d) + 1 + e).choose e * ℓ := by
    intro n
    obtain ⟨T, hTcard, hTw⟩ := exists_finset_weight_le (fun _ : Fin d ↦ 1) (fun _ ↦ one_pos) n
    have hTw' : ∀ γ ∈ T, Finsupp.weight c γ ≤
        (((2 * (n + d) + 1 : ℕ) : ℝ) + 1) * (1 / 2) := by
      intro γ hγ
      have := hTw γ hγ
      simp only [Nat.cast_one, inv_one] at this
      refine this.trans ?_
      push_cast
      linarith
    have hchain := card_le_localLength_comap_weightIdeal hQ hoff hdiag hc T hTw'
    have hpow := pow_succ_le_weightIdeal c hJ (2 * (n + d) + 1)
    rw [← Ideal.map_pow] at hpow
    have hup := Ideal.localLength_span_range_pow_le 𝔭 x (2 * (n + d) + 1 + 1)
    rw [hℓ, Nat.sum_range_multichoose] at hup
    have hall := hchain.trans
      ((Ideal.localLength_le_of_le (Ideal.map_le_iff_le_comap.mp hpow)).trans hup)
    rw [hTcard] at hall
    simp only [Finset.prod_const_one, mul_one] at hall
    exact_mod_cast hall
  by_contra hlt
  push Not at hlt
  set M := d.factorial * ℓ * (2 * d + e + 2) ^ e
  have hlow : (M + 1) ^ d ≤ d.factorial * (M + d).choose d := by
    rw [← Nat.ascFactorial_eq_factorial_mul_choose]
    exact Nat.pow_succ_le_ascFactorial _ _
  have hle : 2 * (M + d) + 1 + e ≤ (2 * d + e + 2) * (M + 1) := by nlinarith
  have hup : (2 * (M + d) + 1 + e).choose e ≤ ((2 * d + e + 2) * (M + 1)) ^ e :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hle _)
  have hmain : (M + 1) ^ d ≤ M * (M + 1) ^ e :=
    calc (M + 1) ^ d ≤ d.factorial * (M + d).choose d := hlow
      _ ≤ d.factorial * ((2 * (M + d) + 1 + e).choose e * ℓ) := Nat.mul_le_mul_left _ (key M)
      _ ≤ d.factorial * (((2 * d + e + 2) * (M + 1)) ^ e * ℓ) := by gcongr
      _ = M * (M + 1) ^ e := by rw [mul_pow]; ring
  have hpow : (M + 1) ^ (e + 1) ≤ (M + 1) ^ d := Nat.pow_le_pow_right (Nat.succ_pos _) hlt
  rw [pow_succ] at hpow
  have hpos : 0 < (M + 1) ^ e := by positivity
  nlinarith

end Main

end MvPolynomial

end
end IntervalSource58

-- Upstream file STForMathlib/RingTheory/MvPolynomial/TransversalHeight.lean
section IntervalSource59
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






-- Used only inside proofs.


/-!
# The number of transversal equations is the height

For a prime `𝔭` of `B = K[X_s : s ∈ σ]`, `K` a field of characteristic `0`,
`MvPolynomial.exists_isTranscendenceBasis_transversal` gives a transcendence basis
`(x_t)_{t ∈ T}` of `B/𝔭` and transversal equations `Q_s ∈ 𝔭`, `s ∉ T`. Their number is `ht 𝔭`:

* `ht 𝔭 ≤ |σ \ T|` by Krull's height theorem, since `𝔭` is minimal over the `Q_s`;
* `|σ \ T| ≤ ht 𝔭` by the length comparison `MvPolynomial.le_of_localLength_eq` against a system
  of parameters of `B_𝔭`, `ht 𝔭` elements of `𝔭` over which `𝔭` is minimal.

As a consequence `ht 𝔭 + trdeg_K (B/𝔭) = |σ|`, the dimension formula for polynomial rings in
characteristic `0`.

## Main statements

* `MvPolynomial.exists_isTranscendenceBasis_transversal_height`: the transversal equations, with
  `ht 𝔭 = |σ \ T|`.
* `MvPolynomial.height_add_trdeg`: `ht 𝔭 + trdeg_K (B/𝔭) = |σ|`.
* `MvPolynomial.exists_transversal_fin`: `ht 𝔭` transversal equations indexed by `Fin (ht 𝔭)`, in
  the form `MvPolynomial.prod_mul_pow_le_localLength` asks for.
-/



namespace MvPolynomial

variable {σ K : Type*} [Field K] [CharZero K] [Finite σ]

/-- **The transversal equations number `ht 𝔭`.** The transcendence basis `T` and the equations
`Q_s`, `s ∉ T`, of `MvPolynomial.exists_isTranscendenceBasis_transversal` have `ht 𝔭 = |σ \ T|`. -/
theorem exists_isTranscendenceBasis_transversal_height {ι : Type*} [LinearOrder ι] (b : σ → ι)
    (𝔭 : Ideal (MvPolynomial σ K)) [𝔭.IsPrime] :
    ∃ T : Finset σ,
      IsTranscendenceBasis K (fun t : (T : Set σ) ↦ Ideal.Quotient.mk 𝔭 (X (t : σ))) ∧
      (∀ s ∉ T, IsAlgebraic (Algebra.adjoin K
        ((fun t ↦ Ideal.Quotient.mk 𝔭 (X t)) '' {t | t ∈ T ∧ b s ≤ b t}))
          (Ideal.Quotient.mk 𝔭 (X s))) ∧
      (∃ Q : σ → MvPolynomial σ K, ∀ s ∉ T, Q s ∈ 𝔭 ∧ pderiv s (Q s) ∉ 𝔭 ∧
        ∀ t, t ≠ s → (t ∉ T ∨ b t < b s) → pderiv t (Q s) = 0) ∧
      𝔭.height = ((T : Set σ)ᶜ).ncard := by
  classical
  have := Fintype.ofFinite σ
  obtain ⟨T, hB, hadapt, Q, hQ, hmin⟩ := exists_isTranscendenceBasis_transversal b 𝔭
  set C := Finset.univ \ T
  have hC : ((T : Set σ)ᶜ) = (C : Set σ) := by
    rw [Finset.coe_sdiff, Finset.coe_univ, Set.compl_eq_univ_sdiff]
  refine ⟨T, hB, hadapt, ⟨Q, hQ⟩, le_antisymm ?_ ?_⟩
  · rw [hC, Set.ncard_coe_finset]
    have h := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (s := C.image Q)
      (by rwa [Finset.coe_image, ← hC])
    exact h.trans (by exact_mod_cast Finset.card_image_le)
  · obtain ⟨S, hS, hcard⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing 𝔭
    rw [← hcard, hC, Set.ncard_coe_finset]
    obtain ⟨ℓ, hℓ⟩ := ENat.ne_top_iff_exists.mp (Ideal.localLength_ne_top_of_mem_minimalPrimes hS)
    set x : Fin S.card → MvPolynomial σ K := fun i ↦ (S.equivFin.symm i : MvPolynomial σ K)
    have hspan : Ideal.span (Set.range x) = Ideal.span (S : Set (MvPolynomial σ K)) := by
      congr 1
      ext y
      refine ⟨?_, fun hy ↦ ⟨S.equivFin ⟨y, hy⟩, by simp [x]⟩⟩
      rintro ⟨i, rfl⟩
      exact (S.equivFin.symm i).2
    set v : Fin C.card → σ := fun α ↦ (C.equivFin.symm α : σ)
    have hvT : ∀ α, v α ∉ T := fun α ↦ (Finset.mem_sdiff.mp (C.equivFin.symm α).2).2
    have hv : Function.Injective v := fun α β h ↦ C.equivFin.symm.injective (Subtype.ext h)
    have hle := le_of_localLength_eq (Q := fun α ↦ Q (v α)) (v := v) (x := x)
      (fun α ↦ (hQ (v α) (hvT α)).1)
      (fun α β hαβ ↦ by
        rw [(hQ (v β) (hvT β)).2.2 (v α) (hv.ne hαβ) (Or.inl (hvT α))]
        exact zero_mem _)
      (fun α ↦ (hQ (v α) (hvT α)).2.1)
      (fun i ↦ hS.1.2 (Ideal.subset_span (S.equivFin.symm i).2))
      (by rw [hspan]; exact hℓ.symm)
    exact_mod_cast hle

/-- **The dimension formula** in characteristic `0`: `ht 𝔭 + trdeg_K (B/𝔭) = |σ|` for a prime `𝔭`
of `B = K[X_s : s ∈ σ]`. -/
theorem height_add_trdeg (𝔭 : Ideal (MvPolynomial σ K)) [𝔭.IsPrime] :
    𝔭.height + (Algebra.trdeg K (MvPolynomial σ K ⧸ 𝔭)).toENat = Nat.card σ := by
  obtain ⟨T, hB, -, -, hht⟩ := exists_isTranscendenceBasis_transversal_height (fun _ ↦ (0 : ℕ)) 𝔭
  have h := congrArg Cardinal.toENat hB.lift_cardinalMk_eq_trdeg
  rw [Cardinal.toENat_lift, Cardinal.toENat_lift, Finset.coe_sort_coe, Cardinal.mk_coe_finset,
    Cardinal.toENat_nat] at h
  rw [hht, ← h, ← Set.ncard_coe_finset, ← Nat.cast_add, add_comm, Set.ncard_add_ncard_compl]

/-- **`ht 𝔭` transversal equations, indexed by `Fin (ht 𝔭)`**, in the form the multiplicity
estimate `MvPolynomial.prod_mul_pow_le_localLength` asks for: `Q_α ∈ 𝔭` and distinct directions
`v_α` with `∂Q_β/∂X_{v_α} ∈ 𝔭` exactly when `α ≠ β`. The directions are the complement of a
transcendence basis `(x_t)_{t ∈ T}` of `B/𝔭` adapted to the factors `b`. -/
theorem exists_transversal_fin {ι : Type*} [LinearOrder ι] (b : σ → ι)
    (𝔭 : Ideal (MvPolynomial σ K)) [𝔭.IsPrime] {t : ℕ} (ht : 𝔭.height = t) :
    ∃ T : Finset σ,
      IsTranscendenceBasis K (fun t : (T : Set σ) ↦ Ideal.Quotient.mk 𝔭 (X (t : σ))) ∧
      (∀ s ∉ T, IsAlgebraic (Algebra.adjoin K
        ((fun t ↦ Ideal.Quotient.mk 𝔭 (X t)) '' {t | t ∈ T ∧ b s ≤ b t}))
          (Ideal.Quotient.mk 𝔭 (X s))) ∧
      ∃ v : Fin t → σ, Function.Injective v ∧ Set.range v = (T : Set σ)ᶜ ∧
      ∃ Q : Fin t → MvPolynomial σ K, (∀ α, Q α ∈ 𝔭) ∧
        (∀ α β, α ≠ β → pderiv (v α) (Q β) ∈ 𝔭) ∧ ∀ α, pderiv (v α) (Q α) ∉ 𝔭 := by
  classical
  have := Fintype.ofFinite σ
  obtain ⟨T, hB, hadapt, ⟨Q, hQ⟩, hht⟩ := exists_isTranscendenceBasis_transversal_height b 𝔭
  set C := Finset.univ \ T
  have hC : ((T : Set σ)ᶜ) = (C : Set σ) := by
    rw [Finset.coe_sdiff, Finset.coe_univ, Set.compl_eq_univ_sdiff]
  have hcard : Fintype.card C = t := by
    rw [ht, hC, Set.ncard_coe_finset] at hht
    rw [Fintype.card_coe]
    exact_mod_cast hht.symm
  set e := Fintype.equivFinOfCardEq hcard
  set v : Fin t → σ := fun α ↦ (e.symm α : σ)
  have hvT : ∀ α, v α ∉ T := fun α ↦ (Finset.mem_sdiff.mp (e.symm α).2).2
  have hv : Function.Injective v := fun α β h ↦ e.symm.injective (Subtype.ext h)
  refine ⟨T, hB, hadapt, v, hv, ?_, fun α ↦ Q (v α), fun α ↦ (hQ (v α) (hvT α)).1,
    fun α β hαβ ↦ ?_, fun α ↦ (hQ (v α) (hvT α)).2.1⟩
  · ext s
    refine ⟨?_, fun hs ↦ ?_⟩
    · rintro ⟨α, rfl⟩
      exact hvT α
    · have hsC : s ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩
      exact ⟨e ⟨s, hsC⟩, by simp [v]⟩
  · rw [(hQ (v β) (hvT β)).2.2 (v α) (hv.ne hαβ) (Or.inl (hvT α))]
    exact zero_mem _

end MvPolynomial

end
end IntervalSource59

-- Upstream file STForMathlib/RingTheory/MvPolynomial/Projection.lean
section IntervalSource60
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






/-!
# The degree of a prime in the type of a transcendence basis

Let `𝔭` be a multihomogeneous prime of `B = K[X_s : s ∈ σ]`, the variables in blocks `b : σ → ι`,
and `(x_t)_{t ∈ T}` a transcendence basis of `B/𝔭` made of variables and meeting every block.
Then `deg H_𝔭 = |T| - |ι|` and the degree `d_β(𝔭)` of type `β_i = |T ∩ block i| - 1` is a positive
integer (`MvPolynomial.totalDegree_hilbertPoly_eq_and_one_le_multidegree`). This is the
nonvanishing of the degree in the type given by the projections (G. Rémond, *Élimination
multihomogène*, Chapter 5 of Nesterenko–Philippon (eds.), *Introduction to algebraic independence
theory*, LNM 1752 (2001), Theorem 2.10(3)), which Rémond 2001 uses to divide by `d_β(𝔭)`.

The proof is a cone decomposition of the standard monomials of `𝔭`
(`MvPolynomial.exists_hilbertPoly_eq_sum_conePoly_lex`). For every lexicographic order, the free
variables `V` of a cone `a + ℕ^V` of standard monomials are algebraically independent modulo `𝔭`
(`X^a f` for `f ∈ 𝔭 ∩ K[X_V]` would have a standard leading monomial), so `|V| ≤ |T|` and every cone
has type of degree `≤ |T| - |ι|`. For the lexicographic order in which the variables outside `T`
come first, the monomials in `X_T` are standard (a polynomial whose leading monomial is in `X_T`
lies in `K[X_T]`), so `T` itself is the set of free variables of a cone. By
`MvPolynomial.totalDegree_eq_sup_of_eq_sum_conePoly`, `d_β(𝔭)` counts the cones of type `β`.

The adapted transcendence basis of `MvPolynomial.exists_transversal_fin` meets every block when
`H_𝔭 ≠ 0`. A variable `X_s ∉ 𝔭` of block `i` is transcendental over the variables of the other
blocks, by homogeneity in block `i` alone (`MvPolynomial.not_isAlgebraic_of_isWeightedHomogeneous`).

## Main statements

* `MvPolynomial.algebraicIndepOn_iff`: algebraic independence of variables modulo an ideal.
* `MvPolynomial.totalDegree_hilbertPoly_eq_and_one_le_multidegree`: `deg H_𝔭 = |T| - |ι|` and
  `d_β(𝔭) ≥ 1` for the type `β` of a transcendence basis meeting every block.
* `MvPolynomial.not_isAlgebraic_of_isWeightedHomogeneous`: `X_s ∉ 𝔭` stays transcendental over the
  variables of the other blocks.
* `MvPolynomial.exists_isTranscendenceBasis_adapted`: an adapted transcendence basis, for any
  ordering of the variables, meeting every block.
* `MvPolynomial.exists_transversal_fin_of_hilbertPoly_ne_zero`: the transversal equations of
  `MvPolynomial.exists_transversal_fin`, with a transcendence basis meeting every block.
* `MvPolynomial.totalDegree_hilbertPoly_add_height`: `deg H_𝔭 + ht 𝔭 + |ι| = |σ|`, and some degree
  of `𝔭` is at least `1`.
-/



open Finset
open scoped MonomialOrder

namespace MvPolynomial

variable {σ ι K : Type*} [Field K]

theorem _root_.Ideal.IsWeightedHomogeneous.comp {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {w : σ → M} {I : Ideal (MvPolynomial σ K)} (hI : I.IsWeightedHomogeneous w) (φ : M →+ N) :
    I.IsWeightedHomogeneous (φ ∘ w) := by
  classical
  intro p hp n
  have hw : ∀ c : σ →₀ ℕ, Finsupp.weight (φ ∘ w) c = φ (Finsupp.weight w c) := by
    intro c
    simp only [Finsupp.weight_apply, map_finsuppSum, map_nsmul, Function.comp_apply]
  have : weightedHomogeneousComponent (φ ∘ w) n p =
      ∑ d ∈ (p.support.image (Finsupp.weight w)).filter (φ · = n),
        weightedHomogeneousComponent w d p := by
    ext c
    rw [coeff_weightedHomogeneousComponent, coeff_sum]
    simp only [coeff_weightedHomogeneousComponent]
    rw [Finset.sum_ite_eq, hw]
    by_cases hc : p.coeff c = 0
    · simp [hc]
    · have : Finsupp.weight w c ∈ p.support.image (Finsupp.weight w) :=
        Finset.mem_image_of_mem _ (mem_support_iff.mpr hc)
      simp [this]
  rw [this]
  exact sum_mem fun d _ ↦ hI hp d

section Independent

theorem aeval_mk_X (I : Ideal (MvPolynomial σ K)) (V : Set σ) (f : MvPolynomial V K) :
    aeval (fun t : V ↦ Ideal.Quotient.mk I (X (t : σ))) f =
      Ideal.Quotient.mk I (rename Subtype.val f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp; rfl
  | add p q hp hq => simp [hp, hq]
  | mul_X p w hp => simp [hp]

/-- **Algebraic independence of variables modulo an ideal**: no nonzero polynomial in them lies in
the ideal. -/
theorem algebraicIndepOn_iff (I : Ideal (MvPolynomial σ K)) (V : Set σ) :
    AlgebraicIndepOn K (fun s ↦ Ideal.Quotient.mk I (X s)) V ↔
      ∀ f ∈ supported K V, f ∈ I → f = 0 := by
  rw [AlgebraicIndepOn, algebraicIndependent_iff]
  constructor
  · intro h f hf hfI
    rw [supported_eq_range_rename] at hf
    obtain ⟨g, rfl⟩ := hf
    have := h g (by rw [aeval_mk_X, Ideal.Quotient.eq_zero_iff_mem]; exact hfI)
    rw [this, map_zero]
  · intro h g hg
    rw [aeval_mk_X, Ideal.Quotient.eq_zero_iff_mem] at hg
    have := h _ (by rw [supported_eq_range_rename]; exact ⟨g, rfl⟩) hg
    exact rename_injective _ Subtype.val_injective (by rw [this, map_zero])

variable [LinearOrder σ] [WellFoundedGT σ]

/-- The free variables of a cone of standard monomials are independent modulo the ideal. -/
theorem eq_zero_of_forall_add_notMem_leadingMonomials {I : Ideal (MvPolynomial σ K)}
    {a : σ →₀ ℕ} {V : Finset σ}
    (h : ∀ c : σ →₀ ℕ, c.support ⊆ V → a + c ∉ leadingMonomials MonomialOrder.lex I)
    {f : MvPolynomial σ K} (hf : f ∈ supported K (V : Set σ)) (hfI : f ∈ I) : f = 0 := by
  classical
  by_contra h0
  refine h (MonomialOrder.lex.degree f) (fun s hs ↦ ?_)
    (add_mem_leadingMonomials ⟨f, hfI, h0, rfl⟩ a)
  rw [mem_supported] at hf
  exact Finset.mem_coe.mp (hf ((mem_vars_iff_mem_support s).mpr
    ⟨_, MonomialOrder.degree_mem_support h0, hs⟩))

/-- For the lexicographic order in which the variables outside `T` come first, a polynomial
whose leading monomial is in the variables `T` is a polynomial in them. So if no nonzero
polynomial in `X_T` lies in `I`, the monomials in `X_T` are standard. -/
theorem notMem_leadingMonomials_lex {I : Ideal (MvPolynomial σ K)} {T : Finset σ}
    (hT : ∀ s ∈ T, ∀ t ∉ T, t < s) (hI : ∀ f ∈ supported K (T : Set σ), f ∈ I → f = 0)
    {c : σ →₀ ℕ} (hc : c.support ⊆ T) : c ∉ leadingMonomials MonomialOrder.lex I := by
  classical
  rintro ⟨f, hfI, hf0, rfl⟩
  refine hf0 (hI f ?_ hfI)
  rw [mem_supported]
  intro s hs
  rw [Finset.mem_coe, mem_vars_iff_mem_support] at hs
  obtain ⟨d, hd, hsd⟩ := hs
  by_contra hsT
  set S := d.support.filter (· ∉ T)
  have hS : S.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨hsd, hsT⟩⟩
  set u := S.min' hS
  obtain ⟨hud, huT⟩ := Finset.mem_filter.mp (S.min'_mem hS)
  have hzero : ∀ j, j ∉ T → (MonomialOrder.lex.degree f) j = 0 := fun j hj ↦
    Finsupp.notMem_support_iff.mp fun h ↦ hj (hc h)
  have hlt : MonomialOrder.lex.degree f ≺[MonomialOrder.lex] d := by
    rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
    refine ⟨u, fun j hj ↦ ?_, ?_⟩
    · have hjT : j ∉ T := fun h ↦ (hT j h u huT).not_gt hj
      change (MonomialOrder.lex.degree f) j = d j
      rw [hzero j hjT]
      by_contra hdj
      exact (S.min'_le j (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (Ne.symm hdj),
        hjT⟩)).not_gt hj
    · change (MonomialOrder.lex.degree f) u < d u
      rw [hzero u huT]
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hud)
  exact (MonomialOrder.le_degree hd).not_gt hlt

end Independent

section Degree

variable [Fintype ι] [DecidableEq ι]

/-- For `V` meeting every block, the type of `V` has degree `|V| - |ι|`. -/
theorem degree_coneType_add_card (b : σ → ι) {V : Finset σ}
    (hV : ∀ i, ∃ s ∈ V, b s = i) : (coneType b V).degree + Fintype.card ι = #V := by
  classical
  have hdeg : (coneType b V).degree = ∑ i, (#{s ∈ V | b s = i} - 1) := by
    rw [Finsupp.degree_eq_sum]
    simp [coneType]
  rw [hdeg, Finset.card_eq_sum_card_fiberwise (f := b) (t := univ) fun _ _ ↦ mem_univ _,
    ← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨s, hs, hsi⟩ := hV i
  have : 0 < #{s ∈ V | b s = i} := Finset.card_pos.mpr ⟨s, by simp [hs, hsi]⟩
  omega

variable [Finite σ]

/-- **The degree in the type of a transcendence basis is positive** (Rémond, LNM 1752, Ch. 5,
Thm 2.10(3)). Let `(x_t)_{t ∈ T}` be a transcendence basis of `B/𝔭` made of variables and meeting
every block. Then `deg H_𝔭 = |T| - |ι|`, and `d_β(𝔭) ≥ 1` for `β_i = |T ∩ block i| - 1`. -/
theorem totalDegree_hilbertPoly_eq_and_one_le_multidegree {b : σ → ι}
    (hb : Function.Surjective b) {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime]
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b)) {T : Finset σ}
    (hT : IsTranscendenceBasis K (fun t : (T : Set σ) ↦ Ideal.Quotient.mk 𝔭 (X (t : σ))))
    (hTb : ∀ i, ∃ s ∈ T, b s = i) :
    (hilbertPoly b 𝔭).totalDegree = (coneType b T).degree ∧
      1 ≤ multidegree b 𝔭 (coneType b T) := by
  classical
  have := Fintype.ofFinite σ
  -- The variables outside `T` come first.
  set e : σ → ℕ := fun s ↦ (if s ∈ T then Fintype.card σ else 0) + Fintype.equivFin σ s
  have he : Function.Injective e := by
    intro s t h
    have hs := (Fintype.equivFin σ s).2
    have ht := (Fintype.equivFin σ t).2
    simp only [e] at h
    refine (Fintype.equivFin σ).injective (Fin.ext ?_)
    split_ifs at h <;> omega
  let : LinearOrder σ := LinearOrder.lift' e he
  have hTord : ∀ s ∈ T, ∀ t ∉ T, t < s := by
    intro s hs t ht
    change e t < e s
    have := (Fintype.equivFin σ t).2
    simp only [e, hs, ht, ite_true, ite_false]
    omega
  obtain ⟨A, V, hVb, hVstd, hTcone, hH⟩ := exists_hilbertPoly_eq_sum_conePoly_lex hb h𝔭
  obtain ⟨htot, hcoeff⟩ := totalDegree_eq_sup_of_eq_sum_conePoly hH
  have hindep : ∀ W : Finset σ, AlgebraicIndepOn K (fun s ↦ Ideal.Quotient.mk 𝔭 (X s))
      (W : Set σ) → #W ≤ #T := by
    intro W hW
    have h2 := AlgebraicIndependent.lift_cardinalMk_le_trdeg hW
    rw [← hT.lift_cardinalMk_eq_trdeg, Cardinal.lift_le, Finset.coe_sort_coe,
      Finset.coe_sort_coe, Cardinal.mk_coe_finset, Cardinal.mk_coe_finset] at h2
    exact_mod_cast h2
  obtain ⟨aT, haT, hVT⟩ := hTcone T hTb fun c hc ↦ notMem_leadingMonomials_lex hTord
    ((algebraicIndepOn_iff 𝔭 _).mp hT.1) hc
  have hsup : A.sup (fun a ↦ (coneType b (V a)).degree) = (coneType b T).degree := by
    refine le_antisymm (Finset.sup_le fun a ha ↦ ?_) (hVT ▸ Finset.le_sup (f := fun a ↦
      (coneType b (V a)).degree) haT)
    have h1 := degree_coneType_add_card b (hVb a ha)
    have h2 := degree_coneType_add_card b hTb
    have h3 := hindep (V a) ((algebraicIndepOn_iff 𝔭 _).mpr fun f hf hfI ↦
      eq_zero_of_forall_add_notMem_leadingMonomials (hVstd a ha) hf hfI)
    omega
  refine ⟨htot.trans hsup, ?_⟩
  rw [multidegree, mul_comm, hcoeff _ (by rw [htot, hsup])]
  exact_mod_cast Finset.card_pos.mpr ⟨aT, Finset.mem_filter.mpr ⟨haT, by rw [hVT]⟩⟩

omit [Fintype ι] in
/-- If `H_I ≠ 0`, every block has a variable outside `I`. -/
theorem exists_X_notMem_of_hilbertPoly_ne_zero [Finite ι] {b : σ → ι} (hb : Function.Surjective b)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsWeightedHomogeneous (multiWeight b))
    (hne : hilbertPoly b I ≠ 0) (i : ι) : ∃ s, b s = i ∧ X s ∉ I := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ι
  let : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  obtain ⟨A, V, hVb, hVstd, -, hH⟩ := exists_hilbertPoly_eq_sum_conePoly_lex hb hI
  obtain ⟨a, ha⟩ : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hne (by rw [hH, h, Finset.sum_empty])
  obtain ⟨s, hs, hsi⟩ := hVb a ha i
  refine ⟨s, hsi, fun hX ↦ X_ne_zero (R := K) s ?_⟩
  exact eq_zero_of_forall_add_notMem_leadingMonomials (hVstd a ha)
    (X_mem_supported.mpr (Finset.mem_coe.mpr hs)) hX

end Degree

section Blocks

variable [DecidableEq ι]

/-- **A variable stays transcendental over the other blocks.** If `𝔭` is a multihomogeneous prime
and `X_s ∉ 𝔭`, then `X_s mod 𝔭` is transcendental over the variables `X_t mod 𝔭` of the blocks
other than that of `s`. A relation `∑_k c_k x_s^k = 0` lifts to `∑_k C_k X_s^k ∈ 𝔭` with the
`C_k` of degree `0` in the block of `s`; by homogeneity in that block every `C_k X_s^k` is in `𝔭`,
so every `C_k` is. -/
theorem not_isAlgebraic_of_isWeightedHomogeneous {b : σ → ι} {𝔭 : Ideal (MvPolynomial σ K)}
    [𝔭.IsPrime] (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b)) {s : σ} (hs : X s ∉ 𝔭)
    {W : Set σ} (hW : ∀ t ∈ W, b t ≠ b s) :
    ¬IsAlgebraic (Algebra.adjoin K ((fun t ↦ Ideal.Quotient.mk 𝔭 (X t)) '' W))
      (Ideal.Quotient.mk 𝔭 (X s)) := by
  classical
  rintro ⟨p, hp0, hp⟩
  set w : σ → ℕ := Pi.evalAddMonoidHom (fun _ : ι ↦ ℕ) (b s) ∘ multiWeight b
  have hw : 𝔭.IsWeightedHomogeneous w := h𝔭.comp _
  have hws : w s = 1 := by simp [w, multiWeight]
  have hwW : ∀ t ∈ W, w t = 0 := fun t ht ↦ by
    simp [w, multiWeight, hW t ht]
  choose g hg using adjoinLift_surjective 𝔭 W
  set C : ℕ → MvPolynomial σ K := fun k ↦ rename Subtype.val (g (p.coeff k))
  have hC : ∀ k, Ideal.Quotient.mk 𝔭 (C k) = (p.coeff k : MvPolynomial σ K ⧸ 𝔭) := by
    intro k
    rw [← coe_adjoinLift, hg]
  have hCw : ∀ k, IsWeightedHomogeneous w (C k) 0 := by
    intro k c hc
    have hsupp : ∀ t ∈ c.support, t ∈ W := by
      intro t ht
      have : t ∈ (C k).vars := (mem_vars_iff_mem_support t).mpr ⟨c, mem_support_iff.mpr hc, ht⟩
      have := vars_rename (σ := W) Subtype.val (g (p.coeff k)) this
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp this
      exact u.2
    rw [Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_eq_zero fun t ht ↦ by rw [hwW t (hsupp t ht), smul_zero]
  have hterm : ∀ k, IsWeightedHomogeneous w (C k * X s ^ k) k := by
    intro k
    have := (hCw k).mul ((isWeightedHomogeneous_X K w s).pow k)
    rwa [hws, smul_eq_mul, mul_one, zero_add] at this
  set F := ∑ k ∈ p.support, C k * X s ^ k
  have hF : F ∈ 𝔭 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    simp only [map_mul, map_pow, hC]
    rw [← hp, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self _)]
    rw [Finset.sum_subset (Polynomial.supp_subset_range_natDegree_succ) fun k _ hk ↦ by
      rw [Polynomial.notMem_support_iff.mp hk]; simp]
    simp [Algebra.smul_def]
  obtain ⟨k, hk⟩ := Polynomial.nonempty_support_iff.mpr hp0
  have hcomp : weightedHomogeneousComponent w k F = C k * X s ^ k := by
    rw [map_sum, Finset.sum_eq_single k (fun j _ hjk ↦
      (hterm j).weightedHomogeneousComponent_ne _ (Ne.symm hjk)) (fun h ↦ absurd hk h)]
    exact (hterm k).weightedHomogeneousComponent_same
  have hmem := hw hF k
  rw [hcomp] at hmem
  have hCk : C k ∈ 𝔭 := (Ideal.IsPrime.mem_or_mem inferInstance hmem).resolve_right
    fun h ↦ hs (Ideal.IsPrime.mem_of_pow_mem inferInstance k h)
  have : (p.coeff k : MvPolynomial σ K ⧸ 𝔭) = 0 := by
    rw [← hC, Ideal.Quotient.eq_zero_iff_mem]
    exact hCk
  exact Polynomial.mem_support_iff.mp hk (Subtype.ext this)

variable [Finite ι] [Finite σ]

/-- **An adapted transcendence basis meets every block.** If `H_𝔭 ≠ 0` and every `x_s`, `s ∉ T`,
is algebraic over some of the `x_t`, `t ∈ T`, then `T` meets every block: a block missed by `T`
has a variable `X_s ∉ 𝔭`, transcendental over the other blocks. -/
theorem forall_exists_mem_of_isAlgebraic {b : σ → ι} (hb : Function.Surjective b)
    {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime] (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b))
    (hne : hilbertPoly b 𝔭 ≠ 0) {T : Finset σ} {W : σ → Set σ} (hW : ∀ s, W s ⊆ T)
    (halg : ∀ s ∉ T, IsAlgebraic (Algebra.adjoin K
      ((fun t ↦ Ideal.Quotient.mk 𝔭 (X t)) '' W s)) (Ideal.Quotient.mk 𝔭 (X s))) (i : ι) :
    ∃ s ∈ T, b s = i := by
  by_contra h
  push Not at h
  obtain ⟨s, hsi, hs⟩ := exists_X_notMem_of_hilbertPoly_ne_zero hb h𝔭 hne i
  have hsT : s ∉ T := fun h' ↦ h s h' hsi
  exact not_isAlgebraic_of_isWeightedHomogeneous h𝔭 hs
    (fun u hu ↦ hsi ▸ h u (hW s hu)) (halg s hsT)

/-- **An adapted transcendence basis meeting every block**, for any ordering `g` of the
variables: each `x_s`, `s ∉ T`, is algebraic over the `x_t`, `t ∈ T`, with `g t ≥ g s`. -/
theorem exists_isTranscendenceBasis_adapted {κ : Type*} [LinearOrder κ] (g : σ → κ)
    {b : σ → ι} (hb : Function.Surjective b) (𝔭 : Ideal (MvPolynomial σ K)) [𝔭.IsPrime]
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b)) (hne : hilbertPoly b 𝔭 ≠ 0) :
    ∃ T : Finset σ,
      IsTranscendenceBasis K (fun t : (T : Set σ) ↦ Ideal.Quotient.mk 𝔭 (X (t : σ))) ∧
      (∀ s ∉ T, IsAlgebraic (Algebra.adjoin K
        ((fun t ↦ Ideal.Quotient.mk 𝔭 (X t)) '' {t | t ∈ T ∧ g s ≤ g t}))
          (Ideal.Quotient.mk 𝔭 (X s))) ∧
      ∀ i, ∃ s ∈ T, b s = i := by
  obtain ⟨T, hB, halg⟩ := exists_isTranscendenceBasis_isAlgebraic g 𝔭
  exact ⟨T, hB, halg, forall_exists_mem_of_isAlgebraic hb h𝔭 hne (T := T) (W := fun s ↦ {t | t ∈ T ∧ g s ≤ g t}) (fun _ _ h ↦ h.1) halg⟩

variable [CharZero K]

/-- **Transversal equations with a transcendence basis meeting every block.** The data of
`MvPolynomial.exists_transversal_fin`, where moreover `T` meets every block if `H_𝔭 ≠ 0`, and
`t + |T| = |σ|`. -/
theorem exists_transversal_fin_of_hilbertPoly_ne_zero [LinearOrder ι] {b : σ → ι}
    (hb : Function.Surjective b) (𝔭 : Ideal (MvPolynomial σ K)) [𝔭.IsPrime]
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b)) (hne : hilbertPoly b 𝔭 ≠ 0) {t : ℕ}
    (ht : 𝔭.height = t) :
    ∃ T : Finset σ,
      IsTranscendenceBasis K (fun t : (T : Set σ) ↦ Ideal.Quotient.mk 𝔭 (X (t : σ))) ∧
      (∀ s ∉ T, IsAlgebraic (Algebra.adjoin K
        ((fun t ↦ Ideal.Quotient.mk 𝔭 (X t)) '' {t | t ∈ T ∧ b s ≤ b t}))
          (Ideal.Quotient.mk 𝔭 (X s))) ∧
      (∀ i, ∃ s ∈ T, b s = i) ∧ t + #T = Nat.card σ ∧
      ∃ v : Fin t → σ, Function.Injective v ∧ Set.range v = (T : Set σ)ᶜ ∧
      ∃ Q : Fin t → MvPolynomial σ K, (∀ α, Q α ∈ 𝔭) ∧
        (∀ α β, α ≠ β → pderiv (v α) (Q β) ∈ 𝔭) ∧ ∀ α, pderiv (v α) (Q α) ∉ 𝔭 := by
  obtain ⟨T, hB, hadapt, v, hv, hrange, hQ⟩ := exists_transversal_fin b 𝔭 ht
  refine ⟨T, hB, hadapt, forall_exists_mem_of_isAlgebraic hb h𝔭 hne (T := T) (W := fun s ↦ {t | t ∈ T ∧ b s ≤ b t}) (fun _ _ h ↦ h.1) hadapt,
    ?_, v, hv, hrange, hQ⟩
  · have h1 := Set.ncard_range_of_injective hv
    rw [hrange, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
    rw [← h1, ← Set.ncard_coe_finset, add_comm, Set.ncard_add_ncard_compl]

/-- **The dimension of a multihomogeneous prime** in characteristic `0`: if `H_𝔭 ≠ 0` and `𝔭` has
height `t`, then `deg H_𝔭 + t + |ι| = |σ|`, and some degree `d_β(𝔭)` with `|β| = deg H_𝔭` is at
least `1`. -/
theorem totalDegree_hilbertPoly_add_height [Fintype ι] {b : σ → ι} (hb : Function.Surjective b)
    (𝔭 : Ideal (MvPolynomial σ K)) [𝔭.IsPrime] (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b))
    (hne : hilbertPoly b 𝔭 ≠ 0) {t : ℕ} (ht : 𝔭.height = t) :
    (hilbertPoly b 𝔭).totalDegree + t + Fintype.card ι = Nat.card σ ∧
      ∃ β : ι →₀ ℕ, β.degree = (hilbertPoly b 𝔭).totalDegree ∧ 1 ≤ multidegree b 𝔭 β := by
  classical
  have := Fintype.ofFinite σ
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  obtain ⟨T, hT, -, hTb, hcard, -⟩ := exists_transversal_fin_of_hilbertPoly_ne_zero hb 𝔭 h𝔭 hne ht
  obtain ⟨hdeg, hone⟩ := totalDegree_hilbertPoly_eq_and_one_le_multidegree hb h𝔭 hT hTb
  have h1 := degree_coneType_add_card b hTb
  exact ⟨by omega, coneType b T, hdeg.symm, hone⟩

end Blocks

end MvPolynomial

end
end IntervalSource60

-- Upstream file QuantitativeSubspace/ArithmeticBezout.lean
section IntervalSource61
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.









/-!
# The arithmetic excess Bézout inequality

Let `𝔭` be a multihomogeneous prime of height `t`, minimal over the ideal generated by a finite
family `R` of multihomogeneous polynomials of multidegree `e`, and let `H` be a multiprojective
height theory (`MvPolynomial.MultiprojectiveHeight`). Then there are `P_1, …, P_t`, natural
combinations `P_{j+1} = ∑_r a_r r` of `R` with `∑_r a_r ≤ |e|^j`, such that
`ℓ(K[X]_𝔭/(P)_𝔭) · d_β(𝔭)` obeys the Bézout bound (as in
`MvPolynomial.exists_localLength_mul_multidegree_le`) and
`ℓ(K[X]_𝔭/(P)_𝔭) · h_β(𝔭) ≤ ∑_f ∏_j e_{f j} h_{β + ∑ ε_{f j}}(ℙ) + (∑_j h_m(P_j)) ∑_g ∏_j e_{g j}`
for `|β| = dim 𝔭 + 1`, the sums over the `f : Fin t → ι` and the `g : Fin (t - 1) → ι` that sum
`β` up to the type of `ℙ`. This is the height part of G. Rémond, *Sur le théorème du produit*,
J. Théor. Nombres Bordeaux **13** (2001), Prop. 3.2, before the heights `h_m(P_j)` are estimated.

The proof is Rémond's (§5): the chain `J_k = (P_1, …, P_k) K[X]_𝔭 ∩ K[X]` of
`MvPolynomial.exists_localLength_mul_multidegree_le`, with `P_{k+1}` chosen by
`Submodule.exists_sum_nsmul_forall_notMem` (Rémond's Lemma 5.1) to avoid the `s` associated
primes of `J_k`. These are minimal primes of `J_k` of dimension `|n| - k`, each of positive degree,
so `s ≤ ∑_β d_β(J_k) ≤ |e|^k`. The heights along the chain obey
`h_β(J_{k+1}) ≤ h_β(J_k + (P_{k+1})) ≤ ∑_i e_i h_{β + ε_i}(J_k) + d_β(J_k) h_m(P_{k+1})`, by
`MvPolynomial.cycleHeight_le_of_le` and the intersection inequality of the height theory.

## Main definitions

* `MvPolynomial.bezoutSum`: `∑_{f : Fin k → ι} ∏_j e_{f j} · g(β + ∑_j ε_{f j})`.

## Main statements

* `MvPolynomial.exists_localLength_mul_height_le`: the arithmetic excess Bézout inequality.
-/



open Finset

variable {σ ι K : Type*}

namespace MvPolynomial

/-- The Bézout sum `∑_{f : Fin k → ι} ∏_j e_{f j} · g(β + ∑_j ε_{f j})`. -/
noncomputable def bezoutSum [Fintype ι] (e : ι → ℕ) (k : ℕ)
    (g : (ι →₀ ℕ) → ℝ) (β : ι →₀ ℕ) : ℝ :=
  ∑ f : Fin k → ι, (∏ j, (e (f j) : ℝ)) * g (β + ∑ j, Finsupp.single (f j) 1)

theorem bezoutSum_zero [Fintype ι] (e : ι → ℕ) (g : (ι →₀ ℕ) → ℝ)
    (β : ι →₀ ℕ) : bezoutSum e 0 g β = g β := by
  simp [bezoutSum]

/-- One step of the Bézout sum: `S_{k+1}(β) = ∑_i e_i S_k(β + ε_i)`. -/
theorem bezoutSum_succ [Fintype ι] (e : ι → ℕ) (k : ℕ) (g : (ι →₀ ℕ) → ℝ)
    (β : ι →₀ ℕ) :
    bezoutSum e (k + 1) g β = ∑ i, (e i : ℝ) * bezoutSum e k g (β + Finsupp.single i 1) := by
  simp_rw [bezoutSum, Finset.mul_sum]
  rw [← (Fin.consEquiv fun _ : Fin (k + 1) ↦ ι).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun f _ ↦ ?_
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ]
  rw [add_assoc β]
  ring

/-- The Bézout sum against a nonnegative function is monotone in it. -/
theorem bezoutSum_mono [Fintype ι] (e : ι → ℕ) (k : ℕ)
    {g g' : (ι →₀ ℕ) → ℝ} (h : ∀ γ, g γ ≤ g' γ) (β : ι →₀ ℕ) :
    bezoutSum e k g β ≤ bezoutSum e k g' β :=
  sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left (h _)
    (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)


section Count

variable [Field K] [Finite σ] [Fintype ι] [DecidableEq ι] {b : σ → ι}

omit [DecidableEq ι] in
/-- `|n| + |ι| = |σ|`: the dimension of `ℙ^{n_1} × ⋯ × ℙ^{n_m}`. -/
theorem degree_bottomType_add_card (hb : Function.Surjective b) :
    (bottomType b).degree + Fintype.card ι = Nat.card σ := by
  classical
  have := Fintype.ofFinite σ
  rw [Nat.card_eq_fintype_card]
  have h := degree_coneType_add_card b (V := univ) fun i ↦ by
    obtain ⟨s, hs⟩ := hb i
    exact ⟨s, mem_univ s, hs⟩
  rwa [← bottomType_eq_coneType, card_univ] at h

omit [Finite σ] [DecidableEq ι] in
/-- `∑_{f : Fin k → ι} ∏_j e_{f j} = |e|^k`. -/
theorem sum_prod_eq_pow (e : ι → ℕ) (k : ℕ) :
    ∑ f : Fin k → ι, ∏ j, (e (f j) : ℚ) = ((∑ i, e i : ℕ) : ℚ) ^ k := by
  rw [← Fintype.prod_sum (fun (_ : Fin k) i ↦ (e i : ℚ)), prod_const, card_univ, Fintype.card_fin,
    Nat.cast_sum]

/-- **Counting components** (Rémond 2001, §5). If the degrees of `J` obey the Bézout bound in
dimension `|n| - k`, then `J` has at most `|e|^k` minimal primes of height `k` with `H_𝔮 ≠ 0`:
each of them has dimension `|n| - k` and a positive degree in that dimension. -/
theorem card_le_pow_of_multidegree_le [CharZero K] (hb : Function.Surjective b)
    {J : Ideal (MvPolynomial σ K)} (hJ : J.IsWeightedHomogeneous (multiWeight b)) {k : ℕ}
    (e : ι → ℕ) (hJdeg : (hilbertPoly b J).totalDegree = (bottomType b).degree - k)
    (hbound : ∀ β : ι →₀ ℕ, (bottomType b).degree - k ≤ β.degree →
      multidegree b J β ≤ ∑ f : Fin k → ι, (∏ j, (e (f j) : ℚ)) *
        multidegree b (⊥ : Ideal (MvPolynomial σ K)) (β + ∑ j, Finsupp.single (f j) 1))
    (F : Finset (Ideal (MvPolynomial σ K)))
    (hF : ∀ 𝔮 ∈ F, 𝔮 ∈ J.minimalPrimes ∧ hilbertPoly b 𝔮 ≠ 0 ∧ 𝔮.height = k) :
    #F ≤ (∑ i, e i) ^ k := by
  classical
  have hn := degree_bottomType_add_card hb
  -- Every `𝔮 ∈ F` has dimension `|n| - k` and a positive degree there.
  have hβ : ∀ 𝔮, ∃ β : ι →₀ ℕ, 𝔮 ∈ F →
      β.degree = (bottomType b).degree - k ∧ 1 ≤ multidegree b 𝔮 β := by
    intro 𝔮
    by_cases h𝔮 : 𝔮 ∈ F
    · obtain ⟨hmin, hne, hht⟩ := hF 𝔮 h𝔮
      have := hmin.1.1
      obtain ⟨hdim, β, hβdeg, hβ1⟩ :=
        totalDegree_hilbertPoly_add_height hb 𝔮 (hJ.of_mem_minimalPrimes hmin) hne hht
      exact ⟨β, fun _ ↦ ⟨by omega, hβ1⟩⟩
    · exact ⟨0, fun h ↦ absurd h h𝔮⟩
  choose β hβ using hβ
  obtain ⟨Pr, ℓ, hPr, hℓ, hsum⟩ := multidegree_eq_sum_localLength hb hJ
  have hFPr : F ⊆ Pr := by
    intro 𝔮 h𝔮
    obtain ⟨hmin, hne, -⟩ := hF 𝔮 h𝔮
    have := hmin.1.1
    have hdim := (hβ 𝔮 h𝔮).1
    refine (hPr 𝔮).mpr ⟨inferInstance, hJ.of_mem_minimalPrimes hmin, hmin.1.2, hne, ?_⟩
    obtain ⟨hd, -⟩ := totalDegree_hilbertPoly_add_height hb 𝔮 (hJ.of_mem_minimalPrimes hmin) hne
      (hF 𝔮 h𝔮).2.2
    omega
  have hℓ1 : ∀ 𝔮 ∈ Pr, (1 : ℚ) ≤ ℓ 𝔮 := by
    intro 𝔮 h𝔮
    obtain ⟨hp, -, hJ𝔮, -, -⟩ := (hPr 𝔮).mp h𝔮
    have h0 := Ideal.localLength_ne_zero (𝔭 := 𝔮) hJ𝔮
    rw [hℓ 𝔮 h𝔮] at h0
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast h0)
  have hnn : ∀ 𝔮 ∈ Pr, ∀ γ : ι →₀ ℕ, (bottomType b).degree - k ≤ γ.degree →
      0 ≤ multidegree b 𝔮 γ := by
    intro 𝔮 h𝔮 γ hγ
    obtain ⟨-, h𝔮h, -, -, hd⟩ := (hPr 𝔮).mp h𝔮
    exact mul_nonneg (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (coeff_hilbertPoly_nonneg hb h𝔮h (by omega))
  -- Each fiber of `β` is bounded by a degree of `J`.
  have hfib : ∀ γ ∈ F.image β, ((#(F.filter fun 𝔮 ↦ β 𝔮 = γ) : ℕ) : ℚ) ≤ multidegree b J γ := by
    intro γ hγ
    obtain ⟨𝔮₀, h𝔮₀, rfl⟩ := mem_image.mp hγ
    have hγdeg := (hβ 𝔮₀ h𝔮₀).1
    rw [hsum _ (by omega), card_eq_sum_ones, Nat.cast_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      ((filter_subset (fun 𝔮 ↦ β 𝔮 = β 𝔮₀) F).trans hFPr) fun 𝔮 h𝔮 _ ↦
        mul_nonneg (Nat.cast_nonneg _) (hnn 𝔮 h𝔮 _ hγdeg.ge))
    refine sum_le_sum fun 𝔮 h𝔮 ↦ ?_
    obtain ⟨h𝔮F, h𝔮γ⟩ := mem_filter.mp h𝔮
    rw [Nat.cast_one, ← one_mul (1 : ℚ), ← h𝔮γ]
    exact mul_le_mul (hℓ1 𝔮 (hFPr h𝔮F)) (hβ 𝔮 h𝔮F).2 zero_le_one (by positivity)
  -- Each `f` contributes to at most one `γ`.
  have hone : ∀ f : Fin k → ι, ∑ γ ∈ F.image β,
      multidegree b (⊥ : Ideal (MvPolynomial σ K)) (γ + ∑ j, Finsupp.single (f j) 1) ≤ 1 := by
    intro f
    have hbot : ∀ γ ∈ F.image β, multidegree b (⊥ : Ideal (MvPolynomial σ K))
        (γ + ∑ j, Finsupp.single (f j) 1) =
          if γ + ∑ j, Finsupp.single (f j) 1 = bottomType b then 1 else 0 := by
      intro γ hγ
      obtain ⟨𝔮, h𝔮, rfl⟩ := mem_image.mp hγ
      refine multidegree_bot hb ?_
      rw [map_add, map_sum, (hβ 𝔮 h𝔮).1]
      simp only [Finsupp.degree_single, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one]
      omega
    have hcard : #((F.image β).filter fun γ ↦
        γ + ∑ j, Finsupp.single (f j) 1 = bottomType b) ≤ 1 :=
      card_le_one.mpr fun γ₁ h₁ γ₂ h₂ ↦
        add_right_cancel ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm)
    rw [sum_congr rfl hbot, sum_boole]
    exact_mod_cast hcard
  have hmain : ((#F : ℕ) : ℚ) ≤ ((∑ i, e i : ℕ) : ℚ) ^ k := by
    rw [card_eq_sum_card_image β F, Nat.cast_sum, ← sum_prod_eq_pow]
    calc ∑ γ ∈ F.image β, ((#(F.filter fun 𝔮 ↦ β 𝔮 = γ) : ℕ) : ℚ)
        ≤ ∑ γ ∈ F.image β, multidegree b J γ := sum_le_sum hfib
      _ ≤ ∑ γ ∈ F.image β, ∑ f : Fin k → ι, (∏ j, (e (f j) : ℚ)) *
            multidegree b (⊥ : Ideal (MvPolynomial σ K)) (γ + ∑ j, Finsupp.single (f j) 1) := by
          refine sum_le_sum fun γ hγ ↦ hbound γ ?_
          obtain ⟨𝔮, h𝔮, rfl⟩ := mem_image.mp hγ
          exact (hβ 𝔮 h𝔮).1.ge
      _ = ∑ f : Fin k → ι, (∏ j, (e (f j) : ℚ)) * ∑ γ ∈ F.image β,
            multidegree b (⊥ : Ideal (MvPolynomial σ K)) (γ + ∑ j, Finsupp.single (f j) 1) := by
          rw [sum_comm]
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ f : Fin k → ι, ∏ j, (e (f j) : ℚ) := by
          refine sum_le_sum fun f _ ↦ ?_
          calc (∏ j, (e (f j) : ℚ)) * _ ≤ (∏ j, (e (f j) : ℚ)) * 1 :=
                mul_le_mul_of_nonneg_left (hone f) (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
            _ = _ := mul_one _
  exact_mod_cast hmain

end Count

section Localization

variable {A : Type*} [CommRing A] [IsNoetherianRing A] {𝔭 : Ideal A} [𝔭.IsPrime]

/-- In the localization `A_𝔭`, if the associated primes of `A_𝔭/𝔞` all have height `k`, each of
them contracts to a minimal prime of `𝔞 ∩ A` of height `k`. -/
theorem mem_minimalPrimes_comap_of_mem_associatedPrimes
    {𝔞 : Ideal (Localization.AtPrime 𝔭)} {k : ℕ}
    (hS : ∀ Q ∈ associatedPrimes (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ 𝔞),
      Q.height = k)
    {Q : Ideal (Localization.AtPrime 𝔭)}
    (hQ : Q ∈ associatedPrimes (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ 𝔞)) :
    Q.comap (algebraMap A (Localization.AtPrime 𝔭)) ∈
        (𝔞.comap (algebraMap A (Localization.AtPrime 𝔭))).minimalPrimes ∧
      (Q.comap (algebraMap A (Localization.AtPrime 𝔭))).height = k := by
  set B := Localization.AtPrime 𝔭
  set φ := algebraMap A B
  have hQp : Q.IsPrime := hQ.isPrime
  have h𝔞Q : 𝔞 ≤ Q := by
    have := hQ.annihilator_le
    rwa [Submodule.annihilator_top, Ideal.annihilator_quotient] at this
  have hht : (Q.comap φ).height = k := by
    have h1 := IsLocalization.height_under 𝔭.primeCompl Q
    rw [Ideal.under] at h1
    rw [h1, hS Q hQ]
  have hQ𝔭 : Q.comap φ ≤ 𝔭 :=
    (Ideal.comap_mono (IsLocalRing.le_maximalIdeal hQp.ne_top)).trans
      Localization.AtPrime.under_maximalIdeal.le
  refine ⟨⟨⟨Ideal.comap_isPrime φ Q, Ideal.comap_mono h𝔞Q⟩, fun 𝔮' h𝔮' hle ↦ ?_⟩, hht⟩
  have := h𝔮'.1
  have hdisj : Disjoint (𝔭.primeCompl : Set A) 𝔮' :=
    Set.disjoint_left.mpr fun x hx hx' ↦ hx (hle.trans hQ𝔭 hx')
  have hQ'p : (𝔮'.map φ).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint 𝔭.primeCompl B 𝔮' h𝔮'.1 hdisj
  have hcomap : (𝔮'.map φ).comap φ = 𝔮' :=
    IsLocalization.under_map_of_isPrime_disjoint 𝔭.primeCompl B h𝔮'.1 hdisj
  have h𝔞Q' : 𝔞 ≤ 𝔮'.map φ := by
    rw [← IsLocalization.map_under 𝔭.primeCompl B 𝔞]
    exact Ideal.map_mono h𝔮'.2
  have hQ'Q : 𝔮'.map φ ≤ Q := by
    rw [← IsLocalization.map_under 𝔭.primeCompl B Q]
    exact Ideal.map_mono hle
  obtain ⟨Q'', hQ'', hQ''Q'⟩ := Ideal.exists_minimalPrimes_le h𝔞Q'
  have hQ''S : Q'' ∈ associatedPrimes B (B ⧸ 𝔞) :=
    Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes B (B ⧸ 𝔞)
      (by rwa [Ideal.annihilator_quotient])
  have := hQ''.1.1
  have : Q''.FiniteHeight := ⟨Or.inr (by rw [hS Q'' hQ''S]; exact ENat.natCast_ne_top k)⟩
  have heq : Q'' = Q := Q''.eq_of_le_of_height_le (hQ''Q'.trans hQ'Q)
    (by rw [hS Q hQ, hS Q'' hQ''S])
  rw [← hcomap]
  exact Ideal.comap_mono (heq ▸ hQ''Q')

end Localization

section Chain

variable [Field K] [CharZero K] [Height.AdmissibleAbsValues K] [Fintype σ] [Fintype ι]
  [DecidableEq ι] {b : σ → ι} {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime]

/-- Rémond's chain (2001, §5): `P_1, …, P_k`, natural combinations of the generators with
`∑ a_r ≤ |e|^j`, of height `k` at `𝔭`, whose localized ideals `J_k` have dimension `|n| - k`, obey
the Bézout bound for degrees, and the Bézout bound for heights with the error term
`(∑_j h_m(P_j)) · ∑_g ∏ e_{g j} d(ℙ)`. -/
private theorem exists_chain (hb : Function.Surjective b) (H : MultiprojectiveHeight b)
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b))
    (hne : hilbertPoly b 𝔭 ≠ 0) {e : ι → ℕ} {R : Finset (MvPolynomial σ K)}
    (hR : ∀ r ∈ R, IsWeightedHomogeneous (multiWeight b) r e)
    (h𝔭R : 𝔭 ∈ (Ideal.span (R : Set (MvPolynomial σ K))).minimalPrimes) {t : ℕ}
    (ht : 𝔭.height = t) :
    ∀ k ≤ t, ∃ P : Fin k → MvPolynomial σ K,
      (∀ j : Fin k, ∃ a : MvPolynomial σ K → ℕ, ∑ r ∈ R, a r ≤ (∑ i, e i) ^ (j : ℕ) ∧
        P j = ∑ r ∈ R, a r • r) ∧
      ((Ideal.span (Set.range P)).map
        (algebraMap (MvPolynomial σ K) (Localization.AtPrime 𝔭))).height = k ∧
      (∃ rs : List (Localization.AtPrime 𝔭), rs.length + k = t ∧
        (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭)) ∧
        RingTheory.Sequence.IsRegular (Localization.AtPrime 𝔭 ⧸ (Ideal.span (Set.range P)).map
          (algebraMap (MvPolynomial σ K) (Localization.AtPrime 𝔭))) rs) ∧
      (hilbertPoly b (((Ideal.span (Set.range P)).map
        (algebraMap (MvPolynomial σ K) (Localization.AtPrime 𝔭))).comap
          (algebraMap (MvPolynomial σ K) (Localization.AtPrime 𝔭)))).totalDegree =
        (bottomType b).degree - k ∧
      (∀ β : ι →₀ ℕ, (bottomType b).degree - k ≤ β.degree →
        multidegree b (((Ideal.span (Set.range P)).map
          (algebraMap (MvPolynomial σ K) (Localization.AtPrime 𝔭))).comap
            (algebraMap (MvPolynomial σ K) (Localization.AtPrime 𝔭))) β ≤
          ∑ f : Fin k → ι, (∏ j, (e (f j) : ℚ)) *
            multidegree b (⊥ : Ideal (MvPolynomial σ K)) (β + ∑ j, Finsupp.single (f j) 1)) ∧
      ∀ β : ι →₀ ℕ, β.degree = (bottomType b).degree - k + 1 →
        cycleHeight b H.height (((Ideal.span (Set.range P)).map
          (algebraMap (MvPolynomial σ K) (Localization.AtPrime 𝔭))).comap
            (algebraMap (MvPolynomial σ K) (Localization.AtPrime 𝔭))) β ≤
          bezoutSum e k (H.height ⊥) β +
            (∑ j, max (bombieriLogHeight b (P j)) 0) *
              bezoutSum e (k - 1) (fun γ ↦ (multidegree b (⊥ : Ideal (MvPolynomial σ K)) γ : ℝ))
                β := by
  classical
  set A := Localization.AtPrime 𝔭
  set φ := algebraMap (MvPolynomial σ K) A
  have hinj : Function.Injective φ :=
    IsLocalization.injective A 𝔭.primeCompl_le_nonZeroDivisors
  have hVhom : ∀ v ∈ Submodule.span K (R : Set (MvPolynomial σ K)),
      IsWeightedHomogeneous (multiWeight b) v e := by
    intro v hv
    have : Submodule.span K (R : Set (MvPolynomial σ K)) ≤
        weightedHomogeneousSubmodule K (multiWeight b) e :=
      Submodule.span_le.mpr fun r hr ↦ (mem_weightedHomogeneousSubmodule _ _ _ _).mpr (hR r hr)
    exact (mem_weightedHomogeneousSubmodule _ _ _ _).mp (this hv)
  have hVI : ∀ v ∈ Submodule.span K (R : Set (MvPolynomial σ K)),
      v ∈ Ideal.span (R : Set (MvPolynomial σ K)) := by
    intro v hv
    have : Submodule.span K (R : Set (MvPolynomial σ K)) ≤
        (Ideal.span (R : Set (MvPolynomial σ K))).restrictScalars K :=
      Submodule.span_le.mpr fun r hr ↦ Ideal.subset_span hr
    exact this hv
  have hI𝔭 : Ideal.span (R : Set (MvPolynomial σ K)) ≤ 𝔭 := h𝔭R.1.2
  have hmax : 𝔭.map φ = IsLocalRing.maximalIdeal A := Localization.AtPrime.map_eq_maximalIdeal
  have hcomax : (IsLocalRing.maximalIdeal A).comap φ = 𝔭 := Localization.AtPrime.under_maximalIdeal
  have hdimA : ringKrullDim A = t := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height 𝔭 A, ht]
    rfl
  have hn := degree_bottomType_add_card hb (σ := σ)
  have htn : t ≤ (bottomType b).degree := by
    obtain ⟨hd, -⟩ := totalDegree_hilbertPoly_add_height hb 𝔭 h𝔭 hne ht
    omega
  intro k
  induction k with
  | zero =>
    intro _
    have hJ0 : ((Ideal.span (Set.range (Fin.elim0 : Fin 0 → MvPolynomial σ K))).map φ).comap φ =
        ⊥ := by
      simp only [Set.range_eq_empty, Ideal.span_empty, Ideal.map_bot,
        Ideal.comap_bot_of_injective _ hinj]
    refine ⟨Fin.elim0, fun j ↦ j.elim0, ?_, ?_, ?_, fun β _ ↦ ?_, fun β hβ ↦ ?_⟩
    · simp [Ideal.height_bot]
    · obtain ⟨rs, hlen, hmem, hrs⟩ := IsRegularLocalRing.exists_isRegular (R := A)
      refine ⟨rs, ?_, hmem, ?_⟩
      · have h1 := (isRegularLocalRing_iff A).mp inferInstance
        rw [hdimA] at h1
        rw [hlen, add_zero]
        exact_mod_cast h1
      · rw [show (Ideal.span (Set.range (Fin.elim0 : Fin 0 → MvPolynomial σ K))).map φ = ⊥ by
          simp]
        exact (Submodule.quotEquivOfEqBot ⊥ rfl).isRegular_congr rs |>.mpr hrs
    · rw [hJ0, totalDegree_hilbertPoly_bot hb, Nat.sub_zero]
    · rw [hJ0]
      simp
    · rw [hJ0, cycleHeight_bot hb _ (by omega), bezoutSum_zero]
      simp
  | succ k IH =>
  intro hk
  obtain ⟨P, hPa, hht, ⟨rs, hrslen, hrsmem, hrs⟩, hdeg, hbound, hheight⟩ := IH (by omega)
  clear IH
  have hPV : ∀ j, P j ∈ Submodule.span K (R : Set (MvPolynomial σ K)) := by
    intro j
    obtain ⟨a, -, ha⟩ := hPa j
    rw [ha]
    exact Submodule.sum_mem _ fun r hr ↦ Submodule.smul_of_tower_mem _ _
      (Submodule.subset_span hr)
  set L := Ideal.span (Set.range P)
  set 𝔞 := L.map φ
  set J := 𝔞.comap φ
  have hL : L.IsWeightedHomogeneous (multiWeight b) :=
    isWeightedHomogeneous_span fun _ ⟨j, hj⟩ ↦ ⟨e, hj ▸ hVhom _ (hPV j)⟩
  have hJ : J.IsWeightedHomogeneous (multiWeight b) := isWeightedHomogeneous_comap_map hL
  have hL𝔭 : L ≤ 𝔭 :=
    (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ hVI _ (hPV j))).trans hI𝔭
  have h𝔞m : 𝔞 ≤ IsLocalRing.maximalIdeal A := hmax ▸ Ideal.map_mono hL𝔭
  have h𝔞span : 𝔞 = Ideal.span (Set.range (φ ∘ P)) := by
    rw [Set.range_comp, ← Ideal.map_span]
  set S := associatedPrimes A (A ⧸ 𝔞)
  have hSht : ∀ Q ∈ S, Q.height = k := fun Q hQ ↦
    IsLocalRing.height_eq_of_mem_associatedPrimes hdimA hht hrslen hrsmem hrs hQ
  have havoid : ∀ Q ∈ S,
      ¬ (R : Set (MvPolynomial σ K)) ⊆ (Q.comap φ : Set (MvPolynomial σ K)) := by
    intro Q hQ hRQ
    have := hQ.isPrime
    have hQ𝔭 : Q.comap φ ≤ 𝔭 :=
      (Ideal.comap_mono (IsLocalRing.le_maximalIdeal this.ne_top)).trans hcomax.le
    have heq : Q.comap φ = 𝔭 := le_antisymm hQ𝔭 (h𝔭R.2 ⟨inferInstance,
      Ideal.span_le.mpr hRQ⟩ hQ𝔭)
    have h1 := IsLocalization.height_under 𝔭.primeCompl Q
    rw [Ideal.under, heq, ht, hSht Q hQ] at h1
    norm_cast at h1
    omega
  -- The contracted associated primes: at most `|e|^k` of them (Rémond's `s`).
  set S' : Finset (Ideal (MvPolynomial σ K)) :=
    (associatedPrimes.finite A (A ⧸ 𝔞)).toFinset.image (·.comap φ)
  have hS' : ∀ 𝔮 ∈ S', 𝔮 ∈ J.minimalPrimes ∧ hilbertPoly b 𝔮 ≠ 0 ∧ 𝔮.height = k := by
    intro 𝔮 h𝔮
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp h𝔮
    rw [Set.Finite.mem_toFinset] at hQ
    obtain ⟨hmin, hQht⟩ := mem_minimalPrimes_comap_of_mem_associatedPrimes hSht hQ
    have := hQ.isPrime
    have hQ𝔭 : Q.comap φ ≤ 𝔭 :=
      (Ideal.comap_mono (IsLocalRing.le_maximalIdeal this.ne_top)).trans hcomax.le
    exact ⟨hmin, hilbertPoly_ne_zero_of_le hb (hJ.of_mem_minimalPrimes hmin) h𝔭 hQ𝔭 hne, hQht⟩
  have hcardS' : #S' ≤ (∑ i, e i) ^ k := card_le_pow_of_multidegree_le hb hJ e hdeg hbound S' hS'
  -- Rémond's Lemma 5.1: a small natural combination avoiding them.
  obtain ⟨a, ha, hpS'⟩ := Submodule.exists_sum_nsmul_forall_notMem
    (fun r : R ↦ (r : MvPolynomial σ K))
    (fun 𝔮 : S' ↦ (𝔮 : Ideal (MvPolynomial σ K)).restrictScalars K) (fun 𝔮 ↦ by
      obtain ⟨Q, hQ, hQ𝔮⟩ := mem_image.mp 𝔮.2
      rw [Set.Finite.mem_toFinset] at hQ
      obtain ⟨r, hr, hrQ⟩ := Set.not_subset.mp (havoid Q hQ)
      exact ⟨⟨r, hr⟩, by rw [← hQ𝔮] at *; exact hrQ⟩)
  set p : MvPolynomial σ K := ∑ r : R, a r • (r : MvPolynomial σ K)
  set a' : MvPolynomial σ K → ℕ := fun r ↦ if h : r ∈ R then a ⟨r, h⟩ else 0
  have ha'sum : ∑ r ∈ R, a' r = ∑ r : R, a r := by
    rw [← sum_coe_sort R]
    exact sum_congr rfl fun r _ ↦ by simp [a']
  have hpa' : p = ∑ r ∈ R, a' r • r := by
    rw [← sum_coe_sort R]
    exact sum_congr rfl fun r _ ↦ by simp [a']
  have hpV : p ∈ Submodule.span K (R : Set (MvPolynomial σ K)) :=
    Submodule.sum_mem _ fun r _ ↦ Submodule.smul_of_tower_mem _ _ (Submodule.subset_span r.2)
  have hpS : ∀ Q ∈ S, φ p ∉ Q := by
    intro Q hQ hpQ
    have h𝔮 : Q.comap φ ∈ S' := mem_image.mpr ⟨Q, (Set.Finite.mem_toFinset _).mpr hQ, rfl⟩
    exact hpS' ⟨_, h𝔮⟩ hpQ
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
  have hJ𝔭 : J ≤ 𝔭 := hcomax ▸ Ideal.comap_mono h𝔞m
  have hp0 : p ≠ 0 := by
    intro h0
    apply Ideal.IsPrime.ne_top (inferInstance : 𝔭.IsPrime)
    rw [eq_top_iff]
    refine le_trans ?_ hJ𝔭
    rw [← hcol, h0]
    intro x _
    rw [Submodule.mem_colon_singleton, smul_zero]
    exact J.zero_mem
  set P' : Fin (k + 1) → MvPolynomial σ K := Fin.snoc P p
  set L' := Ideal.span (Set.range P')
  set 𝔞' := L'.map φ
  set J' := 𝔞'.comap φ
  have hLL' : L' = Ideal.span {p} ⊔ L := by
    rw [← Ideal.span_insert]
    exact congrArg Ideal.span (Fin.range_snoc P p)
  have hpL' : p ∈ L' := by
    rw [hLL']
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self p)
  have hLL'le : L ≤ L' := by
    rw [hLL']
    exact le_sup_right
  have hPV' : ∀ j, P' j ∈ Submodule.span K (R : Set (MvPolynomial σ K)) := by
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa [P'] using hpV
    · simpa [P'] using hPV i
  have hL' : L'.IsWeightedHomogeneous (multiWeight b) :=
    isWeightedHomogeneous_span fun _ ⟨j, hj⟩ ↦ ⟨e, hj ▸ hVhom _ (hPV' j)⟩
  have hJ' : J'.IsWeightedHomogeneous (multiWeight b) := isWeightedHomogeneous_comap_map hL'
  have hJp : (J ⊔ Ideal.span {p}).IsWeightedHomogeneous (multiWeight b) :=
    hJ.sup (isWeightedHomogeneous_span fun x hx ↦ ⟨e, (Set.mem_singleton_iff.mp hx) ▸ hp⟩)
  have hJJ' : J ⊔ Ideal.span {p} ≤ J' := by
    refine sup_le (Ideal.comap_mono (Ideal.map_mono hLL'le)) ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.le_comap_map hpL'
  have h1 := totalDegree_hilbertPoly_sup_span_singleton_le_of_colon_eq hb hJ hp hp0 hcol
  have h2 := totalDegree_hilbertPoly_le_of_le hb hJp hJ' hJJ'
  have hL'𝔭 : L' ≤ 𝔭 :=
    (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ hVI _ (hPV' j))).trans hI𝔭
  have h𝔞'm : 𝔞' ≤ IsLocalRing.maximalIdeal A := hmax ▸ Ideal.map_mono hL'𝔭
  have h𝔞'top : 𝔞' ≠ ⊤ := ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal A).ne_top h𝔞'm
  have h𝔞'span : 𝔞' = Ideal.span (Set.range (φ ∘ P')) := by
    rw [Set.range_comp, ← Ideal.map_span]
  have hht' : 𝔞'.height = (k + 1 : ℕ) := by
    refine le_antisymm ?_ ?_
    · have hs : ((univ.image (φ ∘ P') : Finset A) : Set A) = Set.range (φ ∘ P') := by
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
      rw [hSht Q hQS] at this
      exact_mod_cast this
  -- The depth of `A / 𝔞'` is one less.
  obtain ⟨rs', hlen', hmem', hrs'⟩ : ∃ rs' : List A, rs'.length + (k + 1) = t ∧
      (∀ r ∈ rs', r ∈ IsLocalRing.maximalIdeal A) ∧ RingTheory.Sequence.IsRegular (A ⧸ 𝔞') rs' := by
    have h𝔞' : 𝔞' = 𝔞 ⊔ Ideal.span {φ p} := by
      change L'.map φ = _
      rw [hLL', Ideal.map_sup, Ideal.map_span, Set.image_singleton, sup_comm]
    have hpm : φ p ∈ IsLocalRing.maximalIdeal A :=
      hmax ▸ Ideal.mem_map_of_mem φ (hI𝔭 (hVI p hpV))
    have hpreg : IsSMulRegular (A ⧸ 𝔞) (φ p) := by
      intro v w hvw
      rw [← sub_eq_zero]
      by_contra hne
      have hmem : φ p ∈ ⋃ Q ∈ S, (Q : Set A) := by
        rw [biUnion_associatedPrimes_eq_zero_divisors]
        exact ⟨v - w, hne, by simp only [smul_sub, hvw, sub_self]⟩
      obtain ⟨Q, hQ, hpQ⟩ := Set.mem_iUnion₂.mp hmem
      exact hpS Q hQ hpQ
    obtain ⟨rs', hlen', hmem', hrs'⟩ := IsLocalRing.exists_isRegular_quotient_sup 𝔞
      (n := rs.length - 1) (by omega) hrsmem hrs hpm hpreg
    exact ⟨rs', by omega, hmem', h𝔞' ▸ hrs'⟩
  -- The exact dimension of `J_{k+1}`, from a component of height `k + 1`.
  have hdeg' : (hilbertPoly b J').totalDegree = (bottomType b).degree - (k + 1) := by
    refine le_antisymm (h2.trans (h1.trans (by omega))) ?_
    have hSht' : ∀ Q ∈ associatedPrimes A (A ⧸ 𝔞'), Q.height = (k + 1 : ℕ) := fun Q hQ ↦
      IsLocalRing.height_eq_of_mem_associatedPrimes hdimA hht' hlen' hmem' hrs' hQ
    have : Nontrivial (A ⧸ 𝔞') := Ideal.Quotient.nontrivial_iff.mpr h𝔞'top
    obtain ⟨Q, hQ⟩ := associatedPrimes.nonempty A (A ⧸ 𝔞')
    obtain ⟨hmin, hQht⟩ := mem_minimalPrimes_comap_of_mem_associatedPrimes hSht' hQ
    have := hQ.isPrime
    have hQ𝔭 : Q.comap φ ≤ 𝔭 :=
      (Ideal.comap_mono (IsLocalRing.le_maximalIdeal this.ne_top)).trans hcomax.le
    have h𝔮h := hJ'.of_mem_minimalPrimes hmin
    have h𝔮ne := hilbertPoly_ne_zero_of_le hb h𝔮h h𝔭 hQ𝔭 hne
    obtain ⟨hd, -⟩ := totalDegree_hilbertPoly_add_height hb (Q.comap φ) h𝔮h h𝔮ne hQht
    have := totalDegree_hilbertPoly_le_of_le (L := Q.comap φ) hb hJ' h𝔮h hmin.1.2
    omega
  refine ⟨P', fun j ↦ ?_, hht', ⟨rs', hlen', hmem', hrs'⟩, hdeg', fun β hβ ↦ ?_, fun β hβ ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · refine ⟨a', ?_, by simpa [P'] using hpa'⟩
      rw [ha'sum, Fin.val_last]
      exact ha.trans ((Fintype.card_coe S').trans_le hcardS')
    · obtain ⟨c, hc, hcP⟩ := hPa i
      exact ⟨c, by simpa using hc, by simpa [P'] using hcP⟩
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
  · -- The heights along the chain.
    set D : (ι →₀ ℕ) → ℝ := fun γ ↦ (multidegree b (⊥ : Ideal (MvPolynomial σ K)) γ : ℝ)
    set Sk := ∑ j, max (bombieriLogHeight b (P j)) 0
    have hSk : 0 ≤ Sk := sum_nonneg fun _ _ ↦ le_max_right _ _
    have hβk : β.degree = (bottomType b).degree - k := by omega
    have hdJ : (multidegree b J β : ℝ) ≤ bezoutSum e k D β := by
      have := hbound β hβk.ge
      simp only [bezoutSum, D]
      exact_mod_cast this
    have hdJ0 : (0 : ℝ) ≤ multidegree b J β := by
      have : (0 : ℚ) ≤ multidegree b J β :=
        mul_nonneg (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          (coeff_hilbertPoly_nonneg hb hJ (α := β) (by omega))
      exact_mod_cast this
    have hstep : ∑ i, (e i : ℝ) * (Sk * bezoutSum e (k - 1) D (β + Finsupp.single i 1)) =
        Sk * bezoutSum e k D β := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp [Sk]
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel, bezoutSum_succ, Finset.mul_sum]
        exact sum_congr rfl fun i _ ↦ by ring
    have hS' : ∑ j, max (bombieriLogHeight b (P' j)) 0 = Sk + max (bombieriLogHeight b p) 0 := by
      rw [Fin.sum_univ_castSucc]
      simp [P', Sk]
    calc cycleHeight b H.height J' β ≤ cycleHeight b H.height (J ⊔ Ideal.span {p}) β :=
          cycleHeight_le_of_le hb H.height_nonneg hJp hJ' hJJ' (by omega)
      _ ≤ ∑ i, (e i : ℝ) * cycleHeight b H.height J (β + Finsupp.single i 1) +
            (multidegree b J β : ℝ) * bombieriLogHeight b p :=
          H.cycleHeight_sup_le J p e hJ hp hcol β (by omega) (by omega)
      _ ≤ ∑ i, (e i : ℝ) * (bezoutSum e k (H.height ⊥) (β + Finsupp.single i 1) +
            Sk * bezoutSum e (k - 1) D (β + Finsupp.single i 1)) +
            bezoutSum e k D β * max (bombieriLogHeight b p) 0 := by
          refine add_le_add (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (hheight _ ?_) (Nat.cast_nonneg _)) ?_
          · rw [map_add, Finsupp.degree_single]
            omega
          · exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hdJ0).trans
              (mul_le_mul_of_nonneg_right hdJ (le_max_right _ _))
      _ = bezoutSum e (k + 1) (H.height ⊥) β +
            (Sk + max (bombieriLogHeight b p) 0) * bezoutSum e k D β := by
          rw [bezoutSum_succ, add_mul, ← hstep]
          simp only [mul_add, Finset.sum_add_distrib]
          ring
      _ = _ := by rw [hS', Nat.add_sub_cancel]

/-- **The arithmetic excess Bézout inequality** (Rémond 2001, Prop. 3.2, height part, before the
heights `h_m(P_j)` are estimated). Let `R` be a finite family of multihomogeneous polynomials of
multidegree `e`, `𝔭` a multihomogeneous prime of positive-dimensional type, minimal over `(R)`,
of height `t`, and `H` a multiprojective height theory. Then there are
`P_1, …, P_t`, natural combinations `P_{j+1} = ∑_r a_r r` with `∑_r a_r ≤ |e|^j`, such that
`dim 𝔭 = |n| - t` and, for `|β| = dim 𝔭 + 1`,
`ℓ(K[X]_𝔭/(P)_𝔭) · h_β(𝔭) ≤ ∑_f ∏_j e_{f j} h_{β + ∑ ε_{f j}}(ℙ)
  + (∑_j max(h_m(P_j), 0)) ∑_g ∏_j e_{g j} d_{β + ∑ ε_{g j}}(ℙ)`,
with `f : Fin t → ι` and `g : Fin (t - 1) → ι`. -/
theorem exists_localLength_mul_height_le (hb : Function.Surjective b)
    (H : MultiprojectiveHeight b)
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b)) (hne : hilbertPoly b 𝔭 ≠ 0) {e : ι → ℕ}
    {R : Finset (MvPolynomial σ K)} (hR : ∀ r ∈ R, IsWeightedHomogeneous (multiWeight b) r e)
    (h𝔭R : 𝔭 ∈ (Ideal.span (R : Set (MvPolynomial σ K))).minimalPrimes) {t : ℕ}
    (ht : 𝔭.height = t) :
    ∃ P : Fin t → MvPolynomial σ K,
      (∀ j : Fin t, ∃ a : MvPolynomial σ K → ℕ, ∑ r ∈ R, a r ≤ (∑ i, e i) ^ (j : ℕ) ∧
        P j = ∑ r ∈ R, a r • r) ∧
      ∃ ℓ : ℕ, Ideal.localLength 𝔭 (Ideal.span (Set.range P)) = ℓ ∧
        (hilbertPoly b 𝔭).totalDegree + t = (bottomType b).degree ∧
        ∀ β : ι →₀ ℕ, β.degree = (bottomType b).degree - t + 1 →
          (ℓ : ℝ) * H.height 𝔭 β ≤ bezoutSum e t (H.height ⊥) β +
            (∑ j, max (bombieriLogHeight b (P j)) 0) *
              bezoutSum e (t - 1) (fun γ ↦ (multidegree b (⊥ : Ideal (MvPolynomial σ K)) γ : ℝ))
                β := by
  classical
  obtain ⟨P, hPa, hht, -, -, -, hheight⟩ := exists_chain hb H h𝔭 hne hR h𝔭R ht t le_rfl
  set A := Localization.AtPrime 𝔭
  set φ := algebraMap (MvPolynomial σ K) A
  set L := Ideal.span (Set.range P)
  set 𝔞 := L.map φ
  set J := 𝔞.comap φ
  have hPV : ∀ j, P j ∈ Ideal.span (R : Set (MvPolynomial σ K)) := by
    intro j
    obtain ⟨a, -, ha⟩ := hPa j
    rw [ha]
    exact Ideal.sum_mem _ fun r hr ↦ Submodule.smul_of_tower_mem _ _ (Ideal.subset_span hr)
  have hcomax : (IsLocalRing.maximalIdeal A).comap φ = 𝔭 := Localization.AtPrime.under_maximalIdeal
  have hmax : 𝔭.map φ = IsLocalRing.maximalIdeal A := Localization.AtPrime.map_eq_maximalIdeal
  have hL𝔭 : L ≤ 𝔭 :=
    (Ideal.span_le.mpr (Set.range_subset_iff.mpr hPV)).trans h𝔭R.1.2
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
  have hprimes : ∀ 𝔮 : Ideal (MvPolynomial σ K), 𝔮.IsPrime → J ≤ 𝔮 → 𝔭 ≤ 𝔮 := by
    intro 𝔮 h𝔮 hJ𝔮 x hx
    have : φ x ∈ 𝔞.radical := by
      rw [← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
      intro Q' hQ'
      have : x ∈ Ideal.comap φ Q' := (hmin Q' hQ').symm ▸ hx
      exact this
    obtain ⟨n, hn⟩ := (Ideal.mem_radical_iff).mp this
    exact h𝔮.mem_of_pow_mem n (hJ𝔮 (by rw [Ideal.mem_comap, map_pow]; exact hn))
  have h𝔭J : 𝔭 ∈ J.minimalPrimes :=
    ⟨⟨inferInstance, hJ𝔭⟩, fun 𝔮 h𝔮 _ ↦ hprimes 𝔮 h𝔮.1 h𝔮.2⟩
  have hlen : Ideal.localLength 𝔭 J = Ideal.localLength 𝔭 L := by
    unfold Ideal.localLength
    rw [IsLocalization.map_under 𝔭.primeCompl]
  have hfin : Ideal.localLength 𝔭 L ≠ ⊤ := hlen ▸ Ideal.localLength_ne_top_of_mem_minimalPrimes h𝔭J
  obtain ⟨hdim, -⟩ := totalDegree_hilbertPoly_add_height hb 𝔭 h𝔭 hne ht
  have hn := degree_bottomType_add_card hb (σ := σ)
  refine ⟨P, hPa, (Ideal.localLength 𝔭 L).toNat, ENat.natCast_toNat hfin |>.symm, by omega,
    fun β hβ ↦ ?_⟩
  have hcyc := cycleHeight_eq_of_forall_le H.height hJ𝔭 hprimes hne (β := β) (by omega)
  rw [primeMult_eq, hlen] at hcyc
  rw [← hcyc]
  exact hheight β hβ

end Chain

end MvPolynomial

end
end IntervalSource61

-- Upstream file STForMathlib/Data/Nat/Choose/MultinomialSum.lean
section IntervalSource62
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/







-- Used only inside proofs.





/-!
# The sum of the inverse multinomial coefficients

For a finite set `s` with `|s| = n + 1` and any `d`, the inverses of the multinomial coefficients
of degree `d` sum to at most `e^{2√n}`:
`∑_{|m| = d} m₀! ⋯ mₙ! / d! ≤ e^{2√n}` (`Finset.sum_inv_multinomial_le`).

This is G. Rémond, *Sur le théorème du produit*, J. Théor. Nombres Bordeaux **13** (2001),
Lemma 5.2, which bounds the height of a sum of monomials in Rémond's normalization. The
combinatorial half follows Rémond: grouping the `m` by their support reduces to the sums `g(T, d)`
over `m` with support exactly `T`, which satisfy the recurrence
`|T| (d + 1) g(T, d + 1) = (d + |T|) g(T, d) + ∑_{t ∈ T} g(T ∖ {t}, d)`
(`Finset.card_mul_posFactSum_succ`, an identity of natural numbers proved by the bijection
`m ↦ m - e_t`). It gives `g(T, d) ≤ 2r/(r + 1)!` for `|T| = r ≥ 1`. The analytic half is not
Rémond's, who uses Stirling's formula and numerical checks for small `n`: the term
`C(n + 1, j + 1) · 2/(j + 1)!` is at most the sum of the terms of degrees `2j + 1` and `2j + 2`
of the series of `e^{2√n}`, because `C(2j + 1, j) ≤ 4^j`.
-/



open Nat

namespace Finset

variable {σ : Type*} [DecidableEq σ]

/-- The `m` of degree `d` with support exactly `T`. -/
noncomputable def posAntidiag (T : Finset σ) (d : ℕ) : Finset (σ →₀ ℕ) :=
  {m ∈ T.finsuppAntidiag d | m.support = T}

theorem mem_posAntidiag {T : Finset σ} {d : ℕ} {m : σ →₀ ℕ} :
    m ∈ T.posAntidiag d ↔ ∑ t ∈ T, m t = d ∧ m.support = T := by
  rw [posAntidiag, mem_filter, mem_finsuppAntidiag]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.le⟩, h.2⟩⟩

/-- `∑ m₀! ⋯ mₖ!` over the `m` of degree `d` with support exactly `T`; divided by `d!` it is
Rémond's `g`. -/
noncomputable def posFactSum (T : Finset σ) (d : ℕ) : ℕ :=
  ∑ m ∈ T.posAntidiag d, ∏ t ∈ T, (m t)!

theorem posAntidiag_eq_empty {T : Finset σ} {d : ℕ} (hd : d < #T) : T.posAntidiag d = ∅ := by
  refine eq_empty_of_forall_notMem fun m hm ↦ ?_
  obtain ⟨hsum, hsupp⟩ := mem_posAntidiag.mp hm
  have : #T ≤ d := by
    rw [← hsum, card_eq_sum_ones]
    refine sum_le_sum fun t ht ↦ ?_
    rw [← hsupp, Finsupp.mem_support_iff] at ht
    omega
  omega

omit [DecidableEq σ] in
/-- The support of `m + e_t` when `t` lies in the support of `m`. -/
private theorem support_add_single_of_mem {T : Finset σ} {m : σ →₀ ℕ} (hm : m.support = T)
    {t : σ} (ht : t ∈ T) : (m + Finsupp.single t 1).support = T := by
  classical
  ext s
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, ← hm,
    Finsupp.mem_support_iff]
  by_cases hts : t = s
  · subst hts
    simpa using Finsupp.mem_support_iff.mp (hm ▸ ht)
  · simp [hts]

omit [DecidableEq σ] in
/-- The support of `c + e_t` when `c` has support `T ∖ {t}`. -/
private theorem support_add_single_of_erase [DecidableEq σ] {T : Finset σ} {c : σ →₀ ℕ} {t : σ}
    (hc : c.support = T.erase t) (ht : t ∈ T) : (c + Finsupp.single t 1).support = T := by
  ext s
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply]
  by_cases hts : t = s
  · subst hts
    simp [ht]
  · simp only [hts, ↓reduceIte, add_zero]
    rw [← Finsupp.mem_support_iff, hc, mem_erase]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Ne.symm hts, h⟩⟩

omit [DecidableEq σ] in
private theorem sum_add_single {T : Finset σ} (m : σ →₀ ℕ) {t : σ} (ht : t ∈ T) :
    ∑ s ∈ T, (m + Finsupp.single t 1 : σ →₀ ℕ) s = ∑ s ∈ T, m s + 1 := by
  classical
  simp_rw [Finsupp.add_apply, sum_add_distrib, Finsupp.single_apply]
  simp [ht]

private theorem prod_factorial_add_single {T : Finset σ} (m : σ →₀ ℕ) {t : σ} (ht : t ∈ T) :
    ∏ s ∈ T, ((m + Finsupp.single t 1 : σ →₀ ℕ) s)! =
      (m t + 1) * (m t)! * ∏ s ∈ T.erase t, (m s)! := by
  rw [← mul_prod_erase T _ ht, Finsupp.add_apply, Finsupp.single_eq_same, factorial_succ]
  congr 1
  refine prod_congr rfl fun s hs ↦ ?_
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_mem_erase hs), add_zero]

omit [DecidableEq σ] in
/-- `m - e_t + e_t = m` when `m_t ≠ 0`. -/
private theorem sub_single_add_single {m : σ →₀ ℕ} {t : σ} (hmt : m t ≠ 0) :
    m - Finsupp.single t 1 + Finsupp.single t 1 = m := by
  refine tsub_add_cancel_of_le ?_
  rw [Finsupp.single_le_iff]
  omega

/-- The part of `posFactSum T (d + 1)` with `m_t ≥ 2`. -/
private theorem sum_filter_ne_one {T : Finset σ} {t : σ} (ht : t ∈ T) (d : ℕ) :
    ∑ m ∈ T.posAntidiag (d + 1) with m t ≠ 1, ∏ s ∈ T, (m s)! =
      ∑ a ∈ T.posAntidiag d, (a t + 1) * ∏ s ∈ T, (a s)! := by
  symm
  refine sum_nbij' (· + Finsupp.single t 1) (· - Finsupp.single t 1) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨hsum, hsupp⟩ := mem_posAntidiag.mp ha
    have hat : a t ≠ 0 := Finsupp.mem_support_iff.mp (hsupp ▸ ht)
    simp only [mem_filter, mem_posAntidiag]
    refine ⟨⟨by rw [sum_add_single a ht, hsum], support_add_single_of_mem hsupp ht⟩, ?_⟩
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  · intro m hm
    simp only [mem_filter, mem_posAntidiag] at hm
    obtain ⟨⟨hsum, hsupp⟩, h1⟩ := hm
    have hmt : m t ≠ 0 := Finsupp.mem_support_iff.mp (hsupp ▸ ht)
    have hsupp' : (m - Finsupp.single t 1).support = T := by
      ext s
      rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_apply, ← hsupp,
        Finsupp.mem_support_iff]
      by_cases hts : t = s
      · subst hts
        simp only [↓reduceIte]
        omega
      · simp [hts]
    rw [mem_posAntidiag]
    refine ⟨?_, hsupp'⟩
    have := sum_add_single (m - Finsupp.single t 1) ht
    rw [sub_single_add_single hmt, hsum] at this
    omega
  · intro a _
    exact add_tsub_cancel_right a _
  · intro m hm
    simp only [mem_filter, mem_posAntidiag] at hm
    exact sub_single_add_single (Finsupp.mem_support_iff.mp (hm.1.2 ▸ ht))
  · intro a _
    rw [prod_factorial_add_single a ht, ← mul_prod_erase T _ ht, mul_assoc]

/-- The part of `posFactSum T (d + 1)` with `m_t = 1`. -/
private theorem sum_filter_eq_one {T : Finset σ} {t : σ} (ht : t ∈ T) (d : ℕ) :
    ∑ m ∈ T.posAntidiag (d + 1) with m t = 1, ∏ s ∈ T, (m s)! = posFactSum (T.erase t) d := by
  symm
  refine sum_nbij' (· + Finsupp.single t 1) (· - Finsupp.single t 1) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    rw [mem_posAntidiag] at hc
    obtain ⟨hsum, hsupp⟩ := hc
    have hct : c t = 0 := Finsupp.notMem_support_iff.mp (by simp [hsupp])
    simp only [mem_filter, mem_posAntidiag]
    refine ⟨⟨?_, support_add_single_of_erase hsupp ht⟩, by simp [hct]⟩
    rw [sum_add_single c ht, ← add_sum_erase T _ ht, hct, zero_add, hsum]
  · intro m hm
    simp only [mem_filter, mem_posAntidiag] at hm
    obtain ⟨⟨hsum, hsupp⟩, h1⟩ := hm
    rw [mem_posAntidiag]
    have hsupp' : (m - Finsupp.single t 1).support = T.erase t := by
      ext s
      rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_apply, mem_erase, ← hsupp,
        Finsupp.mem_support_iff]
      by_cases hts : t = s
      · subst hts
        simp [h1]
      · simp [hts, Ne.symm hts]
    refine ⟨?_, hsupp'⟩
    rw [← add_sum_erase T _ ht, h1] at hsum
    have : ∑ s ∈ T.erase t, (m - Finsupp.single t 1 : σ →₀ ℕ) s = ∑ s ∈ T.erase t, m s :=
      sum_congr rfl fun s hs ↦ by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (ne_of_mem_erase hs), Nat.sub_zero]
    omega
  · intro c _
    exact add_tsub_cancel_right c _
  · intro m hm
    simp only [mem_filter, mem_posAntidiag] at hm
    exact sub_single_add_single (by omega)
  · intro c hc
    rw [mem_posAntidiag] at hc
    have hct : c t = 0 := Finsupp.notMem_support_iff.mp (by simp [hc.2])
    rw [prod_factorial_add_single c ht, hct]
    simp

/-- **Rémond's recurrence**, as an identity of natural numbers:
`|T| · ∑_{|m| = d + 1} ∏ m_t! = (d + |T|) · ∑_{|m| = d} ∏ m_t! + ∑_t ∑_{|c| = d} ∏ c_s!`, the sums
over `m` with support `T` and `c` with support `T ∖ {t}`. -/
theorem card_mul_posFactSum_succ (T : Finset σ) (d : ℕ) :
    #T * posFactSum T (d + 1) =
      (d + #T) * posFactSum T d + ∑ t ∈ T, posFactSum (T.erase t) d := by
  have h : ∀ t ∈ T, posFactSum T (d + 1) =
      ∑ a ∈ T.posAntidiag d, (a t + 1) * ∏ s ∈ T, (a s)! + posFactSum (T.erase t) d := by
    intro t ht
    rw [← sum_filter_ne_one ht, ← sum_filter_eq_one ht, posFactSum]
    exact (sum_filter_not_add_sum_filter _ (fun m : σ →₀ ℕ ↦ m t = 1) _).symm
  rw [card_eq_sum_ones, sum_mul, sum_congr rfl fun t ht ↦ by rw [one_mul, h t ht],
    sum_add_distrib, sum_comm, posFactSum, mul_sum]
  congr 1
  refine sum_congr rfl fun a ha ↦ ?_
  rw [← sum_mul, sum_add_distrib, (mem_posAntidiag.mp ha).1, ← card_eq_sum_ones]

/-- The bound for `g(T, d)`, `|T| = r`: `0` below `d = r`, `1/r!` at `d = r`, then `2r/(r + 1)!`. -/
private noncomputable def bound (r d : ℕ) : ℝ :=
  if d < r then 0 else if d = r then 1 / (r ! : ℝ) else 2 * r / ((r + 1)! : ℝ)

private theorem bound_nonneg (r d : ℕ) : 0 ≤ bound r d := by
  unfold bound
  split_ifs <;> positivity

/-- The bound propagates through Rémond's recurrence. -/
private theorem bound_step (r d : ℕ) :
    (d + r + 1 : ℝ) * bound (r + 1) d + (r + 1) * bound r d ≤
      (r + 1) * (d + 1) * bound (r + 1) (d + 1) := by
  have hf1 : ((r + 1)! : ℝ) = (r + 1) * r ! := by push_cast [factorial_succ]; ring
  have hf2 : ((r + 1 + 1)! : ℝ) = (r + 2) * (r + 1) * r ! := by
    push_cast [factorial_succ]; ring
  have hr : (0 : ℝ) < r ! := by positivity
  unfold bound
  rcases lt_trichotomy d r with hd | rfl | hd
  · simp [hd, show d + 1 < r + 1 by omega, show d < r + 1 by omega]
  · simp only [lt_irrefl, ↓reduceIte, lt_add_iff_pos_right, Nat.lt_one_iff]
    rw [hf1]
    field_simp
    simp
  · rcases Nat.lt_or_ge (r + 1) d with hd' | hd'
    · simp only [show ¬d < r + 1 by omega, show d ≠ r + 1 by omega, show ¬d < r by omega,
        show d ≠ r by omega, show ¬d + 1 < r + 1 by omega, show d + 1 ≠ r + 1 by omega,
        ↓reduceIte]
      rw [hf2, hf1]
      push_cast
      field_simp
      have : (r : ℝ) + 2 ≤ d := by exact_mod_cast hd'
      nlinarith
    · obtain rfl : d = r + 1 := by omega
      simp only [lt_irrefl, ↓reduceIte, show ¬r + 1 < r by omega, show r + 1 ≠ r by omega,
        show ¬r + 1 + 1 < r + 1 by omega, show r + 1 + 1 ≠ r + 1 by omega]
      rw [hf2, hf1]
      push_cast
      field_simp
      ring_nf
      exact le_rfl

/-- **Rémond's bound for `g`.** `g(T, d) = (∑ ∏ m_t!)/d! ≤ bound |T| d`. -/
private theorem posFactSum_div_le (T : Finset σ) (d : ℕ) :
    (posFactSum T d : ℝ) / d ! ≤ bound #T d := by
  induction h : #T generalizing T d with
  | zero =>
    obtain rfl := card_eq_zero.mp h
    rcases eq_or_ne d 0 with rfl | hd
    · simpa [posFactSum, posAntidiag, bound] using (card_filter_le _ _).trans (by simp)
    · simp [posFactSum, posAntidiag, finsuppAntidiag_empty_of_ne_zero hd, bound, hd]
  | succ r ih =>
    induction d with
    | zero =>
      rw [posFactSum, posAntidiag_eq_empty (by omega)]
      simpa using bound_nonneg _ _
    | succ d ihd =>
      have hrec := congrArg (Nat.cast : ℕ → ℝ) (card_mul_posFactSum_succ T d)
      rw [h] at hrec
      push_cast at hrec
      have hd : (d ! : ℝ) ≠ 0 := by positivity
      have hdf : ((d + 1)! : ℝ) = (d + 1) * d ! := by push_cast [factorial_succ]; ring
      have hsum : ∑ t ∈ T, (posFactSum (T.erase t) d : ℝ) / d ! ≤ (r + 1) * bound r d := by
        refine (sum_le_sum fun t ht ↦ ih (T.erase t) d ?_).trans ?_
        · rw [card_erase_of_mem ht, h, Nat.add_sub_cancel]
        · rw [sum_const, h, nsmul_eq_mul]
          push_cast
          exact le_rfl
      have hpos : (0 : ℝ) < (r + 1) * (d + 1) := by positivity
      refine le_of_mul_le_mul_left ?_ hpos
      calc (r + 1) * (d + 1) * ((posFactSum T (d + 1) : ℝ) / (d + 1)!)
          = (d + r + 1) * ((posFactSum T d : ℝ) / d !) +
              ∑ t ∈ T, (posFactSum (T.erase t) d : ℝ) / d ! := by
            rw [hdf, ← Finset.sum_div]
            field_simp
            linear_combination hrec
        _ ≤ (d + r + 1) * bound (r + 1) d + (r + 1) * bound r d := by gcongr
        _ ≤ (r + 1) * (d + 1) * bound (r + 1) (d + 1) := bound_step r d

/-- **Grouping by support.** `∑_{|m| = d} 1/C(d; m) = ∑_{T ⊆ S} g(T, d)`. -/
theorem sum_inv_multinomial_eq (S : Finset σ) (d : ℕ) :
    ∑ m ∈ S.finsuppAntidiag d, ((multinomial S m : ℕ) : ℝ)⁻¹ =
      ∑ T ∈ S.powerset, (posFactSum T d : ℝ) / d ! := by
  rw [← sum_fiberwise_of_maps_to (g := Finsupp.support) (t := S.powerset)
    fun m hm ↦ mem_powerset.mpr (mem_finsuppAntidiag.mp hm).2]
  refine sum_congr rfl fun T hT ↦ ?_
  have hTS := mem_powerset.mp hT
  have hsub : ∀ m : σ →₀ ℕ, m.support = T → ∑ t ∈ T, m t = ∑ s ∈ S, m s := fun m hm ↦
    sum_subset hTS fun s _ hs ↦ Finsupp.notMem_support_iff.mp (by rwa [hm])
  have hset : {m ∈ S.finsuppAntidiag d | m.support = T} = T.posAntidiag d := by
    ext m
    rw [mem_filter, mem_finsuppAntidiag, mem_posAntidiag]
    constructor
    · rintro ⟨⟨hsum, -⟩, hm⟩
      exact ⟨(hsub m hm).trans hsum, hm⟩
    · rintro ⟨hsum, hm⟩
      exact ⟨⟨(hsub m hm).symm.trans hsum, by rw [hm]; exact hTS⟩, hm⟩
  rw [hset, posFactSum, Nat.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun m hm ↦ ?_
  obtain ⟨hsum, hsupp⟩ := mem_posAntidiag.mp hm
  have hprod : ∏ s ∈ S, (m s)! = ∏ t ∈ T, (m t)! :=
    (prod_subset hTS fun s _ hs ↦ by
      rw [Finsupp.notMem_support_iff.mp (by rwa [hsupp]), factorial_zero]).symm
  have hspec := multinomial_spec S m
  rw [hprod, ← hsub m hsupp, hsum] at hspec
  have hpos : (0 : ℝ) < multinomial S m := by exact_mod_cast multinomial_pos S m
  rw [← hspec, Nat.cast_mul, inv_eq_one_div, eq_div_iff (by positivity)]
  field_simp

private theorem bound_succ_le (k d : ℕ) : bound (k + 1) d ≤ 2 / ((k + 1)! : ℝ) := by
  have hk : (0 : ℝ) < (k + 1)! := by positivity
  unfold bound
  split_ifs
  · positivity
  · gcongr
    norm_num
  · rw [show k + 1 + 1 = k + 2 by ring, factorial_succ (k + 1)]
    push_cast
    rw [div_le_div_iff₀ (by positivity) hk]
    nlinarith

private theorem bound_one_le (d : ℕ) : bound 1 d ≤ 1 := by
  unfold bound
  split_ifs <;> norm_num [factorial]

/-- Pairing the terms of degrees `2j + 1` and `2j + 2` of a series. -/
private theorem sum_pairs_le {summand : ℕ → ℝ} (hsummand : ∀ m, 0 ≤ summand m) (K : ℕ) :
    ∑ j ∈ range K, (summand (2 * j + 1) + summand (2 * j + 2)) ≤ ∑ m ∈ range (2 * K + 1), summand m := by
  induction K with
  | zero => simpa using hsummand 0
  | succ K ih =>
    rw [sum_range_succ, show 2 * (K + 1) + 1 = 2 * K + 1 + 1 + 1 by ring, sum_range_succ,
      sum_range_succ]
    linarith

/-- The term `C(n + 1, j + 1) · 2/(j + 1)!` against the series of `e^{2√n}`. -/
private theorem choose_mul_le (n j : ℕ) (hn : 1 ≤ n) :
    ((n + 1).choose (j + 1) : ℝ) * (2 / (j + 1)!) ≤
      (2 * √n) ^ (2 * j + 1) / (2 * j + 1)! + (2 * √n) ^ (2 * j + 2) / (2 * j + 2)! := by
  have hsq : (√n : ℝ) ^ 2 = n := Real.sq_sqrt (by positivity)
  have hs1 : (1 : ℝ) ≤ √n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hx1 : (2 * √n : ℝ) ^ (2 * j + 1) = 2 * 4 ^ j * n ^ j * √n := by
    have : (√n : ℝ) ^ (2 * j + 1) = n ^ j * √n := by rw [pow_succ, pow_mul, hsq]
    rw [mul_pow, this, pow_succ, pow_mul]
    norm_num
    ring
  have hx2 : (2 * √n : ℝ) ^ (2 * j + 2) = 4 ^ (j + 1) * n ^ (j + 1) := by
    rw [show 2 * j + 2 = 2 * (j + 1) by ring, pow_mul, mul_pow, hsq, mul_pow]
    norm_num
  set c : ℝ := (((2 * j + 1).choose j : ℕ) : ℝ) with hcdef
  have hc : c ≤ 4 ^ j := by rw [hcdef]; exact_mod_cast choose_middle_le_pow j
  have hf1 : ((2 * j + 1)! : ℝ) = c * j ! * (j + 1)! := by
    have := choose_mul_factorial_mul_factorial (show j ≤ 2 * j + 1 by omega)
    rw [show 2 * j + 1 - j = j + 1 by omega] at this
    rw [hcdef]
    exact_mod_cast this.symm
  have hf2 : ((2 * j + 2)! : ℝ) = 2 * c * (j + 1)! * (j + 1)! := by
    rw [show 2 * j + 2 = 2 * j + 1 + 1 by ring, factorial_succ]
    push_cast
    rw [hf1, factorial_succ j]
    push_cast
    ring
  have hj : (0 : ℝ) < j ! := by positivity
  have hj1 : (0 : ℝ) < (j + 1)! := by positivity
  have hc0 : (0 : ℝ) < c := by
    have := choose_pos (show j ≤ 2 * j + 1 by omega)
    positivity
  rw [choose_succ_succ', Nat.cast_add, add_mul]
  refine add_le_add ?_ ?_
  · calc (n.choose j : ℝ) * (2 / (j + 1)!) ≤ n ^ j / j ! * (2 / (j + 1)!) := by
          gcongr
          exact choose_le_pow_div j n
      _ ≤ (2 * √n) ^ (2 * j + 1) / (2 * j + 1)! := by
          rw [hx1, hf1, _root_.div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          have : c ≤ 4 ^ j * √n := hc.trans (le_mul_of_one_le_right (by positivity) hs1)
          calc (n : ℝ) ^ j * 2 * (c * j ! * (j + 1)!) = (2 * n ^ j * j ! * (j + 1)!) * c := by
                ring
            _ ≤ (2 * n ^ j * j ! * (j + 1)!) * (4 ^ j * √n) := by gcongr
            _ = 2 * 4 ^ j * n ^ j * √n * (j ! * (j + 1)!) := by ring
  · calc (n.choose (j + 1) : ℝ) * (2 / (j + 1)!) ≤ n ^ (j + 1) / (j + 1)! * (2 / (j + 1)!) := by
          gcongr
          exact choose_le_pow_div (j + 1) n
      _ ≤ (2 * √n) ^ (2 * j + 2) / (2 * j + 2)! := by
          rw [hx2, hf2, _root_.div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          calc (n : ℝ) ^ (j + 1) * 2 * (2 * c * (j + 1)! * (j + 1)!) =
                (n ^ (j + 1) * (j + 1)! * (j + 1)!) * (4 * c) := by ring
            _ ≤ (n ^ (j + 1) * (j + 1)! * (j + 1)!) * 4 ^ (j + 1) := by
                gcongr
                rw [pow_succ]
                linarith
            _ = 4 ^ (j + 1) * n ^ (j + 1) * ((j + 1)! * (j + 1)!) := by ring

/-- The bound summed over the subsets of an `N`-element set is at most `e^{2√(N - 1)}`. -/
private theorem sum_choose_mul_bound_le (N d : ℕ) :
    ∑ k ∈ range (N + 1), (N.choose k : ℝ) * bound k d ≤ Real.exp (2 * √((N : ℝ) - 1)) := by
  rw [sum_range_succ']
  have hexp : 1 ≤ Real.exp (2 * √((N : ℝ) - 1)) := Real.one_le_exp (by positivity)
  rcases eq_or_ne d 0 with rfl | hd
  · have : ∀ k ∈ range N, (N.choose (k + 1) : ℝ) * bound (k + 1) 0 = 0 := fun k _ ↦ by
      simp [bound]
    rw [sum_congr rfl this]
    simp [bound]
  have h0 : bound 0 d = 0 := by simp [bound, hd]
  rw [h0, mul_zero, add_zero]
  rcases N with _ | _ | n
  · simpa using (zero_le_one.trans hexp)
  · simpa using bound_one_le d
  set x : ℝ := 2 * √(n : ℝ)
  have hx : 0 ≤ x := by positivity
  have hN : ((n + 1 + 1 : ℕ) : ℝ) - 1 = n + 1 := by push_cast; ring
  rw [hN]
  calc ∑ k ∈ range (n + 1 + 1), ((n + 1 + 1).choose (k + 1) : ℝ) * bound (k + 1) d
      ≤ ∑ k ∈ range (n + 1 + 1), ((n + 1 + 1).choose (k + 1) : ℝ) * (2 / (k + 1)!) :=
        sum_le_sum fun k _ ↦ by gcongr; exact bound_succ_le k d
    _ ≤ ∑ k ∈ range (n + 1 + 1), ((2 * √((n : ℝ) + 1)) ^ (2 * k + 1) / (2 * k + 1)! +
          (2 * √((n : ℝ) + 1)) ^ (2 * k + 2) / (2 * k + 2)!) :=
        sum_le_sum fun k _ ↦ by
          have := choose_mul_le (n + 1) k (by omega)
          push_cast at this
          exact this
    _ ≤ ∑ m ∈ range (2 * (n + 1 + 1) + 1), (2 * √((n : ℝ) + 1)) ^ m / m ! :=
        sum_pairs_le (summand := fun m ↦ (2 * √((n : ℝ) + 1)) ^ m / m !) (fun m ↦ by positivity) _
    _ ≤ Real.exp (2 * √((n : ℝ) + 1)) := Real.sum_le_exp_of_nonneg (by positivity) _

/-- **Rémond's Lemma 5.2.** For a finite set `S` with `|S| = n + 1`, the inverses of the
multinomial coefficients of degree `d` sum to at most `e^{2√n}`:
`∑_{|m| = d} m₀! ⋯ mₙ! / d! ≤ e^{2√n}`. For `S = ∅` the bound reads `1`. -/
theorem sum_inv_multinomial_le (S : Finset σ) (d : ℕ) :
    ∑ m ∈ S.finsuppAntidiag d, ((multinomial S m : ℕ) : ℝ)⁻¹ ≤
      Real.exp (2 * √((#S : ℝ) - 1)) := by
  rw [sum_inv_multinomial_eq]
  calc ∑ T ∈ S.powerset, (posFactSum T d : ℝ) / d ! ≤ ∑ T ∈ S.powerset, bound #T d :=
        sum_le_sum fun T _ ↦ posFactSum_div_le T d
    _ = ∑ k ∈ range (#S + 1), ((#S).choose k : ℝ) * bound k d := by
        rw [sum_powerset_apply_card (fun k ↦ bound k d)]
        simp_rw [nsmul_eq_mul]
    _ ≤ _ := sum_choose_mul_bound_le _ d

end Finset

end
end IntervalSource62

-- Upstream file QuantitativeSubspace/PolynomialHeight.lean
section IntervalSource63
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.





/-!
# Polynomial heights of natural combinations

The height bound of the product theorem (`MvPolynomial.productTheorem_height`) takes a bound
`h_m(∑_r a_r r) ≤ B(∑_r a_r)` for the polynomial heights of the natural combinations of a finite
family `R`. This file proves such a bound in terms of the height of the family of coefficients:
if the supports of the `r ∈ R` lie in a finite set `M` of monomials, then
`h_m(∑_r a_r r) ≤ h(R) + [K : ℚ] (log ∑_r a_r + log (∑_{m ∈ M} 1/C(δ, m))^{1/2})`,
with `h(R)` the (relative, logarithmic) height of the tuple of all coefficients `r_m`.

## Main statements

* `MvPolynomial.coeffTuple`: the tuple of coefficients of a family.
* `MvPolynomial.bombieriNorm_sum_nsmul_le`: the local bound at an archimedean place.
* `MvPolynomial.bombieriLogHeight_sum_nsmul_le`: the global bound.
* `MvPolynomial.logHeight_le_of_forall_eq_natCast_mul`: `h(x) ≤ h(y) + [K : ℚ] log N` when the
  entries of `x` are multiples `c y_j` with `c ∈ ℕ`, `c ≤ N`.
* `MvPolynomial.log_sqrt_sum_inv_blockMultinomial_le`: Rémond's Lemma 5.2,
  `log (∑_{μ ∈ M_δ} 1/C(δ, μ))^{1/2} ≤ |√n| = ∑_i √n_i`, from `Finset.sum_inv_multinomial_le`.
-/



open Finset Height Height.AdmissibleAbsValues

variable {σ ι K : Type*}

namespace MvPolynomial

variable [Fintype σ] [Fintype ι] [DecidableEq ι] [Field K]

/-- The tuple of coefficients `r_m` of a family `R`, indexed by `R × M`. -/
def coeffTuple (R : Finset (MvPolynomial σ K)) (M : Finset (σ →₀ ℕ)) : R × M → K :=
  fun p ↦ p.1.1.coeff p.2.1

omit [Fintype σ] [Fintype ι] [DecidableEq ι] in
/-- Every coefficient `r_m` of a member of `R` is bounded by the maximum over the nonzero entries
of the tuple of coefficients, when `M` contains the supports. -/
theorem apply_coeff_le_iSup (v : AbsoluteValue K ℝ) {R : Finset (MvPolynomial σ K)}
    {M : Finset (σ →₀ ℕ)} (hM : ∀ r ∈ R, r.support ⊆ M) {r : MvPolynomial σ K} (hr : r ∈ R)
    (m : σ →₀ ℕ) :
    v (r.coeff m) ≤ ⨆ i : (coeffTuple R M).support, v (coeffTuple R M i) := by
  by_cases hm : r.coeff m = 0
  · rw [hm, v.map_zero]
    exact Real.iSup_nonneg_of_nonnegHomClass ..
  · have hmM : m ∈ M := hM r hr (mem_support_iff.mpr hm)
    exact le_ciSup_of_le (Set.finite_range _).bddAbove ⟨(⟨r, hr⟩, ⟨m, hmM⟩), hm⟩ le_rfl

/-- **The local bound at an archimedean place.** If the supports of the `r ∈ R` lie in `M` and
all coefficients satisfy `|r_m|_v ≤ C`, then
`‖∑_r a_r r‖_{v,2} ≤ (∑_r a_r) (∑_{m ∈ M} 1/C(δ, m))^{1/2} C`. -/
theorem bombieriNorm_sum_nsmul_le (b : σ → ι) (v : AbsoluteValue K ℝ)
    {R : Finset (MvPolynomial σ K)} {M : Finset (σ →₀ ℕ)} (hM : ∀ r ∈ R, r.support ⊆ M)
    (a : MvPolynomial σ K → ℕ) {C : ℝ} (hC : ∀ r ∈ R, ∀ m, v (r.coeff m) ≤ C) (hC0 : 0 ≤ C) :
    bombieriNorm b v (∑ r ∈ R, a r • r) ≤
      (∑ r ∈ R, a r : ℝ) * √(∑ m ∈ M, 1 / (blockMultinomial b m : ℝ)) * C := by
  classical
  set A : ℝ := ∑ r ∈ R, (a r : ℝ)
  have hA : 0 ≤ A := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  -- Each coefficient of the combination is at most `A C`.
  have hcoeff : ∀ m, v ((∑ r ∈ R, a r • r).coeff m) ≤ A * C := by
    intro m
    rw [coeff_sum, sum_mul]
    refine (v.sum_le _ _).trans (sum_le_sum fun r hr ↦ ?_)
    rw [coeff_smul, nsmul_eq_mul, map_mul]
    exact mul_le_mul (v.apply_nat_le_self _) (hC r hr m) (v.nonneg _) (Nat.cast_nonneg _)
  have hsupp : (∑ r ∈ R, a r • r).support ⊆ M := by
    intro m hm
    obtain ⟨r, hr, hm'⟩ := Finset.mem_biUnion.mp (support_sum hm)
    refine hM r hr (mem_support_iff.mpr fun h ↦ mem_support_iff.mp hm' ?_)
    rw [coeff_smul, h, smul_zero]
  rw [bombieriNorm, show A * √(∑ m ∈ M, 1 / (blockMultinomial b m : ℝ)) * C =
    √(∑ m ∈ M, (A * C) ^ 2 / (blockMultinomial b m : ℝ)) by
      simp_rw [div_eq_mul_one_div ((A * C) ^ 2), ← mul_sum]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hA hC0)]
      ring]
  refine Real.sqrt_le_sqrt ((sum_le_sum_of_subset_of_nonneg hsupp fun _ _ _ ↦ ?_).trans
    (sum_le_sum fun m _ ↦ ?_))
  · positivity
  · gcongr
    exact hcoeff m

/-- **The polynomial height of a natural combination.** If the supports of the `r ∈ R` lie in
`M`, then for every nonzero `∑_r a_r r`,
`h_m(∑_r a_r r) ≤ h(R) + [K : ℚ] (log ∑_r a_r + log (∑_{m ∈ M} 1/C(δ, m))^{1/2})`, where `h(R)`
is the height of the tuple of coefficients. -/
theorem bombieriLogHeight_sum_nsmul_le [AdmissibleAbsValues K] (b : σ → ι)
    {R : Finset (MvPolynomial σ K)} {M : Finset (σ →₀ ℕ)} (hM : ∀ r ∈ R, r.support ⊆ M)
    (a : MvPolynomial σ K → ℕ) (hP : ∑ r ∈ R, a r • r ≠ 0) :
    bombieriLogHeight b (∑ r ∈ R, a r • r) ≤
      logHeight (coeffTuple R M) + totalWeight K *
        (Real.log (∑ r ∈ R, a r : ℝ) + Real.log √(∑ m ∈ M, 1 / (blockMultinomial b m : ℝ))) := by
  classical
  set P := ∑ r ∈ R, a r • r
  set x := coeffTuple R M
  set y : x.support → K := fun i ↦ x i
  set A : ℝ := ∑ r ∈ R, (a r : ℝ)
  set c : ℝ := ∑ m ∈ M, 1 / (blockMultinomial b m : ℝ)
  -- A nonzero coefficient of `P` comes from a nonzero coefficient `r_m` with `a_r ≠ 0`.
  obtain ⟨m, hm⟩ := ne_zero_iff.mp hP
  obtain ⟨r, hr, hrm⟩ : ∃ r ∈ R, (a r • r).coeff m ≠ 0 := by
    by_contra! h
    exact hm (by rw [coeff_sum]; exact sum_eq_zero h)
  have hrm' : r.coeff m ≠ 0 := fun h ↦ hrm (by rw [coeff_smul, h, smul_zero])
  have har : a r ≠ 0 := fun h ↦ hrm (by simp [h])
  have hmM : m ∈ M := hM r hr (mem_support_iff.mpr hrm')
  have hy : y ≠ 0 := fun h ↦ hrm' (congrFun h ⟨(⟨r, hr⟩, ⟨m, hmM⟩), hrm'⟩)
  have hA : 1 ≤ A := by
    have : (1 : ℝ) ≤ a r := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr har)
    exact this.trans (single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) hr)
  have hc : 0 < c := sum_pos (fun m _ ↦ by have := blockMultinomial_pos b m; positivity)
    ⟨m, hmM⟩
  have hX : ∀ v : AbsoluteValue K ℝ, 0 ≤ ⨆ i, v (y i) := fun v ↦
    Real.iSup_nonneg_of_nonnegHomClass ..
  have hle : ∀ v : AbsoluteValue K ℝ, ∀ r' ∈ R, ∀ m', v (r'.coeff m') ≤ ⨆ i, v (y i) :=
    fun v r' hr' m' ↦ apply_coeff_le_iSup v hM hr' m'
  have : Nonempty x.support := ⟨⟨(⟨r, hr⟩, ⟨m, hmM⟩), hrm'⟩⟩
  have : Nonempty P.support := ⟨⟨m, mem_support_iff.mpr hm⟩⟩
  -- Finiteness of the supports of the nonarchimedean factors.
  have hFy : (fun v : nonarchAbsVal ↦ ⨆ i, v.val (y i)).HasFiniteMulSupport := by
    exact .iSup fun i ↦ hasFiniteMulSupport i.prop
  have hFP : (fun v : nonarchAbsVal ↦ ⨆ m : P.support, v.val (P.coeff m)).HasFiniteMulSupport := by
    exact .iSup fun m ↦ hasFiniteMulSupport (mem_support_iff.mp m.prop)
  -- The archimedean part.
  have harch : (archAbsVal.map fun v ↦ bombieriNorm b v P).prod ≤
      (A * √c) ^ totalWeight K * (archAbsVal.map fun v ↦ ⨆ i, v (y i)).prod := by
    rw [totalWeight, ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
    exact Multiset.prod_map_le_prod_map₀ _ _
      (fun v _ ↦ Real.sqrt_nonneg _) fun v _ ↦ bombieriNorm_sum_nsmul_le b v hM a (hle v) (hX v)
  -- The nonarchimedean part.
  have hnonarch : ∏ᶠ v : nonarchAbsVal, ⨆ m : P.support, v.val (P.coeff m) ≤
      ∏ᶠ v : nonarchAbsVal, ⨆ i, v.val (y i) := by
    refine finprod_le_finprod₀ hFP (fun _ ↦ Real.iSup_nonneg_of_nonnegHomClass ..) hFy
      fun v ↦ ciSup_le fun m ↦ ?_
    have hv : IsNonarchimedean v.val := isNonarchimedean _ v.prop
    change v.val (P.coeff m) ≤ _
    rw [coeff_sum]
    refine (hv.apply_sum_le).trans (Real.iSup_le (fun r' ↦ ?_) (hX v.val))
    rw [coeff_smul]
    exact (IsNonarchimedean.nsmul_le hv (by simp)).trans (hle v.val r'.1 r'.2 m)
  -- Positivity of the left-hand side.
  have hpos : 0 < (archAbsVal.map fun v ↦ bombieriNorm b v P).prod *
      ∏ᶠ v : nonarchAbsVal, ⨆ m : P.support, v.val (P.coeff m) := by
    have hm' : m ∈ P.support := mem_support_iff.mpr hm
    refine mul_pos (Multiset.prod_pos fun z hz ↦ ?_) ?_
    · obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hz
      refine Real.sqrt_pos.mpr (sum_pos' (fun _ _ ↦ by positivity) ⟨m, hm', ?_⟩)
      have := blockMultinomial_pos b m
      have : 0 < v (P.coeff m) := v.pos hm
      positivity
    · rw [finprod_eq_prod _ hFP]
      exact prod_pos fun v _ ↦ lt_of_lt_of_le (v.val.pos hm)
        (le_ciSup (f := fun m' : P.support ↦ v.val (P.coeff m'))
          (Set.finite_range _).bddAbove ⟨m, hm'⟩)
  have hy' : logHeight x = logHeight y := logHeight_eq_logHeight_restrict_support x
  rw [bombieriLogHeight_of_ne_zero b hP, hy', logHeight_eq_log_mulHeight, mulHeight_eq hy]
  have hAc : 0 < A * √c := mul_pos (by linarith) (Real.sqrt_pos.mpr hc)
  have hmy : 0 < (archAbsVal.map fun v ↦ ⨆ i, v (y i)).prod *
      ∏ᶠ v : nonarchAbsVal, ⨆ i, v.val (y i) := by
    rw [← mulHeight_eq hy]
    exact mulHeight_pos y
  calc Real.log ((archAbsVal.map fun v ↦ bombieriNorm b v P).prod *
        ∏ᶠ v : nonarchAbsVal, ⨆ m : P.support, v.val (P.coeff m))
      ≤ Real.log ((A * √c) ^ totalWeight K * ((archAbsVal.map fun v ↦ ⨆ i, v (y i)).prod *
          ∏ᶠ v : nonarchAbsVal, ⨆ i, v.val (y i))) := by
        refine Real.log_le_log hpos ?_
        rw [← mul_assoc]
        exact mul_le_mul harch hnonarch
          (finprod_nonneg fun _ ↦ Real.iSup_nonneg_of_nonnegHomClass ..)
          (mul_nonneg (pow_nonneg hAc.le _) (Multiset.prod_map_nonneg fun v _ ↦ hX v))
    _ = _ := by
        rw [Real.log_mul (pow_pos hAc _).ne' hmy.ne', Real.log_pow,
          Real.log_mul (by linarith) (Real.sqrt_pos.mpr hc).ne']
        ring

section Tuple

variable {I J : Type*} [Finite I] [Finite J]

omit [Fintype σ] [Fintype ι] [DecidableEq ι] in
/-- **Heights of tuples of multiples.** If every nonzero entry of `x` is `c · y_j` for a natural
number `c ≤ N`, then `H(x) ≤ N^{[K : ℚ]} H(y)`. -/
theorem mulHeight_le_of_forall_eq_natCast_mul [AdmissibleAbsValues K] {x : I → K} {y : J → K}
    {N : ℕ} (hN : 1 ≤ N) (h : ∀ i, x i ≠ 0 → ∃ j, ∃ c : ℕ, c ≤ N ∧ x i = c * y j) :
    mulHeight x ≤ (N : ℝ) ^ totalWeight K * mulHeight y := by
  have hN' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  rcases eq_or_ne x 0 with rfl | hx
  · rw [mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN') (one_le_mulHeight y)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  rw [Pi.zero_apply] at hi₀
  obtain ⟨j₀, c₀, -, hc₀⟩ := h i₀ hi₀
  have hyj₀ : y j₀ ≠ 0 := fun h0 ↦ hi₀ (by rw [hc₀, h0, mul_zero])
  rw [mulHeight_eq_mulHeight_restrict_support x, mulHeight_eq_mulHeight_restrict_support y]
  set x' : x.support → K := fun i ↦ x i
  set y' : y.support → K := fun j ↦ y j
  have : Nonempty x.support := ⟨⟨i₀, hi₀⟩⟩
  have : Nonempty y.support := ⟨⟨j₀, hyj₀⟩⟩
  have hx' : x' ≠ 0 := fun h0 ↦ hi₀ (congrFun h0 ⟨i₀, hi₀⟩)
  have hy' : y' ≠ 0 := fun h0 ↦ hyj₀ (congrFun h0 ⟨j₀, hyj₀⟩)
  -- Each entry of `x'` is a bounded multiple of an entry of `y'`.
  have h' : ∀ i : x.support, ∃ j : y.support, ∃ c : ℕ, c ≤ N ∧ x' i = c * y' j := by
    intro i
    obtain ⟨j, c, hc, hxj⟩ := h i i.prop
    have hyj : y j ≠ 0 := fun h0 ↦ i.prop (by rw [hxj, h0, mul_zero])
    exact ⟨⟨j, hyj⟩, c, hc, hxj⟩
  have hY : ∀ v : AbsoluteValue K ℝ, 0 ≤ ⨆ j, v (y' j) := fun v ↦
    Real.iSup_nonneg_of_nonnegHomClass ..
  have hFx : (fun v : nonarchAbsVal ↦ ⨆ i, v.val (x' i)).HasFiniteMulSupport :=
    .iSup fun i ↦ hasFiniteMulSupport i.prop
  have hFy : (fun v : nonarchAbsVal ↦ ⨆ j, v.val (y' j)).HasFiniteMulSupport :=
    .iSup fun j ↦ hasFiniteMulSupport j.prop
  rw [mulHeight_eq hx', mulHeight_eq hy', ← mul_assoc]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun _ ↦ Real.iSup_nonneg_of_nonnegHomClass ..)
    (mul_nonneg (by positivity) (Multiset.prod_map_nonneg fun v _ ↦ hY v))
  · -- The archimedean part.
    rw [totalWeight, ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
    refine Multiset.prod_map_le_prod_map₀ _ _
      (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass ..) fun v _ ↦ ciSup_le fun i ↦ ?_
    obtain ⟨j, c, hc, hxj⟩ := h' i
    rw [hxj, map_mul]
    exact mul_le_mul ((v.apply_nat_le_self c).trans (Nat.cast_le.mpr hc))
      (le_ciSup (f := fun j ↦ v (y' j)) (Set.finite_range _).bddAbove j) (v.nonneg _)
      (by positivity)
  · -- The nonarchimedean part.
    refine finprod_le_finprod₀ hFx (fun _ ↦ Real.iSup_nonneg_of_nonnegHomClass ..) hFy
      fun v ↦ ciSup_le fun i ↦ ?_
    have hv : IsNonarchimedean v.val := isNonarchimedean _ v.prop
    obtain ⟨j, c, -, hxj⟩ := h' i
    change v.val (x' i) ≤ _
    rw [hxj, map_mul]
    refine (mul_le_of_le_one_left (v.val.nonneg _)
      (IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hv)).trans ?_
    exact le_ciSup (f := fun j ↦ v.val (y' j)) (Set.finite_range _).bddAbove j

omit [Fintype σ] [Fintype ι] [DecidableEq ι] in
/-- **Heights of tuples of multiples.** If every nonzero entry of `x` is `c · y_j` for a natural
number `c ≤ N`, then `h(x) ≤ h(y) + [K : ℚ] log N`. -/
theorem logHeight_le_of_forall_eq_natCast_mul [AdmissibleAbsValues K] {x : I → K} {y : J → K}
    {N : ℕ} (hN : 1 ≤ N) (h : ∀ i, x i ≠ 0 → ∃ j, ∃ c : ℕ, c ≤ N ∧ x i = c * y j) :
    logHeight x ≤ logHeight y + totalWeight K * Real.log N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, ← Real.log_pow, add_comm,
    ← Real.log_mul (pow_pos hN' _).ne' (mulHeight_pos y).ne']
  exact Real.log_le_log (mulHeight_pos x) (mulHeight_le_of_forall_eq_natCast_mul hN h)

end Tuple

section BlockMultinomial

/-- **Rémond's Lemma 5.2, block form.** With `n_i + 1` variables in block `i`, the inverses of the
multinomial coefficients `C(δ, μ)` of the monomials of multidegree `δ` sum to at most
`e^{2 |√n|}`, where `|√n| = ∑_i √n_i`. -/
theorem sum_inv_blockMultinomial_le (b : σ → ι) (δ : ι → ℕ) :
    ∑ μ ∈ blockMonomials b δ, 1 / (blockMultinomial b μ : ℝ) ≤
      Real.exp (2 * ∑ i, √((#({s | b s = i} : Finset σ) : ℝ) - 1)) := by
  classical
  rw [sum_blockMonomials, mul_sum, Real.exp_sum]
  have hblock : ∀ f ∈ Fintype.piFinset fun i ↦ ({s | b s = i} : Finset σ).finsuppAntidiag (δ i),
      1 / (blockMultinomial b (∑ i, f i) : ℝ) =
        ∏ i, ((Nat.multinomial {s | b s = i} (f i) : ℕ) : ℝ)⁻¹ := by
    intro f hf
    rw [Fintype.mem_piFinset] at hf
    have hsupp : ∀ j, (f j).support ⊆ ({s | b s = j} : Finset σ) :=
      fun j ↦ (mem_finsuppAntidiag.mp (hf j)).2
    rw [blockMultinomial, Nat.cast_prod, one_div, ← prod_inv_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [Nat.multinomial_congr fun s hs ↦ ?_]
    rw [sum_apply_of_support_subset b hsupp s]
    simp only [mem_filter, mem_univ, true_and] at hs
    rw [hs]
  rw [sum_congr rfl hblock]
  refine (prod_univ_sum (t := fun i ↦ ({s | b s = i} : Finset σ).finsuppAntidiag (δ i))
    (f := fun i m ↦ ((Nat.multinomial {s | b s = i} m : ℕ) : ℝ)⁻¹)).symm.trans_le ?_
  refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ sum_inv_multinomial_le _ _)
  exact sum_nonneg fun _ _ ↦ by positivity

/-- **Rémond's Lemma 5.2, logarithmic form.**
`log (∑_{μ ∈ M_δ} 1/C(δ, μ))^{1/2} ≤ |√n| = ∑_i √n_i`. -/
theorem log_sqrt_sum_inv_blockMultinomial_le (b : σ → ι) (δ : ι → ℕ) :
    Real.log √(∑ μ ∈ blockMonomials b δ, 1 / (blockMultinomial b μ : ℝ)) ≤
      ∑ i, √((#({s | b s = i} : Finset σ) : ℝ) - 1) := by
  set X := ∑ μ ∈ blockMonomials b δ, 1 / (blockMultinomial b μ : ℝ)
  have hX : 0 ≤ X := sum_nonneg fun _ _ ↦ by positivity
  have hs : 0 ≤ ∑ i, √((#({s | b s = i} : Finset σ) : ℝ) - 1) :=
    sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  rcases hX.eq_or_lt with h0 | hpos
  · rw [← h0, Real.sqrt_zero, Real.log_zero]
    exact hs
  rw [Real.log_sqrt hX, div_le_iff₀ two_pos, Real.log_le_iff_le_exp hpos, mul_comm]
  exact sum_inv_blockMultinomial_le b δ

end BlockMultinomial

end MvPolynomial

end
end IntervalSource63

-- Upstream file STForMathlib/RingTheory/MvPolynomial/MultiplicityBezout.lean
section IntervalSource64
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# Multiplicity against degree

The degree inequality at the heart of the product theorem (G. Rémond, *Sur le théorème du
produit*, J. Théor. Nombres Bordeaux **13** (2001), the chain of Prop. 3.1, Lemma 3.1 and
Prop. 3.2 in the proof of Prop. 2.1, degree part). Let `I` be generated by multihomogeneous
polynomials of multidegree `e`, and `𝔭` a multihomogeneous prime of height `t`, minimal over `I`.
Suppose `Q_1, …, Q_t ∈ 𝔭` and directions `v_1, …, v_t` with `∂Q_β/∂X_{v_α} ∈ 𝔭` exactly when
`α ≠ β`, and that every element of `I` vanishes at the generic point of `𝔭` to weighted order
`> ε`, the direction `v_α` having weight `1/δ_α`. Then for `|β| ≥ |n| - t`
`ε^t (∏_α δ_α) d_β(𝔭) ≤ ∑_{f : β + ∑ ε_{f j} = n} ∏ j, e (f j)`.

The two sides meet in a length: the excess Bézout inequality bounds `ℓ(B_𝔭/(P)B_𝔭) d_β(𝔭)` from
above for suitable `P_1, …, P_t ∈ I` (`MvPolynomial.exists_localLength_mul_multidegree_le`), and
the multiplicity estimate bounds `ℓ(B_𝔭/(P)B_𝔭)` from below by `ε^t ∏ δ_α`
(`MvPolynomial.prod_mul_pow_le_localLength`).

One input remains a hypothesis: the existence of the `Q_α` and `v_α`, which Rémond derives from
exact sequences of Kähler differentials (Rémond 2001, §4), with
`#{α : v_α in the i-th factor} = ht 𝔭_i - ht 𝔭_{i+1}` for the traces `𝔭_i` of `𝔭`.

## Main statements

* `MvPolynomial.prod_mul_pow_mul_multidegree_le`: `ε^t (∏ δ_α) d_β(𝔭) ≤` the Bézout number.
-/



open Finset

namespace MvPolynomial

variable {σ ι K : Type*} [Field K] [DecidableEq ι] {b : σ → ι} [Finite σ] [DecidableEq σ]
  [Fintype ι] {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime]

/-- **Multiplicity against degree** (Rémond 2001, proof of Prop. 2.1, degree part). If `I` is
generated by multihomogeneous polynomials of multidegree `e` and vanishes at the generic point of
the multihomogeneous minimal prime `𝔭` of height `t` to weighted order `> ε` along `t` transversal
directions of weights `1/δ_α`, then `ε^t (∏ δ_α) d_β(𝔭)` is at most the Bézout number. -/
theorem prod_mul_pow_mul_multidegree_le [Infinite K] (hb : Function.Surjective b)
    {e : ι → ℕ} {R : Set (MvPolynomial σ K)}
    (hR : ∀ r ∈ R, IsWeightedHomogeneous (multiWeight b) r e)
    (h𝔭R : 𝔭 ∈ (Ideal.span R).minimalPrimes) (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b))
    (hne : hilbertPoly b 𝔭 ≠ 0) {t : ℕ} (ht : 𝔭.height = t) {v : Fin t → σ}
    {Q : Fin t → MvPolynomial σ K} (hQ : ∀ α, Q α ∈ 𝔭)
    (hoff : ∀ α β, α ≠ β → pderiv (v α) (Q β) ∈ 𝔭) (hdiag : ∀ α, pderiv (v α) (Q α) ∉ 𝔭)
    {δ : Fin t → ℕ} (hδ : ∀ α, 0 < δ α) {ε : ℝ} (hε : 0 < ε)
    (hI : Ideal.span R ≤ (weightIdeal (fun α ↦ ((δ α : ℝ))⁻¹) ε).comap (taylorAtPrime 𝔭 v))
    (β : ι →₀ ℕ) (hβ : (bottomType b).degree - t ≤ β.degree) :
    (∏ α, (δ α : ℝ)) * ε ^ t * multidegree b 𝔭 β ≤
      ∑ f : Fin t → ι with β + ∑ j, Finsupp.single (f j) 1 = bottomType b,
        ∏ j, (e (f j) : ℝ) := by
  obtain ⟨P, hP, ℓ, hℓ, hdim, hbound⟩ :=
    exists_localLength_mul_multidegree_le hb hR h𝔭R h𝔭 hne ht
  have hx : ∀ j, P j ∈ Ideal.span R := fun j ↦
    Submodule.span_le_restrictScalars K (MvPolynomial σ K) R (hP j)
  have hmult := prod_mul_pow_le_localLength hQ hoff hdiag hδ hε hI hx hℓ
  obtain ⟨m, hm⟩ := exists_multidegree_eq_natCast hb h𝔭 (hdim.trans hβ)
  have hb' := hbound β hβ
  rw [hm] at hb' ⊢
  have hb'' : ((ℓ * m : ℚ) : ℝ) ≤
      ((∑ f : Fin t → ι with β + ∑ j, Finsupp.single (f j) 1 = bottomType b,
        ∏ j, (e (f j) : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hb'
  push_cast at hb'' ⊢
  exact (mul_le_mul_of_nonneg_right hmult (Nat.cast_nonneg _)).trans hb''

end MvPolynomial

end
end IntervalSource64

-- Upstream file STForMathlib/RingTheory/MvPolynomial/Product.lean
section IntervalSource65
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






-- Used only inside proofs.





/-!
# Hilbert polynomials of products

For multihomogeneous ideals `I₁ ⊆ K[X]` and `I₂ ⊆ K[Y]` in disjoint sets of variables, the ideal
`I₁ K[X, Y] + I₂ K[X, Y]` defines the product `V(I₁) × V(I₂)`. Its Hilbert function is the product
of the two Hilbert functions, `h(d₁, d₂) = h₁(d₁) · h₂(d₂)`
(`MvPolynomial.hilbertFunction_prodIdeal`), so its Hilbert polynomial is
`H₁(T₁) · H₂(T₂)`, its dimension is `dim V(I₁) + dim V(I₂)` and its degrees are the products
`d_{(α₁, α₂)} = d_{α₁}(I₁) · d_{α₂}(I₂)`. This is Evertse's Lemma 2 (Acta Arith. 73 (1995)) in the
language of multidegrees.

The proof is linear algebra in each multidegree `d = (d₁, d₂)`, with no Gröbner bases.
* `h(d) ≤ h₁ h₂`: a monomial of multidegree `d` is a product `X^{c₁} Y^{c₂}`, and modulo `I` each
  factor lies in a complement `W_i` of `(I_i)_{d_i}`, so `K[X, Y]_d ⊆ I_d + W₁ W₂`.
* `h(d) ≥ h₁ h₂`: the algebra map `K[X, Y] → K[X]/I₁ ⊗ K[Y]/I₂` kills `I`, and the image of
  `K[X, Y]_d` contains `U₁ ⊗ U₂` with `U_i` the image of `K[X]_{d_i}` in `K[X]/I_i`, of dimension
  `h_i(d_i)`.

## Main definitions

* `MvPolynomial.prodIdeal I₁ I₂`: the ideal `I₁ K[X, Y] + I₂ K[X, Y]` of the product.
* `MvPolynomial.prodQuotMap I₁ I₂`: the algebra map `K[X, Y] → K[X]/I₁ ⊗ K[Y]/I₂`.

## Main statements

* `MvPolynomial.hilbertFunction_prodIdeal`: the Hilbert function of a product, from
  `MvPolynomial.hilbertFunction_prodIdeal_le` and `MvPolynomial.le_hilbertFunction_prodIdeal`.
* `MvPolynomial.hilbertPoly_prodIdeal`: its Hilbert polynomial.
* `MvPolynomial.totalDegree_hilbertPoly_prodIdeal`: its dimension.
* `MvPolynomial.multidegree_prodIdeal`: its degrees.
-/



open Module Finset
open scoped TensorProduct

variable {σ₁ σ₂ ι₁ ι₂ K : Type*}

namespace MvPolynomial

section Rename

variable {σ τ M M' R : Type*} [AddCommMonoid M] [AddCommMonoid M'] [CommSemiring R]

theorem weight_mapDomain {w : σ → M} {w' : τ → M'} (φ : M →+ M') {f : σ → τ}
    (h : ∀ s, w' (f s) = φ (w s)) (u : σ →₀ ℕ) :
    Finsupp.weight w' (Finsupp.mapDomain f u) = φ (Finsupp.weight w u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [Finsupp.mapDomain_add, map_add, hu, hv, map_add, map_add]
  | single s n => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single, h,
      map_nsmul]

theorem isWeightedHomogeneous_rename {w : σ → M} {w' : τ → M'} (φ : M →+ M') {f : σ → τ}
    (h : ∀ s, w' (f s) = φ (w s)) {p : MvPolynomial σ R} {d : M}
    (hp : IsWeightedHomogeneous w p d) : IsWeightedHomogeneous w' (rename f p) (φ d) := by
  intro c hc
  by_contra hne
  apply hc
  refine coeff_rename_eq_zero f p c fun u hu ↦ ?_
  by_contra hu0
  exact hne (hu ▸ (weight_mapDomain φ h u).trans (congrArg φ (hp hu0)))

end Rename

variable [DecidableEq ι₁] [DecidableEq ι₂] {b₁ : σ₁ → ι₁} {b₂ : σ₂ → ι₂}

/-- Extension of a multidegree on the first factor by `0` on the second. -/
def inlDeg : (ι₁ → ℕ) →+ (ι₁ ⊕ ι₂ → ℕ) where
  toFun x := Sum.elim x 0
  map_zero' := by ext (i | i) <;> rfl
  map_add' x y := by ext (i | i) <;> simp

/-- Extension of a multidegree on the second factor by `0` on the first. -/
def inrDeg : (ι₂ → ℕ) →+ (ι₁ ⊕ ι₂ → ℕ) where
  toFun x := Sum.elim 0 x
  map_zero' := by ext (i | i) <;> rfl
  map_add' x y := by ext (i | i) <;> simp

theorem multiWeight_sumMap_inl (s : σ₁) :
    multiWeight (Sum.map b₁ b₂) (Sum.inl s) = inlDeg (multiWeight b₁ s) := by
  ext (i | i) <;> simp [multiWeight, inlDeg, Pi.single_apply]

theorem multiWeight_sumMap_inr (s : σ₂) :
    multiWeight (Sum.map b₁ b₂) (Sum.inr s) = inrDeg (multiWeight b₂ s) := by
  ext (i | i) <;> simp [multiWeight, inrDeg, Pi.single_apply]

omit [DecidableEq ι₁] [DecidableEq ι₂] in
theorem inlDeg_add_inrDeg (d : ι₁ ⊕ ι₂ → ℕ) :
    inlDeg (d ∘ Sum.inl) + inrDeg (d ∘ Sum.inr) = d := by
  ext (i | i) <;> simp [inlDeg, inrDeg]

omit [DecidableEq ι₁] [DecidableEq ι₂] in
theorem eq_mapDomain_add_mapDomain (c : σ₁ ⊕ σ₂ →₀ ℕ) :
    c = Finsupp.mapDomain Sum.inl (c.comapDomain Sum.inl Sum.inl_injective.injOn) +
      Finsupp.mapDomain Sum.inr (c.comapDomain Sum.inr Sum.inr_injective.injOn) := by
  ext (s | s) <;> simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
    Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]

variable [Field K]

theorem isWeightedHomogeneous_rename_inl {p : MvPolynomial σ₁ K} {d : ι₁ → ℕ}
    (hp : IsWeightedHomogeneous (multiWeight b₁) p d) :
    IsWeightedHomogeneous (multiWeight (Sum.map b₁ b₂)) (rename Sum.inl p) (inlDeg d) :=
  isWeightedHomogeneous_rename inlDeg multiWeight_sumMap_inl hp

theorem isWeightedHomogeneous_rename_inr {p : MvPolynomial σ₂ K} {d : ι₂ → ℕ}
    (hp : IsWeightedHomogeneous (multiWeight b₂) p d) :
    IsWeightedHomogeneous (multiWeight (Sum.map b₁ b₂)) (rename Sum.inr p) (inrDeg d) :=
  isWeightedHomogeneous_rename inrDeg multiWeight_sumMap_inr hp

/-- The ideal `I₁ K[X, Y] + I₂ K[X, Y]` of `V(I₁) × V(I₂)`. -/
noncomputable def prodIdeal (I₁ : Ideal (MvPolynomial σ₁ K)) (I₂ : Ideal (MvPolynomial σ₂ K)) :
    Ideal (MvPolynomial (σ₁ ⊕ σ₂) K) :=
  I₁.map (rename Sum.inl) ⊔ I₂.map (rename Sum.inr)

/-- A monomial of `K[X, Y]` is a product of monomials of `K[X]` and `K[Y]`. -/
theorem monomial_eq_rename_mul_rename (c : σ₁ ⊕ σ₂ →₀ ℕ) (a : K) :
    monomial c a = rename Sum.inl (monomial (c.comapDomain Sum.inl Sum.inl_injective.injOn) a) *
      rename Sum.inr (monomial (c.comapDomain Sum.inr Sum.inr_injective.injOn) 1) := by
  rw [rename_monomial, rename_monomial, monomial_mul_monomial, mul_one,
    ← eq_mapDomain_add_mapDomain]

theorem weight_sumMap (c : σ₁ ⊕ σ₂ →₀ ℕ) :
    Finsupp.weight (multiWeight (Sum.map b₁ b₂)) c =
      inlDeg (Finsupp.weight (multiWeight b₁) (c.comapDomain Sum.inl Sum.inl_injective.injOn)) +
      inrDeg (Finsupp.weight (multiWeight b₂) (c.comapDomain Sum.inr Sum.inr_injective.injOn)) := by
  conv_lhs => rw [eq_mapDomain_add_mapDomain c]
  rw [map_add, weight_mapDomain inlDeg multiWeight_sumMap_inl,
    weight_mapDomain inrDeg multiWeight_sumMap_inr]

omit [DecidableEq ι₁] [DecidableEq ι₂] in
theorem inlDeg_add_inrDeg_comp_inl (x : ι₁ → ℕ) (y : ι₂ → ℕ) :
    (inlDeg x + inrDeg y) ∘ Sum.inl = x := by
  ext i
  simp [inlDeg, inrDeg]

omit [DecidableEq ι₁] [DecidableEq ι₂] in
theorem inlDeg_add_inrDeg_comp_inr (x : ι₁ → ℕ) (y : ι₂ → ℕ) :
    (inlDeg x + inrDeg y) ∘ Sum.inr = y := by
  ext i
  simp [inlDeg, inrDeg]

section Count

variable {σ ι : Type*} [DecidableEq ι]

omit [DecidableEq ι₁] [DecidableEq ι₂] in
/-- A complement of `I_d` in `K[X]_d`; its dimension is `h_I(d)`. -/
theorem exists_complement [Finite σ] [Finite ι] (b : σ → ι) (I : Ideal (MvPolynomial σ K))
    (d : ι → ℕ) :
    ∃ W : Submodule K (MvPolynomial σ K), W ≤ weightedHomogeneousSubmodule K (multiWeight b) d ∧
      weightedHomogeneousSubmodule K (multiWeight b) d ≤
        I.restrictScalars K ⊓ weightedHomogeneousSubmodule K (multiWeight b) d ⊔ W ∧
      finrank K W = hilbertFunction b I d := by
  set Γ := weightedHomogeneousSubmodule K (multiWeight b) d
  set p : Submodule K Γ := (I.restrictScalars K).comap Γ.subtype
  obtain ⟨q, hq⟩ := p.exists_isCompl
  refine ⟨q.map Γ.subtype, Submodule.map_subtype_le _ _, fun x hx ↦ ?_, ?_⟩
  · have : (⟨x, hx⟩ : Γ) ∈ p ⊔ q := hq.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp this
    have hx' : x = (y : MvPolynomial σ K) + z := by rw [← Submodule.coe_add, hyz]
    rw [hx']
    exact Submodule.add_mem_sup ⟨hy, y.2⟩ ⟨z, hz, rfl⟩
  · have h1 := Submodule.finrank_add_eq_of_isCompl hq
    have h2 : finrank K (q.map Γ.subtype) = finrank K q :=
      (Submodule.equivMapOfInjective _ Γ.injective_subtype q).finrank_eq.symm
    have h3 : finrank K p = finrank K ↥(I.restrictScalars K ⊓ Γ) := by
      have : p = (I.restrictScalars K ⊓ Γ).comap Γ.subtype := by
        rw [Submodule.comap_inf, Submodule.comap_subtype_self, inf_top_eq]
      rw [this]
      exact (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq
    change _ = finrank K Γ - finrank K ↥(I.restrictScalars K ⊓ Γ)
    omega

end Count

/-- Products of `K[X]_{d₁}` and `K[Y]_{d₂}` lie in `I_d + W₁ W₂`. -/
private theorem rename_mul_rename_mem {I₁ : Ideal (MvPolynomial σ₁ K)}
    {I₂ : Ideal (MvPolynomial σ₂ K)} {d : ι₁ ⊕ ι₂ → ℕ} {W₁ : Submodule K (MvPolynomial σ₁ K)}
    {W₂ : Submodule K (MvPolynomial σ₂ K)}
    (hW₁ : W₁ ≤ weightedHomogeneousSubmodule K (multiWeight b₁) (d ∘ Sum.inl))
    (hW₁' : weightedHomogeneousSubmodule K (multiWeight b₁) (d ∘ Sum.inl) ≤
      I₁.restrictScalars K ⊓ weightedHomogeneousSubmodule K (multiWeight b₁) (d ∘ Sum.inl) ⊔ W₁)
    (hW₂ : W₂ ≤ weightedHomogeneousSubmodule K (multiWeight b₂) (d ∘ Sum.inr))
    (hW₂' : weightedHomogeneousSubmodule K (multiWeight b₂) (d ∘ Sum.inr) ≤
      I₂.restrictScalars K ⊓ weightedHomogeneousSubmodule K (multiWeight b₂) (d ∘ Sum.inr) ⊔ W₂)
    {p₁ : MvPolynomial σ₁ K} {p₂ : MvPolynomial σ₂ K}
    (hp₁ : p₁ ∈ weightedHomogeneousSubmodule K (multiWeight b₁) (d ∘ Sum.inl))
    (hp₂ : p₂ ∈ weightedHomogeneousSubmodule K (multiWeight b₂) (d ∘ Sum.inr)) :
    rename Sum.inl p₁ * rename Sum.inr p₂ ∈
      (prodIdeal I₁ I₂).restrictScalars K ⊓
          weightedHomogeneousSubmodule K (multiWeight (Sum.map b₁ b₂)) d ⊔
        W₁.map (rename Sum.inl).toLinearMap * W₂.map (rename Sum.inr).toLinearMap := by
  obtain ⟨r₁, ⟨hr₁I, hr₁Γ⟩, s₁, hs₁, rfl⟩ := Submodule.mem_sup.mp (hW₁' hp₁)
  obtain ⟨r₂, ⟨hr₂I, hr₂Γ⟩, s₂, hs₂, rfl⟩ := Submodule.mem_sup.mp (hW₂' hp₂)
  have hd : inlDeg (d ∘ Sum.inl) + inrDeg (d ∘ Sum.inr) = d := inlDeg_add_inrDeg d
  have hhom : ∀ {x : MvPolynomial σ₁ K} {y : MvPolynomial σ₂ K},
      x ∈ weightedHomogeneousSubmodule K (multiWeight b₁) (d ∘ Sum.inl) →
      y ∈ weightedHomogeneousSubmodule K (multiWeight b₂) (d ∘ Sum.inr) →
      rename Sum.inl x * rename Sum.inr y ∈
        weightedHomogeneousSubmodule K (multiWeight (Sum.map b₁ b₂)) d := by
    intro x y hx hy
    rw [mem_weightedHomogeneousSubmodule, ← hd]
    exact (isWeightedHomogeneous_rename_inl (b₂ := b₂) hx).mul
      (isWeightedHomogeneous_rename_inr (b₁ := b₁) hy)
  have hI₁ : ∀ x ∈ I₁, rename Sum.inl x ∈ prodIdeal I₁ I₂ := fun x hx ↦
    Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hx)
  have hI₂ : ∀ x ∈ I₂, rename Sum.inr x ∈ prodIdeal I₁ I₂ := fun x hx ↦
    Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hx)
  have hs₁Γ := hW₁ hs₁
  have hs₂Γ := hW₂ hs₂
  have : rename Sum.inl (r₁ + s₁) * rename Sum.inr (r₂ + s₂) =
      (rename Sum.inl r₁ * rename Sum.inr (r₂ + s₂) + rename Sum.inl s₁ * rename Sum.inr r₂) +
        rename Sum.inl s₁ * rename Sum.inr s₂ := by
    simp only [map_add]
    ring
  rw [this]
  refine Submodule.add_mem_sup (Submodule.add_mem _ ⟨?_, ?_⟩ ⟨?_, ?_⟩)
    (Submodule.mul_mem_mul ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩)
  · exact Ideal.mul_mem_right _ _ (hI₁ r₁ hr₁I)
  · exact hhom hr₁Γ (Submodule.add_mem _ hr₂Γ hs₂Γ)
  · exact Ideal.mul_mem_left _ _ (hI₂ r₂ hr₂I)
  · exact hhom hs₁Γ hr₂Γ

variable [Finite σ₁] [Finite σ₂] [Finite ι₁] [Finite ι₂]

/-- **The upper bound** `h(d₁, d₂) ≤ h₁(d₁) h₂(d₂)`. -/
theorem hilbertFunction_prodIdeal_le (I₁ : Ideal (MvPolynomial σ₁ K))
    (I₂ : Ideal (MvPolynomial σ₂ K)) (d : ι₁ ⊕ ι₂ → ℕ) :
    hilbertFunction (Sum.map b₁ b₂) (prodIdeal I₁ I₂) d ≤
      hilbertFunction b₁ I₁ (d ∘ Sum.inl) * hilbertFunction b₂ I₂ (d ∘ Sum.inr) := by
  classical
  obtain ⟨W₁, hW₁, hW₁', hr₁⟩ := exists_complement b₁ I₁ (d ∘ Sum.inl)
  obtain ⟨W₂, hW₂, hW₂', hr₂⟩ := exists_complement b₂ I₂ (d ∘ Sum.inr)
  set Γ := weightedHomogeneousSubmodule K (multiWeight (Sum.map b₁ b₂)) d
  set M := W₁.map (rename (R := K) Sum.inl).toLinearMap
  set N := W₂.map (rename (R := K) Sum.inr).toLinearMap
  have hΓ : Γ ≤ (prodIdeal I₁ I₂).restrictScalars K ⊓ Γ ⊔ M * N := by
    intro x hx
    rw [x.as_sum]
    refine Submodule.sum_mem _ fun c hc ↦ ?_
    have hwc : Finsupp.weight (multiWeight (Sum.map b₁ b₂)) c = d :=
      (mem_weightedHomogeneousSubmodule _ _ _ _).mp hx (mem_support_iff.mp hc)
    rw [weight_sumMap] at hwc
    rw [monomial_eq_rename_mul_rename]
    refine rename_mul_rename_mem hW₁ hW₁' hW₂ hW₂' ?_ ?_
    · rw [← hwc, inlDeg_add_inrDeg_comp_inl]
      exact isWeightedHomogeneous_monomial _ _ _ rfl
    · rw [← hwc, inlDeg_add_inrDeg_comp_inr]
      exact isWeightedHomogeneous_monomial _ _ _ rfl
  have : FiniteDimensional K W₁ := Submodule.finiteDimensional_of_le hW₁
  have : FiniteDimensional K W₂ := Submodule.finiteDimensional_of_le hW₂
  have : FiniteDimensional K ↥(M * N) := by
    rw [← Submodule.mulMap_range]
    infer_instance
  have : FiniteDimensional K ↥((prodIdeal I₁ I₂).restrictScalars K ⊓ Γ) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have hMN : finrank K ↥(M * N) ≤ finrank K W₁ * finrank K W₂ := by
    rw [← Submodule.mulMap_range]
    refine (LinearMap.finrank_range_le _).trans ?_
    rw [Module.finrank_tensorProduct]
    exact Nat.mul_le_mul (Submodule.finrank_map_le _ _) (Submodule.finrank_map_le _ _)
  have hle := (Submodule.finrank_mono hΓ).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [hilbertFunction]
  change finrank K Γ - finrank K ↥((prodIdeal I₁ I₂).restrictScalars K ⊓ Γ) ≤ _
  rw [← hr₁, ← hr₂]
  omega

omit [DecidableEq ι₁] [DecidableEq ι₂] [Finite σ₁] [Finite σ₂] [Finite ι₁] [Finite ι₂] in
theorem finrank_comap_subtype {V : Type*} [AddCommGroup V] [Module K V] (J Γ : Submodule K V) :
    finrank K ↥(J.comap Γ.subtype) = finrank K ↥(J ⊓ Γ) := by
  have : J.comap Γ.subtype = (J ⊓ Γ).comap Γ.subtype := by
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, inf_top_eq]
  rw [this]
  exact (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq

section Lower

variable {σ ι : Type*} [DecidableEq ι]

omit [DecidableEq ι₁] [DecidableEq ι₂] [Finite σ₁] [Finite σ₂] [Finite ι₁] [Finite ι₂] in
/-- The image of `K[X]_d` in `K[X]/I` has dimension `h_I(d)`. -/
theorem finrank_map_mk [Finite σ] [Finite ι] (b : σ → ι) (I : Ideal (MvPolynomial σ K))
    (d : ι → ℕ) :
    finrank K ↥((weightedHomogeneousSubmodule K (multiWeight b) d).map
      (Ideal.Quotient.mkₐ K I).toLinearMap) = hilbertFunction b I d := by
  set Γ := weightedHomogeneousSubmodule K (multiWeight b) d
  set ψ := (Ideal.Quotient.mkₐ K I).toLinearMap ∘ₗ Γ.subtype
  have hker : LinearMap.ker ψ = (I.restrictScalars K).comap Γ.subtype := by
    ext x
    simp [ψ, Ideal.Quotient.eq_zero_iff_mem]
  have h := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_comp, Submodule.range_subtype, hker, finrank_comap_subtype] at h
  rw [hilbertFunction]
  change _ = finrank K Γ - finrank K ↥(I.restrictScalars K ⊓ Γ)
  omega

end Lower

/-- The algebra map `K[X, Y] → K[X]/I₁ ⊗ K[Y]/I₂`. -/
noncomputable def prodQuotMap (I₁ : Ideal (MvPolynomial σ₁ K)) (I₂ : Ideal (MvPolynomial σ₂ K)) :
    MvPolynomial (σ₁ ⊕ σ₂) K →ₐ[K] (MvPolynomial σ₁ K ⧸ I₁) ⊗[K] (MvPolynomial σ₂ K ⧸ I₂) :=
  aeval (R := K) (Sum.elim (fun s ↦ Ideal.Quotient.mk I₁ (X s) ⊗ₜ[K] 1) fun s ↦
    1 ⊗ₜ[K] Ideal.Quotient.mk I₂ (X s))

omit [DecidableEq ι₁] [DecidableEq ι₂] [Finite σ₁] [Finite σ₂] [Finite ι₁] [Finite ι₂] in
theorem prodQuotMap_rename_mul_rename (I₁ : Ideal (MvPolynomial σ₁ K))
    (I₂ : Ideal (MvPolynomial σ₂ K)) (p : MvPolynomial σ₁ K) (q : MvPolynomial σ₂ K) :
    prodQuotMap I₁ I₂ (rename Sum.inl p * rename Sum.inr q) =
      Ideal.Quotient.mk I₁ p ⊗ₜ Ideal.Quotient.mk I₂ q := by
  have h₁ : (prodQuotMap I₁ I₂).comp (rename Sum.inl) =
      Algebra.TensorProduct.includeLeft.comp (Ideal.Quotient.mkₐ K I₁) :=
    algHom_ext fun s ↦ by simp [prodQuotMap]
  have h₂ : (prodQuotMap I₁ I₂).comp (rename Sum.inr) =
      Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ K I₂) :=
    algHom_ext fun s ↦ by simp [prodQuotMap]
  rw [map_mul, ← AlgHom.comp_apply, h₁, ← AlgHom.comp_apply (prodQuotMap I₁ I₂), h₂]
  simp [Algebra.TensorProduct.tmul_mul_tmul]

omit [DecidableEq ι₁] [DecidableEq ι₂] [Finite σ₁] [Finite σ₂] [Finite ι₁] [Finite ι₂] in
theorem prodIdeal_le_ker (I₁ : Ideal (MvPolynomial σ₁ K)) (I₂ : Ideal (MvPolynomial σ₂ K)) :
    prodIdeal I₁ I₂ ≤ RingHom.ker (prodQuotMap I₁ I₂) := by
  refine sup_le (Ideal.map_le_iff_le_comap.mpr fun p hp ↦ ?_)
    (Ideal.map_le_iff_le_comap.mpr fun q hq ↦ ?_)
  · rw [Ideal.mem_comap, RingHom.mem_ker, ← mul_one (rename Sum.inl p), ← map_one (rename Sum.inr),
      prodQuotMap_rename_mul_rename, Ideal.Quotient.eq_zero_iff_mem.mpr hp, TensorProduct.zero_tmul]
  · rw [Ideal.mem_comap, RingHom.mem_ker, ← one_mul (rename Sum.inr q), ← map_one (rename Sum.inl),
      prodQuotMap_rename_mul_rename, Ideal.Quotient.eq_zero_iff_mem.mpr hq, TensorProduct.tmul_zero]

/-- **The lower bound** `h(d₁, d₂) ≥ h₁(d₁) h₂(d₂)`. -/
theorem le_hilbertFunction_prodIdeal (I₁ : Ideal (MvPolynomial σ₁ K))
    (I₂ : Ideal (MvPolynomial σ₂ K)) (d : ι₁ ⊕ ι₂ → ℕ) :
    hilbertFunction b₁ I₁ (d ∘ Sum.inl) * hilbertFunction b₂ I₂ (d ∘ Sum.inr) ≤
      hilbertFunction (Sum.map b₁ b₂) (prodIdeal I₁ I₂) d := by
  set Γ := weightedHomogeneousSubmodule K (multiWeight (Sum.map b₁ b₂)) d
  set Γ₁ := weightedHomogeneousSubmodule K (multiWeight b₁) (d ∘ Sum.inl)
  set Γ₂ := weightedHomogeneousSubmodule K (multiWeight b₂) (d ∘ Sum.inr)
  set U₁ := Γ₁.map (Ideal.Quotient.mkₐ K I₁).toLinearMap
  set U₂ := Γ₂.map (Ideal.Quotient.mkₐ K I₂).toLinearMap
  set φ := prodQuotMap I₁ I₂
  set T := TensorProduct.map U₁.subtype U₂.subtype
  have hT : Function.Injective T :=
    TensorProduct.map_injective_of_flat_flat _ _ U₁.injective_subtype U₂.injective_subtype
  have hrange : LinearMap.range T ≤ Γ.map φ.toLinearMap := by
    rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul u₁ u₂ =>
      obtain ⟨p₁, hp₁, hu₁⟩ := u₁.2
      obtain ⟨p₂, hp₂, hu₂⟩ := u₂.2
      refine ⟨rename Sum.inl p₁ * rename Sum.inr p₂, ?_, ?_⟩
      · refine (mem_weightedHomogeneousSubmodule _ _ _ _).mpr ?_
        rw [← inlDeg_add_inrDeg d]
        exact (isWeightedHomogeneous_rename_inl (b₂ := b₂) hp₁).mul
          (isWeightedHomogeneous_rename_inr (b₁ := b₁) hp₂)
      · simp only [T, TensorProduct.map_tmul, Submodule.subtype_apply, AlgHom.toLinearMap_apply,
          φ, prodQuotMap_rename_mul_rename]
        rw [← hu₁, ← hu₂]
        rfl
  set ψ := φ.toLinearMap ∘ₗ Γ.subtype
  have hker : ((prodIdeal I₁ I₂).restrictScalars K).comap Γ.subtype ≤ LinearMap.ker ψ :=
    fun x hx ↦ prodIdeal_le_ker I₁ I₂ hx
  have hψ := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_comp, Submodule.range_subtype] at hψ
  have h1 := Submodule.finrank_mono hker
  rw [finrank_comap_subtype] at h1
  have h2 := Submodule.finrank_mono hrange
  rw [LinearMap.finrank_range_of_inj hT, Module.finrank_tensorProduct, finrank_map_mk,
    finrank_map_mk] at h2
  have hh : hilbertFunction (Sum.map b₁ b₂) (prodIdeal I₁ I₂) d =
      finrank K Γ - finrank K ↥((prodIdeal I₁ I₂).restrictScalars K ⊓ Γ) := rfl
  rw [hh]
  omega

/-- **The Hilbert function of a product**: `h(d₁, d₂) = h₁(d₁) · h₂(d₂)`. -/
theorem hilbertFunction_prodIdeal (I₁ : Ideal (MvPolynomial σ₁ K))
    (I₂ : Ideal (MvPolynomial σ₂ K)) (d : ι₁ ⊕ ι₂ → ℕ) :
    hilbertFunction (Sum.map b₁ b₂) (prodIdeal I₁ I₂) d =
      hilbertFunction b₁ I₁ (d ∘ Sum.inl) * hilbertFunction b₂ I₂ (d ∘ Sum.inr) :=
  le_antisymm (hilbertFunction_prodIdeal_le I₁ I₂ d) (le_hilbertFunction_prodIdeal I₁ I₂ d)

section Polynomial

omit [Field K] [Finite σ₁] [Finite σ₂] [Finite ι₁] [Finite ι₂] [DecidableEq ι₁]
  [DecidableEq ι₂] in
theorem mapDomain_add_mapDomain_eq_iff (u : σ₁ →₀ ℕ) (v : σ₂ →₀ ℕ) (c : σ₁ ⊕ σ₂ →₀ ℕ) :
    Finsupp.mapDomain Sum.inl u + Finsupp.mapDomain Sum.inr v = c ↔
      u = c.comapDomain Sum.inl Sum.inl_injective.injOn ∧
        v = c.comapDomain Sum.inr Sum.inr_injective.injOn := by
  constructor
  · rintro rfl
    constructor <;> ext s <;> simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]
  · rintro ⟨rfl, rfl⟩
    exact (eq_mapDomain_add_mapDomain c).symm

omit [DecidableEq ι₁] [DecidableEq ι₂] [Finite σ₁] [Finite σ₂] [Finite ι₁] [Finite ι₂] in
/-- The coefficients of a product of polynomials in disjoint variables. -/
theorem coeff_rename_inl_mul_rename_inr {R : Type*} [CommSemiring R] (P : MvPolynomial ι₁ R)
    (Q : MvPolynomial ι₂ R) (α : ι₁ ⊕ ι₂ →₀ ℕ) :
    (rename Sum.inl P * rename Sum.inr Q).coeff α =
      P.coeff (α.comapDomain Sum.inl Sum.inl_injective.injOn) *
        Q.coeff (α.comapDomain Sum.inr Sum.inr_injective.injOn) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P P' hP hP' =>
    simp only [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hP, hP']
  | monomial u a =>
    induction Q using MvPolynomial.induction_on' with
    | add Q Q' hQ hQ' =>
      simp only [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hQ, hQ']
    | monomial v c =>
      rw [rename_monomial, rename_monomial, monomial_mul_monomial, coeff_monomial, coeff_monomial,
        coeff_monomial]
      by_cases hu : u = α.comapDomain Sum.inl Sum.inl_injective.injOn <;>
        by_cases hv : v = α.comapDomain Sum.inr Sum.inr_injective.injOn <;>
        simp [hu, hv, mapDomain_add_mapDomain_eq_iff]

omit [DecidableEq ι₁] [DecidableEq ι₂] [Finite σ₁] [Finite σ₂] [Finite ι₁] [Finite ι₂] in
/-- Disjoint variables add total degrees. -/
theorem totalDegree_rename_inl_mul_rename_inr {P : MvPolynomial ι₁ ℚ} {Q : MvPolynomial ι₂ ℚ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (rename Sum.inl P * rename Sum.inr Q).totalDegree = P.totalDegree + Q.totalDegree := by
  refine le_antisymm ((totalDegree_mul _ _).trans (add_le_add (totalDegree_rename_le _ _)
    (totalDegree_rename_le _ _))) ?_
  obtain ⟨α₁, hα₁, h₁⟩ := exists_coeff_ne_zero_degree_eq hP
  obtain ⟨α₂, hα₂, h₂⟩ := exists_coeff_ne_zero_degree_eq hQ
  set α := Finsupp.mapDomain Sum.inl α₁ + Finsupp.mapDomain Sum.inr α₂
  obtain ⟨e₁, e₂⟩ := (mapDomain_add_mapDomain_eq_iff α₁ α₂ α).mp rfl
  have hne : (rename Sum.inl P * rename Sum.inr Q).coeff α ≠ 0 := by
    rw [coeff_rename_inl_mul_rename_inr, ← e₁, ← e₂]
    exact mul_ne_zero hα₁ hα₂
  have hα : α.degree = α₁.degree + α₂.degree := by simp [α]
  rw [← h₁, ← h₂, ← hα, Finsupp.degree_apply]
  exact le_totalDegree (mem_support_iff.mpr hne)

omit [DecidableEq ι₁] [DecidableEq ι₂] [Finite σ₁] [Finite σ₂] [Finite ι₁] [Finite ι₂] in
theorem isWeightedHomogeneous_map {σ τ M M' : Type*} [AddCommMonoid M] [AddCommMonoid M']
    {w : σ → M} {w' : τ → M'} (φ : M →+ M') {f : σ → τ} (h : ∀ s, w' (f s) = φ (w s))
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsWeightedHomogeneous w) :
    (I.map (rename (R := K) f)).IsWeightedHomogeneous w' := by
  classical
  set H := {p ∈ I | ∃ d, IsWeightedHomogeneous w p d}
  have hIH : I = Ideal.span H := by
    refine le_antisymm (fun p hp ↦ ?_) (Ideal.span_le.mpr fun p hp ↦ hp.1)
    rw [← sum_weightedHomogeneousComponent w p,
      finsum_eq_sum _ (weightedHomogeneousComponent_finsupp p)]
    exact Ideal.sum_mem _ fun d _ ↦ Ideal.subset_span
      ⟨hI hp d, d, weightedHomogeneousComponent_isWeightedHomogeneous d p⟩
  rw [hIH, Ideal.map_span]
  refine isWeightedHomogeneous_span fun _ ⟨p, ⟨_, d, hd⟩, hp⟩ ↦ ?_
  exact ⟨φ d, hp ▸ isWeightedHomogeneous_rename φ h hd⟩

omit [Finite σ₁] [Finite σ₂] [Finite ι₁] [Finite ι₂] in
theorem isWeightedHomogeneous_prodIdeal {I₁ : Ideal (MvPolynomial σ₁ K)}
    {I₂ : Ideal (MvPolynomial σ₂ K)} (hI₁ : I₁.IsWeightedHomogeneous (multiWeight b₁))
    (hI₂ : I₂.IsWeightedHomogeneous (multiWeight b₂)) :
    (prodIdeal I₁ I₂).IsWeightedHomogeneous (multiWeight (Sum.map b₁ b₂)) :=
  (isWeightedHomogeneous_map inlDeg multiWeight_sumMap_inl hI₁).sup
    (isWeightedHomogeneous_map inrDeg multiWeight_sumMap_inr hI₂)

/-- **The Hilbert polynomial of a product**: `H(T₁, T₂) = H₁(T₁) · H₂(T₂)`. -/
theorem hilbertPoly_prodIdeal (hb₁ : Function.Surjective b₁) (hb₂ : Function.Surjective b₂)
    {I₁ : Ideal (MvPolynomial σ₁ K)} {I₂ : Ideal (MvPolynomial σ₂ K)}
    (hI₁ : I₁.IsWeightedHomogeneous (multiWeight b₁))
    (hI₂ : I₂.IsWeightedHomogeneous (multiWeight b₂)) :
    hilbertPoly (Sum.map b₁ b₂) (prodIdeal I₁ I₂) =
      rename Sum.inl (hilbertPoly b₁ I₁) * rename Sum.inr (hilbertPoly b₂ I₂) := by
  obtain ⟨d₁, hd₁⟩ := exists_forall_le_hilbertFunction_eq_hilbertPoly hb₁ hI₁
  obtain ⟨d₂, hd₂⟩ := exists_forall_le_hilbertFunction_eq_hilbertPoly hb₂ hI₂
  refine hilbertPoly_eq_of_forall_le (Sum.map_surjective.mpr ⟨hb₁, hb₂⟩)
    (isWeightedHomogeneous_prodIdeal hI₁ hI₂) (d₀ := Sum.elim d₁ d₂) fun d hd ↦ ?_
  rw [hilbertFunction_prodIdeal, Nat.cast_mul, map_mul, eval_rename, eval_rename,
    hd₁ (d ∘ Sum.inl) fun i ↦ hd (Sum.inl i), hd₂ (d ∘ Sum.inr) fun i ↦ hd (Sum.inr i)]
  rfl

/-- **The dimension of a product** is the sum of the dimensions. -/
theorem totalDegree_hilbertPoly_prodIdeal (hb₁ : Function.Surjective b₁)
    (hb₂ : Function.Surjective b₂) {I₁ : Ideal (MvPolynomial σ₁ K)}
    {I₂ : Ideal (MvPolynomial σ₂ K)} (hI₁ : I₁.IsWeightedHomogeneous (multiWeight b₁))
    (hI₂ : I₂.IsWeightedHomogeneous (multiWeight b₂)) (hne₁ : hilbertPoly b₁ I₁ ≠ 0)
    (hne₂ : hilbertPoly b₂ I₂ ≠ 0) :
    (hilbertPoly (Sum.map b₁ b₂) (prodIdeal I₁ I₂)).totalDegree =
      (hilbertPoly b₁ I₁).totalDegree + (hilbertPoly b₂ I₂).totalDegree := by
  rw [hilbertPoly_prodIdeal hb₁ hb₂ hI₁ hI₂, totalDegree_rename_inl_mul_rename_inr hne₁ hne₂]

/-- **The degrees of a product** (Evertse 1995, Lemma 2):
`d_{(α₁, α₂)}(I₁ × I₂) = d_{α₁}(I₁) · d_{α₂}(I₂)`. -/
theorem multidegree_prodIdeal [Fintype ι₁] [Fintype ι₂] (hb₁ : Function.Surjective b₁)
    (hb₂ : Function.Surjective b₂) {I₁ : Ideal (MvPolynomial σ₁ K)}
    {I₂ : Ideal (MvPolynomial σ₂ K)} (hI₁ : I₁.IsWeightedHomogeneous (multiWeight b₁))
    (hI₂ : I₂.IsWeightedHomogeneous (multiWeight b₂)) (α : ι₁ ⊕ ι₂ →₀ ℕ) :
    multidegree (Sum.map b₁ b₂) (prodIdeal I₁ I₂) α =
      multidegree b₁ I₁ (α.comapDomain Sum.inl Sum.inl_injective.injOn) *
        multidegree b₂ I₂ (α.comapDomain Sum.inr Sum.inr_injective.injOn) := by
  rw [multidegree, multidegree, multidegree, hilbertPoly_prodIdeal hb₁ hb₂ hI₁ hI₂,
    coeff_rename_inl_mul_rename_inr, Fintype.prod_sum_type]
  simp only [Finsupp.comapDomain_apply]
  ring

end Polynomial

end MvPolynomial

end
end IntervalSource65
