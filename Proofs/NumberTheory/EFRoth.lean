import Proofs.NumberTheory.SubspaceTheorem
import Proofs.NumberTheory.EFBezout
import Proofs.NumberTheory.EFPolynomials
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Proofs.NumberTheory.EFIntersection
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Data.Finsupp.Interval

/-!
Adapted for Lean 4.36 from rwst/Subspace-Theorems at commit
30cdebcd87e4d990b3f08e1b3828b3bda7883c06. See Subspace-LICENSE.txt.
The original copyright and authorship are recorded at each source
boundary. The port reuses the local qualitative development, groups
imports and encloses the source files in individual Lean sections.
-/

-- Upstream file DiophantineApproximation/TaylorAtPrimeHasse.lean
section IntervalSource66
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






-- Used only inside proofs.


/-!
# The Taylor map at the generic point of a prime, by Hasse derivatives

`STForMathlib`'s multiplicity estimate (`MvPolynomial.prod_mul_pow_le_localLength`) and its
combination with the excess Bézout inequality (`MvPolynomial.prod_mul_pow_mul_multidegree_le`)
state their vanishing hypothesis through the Taylor map at the generic point of `𝔭`,
`taylorAtPrime 𝔭 v : B → (B/𝔭)[Z_1, …, Z_d]`, `X_s ↦ (X_s mod 𝔭) + ∑_{v_α = s} Z_α`. This file
reads its coefficients as Hasse derivatives: for injective `v`, the coefficient of `Z^γ` is
`∂_{v_* γ} P mod 𝔭`, where `v_* γ` is `γ` moved to the variables `v_α`. The hypothesis of the
product theorem, *every `P ∈ I` has vanishing Hasse derivatives modulo `𝔭` in the directions `v_α`
up to weighted order `ε`*, then becomes Rémond's (Rémond 2001, §3), and it is enough to ask it of
the generators of `I`.

The directions `v_α` in the multiplicity estimate are automatically distinct: `∂Q_α/∂X_{v_α} ∉ 𝔭`
while `∂Q_β/∂X_{v_α} ∈ 𝔭` for `β ≠ α`.

The file lives here rather than in `STForMathlib` because the Hasse calculus
(`DiophantineApproximation/MvHasseDeriv.lean`, `.../MvHasseDerivTaylor.lean`) does.

## Main statements

* `MvPolynomial.coeff_taylorAtPrime`: the coefficient of `Z^γ` is `∂_{v_* γ} P mod 𝔭`.
* `MvPolynomial.taylorAtPrime_mem_weightIdeal_iff`: vanishing to weighted order `> a` is the
  vanishing modulo `𝔭` of the Hasse derivatives of weight `≤ a`.
* `MvPolynomial.prod_mul_pow_mul_multidegree_le_of_hasseDeriv`: the degree inequality of the
  product theorem with the vanishing hypothesis on Hasse derivatives of generators.
* `MvPolynomial.prod_pow_mul_pow_mul_multidegree_le`: the same in characteristic `0` with the
  transversal equations supplied (`MvPolynomial.exists_transversal_fin_of_hilbertPoly_ne_zero`):
  the hypothesis is Rémond's, vanishing of all Hasse derivatives of weight `≤ ε` for the weights
  `1/δ_i` on the factors, and the product is `∏_i δ_i^{c_i}` with `c_i` the number of variables
  of factor `i` outside an adapted transcendence basis.
* `MvPolynomial.prod_pow_mul_pow_le`: with `β` the type of that basis, `d_β(𝔭) ≥ 1`
  (`MvPolynomial.totalDegree_hilbertPoly_eq_and_one_le_multidegree`), so
  `ε^t ∏_i δ_i^{c_i}` is at most the Bézout number.

This is part of Layer Q1.1e of the `QuantitativeSubspace` roadmap.
-/



open Finset

namespace MvPolynomial

section Taylor

variable {σ R : Type*} [CommRing R] [DecidableEq σ] {d : ℕ} (𝔭 : Ideal (MvPolynomial σ R))
  {v : Fin d → σ}

/-- For injective `v`, the Taylor map at the generic point is the substitution `X ↦ X + Y`
(`MvPolynomial.coeff_taylor`), followed by reduction modulo `𝔭` and by `Y_{v_α} ↦ Z_α`,
`Y_s ↦ 0` off the range of `v`. -/
theorem taylorAtPrime_eq_killCompl (hv : Function.Injective v) (P : MvPolynomial σ R) :
    taylorAtPrime 𝔭 v P = killCompl hv (map (Ideal.Quotient.mk 𝔭)
      (aeval (fun j ↦ C (X j) + X j) P : MvPolynomial σ (MvPolynomial σ R))) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [taylorAtPrime]; rfl
  | add p q hp hq => rw [map_add, hp, hq, map_add, map_add, map_add]
  | mul_X p j hp =>
    rw [map_mul, hp, map_mul, map_mul, map_mul, taylorAtPrime_X, aeval_X, map_add, map_C, map_X,
      map_add, killCompl_C]
    congr 2
    by_cases hj : j ∈ Set.range v
    · obtain ⟨α, rfl⟩ := hj
      have hs : ({β | v β = v α} : Finset (Fin d)) = {α} := by
        ext β
        simp [hv.eq_iff]
      rw [hs, Finset.sum_singleton, killCompl, aeval_X, dite_eq_left ⟨α, rfl⟩]
      congr 1
      exact ((Equiv.ofInjective v hv).symm_apply_apply α).symm
    · have hs : ({β | v β = j} : Finset (Fin d)) = ∅ := by
        ext β
        simpa using fun h ↦ hj ⟨β, h⟩
      rw [hs, Finset.sum_empty, killCompl, aeval_X, dite_eq_right hj]

/-- **The Hasse-derivative bridge.** For injective `v`, the coefficient of `Z^γ` in the Taylor map
at the generic point is the Hasse derivative `∂_{v_* γ} P` modulo `𝔭`. -/
theorem coeff_taylorAtPrime (hv : Function.Injective v) (P : MvPolynomial σ R)
    (γ : Fin d →₀ ℕ) :
    (taylorAtPrime 𝔭 v P).coeff γ = Ideal.Quotient.mk 𝔭 (hasseDeriv (γ.mapDomain v) P) := by
  rw [taylorAtPrime_eq_killCompl 𝔭 hv, coeff_killCompl, coeff_map, coeff_taylor]

/-- **Vanishing to weighted order by Hasse derivatives.** For injective `v` and nonnegative
weights `c`, `taylorAtPrime 𝔭 v P` has only monomials of weight `> a` exactly when every Hasse
derivative of `P` in the directions `v_α` of weight `≤ a` lies in `𝔭`. -/
theorem taylorAtPrime_mem_weightIdeal_iff (hv : Function.Injective v) {c : Fin d → ℝ}
    (hc : ∀ α, 0 ≤ c α) {a : ℝ} (P : MvPolynomial σ R) :
    taylorAtPrime 𝔭 v P ∈ (weightIdeal c a : Ideal (MvPolynomial (Fin d) _)) ↔
      ∀ γ : Fin d →₀ ℕ, Finsupp.weight c γ ≤ a → hasseDeriv (γ.mapDomain v) P ∈ 𝔭 := by
  rw [weightIdeal, monomialSpan, mem_ideal_span_monomial_image]
  constructor
  · intro h γ hγ
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_taylorAtPrime 𝔭 hv]
    by_contra hne
    obtain ⟨μ, hμ, hle⟩ := h γ (mem_support_iff.mpr hne)
    exact (not_lt.mpr hγ) (hμ.trans_le (weight_mono_of_nonneg hc hle))
  · intro h γ hγ
    refine ⟨γ, ?_, le_rfl⟩
    change a < Finsupp.weight c γ
    refine not_le.mp fun hle ↦ ?_
    rw [mem_support_iff, coeff_taylorAtPrime 𝔭 hv, Ne, Ideal.Quotient.eq_zero_iff_mem] at hγ
    exact hγ (h γ hle)

omit [DecidableEq σ] in
/-- The directions of a transversal family are distinct. -/
theorem injective_of_pderiv_mem {Q : Fin d → MvPolynomial σ R}
    (hoff : ∀ α β, α ≠ β → pderiv (v α) (Q β) ∈ 𝔭) (hdiag : ∀ α, pderiv (v α) (Q α) ∉ 𝔭) :
    Function.Injective v := by
  intro α β h
  by_contra hne
  exact hdiag β (h ▸ hoff α β hne)

end Taylor

section Bezout

variable {σ ι K : Type*} [Field K] [DecidableEq ι] {b : σ → ι} [Finite σ] [Fintype ι]
  {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime]

/-- **Multiplicity against degree, with Hasse derivatives** (Rémond 2001, proof of Prop. 2.1,
degree part). Let `I` be generated by multihomogeneous polynomials `R` of multidegree `e`, and `𝔭`
a multihomogeneous minimal prime of `I` of height `t`, with transversal `Q_α ∈ 𝔭` in the
directions `v_α`. If `I` lies in the ideal generated by a set `R'` (for instance `R' = R`) every
element of which has `∂_{v_* γ} P ∈ 𝔭` whenever `∑ γ_α / δ_α ≤ ε`, then `ε^t (∏ δ_α) d_β(𝔭)` is
at most the Bézout number. -/
theorem prod_mul_pow_mul_multidegree_le_of_hasseDeriv [Infinite K] (hb : Function.Surjective b)
    {e : ι → ℕ} {R : Set (MvPolynomial σ K)}
    (hR : ∀ r ∈ R, IsWeightedHomogeneous (multiWeight b) r e)
    (h𝔭R : 𝔭 ∈ (Ideal.span R).minimalPrimes) (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b))
    (hne : hilbertPoly b 𝔭 ≠ 0) {t : ℕ} (ht : 𝔭.height = t) {v : Fin t → σ}
    {Q : Fin t → MvPolynomial σ K} (hQ : ∀ α, Q α ∈ 𝔭)
    (hoff : ∀ α β, α ≠ β → pderiv (v α) (Q β) ∈ 𝔭) (hdiag : ∀ α, pderiv (v α) (Q α) ∉ 𝔭)
    {δ : Fin t → ℕ} (hδ : ∀ α, 0 < δ α) {ε : ℝ} (hε : 0 < ε) {R' : Set (MvPolynomial σ K)}
    (hRR' : Ideal.span R ≤ Ideal.span R')
    (hI : ∀ P ∈ R', ∀ γ : Fin t →₀ ℕ, Finsupp.weight (fun α ↦ ((δ α : ℝ))⁻¹) γ ≤ ε →
      hasseDeriv (γ.mapDomain v) P ∈ 𝔭)
    (β : ι →₀ ℕ) (hβ : (bottomType b).degree - t ≤ β.degree) :
    (∏ α, (δ α : ℝ)) * ε ^ t * multidegree b 𝔭 β ≤
      ∑ f : Fin t → ι with β + ∑ j, Finsupp.single (f j) 1 = bottomType b,
        ∏ j, (e (f j) : ℝ) := by
  classical
  have hv := injective_of_pderiv_mem 𝔭 hoff hdiag
  refine prod_mul_pow_mul_multidegree_le hb hR h𝔭R h𝔭 hne ht hQ hoff hdiag hδ hε
    (hRR'.trans (Ideal.span_le.mpr fun P hP ↦ ?_)) β hβ
  exact (taylorAtPrime_mem_weightIdeal_iff 𝔭 hv (fun α ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
    P).mpr (hI P hP)

omit [DecidableEq ι] [Finite σ] [𝔭.IsPrime] in
/-- Regrouping `∏_α δ_{b(v_α)}` by factors, for `v` a bijection onto the complement of `T`. -/
theorem prod_comp_eq_prod_pow {T : Finset σ} {t : ℕ} {v : Fin t → σ}
    (hv : Function.Injective v) (hrange : Set.range v = (T : Set σ)ᶜ) (δ : ι → ℕ) :
    ∏ α, (δ (b (v α)) : ℝ) = ∏ i, (δ i : ℝ) ^ {s | s ∉ T ∧ b s = i}.ncard := by
  classical
  have hcount : ∀ i, (Finset.univ.filter fun α ↦ b (v α) = i).card =
      {s | s ∉ T ∧ b s = i}.ncard := by
    intro i
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ hv]
    congr 1
    ext s
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨α, hα, rfl⟩
      refine ⟨fun h ↦ ?_, hα⟩
      have : v α ∈ Set.range v := ⟨α, rfl⟩
      rw [hrange] at this
      exact this h
    · rintro ⟨hs, hbs⟩
      have : s ∈ Set.range v := by
        rw [hrange]
        exact hs
      obtain ⟨α, rfl⟩ := this
      exact ⟨α, hbs, rfl⟩
  rw [← Finset.prod_fiberwise' Finset.univ (fun α ↦ b (v α)) (fun i ↦ (δ i : ℝ))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_const, hcount]

/-- **Multiplicity against degree in characteristic `0`** (Rémond 2001, proof of Prop. 2.1,
degree part). Let `I` be generated by multihomogeneous polynomials `R` of multidegree `e`, and `𝔭`
a multihomogeneous minimal prime of `I` of height `t`. Give the variables of factor `i` the
weight `1/δ_i`, and suppose `I` lies in the ideal generated by a set `R'` (for instance `R' = R`)
every element of which has `∂_κ P ∈ 𝔭` for all `κ` of weight `≤ ε`. Then
for a transcendence basis `(x_t)_{t ∈ T}` of `B/𝔭` adapted to the factors (each `x_s`, `s ∉ T`,
algebraic over the `x_t`, `t ∈ T`, of factor `≥` that of `s`), with `c_i` the number of variables
of factor `i` outside `T` (so `∑ c_i = t`),
`ε^t (∏_i δ_i^{c_i}) d_β(𝔭) ≤ ∑_{f : β + ∑ ε_{f j} = n} ∏ e(f j)`. The basis meets every factor,
and `t + |T| = |σ|`. -/
theorem prod_pow_mul_pow_mul_multidegree_le [CharZero K] [LinearOrder ι]
    (hb : Function.Surjective b) {e : ι → ℕ}
    {R : Set (MvPolynomial σ K)} (hR : ∀ r ∈ R, IsWeightedHomogeneous (multiWeight b) r e)
    (h𝔭R : 𝔭 ∈ (Ideal.span R).minimalPrimes) (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b))
    (hne : hilbertPoly b 𝔭 ≠ 0) {t : ℕ} (ht : 𝔭.height = t)
    {δ : ι → ℕ} (hδ : ∀ i, 0 < δ i) {ε : ℝ} (hε : 0 < ε) {R' : Set (MvPolynomial σ K)}
    (hRR' : Ideal.span R ≤ Ideal.span R')
    (hI : ∀ P ∈ R', ∀ κ : σ →₀ ℕ, Finsupp.weight (fun s ↦ ((δ (b s) : ℝ))⁻¹) κ ≤ ε →
      hasseDeriv κ P ∈ 𝔭) :
    ∃ T : Finset σ,
      IsTranscendenceBasis K (fun t : (T : Set σ) ↦ Ideal.Quotient.mk 𝔭 (X (t : σ))) ∧
      (∀ s ∉ T, IsAlgebraic (Algebra.adjoin K
        ((fun t ↦ Ideal.Quotient.mk 𝔭 (X t)) '' {t | t ∈ T ∧ b s ≤ b t}))
          (Ideal.Quotient.mk 𝔭 (X s))) ∧
      (∀ i, ∃ s ∈ T, b s = i) ∧ t + #T = Nat.card σ ∧
      ∀ β : ι →₀ ℕ, (bottomType b).degree - t ≤ β.degree →
        (∏ i, (δ i : ℝ) ^ {s | s ∉ T ∧ b s = i}.ncard) * ε ^ t * multidegree b 𝔭 β ≤
          ∑ f : Fin t → ι with β + ∑ j, Finsupp.single (f j) 1 = bottomType b,
            ∏ j, (e (f j) : ℝ) := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨T, hB, hadapt, hTb, hcard, v, hv, hrange, Q, hQ, hoff, hdiag⟩ :=
    exists_transversal_fin_of_hilbertPoly_ne_zero hb 𝔭 h𝔭 hne ht
  refine ⟨T, hB, hadapt, hTb, hcard, fun β hβ ↦ ?_⟩
  rw [← prod_comp_eq_prod_pow hv hrange δ]
  exact prod_mul_pow_mul_multidegree_le_of_hasseDeriv (δ := fun α ↦ δ (b (v α))) hb hR
    h𝔭R h𝔭 hne ht hQ hoff hdiag (fun α ↦ hδ _) hε hRR'
    (fun P hP γ hγ ↦ hI P hP _
      (by rwa [weight_mapDomain (w := fun α ↦ ((δ (b (v α)) : ℝ))⁻¹)
        (w' := fun s ↦ ((δ (b s) : ℝ))⁻¹) (AddMonoidHom.id ℝ) (f := v) (fun _ ↦ rfl)])) β hβ

/-- **Rémond's multiplicity estimate against the Bézout number** (Rémond 2001, Prop. 2.1, degree
part, in characteristic `0`). Under the hypotheses of
`MvPolynomial.prod_pow_mul_pow_mul_multidegree_le`, take `β` the type of the adapted transcendence
basis `T`, `β_i = |T ∩ factor i| - 1`. Then `|β| = deg H_𝔭` and `d_β(𝔭)` is a positive integer,
so
`ε^t ∏_i δ_i^{c_i} ≤ ∑_{f : β + ∑ ε_{f j} = n} ∏ e(f j)`, `c_i = |factor i \ T|`. -/
theorem prod_pow_mul_pow_le [CharZero K] [LinearOrder ι]
    (hb : Function.Surjective b) {e : ι → ℕ}
    {R : Set (MvPolynomial σ K)} (hR : ∀ r ∈ R, IsWeightedHomogeneous (multiWeight b) r e)
    (h𝔭R : 𝔭 ∈ (Ideal.span R).minimalPrimes) (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b))
    (hne : hilbertPoly b 𝔭 ≠ 0) {t : ℕ} (ht : 𝔭.height = t)
    {δ : ι → ℕ} (hδ : ∀ i, 0 < δ i) {ε : ℝ} (hε : 0 < ε) {R' : Set (MvPolynomial σ K)}
    (hRR' : Ideal.span R ≤ Ideal.span R')
    (hI : ∀ P ∈ R', ∀ κ : σ →₀ ℕ, Finsupp.weight (fun s ↦ ((δ (b s) : ℝ))⁻¹) κ ≤ ε →
      hasseDeriv κ P ∈ 𝔭) :
    ∃ T : Finset σ,
      IsTranscendenceBasis K (fun t : (T : Set σ) ↦ Ideal.Quotient.mk 𝔭 (X (t : σ))) ∧
      (∀ s ∉ T, IsAlgebraic (Algebra.adjoin K
        ((fun t ↦ Ideal.Quotient.mk 𝔭 (X t)) '' {t | t ∈ T ∧ b s ≤ b t}))
          (Ideal.Quotient.mk 𝔭 (X s))) ∧
      (hilbertPoly b 𝔭).totalDegree = (coneType b T).degree ∧
      1 ≤ multidegree b 𝔭 (coneType b T) ∧
      (∏ i, (δ i : ℝ) ^ {s | s ∉ T ∧ b s = i}.ncard) * ε ^ t ≤
        ∑ f : Fin t → ι with coneType b T + ∑ j, Finsupp.single (f j) 1 = bottomType b,
          ∏ j, (e (f j) : ℝ) := by
  have := Fintype.ofFinite σ
  obtain ⟨T, hB, hadapt, hTb, hcard, h⟩ :=
    prod_pow_mul_pow_mul_multidegree_le hb hR h𝔭R h𝔭 hne ht hδ hε hRR' hI
  obtain ⟨hdeg, hpos⟩ := totalDegree_hilbertPoly_eq_and_one_le_multidegree hb h𝔭 hB hTb
  refine ⟨T, hB, hadapt, hdeg, hpos, ?_⟩
  have hβ : (bottomType b).degree - t ≤ (coneType b T).degree := by
    have h1 := degree_coneType_add_card b hTb
    have h2 := degree_coneType_add_card b (V := univ) fun i ↦
      (hb i).imp fun s hs ↦ ⟨mem_univ s, hs⟩
    rw [bottomType_eq_coneType]
    rw [Nat.card_eq_fintype_card] at hcard
    rw [Finset.card_univ] at h2
    omega
  have hpos' : (1 : ℝ) ≤ multidegree b 𝔭 (coneType b T) := by exact_mod_cast hpos
  refine le_trans ?_ (h _ hβ)
  exact le_mul_of_one_le_right (mul_nonneg (Finset.prod_induction _ (0 ≤ ·)
    (fun _ _ ↦ mul_nonneg) zero_le_one fun _ _ ↦ by positivity) (by positivity)) hpos'

end Bezout

end MvPolynomial

end
end IntervalSource66

-- Upstream file QuantitativeSubspace/ProductTheorem.lean
section IntervalSource67
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.




/-!
# The product theorem, geometric part (Rémond 2001, Prop. 2.1)

Let `𝔭` be a multihomogeneous prime of `B = K[X]`, `K` of characteristic `0`, with the variables in
blocks `b : σ → Fin m`, minimal over an ideal generated by polynomials `R` of multidegree `δ`, and
suppose every `P ∈ R` has `∂_κ P ∈ 𝔭` whenever `∑_s κ_s / δ_{b s} ≤ ε` (Rémond's hypothesis: `𝔭` is
a component of the zeros of index `σ` and of index `σ + ε` of a polynomial of multidegree `δ`). If
`δ` is decreasing and `δ_i / δ_{i+1} > (m/ε)^t` with `t = ht 𝔭`, then `𝔭` is a minimal prime of
the ideal generated by its traces on the blocks: the subvariety is a component of the product of its
projections to the factors. Moreover, with `β_i` the dimension of the projection to factor `i`,
`ε^t d_β(𝔭) ≤ t!/∏_i c_i! ≤ m^t`, `c_i` the codimensions of the projections
(`MvPolynomial.productTheorem`; the product part alone is
`MvPolynomial.mem_minimalPrimes_span_of_productTheorem`). This is
G. Rémond, *Sur le théorème du produit*, J. Théor. Nombres Bordeaux **13** (2001), Prop. 2.1 and
Thm. 1.1, with `m^t` in place of Rémond's sharper `ψ(t)`.

The proof is Rémond's, with ranks of the algebraic matroid of the variables in place of heights of
primes. Take a transcendence basis `T` adapted to the last blocks, giving the transversal
equations and the exponents `c_i = |block i \ T|`, and a transcendence basis `T'` adapted to the
first blocks, giving the type `β'` with `d_{β'}(𝔭) ≥ 1`. The degree inequality
`ε^t ∏_i δ_i^{c_i} d_{β'}(𝔭) ≤ #F · ∏_i δ_i^{c'_i}`
(`MvPolynomial.prod_pow_mul_pow_mul_multidegree_le`) compares the two. Abel summation over the cuts
`P_k = {s | b s < k}` writes
`∑_i (c_i - c'_i) log δ_i = ∑_k E_k (log δ_{k-1} - log δ_k)` with
`E_k = r(P_k) + r(σ \ P_k) - r(σ) ≥ 0`, so the ratio condition forces every `E_k = 0`, and
`MvPolynomial.sum_eRk_le_of_forall_cut` with `MvPolynomial.mem_minimalPrimes_span_of_sum_eRk_le`
concludes.

Tight cuts also force the adapted basis `T` to meet each block in a basis of it, so its type
`β = coneType b T` is the type `(dim Z_i)_i` of the factors, and the degree inequality at `β`
is Rémond's `d(Z) ≤ ρ(ε, Z)`. `MvPolynomial.productTheorem_of_basis` states the theorem for a
given adapted basis `T`, so that the height part (`QuantitativeSubspace.ProductTheoremHeight`) can
use the same `T`.

The degree part needs no ratio condition: for the type `β` of the adapted basis,
`ε^t d_β(𝔭) ≤ #{f : Fin t → Fin m | β + ∑_j ε_{f j} = n}`, a multinomial coefficient
(`MvPolynomial.mul_multidegree_le_card`).

The form with the zeros of index `σ` of one polynomial, and Rémond's Cor. 1.1, are in
`QuantitativeSubspace.ZerosOfIndex`.

This is part of Layer Q1.2 of the `QuantitativeSubspace` roadmap.
-/



open Finset

namespace MvPolynomial

/-- **Abel summation against nonnegative partial sums.** If the partial sums `G_k = ∑_{j<k} a_j`
are nonnegative integers with `G_m = 0`, `L` is decreasing on `[0, m)`, and `∑_{j<m} a_j L_j ≤ C`
while every gap `L_k - L_{k+1}` exceeds `C`, then every `G_k`, `k ≤ m`, vanishes:
`∑_{j<m} a_j L_j = ∑_{k<m-1} (L_k - L_{k+1}) G_{k+1}`. -/
theorem sum_range_eq_zero_of_sum_mul_le {m : ℕ} {a : ℕ → ℤ} {L : ℕ → ℝ} {C : ℝ}
    (hnn : ∀ k ≤ m, 0 ≤ ∑ j ∈ range k, a j) (htot : ∑ j ∈ range m, a j = 0)
    (hL : ∀ k, k + 1 < m → L (k + 1) ≤ L k)
    (hsum : ∑ j ∈ range m, (a j : ℝ) * L j ≤ C) (hgap : ∀ k, k + 1 < m → C < L k - L (k + 1))
    {k : ℕ} (hk : k ≤ m) : ∑ j ∈ range k, a j = 0 := by
  by_contra hne
  have hpos : 1 ≤ ∑ j ∈ range k, a j := by
    have := hnn k hk
    omega
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hne
  have hkm : k ≠ m := by
    rintro rfl
    exact hne htot
  have habel := Finset.sum_range_by_parts L (fun j ↦ (a j : ℝ)) m
  have hG : ∀ n, ∑ i ∈ range n, (a i : ℝ) = ((∑ i ∈ range n, a i : ℤ) : ℝ) := fun n ↦ by
    push_cast
    rfl
  simp only [smul_eq_mul] at habel
  rw [hG m, htot, Int.cast_zero, mul_zero, zero_sub] at habel
  have hterm : ∀ i ∈ range (m - 1),
      0 ≤ -((L (i + 1) - L i) * ∑ j ∈ range (i + 1), (a j : ℝ)) := by
    intro i hi
    rw [mem_range] at hi
    rw [hG, neg_mul_eq_neg_mul, neg_sub]
    exact mul_nonneg (sub_nonneg.mpr (hL i (by omega)))
      (by exact_mod_cast hnn (i + 1) (by omega))
  have hsingle := Finset.single_le_sum hterm (mem_range.mpr (show k - 1 < m - 1 by omega))
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0), hG, neg_mul_eq_neg_mul, neg_sub]
    at hsingle
  have hgapk := hgap (k - 1) (by omega)
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)] at hgapk
  have hGk : (1 : ℝ) ≤ ((∑ j ∈ range k, a j : ℤ) : ℝ) := by exact_mod_cast hpos
  have hLk : 0 ≤ L (k - 1) - L k := by
    have := hL (k - 1) (by omega)
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)] at this
    linarith
  have : C < ∑ j ∈ range m, (a j : ℝ) * L j := by
    have h1 : (L (k - 1) - L k) ≤ (L (k - 1) - L k) * ((∑ j ∈ range k, a j : ℤ) : ℝ) :=
      le_mul_of_one_le_right hLk hGk
    have h2 : ∑ j ∈ range m, (a j : ℝ) * L j =
        ∑ i ∈ range (m - 1), -((L (i + 1) - L i) * ∑ j ∈ range (i + 1), (a j : ℝ)) := by
      rw [← Finset.sum_neg_distrib] at habel
      simpa only [mul_comm] using habel
    rw [h2]
    linarith
  linarith

/-- **The cuts are tight under the ratio condition.** If `∏_i δ_i^{c_i} ε^t ≤ F ∏_i δ_i^{c'_i}`
with `F ≤ m^t`, `δ` decreasing with `δ_i / δ_{i+1} > (m/ε)^t`, and the differences
`a_i = c_i - c'_i` have nonnegative partial sums summing to `0`, then every partial sum vanishes.
This is `MvPolynomial.sum_range_eq_zero_of_sum_mul_le` after taking logarithms. -/
theorem sum_range_eq_zero_of_prod_pow_le {m t : ℕ} {δ : Fin m → ℕ} (hδ : ∀ i, 0 < δ i)
    (hanti : Antitone δ) {ε : ℝ} (hε : 0 < ε) {F : ℕ} (hF : F ≤ m ^ t)
    (hratio : ∀ i j : Fin m, (i : ℕ) + 1 = j → (m : ℝ) ^ t < ε ^ t * (δ i / δ j))
    {c c' : Fin m → ℕ} (h : (∏ i, (δ i : ℝ) ^ c i) * ε ^ t ≤ F * ∏ i, (δ i : ℝ) ^ c' i)
    {a : ℕ → ℤ} (ha : ∀ i : Fin m, a i = (c i : ℤ) - c' i)
    (hnn : ∀ k ≤ m, 0 ≤ ∑ j ∈ range k, a j) (htot : ∑ j ∈ range m, a j = 0)
    {k : ℕ} (hk : k ≤ m) : ∑ j ∈ range k, a j = 0 := by
  have hδR : ∀ i, (0 : ℝ) < δ i := fun i ↦ Nat.cast_pos.mpr (hδ i)
  have hP : ∀ c : Fin m → ℕ, 0 < ∏ i, (δ i : ℝ) ^ c i :=
    fun c ↦ Finset.prod_pos fun i _ ↦ pow_pos (hδR i) _
  have hF0 : (0 : ℝ) < F := by
    by_contra h0
    have : (F : ℝ) = 0 := le_antisymm (not_lt.mp h0) (Nat.cast_nonneg F)
    rw [this, zero_mul] at h
    exact (mul_pos (hP c) (pow_pos hε t)).not_ge h
  have hlogP : ∀ c : Fin m → ℕ,
      Real.log (∏ i, (δ i : ℝ) ^ c i) = ∑ i, (c i : ℝ) * Real.log (δ i) := by
    intro c
    rw [Real.log_prod fun i _ ↦ (pow_pos (hδR i) _).ne']
    simp only [Real.log_pow]
  have hlog := Real.log_le_log (mul_pos (hP c) (pow_pos hε t)) h
  rw [Real.log_mul (hP c).ne' (pow_pos hε t).ne', Real.log_mul hF0.ne' (hP c').ne', hlogP,
    hlogP, Real.log_pow] at hlog
  set L : ℕ → ℝ := fun j ↦ if h : j < m then Real.log (δ ⟨j, h⟩) else 0
  have hLi : ∀ i : Fin m, L i = Real.log (δ i) := fun i ↦ by simp [L, i.2]
  refine sum_range_eq_zero_of_sum_mul_le (L := L) (C := Real.log F - t * Real.log ε) hnn htot
    ?_ ?_ ?_ hk
  · intro j hj
    have hj' : j < m := by omega
    simp only [L, hj, hj', ↓reduceDIte]
    exact Real.log_le_log (hδR _) (by exact_mod_cast hanti (Fin.mk_le_mk.mpr (Nat.le_succ j)))
  · rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (a j : ℝ) * L j)]
    simp only [hLi, ha]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib]
    linarith
  · intro j hj
    have hj' : j < m := by omega
    have hr := hratio ⟨j, hj'⟩ ⟨j + 1, hj⟩ rfl
    simp only [L, hj, hj', ↓reduceDIte]
    rw [← Real.log_div (hδR _).ne' (hδR _).ne']
    have hFm : (F : ℝ) < ε ^ t * (δ ⟨j, hj'⟩ / δ ⟨j + 1, hj⟩) :=
      lt_of_le_of_lt (by exact_mod_cast hF) hr
    have := Real.log_lt_log hF0 hFm
    rw [Real.log_mul (pow_pos hε t).ne' (div_pos (hδR _) (hδR _)).ne', Real.log_pow] at this
    linarith

section Count

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] (b : σ → ι)

omit [Fintype ι] in
/-- The variables of block `i` outside `T`, and those in `T`, make up the block. -/
theorem ncard_notMem_add_card_filter (T : Finset σ) (i : ι) :
    {s | s ∉ T ∧ b s = i}.ncard + #(T.filter (b · = i)) = #(univ.filter (b · = i)) := by
  classical
  have h1 : {s | s ∉ T ∧ b s = i} = ((univ.filter (b · = i)).filter (· ∉ T) : Set σ) := by
    ext s
    simp [and_comm]
  have h2 : T.filter (b · = i) = (univ.filter (b · = i)).filter (· ∈ T) := by
    ext s
    simp [and_comm]
  rw [h1, Set.ncard_coe_finset, h2, add_comm]
  exact Finset.card_filter_add_card_filter_not _

omit [Fintype σ] in
/-- **The Bézout sum in the type of a basis.** For `T` meeting every block and `β` its type, every
`f` with `β + ∑_j ε_{f j} = n` takes the value `i` exactly `c_i = |block i \ T|` times, so the
Bézout sum is `#F · ∏_i δ_i^{c_i}`. -/
theorem sum_prod_eq_card_mul_prod_pow [Finite σ] {T : Finset σ} (hTb : ∀ i, ∃ s ∈ T, b s = i)
    {t : ℕ} (δ : ι → ℕ) :
    ∑ f : Fin t → ι with coneType b T + ∑ j, Finsupp.single (f j) 1 = bottomType b,
        ∏ j, (δ (f j) : ℝ) =
      #(univ.filter fun f : Fin t → ι ↦
          coneType b T + ∑ j, Finsupp.single (f j) 1 = bottomType b) *
        ∏ i, (δ i : ℝ) ^ {s | s ∉ T ∧ b s = i}.ncard := by
  classical
  have := Fintype.ofFinite σ
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  have hf := (Finset.mem_filter.mp hf).2
  rw [← Finset.prod_fiberwise' Finset.univ f (fun i ↦ (δ i : ℝ))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_const]
  congr 1
  have hi := congrArg (· i) hf
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.single_apply] at hi
  rw [Finset.sum_boole] at hi
  have hcount := ncard_notMem_add_card_filter b T i
  obtain ⟨s, hs, hsi⟩ := hTb i
  have hpos : 0 < #(T.filter (b · = i)) := Finset.card_pos.mpr ⟨s, by simp [hs, hsi]⟩
  have hct : coneType b T i = #(T.filter (b · = i)) - 1 := by
    simp [coneType]
  have hbt : bottomType b i = #(univ.filter (b · = i)) - 1 := by
    rw [bottomType_eq_coneType]
    simp [coneType]
  have hcnt : #(univ.filter fun j ↦ f j = i) = #(univ.filter fun j ↦ i = f j) := by
    congr 1
    ext j
    simp [eq_comm]
  rw [hct, hbt] at hi
  simp only [Nat.cast_id] at hi
  rw [hcnt]
  omega

end Count

section Product

variable {σ K : Type*} [Field K] [Finite σ] {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime]

/-- **The degree part of Rémond's estimate.** Under the hypotheses of
`MvPolynomial.prod_pow_mul_pow_mul_multidegree_le` with generators of multidegree `δ`, the type
`β` of the adapted transcendence basis has `ε^t d_β(𝔭) ≤ #{f : Fin t → ι | β + ∑_j ε_{f j} = n}`,
the multinomial coefficient `t! / ∏_i c_i!`. -/
theorem mul_multidegree_le_card {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    [CharZero K] {b : σ → ι}
    (hb : Function.Surjective b) {δ : ι → ℕ}
    {R : Set (MvPolynomial σ K)} (hR : ∀ r ∈ R, IsWeightedHomogeneous (multiWeight b) r δ)
    (h𝔭R : 𝔭 ∈ (Ideal.span R).minimalPrimes) (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b))
    (hne : hilbertPoly b 𝔭 ≠ 0) {t : ℕ} (ht : 𝔭.height = t) (hδ : ∀ i, 0 < δ i) {ε : ℝ}
    (hε : 0 < ε) {R' : Set (MvPolynomial σ K)} (hRR' : Ideal.span R ≤ Ideal.span R')
    (hI : ∀ P ∈ R', ∀ κ : σ →₀ ℕ, Finsupp.weight (fun s ↦ ((δ (b s) : ℝ))⁻¹) κ ≤ ε →
      hasseDeriv κ P ∈ 𝔭) :
    ∃ T : Finset σ,
      IsTranscendenceBasis K (fun t : (T : Set σ) ↦ Ideal.Quotient.mk 𝔭 (X (t : σ))) ∧
      (∀ i, ∃ s ∈ T, b s = i) ∧ 1 ≤ multidegree b 𝔭 (coneType b T) ∧
      ε ^ t * multidegree b 𝔭 (coneType b T) ≤
        #(univ.filter fun f : Fin t → ι ↦
          coneType b T + ∑ j, Finsupp.single (f j) 1 = bottomType b) := by
  have := Fintype.ofFinite σ
  obtain ⟨T, hB, -, hTb, hcard, h⟩ :=
    prod_pow_mul_pow_mul_multidegree_le hb hR h𝔭R h𝔭 hne ht hδ hε hRR' hI
  obtain ⟨-, hpos⟩ := totalDegree_hilbertPoly_eq_and_one_le_multidegree hb h𝔭 hB hTb
  refine ⟨T, hB, hTb, hpos, ?_⟩
  have hβ : (bottomType b).degree - t ≤ (coneType b T).degree := by
    have h1 := degree_coneType_add_card b hTb
    have h2 := degree_coneType_add_card b (V := univ) fun i ↦
      (hb i).imp fun s hs ↦ ⟨mem_univ s, hs⟩
    rw [bottomType_eq_coneType]
    rw [Nat.card_eq_fintype_card] at hcard
    rw [Finset.card_univ] at h2
    omega
  have h' := h _ hβ
  rw [sum_prod_eq_card_mul_prod_pow b hTb δ] at h'
  have hP : 0 < ∏ i, (δ i : ℝ) ^ {s | s ∉ T ∧ b s = i}.ncard :=
    Finset.prod_pos fun i _ ↦ pow_pos (Nat.cast_pos.mpr (hδ i)) _
  rw [mul_assoc, mul_comm] at h'
  exact le_of_mul_le_mul_right h' hP

/-- **The cuts of two adapted bases.** Let `T` be a transcendence basis of `K[X]/𝔭` made of
variables, adapted to the last blocks. There is a transcendence basis `T'` made of variables,
adapted to the first blocks and meeting every block, with `|T'| = |T| = r(σ)`, such that the cut
`P_k = {s | b s < k}` has rank `|T' ∩ P_k|` and its complement has rank `|T \ P_k|` in the
algebraic matroid of the variables. -/
theorem exists_isTranscendenceBasis_cuts {m : ℕ} {b : σ → Fin m}
    (hb : Function.Surjective b) (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b))
    (hne : hilbertPoly b 𝔭 ≠ 0) {T : Finset σ}
    (hB : IsTranscendenceBasis K (fun t : (T : Set σ) ↦ Ideal.Quotient.mk 𝔭 (X (t : σ))))
    (hadapt : ∀ s ∉ T, IsAlgebraic (Algebra.adjoin K
      ((fun t ↦ Ideal.Quotient.mk 𝔭 (X t)) '' {t | t ∈ T ∧ b s ≤ b t}))
        (Ideal.Quotient.mk 𝔭 (X s))) :
    ∃ T' : Finset σ,
      IsTranscendenceBasis K (fun t : (T' : Set σ) ↦ Ideal.Quotient.mk 𝔭 (X (t : σ))) ∧
      (∀ i, ∃ s ∈ T', b s = i) ∧ #T' = #T ∧ (varMatroid 𝔭).eRk Set.univ = #T ∧
      (∀ k : ℕ, (varMatroid 𝔭).eRk {s | (b s : ℕ) < k} = #(T'.filter fun s ↦ (b s : ℕ) < k)) ∧
      ∀ k : ℕ, (varMatroid 𝔭).eRk {s | k ≤ (b s : ℕ)} = #(T.filter fun s ↦ k ≤ (b s : ℕ)) := by
  classical
  have := Fintype.ofFinite σ
  set x : σ → MvPolynomial σ K ⧸ 𝔭 := fun s ↦ Ideal.Quotient.mk 𝔭 (X s)
  set N := varMatroid 𝔭
  -- The basis adapted to the first blocks.
  obtain ⟨T', hB', hadapt', hTb'⟩ :=
    exists_isTranscendenceBasis_adapted (fun s ↦ OrderDual.toDual (b s)) hb 𝔭 h𝔭 hne
  -- Ranks of the cuts.
  have hrank : ∀ (S : Finset σ), IsTranscendenceBasis K (fun t : (S : Set σ) ↦ x t) →
      (∀ s, IsAlgebraic (Algebra.adjoin K (x '' S)) (x s)) → N.eRk Set.univ = #S := by
    intro S hS hSa
    rw [eRk_varMatroid_eq (Set.subset_univ _) hS.1 fun s _ ↦ hSa s, Set.ncard_coe_finset]
  have hrT : N.eRk Set.univ = #T := hrank T hB fun s ↦ by
    by_cases hs : s ∈ T
    · exact isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩ :
        Algebra.adjoin K (x '' (T : Set σ)))
    · exact (hadapt s hs).tower_top_of_subalgebra_le
        (Algebra.adjoin_mono (Set.image_mono (s := {t | t ∈ T ∧ b s ≤ b t}) fun t ht ↦ ht.1))
  have hrT' : N.eRk Set.univ = #T' := hrank T' hB' fun s ↦ by
    by_cases hs : s ∈ T'
    · exact isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩ :
        Algebra.adjoin K (x '' (T' : Set σ)))
    · exact (hadapt' s hs).tower_top_of_subalgebra_le
        (Algebra.adjoin_mono (Set.image_mono (s := {t | t ∈ T' ∧ OrderDual.toDual (b s) ≤ OrderDual.toDual (b t)}) fun t ht ↦ ht.1))
  have hTT' : #T' = #T := by
    have := hrT'.symm.trans hrT
    exact_mod_cast this
  have hP : ∀ k : ℕ, N.eRk {s | (b s : ℕ) < k} = #(T'.filter fun s ↦ (b s : ℕ) < k) := by
    intro k
    rw [← Set.ncard_coe_finset]
    refine eRk_varMatroid_eq (fun s hs ↦ (mem_filter.mp hs).2)
      (AlgebraicIndepOn.mono hB'.1 fun s hs ↦ (mem_filter.mp hs).1) fun s hs ↦ ?_
    by_cases hsT : s ∈ T'
    · exact isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨s, mem_filter.mpr ⟨hsT, hs⟩,
        rfl⟩⟩ : Algebra.adjoin K (x '' (T'.filter fun s ↦ (b s : ℕ) < k : Set σ)))
    · refine (hadapt' s hsT).tower_top_of_subalgebra_le
        (Algebra.adjoin_mono (Set.image_mono (s := {t | t ∈ T' ∧ OrderDual.toDual (b s) ≤ OrderDual.toDual (b t)}) fun u hu ↦ mem_filter.mpr ⟨hu.1, ?_⟩))
      have : b u ≤ b s := OrderDual.toDual_le_toDual.mp hu.2
      exact lt_of_le_of_lt (Fin.le_iff_val_le_val.mp this) hs
  have hQ : ∀ k : ℕ, N.eRk {s | k ≤ (b s : ℕ)} = #(T.filter fun s ↦ k ≤ (b s : ℕ)) := by
    intro k
    rw [← Set.ncard_coe_finset]
    refine eRk_varMatroid_eq (fun s hs ↦ (mem_filter.mp hs).2)
      (AlgebraicIndepOn.mono hB.1 fun s hs ↦ (mem_filter.mp hs).1) fun s hs ↦ ?_
    by_cases hsT : s ∈ T
    · exact isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨s, mem_filter.mpr ⟨hsT, hs⟩,
        rfl⟩⟩ : Algebra.adjoin K (x '' (T.filter fun s ↦ k ≤ (b s : ℕ) : Set σ)))
    · refine (hadapt s hsT).tower_top_of_subalgebra_le
        (Algebra.adjoin_mono (Set.image_mono (s := {t | t ∈ T ∧ b s ≤ b t}) fun u hu ↦ mem_filter.mpr ⟨hu.1, ?_⟩))
      exact le_trans (Set.mem_ofPred_eq.mp hs) (Fin.le_iff_val_le_val.mp hu.2)
  exact ⟨T', hB', hTb', hTT', hrT, hP, hQ⟩

/-- **The product theorem from an adapted basis** (Rémond 2001, Prop. 2.1 and Thm. 1.1, geometric
part). Let `T` be a transcendence basis of `K[X]/𝔭` made of variables, adapted to the last blocks
(each `x_s`, `s ∉ T`, algebraic over the `x_t`, `t ∈ T`, with `b t ≥ b s`), meeting every block,
with `t + |T| = |σ|`, for which the degree inequality
`ε^t ∏_i δ_i^{c_i} d_β(𝔭) ≤ ∑_{f : β + ∑ ε_{f j} = n} ∏ δ_{f j}` holds (`c_i = |block i \ T|`).
If `δ` is decreasing and `δ_i / δ_{i+1} > (m/ε)^t`, then `V(𝔭)` is a component of the product of
its projections, `T` meets every block in a basis of it, and the type `β = coneType b T` of `T`
satisfies `ε^t d_β(𝔭) ≤ #{f : Fin t → Fin m | β + ∑_j ε_{f j} = n} ≤ m^t`. -/
theorem productTheorem_of_basis [CharZero K] {m : ℕ} {b : σ → Fin m}
    (hb : Function.Surjective b) (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b))
    (hne : hilbertPoly b 𝔭 ≠ 0) {t : ℕ} {δ : Fin m → ℕ} (hδ : ∀ i, 0 < δ i) {ε : ℝ}
    (hε : 0 < ε) (hanti : Antitone δ)
    (hratio : ∀ i j : Fin m, (i : ℕ) + 1 = j → (m : ℝ) ^ t < ε ^ t * (δ i / δ j))
    {T : Finset σ}
    (hB : IsTranscendenceBasis K (fun t : (T : Set σ) ↦ Ideal.Quotient.mk 𝔭 (X (t : σ))))
    (hadapt : ∀ s ∉ T, IsAlgebraic (Algebra.adjoin K
      ((fun t ↦ Ideal.Quotient.mk 𝔭 (X t)) '' {t | t ∈ T ∧ b s ≤ b t}))
        (Ideal.Quotient.mk 𝔭 (X s)))
    (hTb : ∀ i, ∃ s ∈ T, b s = i) (hcard : t + #T = Nat.card σ)
    (hineq : ∀ β : Fin m →₀ ℕ, (bottomType b).degree - t ≤ β.degree →
      (∏ i, (δ i : ℝ) ^ {s | s ∉ T ∧ b s = i}.ncard) * ε ^ t * multidegree b 𝔭 β ≤
        ∑ f : Fin t → Fin m with β + ∑ j, Finsupp.single (f j) 1 = bottomType b,
          ∏ j, (δ (f j) : ℝ)) :
    𝔭 ∈ (Ideal.span {f | f ∈ 𝔭 ∧ ∃ i, f ∈ supported K {s | b s = i}}).minimalPrimes ∧
      (∀ i, (coneType b T i : ℕ∞) + 1 = (varMatroid 𝔭).eRk {s | b s = i}) ∧
      1 ≤ multidegree b 𝔭 (coneType b T) ∧
      ε ^ t * multidegree b 𝔭 (coneType b T) ≤
        #(univ.filter fun f : Fin t → Fin m ↦
          coneType b T + ∑ j, Finsupp.single (f j) 1 = bottomType b) ∧
      #(univ.filter fun f : Fin t → Fin m ↦
        coneType b T + ∑ j, Finsupp.single (f j) 1 = bottomType b) ≤ m ^ t := by
  classical
  have := Fintype.ofFinite σ
  set N := varMatroid 𝔭
  obtain ⟨T', hB', hTb', hTT', hrT, hP, hQ⟩ := exists_isTranscendenceBasis_cuts hb h𝔭 hne hB hadapt
  have hsplit : ∀ (S : Finset σ) (k : ℕ),
      #(S.filter fun s ↦ k ≤ (b s : ℕ)) + #(S.filter fun s ↦ (b s : ℕ) < k) = #S := by
    intro S k
    rw [add_comm]
    have := Finset.card_filter_add_card_filter_not (s := S) (fun s ↦ (b s : ℕ) < k)
    simpa only [not_lt] using this
  -- `E_k ≥ 0`: the cut ranks are subadditive.
  have hsub : ∀ k : ℕ, #(T.filter fun s ↦ (b s : ℕ) < k) ≤
      #(T'.filter fun s ↦ (b s : ℕ) < k) := by
    intro k
    have h := N.eRk_union_le_eRk_add_eRk {s | (b s : ℕ) < k} {s | k ≤ (b s : ℕ)}
    have hU' : {s | (b s : ℕ) < k} ∪ {s | k ≤ (b s : ℕ)} = Set.univ := by
      ext s
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      omega
    rw [hU', hrT, hP, hQ] at h
    have h' : #T ≤ #(T'.filter fun s ↦ (b s : ℕ) < k) + #(T.filter fun s ↦ k ≤ (b s : ℕ)) := by
      exact_mod_cast h
    have := hsplit T k
    omega
  -- The partial sums.
  set a : ℕ → ℤ := fun j ↦ (#(T'.filter fun s ↦ (b s : ℕ) = j) : ℤ) -
    #(T.filter fun s ↦ (b s : ℕ) = j)
  have hfib : ∀ (S : Finset σ) (k : ℕ),
      ∑ j ∈ range k, #(S.filter fun s ↦ (b s : ℕ) = j) = #(S.filter fun s ↦ (b s : ℕ) < k) := by
    intro S k
    rw [Finset.card_eq_sum_card_fiberwise (f := fun s ↦ (b s : ℕ)) (t := range k)
      fun s hs ↦ mem_range.mpr (mem_filter.mp hs).2]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    congr 1
    ext s
    simp only [mem_filter]
    constructor
    · intro h
      exact ⟨⟨h.1, h.2 ▸ mem_range.mp hj⟩, h.2⟩
    · intro h
      exact ⟨h.1.1, h.2⟩
  have hG : ∀ k, ∑ j ∈ range k, a j =
      (#(T'.filter fun s ↦ (b s : ℕ) < k) : ℤ) - #(T.filter fun s ↦ (b s : ℕ) < k) := by
    intro k
    simp only [a, Finset.sum_sub_distrib]
    rw [← Nat.cast_sum, ← Nat.cast_sum, hfib, hfib]
  have hall : ∀ (S : Finset σ), S.filter (fun s ↦ (b s : ℕ) < m) = S := fun S ↦
    Finset.filter_true_of_mem fun s _ ↦ (b s).2
  -- The degree inequality between the two bases forces every `E_k = 0`.
  have hEk : ∀ k ≤ m, ∑ j ∈ range k, a j = 0 := by
    intro k hk
    have hβ' : (bottomType b).degree - t ≤ (coneType b T').degree := by
      have h1 := degree_coneType_add_card b hTb'
      have h2 := degree_coneType_add_card b (V := univ) fun i ↦
        (hb i).imp fun s hs ↦ ⟨mem_univ s, hs⟩
      rw [bottomType_eq_coneType]
      rw [Nat.card_eq_fintype_card] at hcard
      rw [Finset.card_univ] at h2
      omega
    have h' := hineq _ hβ'
    rw [sum_prod_eq_card_mul_prod_pow b hTb' δ] at h'
    obtain ⟨-, hpos⟩ := totalDegree_hilbertPoly_eq_and_one_le_multidegree hb h𝔭 hB' hTb'
    have hpos' : (1 : ℝ) ≤ multidegree b 𝔭 (coneType b T') := by exact_mod_cast hpos
    have hδR : 0 ≤ (∏ i, (δ i : ℝ) ^ {s | s ∉ T ∧ b s = i}.ncard) * ε ^ t :=
      mul_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg (Nat.cast_nonneg _) _)
        (pow_nonneg hε.le t)
    refine sum_range_eq_zero_of_prod_pow_le hδ hanti hε ?_ hratio
      ((le_mul_of_one_le_right hδR hpos').trans h') (fun i ↦ ?_)
      (fun k _ ↦ ?_) ?_ hk
    · refine (Finset.card_filter_le _ _).trans ?_
      simp
    · have h1 := ncard_notMem_add_card_filter b T i
      have h2 := ncard_notMem_add_card_filter b T' i
      have hc : ∀ S : Finset σ,
          S.filter (fun s ↦ (b s : ℕ) = (i : ℕ)) = S.filter (b · = i) :=
        fun S ↦ Finset.filter_congr fun s _ ↦ Fin.val_inj
      simp only [a, hc]
      omega
    · rw [hG]
      have := hsub k
      omega
    · rw [hG, hall, hall, hTT', sub_self]
  -- The cuts are tight, so `𝔭` is minimal over its block traces.
  have hblocks : ∑ i, N.eRk {s | b s = i} ≤ N.eRk Set.univ := by
    refine sum_eRk_le_of_forall_cut b N ?_ fun k ↦ ?_
    · rw [hrT]
      exact ENat.natCast_ne_top _
    · rw [hP, hQ, hrT]
      by_cases hk : k ≤ m
      · have h := hEk k hk
        rw [hG] at h
        have := hsplit T k
        have h' : #(T'.filter fun s ↦ (b s : ℕ) < k) = #(T.filter fun s ↦ (b s : ℕ) < k) := by
          omega
        rw [h']
        have h2 := hsplit T k
        exact_mod_cast (show #(T.filter fun s ↦ (b s : ℕ) < k) +
          #(T.filter fun s ↦ k ≤ (b s : ℕ)) ≤ #T by omega)
      · have hempty : T.filter (fun s ↦ k ≤ (b s : ℕ)) = ∅ :=
          Finset.filter_false_of_mem fun s _ ↦ by have := (b s).2; omega
        have hT'k : T'.filter (fun s ↦ (b s : ℕ) < k) = T' :=
          Finset.filter_true_of_mem fun s _ ↦ by have := (b s).2; omega
        rw [hempty, hT'k, Finset.card_empty, Nat.cast_zero, add_zero, hTT']
  -- Hence `T` meets each block in a basis of it, and `coneType b T` is the type of the factors.
  have hle : ∀ i, (#(T.filter (b · = i)) : ℕ∞) ≤ N.eRk {s | b s = i} := fun i ↦ by
    have hind : N.Indep (T.filter (b · = i) : Set σ) :=
      varMatroid_indep_iff.mpr (AlgebraicIndepOn.mono hB.1 fun s hs ↦ (mem_filter.mp hs).1)
    rw [← Set.encard_coe_eq_coe_finsetCard]
    exact hind.encard_le_eRk_of_subset fun s hs ↦ (mem_filter.mp hs).2
  have hfinR : ∀ i, N.eRk {s | b s = i} = ((N.eRk {s | b s = i}).toNat : ℕ∞) := fun i ↦
    (ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top #T)
      ((N.eRk_mono (Set.subset_univ _)).trans hrT.le))).symm
  have hsumT : ∑ i, #(T.filter (b · = i)) = #T :=
    (Finset.card_eq_sum_card_fiberwise fun s _ ↦ mem_univ (b s)).symm
  have hblk : ∀ i, (#(T.filter (b · = i)) : ℕ∞) = N.eRk {s | b s = i} := by
    have hle' : ∀ i ∈ (univ : Finset (Fin m)),
        #(T.filter (b · = i)) ≤ (N.eRk {s | b s = i}).toNat := fun i _ ↦ by
      have := hle i
      rw [hfinR i] at this
      exact_mod_cast this
    have hge : ∑ i, (N.eRk {s | b s = i}).toNat ≤ ∑ i, #(T.filter (b · = i)) := by
      have := hblocks
      rw [hrT, ← hsumT] at this
      rw [Finset.sum_congr rfl fun i _ ↦ hfinR i] at this
      exact_mod_cast this
    have heq := (Finset.sum_eq_sum_iff_of_le hle').mp (le_antisymm (Finset.sum_le_sum hle') hge)
    intro i
    rw [hfinR i, heq i (mem_univ i)]
  have hβT : (bottomType b).degree - t ≤ (coneType b T).degree := by
    have h1 := degree_coneType_add_card b hTb
    have h2 := degree_coneType_add_card b (V := univ) fun i ↦
      (hb i).imp fun s hs ↦ ⟨mem_univ s, hs⟩
    rw [bottomType_eq_coneType]
    rw [Nat.card_eq_fintype_card] at hcard
    rw [Finset.card_univ] at h2
    omega
  obtain ⟨-, hpos⟩ := totalDegree_hilbertPoly_eq_and_one_le_multidegree hb h𝔭 hB hTb
  refine ⟨mem_minimalPrimes_span_of_sum_eRk_le b 𝔭 hblocks, fun i ↦ ?_, hpos, ?_, ?_⟩
  · rw [← hblk i]
    obtain ⟨s, hs, hsi⟩ := hTb i
    have hc : 0 < #(T.filter (b · = i)) := Finset.card_pos.mpr ⟨s, mem_filter.mpr ⟨hs, hsi⟩⟩
    have : coneType b T i = #(T.filter (b · = i)) - 1 := by
      simp [coneType]
    rw [this]
    exact_mod_cast Nat.sub_add_cancel hc
  · have h' := hineq _ hβT
    rw [sum_prod_eq_card_mul_prod_pow b hTb δ] at h'
    have hP0 : 0 < ∏ i, (δ i : ℝ) ^ {s | s ∉ T ∧ b s = i}.ncard :=
      Finset.prod_pos fun i _ ↦ pow_pos (Nat.cast_pos.mpr (hδ i)) _
    rw [mul_assoc, mul_comm] at h'
    exact le_of_mul_le_mul_right h' hP0
  · refine (Finset.card_filter_le _ _).trans ?_
    simp

/-- **Rémond's product theorem, geometric part** (Rémond 2001, Prop. 2.1 and Thm. 1.1). Let `𝔭` be
a multihomogeneous prime of `K[X]`, `K` of characteristic `0`, with the variables in blocks
`b : σ → Fin m`, minimal over an ideal generated by polynomials `R` of multidegree `δ`, and suppose
that ideal lies in the one generated by a set `R'` (for instance `R' = R`) every element of which
has `∂_κ P ∈ 𝔭` whenever `∑_s κ_s / δ_{b s} ≤ ε`. If `δ` is decreasing and
`δ_i / δ_{i+1} > (m/ε)^t`, `t = ht 𝔭`, then:
* `𝔭` is a minimal prime of the ideal generated by its traces on the blocks: `V(𝔭)` is a
  component of the product `Z_1 × ⋯ × Z_m` of its projections;
* with `β_i = dim Z_i`, i.e. `β_i + 1` the transcendence degree of the variables of block `i`
  modulo `𝔭`, the degree `d_β(𝔭)` is a positive integer with
  `ε^t d_β(𝔭) ≤ #{f : Fin t → Fin m | β + ∑_j ε_{f j} = n} ≤ m^t`. The count is the multinomial
  coefficient `t! / ∏_i (codim Z_i)!`, so this is Rémond's `d(Z) ≤ ρ(ε, Z) ≤ (m/ε)^{codim Z}`. -/
theorem productTheorem [CharZero K] {m : ℕ} {b : σ → Fin m}
    (hb : Function.Surjective b) {δ : Fin m → ℕ}
    {R : Set (MvPolynomial σ K)} (hR : ∀ r ∈ R, IsWeightedHomogeneous (multiWeight b) r δ)
    (h𝔭R : 𝔭 ∈ (Ideal.span R).minimalPrimes) (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b))
    (hne : hilbertPoly b 𝔭 ≠ 0) {t : ℕ} (ht : 𝔭.height = t) (hδ : ∀ i, 0 < δ i) {ε : ℝ}
    (hε : 0 < ε) {R' : Set (MvPolynomial σ K)} (hRR' : Ideal.span R ≤ Ideal.span R')
    (hI : ∀ P ∈ R', ∀ κ : σ →₀ ℕ, Finsupp.weight (fun s ↦ ((δ (b s) : ℝ))⁻¹) κ ≤ ε →
      hasseDeriv κ P ∈ 𝔭)
    (hanti : Antitone δ)
    (hratio : ∀ i j : Fin m, (i : ℕ) + 1 = j → (m : ℝ) ^ t < ε ^ t * (δ i / δ j)) :
    𝔭 ∈ (Ideal.span {f | f ∈ 𝔭 ∧ ∃ i, f ∈ supported K {s | b s = i}}).minimalPrimes ∧
      ∃ β : Fin m →₀ ℕ, (∀ i, (β i : ℕ∞) + 1 = (varMatroid 𝔭).eRk {s | b s = i}) ∧
        1 ≤ multidegree b 𝔭 β ∧
        ε ^ t * multidegree b 𝔭 β ≤
          #(univ.filter fun f : Fin t → Fin m ↦
            β + ∑ j, Finsupp.single (f j) 1 = bottomType b) ∧
        #(univ.filter fun f : Fin t → Fin m ↦
          β + ∑ j, Finsupp.single (f j) 1 = bottomType b) ≤ m ^ t := by
  obtain ⟨T, hB, hadapt, hTb, hcard, hineq⟩ :=
    prod_pow_mul_pow_mul_multidegree_le hb hR h𝔭R h𝔭 hne ht hδ hε hRR' hI
  obtain ⟨hmin, hrk, hpos, hle, hcount⟩ :=
    productTheorem_of_basis hb h𝔭 hne hδ hε hanti hratio hB hadapt hTb hcard hineq
  exact ⟨hmin, coneType b T, hrk, hpos, hle, hcount⟩

/-- **Rémond's product theorem, the product structure** (Rémond 2001, Thm. 1.1): under the
hypotheses of `MvPolynomial.productTheorem`, `V(𝔭)` is a component of the product of its
projections. -/
theorem mem_minimalPrimes_span_of_productTheorem [CharZero K] {m : ℕ} {b : σ → Fin m}
    (hb : Function.Surjective b) {δ : Fin m → ℕ}
    {R : Set (MvPolynomial σ K)} (hR : ∀ r ∈ R, IsWeightedHomogeneous (multiWeight b) r δ)
    (h𝔭R : 𝔭 ∈ (Ideal.span R).minimalPrimes) (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b))
    (hne : hilbertPoly b 𝔭 ≠ 0) {t : ℕ} (ht : 𝔭.height = t) (hδ : ∀ i, 0 < δ i) {ε : ℝ}
    (hε : 0 < ε)
    (hI : ∀ P ∈ R, ∀ κ : σ →₀ ℕ, Finsupp.weight (fun s ↦ ((δ (b s) : ℝ))⁻¹) κ ≤ ε →
      hasseDeriv κ P ∈ 𝔭)
    (hanti : Antitone δ)
    (hratio : ∀ i j : Fin m, (i : ℕ) + 1 = j → (m : ℝ) ^ t < ε ^ t * (δ i / δ j)) :
    𝔭 ∈ (Ideal.span {f | f ∈ 𝔭 ∧ ∃ i, f ∈ supported K {s | b s = i}}).minimalPrimes :=
  (productTheorem hb hR h𝔭R h𝔭 hne ht hδ hε le_rfl hI hanti hratio).1

end Product

end MvPolynomial

end
end IntervalSource67

-- Upstream file QuantitativeSubspace/ProductTheoremHeight.lean
section IntervalSource68
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






-- Used only inside proofs.



/-!
# The product theorem, height part (Rémond 2001, Thm 1.1)

Under the hypotheses of `MvPolynomial.productTheorem`, with the ideal generated by a finite family
`R` of polynomials of multidegree `δ`, let `H` be a multiprojective height theory
(`MvPolynomial.MultiprojectiveHeight`) and suppose the polynomial heights of the natural
combinations of `R` are bounded by a monotone function of the size of the coefficients:
`h_m(∑_r a_r r) ≤ B(∑_r a_r)`. Then `V(𝔭)` is a component of the product `Z_1 × ⋯ × Z_m` of its
projections, of type `β = (dim Z_i)_i`, and for every `k` with `Z_k ≠ ℙ^{n_k}`,
`ε^t δ_k h_{β + ε_k}(𝔭) ≤ ∑_l h(ℙ^{n_l}) δ_l #F_l + S · #G_k`, where
`S = ∑_{j < t} max(B(|δ|^j), 0)`,
`F_l = {f : Fin t → Fin m | β + ε_k + ∑_j ε_{f j} = n + ε_l}` and
`G_k = {g : Fin (t - 1) → Fin m | β + ε_k + ∑_j ε_{g j} = n}`
(`MvPolynomial.productTheorem_height`).

This is the height part of G. Rémond, *Sur le théorème du produit*, J. Théor. Nombres Bordeaux
**13** (2001), Thm 1.1, for `h(𝔭)` in place of Rémond's `N⁻¹ ∏_{j ≠ k} d(Z_j) h(Z_k)`. The counts
are multinomial coefficients: `#F_l = c! / (α' + ε_l)!` and `#G_k = (c - 1)! / α'!` for
`α' = c - ε_k`, `c = n - β` the codimensions, and with Rémond's bound `B(s) ≤ h(R) + log s + |√n|`
(relative to `K`, see `QuantitativeSubspace.MultiprojectiveHeight`) the error term is his
`c!/α'! · h_0`. `MvPolynomial.productTheorem_height_coeff` takes
`B(s) = h(R) + [K : ℚ] (log s + log (∑_{μ ∈ M} 1/C(δ, μ))^{1/2})`, with `h(R)` the height of the
coefficients of `R` (`MvPolynomial.bombieriLogHeight_sum_nsmul_le`); Rémond's Lemma 5.2 bounds the
last term by `|√n|` (`MvPolynomial.log_sqrt_sum_inv_blockMultinomial_le`).

The proof combines the arithmetic excess Bézout inequality
(`MvPolynomial.exists_localLength_mul_height_le`) with the multiplicity estimate
`ε^t ∏_i δ_i^{c_i} ≤ ℓ(K[X]_𝔭/(P)_𝔭)` (`MvPolynomial.prod_mul_pow_le_localLength`), for the
same adapted transcendence basis `T` that gives the product structure
(`MvPolynomial.productTheorem_of_basis`). In the type `β + ε_k`, each term of the Bézout sums is
`∏_i δ_i^{c_i}` times `δ_l / δ_k` or `1 / δ_k`.

This is part of Layer Q1.3 of the `QuantitativeSubspace` roadmap.
-/



open Finset

namespace MvPolynomial

section Count

variable {ι : Type*} [Fintype ι]

/-- `∏_j δ_{f j} = ∏_i δ_i^{x_i}` for `x = ∑_j ε_{f j}`. -/
theorem prod_comp_eq_prod_pow_sum {t : ℕ} (f : Fin t → ι) (δ : ι → ℝ) :
    ∏ j, δ (f j) = ∏ i, δ i ^ ((∑ j, Finsupp.single (f j) 1 : ι →₀ ℕ) i) := by
  classical
  rw [← Finset.prod_fiberwise' Finset.univ f δ]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_const]
  congr 1
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply, Finset.sum_boole,
    Nat.cast_id]

theorem prod_pow_add (δ : ι → ℝ) (x y : ι →₀ ℕ) :
    ∏ i, δ i ^ ((x + y) i) = (∏ i, δ i ^ x i) * ∏ i, δ i ^ y i := by
  simp [pow_add, prod_mul_distrib]

theorem prod_pow_single (δ : ι → ℝ) (k : ι) :
    ∏ i, δ i ^ ((Finsupp.single k 1 : ι →₀ ℕ) i) = δ k := by
  classical
  simp [Finsupp.single_apply, pow_ite]

end Count

section Height

variable {σ K : Type*} [Field K] [Fintype σ] {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime]

/-- **The multiplicity estimate against heights** (Rémond 2001, proof of Thm 1.1, height part).
Under the hypotheses of `MvPolynomial.prod_pow_mul_pow_mul_multidegree_le`, with `R` finite, there
is an adapted transcendence basis `T` with the degree inequality of that theorem and, for a
multiprojective height theory `H`, natural combinations `P_1, …, P_t` of `R` with
`∑ a_r ≤ |e|^j` and
`ε^t ∏_i δ_i^{c_i} h_β(𝔭) ≤ ∑_f ∏ e_{f j} h_{β + ∑ ε_{f j}}(ℙ)
  + (∑_j max(h_m(P_j), 0)) ∑_g ∏ e_{g j} d_{β + ∑ ε_{g j}}(ℙ)` for `|β| = |n| - t + 1`. -/
theorem prod_pow_mul_pow_mul_height_le [CharZero K] [Height.AdmissibleAbsValues K] {ι : Type*}
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] {b : σ → ι}
    (hb : Function.Surjective b) (H : MultiprojectiveHeight b)
    {e : ι → ℕ}
    {R : Finset (MvPolynomial σ K)} (hR : ∀ r ∈ R, IsWeightedHomogeneous (multiWeight b) r e)
    (h𝔭R : 𝔭 ∈ (Ideal.span (R : Set (MvPolynomial σ K))).minimalPrimes)
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b))
    (hne : hilbertPoly b 𝔭 ≠ 0) {t : ℕ} (ht : 𝔭.height = t)
    {δ : ι → ℕ} (hδ : ∀ i, 0 < δ i) {ε : ℝ} (hε : 0 < ε) {R' : Set (MvPolynomial σ K)}
    (hRR' : Ideal.span (R : Set (MvPolynomial σ K)) ≤ Ideal.span R')
    (hI : ∀ P ∈ R', ∀ κ : σ →₀ ℕ, Finsupp.weight (fun s ↦ ((δ (b s) : ℝ))⁻¹) κ ≤ ε →
      hasseDeriv κ P ∈ 𝔭) :
    ∃ T : Finset σ,
      IsTranscendenceBasis K (fun t : (T : Set σ) ↦ Ideal.Quotient.mk 𝔭 (X (t : σ))) ∧
      (∀ s ∉ T, IsAlgebraic (Algebra.adjoin K
        ((fun t ↦ Ideal.Quotient.mk 𝔭 (X t)) '' {t | t ∈ T ∧ b s ≤ b t}))
          (Ideal.Quotient.mk 𝔭 (X s))) ∧
      (∀ i, ∃ s ∈ T, b s = i) ∧ t + #T = Nat.card σ ∧
      (∀ β : ι →₀ ℕ, (bottomType b).degree - t ≤ β.degree →
        (∏ i, (δ i : ℝ) ^ {s | s ∉ T ∧ b s = i}.ncard) * ε ^ t * multidegree b 𝔭 β ≤
          ∑ f : Fin t → ι with β + ∑ j, Finsupp.single (f j) 1 = bottomType b,
            ∏ j, (e (f j) : ℝ)) ∧
      ∃ P : Fin t → MvPolynomial σ K,
        (∀ j : Fin t, ∃ a : MvPolynomial σ K → ℕ, ∑ r ∈ R, a r ≤ (∑ i, e i) ^ (j : ℕ) ∧
          P j = ∑ r ∈ R, a r • r) ∧
        ∀ β : ι →₀ ℕ, β.degree = (bottomType b).degree - t + 1 →
          (∏ i, (δ i : ℝ) ^ {s | s ∉ T ∧ b s = i}.ncard) * ε ^ t * H.height 𝔭 β ≤
            bezoutSum e t (H.height ⊥) β +
              (∑ j, max (bombieriLogHeight b (P j)) 0) *
                bezoutSum e (t - 1)
                  (fun γ ↦ (multidegree b (⊥ : Ideal (MvPolynomial σ K)) γ : ℝ)) β := by
  classical
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨T, hB, hadapt, hTb, hcard, v, hv, hrange, Q, hQ, hoff, hdiag⟩ :=
    exists_transversal_fin_of_hilbertPoly_ne_zero hb 𝔭 h𝔭 hne ht
  have hI' : Ideal.span (R : Set (MvPolynomial σ K)) ≤
      (weightIdeal (fun α ↦ ((δ (b (v α)) : ℝ))⁻¹) ε).comap (taylorAtPrime 𝔭 v) := by
    refine hRR'.trans (Ideal.span_le.mpr fun P hP ↦ ?_)
    refine (taylorAtPrime_mem_weightIdeal_iff 𝔭 hv
      (fun α ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) P).mpr fun γ hγ ↦ hI P hP _ ?_
    rwa [weight_mapDomain (w := fun α ↦ ((δ (b (v α)) : ℝ))⁻¹)
      (w' := fun s ↦ ((δ (b s) : ℝ))⁻¹) (AddMonoidHom.id ℝ) (f := v) (fun _ ↦ rfl)]
  refine ⟨T, hB, hadapt, hTb, hcard, fun β hβ ↦ ?_, ?_⟩
  · rw [← prod_comp_eq_prod_pow hv hrange δ]
    exact prod_mul_pow_mul_multidegree_le hb hR h𝔭R h𝔭 hne ht hQ hoff hdiag
      (fun α ↦ hδ _) hε hI' β hβ
  obtain ⟨P, hPa, ℓ, hℓ, -, hh⟩ := exists_localLength_mul_height_le hb H h𝔭 hne hR h𝔭R ht
  have hx : ∀ j, P j ∈ Ideal.span (R : Set (MvPolynomial σ K)) := by
    intro j
    obtain ⟨a, -, ha⟩ := hPa j
    rw [ha]
    exact Ideal.sum_mem _ fun r hr ↦ Submodule.smul_of_tower_mem _ _ (Ideal.subset_span hr)
  have hmult := prod_mul_pow_le_localLength hQ hoff hdiag (fun α ↦ hδ (b (v α))) hε hI' hx hℓ
  rw [prod_comp_eq_prod_pow hv hrange δ] at hmult
  refine ⟨P, hPa, fun β hβ ↦ (mul_le_mul_of_nonneg_right hmult ?_).trans (hh β hβ)⟩
  exact H.height_nonneg 𝔭 inferInstance h𝔭 hne β

omit [Fintype σ] in
/-- `|β| = |n| - t` for the type `β` of a set `T` of variables meeting every block, with
`t + |T| = |σ|`. -/
theorem degree_coneType_eq_sub [Finite σ] {m : ℕ} {b : σ → Fin m} (hb : Function.Surjective b)
    {T : Finset σ} (hTb : ∀ i, ∃ s ∈ T, b s = i) {t : ℕ} (hcard : t + #T = Nat.card σ) :
    (coneType b T).degree = (bottomType b).degree - t ∧ t ≤ (bottomType b).degree := by
  have hd1 : (coneType b T).degree + Fintype.card (Fin m) = #T := degree_coneType_add_card b hTb
  have hd2 := degree_bottomType_add_card hb (σ := σ)
  omega

/-- **The Bézout sums of `ℙ` in the type of a basis** (Rémond 2001, proof of Thm 1.1). Let `T` be
a set of variables meeting every block, `β` its type, with `t + |T| = |σ|`, and `c_i` the number
of variables of block `i` outside `T`. Then for `γ = β + ε_k` and every `S`,
`δ_k (∑_f ∏ δ_{f j} h_{γ + ∑ ε_{f j}}(ℙ) + S ∑_g ∏ δ_{g j} d_{γ + ∑ ε_{g j}}(ℙ))
  ≤ ∏_i δ_i^{c_i} (∑_l h(ℙ^{n_l}) δ_l #F_l + S #G_k)`,
with `F_l` and `G_k` as in `MvPolynomial.productTheorem_height`. -/
theorem mul_bezoutSum_add_le [Height.AdmissibleAbsValues K] {m : ℕ} {b : σ → Fin m}
    (hb : Function.Surjective b) (H : MultiprojectiveHeight (K := K) b) {δ : Fin m → ℕ}
    (hδ : ∀ i, 0 < δ i) {T : Finset σ} (hTb : ∀ i, ∃ s ∈ T, b s = i) {t : ℕ}
    (hcard : t + #T = Nat.card σ) (k : Fin m) (S : ℝ) :
    (δ k : ℝ) * (bezoutSum δ t (H.height ⊥) (coneType b T + Finsupp.single k 1) +
      S * bezoutSum δ (t - 1) (fun γ' ↦ (multidegree b (⊥ : Ideal (MvPolynomial σ K)) γ' : ℝ))
        (coneType b T + Finsupp.single k 1)) ≤
      (∏ i, (δ i : ℝ) ^ {s | s ∉ T ∧ b s = i}.ncard) *
        (∑ l, Height.totalWeight K * H.botBound (bottomType b l) * δ l *
            #(univ.filter fun f : Fin t → Fin m ↦ coneType b T + Finsupp.single k 1 +
              ∑ j, Finsupp.single (f j) 1 = bottomType b + Finsupp.single l 1) +
          S * #(univ.filter fun g : Fin (t - 1) → Fin m ↦ coneType b T + Finsupp.single k 1 +
              ∑ j, Finsupp.single (g j) 1 = bottomType b)) := by
  classical
  set β := coneType b T
  -- The codimensions `c = bottomType b - β`.
  have hcβ : ∀ i, {s | s ∉ T ∧ b s = i}.ncard + β i = bottomType b i := by
    intro i
    have h1 := ncard_notMem_add_card_filter b T i
    obtain ⟨s, hs, hsi⟩ := hTb i
    have hpos : 0 < #(T.filter (b · = i)) := Finset.card_pos.mpr ⟨s, by simp [hs, hsi]⟩
    have hct : β i = #(T.filter (b · = i)) - 1 := by simp [β, coneType]
    have hbt : bottomType b i = #(univ.filter (b · = i)) - 1 := by
      rw [bottomType_eq_coneType]
      simp [coneType]
    omega
  set c : Fin m →₀ ℕ := bottomType b - β
  have hc : ∀ i, {s | s ∉ T ∧ b s = i}.ncard = c i := by
    intro i
    have := hcβ i
    simp only [c, Finsupp.coe_tsub, Pi.sub_apply]
    omega
  have hβc : β + c = bottomType b := by
    ext i
    simp only [c, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
    have := hcβ i
    omega
  obtain ⟨hβdeg, htn⟩ : β.degree = _ ∧ _ := degree_coneType_eq_sub hb hTb hcard
  set Pc := ∏ i, (δ i : ℝ) ^ c i
  have hPc : 0 < Pc := Finset.prod_pos fun i _ ↦ pow_pos (Nat.cast_pos.mpr (hδ i)) _
  have hPc' : ∏ i, (δ i : ℝ) ^ {s | s ∉ T ∧ b s = i}.ncard = Pc :=
    Finset.prod_congr rfl fun i _ ↦ by rw [hc i]
  set γ := β + Finsupp.single k 1
  have hγdeg : γ.degree = (bottomType b).degree - t + 1 := by
    simp only [γ, map_add, Finsupp.degree_single, hβdeg]
  -- `δ_k ∏_j δ_{f j} = Pc δ_l` when `γ + ∑ ε_{f j} = bottomType b + ε_l`.
  have hprod : ∀ {u : ℕ} (f : Fin u → Fin m) (y : Fin m →₀ ℕ),
      γ + ∑ j, Finsupp.single (f j) 1 = bottomType b + y →
        (δ k : ℝ) * ∏ j, (δ (f j) : ℝ) = Pc * ∏ i, (δ i : ℝ) ^ y i := by
    intro u f y hf
    have hx : (∑ j, Finsupp.single (f j) 1) + Finsupp.single k 1 = c + y := by
      apply add_left_cancel (a := β)
      rw [← add_assoc, ← add_assoc, hβc, ← hf]
      simp only [γ]
      abel
    rw [prod_comp_eq_prod_pow_sum f (fun i ↦ (δ i : ℝ)), mul_comm,
      ← prod_pow_single (fun i ↦ (δ i : ℝ)) k, ← prod_pow_add, hx, prod_pow_add]
  have hdeg_f : ∀ {u : ℕ} (f : Fin u → Fin m),
      (γ + ∑ j, Finsupp.single (f j) 1).degree = (bottomType b).degree - t + 1 + u := by
    intro u f
    rw [map_add, map_sum, hγdeg]
    simp
  -- The term `∑_f ∏ δ_{f j} h(ℙ, γ + ∑ ε_{f j})`.
  have h1 : (δ k : ℝ) * bezoutSum δ t (H.height ⊥) γ ≤
      Pc * ∑ l, Height.totalWeight K * H.botBound (bottomType b l) * δ l *
        #(univ.filter fun f : Fin t → Fin m ↦
          γ + ∑ j, Finsupp.single (f j) 1 = bottomType b + Finsupp.single l 1) := by
    rw [bezoutSum, Finset.mul_sum, Finset.mul_sum]
    have hterm : ∀ f : Fin t → Fin m, (δ k : ℝ) * ((∏ j, (δ (f j) : ℝ)) *
        H.height ⊥ (γ + ∑ j, Finsupp.single (f j) 1)) ≤
          ∑ l, if γ + ∑ j, Finsupp.single (f j) 1 = bottomType b + Finsupp.single l 1 then
            Pc * (Height.totalWeight K * H.botBound (bottomType b l) * δ l) else 0 := by
      intro f
      by_cases hex : ∃ l, γ + ∑ j, Finsupp.single (f j) 1 = bottomType b + Finsupp.single l 1
      · obtain ⟨l, hl⟩ := hex
        have hiff : ∀ l', γ + ∑ j, Finsupp.single (f j) 1 = bottomType b + Finsupp.single l' 1 ↔
            l' = l := by
          intro l'
          rw [hl]
          constructor
          · intro h
            exact (Finsupp.single_left_injective one_ne_zero (add_left_cancel h)).symm
          · rintro rfl
            rfl
        simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [← mul_assoc, hprod f _ hl, hl, prod_pow_single]
        have := mul_le_mul_of_nonneg_left (H.height_bot_single_le l)
          (mul_nonneg hPc.le (Nat.cast_nonneg (δ l)))
        calc Pc * (δ l : ℝ) * H.height ⊥ (bottomType b + Finsupp.single l 1)
            ≤ Pc * δ l * (Height.totalWeight K * H.botBound (bottomType b l)) := this
          _ = _ := by ring
      · push Not at hex
        rw [H.height_bot_of_ne _ (by rw [hdeg_f]; omega) hex]
        simp [hex]
    refine (Finset.sum_le_sum fun f _ ↦ hterm f).trans (le_of_eq ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring
  -- The term `∑_g ∏ δ_{g j} d(ℙ, γ + ∑ ε_{g j})`.
  have h2 : (δ k : ℝ) * bezoutSum δ (t - 1)
      (fun γ' ↦ (multidegree b (⊥ : Ideal (MvPolynomial σ K)) γ' : ℝ)) γ =
      Pc * #(univ.filter fun g : Fin (t - 1) → Fin m ↦
        γ + ∑ j, Finsupp.single (g j) 1 = bottomType b) := by
    rw [bezoutSum, Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [multidegree_bot hb (by rw [hdeg_f]; omega)]
    split_ifs with hg
    · have := hprod g 0 (by rw [hg, add_zero])
      simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, prod_const_one, mul_one] at this
      rw [← mul_assoc, this]
      simp
    · simp
  rw [hPc']
  calc (δ k : ℝ) * (bezoutSum δ t (H.height ⊥) γ + S * bezoutSum δ (t - 1)
        (fun γ' ↦ (multidegree b (⊥ : Ideal (MvPolynomial σ K)) γ' : ℝ)) γ)
      = (δ k : ℝ) * bezoutSum δ t (H.height ⊥) γ + S * ((δ k : ℝ) * bezoutSum δ (t - 1)
        (fun γ' ↦ (multidegree b (⊥ : Ideal (MvPolynomial σ K)) γ' : ℝ)) γ) := by ring
    _ ≤ _ := add_le_add h1 (by rw [h2])
    _ = _ := by ring

/-- **Rémond's product theorem with heights** (Rémond 2001, Thm 1.1). Under the hypotheses of
`MvPolynomial.productTheorem`, with `R` finite, let `H` be a multiprojective height theory and `B`
a monotone bound for the polynomial heights of the nonzero natural combinations of `R`:
`h_m(∑_r a_r r) ≤ B(∑_r a_r)`. Then `V(𝔭)` is a component of the product of its projections, with
type `β` as in `MvPolynomial.productTheorem`, and for every `k` with `β_k < n_k`
`ε^t δ_k h_{β + ε_k}(𝔭) ≤ ∑_l h(ℙ^{n_l}) δ_l #F_l + (∑_{j < t} max(B(|δ|^j), 0)) #G_k`,
`F_l = {f : Fin t → Fin m | β + ε_k + ∑_j ε_{f j} = n + ε_l}`,
`G_k = {g : Fin (t - 1) → Fin m | β + ε_k + ∑_j ε_{g j} = n}`. -/
theorem productTheorem_height [CharZero K] [Height.AdmissibleAbsValues K] {m : ℕ}
    {b : σ → Fin m} (hb : Function.Surjective b) (H : MultiprojectiveHeight b)
    {δ : Fin m → ℕ}
    {R : Finset (MvPolynomial σ K)} (hR : ∀ r ∈ R, IsWeightedHomogeneous (multiWeight b) r δ)
    (h𝔭R : 𝔭 ∈ (Ideal.span (R : Set (MvPolynomial σ K))).minimalPrimes)
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b)) (hne : hilbertPoly b 𝔭 ≠ 0) {t : ℕ}
    (ht : 𝔭.height = t) (hδ : ∀ i, 0 < δ i) {ε : ℝ} (hε : 0 < ε)
    {R' : Set (MvPolynomial σ K)} (hRR' : Ideal.span (R : Set (MvPolynomial σ K)) ≤ Ideal.span R')
    (hI : ∀ P ∈ R', ∀ κ : σ →₀ ℕ, Finsupp.weight (fun s ↦ ((δ (b s) : ℝ))⁻¹) κ ≤ ε →
      hasseDeriv κ P ∈ 𝔭)
    (hanti : Antitone δ)
    (hratio : ∀ i j : Fin m, (i : ℕ) + 1 = j → (m : ℝ) ^ t < ε ^ t * (δ i / δ j))
    {B : ℕ → ℝ} (hBmono : Monotone B)
    (hRB : ∀ a : MvPolynomial σ K → ℕ, ∑ r ∈ R, a r • r ≠ 0 →
      bombieriLogHeight b (∑ r ∈ R, a r • r) ≤ B (∑ r ∈ R, a r)) :
    𝔭 ∈ (Ideal.span {f | f ∈ 𝔭 ∧ ∃ i, f ∈ supported K {s | b s = i}}).minimalPrimes ∧
      ∃ β : Fin m →₀ ℕ, (∀ i, (β i : ℕ∞) + 1 = (varMatroid 𝔭).eRk {s | b s = i}) ∧
        1 ≤ multidegree b 𝔭 β ∧
        ε ^ t * multidegree b 𝔭 β ≤
          #(univ.filter fun f : Fin t → Fin m ↦
            β + ∑ j, Finsupp.single (f j) 1 = bottomType b) ∧
        #(univ.filter fun f : Fin t → Fin m ↦
          β + ∑ j, Finsupp.single (f j) 1 = bottomType b) ≤ m ^ t ∧
        ∀ k, β k < bottomType b k →
          ε ^ t * δ k * H.height 𝔭 (β + Finsupp.single k 1) ≤
            ∑ l, Height.totalWeight K * H.botBound (bottomType b l) * δ l *
                #(univ.filter fun f : Fin t → Fin m ↦ β + Finsupp.single k 1 +
                  ∑ j, Finsupp.single (f j) 1 = bottomType b + Finsupp.single l 1) +
              (∑ j ∈ range t, max (B ((∑ i, δ i) ^ j)) 0) *
                #(univ.filter fun g : Fin (t - 1) → Fin m ↦ β + Finsupp.single k 1 +
                  ∑ j, Finsupp.single (g j) 1 = bottomType b) := by
  classical
  obtain ⟨T, hB, hadapt, hTb, hcard, hineq, P, hPa, hh⟩ :=
    prod_pow_mul_pow_mul_height_le hb H hR h𝔭R h𝔭 hne ht hδ hε hRR' hI
  obtain ⟨hmin, hrk, hpos, hle, hcount⟩ :=
    productTheorem_of_basis hb h𝔭 hne hδ hε hanti hratio hB hadapt hTb hcard hineq
  refine ⟨hmin, coneType b T, hrk, hpos, hle, hcount, fun k _ ↦ ?_⟩
  have hβdeg := (degree_coneType_eq_sub hb hTb hcard).1
  have hPc : 0 < ∏ i, (δ i : ℝ) ^ {s | s ∉ T ∧ b s = i}.ncard :=
    Finset.prod_pos fun i _ ↦ pow_pos (Nat.cast_pos.mpr (hδ i)) _
  have hS : ∑ j, max (bombieriLogHeight b (P j)) 0 ≤
      ∑ j ∈ range t, max (B ((∑ i, δ i) ^ j)) 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    obtain ⟨a, ha, hPj⟩ := hPa j
    rw [hPj]
    by_cases h0 : ∑ r ∈ R, a r • r = 0
    · rw [h0, bombieriLogHeight_zero, max_self]
      exact le_max_right _ _
    exact max_le_max ((hRB a h0).trans (hBmono ha)) le_rfl
  have hmain := hh (coneType b T + Finsupp.single k 1) (by
    simp only [map_add, Finsupp.degree_single, hβdeg])
  have hmul := (mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg (δ k))).trans
    (mul_bezoutSum_add_le hb H hδ hTb hcard k _)
  refine le_of_mul_le_mul_left ?_ hPc
  refine le_trans (le_of_eq (by ring)) (hmul.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hS (Nat.cast_nonneg _))) hPc.le))

/-- **Rémond's product theorem with heights**, with the height of the family of coefficients
(Rémond 2001, Thm 1.1). As `MvPolynomial.productTheorem_height`, with the bound
`h_m(∑_r a_r r) ≤ h(R) + [K : ℚ] (log ∑_r a_r + log c^{1/2})` of
`MvPolynomial.bombieriLogHeight_sum_nsmul_le` for `B`, where `h(R)` is the height of the tuple of
coefficients of `R` indexed by `R × M`, `M` contains the supports of the `r ∈ R`, and
`c = ∑_{μ ∈ M} 1/C(δ, μ)`. -/
theorem productTheorem_height_coeff [CharZero K] [Height.AdmissibleAbsValues K] {m : ℕ}
    {b : σ → Fin m} (hb : Function.Surjective b) (H : MultiprojectiveHeight b)
    {δ : Fin m → ℕ}
    {R : Finset (MvPolynomial σ K)} (hR : ∀ r ∈ R, IsWeightedHomogeneous (multiWeight b) r δ)
    (h𝔭R : 𝔭 ∈ (Ideal.span (R : Set (MvPolynomial σ K))).minimalPrimes)
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b)) (hne : hilbertPoly b 𝔭 ≠ 0) {t : ℕ}
    (ht : 𝔭.height = t) (hδ : ∀ i, 0 < δ i) {ε : ℝ} (hε : 0 < ε)
    {R' : Set (MvPolynomial σ K)} (hRR' : Ideal.span (R : Set (MvPolynomial σ K)) ≤ Ideal.span R')
    (hI : ∀ P ∈ R', ∀ κ : σ →₀ ℕ, Finsupp.weight (fun s ↦ ((δ (b s) : ℝ))⁻¹) κ ≤ ε →
      hasseDeriv κ P ∈ 𝔭)
    (hanti : Antitone δ)
    (hratio : ∀ i j : Fin m, (i : ℕ) + 1 = j → (m : ℝ) ^ t < ε ^ t * (δ i / δ j))
    {M : Finset (σ →₀ ℕ)} (hM : ∀ r ∈ R, r.support ⊆ M) :
    𝔭 ∈ (Ideal.span {f | f ∈ 𝔭 ∧ ∃ i, f ∈ supported K {s | b s = i}}).minimalPrimes ∧
      ∃ β : Fin m →₀ ℕ, (∀ i, (β i : ℕ∞) + 1 = (varMatroid 𝔭).eRk {s | b s = i}) ∧
        1 ≤ multidegree b 𝔭 β ∧
        ε ^ t * multidegree b 𝔭 β ≤
          #(univ.filter fun f : Fin t → Fin m ↦
            β + ∑ j, Finsupp.single (f j) 1 = bottomType b) ∧
        #(univ.filter fun f : Fin t → Fin m ↦
          β + ∑ j, Finsupp.single (f j) 1 = bottomType b) ≤ m ^ t ∧
        ∀ k, β k < bottomType b k →
          ε ^ t * δ k * H.height 𝔭 (β + Finsupp.single k 1) ≤
            ∑ l, Height.totalWeight K * H.botBound (bottomType b l) * δ l *
                #(univ.filter fun f : Fin t → Fin m ↦ β + Finsupp.single k 1 +
                  ∑ j, Finsupp.single (f j) 1 = bottomType b + Finsupp.single l 1) +
              (∑ j ∈ range t, max (Height.logHeight (coeffTuple R M) +
                Height.totalWeight K * (j * Real.log (∑ i, δ i : ℕ) +
                  Real.log √(∑ μ ∈ M, 1 / (blockMultinomial b μ : ℝ)))) 0) *
                #(univ.filter fun g : Fin (t - 1) → Fin m ↦ β + Finsupp.single k 1 +
                  ∑ j, Finsupp.single (g j) 1 = bottomType b) := by
  have hmono : Monotone fun n : ℕ ↦ Height.logHeight (coeffTuple R M) +
      Height.totalWeight K *
        (Real.log n + Real.log √(∑ μ ∈ M, 1 / (blockMultinomial b μ : ℝ))) := by
    intro n n' hn
    have hlog : Real.log n ≤ Real.log n' := by
      rcases n.eq_zero_or_pos with rfl | hn0
      · simpa using Real.log_natCast_nonneg n'
      · exact Real.log_le_log (Nat.cast_pos.mpr hn0) (Nat.cast_le.mpr hn)
    dsimp only
    gcongr
  simpa only [Nat.cast_pow, Real.log_pow] using productTheorem_height hb H hR h𝔭R h𝔭 hne ht hδ
    hε hRR' hI hanti hratio hmono fun a ha ↦ by
      rw [Nat.cast_sum]
      exact bombieriLogHeight_sum_nsmul_le b hM a ha

end Height

end MvPolynomial

end
end IntervalSource68

-- Upstream file QuantitativeSubspace/ZerosOfIndex.lean
section IntervalSource69
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.




/-!
# The product theorem for the zeros of index `σ` (Rémond 2001, Thm. 1.1 and Cor. 1.1)

For a polynomial `P ∈ K[X]`, multihomogeneous of multidegree `δ` in the blocks `b : σ → ι`, the
*zeros of index `a`* of `P` are cut out by the ideal `indexIdeal b δ P a` generated by the Hasse
derivatives `∂_κ P` with `∑_s κ_s / δ_{b s} ≤ a`: this is Rémond's `Z_a(P)` and Evertse's
`Z_a(F, d)` (Evertse 1995, §1), with Hasse derivatives in place of ordinary ones (the same ideal in
characteristic `0`). A multihomogeneous prime `𝔭` with `H_𝔭 ≠ 0` is a component of `Z_a(P)` when it
is a minimal prime of `indexIdeal b δ P a`, and lies in `Z_{a+ε}(P)` when it contains
`indexIdeal b δ P (a + ε)`.

* `MvPolynomial.productTheorem_indexIdeal` is G. Rémond, *Sur le théorème du produit*, J. Théor.
  Nombres Bordeaux **13** (2001), Thm. 1.1, geometric part (and Evertse 1995, Thm. 1, with a
  better constant): a component `Z` of both `Z_a(P)` and `Z_{a+ε}(P)` is a component of the
  product of its projections, and `ε^c d(Z) ≤ c! / ∏_i c_i! ≤ m^c` with `c = codim Z` and
  `c_i = codim Z_i`, provided `δ_i / δ_{i+1} > (m/ε)^c`. It reduces to
  `MvPolynomial.productTheorem` by padding each `∂_κ P` to multidegree `δ` with a monomial in
  variables outside `𝔭`.
* `MvPolynomial.exists_productTheorem_indexIdeal` is Rémond's Cor. 1.1 (Evertse 1995, Corollary,
  geometric part): if `δ_i / δ_{i+1} > max(1, (m N/ε)^N)` with `N = |σ| - m` the dimension of the
  multiprojective space, every irreducible subvariety `W` of `Z_ε(P)` lies in a product
  `Z = Z_1 × ⋯ × Z_m ≠ ℙ`, a component of `Z_{jε/N}(P)` and `Z_{(j+1)ε/N}(P)` for some `j`.
  The proof is the usual descent along `Z_0 ⊇ Z_{ε/N} ⊇ ⋯ ⊇ Z_ε`: the heights of the components
  through `W` can only increase `N` times.

This completes the geometric part of Layer Q1.2 of the `QuantitativeSubspace` roadmap; the
height bounds of Rémond's Thm. 1.1 and Cor. 1.1 are Layer Q1.3
(`QuantitativeSubspace.ZerosOfIndexHeight`). The descent of Cor. 1.1 is shared by both:
`MvPolynomial.exists_component_indexIdeal`.
-/



open Finset

namespace MvPolynomial

variable {σ ι K : Type*} [Field K]

/-- The ideal of the **zeros of index `a`** of `P` for the weights `1/δ_i` on the blocks: it is
generated by the Hasse derivatives `∂_κ P` with `∑_s κ_s / δ_{b s} ≤ a`. -/
noncomputable def indexIdeal (b : σ → ι) (δ : ι → ℕ) (P : MvPolynomial σ K) (a : ℝ) :
    Ideal (MvPolynomial σ K) :=
  Ideal.span {Q | ∃ κ : σ →₀ ℕ, Finsupp.weight (fun s ↦ ((δ (b s) : ℝ))⁻¹) κ ≤ a ∧
    hasseDeriv κ P = Q}

variable {b : σ → ι} {δ : ι → ℕ} {P : MvPolynomial σ K}

theorem hasseDeriv_mem_indexIdeal {a : ℝ} {κ : σ →₀ ℕ}
    (hκ : Finsupp.weight (fun s ↦ ((δ (b s) : ℝ))⁻¹) κ ≤ a) :
    hasseDeriv κ P ∈ indexIdeal b δ P a :=
  Ideal.subset_span ⟨κ, hκ, rfl⟩

theorem mem_indexIdeal {a : ℝ} (ha : 0 ≤ a) : P ∈ indexIdeal b δ P a := by
  have h := hasseDeriv_mem_indexIdeal (b := b) (δ := δ) (P := P) (κ := 0) (by simpa using ha)
  rwa [hasseDeriv_zero_apply] at h

theorem indexIdeal_mono {a a' : ℝ} (h : a ≤ a') : indexIdeal b δ P a ≤ indexIdeal b δ P a' :=
  Ideal.span_mono fun _ ⟨κ, hκ, hQ⟩ ↦ ⟨κ, hκ.trans h, hQ⟩

/-- A Hasse derivative of a multihomogeneous polynomial is multihomogeneous. -/
theorem isWeightedHomogeneous_hasseDeriv {w : σ → ι → ℕ} {d : ι → ℕ}
    (hP : IsWeightedHomogeneous w P d) (κ : σ →₀ ℕ) :
    IsWeightedHomogeneous w (hasseDeriv κ P) (d - Finsupp.weight w κ) := by
  intro n hn
  rw [hasseDeriv_coeff] at hn
  have h := hP (right_ne_zero_of_mul hn)
  rw [map_add] at h
  rw [← h, add_tsub_cancel_right]

/-- A nonzero Hasse derivative of a multihomogeneous polynomial of multidegree `d` has order at
most `d`. -/
theorem weight_le_of_hasseDeriv_ne_zero {w : σ → ι → ℕ} {d : ι → ℕ}
    (hP : IsWeightedHomogeneous w P d) {κ : σ →₀ ℕ} (h0 : hasseDeriv κ P ≠ 0) :
    Finsupp.weight w κ ≤ d := by
  obtain ⟨n, hn⟩ := exists_coeff_ne_zero h0
  rw [hasseDeriv_coeff] at hn
  have h := hP (right_ne_zero_of_mul hn)
  rw [map_add] at h
  rw [← h]
  exact le_add_self

variable [DecidableEq ι]

theorem isWeightedHomogeneous_indexIdeal (hP : IsWeightedHomogeneous (multiWeight b) P δ)
    (a : ℝ) : (indexIdeal b δ P a).IsWeightedHomogeneous (multiWeight b) :=
  isWeightedHomogeneous_span fun _ ⟨κ, _, hQ⟩ ↦ ⟨_, hQ ▸ isWeightedHomogeneous_hasseDeriv hP κ⟩

/-- **Padding a Hasse derivative to multidegree `δ`.** Moving the exponents of `κ` to one
representative variable `rep i` of each block gives a monomial of the same multidegree as `κ`,
and `∂_κ P · X^{κ moved}` is multihomogeneous of multidegree `δ`. -/
theorem isWeightedHomogeneous_hasseDeriv_mul_monomial {rep : ι → σ} (hrep : ∀ i, b (rep i) = i)
    (hP : IsWeightedHomogeneous (multiWeight b) P δ) (κ : σ →₀ ℕ) :
    IsWeightedHomogeneous (multiWeight b)
      (hasseDeriv κ P * monomial (κ.mapDomain fun s ↦ rep (b s)) 1) δ := by
  by_cases h0 : hasseDeriv κ P = 0
  · rw [h0, zero_mul]
    exact isWeightedHomogeneous_zero _ _ _
  have hw : Finsupp.weight (multiWeight b) (κ.mapDomain fun s ↦ rep (b s)) =
      Finsupp.weight (multiWeight b) κ :=
    weight_mapDomain (AddMonoidHom.id _) (fun s ↦ by simp [multiWeight, hrep]) κ
  have h := (isWeightedHomogeneous_hasseDeriv hP κ).mul
    (isWeightedHomogeneous_monomial (multiWeight b) _ (1 : K) hw)
  rwa [tsub_add_cancel_of_le (weight_le_of_hasseDeriv_ne_zero hP h0)] at h

omit [DecidableEq ι] in
/-- A monomial in variables outside a prime is outside it. -/
theorem monomial_one_notMem {q : Ideal (MvPolynomial σ K)} [q.IsPrime] {j : σ →₀ ℕ}
    (h : ∀ s ∈ j.support, X s ∉ q) : monomial j (1 : K) ∉ q := by
  classical
  rw [monomial_eq, C_1, one_mul, Finsupp.prod]
  intro hmem
  obtain ⟨s, hs, hsq⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
  exact h s hs (‹q.IsPrime›.mem_of_pow_mem _ hsq)

omit [DecidableEq ι] in
/-- A prime containing a nonzero element has height at least `1`. -/
theorem one_le_height_of_mem {q : Ideal (MvPolynomial σ K)} [q.IsPrime]
    (hP0 : P ≠ 0) (hP : P ∈ q) : 1 ≤ q.height := by
  have hlt : (⊥ : Ideal (MvPolynomial σ K)) < q :=
    bot_lt_iff_ne_bot.mpr fun h ↦ hP0 (by rwa [h, Ideal.mem_bot] at hP)
  have := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rwa [Ideal.height_bot, zero_add] at this

section Product

variable [Finite σ] {m : ℕ} {b : σ → Fin m} {δ : Fin m → ℕ}

/-- A multihomogeneous prime with `H_𝔭 ≠ 0` has finite height `t` with `t + m ≤ |σ|`: the
codimension is at most the dimension `|σ| - m` of the multiprojective space. -/
theorem exists_height_eq_add_le [CharZero K] (hb : Function.Surjective b)
    (𝔭 : Ideal (MvPolynomial σ K)) [𝔭.IsPrime] (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b))
    (hne : hilbertPoly b 𝔭 ≠ 0) : ∃ t : ℕ, 𝔭.height = t ∧ t + m ≤ Nat.card σ := by
  have h := height_add_trdeg 𝔭
  have htop : 𝔭.height ≠ ⊤ := fun h' ↦ by
    rw [h', top_add] at h
    exact ENat.top_ne_natCast _ h
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp htop
  obtain ⟨T, -, -, hTb, hcard, -⟩ :=
    exists_transversal_fin_of_hilbertPoly_ne_zero hb 𝔭 h𝔭 hne ht.symm
  refine ⟨t, ht.symm, ?_⟩
  have hm : #(univ : Finset (Fin m)) ≤ #T :=
    Finset.card_le_card_of_surjOn b fun i _ ↦ by
      obtain ⟨s, hs, hsi⟩ := hTb i
      exact ⟨s, hs, hsi⟩
  rw [Finset.card_univ, Fintype.card_fin] at hm
  omega

/-- **Rémond's product theorem for the zeros of index `a`** (Rémond 2001, Thm. 1.1, geometric
part; Evertse 1995, Thm. 1). Let `P` be multihomogeneous of multidegree `δ`, `δ` decreasing, and
`𝔭` a multihomogeneous prime with `H_𝔭 ≠ 0` and height `t`, a component of both `Z_a(P)` and
`Z_{a+ε}(P)`: a minimal prime of `indexIdeal b δ P a` containing `indexIdeal b δ P (a + ε)`. If
`δ_i / δ_{i+1} > (m/ε)^t`, then `V(𝔭)` is a component of the product of its projections, and the
degree bound of `MvPolynomial.productTheorem` holds: `ε^t d_β(𝔭) ≤ c!/∏ c_i! ≤ m^t` with
`β_i = dim Z_i`. -/
theorem productTheorem_indexIdeal [CharZero K] (hb : Function.Surjective b) (hδ : ∀ i, 0 < δ i)
    (hP : IsWeightedHomogeneous (multiWeight b) P δ) {a ε : ℝ} (hε : 0 < ε)
    {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime]
    (h𝔭a : 𝔭 ∈ (indexIdeal b δ P a).minimalPrimes) (h𝔭ε : indexIdeal b δ P (a + ε) ≤ 𝔭)
    (hne : hilbertPoly b 𝔭 ≠ 0) {t : ℕ} (ht : 𝔭.height = t) (hanti : Antitone δ)
    (hratio : ∀ i j : Fin m, (i : ℕ) + 1 = j → (m : ℝ) ^ t < ε ^ t * (δ i / δ j)) :
    𝔭 ∈ (Ideal.span {f | f ∈ 𝔭 ∧ ∃ i, f ∈ supported K {s | b s = i}}).minimalPrimes ∧
      ∃ β : Fin m →₀ ℕ, (∀ i, (β i : ℕ∞) + 1 = (varMatroid 𝔭).eRk {s | b s = i}) ∧
        1 ≤ multidegree b 𝔭 β ∧
        ε ^ t * multidegree b 𝔭 β ≤
          #(univ.filter fun f : Fin t → Fin m ↦
            β + ∑ j, Finsupp.single (f j) 1 = bottomType b) ∧
        #(univ.filter fun f : Fin t → Fin m ↦
          β + ∑ j, Finsupp.single (f j) 1 = bottomType b) ≤ m ^ t := by
  classical
  have h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b) :=
    (isWeightedHomogeneous_indexIdeal hP a).of_mem_minimalPrimes h𝔭a
  -- One variable outside `𝔭` in each block.
  choose rep hrep hrep𝔭 using exists_X_notMem_of_hilbertPoly_ne_zero hb h𝔭 hne
  set R : Set (MvPolynomial σ K) := {Q | ∃ κ : σ →₀ ℕ,
    Finsupp.weight (fun s ↦ ((δ (b s) : ℝ))⁻¹) κ ≤ a ∧
      hasseDeriv κ P * monomial (κ.mapDomain fun s ↦ rep (b s)) 1 = Q}
  set R' : Set (MvPolynomial σ K) := {Q | ∃ κ : σ →₀ ℕ,
    Finsupp.weight (fun s ↦ ((δ (b s) : ℝ))⁻¹) κ ≤ a ∧ hasseDeriv κ P = Q}
  have hRR' : Ideal.span R ≤ Ideal.span R' := Ideal.span_le.mpr fun _ ⟨κ, hκ, hQ⟩ ↦
    hQ ▸ Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨κ, hκ, rfl⟩)
  have hR : ∀ r ∈ R, IsWeightedHomogeneous (multiWeight b) r δ := by
    rintro _ ⟨κ, -, rfl⟩
    exact isWeightedHomogeneous_hasseDeriv_mul_monomial hrep hP κ
  -- `𝔭` stays minimal over the padded generators: the padding monomials are outside `𝔭`.
  have h𝔭R : 𝔭 ∈ (Ideal.span R).minimalPrimes := by
    refine ⟨⟨‹_›, hRR'.trans h𝔭a.1.2⟩, fun q ⟨hq, hRq⟩ hq𝔭 ↦ h𝔭a.2 ⟨hq, ?_⟩ hq𝔭⟩
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨κ, hκ, rfl⟩
    have hmem : hasseDeriv κ P * monomial (κ.mapDomain fun s ↦ rep (b s)) 1 ∈ q :=
      hRq (Ideal.subset_span ⟨κ, hκ, rfl⟩)
    refine (hq.mem_or_mem hmem).resolve_right (monomial_one_notMem fun s hs ↦ ?_)
    obtain ⟨s', -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hs)
    exact fun h ↦ hrep𝔭 _ (hq𝔭 h)
  -- The derivatives of order `≤ ε` of the generators of `Z_a(P)` vanish on `Z_{a+ε}(P)`.
  have hI : ∀ Q ∈ R', ∀ κ : σ →₀ ℕ, Finsupp.weight (fun s ↦ ((δ (b s) : ℝ))⁻¹) κ ≤ ε →
      hasseDeriv κ Q ∈ 𝔭 := by
    rintro _ ⟨μ, hμ, rfl⟩ κ hκ
    rw [hasseDeriv_comp]
    refine nsmul_mem (h𝔭ε (hasseDeriv_mem_indexIdeal ?_)) _
    rw [map_add]
    linarith
  exact productTheorem hb hR h𝔭R h𝔭 hne ht hδ hε hRR' hI hanti hratio

/-- **The descent along `Z_0 ⊇ Z_{ε'} ⊇ ⋯`.** A multihomogeneous prime `𝔮` with `H_𝔮 ≠ 0`,
containing `indexIdeal b δ P (k ε')` and of height `≤ k`, contains a multihomogeneous prime `𝔭`
with `H_𝔭 ≠ 0` which, for some `j`, is a minimal prime of `indexIdeal b δ P (j ε')` containing
`indexIdeal b δ P (j ε' + ε')`. -/
theorem exists_minimalPrimes_indexIdeal_le (hb : Function.Surjective b)
    (hP : IsWeightedHomogeneous (multiWeight b) P δ) (hP0 : P ≠ 0) {ε' : ℝ} (hε' : 0 ≤ ε')
    (k : ℕ) (𝔮 : Ideal (MvPolynomial σ K)) [𝔮.IsPrime]
    (h𝔮 : 𝔮.IsWeightedHomogeneous (multiWeight b)) (hne : hilbertPoly b 𝔮 ≠ 0)
    (hk : indexIdeal b δ P (k * ε') ≤ 𝔮) (hht : 𝔮.height ≤ k) :
    ∃ 𝔭 : Ideal (MvPolynomial σ K), 𝔭.IsPrime ∧ 𝔭 ≤ 𝔮 ∧ hilbertPoly b 𝔭 ≠ 0 ∧
      ∃ j : ℕ, 𝔭 ∈ (indexIdeal b δ P (j * ε')).minimalPrimes ∧
        indexIdeal b δ P (j * ε' + ε') ≤ 𝔭 := by
  induction k generalizing 𝔮 with
  | zero =>
    exfalso
    have h1 := one_le_height_of_mem hP0 (hk (mem_indexIdeal (by simp)))
    have := h1.trans hht
    simp at this
  | succ k ih =>
    have hk' : indexIdeal b δ P (k * ε') ≤ 𝔮 :=
      (indexIdeal_mono (by push_cast; nlinarith)).trans hk
    obtain ⟨𝔭, h𝔭min, h𝔭𝔮⟩ := Ideal.exists_minimalPrimes_le hk'
    have := h𝔭min.1.1
    have h𝔭h := (isWeightedHomogeneous_indexIdeal hP _).of_mem_minimalPrimes h𝔭min
    have hne𝔭 := hilbertPoly_ne_zero_of_le hb h𝔭h h𝔮 h𝔭𝔮 hne
    by_cases heq : 𝔭 = 𝔮
    · subst heq
      refine ⟨𝔭, inferInstance, le_rfl, hne𝔭, k, h𝔭min, ?_⟩
      have : (k : ℝ) * ε' + ε' = ((k + 1 : ℕ) : ℝ) * ε' := by push_cast; ring
      rw [this]
      exact hk
    · have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne h𝔭𝔮 heq)
      have hht' : 𝔭.height ≤ k := by
        have h2 := h1.trans hht
        rw [Nat.cast_add, Nat.cast_one] at h2
        exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp h2
      obtain ⟨𝔭', h1', h2', h3', j, h4', h5'⟩ := ih 𝔭 h𝔭h hne𝔭 h𝔭min.1.2 hht'
      exact ⟨𝔭', h1', h2'.trans h𝔭𝔮, h3', j, h4', h5'⟩

/-- **The descent of Rémond's Cor. 1.1.** Under the hypotheses of
`MvPolynomial.exists_productTheorem_indexIdeal`, with `ε' = ε / N`, every irreducible subvariety
`V(𝔮)` of `Z_ε(P)` lies in some `V(𝔭)`, `𝔭` containing `P`, of height `t ≥ 1`, a component of both
`Z_{jε'}(P)` and `Z_{jε'+ε'}(P)`, for which the ratio condition of
`MvPolynomial.productTheorem_indexIdeal` holds at `ε'`. -/
theorem exists_component_indexIdeal [CharZero K] (hb : Function.Surjective b)
    (hP : IsWeightedHomogeneous (multiWeight b) P δ) (hP0 : P ≠ 0)
    {N : ℕ} (hN : N + m = Nat.card σ) {ε : ℝ} (hε : 0 < ε)
    (hratio : ∀ i j : Fin m, (i : ℕ) + 1 = j → max 1 ((m * N / ε) ^ N) < δ i / δ j)
    {𝔮 : Ideal (MvPolynomial σ K)} [𝔮.IsPrime] (h𝔮 : 𝔮.IsWeightedHomogeneous (multiWeight b))
    (hne : hilbertPoly b 𝔮 ≠ 0) (h𝔮ε : indexIdeal b δ P ε ≤ 𝔮) :
    ∃ (𝔭 : Ideal (MvPolynomial σ K)) (_ : 𝔭.IsPrime), 𝔭 ≤ 𝔮 ∧ hilbertPoly b 𝔭 ≠ 0 ∧ P ∈ 𝔭 ∧
      ∃ j : ℕ, 𝔭 ∈ (indexIdeal b δ P (j * (ε / N))).minimalPrimes ∧
        indexIdeal b δ P (j * (ε / N) + ε / N) ≤ 𝔭 ∧ 0 < ε / N ∧
        ∃ t : ℕ, 𝔭.height = t ∧
          ∀ i j : Fin m, (i : ℕ) + 1 = j → (m : ℝ) ^ t < (ε / N) ^ t * (δ i / δ j) := by
  classical
  set ε' : ℝ := ε / N with hε'
  have hε'0 : 0 ≤ ε' := div_nonneg hε.le (Nat.cast_nonneg N)
  -- `W` has height at most `N`, and lies in `Z_{N ε'}(P)`.
  obtain ⟨t𝔮, ht𝔮, ht𝔮N⟩ := exists_height_eq_add_le hb 𝔮 h𝔮 hne
  have hNε : indexIdeal b δ P (N * ε') ≤ 𝔮 := by
    refine (indexIdeal_mono ?_).trans h𝔮ε
    rcases eq_or_ne N 0 with h | h
    · simp [h, hε.le]
    · rw [hε', mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h)]
  obtain ⟨𝔭, h𝔭p, h𝔭𝔮, hne𝔭, j, h𝔭min, h𝔭next⟩ :=
    exists_minimalPrimes_indexIdeal_le hb hP hP0 hε'0 N 𝔮 h𝔮 hne hNε
      (by rw [ht𝔮]; exact_mod_cast (by omega : t𝔮 ≤ N))
  have h𝔭h := (isWeightedHomogeneous_indexIdeal hP _).of_mem_minimalPrimes h𝔭min
  obtain ⟨t, ht, htN⟩ := exists_height_eq_add_le hb 𝔭 h𝔭h hne𝔭
  have hP𝔭 : P ∈ 𝔭 := h𝔭min.1.2 (mem_indexIdeal (mul_nonneg (Nat.cast_nonneg j) hε'0))
  have ht1 : 1 ≤ t := by
    have := one_le_height_of_mem hP0 hP𝔭
    rw [ht] at this
    exact_mod_cast this
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hε'pos : 0 < ε' := div_pos hε hN0
  refine ⟨𝔭, h𝔭p, h𝔭𝔮, hne𝔭, hP𝔭, j, h𝔭min, h𝔭next, hε'pos, t, ht, ?_⟩
  -- The ratio condition in the form of `MvPolynomial.productTheorem`.
  intro i j hij
  have hr := hratio i j hij
  have hx : (m : ℝ) / ε' = m * N / ε := by
    rw [hε']
    field_simp
  have hxt : ((m : ℝ) / ε') ^ t ≤ max 1 ((m * N / ε) ^ N) := by
    rw [hx]
    rcases le_or_gt 1 ((m : ℝ) * N / ε) with h1 | h1
    · exact (pow_le_pow_right₀ h1 (by omega)).trans (le_max_right _ _)
    · exact (pow_le_one₀ (by positivity) h1.le).trans (le_max_left _ _)
  have hm : (m : ℝ) ^ t = ε' ^ t * ((m : ℝ) / ε') ^ t := by
    rw [div_pow (m : ℝ) ε' t, mul_div_cancel₀ _ (pow_pos hε'pos t).ne']
  rw [hm]
  exact mul_lt_mul_of_pos_left (hxt.trans_lt hr) (pow_pos hε'pos t)

omit [Finite σ] in
/-- `Z ≠ ℙ`: if `P ≠ 0` lies in `𝔭` and `𝔭` is minimal over the ideal of its traces on the
blocks, that ideal is not `⊥`. -/
theorem span_traces_ne_bot {𝔭 : Ideal (MvPolynomial σ K)} (hP0 : P ≠ 0) (hP𝔭 : P ∈ 𝔭)
    (hmin : 𝔭 ∈ (Ideal.span {f | f ∈ 𝔭 ∧ ∃ i, f ∈ supported K {s | b s = i}}).minimalPrimes) :
    Ideal.span {f | f ∈ 𝔭 ∧ ∃ i, f ∈ supported K {s | b s = i}} ≠ ⊥ := fun hbot ↦ by
  rw [hbot] at hmin
  have h𝔭bot : 𝔭 ≤ ⊥ := hmin.2 ⟨Ideal.isPrime_bot, le_rfl⟩ bot_le
  exact hP0 (by simpa using h𝔭bot hP𝔭)

/-- **Rémond's corollary of the product theorem** (Rémond 2001, Cor. 1.1, geometric part;
Evertse 1995, Corollary). Let `P ≠ 0` be multihomogeneous of multidegree `δ`, `δ` decreasing,
`N = |σ| - m` the dimension of the multiprojective space, and suppose
`δ_i / δ_{i+1} > max(1, (m N / ε)^N)`. Then every irreducible subvariety `W = V(𝔮)` of `Z_ε(P)`
(a multihomogeneous prime `𝔮 ⊇ indexIdeal b δ P ε` with `H_𝔮 ≠ 0`) lies in a product
`Z = V(𝔭) ≠ ℙ`, `𝔭 ⊆ 𝔮`, which is a component of the product of its projections, of height `t`,
with `(ε/N)^t d_β(𝔭) ≤ c!/∏ c_i! ≤ m^t` for `β_i = dim Z_i`. -/
theorem exists_productTheorem_indexIdeal [CharZero K] (hb : Function.Surjective b)
    (hδ : ∀ i, 0 < δ i) (hP : IsWeightedHomogeneous (multiWeight b) P δ) (hP0 : P ≠ 0)
    (hanti : Antitone δ) {N : ℕ} (hN : N + m = Nat.card σ) {ε : ℝ} (hε : 0 < ε)
    (hratio : ∀ i j : Fin m, (i : ℕ) + 1 = j → max 1 ((m * N / ε) ^ N) < δ i / δ j)
    {𝔮 : Ideal (MvPolynomial σ K)} [𝔮.IsPrime] (h𝔮 : 𝔮.IsWeightedHomogeneous (multiWeight b))
    (hne : hilbertPoly b 𝔮 ≠ 0) (h𝔮ε : indexIdeal b δ P ε ≤ 𝔮) :
    ∃ (𝔭 : Ideal (MvPolynomial σ K)) (_ : 𝔭.IsPrime), 𝔭 ≤ 𝔮 ∧
      Ideal.span {f | f ∈ 𝔭 ∧ ∃ i, f ∈ supported K {s | b s = i}} ≠ ⊥ ∧
      𝔭 ∈ (Ideal.span {f | f ∈ 𝔭 ∧ ∃ i, f ∈ supported K {s | b s = i}}).minimalPrimes ∧
      ∃ t : ℕ, 𝔭.height = t ∧
        ∃ β : Fin m →₀ ℕ, (∀ i, (β i : ℕ∞) + 1 = (varMatroid 𝔭).eRk {s | b s = i}) ∧
          1 ≤ multidegree b 𝔭 β ∧
          (ε / N) ^ t * multidegree b 𝔭 β ≤
            #(univ.filter fun f : Fin t → Fin m ↦
              β + ∑ j, Finsupp.single (f j) 1 = bottomType b) ∧
          #(univ.filter fun f : Fin t → Fin m ↦
            β + ∑ j, Finsupp.single (f j) 1 = bottomType b) ≤ m ^ t := by
  obtain ⟨𝔭, h𝔭p, h𝔭𝔮, hne𝔭, hP𝔭, j, h𝔭min, h𝔭next, hε', t, ht, hratio'⟩ :=
    exists_component_indexIdeal hb hP hP0 hN hε hratio h𝔮 hne h𝔮ε
  obtain ⟨hmin, β, hβ, hpos, hdeg, hcardF⟩ :=
    productTheorem_indexIdeal hb hδ hP hε' h𝔭min h𝔭next hne𝔭 ht hanti hratio'
  exact ⟨𝔭, h𝔭p, h𝔭𝔮, span_traces_ne_bot hP0 hP𝔭 hmin, hmin, t, ht, β, hβ, hpos, hdeg, hcardF⟩

end Product

end MvPolynomial

end
end IntervalSource69

-- Upstream file QuantitativeSubspace/ZerosOfIndexHeight.lean
section IntervalSource70
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.


/-!
# The product theorem for the zeros of index `σ`, with heights (Rémond 2001, Thm. 1.1)

`MvPolynomial.productTheorem_indexIdeal_height` is the height part of G. Rémond, *Sur le théorème
du produit*, J. Théor. Nombres Bordeaux **13** (2001), Thm. 1.1, for a component `𝔭` of both
`Z_a(P)` and `Z_{a+ε}(P)`, relative to a multiprojective height theory
(`MvPolynomial.MultiprojectiveHeight`). As in `MvPolynomial.productTheorem_indexIdeal`, the
generators are the Hasse derivatives `∂_κ P` padded to multidegree `δ` by a monomial; there are
finitely many nonzero ones, and their coefficients are `c · P_ν` with `c = ∏_s C(n_s + κ_s, κ_s)`
at most `2^{|δ|}` (`MvPolynomial.exists_coeff_hasseDeriv_mul_monomial`). So the height of the
family of generators is at most `h(P) + [K : ℚ] |δ| log 2`, which with
`MvPolynomial.productTheorem_height_coeff` and Rémond's Lemma 5.2
(`MvPolynomial.log_sqrt_sum_inv_blockMultinomial_le`) gives the error term
`∑_{j < t} max(h(P) + [K : ℚ] (|δ| log 2 + j log |δ| + |√n|), 0)`, `|√n| = ∑_i √n_i` with `n_i + 1`
the number of variables in block `i`. Here `h(P)` is the height of the tuple of coefficients of
`P`. `MvPolynomial.exists_productTheorem_indexIdeal_height` is the
same bound for the components of Rémond's Cor. 1.1, at `ε / N`.

This is part of Layer Q1.3 of the `QuantitativeSubspace` roadmap.
-/



open Finset

namespace MvPolynomial

variable {σ ι K : Type*} [Field K] [Finite σ] [DecidableEq ι]
  {b : σ → ι} {δ : ι → ℕ} {P : MvPolynomial σ K}

omit [Finite σ] in
/-- The total degree `|ν|` of a monomial of multidegree `δ` is `|δ| = ∑_i δ_i`. -/
theorem sum_eq_sum_of_weight_multiWeight [Fintype σ] [Fintype ι] {ν : σ →₀ ℕ}
    (h : Finsupp.weight (multiWeight b) ν = δ) : ∑ s, ν s = ∑ i, δ i := by
  classical
  rw [← h]
  simp_rw [weight_multiWeight_apply]
  exact (Finset.sum_fiberwise _ _ _).symm

/-- **The coefficients of a padded Hasse derivative.** A nonzero coefficient of
`∂_κ P · X^j` is `c · P_ν` for a natural number `c ≤ 2^{|δ|}`, when `P` has multidegree `δ`. -/
theorem exists_coeff_hasseDeriv_mul_monomial [Fintype ι]
    (hP : IsWeightedHomogeneous (multiWeight b) P δ) (κ j μ : σ →₀ ℕ)
    (h0 : (hasseDeriv κ P * monomial j 1).coeff μ ≠ 0) :
    ∃ ν, ∃ c : ℕ, c ≤ 2 ^ (∑ i, δ i) ∧
      (hasseDeriv κ P * monomial j 1).coeff μ = c * P.coeff ν := by
  classical
  have := Fintype.ofFinite σ
  rw [coeff_mul_monomial'] at h0 ⊢
  split_ifs at h0 ⊢ with hj
  · rw [mul_one, hasseDeriv_coeff] at h0 ⊢
    refine ⟨μ - j + κ, _, ?_, rfl⟩
    have hν := hP (right_ne_zero_of_mul h0)
    rw [← sum_eq_sum_of_weight_multiWeight hν, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod]
    refine (Finset.prod_le_prod fun s _ ↦ ?_).trans
      (Finset.prod_le_prod_of_subset_of_one_le (subset_univ _)
        fun _ _ _ ↦ Nat.one_le_two_pow)
    rw [Finsupp.add_apply]
    exact Nat.choose_le_two_pow _ _
  · exact absurd rfl h0

/-- A nonzero Hasse derivative of a polynomial of multidegree `δ` has `κ_s ≤ δ_{b s}`. -/
theorem le_of_hasseDeriv_ne_zero (hP : IsWeightedHomogeneous (multiWeight b) P δ)
    {κ : σ →₀ ℕ} (h0 : hasseDeriv κ P ≠ 0) (s : σ) : κ s ≤ δ (b s) := by
  classical
  have := Fintype.ofFinite σ
  have h := weight_le_of_hasseDeriv_ne_zero hP h0 (b s)
  rw [weight_multiWeight_apply] at h
  exact (Finset.single_le_sum (f := fun s' ↦ κ s') (fun _ _ ↦ Nat.zero_le _)
    (by simp)).trans h

variable {m : ℕ} {b : σ → Fin m} {δ : Fin m → ℕ}

omit [Finite σ] in
/-- **The padded generators of `Z_a(P)`** (Rémond 2001, proof of Thm. 1.1). For a component `𝔭`
of `Z_a(P)` lying in `Z_{a+ε}(P)`, the padded Hasse derivatives `∂_κ P · X^{κ'}` of weight `≤ a`
form a finite family `R` of polynomials of multidegree `δ` over which `𝔭` is minimal, whose
derivatives of weight `≤ ε` lie in `𝔭` (through the unpadded `R'`), supported in the monomials of
multidegree `δ`, and with coefficients of height at most `h(P) + [K : ℚ] |δ| log 2`. -/
theorem exists_finset_indexIdeal [Fintype σ] [Height.AdmissibleAbsValues K]
    (hb : Function.Surjective b) (hP : IsWeightedHomogeneous (multiWeight b) P δ) {a ε : ℝ}
    {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime]
    (h𝔭a : 𝔭 ∈ (indexIdeal b δ P a).minimalPrimes) (h𝔭ε : indexIdeal b δ P (a + ε) ≤ 𝔭)
    (hne : hilbertPoly b 𝔭 ≠ 0) :
    ∃ (R : Finset (MvPolynomial σ K)) (R' : Set (MvPolynomial σ K)),
      (∀ r ∈ R, IsWeightedHomogeneous (multiWeight b) r δ) ∧
      𝔭 ∈ (Ideal.span (R : Set (MvPolynomial σ K))).minimalPrimes ∧
      Ideal.span (R : Set (MvPolynomial σ K)) ≤ Ideal.span R' ∧
      (∀ Q ∈ R', ∀ κ : σ →₀ ℕ, Finsupp.weight (fun s ↦ ((δ (b s) : ℝ))⁻¹) κ ≤ ε →
        hasseDeriv κ Q ∈ 𝔭) ∧
      (∀ r ∈ R, r.support ⊆ blockMonomials b δ) ∧
      Height.logHeight (coeffTuple R (blockMonomials b δ)) ≤
        Height.logHeight (fun ν : P.support ↦ P.coeff ν) +
          Height.totalWeight K * ((∑ i, δ i : ℕ) * Real.log 2) := by
  classical
  have h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b) :=
    (isWeightedHomogeneous_indexIdeal hP a).of_mem_minimalPrimes h𝔭a
  -- One variable outside `𝔭` in each block.
  choose rep hrep hrep𝔭 using exists_X_notMem_of_hilbertPoly_ne_zero hb h𝔭 hne
  -- The finitely many orders `κ ≤ δ` of weight `≤ a`, and the padded derivatives.
  set D : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun s ↦ δ (b s)
  set κs : Finset (σ →₀ ℕ) :=
    (Finset.Iic D).filter fun κ ↦ Finsupp.weight (fun s ↦ ((δ (b s) : ℝ))⁻¹) κ ≤ a
  set R : Finset (MvPolynomial σ K) :=
    κs.image fun κ ↦ hasseDeriv κ P * monomial (κ.mapDomain fun s ↦ rep (b s)) 1
  set R' : Set (MvPolynomial σ K) := {Q | ∃ κ : σ →₀ ℕ,
    Finsupp.weight (fun s ↦ ((δ (b s) : ℝ))⁻¹) κ ≤ a ∧ hasseDeriv κ P = Q}
  have hmemR : ∀ r ∈ R, ∃ κ ∈ κs,
      hasseDeriv κ P * monomial (κ.mapDomain fun s ↦ rep (b s)) 1 = r := fun r hr ↦
    Finset.mem_image.mp hr
  have hRR' : Ideal.span (R : Set (MvPolynomial σ K)) ≤ Ideal.span R' := by
    refine Ideal.span_le.mpr fun r hr ↦ ?_
    obtain ⟨κ, hκ, rfl⟩ := hmemR r hr
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨κ, (Finset.mem_filter.mp hκ).2, rfl⟩)
  have hR : ∀ r ∈ R, IsWeightedHomogeneous (multiWeight b) r δ := by
    intro r hr
    obtain ⟨κ, -, rfl⟩ := hmemR r hr
    exact isWeightedHomogeneous_hasseDeriv_mul_monomial hrep hP κ
  -- `𝔭` stays minimal over the padded generators: the padding monomials are outside `𝔭`, and
  -- the other derivatives vanish.
  have h𝔭R : 𝔭 ∈ (Ideal.span (R : Set (MvPolynomial σ K))).minimalPrimes := by
    refine ⟨⟨‹_›, hRR'.trans h𝔭a.1.2⟩, fun q ⟨hq, hRq⟩ hq𝔭 ↦ h𝔭a.2 ⟨hq, ?_⟩ hq𝔭⟩
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨κ, hκ, rfl⟩
    by_cases h0 : hasseDeriv κ P = 0
    · rw [h0]
      exact q.zero_mem
    have hκs : κ ∈ κs := Finset.mem_filter.mpr
      ⟨Finset.mem_Iic.mpr fun s ↦ le_of_hasseDeriv_ne_zero hP h0 s, hκ⟩
    have hmem : hasseDeriv κ P * monomial (κ.mapDomain fun s ↦ rep (b s)) 1 ∈ q :=
      hRq (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hκs)))
    refine (hq.mem_or_mem hmem).resolve_right (monomial_one_notMem fun s hs ↦ ?_)
    obtain ⟨s', -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hs)
    exact fun h ↦ hrep𝔭 _ (hq𝔭 h)
  -- The derivatives of order `≤ ε` of the generators of `Z_a(P)` vanish on `Z_{a+ε}(P)`.
  have hI : ∀ Q ∈ R', ∀ κ : σ →₀ ℕ, Finsupp.weight (fun s ↦ ((δ (b s) : ℝ))⁻¹) κ ≤ ε →
      hasseDeriv κ Q ∈ 𝔭 := by
    rintro _ ⟨μ, hμ, rfl⟩ κ hκ
    rw [hasseDeriv_comp]
    refine nsmul_mem (h𝔭ε (hasseDeriv_mem_indexIdeal ?_)) _
    rw [map_add]
    linarith
  have hM : ∀ r ∈ R, r.support ⊆ blockMonomials b δ := fun r hr μ hμ ↦
    mem_blockMonomials.mpr (hR r hr (mem_support_iff.mp hμ))
  -- The height of the generators.
  have hh : Height.logHeight (coeffTuple R (blockMonomials b δ)) ≤
      Height.logHeight (fun ν : P.support ↦ P.coeff ν) +
        Height.totalWeight K * ((∑ i, δ i : ℕ) * Real.log 2) := by
    have h := logHeight_le_of_forall_eq_natCast_mul (x := coeffTuple R (blockMonomials b δ))
      (y := fun ν : P.support ↦ P.coeff ν) (N := 2 ^ (∑ i, δ i)) Nat.one_le_two_pow ?_
    · rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h
    rintro ⟨⟨r, hr⟩, μ⟩ hx
    obtain ⟨κ, -, rfl⟩ := hmemR r hr
    obtain ⟨ν, c, hc, hcoeff⟩ := exists_coeff_hasseDeriv_mul_monomial hP κ _ μ hx
    by_cases hν : P.coeff ν = 0
    · exact absurd (by rw [coeffTuple, hcoeff, hν, mul_zero]) hx
    exact ⟨⟨ν, mem_support_iff.mpr hν⟩, c, hc, hcoeff⟩
  exact ⟨R, R', hR, h𝔭R, hRR', hI, hM, hh⟩

omit [Finite σ] in
/-- **Rémond's product theorem for the zeros of index `a`, with heights** (Rémond 2001, Thm. 1.1).
Under the hypotheses of `MvPolynomial.productTheorem_indexIdeal`, for a multiprojective height
theory `H`: `V(𝔭)` is a component of the product of its projections, of type `β` with
`ε^t d_β(𝔭) ≤ #F ≤ m^t`, and for every `k` with `β_k < n_k`,
`ε^t δ_k h_{β + ε_k}(𝔭) ≤ ∑_l h(ℙ^{n_l}) δ_l #F_l + S · #G_k` with
`S = ∑_{j < t} max(h(P) + [K : ℚ] (|δ| log 2 + j log |δ| + log c(δ)^{1/2}), 0)`,
`h(P)` the height of the coefficients of `P` and `c(δ) = ∑_μ 1/C(δ, μ)` over the monomials of
multidegree `δ`. -/
theorem productTheorem_indexIdeal_height [Fintype σ] [CharZero K] [Height.AdmissibleAbsValues K]
    (hb : Function.Surjective b) (H : MultiprojectiveHeight b) (hδ : ∀ i, 0 < δ i)
    (hP : IsWeightedHomogeneous (multiWeight b) P δ) {a ε : ℝ} (hε : 0 < ε)
    {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime]
    (h𝔭a : 𝔭 ∈ (indexIdeal b δ P a).minimalPrimes) (h𝔭ε : indexIdeal b δ P (a + ε) ≤ 𝔭)
    (hne : hilbertPoly b 𝔭 ≠ 0) {t : ℕ} (ht : 𝔭.height = t) (hanti : Antitone δ)
    (hratio : ∀ i j : Fin m, (i : ℕ) + 1 = j → (m : ℝ) ^ t < ε ^ t * (δ i / δ j)) :
    𝔭 ∈ (Ideal.span {f | f ∈ 𝔭 ∧ ∃ i, f ∈ supported K {s | b s = i}}).minimalPrimes ∧
      ∃ β : Fin m →₀ ℕ, (∀ i, (β i : ℕ∞) + 1 = (varMatroid 𝔭).eRk {s | b s = i}) ∧
        1 ≤ multidegree b 𝔭 β ∧
        ε ^ t * multidegree b 𝔭 β ≤
          #(univ.filter fun f : Fin t → Fin m ↦
            β + ∑ j, Finsupp.single (f j) 1 = bottomType b) ∧
        #(univ.filter fun f : Fin t → Fin m ↦
          β + ∑ j, Finsupp.single (f j) 1 = bottomType b) ≤ m ^ t ∧
        ∀ k, β k < bottomType b k →
          ε ^ t * δ k * H.height 𝔭 (β + Finsupp.single k 1) ≤
            ∑ l, Height.totalWeight K * H.botBound (bottomType b l) * δ l *
                #(univ.filter fun f : Fin t → Fin m ↦ β + Finsupp.single k 1 +
                  ∑ j, Finsupp.single (f j) 1 = bottomType b + Finsupp.single l 1) +
              (∑ j ∈ range t, max (Height.logHeight (fun ν : P.support ↦ P.coeff ν) +
                Height.totalWeight K * ((∑ i, δ i : ℕ) * Real.log 2 +
                  j * Real.log (∑ i, δ i : ℕ) +
                  ∑ i, √((#({s | b s = i} : Finset σ) : ℝ) - 1))) 0) *
                #(univ.filter fun g : Fin (t - 1) → Fin m ↦ β + Finsupp.single k 1 +
                  ∑ j, Finsupp.single (g j) 1 = bottomType b) := by
  classical
  obtain ⟨R, R', hR, h𝔭R, hRR', hI, hM, hh⟩ := exists_finset_indexIdeal hb hP h𝔭a h𝔭ε hne
  have h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b) :=
    (isWeightedHomogeneous_indexIdeal hP a).of_mem_minimalPrimes h𝔭a
  obtain ⟨hmin, β, hrk, hpos, hle, hcount, hheight⟩ := productTheorem_height_coeff hb H hR
    h𝔭R h𝔭 hne ht hδ hε hRR' hI hanti hratio hM
  refine ⟨hmin, β, hrk, hpos, hle, hcount, fun k hk ↦ (hheight k hk).trans ?_⟩
  -- Rémond's Lemma 5.2: `log c(δ)^{1/2} ≤ |√n|`.
  have h52 := mul_le_mul_of_nonneg_left (log_sqrt_sum_inv_blockMultinomial_le b δ)
    (Nat.cast_nonneg (Height.totalWeight K))
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (sum_le_sum fun j _ ↦ max_le_max ?_ le_rfl) (Nat.cast_nonneg _))
  linear_combination hh + h52

omit [Finite σ] in
/-- **Rémond's corollary of the product theorem, with heights** (Rémond 2001, Cor. 1.1). Under
the hypotheses of `MvPolynomial.exists_productTheorem_indexIdeal`, every irreducible subvariety
`V(𝔮)` of `Z_ε(P)` lies in a product `Z = V(𝔭) ≠ ℙ` as there, and the heights of `𝔭` satisfy the
bound of `MvPolynomial.productTheorem_indexIdeal_height` at `ε / N`. -/
theorem exists_productTheorem_indexIdeal_height [Fintype σ] [CharZero K]
    [Height.AdmissibleAbsValues K] (hb : Function.Surjective b) (H : MultiprojectiveHeight b)
    (hδ : ∀ i, 0 < δ i) (hP : IsWeightedHomogeneous (multiWeight b) P δ) (hP0 : P ≠ 0)
    (hanti : Antitone δ) {N : ℕ} (hN : N + m = Nat.card σ) {ε : ℝ} (hε : 0 < ε)
    (hratio : ∀ i j : Fin m, (i : ℕ) + 1 = j → max 1 ((m * N / ε) ^ N) < δ i / δ j)
    {𝔮 : Ideal (MvPolynomial σ K)} [𝔮.IsPrime] (h𝔮 : 𝔮.IsWeightedHomogeneous (multiWeight b))
    (hne : hilbertPoly b 𝔮 ≠ 0) (h𝔮ε : indexIdeal b δ P ε ≤ 𝔮) :
    ∃ (𝔭 : Ideal (MvPolynomial σ K)) (_ : 𝔭.IsPrime), 𝔭 ≤ 𝔮 ∧
      Ideal.span {f | f ∈ 𝔭 ∧ ∃ i, f ∈ supported K {s | b s = i}} ≠ ⊥ ∧
      𝔭 ∈ (Ideal.span {f | f ∈ 𝔭 ∧ ∃ i, f ∈ supported K {s | b s = i}}).minimalPrimes ∧
      ∃ t : ℕ, 𝔭.height = t ∧
        ∃ β : Fin m →₀ ℕ, (∀ i, (β i : ℕ∞) + 1 = (varMatroid 𝔭).eRk {s | b s = i}) ∧
          1 ≤ multidegree b 𝔭 β ∧
          (ε / N) ^ t * multidegree b 𝔭 β ≤
            #(univ.filter fun f : Fin t → Fin m ↦
              β + ∑ j, Finsupp.single (f j) 1 = bottomType b) ∧
          #(univ.filter fun f : Fin t → Fin m ↦
            β + ∑ j, Finsupp.single (f j) 1 = bottomType b) ≤ m ^ t ∧
          ∀ k, β k < bottomType b k →
            (ε / N) ^ t * δ k * H.height 𝔭 (β + Finsupp.single k 1) ≤
              ∑ l, Height.totalWeight K * H.botBound (bottomType b l) * δ l *
                  #(univ.filter fun f : Fin t → Fin m ↦ β + Finsupp.single k 1 +
                    ∑ j, Finsupp.single (f j) 1 = bottomType b + Finsupp.single l 1) +
                (∑ j ∈ range t, max (Height.logHeight (fun ν : P.support ↦ P.coeff ν) +
                  Height.totalWeight K * ((∑ i, δ i : ℕ) * Real.log 2 +
                    j * Real.log (∑ i, δ i : ℕ) +
                    ∑ i, √((#({s | b s = i} : Finset σ) : ℝ) - 1))) 0) *
                  #(univ.filter fun g : Fin (t - 1) → Fin m ↦ β + Finsupp.single k 1 +
                    ∑ j, Finsupp.single (g j) 1 = bottomType b) := by
  obtain ⟨𝔭, h𝔭p, h𝔭𝔮, hne𝔭, hP𝔭, j, h𝔭min, h𝔭next, hε', t, ht, hratio'⟩ :=
    exists_component_indexIdeal hb hP hP0 hN hε hratio h𝔮 hne h𝔮ε
  obtain ⟨hmin, β, hβ, hpos, hdeg, hcardF, hheight⟩ := productTheorem_indexIdeal_height hb H hδ
    hP hε' h𝔭min h𝔭next hne𝔭 ht hanti hratio'
  exact ⟨𝔭, h𝔭p, h𝔭𝔮, span_traces_ne_bot hP0 hP𝔭 hmin, hmin, t, ht, β, hβ, hpos, hdeg, hcardF,
    hheight⟩

end MvPolynomial

end
end IntervalSource70

-- Upstream file QuantitativeSubspace/RothLemma.lean
section IntervalSource71
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.


/-!
# Evertse's Roth lemma (Evertse 1995, Thm. 3 and §5)

J.-H. Evertse, *An explicit version of Faltings' Product theorem and an improvement of Roth's
lemma*, Acta Arith. **73** (1995), Thm. 3: on `(ℙ¹)^m`, if `δ_i / δ_{i+1}` is large compared with
`1/ε` (not with `(1/ε)^m`, as in the product theorem), a polynomial of multidegree `δ` cannot
vanish to index `ε` at a point `P` all of whose coordinates `P_k` have large height.

* `MvPolynomial.exists_eRk_lt_and_mul_height_le`: the sharper product theorem behind it, for any
  blocks. Under the hypotheses of Rémond's product theorem (`MvPolynomial.productTheorem_height`)
  with `t ≥ 1`, but the ratio condition `δ_i / δ_{i+1} > m / ε` in place of `(m / ε)^t`, some
  projection `Z_k` of `V(𝔭)` to `ℙ^{n_k}` is not onto, and the height bound holds in the type `β`
  of a transcendence basis adapted to the first blocks.
  `MvPolynomial.exists_eRk_lt_and_mul_height_le_indexIdeal` is the same for the zeros of index
  `a`, with Rémond's error term.
* `MvPolynomial.exists_mul_logHeight_le`: Evertse's Roth lemma. If `δ_i / δ_{i+1} > m² / ε` and
  `F` vanishes to index `ε` at `P` (`MvPolynomial.indexIdeal_le_pointIdeal_iff`), some `k` has
  `δ_k h(P_k) ≤ max(1, m²/ε)^m ([K : ℚ] h(ℙ¹) |δ| + m (h(F) + [K : ℚ] (|δ| log 2 +
  m log |δ| + m)))`. Evertse's condition is `δ_i / δ_{i+1} ≥ 2m³/ε`, and his bound is
  `δ_k h(P_k) ≤ (3m³/ε)^m (|δ| + h(F))` in absolute heights.

The proof of the sharper product theorem compares two transcendence bases of `K[X]/𝔭` made of
variables, `T` adapted to the last blocks (which carries the multiplicity estimate) and `T'`
adapted to the first blocks (whose type `β` has `d_β(𝔭) ≥ 1`), as in
`MvPolynomial.productTheorem_of_basis`. With the cut excesses
`G_k = r(P_k) + r(σ \ P_k) - r(σ) ≥ 0`, `P_k = {s | b s < k}`, Abel summation gives
`∑_i (c_i - c'_i) log δ_i = ∑_k G_{k+1} log (δ_k / δ_{k+1})`, `c_i` and `c'_i` the numbers of
variables of block `i` outside `T` and `T'`. Rémond uses only that one `G_k` is positive when
`V(𝔭)` is not a product. Evertse's Lemma 11 is, in the algebraic matroid of the variables, the
bound `∑_k G_k ≥ ∑_i r(B_i) - r(σ)` (`MvPolynomial.exists_cutExcess`), by submodularity of the
rank: when every projection is onto, `∑_k G_k ≥ codim V(𝔭) = t`, and then
`δ_i / δ_{i+1} > m / ε` already contradicts `ε^t ∏ δ_i^{c_i} ≤ m^t ∏ δ_i^{c'_i}`. Evertse proves
Lemma 11 for `(ℙ¹)^m` with tangent spaces at smooth points.

The Roth lemma then follows Evertse's §5. Descend along `Z_0 ⊇ Z_{ε/m} ⊇ ⋯ ⊇ Z_ε` to a component
`V(𝔭) ∋ P` of two consecutive ones (`MvPolynomial.exists_minimalPrimes_indexIdeal_le` below the
point ideal `MvPolynomial.pointIdeal b P`). A projection of `V(𝔭)` to a factor `ℙ¹` is a point,
hence `P_k` (`MvPolynomial.sub_mem_of_eRk_le_one`), and the point bound (L) of the height theory
(`MvPolynomial.MultiprojectiveHeight.logHeight_mul_le_cycleHeight`) gives
`h(P_k) ≤ d_β(𝔭) h(P_k) ≤ h_{β + ε_k}(𝔭)`.

This is Layer Q1.4 of the `QuantitativeSubspace` roadmap.
-/



open Finset

namespace MvPolynomial

section Abel

/-- **Summation by parts** with `G 0 = 0`. -/
theorem sum_range_sub_mul_eq (G L : ℕ → ℝ) (hG : G 0 = 0) (n : ℕ) :
    ∑ i ∈ range n, (G (i + 1) - G i) * L i =
      G n * L n + ∑ i ∈ range n, G (i + 1) * (L i - L (i + 1)) := by
  induction n with
  | zero => simp [hG]
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    ring

/-- If nonnegative weights `G_i` sum to at least `t ≥ 1`, and `g_i ≥ 0` exceeds `C` wherever
`G_i ≠ 0`, then `t C < ∑_i G_i g_i`. -/
theorem mul_lt_sum_mul {n t : ℕ} {G g : ℕ → ℝ} {C : ℝ} (hG : ∀ i ∈ range n, 0 ≤ G i)
    (hg : ∀ i ∈ range n, G i ≠ 0 → C < g i) (hg0 : ∀ i ∈ range n, 0 ≤ g i) (ht : 1 ≤ t)
    (hsum : (t : ℝ) ≤ ∑ i ∈ range n, G i) : t * C < ∑ i ∈ range n, G i * g i := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  rcases lt_or_ge C 0 with hC | hC
  · calc (t : ℝ) * C < 0 := mul_neg_of_pos_of_neg (by linarith) hC
      _ ≤ _ := sum_nonneg fun i hi ↦ mul_nonneg (hG i hi) (hg0 i hi)
  obtain ⟨i, hi, hGi⟩ : ∃ i ∈ range n, G i ≠ 0 := by
    by_contra h
    push Not at h
    rw [sum_eq_zero h] at hsum
    linarith
  calc (t : ℝ) * C ≤ (∑ i ∈ range n, G i) * C := mul_le_mul_of_nonneg_right hsum hC
    _ = ∑ i ∈ range n, G i * C := sum_mul _ _ _
    _ < ∑ i ∈ range n, G i * g i := by
      refine sum_lt_sum (fun j hj ↦ ?_) ⟨i, hi, ?_⟩
      · by_cases h0 : G j = 0
        · simp [h0]
        exact mul_le_mul_of_nonneg_left (hg j hj h0).le (hG j hj)
      · exact mul_lt_mul_of_pos_left (hg i hi hGi) (lt_of_le_of_ne (hG i hi) (Ne.symm hGi))

end Abel

section Cut

variable {σ K : Type*} [Field K] [Fintype σ] {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime]
  {m : ℕ} {b : σ → Fin m}

omit [Fintype σ] in
theorem card_filter_lt_add_one (S : Finset σ) (i : Fin m) :
    #(S.filter fun s ↦ (b s : ℕ) < i + 1) =
      #(S.filter fun s ↦ (b s : ℕ) < i) + #(S.filter (b · = i)) := by
  classical
  rw [← card_union_of_disjoint]
  · congr 1
    ext s
    simp only [mem_filter, mem_union, ← and_or_left, Fin.ext_iff, Nat.lt_add_one_iff_lt_or_eq]
  · rw [disjoint_filter]
    intro s _ h1 h2
    rw [Fin.ext_iff] at h2
    omega

/-- **The cut excesses** (Evertse 1995, Lemma 11). Let `T` be a transcendence basis of `K[X]/𝔭`
made of variables, adapted to the last blocks, meeting every block, with `t + |T| = |σ|`. There is
such a basis `T'` adapted to the first blocks and a function `G ≥ 0` with `G 0 = G m = 0` such
that `c_i - c'_i = G (i + 1) - G i`, `c_i`, `c'_i` the numbers of variables of block `i` outside
`T`, `T'`; and if every projection of `V(𝔭)` is onto, i.e. every block has full rank, then
`t ≤ ∑_{i < m} G (i + 1)`. -/
theorem exists_cutExcess [Finite σ] (hb : Function.Surjective b)
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b)) (hne : hilbertPoly b 𝔭 ≠ 0) {T : Finset σ}
    (hB : IsTranscendenceBasis K (fun t : (T : Set σ) ↦ Ideal.Quotient.mk 𝔭 (X (t : σ))))
    (hadapt : ∀ s ∉ T, IsAlgebraic (Algebra.adjoin K
      ((fun t ↦ Ideal.Quotient.mk 𝔭 (X t)) '' {t | t ∈ T ∧ b s ≤ b t}))
        (Ideal.Quotient.mk 𝔭 (X s))) {t : ℕ} (hcard : t + #T = Nat.card σ) :
    ∃ T' : Finset σ,
      IsTranscendenceBasis K (fun t : (T' : Set σ) ↦ Ideal.Quotient.mk 𝔭 (X (t : σ))) ∧
      (∀ i, ∃ s ∈ T', b s = i) ∧ t + #T' = Nat.card σ ∧
      ∃ G : ℕ → ℝ, G 0 = 0 ∧ G m = 0 ∧ (∀ k, 0 ≤ G k) ∧
        (∀ i : Fin m, ({s | s ∉ T ∧ b s = i}.ncard : ℝ) - {s | s ∉ T' ∧ b s = i}.ncard =
          G (i + 1) - G i) ∧
        ((∀ i, (#(univ.filter (b · = i)) : ℕ∞) ≤ (varMatroid 𝔭).eRk {s | b s = i}) →
          (t : ℝ) ≤ ∑ i ∈ range m, G (i + 1)) := by
  classical
  obtain ⟨T', hB', hTb', hTT', hrT, hP, hQ⟩ := exists_isTranscendenceBasis_cuts hb h𝔭 hne hB hadapt
  set N := varMatroid 𝔭
  set p' : ℕ → ℕ := fun k ↦ #(T'.filter fun s ↦ (b s : ℕ) < k)
  set p : ℕ → ℕ := fun k ↦ #(T.filter fun s ↦ (b s : ℕ) < k)
  have hsplit : ∀ (S : Finset σ) (k : ℕ),
      #(S.filter fun s ↦ k ≤ (b s : ℕ)) + #(S.filter fun s ↦ (b s : ℕ) < k) = #S := by
    intro S k
    rw [add_comm]
    have := Finset.card_filter_add_card_filter_not (s := S) (fun s ↦ (b s : ℕ) < k)
    simpa only [not_lt] using this
  have hall : ∀ (S : Finset σ), S.filter (fun s ↦ (b s : ℕ) < m) = S := fun S ↦
    Finset.filter_true_of_mem fun s _ ↦ (b s).2
  have hnone : ∀ (S : Finset σ), S.filter (fun s ↦ (b s : ℕ) < 0) = ∅ := fun S ↦
    Finset.filter_false_of_mem fun s _ ↦ Nat.not_lt_zero _
  -- `p k ≤ p' k`: the cut ranks are subadditive.
  have hsub : ∀ k : ℕ, p k ≤ p' k := by
    intro k
    have h := N.eRk_union_le_eRk_add_eRk {s | (b s : ℕ) < k} {s | k ≤ (b s : ℕ)}
    have hU' : {s | (b s : ℕ) < k} ∪ {s | k ≤ (b s : ℕ)} = Set.univ := by
      ext s
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      omega
    rw [hU', hrT, hP, hQ] at h
    have h' : #T ≤ p' k + #(T.filter fun s ↦ k ≤ (b s : ℕ)) := by exact_mod_cast h
    have := hsplit T k
    simp only [p, p'] at h' ⊢
    omega
  set G : ℕ → ℝ := fun k ↦ (p' k : ℝ) - p k
  have hcount : ∀ (S : Finset σ) (i : Fin m),
      ({s | s ∉ S ∧ b s = i}.ncard : ℝ) = #(univ.filter (b · = i)) -
        ((#(S.filter fun s ↦ (b s : ℕ) < i + 1) : ℝ) - #(S.filter fun s ↦ (b s : ℕ) < i)) := by
    intro S i
    have h1 := ncard_notMem_add_card_filter b S i
    have h2 := card_filter_lt_add_one (b := b) S i
    rw [h2, Nat.cast_add, ← h1, Nat.cast_add]
    ring
  refine ⟨T', hB', hTb', by rw [hTT']; exact hcard, G, ?_, ?_, fun k ↦ ?_, fun i ↦ ?_,
    fun hfull ↦ ?_⟩
  · simp [G, p, p']
  · simp only [G, p, p', hall, hTT', sub_self]
  · simp only [G, sub_nonneg, Nat.cast_le]
    exact hsub k
  · rw [hcount T i, hcount T' i]
    simp only [G, p, p']
    ring
  -- Every block has full rank: `|B_i| + p i ≤ p' (i + 1)` by submodularity.
  have hblock : ∀ i : Fin m, #(univ.filter (b · = i)) + p i ≤ p' (i + 1) := by
    intro i
    have h := N.eRk_inter_add_eRk_union_le {s | (b s : ℕ) < i + 1} {s | (i : ℕ) ≤ b s}
    have hI : {s | (b s : ℕ) < i + 1} ∩ {s | (i : ℕ) ≤ b s} = {s | b s = i} := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.ext_iff]
      omega
    have hU' : {s | (b s : ℕ) < i + 1} ∪ {s | (i : ℕ) ≤ b s} = Set.univ := by
      ext s
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      omega
    rw [hI, hU', hrT, hP, hQ] at h
    have h' : #(univ.filter (b · = i)) + #T ≤
        p' (i + 1) + #(T.filter fun s ↦ (i : ℕ) ≤ (b s : ℕ)) := by
      have := (add_le_add (hfull i) le_rfl).trans h
      exact_mod_cast this
    have := hsplit T i
    simp only [p, p'] at h' ⊢
    omega
  have hsum : (Fintype.card σ : ℝ) + ∑ i ∈ range m, (p i : ℝ) ≤
      ∑ i ∈ range m, (p' (i + 1) : ℝ) := by
    have hfib : ∑ i : Fin m, #(univ.filter (b · = i)) = Fintype.card σ :=
      (Finset.card_eq_sum_card_fiberwise fun s _ ↦ mem_univ (b s)).symm
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (p i : ℝ)),
      ← Fin.sum_univ_eq_sum_range (fun i ↦ (p' (i + 1) : ℝ)), ← hfib, Nat.cast_sum,
      ← sum_add_distrib]
    exact sum_le_sum fun i _ ↦ by exact_mod_cast hblock i
  have htel : ∑ i ∈ range m, ((p (i + 1) : ℝ) - p i) = #T := by
    rw [sum_range_sub (fun i ↦ (p i : ℝ))]
    simp [p]
  have hcardR : (t : ℝ) + #T = Fintype.card σ := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast hcard
  have : ∑ i ∈ range m, G (i + 1) = ∑ i ∈ range m, (p' (i + 1) : ℝ) -
      ∑ i ∈ range m, (p i : ℝ) - ∑ i ∈ range m, ((p (i + 1) : ℝ) - p i) := by
    simp only [G, sum_sub_distrib]
    ring
  rw [this, htel]
  linarith

/-- **Evertse's sharper product theorem** (Evertse 1995, §5, Lemma 11 and p. 246, for any
blocks). Under the hypotheses of `MvPolynomial.productTheorem_height`, with `t ≥ 1` and the ratio
condition `δ_i / δ_{i+1} > m / ε` in place of `(m / ε)^t`: for the type `β` of a transcendence
basis adapted to the first blocks, `d_β(𝔭) ≥ 1` and `β_i + 1 ≤ r(B_i)` (`β_i ≤ dim Z_i`); some
block `k` has `r(B_k) < n_k + 1`, i.e. the projection `Z_k` of `V(𝔭)` to `ℙ^{n_k}` is not onto;
and for every `k`,
`ε^t δ_k h_{β + ε_k}(𝔭) ≤ ∑_l h(ℙ^{n_l}) δ_l #F_l + (∑_{j < t} max(B(|δ|^j), 0)) #G_k`
with `F_l`, `G_k` as in `MvPolynomial.productTheorem_height`. -/
theorem exists_eRk_lt_and_mul_height_le [CharZero K] [Height.AdmissibleAbsValues K]
    (hb : Function.Surjective b) (H : MultiprojectiveHeight b)
    {δ : Fin m → ℕ}
    {R : Finset (MvPolynomial σ K)} (hR : ∀ r ∈ R, IsWeightedHomogeneous (multiWeight b) r δ)
    (h𝔭R : 𝔭 ∈ (Ideal.span (R : Set (MvPolynomial σ K))).minimalPrimes)
    (h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b)) (hne : hilbertPoly b 𝔭 ≠ 0) {t : ℕ}
    (ht : 𝔭.height = t) (ht1 : 1 ≤ t) (hδ : ∀ i, 0 < δ i) {ε : ℝ} (hε : 0 < ε)
    {R' : Set (MvPolynomial σ K)} (hRR' : Ideal.span (R : Set (MvPolynomial σ K)) ≤ Ideal.span R')
    (hI : ∀ P ∈ R', ∀ κ : σ →₀ ℕ, Finsupp.weight (fun s ↦ ((δ (b s) : ℝ))⁻¹) κ ≤ ε →
      hasseDeriv κ P ∈ 𝔭)
    (hanti : Antitone δ) (hratio : ∀ i j : Fin m, (i : ℕ) + 1 = j → (m : ℝ) < ε * (δ i / δ j))
    {B : ℕ → ℝ} (hBmono : Monotone B)
    (hRB : ∀ a : MvPolynomial σ K → ℕ, ∑ r ∈ R, a r • r ≠ 0 →
      bombieriLogHeight b (∑ r ∈ R, a r • r) ≤ B (∑ r ∈ R, a r)) :
    ∃ β : Fin m →₀ ℕ, (hilbertPoly b 𝔭).totalDegree = β.degree ∧ 1 ≤ multidegree b 𝔭 β ∧
      (∀ i, (β i : ℕ∞) + 1 ≤ (varMatroid 𝔭).eRk {s | b s = i}) ∧
      (∃ k, (varMatroid 𝔭).eRk {s | b s = k} < #(univ.filter (b · = k))) ∧
      ∀ k, ε ^ t * δ k * H.height 𝔭 (β + Finsupp.single k 1) ≤
        ∑ l, Height.totalWeight K * H.botBound (bottomType b l) * δ l *
            #(univ.filter fun f : Fin t → Fin m ↦ β + Finsupp.single k 1 +
              ∑ j, Finsupp.single (f j) 1 = bottomType b + Finsupp.single l 1) +
          (∑ j ∈ range t, max (B ((∑ i, δ i) ^ j)) 0) *
            #(univ.filter fun g : Fin (t - 1) → Fin m ↦ β + Finsupp.single k 1 +
              ∑ j, Finsupp.single (g j) 1 = bottomType b) := by
  classical
  obtain ⟨T, hB, hadapt, hTb, hcard, hineq, P, hPa, hh⟩ :=
    prod_pow_mul_pow_mul_height_le hb H hR h𝔭R h𝔭 hne ht hδ hε hRR' hI
  obtain ⟨T', hB', hTb', hcard', G, hG0, hGm, hGnn, hcc, hfull⟩ :=
    exists_cutExcess hb h𝔭 hne hB hadapt hcard
  set β := coneType b T'
  obtain ⟨hdeg, hpos⟩ := totalDegree_hilbertPoly_eq_and_one_le_multidegree hb h𝔭 hB' hTb'
  have hβdeg : β.degree = _ := (degree_coneType_eq_sub hb hTb' hcard').1
  have hδR : ∀ i, (0 : ℝ) < δ i := fun i ↦ Nat.cast_pos.mpr (hδ i)
  have hPpos : ∀ c : Fin m → ℕ, 0 < ∏ i, (δ i : ℝ) ^ c i :=
    fun c ↦ Finset.prod_pos fun i _ ↦ pow_pos (hδR i) _
  have hlogP : ∀ c : Fin m → ℕ,
      Real.log (∏ i, (δ i : ℝ) ^ c i) = ∑ i, (c i : ℝ) * Real.log (δ i) := by
    intro c
    rw [Real.log_prod fun i _ ↦ (pow_pos (hδR i) _).ne']
    simp only [Real.log_pow]
  set Pc := ∏ i, (δ i : ℝ) ^ {s | s ∉ T ∧ b s = i}.ncard
  set Pc' := ∏ i, (δ i : ℝ) ^ {s | s ∉ T' ∧ b s = i}.ncard
  -- Abel summation: `∑_i (c_i - c'_i) log δ_i = ∑_{i < m} G (i + 1) (L i - L (i + 1))`.
  set L : ℕ → ℝ := fun j ↦ if h : j < m then Real.log (δ ⟨j, h⟩) else 0
  have habel : Real.log Pc - Real.log Pc' = ∑ i ∈ range m, G (i + 1) * (L i - L (i + 1)) := by
    have h := sum_range_sub_mul_eq G L hG0 m
    rw [hGm, zero_mul, zero_add] at h
    rw [hlogP, hlogP, ← sum_sub_distrib, ← h,
      ← Fin.sum_univ_eq_sum_range (fun i ↦ (G (i + 1) - G i) * L i)]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sub_mul, hcc i]
    simp [L, i.2]
  have hgap0 : ∀ i ∈ range m, 0 ≤ L i - L (i + 1) := by
    intro i hi
    rw [mem_range] at hi
    by_cases hi' : i + 1 < m
    · simp only [L, hi, hi', ↓reduceDIte, sub_nonneg]
      exact Real.log_le_log (hδR _) (by exact_mod_cast hanti (Fin.mk_le_mk.mpr (Nat.le_succ i)))
    · simp only [L, hi, hi', ↓reduceDIte, sub_zero]
      exact Real.log_natCast_nonneg _
  have hPcPc' : Pc' ≤ Pc := by
    rw [← Real.log_le_log_iff (hPpos _) (hPpos _), ← sub_nonneg, habel]
    exact sum_nonneg fun i hi ↦ mul_nonneg (hGnn _) (hgap0 i hi)
  refine ⟨β, hdeg, hpos, fun i ↦ ?_, ?_, fun k ↦ ?_⟩
  · -- `β_i + 1 = |T' ∩ B_i| ≤ r(B_i)`.
    have hind : (varMatroid 𝔭).Indep (T'.filter (b · = i) : Set σ) :=
      varMatroid_indep_iff.mpr (AlgebraicIndepOn.mono hB'.1 fun s hs ↦ (mem_filter.mp hs).1)
    have hle := hind.encard_le_eRk_of_subset (X := {s | b s = i})
      fun s hs ↦ (mem_filter.mp hs).2
    rw [Set.encard_coe_eq_coe_finsetCard] at hle
    obtain ⟨s, hs, hsi⟩ := hTb' i
    have hc : 0 < #(T'.filter (b · = i)) := card_pos.mpr ⟨s, mem_filter.mpr ⟨hs, hsi⟩⟩
    have hβi' : β i = #(T'.filter (b · = i)) - 1 := by simp [β, coneType]
    have hβi : β i + 1 = #(T'.filter (b · = i)) := by omega
    rw [← Nat.cast_one, ← Nat.cast_add, hβi]
    exact hle
  · -- Some projection is not onto.
    by_contra hcon
    push Not at hcon
    have htG := hfull hcon
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp only [range_zero, sum_empty] at htG
      have : (1 : ℝ) ≤ t := by exact_mod_cast ht1
      linarith
    have h' := hineq β hβdeg.ge
    rw [sum_prod_eq_card_mul_prod_pow b hTb' δ] at h'
    have hF : (#(univ.filter fun f : Fin t → Fin m ↦
        β + ∑ j, Finsupp.single (f j) 1 = bottomType b) : ℝ) ≤ (m : ℝ) ^ t := by
      have : #(univ.filter fun f : Fin t → Fin m ↦
          β + ∑ j, Finsupp.single (f j) 1 = bottomType b) ≤ m ^ t :=
        (Finset.card_filter_le _ _).trans (by simp)
      exact_mod_cast this
    have hd : (1 : ℝ) ≤ multidegree b 𝔭 β := by exact_mod_cast hpos
    have h2 : Pc * ε ^ t ≤ (m : ℝ) ^ t * Pc' :=
      calc Pc * ε ^ t ≤ Pc * ε ^ t * multidegree b 𝔭 β :=
            le_mul_of_one_le_right (mul_pos (hPpos _) (pow_pos hε t)).le hd
        _ ≤ _ := h'
        _ ≤ _ := mul_le_mul_of_nonneg_right hF (hPpos _).le
    have hlog := Real.log_le_log (mul_pos (hPpos _) (pow_pos hε t)) h2
    rw [Real.log_mul (hPpos _).ne' (pow_pos hε t).ne',
      Real.log_mul (pow_pos (Nat.cast_pos.mpr hm) t).ne' (hPpos _).ne', Real.log_pow,
      Real.log_pow] at hlog
    have hlt := mul_lt_sum_mul (n := m) (G := fun i ↦ G (i + 1)) (g := fun i ↦ L i - L (i + 1))
      (C := Real.log m - Real.log ε) (fun i _ ↦ hGnn _) (fun i hi hGi ↦ ?_) hgap0 ht1 htG
    · have := habel
      linarith
    rw [mem_range] at hi
    have hi' : i + 1 < m := by
      by_contra h
      exact hGi (by rw [show i + 1 = m by omega, hGm])
    have hr := hratio ⟨i, hi⟩ ⟨i + 1, hi'⟩ rfl
    simp only [L, hi, hi', ↓reduceDIte]
    rw [← Real.log_div (hδR _).ne' (hδR _).ne', ← Real.log_div (Nat.cast_pos.mpr hm).ne' hε.ne']
    refine Real.log_lt_log (div_pos (Nat.cast_pos.mpr hm) hε) ?_
    rwa [div_lt_iff₀ hε, mul_comm]
  · -- The height bound in the type `β + ε_k`.
    have hS : ∑ j, max (bombieriLogHeight b (P j)) 0 ≤
        ∑ j ∈ range t, max (B ((∑ i, δ i) ^ j)) 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      obtain ⟨a, ha, hPj⟩ := hPa j
      rw [hPj]
      by_cases h0 : ∑ r ∈ R, a r • r = 0
      · rw [h0, bombieriLogHeight_zero, max_self]
        exact le_max_right _ _
      exact max_le_max ((hRB a h0).trans (hBmono ha)) le_rfl
    have hmain := hh (β + Finsupp.single k 1) (by
      simp only [map_add, Finsupp.degree_single, hβdeg])
    have hmul := (mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg (δ k))).trans
      (mul_bezoutSum_add_le hb H hδ hTb' hcard' k _)
    have hh0 : 0 ≤ H.height 𝔭 (β + Finsupp.single k 1) :=
      H.height_nonneg 𝔭 inferInstance h𝔭 hne _
    set X := ∑ l, Height.totalWeight K * H.botBound (bottomType b l) * δ l *
      #(univ.filter fun f : Fin t → Fin m ↦ β + Finsupp.single k 1 +
        ∑ j, Finsupp.single (f j) 1 = bottomType b + Finsupp.single l 1)
    set Gk := (#(univ.filter fun g : Fin (t - 1) → Fin m ↦ β + Finsupp.single k 1 +
      ∑ j, Finsupp.single (g j) 1 = bottomType b) : ℝ)
    have hY : X + (∑ j, max (bombieriLogHeight b (P j)) 0) * Gk ≤
        X + (∑ j ∈ range t, max (B ((∑ i, δ i) ^ j)) 0) * Gk :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hS (Nat.cast_nonneg _))
    have hlhs : 0 ≤ (δ k : ℝ) * (Pc * ε ^ t * H.height 𝔭 (β + Finsupp.single k 1)) := by
      have := hPpos (fun i ↦ {s | s ∉ T ∧ b s = i}.ncard)
      positivity
    have hYnn : 0 ≤ X + (∑ j ∈ range t, max (B ((∑ i, δ i) ^ j)) 0) * Gk := by
      have h1 := hlhs.trans hmul
      have h2 := nonneg_of_mul_nonneg_right h1 (hPpos _)
      exact h2.trans hY
    refine le_of_mul_le_mul_left ?_ (hPpos (fun i ↦ {s | s ∉ T ∧ b s = i}.ncard))
    calc Pc * (ε ^ t * δ k * H.height 𝔭 (β + Finsupp.single k 1))
        = δ k * (Pc * ε ^ t * H.height 𝔭 (β + Finsupp.single k 1)) := by ring
      _ ≤ Pc' * (X + (∑ j, max (bombieriLogHeight b (P j)) 0) * Gk) := hmul
      _ ≤ Pc' * (X + (∑ j ∈ range t, max (B ((∑ i, δ i) ^ j)) 0) * Gk) :=
        mul_le_mul_of_nonneg_left hY (hPpos _).le
      _ ≤ Pc * (X + (∑ j ∈ range t, max (B ((∑ i, δ i) ^ j)) 0) * Gk) :=
        mul_le_mul_of_nonneg_right hPcPc' hYnn

end Cut

section Index

variable {σ K : Type*} [Field K] [Fintype σ] {m : ℕ} {b : σ → Fin m}

/-- **Evertse's sharper product theorem for the zeros of index `a`** (Evertse 1995, §5). Let `𝔭`,
of height `t ≥ 1`, be a component of both `Z_a(F)` and `Z_{a+ε}(F)`, `F` of multidegree `δ`, `δ`
decreasing with `δ_i / δ_{i+1} > m / ε`. Then for the type `β` of a transcendence basis adapted
to the first blocks, `d_β(𝔭) ≥ 1`, some projection `Z_k` of `V(𝔭)` is not onto, and for every `k`
`ε^t δ_k h_{β + ε_k}(𝔭) ≤ ∑_l h(ℙ^{n_l}) δ_l #F_l + S · #G_k` with Rémond's
`S = ∑_{j < t} max(h(F) + [K : ℚ] (|δ| log 2 + j log |δ| + |√n|), 0)`, as in
`MvPolynomial.productTheorem_indexIdeal_height`. -/
theorem exists_eRk_lt_and_mul_height_le_indexIdeal [CharZero K] [Height.AdmissibleAbsValues K]
    (hb : Function.Surjective b) (H : MultiprojectiveHeight b) {δ : Fin m → ℕ} (hδ : ∀ i, 0 < δ i)
    {F : MvPolynomial σ K} (hF : IsWeightedHomogeneous (multiWeight b) F δ) {a ε : ℝ}
    (hε : 0 < ε) {𝔭 : Ideal (MvPolynomial σ K)} [𝔭.IsPrime]
    (h𝔭a : 𝔭 ∈ (indexIdeal b δ F a).minimalPrimes) (h𝔭ε : indexIdeal b δ F (a + ε) ≤ 𝔭)
    (hne : hilbertPoly b 𝔭 ≠ 0) {t : ℕ} (ht : 𝔭.height = t) (ht1 : 1 ≤ t) (hanti : Antitone δ)
    (hratio : ∀ i j : Fin m, (i : ℕ) + 1 = j → (m : ℝ) < ε * (δ i / δ j)) :
    ∃ β : Fin m →₀ ℕ, (hilbertPoly b 𝔭).totalDegree = β.degree ∧ 1 ≤ multidegree b 𝔭 β ∧
      (∀ i, (β i : ℕ∞) + 1 ≤ (varMatroid 𝔭).eRk {s | b s = i}) ∧
      (∃ k, (varMatroid 𝔭).eRk {s | b s = k} < #(univ.filter (b · = k))) ∧
      ∀ k, ε ^ t * δ k * H.height 𝔭 (β + Finsupp.single k 1) ≤
        ∑ l, Height.totalWeight K * H.botBound (bottomType b l) * δ l *
            #(univ.filter fun f : Fin t → Fin m ↦ β + Finsupp.single k 1 +
              ∑ j, Finsupp.single (f j) 1 = bottomType b + Finsupp.single l 1) +
          (∑ j ∈ range t, max (Height.logHeight (fun ν : F.support ↦ F.coeff ν) +
            Height.totalWeight K * ((∑ i, δ i : ℕ) * Real.log 2 +
              j * Real.log (∑ i, δ i : ℕ) +
              ∑ i, √((#({s | b s = i} : Finset σ) : ℝ) - 1))) 0) *
            #(univ.filter fun g : Fin (t - 1) → Fin m ↦ β + Finsupp.single k 1 +
              ∑ j, Finsupp.single (g j) 1 = bottomType b) := by
  classical
  obtain ⟨R, R', hR, h𝔭R, hRR', hI, hM, hh⟩ := exists_finset_indexIdeal hb hF h𝔭a h𝔭ε hne
  have h𝔭 : 𝔭.IsWeightedHomogeneous (multiWeight b) :=
    (isWeightedHomogeneous_indexIdeal hF a).of_mem_minimalPrimes h𝔭a
  have hmono : Monotone fun n : ℕ ↦ Height.logHeight (coeffTuple R (blockMonomials b δ)) +
      Height.totalWeight K * (Real.log n +
        Real.log √(∑ μ ∈ blockMonomials b δ, 1 / (blockMultinomial b μ : ℝ))) := by
    intro n n' hn
    have hlog : Real.log n ≤ Real.log n' := by
      rcases n.eq_zero_or_pos with rfl | hn0
      · simpa using Real.log_natCast_nonneg n'
      · exact Real.log_le_log (Nat.cast_pos.mpr hn0) (Nat.cast_le.mpr hn)
    dsimp only
    gcongr
  obtain ⟨β, hdeg, hpos, hrk, hk, hheight⟩ := exists_eRk_lt_and_mul_height_le hb H hR h𝔭R h𝔭
    hne ht ht1 hδ hε hRR' hI hanti hratio hmono fun a ha ↦ by
      rw [Nat.cast_sum]
      exact bombieriLogHeight_sum_nsmul_le b hM a ha
  refine ⟨β, hdeg, hpos, hrk, hk, fun k ↦ (hheight k).trans ?_⟩
  -- Rémond's Lemma 5.2: `log c(δ)^{1/2} ≤ |√n|`.
  have h52 := mul_le_mul_of_nonneg_left (log_sqrt_sum_inv_blockMultinomial_le b δ)
    (Nat.cast_nonneg (Height.totalWeight K))
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (sum_le_sum fun j _ ↦ max_le_max ?_ le_rfl) (Nat.cast_nonneg _))
  rw [Nat.cast_pow, Real.log_pow]
  linear_combination hh + h52


omit [Fintype σ] in
/-- **The index at a point.** `F` vanishes to index `a` at `P`, i.e. `P ∈ Z_a(F)`, iff every Hasse
derivative `∂_κ F` with `∑_s κ_s / δ_{b s} ≤ a` vanishes at `P`. -/
theorem indexIdeal_le_pointIdeal_iff [Finite σ] {δ : Fin m → ℕ} {F : MvPolynomial σ K}
    (hF : IsWeightedHomogeneous (multiWeight b) F δ) {a : ℝ} {P : σ → K} :
    indexIdeal b δ F a ≤ pointIdeal b P ↔
      ∀ κ : σ →₀ ℕ, Finsupp.weight (fun s ↦ ((δ (b s) : ℝ))⁻¹) κ ≤ a →
        eval P (hasseDeriv κ F) = 0 := by
  classical
  have hhom : ∀ κ : σ →₀ ℕ, IsWeightedHomogeneous (multiWeight b) (hasseDeriv κ F)
      ⇑(Finsupp.equivFunOnFinite.symm (δ - Finsupp.weight (multiWeight b) κ)) := fun κ ↦ by
    rw [Finsupp.coe_equivFunOnFinite_symm]
    exact isWeightedHomogeneous_hasseDeriv hF κ
  constructor
  · intro h κ hκ
    exact (mem_pointIdeal_iff (hhom κ)).mp (h (hasseDeriv_mem_indexIdeal hκ))
  · intro h
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨κ, hκ, rfl⟩
    exact (mem_pointIdeal_iff (hhom κ)).mpr (h κ hκ)

/-- **Evertse's Roth lemma** (Evertse 1995, Thm. 3, with Rémond's heights and a better ratio
condition). Let the `2m` variables be in `m` blocks of two, i.e. work on `(ℙ¹)^m`, let `F ≠ 0` be
multihomogeneous of multidegree `δ`, `δ` decreasing with `δ_i / δ_{i+1} > m² / ε`, and let `P` be
a point of `(ℙ¹(K))^m` at which `F` vanishes to index `ε`: every `∂_κ F` with
`∑_s κ_s / δ_{b s} ≤ ε` vanishes at `P`. Then for some `k`,
`δ_k h(P_k) ≤ max(1, m²/ε)^m ([K : ℚ] max(h(ℙ¹), 0) |δ| + m (h(F) + [K : ℚ] (|δ| log 2 +
m log |δ| + m)))`,
where `h(P_k)` is the height of the `k`-th coordinate of `P`, `h(F)` that of the coefficients of
`F`, and `h(ℙ¹)` is `H.botBound 1`, all relative to `K`. Evertse's condition is
`δ_i / δ_{i+1} ≥ 2m³/ε`.

The proof is Evertse's §5: descend along `Z_0 ⊇ Z_{ε/m} ⊇ ⋯ ⊇ Z_ε` to a component `V(𝔭) ∋ P` of
`Z_{jε/m}` and `Z_{(j+1)ε/m}`; by `MvPolynomial.exists_eRk_lt_and_mul_height_le_indexIdeal` its
projection to some factor `ℙ¹` is a point, which is `P_k`
(`MvPolynomial.sub_mem_of_eRk_le_one`); and the point bound (L) of the height theory gives
`h(P_k) ≤ d_β(𝔭) h(P_k) ≤ h_{β + ε_k}(𝔭)`. -/
theorem exists_mul_logHeight_le [CharZero K] [Height.AdmissibleAbsValues K]
    (hb : Function.Surjective b) (H : MultiprojectiveHeight (K := K) b)
    (h2 : ∀ i, #(univ.filter (b · = i)) = 2) {δ : Fin m → ℕ} (hδ : ∀ i, 0 < δ i)
    (hanti : Antitone δ) {F : MvPolynomial σ K} (hF : IsWeightedHomogeneous (multiWeight b) F δ)
    (hF0 : F ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hratio : ∀ i j : Fin m, (i : ℕ) + 1 = j → (m : ℝ) ^ 2 < ε * (δ i / δ j))
    {P : σ → K} (hP : ∀ i, ∃ s, b s = i ∧ P s ≠ 0) (hFP : indexIdeal b δ F ε ≤ pointIdeal b P) :
    ∃ k, (δ k : ℝ) * Height.logHeight (fun s : {s // b s = k} ↦ P s) ≤
      max 1 ((m : ℝ) ^ 2 / ε) ^ m * (Height.totalWeight K * max (H.botBound 1) 0 *
        (∑ i, δ i : ℕ) + m * (Height.logHeight (fun ν : F.support ↦ F.coeff ν) +
          Height.totalWeight K * ((∑ i, δ i : ℕ) * Real.log 2 +
            m * Real.log (∑ i, δ i : ℕ) + m))) := by
  classical
  have hσ : Nat.card σ = 2 * m := by
    rw [Nat.card_eq_fintype_card, ← card_univ,
      card_eq_sum_card_fiberwise (f := b) (t := univ) fun _ _ ↦ mem_univ _]
    simp [h2, mul_comm]
  have h𝔮 := isWeightedHomogeneous_pointIdeal (b := b) (P := P)
  have hne𝔮 := hilbertPoly_pointIdeal_ne_zero hb hP
  obtain ⟨t𝔮, ht𝔮, ht𝔮m⟩ := exists_height_eq_add_le hb (pointIdeal b P) h𝔮 hne𝔮
  have hF𝔮 : F ∈ pointIdeal b P := hFP (mem_indexIdeal hε.le)
  have hm : 0 < m := by
    have h1 := one_le_height_of_mem hF0 hF𝔮
    rw [ht𝔮] at h1
    have : 1 ≤ t𝔮 := by exact_mod_cast h1
    omega
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  -- The descent along `Z_0 ⊇ Z_{ε'} ⊇ ⋯ ⊇ Z_{m ε'} = Z_ε`.
  set ε' := ε / m with hε'def
  have hε' : 0 < ε' := div_pos hε hmR
  have hmε : (m : ℝ) * ε' = ε := by rw [hε'def]; field_simp
  obtain ⟨𝔭, h𝔭p, h𝔭𝔮, hne𝔭, j, h𝔭min, h𝔭next⟩ :=
    exists_minimalPrimes_indexIdeal_le hb hF hF0 hε'.le m (pointIdeal b P) h𝔮 hne𝔮
      (by rw [hmε]; exact hFP) (by rw [ht𝔮]; exact_mod_cast (by omega : t𝔮 ≤ m))
  have h𝔭h := (isWeightedHomogeneous_indexIdeal hF _).of_mem_minimalPrimes h𝔭min
  obtain ⟨t, ht, htm⟩ := exists_height_eq_add_le hb 𝔭 h𝔭h hne𝔭
  have ht1 : 1 ≤ t := by
    have h1 := one_le_height_of_mem hF0 (h𝔭min.1.2 (mem_indexIdeal (by positivity)))
    rw [ht] at h1
    exact_mod_cast h1
  have htm' : t ≤ m := by omega
  have hratio' : ∀ i j : Fin m, (i : ℕ) + 1 = j → (m : ℝ) < ε' * (δ i / δ j) := by
    intro i j hij
    have h := hratio i j hij
    rw [hε'def, div_mul_eq_mul_div, lt_div_iff₀ hmR]
    nlinarith
  obtain ⟨β, hdeg, hpos, -, ⟨k, hk⟩, hheight⟩ := exists_eRk_lt_and_mul_height_le_indexIdeal hb H
    hδ hF hε' h𝔭min h𝔭next hne𝔭 ht ht1 hanti hratio'
  refine ⟨k, ?_⟩
  -- The projection to the factor `k` is the point `P_k`.
  have hrk : (varMatroid 𝔭).eRk {s | b s = k} ≤ 1 := by
    rw [h2 k] at hk
    by_contra hcon
    exact absurd (Order.add_one_le_of_lt (not_le.mp hcon)) (not_le.mpr hk)
  obtain ⟨s₀, hs₀, hP₀⟩ := hP k
  have hL := H.logHeight_mul_le_cycleHeight 𝔭 k P s₀ h𝔭h hs₀ hP₀
    (fun s t hs ht ↦ sub_mem_of_eRk_le_one h𝔭𝔮 hs₀ hP₀ hrk hs ht) β hdeg.le
  rw [cycleHeight_eq_of_forall_le H.height le_rfl (fun q _ h ↦ h) hne𝔭
    (by rw [hdeg, map_add, Finsupp.degree_single]), primeMult_eq, Ideal.localLength_self] at hL
  simp only [ENat.toNat_one, Nat.cast_one, one_mul] at hL
  have hlogH : Height.logHeight (fun s : {s // b s = k} ↦ P s) ≤
      H.height 𝔭 (β + Finsupp.single k 1) := by
    refine le_trans ?_ hL
    exact le_mul_of_one_le_left (Height.logHeight_nonneg _) (by exact_mod_cast hpos)
  have hmain := (mul_le_mul_of_nonneg_left hlogH (by positivity : (0 : ℝ) ≤ ε' ^ t * δ k)).trans
    (hheight k)
  -- Estimating the right-hand side.
  set W : ℝ := (Height.totalWeight K : ℝ)
  set D : ℝ := ((∑ i, δ i : ℕ) : ℝ)
  set hFh := Height.logHeight (fun ν : F.support ↦ F.coeff ν)
  have hW : 0 ≤ W := Nat.cast_nonneg _
  have hLD : 0 ≤ Real.log D := Real.log_natCast_nonneg _
  have hhF : 0 ≤ hFh := Height.logHeight_nonneg _
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hmt : (1 : ℝ) ≤ (m : ℝ) ^ t := one_le_pow₀ (by exact_mod_cast hm)
  have hbot : ∀ l, bottomType b l = 1 := by
    intro l
    rw [bottomType_eq_coneType]
    simp [coneType, h2]
  have hsqrt : ∑ i, √((#({s | b s = i} : Finset σ) : ℝ) - 1) = m := by
    simp [h2]
    norm_num
  have hcardF : ∀ {u : ℕ} (p : (Fin u → Fin m) → Prop) [DecidablePred p],
      (#(univ.filter p) : ℝ) ≤ (m : ℝ) ^ u := by
    intro u p _
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  set B₁ := max (H.botBound 1) 0
  have hX : ∑ l, W * H.botBound (bottomType b l) * δ l *
      #(univ.filter fun f : Fin t → Fin m ↦ β + Finsupp.single k 1 +
        ∑ j, Finsupp.single (f j) 1 = bottomType b + Finsupp.single l 1) ≤
      (m : ℝ) ^ t * (W * B₁ * D) := by
    rw [show D = ∑ l, (δ l : ℝ) by simp [D], Finset.mul_sum, Finset.mul_sum]
    refine sum_le_sum fun l _ ↦ ?_
    rw [hbot l]
    calc W * H.botBound 1 * δ l * #(univ.filter fun f : Fin t → Fin m ↦ β + Finsupp.single k 1 +
          ∑ j, Finsupp.single (f j) 1 = bottomType b + Finsupp.single l 1)
        ≤ W * B₁ * δ l * #(univ.filter fun f : Fin t → Fin m ↦ β + Finsupp.single k 1 +
          ∑ j, Finsupp.single (f j) 1 = bottomType b + Finsupp.single l 1) := by
          gcongr
          exact le_max_left _ _
      _ ≤ W * B₁ * δ l * (m : ℝ) ^ t := by
          gcongr
          exact hcardF _
      _ = _ := by ring
  set Z : ℝ := hFh + W * (D * Real.log 2 + t * Real.log D + m)
  have hZ : 0 ≤ Z := by positivity
  have hS : ∑ j ∈ range t, max (hFh + W * (D * Real.log 2 + j * Real.log D +
      ∑ i, √((#({s | b s = i} : Finset σ) : ℝ) - 1))) 0 ≤ t * Z := by
    rw [hsqrt]
    have := Finset.sum_le_card_nsmul (range t) (fun j ↦ max (hFh + W * (D * Real.log 2 +
      j * Real.log D + m)) 0) Z fun j hj ↦ by
        rw [mem_range] at hj
        refine max_le ?_ hZ
        have : (j : ℝ) ≤ t := by exact_mod_cast hj.le
        simp only [Z]
        gcongr
    simpa using this
  have hS0 : 0 ≤ ∑ j ∈ range t, max (hFh + W * (D * Real.log 2 + j * Real.log D +
      ∑ i, √((#({s | b s = i} : Finset σ) : ℝ) - 1))) 0 :=
    sum_nonneg fun _ _ ↦ le_max_right _ _
  have hG : (#(univ.filter fun g : Fin (t - 1) → Fin m ↦ β + Finsupp.single k 1 +
      ∑ j, Finsupp.single (g j) 1 = bottomType b) : ℝ) ≤ (m : ℝ) ^ t :=
    (hcardF _).trans (pow_le_pow_right₀ (by exact_mod_cast hm) (Nat.sub_le t 1))
  have hRHS := hmain.trans (add_le_add hX (mul_le_mul hS hG (Nat.cast_nonneg _)
    (by positivity)))
  -- `t Z_t ≤ m Z_m`.
  set Q : ℝ := W * B₁ * D + m * (hFh + W * (D * Real.log 2 + m * Real.log D + m))
  have hQ : (m : ℝ) ^ t * (W * B₁ * D) + t * Z * (m : ℝ) ^ t ≤ (m : ℝ) ^ t * Q := by
    have htmR : (t : ℝ) ≤ m := by exact_mod_cast htm'
    have hZm : Z ≤ hFh + W * (D * Real.log 2 + m * Real.log D + m) := by
      simp only [Z]
      gcongr
    have : (t : ℝ) * Z ≤ m * (hFh + W * (D * Real.log 2 + m * Real.log D + m)) :=
      mul_le_mul htmR hZm hZ (Nat.cast_nonneg _)
    have hB₁ : 0 ≤ B₁ := le_max_right _ _
    simp only [Q]
    nlinarith
  have hfinal := hRHS.trans hQ
  -- Divide by `ε'^t` and compare `(m / ε')^t = (m²/ε)^t ≤ max(1, m²/ε)^m`.
  have hQ0 : 0 ≤ Q := by
    have : 0 ≤ B₁ := le_max_right _ _
    positivity
  have hε't : 0 < ε' ^ t := pow_pos hε' t
  have h1 : (δ k : ℝ) * Height.logHeight (fun s : {s // b s = k} ↦ P s) ≤
      ((m : ℝ) ^ 2 / ε) ^ t * Q := by
    have hmε' : (m : ℝ) ^ 2 / ε = m / ε' := by
      rw [hε'def]
      field_simp
    rw [hmε', div_pow, div_mul_eq_mul_div, le_div_iff₀ hε't]
    linarith
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ hQ0)
  calc ((m : ℝ) ^ 2 / ε) ^ t ≤ max 1 ((m : ℝ) ^ 2 / ε) ^ t :=
        pow_le_pow_left₀ (by positivity) (le_max_right _ _) t
    _ ≤ max 1 ((m : ℝ) ^ 2 / ε) ^ m := pow_le_pow_right₀ (le_max_left _ _) htm'

end Index

end MvPolynomial

end
end IntervalSource71

-- Upstream file QuantitativeSubspace/GeneralizedRothLemma.lean
section IntervalSource72
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






/-!
# Evertse's generalized Roth lemma (Evertse 1996, Lemma 24)

J.-H. Evertse, *An improvement of the quantitative Subspace theorem*, Compositio Math. **101**
(1996), Lemma 24: Roth's lemma of `QuantitativeSubspace/RothLemma.lean` for polynomials in `m`
blocks of `N ≥ 2` variables, along hyperplanes `V_h ⊂ K^N` in place of points of `ℙ¹`. It is
Bombieri–Gubler's Lemma 7.5.19 (`MvPolynomial.formIndex_le_of_degree_ratio`, Layer 5.3 of
`DiophantineApproximation`) with Evertse's Roth lemma in place of Bombieri–Gubler's, and it is
stated in the same language, so that it can replace Layer 5.3 in the Subspace proofs.

* `MvPolynomial.formIndex_le_index`: the index along forms `M h` is at most the index at any
  point `α` on all the hyperplanes `M h = 0`. Each generator `∏ h, M h ^ j h` of `I(t; d; M)`
  vanishes at `α` to index `∑ h, j h / d h`, and the index at a point is a valuation.
* `MvPolynomial.formIndex_le_of_sq_lt_ratio`: **Evertse's Lemma 24.** If
  `d h / d (h + 1) > m² / θ`, `P ≠ 0` is multihomogeneous of multidegree at most `d`, and every
  form has `d h · h(M h) > n B` with `n + 1` the block size and
  `B = max(1, m²/θ)^m ([K : ℚ] h(ℙ¹) |d| + m (h(P) + [K : ℚ] (|d| log 2 + m log |d| + m)))`
  the bound of `MvPolynomial.exists_mul_logHeight_le`, then the index of `P` along the forms is
  at most `θ`. Evertse's conclusion is index `< mΘ`, so his `Θ` is `θ / m` here, and his
  conditions read `d h / d (h + 1) ≥ 2m³ / θ` and
  `d h h(V_h) ≥ (N - 1) (3m³/θ)^m (|d| + h(F))` in absolute heights.

The proof is Bombieri–Gubler's reduction, which is also Evertse's (after Schmidt): normalize one
coordinate `i₀ h` of every form, keep a second coordinate `i₁ h` that carries a `1 / n` of its
height, and eliminate the other variables (`MvPolynomial.exists_elimination`), which neither
raises the height nor lowers the index. The result `Q` lives on the coordinates `i₀, i₁`, and on
`(ℙ¹)^m` its index along the truncated forms is at most its index at their common zero
`α_h = (-c_h, 1)`. Renaming to `Fin m × Fin 2` and padding the multidegree up to `d` with powers
of the coordinate where `α` is `1` (as Evertse does with `X_{h1}^{a_h}`) changes neither index nor
height, and Roth's lemma bounds that index by `θ`, since `h(α_h) = h(c_h) ≥ h(M h) / n`.

## Implementation notes

⚠ **Evertse's Lemma 26 (the grid form) is not restated here.** It is Lemma 24 followed by a
Combinatorial-Nullstellensatz argument on a grid of each `V_h`, and that second half is already
Layers 5.5 and 5.6 of `DiophantineApproximation`
(`MvPolynomial.exists_linSubst_hasseDeriv_ne_zero_of_formIndex_le` and
`MvPolynomial.exists_eval_hasseDeriv_ne_zero`), which take the index along the forms as input.
Replacing `MvPolynomial.formIndex_le_of_degree_ratio` by the theorem below is the whole change.

⚠ **The height theory is that of the Roth lemma**, on the ring of `(ℙ¹)^m`,
`MvPolynomial (Fin m × Fin 2) K` with blocks `Prod.fst`: the abstract
`MvPolynomial.MultiprojectiveHeight` `H`, whose `H.botBound 1` is `h(ℙ¹)`.

This is Layer Q1.5 of the `QuantitativeSubspace` roadmap.
-/



open Finset Height AdmissibleAbsValues

open scoped ENNReal

namespace MvPolynomial

section Index

variable {K κ ι : Type*} [Field K] [Fintype κ] [Fintype ι]

omit [Fintype κ] in
/-- A nonzero coefficient of a linear form on one block sits at a single variable of that
block. -/
theorem exists_eq_single_of_coeff_blockForm_ne_zero {M : κ → ι → K} {h : κ}
    {ν : κ × ι →₀ ℕ} (hν : (blockForm M h).coeff ν ≠ 0) :
    ∃ i, ν = Finsupp.single (h, i) 1 := by
  classical
  by_contra hcon
  push Not at hcon
  refine hν ?_
  rw [blockForm, coeff_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [coeff_C_mul, coeff_X]
  simp [(hcon i).symm]

omit [Fintype κ] in
/-- A linear form on block `h` that vanishes at `α` vanishes there to index at least `1 / d h`. -/
theorem ofReal_inv_le_index_blockForm {d : κ → ℝ} {M : κ → ι → K} {α : κ × ι → K} {h : κ}
    (hα : ∑ i, M h i * α (h, i) = 0) :
    ENNReal.ofReal (d h)⁻¹ ≤ index (fun s ↦ d s.1) α (blockForm M h) := by
  classical
  refine le_index _ fun μ hμ ↦ ?_
  have hμ0 : hasseDeriv μ (blockForm M h) ≠ 0 := fun h0 ↦ hμ (by rw [h0, map_zero])
  obtain ⟨ν, hν⟩ := exists_coeff_ne_zero hμ0
  rw [hasseDeriv_coeff] at hν
  obtain ⟨i, hi⟩ := exists_eq_single_of_coeff_blockForm_ne_zero (right_ne_zero_of_mul hν)
  have hμne : μ ≠ 0 := by
    rintro rfl
    refine hμ ?_
    rw [hasseDeriv_zero_apply, blockForm, map_sum]
    simpa using hα
  have hμle : μ ≤ Finsupp.single (h, i) 1 := hi ▸ le_add_self
  obtain rfl : μ = Finsupp.single (h, i) 1 := by
    refine le_antisymm hμle fun s ↦ ?_
    by_cases hs : s = (h, i)
    · subst hs
      obtain ⟨t, ht⟩ := Finsupp.ne_iff.mp hμne
      have ht' := hμle t
      rw [Finsupp.single_apply] at ht' ⊢
      split_ifs at ht' with hts
      · subst hts
        simp only [ite_true]
        exact Nat.one_le_iff_ne_zero.mpr ht
      · exact absurd (Nat.le_zero.mp ht') ht
    · simp [Ne.symm hs]
  rw [Finsupp.sum_single_index (by simp), Nat.cast_one, one_div]

/-- **The index along the forms is at most the index at a point on all of them.** If `α` lies on
every hyperplane `M h = 0`, then `P ∈ I(t; d; M)` vanishes at `α` to index at least `t`, because
the index at a point is a valuation and each `M h` vanishes there to index `1 / d h`. -/
theorem formIndex_le_index {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) {M : κ → ι → K} {α : κ × ι → K}
    (hα : ∀ h, ∑ i, M h i * α (h, i) = 0) (P : MvPolynomial (κ × ι) K) :
    formIndex d M P ≤ index (fun s ↦ d s.1) α P := by
  classical
  have hd' : ∀ s : κ × ι, 0 ≤ d s.1 := fun s ↦ hd s.1
  refine iSup_le fun t ↦ iSup_le fun ht ↦ ?_
  refine Submodule.span_induction (p := fun Q _ ↦ ENNReal.ofReal t ≤ index _ α Q) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨j, hj, rfl⟩
    rw [index_prod _ hd']
    calc ENNReal.ofReal t ≤ ENNReal.ofReal (∑ h, (j h : ℝ) / d h) := ENNReal.ofReal_le_ofReal hj
      _ = ∑ h, (j h : ℝ≥0∞) * ENNReal.ofReal (d h)⁻¹ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun h _ ↦ div_nonneg (Nat.cast_nonneg _) (hd h)]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ∑ h, index (fun s ↦ d s.1) α (blockForm M h ^ j h) := by
        refine Finset.sum_le_sum fun h _ ↦ ?_
        rw [index_pow _ hd']
        gcongr
        exact ofReal_inv_le_index_blockForm (hα h)
  · simp
  · intro x y _ _ hx hy
    exact (le_min hx hy).trans (le_index_add _ hd' α x y)
  · intro a x _ hx
    rw [smul_eq_mul, index_mul _ hd']
    exact hx.trans le_add_self

end Index

section Main

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-- **Evertse's generalized Roth lemma** (Evertse 1996, Lemma 24, with the Roth lemma of
`MvPolynomial.exists_mul_logHeight_le`). Let `P ≠ 0` be multihomogeneous of multidegree at most
`d` in `m` blocks of `n + 1 ≥ 2` variables, `d` decreasing with `d h / d (h + 1) > m² / θ`, and
let `M h` be nonzero linear forms with `n B < d h · h(M h)` for every `h`, where
`B = max(1, m²/θ)^m ([K : ℚ] max(h(ℙ¹), 0) |d| + m (h(P) + [K : ℚ] (|d| log 2 + m log |d| + m)))`.
Then the index of `P` along the forms is at most `θ`.

This is `MvPolynomial.formIndex_le_of_degree_ratio` (Bombieri–Gubler 7.5.19) with Evertse's
ratio `m² / θ` in place of Bombieri–Gubler's `σ⁻¹` and conclusion `θ` in place of
`2 (m + 1) σ ^ ((1 / 2) ^ m)`. -/
theorem formIndex_le_of_sq_lt_ratio [CharZero K] [AdmissibleAbsValues K] {m n : ℕ}
    (H : MultiprojectiveHeight (K := K) (Prod.fst : Fin m × Fin 2 → Fin m))
    (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) {d : Fin m → ℕ} (hd : ∀ h, 0 < d h)
    (hanti : Antitone d) {θ : ℝ} (hθ : 0 < θ)
    (hratio : ∀ i j : Fin m, (i : ℕ) + 1 = j → (m : ℝ) ^ 2 < θ * (d i / d j))
    {r : Fin m → ℕ} {P : MvPolynomial (Fin m × ι) K} (hP0 : P ≠ 0)
    (hP : IsMultiHomogeneous r P) (hrd : ∀ h, r h ≤ d h)
    {M : Fin m → ι → K} (hM : ∀ h, M h ≠ 0)
    (hheight : ∀ h, (n : ℝ) * (max 1 ((m : ℝ) ^ 2 / θ) ^ m *
      (totalWeight K * max (H.botBound 1) 0 * (∑ i, d i : ℕ) + m * (P.logHeight +
        totalWeight K * ((∑ i, d i : ℕ) * Real.log 2 + m * Real.log (∑ i, d i : ℕ) + m)))) <
      d h * Height.logHeight (M h)) :
    formIndex (fun h ↦ (d h : ℝ)) M P ≤ ENNReal.ofReal θ := by
  classical
  -- Normalize one coordinate of every form and pick the second coordinate (Bombieri–Gubler).
  obtain ⟨i₀, hi₀⟩ := exists_forall_apply_ne_zero hM
  obtain ⟨N, hNeq, hN1, hNH⟩ : ∃ N : Fin m → ι → K,
      formIndex (fun h ↦ (d h : ℝ)) N P = formIndex (fun h ↦ (d h : ℝ)) M P ∧
        (∀ h, N h (i₀ h) = 1) ∧ (∀ h, Height.logHeight (N h) = Height.logHeight (M h)) :=
    ⟨fun h i ↦ (M h (i₀ h))⁻¹ * M h i, formIndex_smul (fun h ↦ inv_ne_zero (hi₀ h)) P,
      fun h ↦ inv_mul_cancel₀ (hi₀ h),
      fun h ↦ Height.logHeight_smul_eq_logHeight (M h) (inv_ne_zero (hi₀ h))⟩
  have hN0 : ∀ h, N h (i₀ h) ≠ 0 := fun h ↦ by rw [hN1 h]; exact one_ne_zero
  have hchoice : ∀ h, ∃ i₁, i₁ ≠ i₀ h ∧
      Height.logHeight (N h) ≤ (n : ℝ) * Height.logHeight₁ (N h i₁) := by
    intro h
    have hcarde : #(univ.erase (i₀ h)) = n := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
      omega
    have hnee : (univ.erase (i₀ h)).Nonempty := by
      rw [← Finset.card_pos, hcarde]
      omega
    obtain ⟨i₁, hi₁ne, hi₁le⟩ :=
      Height.exists_logHeight_le_mul_logHeight₁_div (N h) (i₀ h) (hN0 h) hnee
    exact ⟨i₁, hi₁ne, by rwa [hcarde, hN1 h, div_one] at hi₁le⟩
  choose i₁ hi₁ne hi₁le using hchoice
  -- Eliminate the other variables.
  obtain ⟨T, hTmem⟩ : ∃ T : Finset (Fin m × ι),
      ∀ t : Fin m × ι, t ∈ T ↔ (t.2 ≠ i₀ t.1 ∧ t.2 ≠ i₁ t.1) :=
    ⟨univ.filter (fun t ↦ t.2 ≠ i₀ t.1 ∧ t.2 ≠ i₁ t.1), fun t ↦ by simp⟩
  obtain ⟨k, Q, -, hQ0, hQcoeff, hQsupp, ⟨r', hr', hQhom⟩, hidx⟩ :=
    exists_elimination (d := fun h ↦ (d h : ℝ)) (fun _ ↦ Nat.cast_nonneg _) (i₀ := i₀) T
      (fun t htT ↦ ((hTmem t).mp htT).1) N hN0 r P hP0 hP
  -- The common zero `α` of the truncated forms.
  set c : Fin m → K := fun h ↦ N h (i₁ h) with hc
  set α : Fin m × ι → K := fun p ↦
    if p.2 = i₀ p.1 then -c p.1 else if p.2 = i₁ p.1 then 1 else 0 with hαdef
  have hα : ∀ h, ∑ i, zeroOut T N h i * α (h, i) = 0 := by
    intro h
    rw [Finset.sum_eq_add (i₀ h) (i₁ h) (hi₁ne h).symm]
    · rw [zeroOut_apply_of_notMem N (fun hc ↦ ((hTmem _).mp hc).1 rfl),
        zeroOut_apply_of_notMem N (fun hc ↦ ((hTmem _).mp hc).2 rfl), hN1 h]
      simp [hαdef, hc, hi₁ne h]
    · intro i _ hi
      rw [zeroOut_apply_of_mem N ((hTmem _).mpr ⟨hi.1, hi.2⟩), zero_mul]
    · simp
    · simp
  have h1 := formIndex_le_index (fun h ↦ Nat.cast_nonneg (d h)) hα Q
  -- Rename to `(ℙ¹)^m`.
  set e : Fin m × Fin 2 → Fin m × ι := fun p ↦ (p.1, if p.2 = 0 then i₀ p.1 else i₁ p.1) with hedef
  have he : Function.Injective e := by
    rintro ⟨h, j⟩ ⟨h', j'⟩ hhj
    simp only [hedef, Prod.mk.injEq] at hhj
    obtain ⟨rfl, hj⟩ := hhj
    refine Prod.ext rfl ?_
    fin_cases j <;> fin_cases j' <;> simp_all [Ne.symm (hi₁ne h)]
  obtain ⟨Q₂, rfl⟩ : ∃ Q₂, rename e Q₂ = Q := by
    refine exists_rename_eq_of_vars_subset_range Q e he fun s hs ↦ ?_
    obtain ⟨ν, hν, hsν⟩ := (mem_vars_iff_mem_support s).mp hs
    by_cases h0 : s.2 = i₀ s.1
    · exact ⟨(s.1, 0), Prod.ext rfl (by simp [hedef, h0])⟩
    by_cases h1 : s.2 = i₁ s.1
    · exact ⟨(s.1, 1), Prod.ext rfl (by simp [hedef, h1])⟩
    exact absurd (hQsupp s ((hTmem s).mpr ⟨h0, h1⟩) ν hν) (Finsupp.mem_support_iff.mp hsν)
  rw [index_rename he] at h1
  set α₂ : Fin m × Fin 2 → K := fun p ↦ α (e p) with hα₂def
  have hα₂ : ∀ p : Fin m × Fin 2, α₂ p = ![-c p.1, 1] p.2 := by
    rintro ⟨h, j⟩
    fin_cases j <;> simp [hα₂def, hαdef, hedef, hi₁ne h]
  change formIndex _ _ _ ≤ index (fun j : Fin m × Fin 2 ↦ (d j.1 : ℝ)) α₂ Q₂ at h1
  have hd₂ : ∀ j : Fin m × Fin 2, (0 : ℝ) ≤ d j.1 := fun j ↦ Nat.cast_nonneg _
  -- Pad the multidegree up to `d` with the coordinate where `α₂` is `1`.
  set a : Fin m × Fin 2 →₀ ℕ := ∑ h, Finsupp.single (h, 1) (d h - r' h) with hadef
  set F : MvPolynomial (Fin m × Fin 2) K := Q₂ * monomial a 1 with hFdef
  have hQ₂0 : Q₂ ≠ 0 := by
    rintro rfl
    exact hQ0 (map_zero _)
  have hF0 : F ≠ 0 := mul_ne_zero hQ₂0 (by simp)
  have hmono : index (fun j : Fin m × Fin 2 ↦ (d j.1 : ℝ)) α₂ (monomial a 1) = 0 := by
    refine le_antisymm ?_ bot_le
    refine (index_le _ (μ := 0) ?_).trans (by simp)
    rw [hasseDeriv_zero_apply, hadef, monomial_sum_one, map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun h _ ↦ ?_
    rw [eval_monomial, one_mul, Finsupp.prod_single_index (by simp), hα₂]
    simp
  have hFidx : index (fun j : Fin m × Fin 2 ↦ (d j.1 : ℝ)) α₂ F =
      index (fun j : Fin m × Fin 2 ↦ (d j.1 : ℝ)) α₂ Q₂ := by
    rw [hFdef, index_mul _ hd₂, hmono, add_zero]
  have hQ₂hom : IsWeightedHomogeneous (multiWeight (Prod.fst : Fin m × Fin 2 → Fin m)) Q₂ r' := by
    intro ν hν
    have hν' : (rename e Q₂).coeff (ν.mapDomain e) ≠ 0 := by
      rwa [coeff_rename_mapDomain e he]
    have := (isMultiHomogeneous_iff.mp hQhom) hν'
    change Finsupp.weight (multiWeight Prod.fst) _ = _ at this
    rw [weight_multiWeight_eq_mapDomain, ← Finsupp.mapDomain_comp] at this
    rw [weight_multiWeight_eq_mapDomain]
    exact this
  have hF : IsWeightedHomogeneous (multiWeight (Prod.fst : Fin m × Fin 2 → Fin m)) F d := by
    have hmon : IsWeightedHomogeneous (multiWeight (Prod.fst : Fin m × Fin 2 → Fin m))
        (monomial a (1 : K)) (d - r') := by
      refine isWeightedHomogeneous_monomial _ _ _ ?_
      rw [weight_multiWeight_eq_mapDomain, hadef, Finsupp.mapDomain_finsetSum]
      funext h
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single h
        (fun h' _ hh' ↦ by
          rw [Finsupp.mapDomain_single, Finsupp.single_apply]
          exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hh') (by simp),
        Finsupp.mapDomain_single, Finsupp.single_eq_same]
      rfl
    have := hQ₂hom.mul hmon
    convert this using 1
    funext h
    simp [Nat.add_sub_cancel' ((hr' h).trans (hrd h))]
  -- The height does not grow.
  have hFh : F.logHeight ≤ P.logHeight := by
    refine logHeight_le_of_coeff_subfamily fun ν hν ↦ ?_
    have hν' := mem_support_iff.mp hν
    rw [hFdef, coeff_mul_monomial'] at hν'
    have ha : a ≤ ν := by
      by_contra ha
      simp [ha] at hν'
    simp only [ha, ite_true, mul_one] at hν'
    have hQν : (rename e Q₂).coeff ((ν - a).mapDomain e) ≠ 0 := by
      rwa [coeff_rename_mapDomain e he]
    refine ⟨(ν - a).mapDomain e + k, mem_support_iff.mpr ?_, ?_⟩
    · rw [← hQcoeff _ hQν]
      exact hQν
    · rw [← hQcoeff _ hQν, coeff_rename_mapDomain e he, hFdef, coeff_mul_monomial']
      simp only [ha, ite_true, mul_one]
  -- The height of the point.
  have hαh : ∀ k, Height.logHeight (fun s : {s : Fin m × Fin 2 // s.1 = k} ↦ α₂ s) =
      logHeight₁ (c k) := by
    intro k
    let E : {s : Fin m × Fin 2 // s.1 = k} ≃ Fin 2 :=
      ⟨fun s ↦ s.1.2, fun j ↦ ⟨(k, j), rfl⟩, fun ⟨⟨h, j⟩, hh⟩ ↦ by subst hh; rfl, fun j ↦ rfl⟩
    have hE : (fun s : {s : Fin m × Fin 2 // s.1 = k} ↦ α₂ s) = ![-c k, 1] ∘ E := by
      funext ⟨⟨h, j⟩, hh⟩
      subst hh
      exact hα₂ _
    rw [hE, logHeight_comp_equiv, ← logHeight₁_eq_logHeight, logHeight₁_neg]
  -- Roth's lemma.
  have hnot : ¬ indexIdeal Prod.fst d F θ ≤ pointIdeal Prod.fst α₂ := by
    intro hFP
    have h2 : ∀ i : Fin m, #(univ.filter fun s : Fin m × Fin 2 ↦ s.1 = i) = 2 := by
      intro i
      rw [Finset.card_filter, Fintype.sum_prod_type]
      simp [apply_ite Finset.card]
    obtain ⟨k, hk⟩ := exists_mul_logHeight_le (fun h ↦ ⟨(h, 0), rfl⟩) H h2 hd hanti hF hF0
      hθ hratio (fun h ↦ ⟨(h, 1), rfl, by simp [hα₂]⟩) hFP
    rw [hαh k] at hk
    change _ ≤ _ * (_ + _ * (F.logHeight + _)) at hk
    have hk' := hheight k
    rw [← hNH k] at hk'
    have hnk := mul_le_mul_of_nonneg_left (hi₁le k) (Nat.cast_nonneg (d k))
    change _ ≤ _ * (_ * logHeight₁ (c k)) at hnk
    have hnB := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg n)
    have hFP' : (n : ℝ) * (max 1 ((m : ℝ) ^ 2 / θ) ^ m *
        (totalWeight K * max (H.botBound 1) 0 * (∑ i, d i : ℕ) + m * (F.logHeight +
          totalWeight K * ((∑ i, d i : ℕ) * Real.log 2 + m * Real.log (∑ i, d i : ℕ) + m)))) ≤
        (n : ℝ) * (max 1 ((m : ℝ) ^ 2 / θ) ^ m *
        (totalWeight K * max (H.botBound 1) 0 * (∑ i, d i : ℕ) + m * (P.logHeight +
          totalWeight K * ((∑ i, d i : ℕ) * Real.log 2 + m * Real.log (∑ i, d i : ℕ) + m)))) := by
      gcongr
    have : (n : ℝ) * ((d k : ℝ) * logHeight₁ (c k)) = (d k : ℝ) * ((n : ℝ) * logHeight₁ (c k)) := by
      ring
    linarith
  rw [indexIdeal_le_pointIdeal_iff hF] at hnot
  push Not at hnot
  obtain ⟨κ, hκ, hne⟩ := hnot
  have hsum : (κ.sum fun j k ↦ (k : ℝ) / d j.1) =
      Finsupp.weight (fun s : Fin m × Fin 2 ↦ ((d s.1 : ℝ))⁻¹) κ := by
    rw [Finsupp.weight_apply]
    refine Finsupp.sum_congr fun j _ ↦ ?_
    rw [nsmul_eq_mul, div_eq_mul_inv]
  calc formIndex (fun h ↦ (d h : ℝ)) M P = formIndex (fun h ↦ (d h : ℝ)) N P := hNeq.symm
    _ ≤ _ := hidx
    _ ≤ _ := h1
    _ = index (fun j : Fin m × Fin 2 ↦ (d j.1 : ℝ)) α₂ F := hFidx.symm
    _ ≤ _ := index_le _ hne
    _ ≤ ENNReal.ofReal θ := ENNReal.ofReal_le_ofReal (hsum ▸ hκ)

end Main

end MvPolynomial

end
end IntervalSource72
