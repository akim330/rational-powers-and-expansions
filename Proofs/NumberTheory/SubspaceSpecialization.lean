import Proofs.NumberTheory.SubspaceRothLemma
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Data.Nat.Choose.Sum

/-!
Standalone adaptation for Lean 4.36.0 of selected proofs from
rwst/Subspace-Theorems at e345643c2531c6902c38d316c3490f5b55b182cc.
Original authors and licenses are indicated at each source boundary.
Changes include regrouping imports and delimiting module scopes.
-/

-- Upstream file DiophantineApproximation/MultiHomogeneous.lean
section Upstream113
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/










-- Used only inside proofs.


/-!
# Multihomogeneous polynomials and the substitution by linear forms

The Subspace Theorem's auxiliary polynomial lives on a product of projective spaces: it is
multihomogeneous of degree `d h` in each of `m` blocks `X h : ι → K` of `n + 1` variables, and
what is read off it is its expansion in the monomials

`∏ h, ∏ i, (L v i (X h)) ^ (J h i)`

in a system of independent linear forms `L v` attached to a place `v`. This file builds that
machinery over an arbitrary commutative ring: the multidegree, the block substitution, and the
one fact about Hasse derivatives that the vanishing statement of Layer 5.2 needs.

The block substitution is `X (h, j) ↦ ∑ i, A j i • X (h, i)`, the same change of coordinates in
every block, and the expansion coefficients `a(L; J; I)` of Bombieri–Gubler 7.5.14 are the
coefficients of `blockSubst A⁻¹ (hasseDeriv I P)`, with `A` the matrix of the forms.

## Main definitions

* `MvPolynomial.IsMultiHomogeneous`: multihomogeneity of multidegree `d : κ → ℕ` for a polynomial
  in the variables `κ × ι`.
* `MvPolynomial.blockSubst`: the block-wise linear substitution, as an algebra map.
* `MvPolynomial.multiMons`: the monomials of multidegree `d`, the coefficient space of `P(d)`.
* `MvPolynomial.ofMulti`: the polynomial named by a coefficient vector on `multiMons d`.

## Main results

* `MvPolynomial.coeff_blockSubst_hasseDeriv_eq_zero`: **the key vanishing statement** — a
  coefficient of the expansion of `∂_I P` vanishes as soon as the coefficients of `P` vanish at
  all the orders `J + I'` with `I'` of the same block degrees as `I`.
* `MvPolynomial.pderiv_blockSubst`: the chain rule for the block substitution, which is what that
  statement is proved from.
* `MvPolynomial.blockSubst_coeff_mem_of_row`: if a row of the substitution is a unit vector, an
  upward closed condition on the exponents along one coordinate passes to another; so the
  vanishing conditions of Layer 5.2 depend on a form, not on the system it sits in.
* `MvPolynomial.IsMultiHomogeneous.blockSubst`: a linear change of coordinates inside the blocks
  preserves the multidegree.
* `MvPolynomial.IsMultiHomogeneous.hasseDeriv`: a Hasse derivative of order `I` is
  multihomogeneous of multidegree `d h - ∑ i, I (h, i)` — the block degrees drop separately, which
  is what the upper half of Lemma 7.5.15 is read off.
* `MvPolynomial.IsWeightedHomogeneous.aeval`: the general statement behind it — a substitution
  that respects the weights preserves weighted homogeneity.
* `MvPolynomial.card_multiMons`, `MvPolynomial.card_multiMons_le` and
  `MvPolynomial.multiMons_nonempty`: the count of the monomials of multidegree `d`, exactly as a
  product over the blocks and crudely as `∏ t : κ × ι, (d t.1 + 1)`.
* `MvPolynomial.coeff_blockSubst_ofMulti`: the coefficient of a substituted auxiliary polynomial
  as a linear form in the unknowns, which is the row of the condition matrix of Layer 5.2.

## Implementation notes

⚠ **Multihomogeneity is Mathlib's weighted homogeneity for the weight `Pi.single h 1`**, and
`MvPolynomial.isMultiHomogeneous_iff` is the dictionary. The predicate is stated separately
because every user reads it as "degree `d h` in the `h`-th block", which is a `Finset.sum` over
`ι` rather than a `Finsupp.weight`; the closure properties are imported through the dictionary.

⚠ **The chain rule is what makes the vanishing statement true, and it is not the trivial one.**
Bombieri–Gubler differentiate in the *original* coordinates and expand in the *transformed* ones,
so `a(L; J; I)` is not `binom(J + I, I) · a(L; J + I; 0)`: it is a combination of those
coefficients over all orders `I'` with the same block degrees as `I`, because `∂ / ∂x (h, k)` is
the combination `∑ i, A i k ∂ / ∂y (h, i)`. The proof below is an induction on the order of the
derivative that never names the combination: one derivative is peeled off with
`MvPolynomial.hasseDeriv_comp`, the chain rule turns it into a sum over the block, and the
inductive hypothesis is applied to each summand. The constant `hasseDeriv_comp` produces is a
positive natural number, which is why the field has to have characteristic zero.

⚠ **The monomials of multidegree `d` are indexed by a `Finset`, not a subtype**, so that they
carry a `Fintype` instance without a decidability argument and so that
`MvPolynomial.card_multiMons` hands the counting of Layer 5.2 straight to
`Fintype.piFinset`, which is where the deviation estimate of
`DiophantineApproximation/MonomialDeviation.lean` counts.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
7.5.14.

This is part of Layer 5.2 of the `DiophantineApproximation` roadmap.
-/

section

open Finset

namespace MvPolynomial

variable {κ ι R : Type*} [CommRing R] [Fintype ι]

/-- A polynomial in the blocks of variables `κ × ι` is **multihomogeneous of multidegree `d`**
when every monomial has degree `d h` in the `h`-th block of variables. -/
def IsMultiHomogeneous (d : κ → ℕ) (P : MvPolynomial (κ × ι) R) : Prop :=
  ∀ ⦃ν : κ × ι →₀ ℕ⦄, P.coeff ν ≠ 0 → ∀ h, ∑ i, ν (h, i) = d h

section Weight

variable [Finite κ] [DecidableEq κ]

/-- The weight that reads off the degree in each block of variables. -/
def blockWeight (κ ι : Type*) [DecidableEq κ] : κ × ι → (κ → ℕ) := fun p ↦ Pi.single p.1 1

theorem weight_blockWeight (ν : κ × ι →₀ ℕ) (h : κ) :
    Finsupp.weight (blockWeight κ ι) ν h = ∑ i, ν (h, i) := by
  have : Fintype κ := Fintype.ofFinite κ
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  rw [Finset.sum_apply, Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl (g := fun h' ↦ if h' = h then ∑ i, ν (h', i) else 0)
    (fun h' _ ↦ ?_), Finset.sum_ite_eq' Finset.univ h]
  · simp
  · by_cases hh : h' = h
    · subst hh
      simp [blockWeight]
    · simp [blockWeight, hh]

theorem isMultiHomogeneous_iff {d : κ → ℕ} {P : MvPolynomial (κ × ι) R} :
    IsMultiHomogeneous d P ↔ IsWeightedHomogeneous (blockWeight κ ι) P d := by
  constructor
  · intro hP ν hν
    funext h
    rw [weight_blockWeight]
    exact hP hν h
  · intro hP ν hν h
    rw [← weight_blockWeight ν h, hP hν]

end Weight

/-! ### Weighted homogeneity under a substitution -/

section Aeval

variable {σ M : Type*} [AddCommMonoid M] {w : σ → M}

theorem IsWeightedHomogeneous.finset_prod {α : Type*} {s : Finset α}
    {f : α → MvPolynomial σ R} {m : α → M}
    (h : ∀ a ∈ s, IsWeightedHomogeneous w (f a) (m a)) :
    IsWeightedHomogeneous w (∏ a ∈ s, f a) (∑ a ∈ s, m a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isWeightedHomogeneous_one (R := R) (σ := σ) w
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).mul
        (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

theorem IsWeightedHomogeneous.finset_sum {α : Type*} {s : Finset α}
    {f : α → MvPolynomial σ R} {m : M}
    (h : ∀ a ∈ s, IsWeightedHomogeneous w (f a) m) :
    IsWeightedHomogeneous w (∑ a ∈ s, f a) m := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isWeightedHomogeneous_zero (R := R) (σ := σ) w m
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-- **A substitution that respects the weights preserves weighted homogeneity.** The substituted
variables may live in another type, carrying their own weights: what is asked of the substitution
is that the polynomial put in place of `X s` be homogeneous of the weight of `s`. -/
theorem IsWeightedHomogeneous.aeval {τ : Type*} {w' : τ → M} {g : σ → MvPolynomial τ R}
    (hg : ∀ s, IsWeightedHomogeneous w' (g s) (w s)) {P : MvPolynomial σ R} {m : M}
    (hP : IsWeightedHomogeneous w P m) :
    IsWeightedHomogeneous w' (MvPolynomial.aeval g P) m := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine IsWeightedHomogeneous.finset_sum fun ν hν ↦ ?_
  rw [aeval_monomial]
  have hprod : IsWeightedHomogeneous w' (ν.prod fun s k ↦ g s ^ k) m := by
    rw [Finsupp.prod]
    have := IsWeightedHomogeneous.finset_prod (w := w') (s := ν.support)
      (f := fun s ↦ g s ^ ν s) (m := fun s ↦ ν s • w s)
      (fun s _ ↦ (hg s).pow (ν s))
    have hw : ∑ a ∈ ν.support, ν a • w a = Finsupp.weight w ν := by
      rw [Finsupp.weight_apply, Finsupp.sum]
    rwa [hw, hP (mem_support_iff.mp hν)] at this
  simpa using hprod.C_mul _

end Aeval

/-! ### The block substitution -/

section BlockSubst

/-- The **block-wise linear substitution** `X (h, j) ↦ ∑ i, A j i • X (h, i)`: the same change of
coordinates in every block. -/
noncomputable def blockSubst (A : Matrix ι ι R) :
    MvPolynomial (κ × ι) R →ₐ[R] MvPolynomial (κ × ι) R :=
  aeval fun p : κ × ι ↦ ∑ i, C (A p.2 i) * X (p.1, i)

@[simp]
theorem blockSubst_X (A : Matrix ι ι R) (h : κ) (j : ι) :
    blockSubst A (X (h, j)) = ∑ i, C (A j i) * X ((h, i) : κ × ι) := by
  simp [blockSubst]

theorem blockSubst_comp (A B : Matrix ι ι R) (P : MvPolynomial (κ × ι) R) :
    blockSubst A (blockSubst B P) = blockSubst (B * A) P := by
  have : (blockSubst A).comp (blockSubst B)
      = (blockSubst (B * A) : MvPolynomial (κ × ι) R →ₐ[R] MvPolynomial (κ × ι) R) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, j⟩ := p
    rw [AlgHom.comp_apply, blockSubst_X, map_sum, blockSubst_X (B * A) h j]
    calc ∑ i, blockSubst A (C (B j i) * X ((h, i) : κ × ι))
        = ∑ i, ∑ l, C (B j i * A i l) * X ((h, l) : κ × ι) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, MvPolynomial.algHom_C, blockSubst_X, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by
            simp only [MvPolynomial.algebraMap_eq, map_mul]; ring
      _ = ∑ l, ∑ i, C (B j i * A i l) * X ((h, l) : κ × ι) := Finset.sum_comm
      _ = ∑ l, C ((B * A) j l) * X ((h, l) : κ × ι) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Matrix.mul_apply, ← Finset.sum_mul, ← map_sum]
  exact congrArg (fun f ↦ f P) this

variable [DecidableEq ι]

theorem blockSubst_one (P : MvPolynomial (κ × ι) R) :
    blockSubst (1 : Matrix ι ι R) P = P := by
  have : (blockSubst (1 : Matrix ι ι R)
      : MvPolynomial (κ × ι) R →ₐ[R] MvPolynomial (κ × ι) R) = AlgHom.id R _ := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, j⟩ := p
    rw [blockSubst_X, AlgHom.id_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Ne.symm hij]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  exact congrArg (fun f ↦ f P) this

theorem blockSubst_blockSubst {A M : Matrix ι ι R} (hMA : M * A = 1)
    (P : MvPolynomial (κ × ι) R) : blockSubst A (blockSubst M P) = P := by
  rw [blockSubst_comp, hMA, blockSubst_one]

/-- **A row that is a unit vector carries an order along it.** If row `i₀` of `C` is the `i`-th
unit vector, `blockSubst C` sends `X (h, i₀)` to `X (h, i)`; so if the exponents in the
coordinates `i₀` of every monomial of `Q` satisfy an upward closed condition, those in the
coordinates `i` of every monomial of `blockSubst C Q` do too. -/
theorem blockSubst_coeff_mem_of_row {C : Matrix ι ι R} {i₀ i : ι}
    (hC : ∀ j, C i₀ j = (1 : Matrix ι ι R) i j) {U : Set (κ → ℕ)} (hU : IsUpperSet U)
    {Q : MvPolynomial (κ × ι) R} (hQ : ∀ J, Q.coeff J ≠ 0 → (fun h ↦ J (h, i₀)) ∈ U)
    (J : κ × ι →₀ ℕ) (hJ : (blockSubst C Q).coeff J ≠ 0) : (fun h ↦ J (h, i)) ∈ U := by
  classical
  set 𝔞 : ι → Ideal (MvPolynomial (κ × ι) R) := fun k ↦
    Ideal.span ((fun s ↦ monomial s (1 : R)) '' {J : κ × ι →₀ ℕ | (fun h ↦ J (h, k)) ∈ U})
    with h𝔞
  have hmem : ∀ k (P : MvPolynomial (κ × ι) R),
      P ∈ 𝔞 k ↔ ∀ J, P.coeff J ≠ 0 → (fun h ↦ J (h, k)) ∈ U := by
    intro k P
    rw [h𝔞, mem_ideal_span_monomial_image]
    refine ⟨fun hP J hJ ↦ ?_, fun hP J hJ ↦ ⟨J, hP J (mem_support_iff.1 hJ), le_rfl⟩⟩
    obtain ⟨s, hs, hsJ⟩ := hP J (mem_support_iff.2 hJ)
    exact hU (fun h ↦ hsJ (h, k)) hs
  -- the swap that sends the coordinate `i₀` to `i`
  set g : κ × ι → κ × ι := fun p ↦ (p.1, Equiv.swap i₀ i p.2) with hg
  have hginj : Function.Injective g := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [hg, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    rw [h.1, h.2]
  have hgen : ∀ J : κ × ι →₀ ℕ, (fun h ↦ J (h, i₀)) ∈ U →
      blockSubst C (monomial J 1) ∈ 𝔞 i := by
    intro J hJU
    set J₁ := J.filter fun p ↦ p.2 = i₀ with hJ₁
    set J₂ := J.filter fun p ↦ ¬p.2 = i₀ with hJ₂
    have hsplit : monomial J (1 : R) = monomial J₁ 1 * monomial J₂ 1 := by
      rw [monomial_mul_monomial, one_mul, hJ₁, hJ₂, Finsupp.filter_add_filter_not]
    have h₁ : blockSubst C (monomial J₁ (1 : R)) = monomial (J₁.mapDomain g) 1 := by
      rw [blockSubst, aeval_monomial, map_one, one_mul, monomial_eq, C_1, one_mul,
        Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      refine Finsupp.prod_congr fun p hp ↦ ?_
      have hp2 : p.2 = i₀ := by
        by_contra hne
        exact (Finsupp.mem_support_iff.1 hp) (Finsupp.filter_apply_neg _ _ hne)
      congr 1
      simp only [hC, hp2, Matrix.one_apply, hg, Equiv.swap_apply_left]
      simp
    rw [hsplit, map_mul]
    refine Ideal.mul_mem_right _ _ ?_
    rw [h₁, hmem]
    intro N hN
    rw [coeff_monomial] at hN
    split_ifs at hN with hNe
    · subst hNe
      have : ∀ h : κ, (J₁.mapDomain g) (h, i) = J (h, i₀) := by
        intro h
        have e : ((h, i) : κ × ι) = g (h, i₀) := by simp [hg]
        rw [e, Finsupp.mapDomain_apply_of_injective hginj, hJ₁,
          Finsupp.filter_apply_pos (p := fun p : κ × ι ↦ p.2 = i₀) _ rfl]
      simpa only [this] using hJU
    · exact absurd rfl hN
  have hQa : Q ∈ 𝔞 i₀ := (hmem i₀ Q).2 hQ
  have hle : 𝔞 i₀ ≤ (𝔞 i).comap (blockSubst C : MvPolynomial (κ × ι) R →ₐ[R] _) := by
    rw [h𝔞, Ideal.span_le]
    rintro _ ⟨J, hJ, rfl⟩
    exact hgen J hJ
  exact (hmem i _).1 (hle hQa) J hJ

omit [DecidableEq ι] in
variable [Finite κ] [DecidableEq κ] in
omit [DecidableEq κ] in
theorem IsMultiHomogeneous.blockSubst {d : κ → ℕ} {P : MvPolynomial (κ × ι) R}
    (hP : IsMultiHomogeneous d P) (A : Matrix ι ι R) :
    IsMultiHomogeneous d (MvPolynomial.blockSubst A P) := by
  classical
  rw [isMultiHomogeneous_iff] at hP ⊢
  refine IsWeightedHomogeneous.aeval (fun p ↦ ?_) hP
  obtain ⟨h, j⟩ := p
  refine IsWeightedHomogeneous.finset_sum fun i _ ↦ ?_
  have hX : IsWeightedHomogeneous (blockWeight κ ι)
      (X ((h, i) : κ × ι) : MvPolynomial (κ × ι) R) (blockWeight κ ι (h, i)) :=
    isWeightedHomogeneous_X R (blockWeight κ ι) (h, i)
  simpa [blockWeight] using hX.C_mul (A j i)

end BlockSubst

/-! ### The chain rule -/

section ChainRule

theorem pderiv_blockSubst (A : Matrix ι ι R) (h₀ : κ) (k : ι) (Q : MvPolynomial (κ × ι) R) :
    pderiv ((h₀, k) : κ × ι) (blockSubst A Q)
      = ∑ j, A j k • blockSubst A (pderiv ((h₀, j) : κ × ι) Q) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
      simp only [map_add, hp, hq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_add]
  | mul_X p s hp =>
      obtain ⟨h₁, j₁⟩ := s
      have hbX : blockSubst A (X ((h₁, j₁) : κ × ι)) = ∑ i, C (A j₁ i) * X ((h₁, i) : κ × ι) :=
        blockSubst_X A h₁ j₁
      have hd : pderiv ((h₀, k) : κ × ι) (∑ i, C (A j₁ i) * X ((h₁, i) : κ × ι))
          = if h₁ = h₀ then C (A j₁ k) else 0 := by
        rw [map_sum]
        by_cases hh : h₁ = h₀
        · subst hh
          rw [Finset.sum_eq_single k]
          · simp
          · intro i _ hik
            rw [pderiv_C_mul, pderiv_X_of_ne (by simp [hik]), mul_zero]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        · rw [ite_eq_right hh, Finset.sum_eq_zero]
          intro i _
          rw [pderiv_C_mul, pderiv_X_of_ne (by simp [hh]), mul_zero]
      rw [map_mul, pderiv_mul, hp, hbX, hd]
      have hrhs : ∀ j : ι,
          A j k • blockSubst A (pderiv ((h₀, j) : κ × ι) (p * X ((h₁, j₁) : κ × ι)))
          = A j k • (blockSubst A (pderiv ((h₀, j) : κ × ι) p)
              * ∑ i, C (A j₁ i) * X ((h₁, i) : κ × ι))
            + A j k • (blockSubst A p * (if (h₁, j₁) = ((h₀, j) : κ × ι) then 1 else 0)) := by
        intro j
        rw [pderiv_mul, map_add, map_mul, map_mul, hbX, smul_add]
        congr 2
        classical
        rw [pderiv_X]
        by_cases hij : (h₁, j₁) = ((h₀, j) : κ × ι) <;> simp [hij]
      rw [Finset.sum_congr rfl fun j _ ↦ hrhs j, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ smul_mul_assoc _ _ _
      · by_cases hh : h₁ = h₀
        · subst hh
          rw [Finset.sum_eq_single j₁]
          · simp [MvPolynomial.smul_eq_C_mul, mul_comm]
          · intro j _ hj
            simp [Ne.symm hj]
          · intro hj; exact absurd (Finset.mem_univ j₁) hj
        · rw [ite_eq_right hh, mul_zero, Finset.sum_eq_zero]
          intro j _
          simp [hh]

end ChainRule

/-! ### Vanishing of the expansion coefficients -/

section Vanishing

variable [DecidableEq κ]

theorem sum_single_block (h₀ : κ) (j : ι) (h : κ) :
    ∑ i, (Finsupp.single ((h₀, j) : κ × ι) 1) (h, i) = if h = h₀ then 1 else 0 := by
  by_cases hh : h = h₀
  · subst hh
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Ne.symm hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [ite_eq_right hh, Finset.sum_eq_zero]
    intro i _
    have hne : ((h₀, j) : κ × ι) ≠ (h, i) := fun hc ↦ hh (congrArg Prod.fst hc).symm
    simp [hne]

variable {K : Type*} [Field K] [CharZero K] [DecidableEq ι] [Fintype κ]

omit [DecidableEq κ] in
/-- **The expansion coefficients of a Hasse derivative vanish where those of the polynomial do.**
The order of a derivative changes the block degrees by its own block degrees and nothing else, so
a coefficient of `∂_I P` in the `L`-monomials is a combination of the coefficients of `P` at the
orders `J + I'` with `I'` of the same block degrees as `I`. -/
theorem coeff_blockSubst_hasseDeriv_eq_zero {A M : Matrix ι ι K} (hAM : A * M = 1) :
    ∀ (N : ℕ) (I : κ × ι →₀ ℕ), ∑ t, I t = N →
      ∀ (Q : MvPolynomial (κ × ι) K) (J : κ × ι →₀ ℕ),
        (∀ I' : κ × ι →₀ ℕ, (∀ h, ∑ i, I' (h, i) = ∑ i, I (h, i)) → Q.coeff (J + I') = 0) →
        (blockSubst M (hasseDeriv I (blockSubst A Q))).coeff J = 0 := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro I hIN Q J hQ
    rcases eq_or_ne I 0 with rfl | hI0
    · rw [hasseDeriv_zero_apply, blockSubst_blockSubst hAM]
      simpa using hQ 0 (fun h ↦ rfl)
    · obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hI0
      obtain ⟨h₀, k⟩ := s
      set I'' : κ × ι →₀ ℕ := I - Finsupp.single ((h₀, k) : κ × ι) 1 with hI''def
      have hIs : 1 ≤ I (h₀, k) := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hs)
      have hIeq : I'' + Finsupp.single ((h₀, k) : κ × ι) 1 = I := by
        ext t
        rcases eq_or_ne t ((h₀, k) : κ × ι) with rfl | ht
        · simp only [hI''def, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · simp [hI''def, Ne.symm ht]
      have hblk : ∀ h : κ, ∑ i, I (h, i) = ∑ i, I'' (h, i) + (if h = h₀ then 1 else 0) := by
        intro h
        rw [← hIeq]
        simp only [Finsupp.add_apply]
        rw [Finset.sum_add_distrib, sum_single_block]
      have hsingle : ∑ t : κ × ι, (Finsupp.single ((h₀, k) : κ × ι) 1) t = 1 := by
        rw [Finset.sum_eq_single ((h₀, k) : κ × ι)]
        · simp
        · intro t _ ht
          simp [Ne.symm ht]
        · intro ht; exact absurd (Finset.mem_univ ((h₀, k) : κ × ι)) ht
      have hdeg : ∑ t, I'' t < N := by
        have hsum := congrArg (fun f : κ × ι →₀ ℕ ↦ ∑ t, f t) hIeq
        simp only [Finsupp.add_apply, Finset.sum_add_distrib, hsingle] at hsum
        omega
      set c : ℕ := I''.prod fun j k' ↦ (k' + (Finsupp.single ((h₀, k) : κ × ι) 1) j).choose k'
        with hcdef
      have hc : 0 < c := by
        rw [hcdef, Finsupp.prod]
        exact Finset.prod_pos fun j _ ↦ Nat.choose_pos (Nat.le_add_right _ _)
      have hcomp : hasseDeriv I'' (hasseDeriv (Finsupp.single ((h₀, k) : κ × ι) 1)
          (blockSubst A Q)) = (c : ℕ) • hasseDeriv I (blockSubst A Q) := by
        rw [hasseDeriv_comp, hIeq]
      have hzero : (blockSubst M (hasseDeriv I'' (hasseDeriv (Finsupp.single
          ((h₀, k) : κ × ι) 1) (blockSubst A Q)))).coeff J = 0 := by
        rw [hasseDeriv_single_one, pderiv_blockSubst]
        rw [map_sum, map_sum, coeff_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [map_smul, map_smul, coeff_smul, smul_eq_mul]
        have hzz := ih (∑ t, I'' t) hdeg I'' rfl (pderiv ((h₀, j) : κ × ι) Q) J ?_
        · rw [hzz, mul_zero]
        · intro I''' hI'''
          rw [← hasseDeriv_single_one, hasseDeriv_coeff]
          have : Q.coeff (J + I''' + Finsupp.single ((h₀, j) : κ × ι) 1) = 0 := by
            rw [add_assoc]
            refine hQ _ fun h ↦ ?_
            simp only [Finsupp.add_apply]
            rw [Finset.sum_add_distrib, sum_single_block, hI''' h, hblk h]
          rw [this, mul_zero]
      rw [hcomp, map_nsmul, coeff_smul, nsmul_eq_mul] at hzero
      have hcK : (c : K) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
      exact (mul_eq_zero.mp hzero).resolve_left hcK

end Vanishing

/-! ### The monomials of a fixed multidegree -/

section Monomials

theorem IsMultiHomogeneous.coeff_hasseDeriv {d : κ → ℕ} {P : MvPolynomial (κ × ι) R}
    (hP : IsMultiHomogeneous d P) {I ν : κ × ι →₀ ℕ} (hν : (hasseDeriv I P).coeff ν ≠ 0) (h : κ) :
    ∑ i, ν (h, i) + ∑ i, I (h, i) = d h := by
  rw [hasseDeriv_coeff] at hν
  have hc : P.coeff (ν + I) ≠ 0 := fun hc ↦ hν (by rw [hc, mul_zero])
  rw [← hP hc h, ← Finset.sum_add_distrib]
  rfl

/-- **A Hasse derivative of a multihomogeneous polynomial is multihomogeneous**, of the
multidegree reduced in each block by the order of differentiation in that block. -/
theorem IsMultiHomogeneous.hasseDeriv {d : κ → ℕ} {P : MvPolynomial (κ × ι) R}
    (hP : IsMultiHomogeneous d P) (I : κ × ι →₀ ℕ) :
    IsMultiHomogeneous (fun h ↦ d h - ∑ i, I (h, i)) (hasseDeriv I P) := by
  intro ν hν h
  have h1 := hP.coeff_hasseDeriv hν h
  change ∑ i, ν (h, i) = d h - ∑ i, I (h, i)
  omega

section TotalDegree

variable [Fintype κ]

/-- Every monomial of a multihomogeneous polynomial has total degree `∑ h, d h`. -/
theorem IsMultiHomogeneous.sum_eq {d : κ → ℕ} {P : MvPolynomial (κ × ι) R}
    (hP : IsMultiHomogeneous d P) {ν : κ × ι →₀ ℕ} (hν : P.coeff ν ≠ 0) :
    ∑ t, ν t = ∑ h, d h := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun h _ ↦ hP hν h

end TotalDegree

variable [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Splitting a monomial into its blocks.** -/
noncomputable def blockSplit : (κ × ι →₀ ℕ) ≃ (κ → ι →₀ ℕ) :=
  Finsupp.equivFunOnFinite.trans <| (Equiv.curry κ ι ℕ).trans <|
    Equiv.piCongrRight fun _ ↦ Finsupp.equivFunOnFinite.symm

omit [DecidableEq ι] [DecidableEq κ] in
@[simp]
theorem blockSplit_apply (ν : κ × ι →₀ ℕ) (h : κ) (i : ι) : blockSplit ν h i = ν (h, i) := rfl

/-- **The monomials of multidegree `d`**: the coefficient space of the multihomogeneous
polynomials of multidegree `d`. -/
noncomputable def multiMons (d : κ → ℕ) : Finset (κ × ι →₀ ℕ) :=
  (Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h)).map
    (blockSplit (κ := κ) (ι := ι)).symm.toEmbedding

@[simp]
theorem mem_multiMons {d : κ → ℕ} {ν : κ × ι →₀ ℕ} :
    ν ∈ multiMons d ↔ ∀ h, ∑ i, ν (h, i) = d h := by
  rw [multiMons, Finset.mem_map_equiv]
  simp only [Fintype.mem_piFinset, Finset.mem_finsuppAntidiag, Equiv.symm_symm]
  have hsum : ∀ (μ : κ × ι →₀ ℕ) (h : κ),
      (Finset.univ : Finset ι).sum ⇑(blockSplit μ h) = ∑ i, μ (h, i) :=
    fun μ h ↦ Finset.sum_congr rfl fun i _ ↦ blockSplit_apply μ h i
  constructor
  · intro hν h
    rw [← hsum ν h]
    exact (hν h).1
  · intro hν h
    exact ⟨by rw [hsum ν h]; exact hν h, Finset.subset_univ _⟩

theorem card_multiMons (d : κ → ℕ) :
    #(multiMons (ι := ι) d)
      = #(Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h)) :=
  Finset.card_map _

/-- Membership in `multiMons` read on the split monomial, which is the form the counting of
Layer 5.2 consumes. -/
theorem mem_multiMons_iff_blockSplit_mem {d : κ → ℕ} {ν : κ × ι →₀ ℕ} :
    ν ∈ multiMons d ↔ blockSplit ν
      ∈ Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h) := by
  rw [multiMons, Finset.mem_map_equiv, Equiv.symm_symm]

/-- Each exponent of a monomial of multidegree `d` is at most the degree of its block. -/
theorem le_of_mem_multiMons {d : κ → ℕ} {ν : κ × ι →₀ ℕ} (hν : ν ∈ multiMons d) (t : κ × ι) :
    ν t ≤ d t.1 := by
  obtain ⟨h, i⟩ := t
  rw [← mem_multiMons.mp hν h]
  exact Finset.single_le_sum (f := fun i ↦ ν (h, i)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- The monomials of a given multidegree are never exhausted: putting the whole degree of each
block on one variable gives one. -/
theorem multiMons_nonempty [Nonempty ι] (d : κ → ℕ) : (multiMons (ι := ι) d).Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨blockSplit.symm fun h ↦ Finsupp.single i₀ (d h), mem_multiMons.mpr fun h ↦ ?_⟩
  have hval : ∀ i, (blockSplit.symm fun h ↦ Finsupp.single i₀ (d h) : κ × ι →₀ ℕ) (h, i)
      = Finsupp.single i₀ (d h) i := by
    intro i
    rw [← blockSplit_apply, Equiv.apply_symm_apply]
  rw [Finset.sum_congr rfl fun i _ ↦ hval i, Finset.sum_eq_single i₀]
  · exact Finsupp.single_eq_same
  · exact fun i _ hi ↦ Finsupp.single_eq_of_ne hi
  · exact fun hi ↦ absurd (Finset.mem_univ i₀) hi

/-- **A crude count of the monomials of multidegree `d`**, enough to make `log #multiMons d` a
constant times `∑ h, d h`. -/
theorem card_multiMons_le (d : κ → ℕ) :
    #(multiMons (ι := ι) d) ≤ ∏ _t : κ × ι, (d _t.1 + 1) := by
  classical
  have hcard : ∏ t : κ × ι, (d t.1 + 1)
      = #(Fintype.piFinset fun t : κ × ι ↦ Finset.range (d t.1 + 1)) := by
    rw [Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun t _ ↦ (Finset.card_range _).symm
  rw [hcard]
  refine Finset.card_le_card_of_injOn (fun ν ↦ (⇑ν : κ × ι → ℕ)) (fun ν hν ↦ ?_)
    (fun a _ b _ hab ↦ DFunLike.coe_injective hab)
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  exact fun t ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (le_of_mem_multiMons (Finset.mem_coe.mp hν) t))

end Monomials

/-! ### The coefficient vector of a multihomogeneous polynomial -/

section OfMulti

variable {K : Type*} [Field K] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {d : κ → ℕ}

/-- **The polynomial named by a coefficient vector on the monomials of multidegree `d`.** -/
noncomputable def ofMulti (d : κ → ℕ) :
    ((multiMons (ι := ι) d) → K) →ₗ[K] MvPolynomial (κ × ι) K :=
  ∑ ν : (multiMons (ι := ι) d), (monomial (ν : κ × ι →₀ ℕ)).comp (LinearMap.proj ν)

theorem ofMulti_apply (x : (multiMons (ι := ι) d) → K) :
    ofMulti d x = ∑ ν : (multiMons (ι := ι) d), monomial (ν : κ × ι →₀ ℕ) (x ν) := by
  simp [ofMulti, LinearMap.sum_apply]

@[simp]
theorem coeff_ofMulti (x : (multiMons (ι := ι) d) → K) (ν : (multiMons (ι := ι) d)) :
    (ofMulti d x).coeff (ν : κ × ι →₀ ℕ) = x ν := by
  rw [ofMulti_apply, MvPolynomial.coeff_sum, Finset.sum_eq_single ν ?_ (by simp)]
  · simp [coeff_monomial]
  · intro μ _ hμ
    rw [coeff_monomial]
    exact ite_eq_right fun h ↦ absurd (Subtype.ext h) hμ

theorem coeff_ofMulti_of_notMem (x : (multiMons (ι := ι) d) → K) {ν : κ × ι →₀ ℕ}
    (hν : ν ∉ multiMons (ι := ι) d) : (ofMulti d x).coeff ν = 0 := by
  rw [ofMulti_apply, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  have hne : (μ : κ × ι →₀ ℕ) ≠ ν := fun h ↦ hν (h ▸ μ.2)
  simp [coeff_monomial, hne]

theorem isMultiHomogeneous_ofMulti (x : (multiMons (ι := ι) d) → K) :
    IsMultiHomogeneous d (ofMulti d x) := by
  intro ν hν h
  by_contra hc
  exact hν (coeff_ofMulti_of_notMem x (fun hm ↦ hc (mem_multiMons.mp hm h)))

theorem ofMulti_injective : Function.Injective (ofMulti (K := K) (ι := ι) d) := by
  intro x y h
  funext ν
  rw [← coeff_ofMulti x ν, h, coeff_ofMulti]

/-- **The expansion of a substituted auxiliary polynomial**: each coefficient is the linear
form in the unknowns whose vanishing Siegel's lemma imposes. -/
theorem coeff_blockSubst_ofMulti (M : Matrix ι ι K) (x : (multiMons (ι := ι) d) → K)
    (N : κ × ι →₀ ℕ) :
    (blockSubst M (ofMulti d x)).coeff N
      = ∑ ν : (multiMons (ι := ι) d),
          x ν * (blockSubst M (monomial (ν : κ × ι →₀ ℕ) (1 : K))).coeff N := by
  rw [ofMulti_apply, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [show (monomial (ν : κ × ι →₀ ℕ) (x ν) : MvPolynomial (κ × ι) K)
      = C (x ν) * monomial (ν : κ × ι →₀ ℕ) 1 by rw [C_mul_monomial, mul_one],
    map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, coeff_C_mul]

theorem ofMulti_eq_zero_iff (x : (multiMons (ι := ι) d) → K) :
    ofMulti d x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext ν
    rw [← coeff_ofMulti x ν, h]
    simp
  · rintro rfl
    simp

end OfMulti

end MvPolynomial

end
end Upstream113

-- Upstream file DiophantineApproximation/FormIndex.lean
section Upstream114
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






/-!
# The index of a polynomial along a family of linear forms

Bombieri–Gubler's Definition 7.5.17. For `m` blocks of variables `X h : ι → K`, nonzero linear
forms `M h` on the `h`-th block and weights `d h`, the ideal `I(t; d; M)` is generated by the
products `∏ h, M h (X h) ^ (j h)` with `∑ h, j h / d h ≥ t`, and the **index of `P` along `M`**
is the supremum of the `t` for which `P` lies in `I(t; d; M)`.

The file is short because the index is not a new construction. Choose in each block a coordinate
`i₀ h` at which `M h` does not vanish and solve `M h = X (h, i₀ h)` for that one variable: the
ideal becomes a **monomial** ideal, and membership in a monomial ideal is a condition on each
monomial separately. So the index along the forms is the weighted order of
`DiophantineApproximation/WeightedOrder.lean` in the transformed coordinates, for the weights
that see only the coordinates `i₀ h`, and every property below is a property of that order.

## Main definitions

* `MvPolynomial.blockForm`: the linear form `M h` evaluated on the `h`-th block of variables.
* `MvPolynomial.substForm` and `MvPolynomial.substFormInv`: the change of coordinates that puts
  `M h` in place of `X (h, i₀ h)`, and its inverse.
* `MvPolynomial.formIdeal`: the ideal `I(t; d; M)` of Definition 7.5.17, and
  `MvPolynomial.monIdeal` the monomial ideal it becomes in the transformed coordinates.
* `MvPolynomial.formIndex`: **the index along the forms**.
* `MvPolynomial.formWeight`: the weights that read off the exponent of `X (h, i₀ h)`.

## Main results

* `MvPolynomial.mem_monIdeal_iff`: a polynomial lies in the monomial ideal exactly when its
  weighted order is at least `t`; `MvPolynomial.orderIdeal` is the ideal that makes this a
  statement about two ideals.
* `MvPolynomial.mem_formIdeal_iff`: the change of coordinates carries one ideal to the other.
* `MvPolynomial.formIndex_eq_weightedOrder`: **the index along the forms is the weighted order
  in the transformed coordinates**, the identity the rest of the file runs on.
* `MvPolynomial.formIndex_eq_top_iff`, `MvPolynomial.le_formIndex_add` and
  `MvPolynomial.formIndex_mul`: **the index is a valuation**, as in Layer 2.3.
* `MvPolynomial.formIndex_smul`: rescaling the forms changes nothing, which is what lets the
  consumers normalize `M h (i₀ h)` to `1`.
* `MvPolynomial.IsMultiHomogeneous.substForm` and `MvPolynomial.IsMultiHomogeneous.substFormInv`:
  the change of coordinates is linear in each block, so it preserves multihomogeneity.

## Implementation notes

⚠ **The change of coordinates is a row replacement, not a matrix.** Layer 5.2's
`MvPolynomial.blockSubst` applies one matrix to every block, which is what the Subspace Theorem's
linear forms need; here the forms differ from block to block and only one row of each block is
touched. Writing `substForm` and `substFormInv` directly as substitutions makes their mutual
inverseness four lines on the generators — no family of matrices, no determinant and no matrix
inverse anywhere.

⚠ **A weight of `0` is what makes the dictionary work.** `formWeight` gives the weight
`(d h)⁻¹` to `X (h, i₀ h)` and `0` to every other variable, so the weighted order counts only
the exponents of the transformed forms. This is legitimate because
`MvPolynomial.weightedOrder` allows a zero weight and makes the variable invisible to the order,
which is exactly the intended behaviour here and the opposite of what an infinite weight would
do.

⚠ **The ideal is mentioned twice and then never again.** `mem_formIdeal_iff` and
`mem_monIdeal_iff` are the only places where an ideal appears; after
`formIndex_eq_weightedOrder` everything is about supports. The ideal is kept in the *definition*
because it is the book's, and because it is what makes the index visibly independent of the
choice of `i₀`: the definition never mentions `i₀`, only the theorem that computes it does.

⚠ **The valuation properties ask that the forms be nonzero, and only for that reason.**
`formIndex_eq_top_iff`, `le_formIndex_add` and `formIndex_mul` all carry `∀ h, M h ≠ 0`, which
is used exactly once, to produce a coordinate `i₀ h` where `M h` survives
(`MvPolynomial.exists_forall_apply_ne_zero`). With a zero form the ideal `I(t; d; M)` is the
zero ideal for every `t > 0` and the index of every nonzero polynomial is `0`, so the statements
are false as they stand and true after replacing the index by `0`; none of that is needed.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Definition 7.5.17 and 7.5.18.

This is Layer 5.3 of the `DiophantineApproximation` roadmap.
-/

section

noncomputable section

open Finset

open scoped ENNReal

namespace MvPolynomial

/-! ### The ideal of high weighted order -/

/-- A `Finset`-indexed product of powers of variables is a monomial. -/
theorem prod_X_pow_eq_monomial_finset_sum {σ α R : Type*} [CommSemiring R] (s : Finset α)
    (f : α → σ) (j : α → ℕ) :
    ∏ a ∈ s, (X (f a) : MvPolynomial σ R) ^ j a
      = monomial (∑ a ∈ s, Finsupp.single (f a) (j a)) 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq_monomial,
        monomial_mul_monomial, one_mul]

/-- **The ideal of polynomials of weighted order at least `c`.** It is an ideal because the
weighted order is superadditive on products and ultrametric on sums. -/
def orderIdeal (R : Type*) [CommRing R] {σ : Type*} (w : σ → ℝ≥0∞) (c : ℝ≥0∞) :
    Ideal (MvPolynomial σ R) where
  carrier := {Q | c ≤ weightedOrder w Q}
  add_mem' := fun {P Q} hP hQ ↦
    le_trans (le_min (hP : c ≤ weightedOrder w P) (hQ : c ≤ weightedOrder w Q))
      (le_weightedOrder_add w P Q)
  zero_mem' := by simp
  smul_mem' := fun a {Q} hQ ↦ by
    have h1 : c ≤ weightedOrder w (a * Q) :=
      le_trans (hQ : c ≤ weightedOrder w Q) (le_trans le_add_self (add_le_weightedOrder_mul w a Q))
    simpa [smul_eq_mul] using h1

@[simp]
theorem mem_orderIdeal {R : Type*} [CommRing R] {σ : Type*} {w : σ → ℝ≥0∞} {c : ℝ≥0∞}
    {Q : MvPolynomial σ R} : Q ∈ orderIdeal R w c ↔ c ≤ weightedOrder w Q := Iff.rfl

variable {K : Type*} [Field K] {κ ι : Type*}

/-! ### The monomial of a block-exponent -/

section MonExp

variable [Fintype κ]

theorem prod_X_pow_blockDiag (i₀ : κ → ι) (j : κ → ℕ) :
    ∏ h, (X (h, i₀ h) : MvPolynomial (κ × ι) K) ^ j h
      = monomial (∑ h, Finsupp.single ((h, i₀ h) : κ × ι) (j h)) 1 :=
  prod_X_pow_eq_monomial_finset_sum _ _ _

variable [DecidableEq ι]

theorem blockDiag_exp_apply (i₀ : κ → ι) (j : κ → ℕ) (h : κ) (i : ι) :
    (∑ h', Finsupp.single ((h', i₀ h') : κ × ι) (j h')) (h, i) = if i = i₀ h then j h else 0 := by
  classical
  rw [Finset.sum_apply',
    Finset.sum_eq_single_of_mem h (Finset.mem_univ h)
      (fun h' _ hne ↦ by simp [Prod.mk.injEq, hne]),
    Finsupp.single_apply]
  by_cases hi : i = i₀ h
  · subst hi; simp
  · simp [Prod.mk.injEq, hi, Ne.symm hi]

end MonExp

/-! ### The weights of the index along the forms -/

section Weight

variable [Fintype κ] [DecidableEq ι]

/-- The weights that read off the exponent of `X (h, i₀ h)`, scaled by `d h`. Every other
variable has weight `0` and is invisible to the order. -/
def formWeight (i₀ : κ → ι) (d : κ → ℝ) : κ × ι → ℝ≥0∞ :=
  fun p ↦ if p.2 = i₀ p.1 then ENNReal.ofReal (d p.1)⁻¹ else 0

variable [Finite ι]

theorem weight_formWeight {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) (i₀ : κ → ι) (ν : κ × ι →₀ ℕ) :
    Finsupp.weight (formWeight i₀ d) ν
      = ENNReal.ofReal (∑ h, (ν (h, i₀ h) : ℝ) / d h) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
    ENNReal.ofReal_sum_of_nonneg fun h _ ↦ div_nonneg (Nat.cast_nonneg _) (hd h)]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem (i₀ h) (Finset.mem_univ _)
      (fun i _ hi ↦ by simp [formWeight, hi])]
  simp only [formWeight, ite_true]
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    div_eq_mul_inv]

theorem weight_blockDiag_exp {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) (i₀ : κ → ι) (j : κ → ℕ) :
    Finsupp.weight (formWeight i₀ d) (∑ h, Finsupp.single ((h, i₀ h) : κ × ι) (j h))
      = ENNReal.ofReal (∑ h, (j h : ℝ) / d h) := by
  rw [weight_formWeight hd]
  refine congrArg _ (Finset.sum_congr rfl fun h _ ↦ ?_)
  rw [blockDiag_exp_apply]
  simp

end Weight

/-! ### The two ideals of Definition 7.5.17 -/

section Ideals

variable [Fintype κ] [DecidableEq ι]

/-- The ideal generated by the monomials `∏ h, X (h, i₀ h) ^ j h` with `∑ h, j h / d h ≥ t`. -/
def monIdeal (t : ℝ) (d : κ → ℝ) (i₀ : κ → ι) : Ideal (MvPolynomial (κ × ι) K) :=
  Ideal.span {p | ∃ j : κ → ℕ, t ≤ ∑ h, (j h : ℝ) / d h ∧
    p = ∏ h, (X (h, i₀ h) : MvPolynomial (κ × ι) K) ^ j h}

variable [Finite ι]

/-- **The monomial ideal is exactly the polynomials of high weighted order.** -/
theorem mem_monIdeal_iff {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) (i₀ : κ → ι) (t : ℝ)
    (Q : MvPolynomial (κ × ι) K) :
    Q ∈ monIdeal t d i₀ ↔ ENNReal.ofReal t ≤ weightedOrder (formWeight i₀ d) Q := by
  classical
  constructor
  · intro hQ
    refine (Ideal.span_le.mpr ?_ : monIdeal t d i₀ ≤ orderIdeal K (formWeight i₀ d) _) hQ
    rintro p ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, mem_orderIdeal, prod_X_pow_blockDiag,
      weightedOrder_monomial (one_ne_zero), weight_blockDiag_exp hd]
    exact ENNReal.ofReal_le_ofReal hj
  · intro hQ
    rw [Q.as_sum]
    refine Ideal.sum_mem _ fun ν hν ↦ ?_
    have hle : (∑ h, Finsupp.single ((h, i₀ h) : κ × ι) (ν (h, i₀ h))) ≤ ν := by
      intro p
      obtain ⟨h, i⟩ := p
      rw [blockDiag_exp_apply]
      by_cases hi : i = i₀ h
      · subst hi; simp
      · simp [hi]
    have hsplit : monomial ν (Q.coeff ν)
        = monomial (ν - ∑ h, Finsupp.single ((h, i₀ h) : κ × ι) (ν (h, i₀ h))) (Q.coeff ν)
          * ∏ h, (X (h, i₀ h) : MvPolynomial (κ × ι) K) ^ ν (h, i₀ h) := by
      rw [prod_X_pow_blockDiag, monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hle]
    rw [hsplit]
    refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨fun h ↦ ν (h, i₀ h), ?_, rfl⟩)
    have hw := le_trans hQ (weightedOrder_le_of_coeff_ne_zero
      (w := formWeight i₀ d) (mem_support_iff.mp hν))
    rw [weight_formWeight hd] at hw
    exact (ENNReal.ofReal_le_ofReal_iff
      (Finset.sum_nonneg fun h _ ↦ div_nonneg (Nat.cast_nonneg _) (hd h))).mp hw

end Ideals

/-! ### The forms and the change of coordinates -/

section Subst

variable [Fintype ι] [DecidableEq ι]

/-- The linear form `M h` evaluated on the `h`-th block of variables. -/
def blockForm (M : κ → ι → K) (h : κ) : MvPolynomial (κ × ι) K :=
  ∑ i, C (M h i) * X (h, i)

variable (i₀ : κ → ι) (M : κ → ι → K)

/-- The substitution that puts the form `M h` in place of the variable `X (h, i₀ h)` and leaves
every other variable alone. -/
def substForm : MvPolynomial (κ × ι) K →ₐ[K] MvPolynomial (κ × ι) K :=
  aeval fun p : κ × ι ↦ if p.2 = i₀ p.1 then blockForm M p.1 else X p

/-- The inverse of `MvPolynomial.substForm`: it solves `M h = X (h, i₀ h)` for the variable
`X (h, i₀ h)`. -/
def substFormInv : MvPolynomial (κ × ι) K →ₐ[K] MvPolynomial (κ × ι) K :=
  aeval fun p : κ × ι ↦ if p.2 = i₀ p.1 then
      C (M p.1 (i₀ p.1))⁻¹ *
        (X p - ∑ i ∈ univ.erase (i₀ p.1), C (M p.1 i) * X ((p.1, i) : κ × ι))
    else X p

@[simp]
theorem substForm_X_self (h : κ) : substForm i₀ M (X (h, i₀ h)) = blockForm M h := by
  simp [substForm]

theorem substForm_X_of_ne {h : κ} {i : ι} (hi : i ≠ i₀ h) :
    substForm i₀ M (X (h, i)) = X (h, i) := by
  simp [substForm, hi]

@[simp]
theorem substFormInv_X_self (h : κ) :
    substFormInv i₀ M (X (h, i₀ h))
      = C (M h (i₀ h))⁻¹ *
        (X (h, i₀ h) - ∑ i ∈ univ.erase (i₀ h), C (M h i) * X ((h, i) : κ × ι)) := by
  simp [substFormInv]

theorem substFormInv_X_of_ne {h : κ} {i : ι} (hi : i ≠ i₀ h) :
    substFormInv i₀ M (X (h, i)) = X (h, i) := by
  simp [substFormInv, hi]

variable {i₀ M}

theorem substForm_substFormInv (hM : ∀ h, M h (i₀ h) ≠ 0) (P : MvPolynomial (κ × ι) K) :
    substForm i₀ M (substFormInv i₀ M P) = P := by
  have key : (substForm i₀ M).comp (substFormInv i₀ M)
      = AlgHom.id K (MvPolynomial (κ × ι) K) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    rcases eq_or_ne i (i₀ h) with rfl | hi
    · rw [AlgHom.comp_apply, substFormInv_X_self, map_mul, MvPolynomial.algHom_C, map_sub,
        substForm_X_self, map_sum, AlgHom.id_apply]
      have hrest : ∑ i ∈ univ.erase (i₀ h), substForm i₀ M (C (M h i) * X ((h, i) : κ × ι))
          = ∑ i ∈ univ.erase (i₀ h), C (M h i) * X ((h, i) : κ × ι) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
          substForm_X_of_ne i₀ M (Finset.mem_erase.mp hi).1]
      rw [MvPolynomial.algebraMap_eq, hrest, blockForm,
        ← Finset.sum_erase_add _ _ (Finset.mem_univ (i₀ h)), add_sub_cancel_left,
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hM h), map_one, one_mul]
    · rw [AlgHom.comp_apply, substFormInv_X_of_ne i₀ M hi, substForm_X_of_ne i₀ M hi,
        AlgHom.id_apply]
  exact congrArg (fun f ↦ f P) key

theorem substFormInv_substForm (hM : ∀ h, M h (i₀ h) ≠ 0) (P : MvPolynomial (κ × ι) K) :
    substFormInv i₀ M (substForm i₀ M P) = P := by
  have key : (substFormInv i₀ M).comp (substForm i₀ M)
      = AlgHom.id K (MvPolynomial (κ × ι) K) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    rcases eq_or_ne i (i₀ h) with rfl | hi
    · rw [AlgHom.comp_apply, substForm_X_self, blockForm, map_sum, AlgHom.id_apply,
        ← Finset.sum_erase_add _ _ (Finset.mem_univ (i₀ h))]
      have hrest : ∑ i ∈ univ.erase (i₀ h), substFormInv i₀ M (C (M h i) * X ((h, i) : κ × ι))
          = ∑ i ∈ univ.erase (i₀ h), C (M h i) * X ((h, i) : κ × ι) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
          substFormInv_X_of_ne i₀ M (Finset.mem_erase.mp hi).1]
      rw [hrest, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
        substFormInv_X_self, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ (hM h), map_one, one_mul]
      ring
    · rw [AlgHom.comp_apply, substForm_X_of_ne i₀ M hi, substFormInv_X_of_ne i₀ M hi,
        AlgHom.id_apply]
  exact congrArg (fun f ↦ f P) key

theorem substForm_injective (hM : ∀ h, M h (i₀ h) ≠ 0) :
    Function.Injective (substForm i₀ M) :=
  Function.LeftInverse.injective (substFormInv_substForm hM)

theorem substFormInv_injective (hM : ∀ h, M h (i₀ h) ≠ 0) :
    Function.Injective (substFormInv i₀ M) :=
  Function.LeftInverse.injective (substForm_substFormInv hM)

variable [Fintype κ] in
/-- **The ideal `I(t; d; M)` of Definition 7.5.17**: the ideal generated by the products
`∏ h, M h (X h) ^ j h` whose weighted order `∑ h, j h / d h` is at least `t`. -/
def formIdeal (t : ℝ) (d : κ → ℝ) (M : κ → ι → K) : Ideal (MvPolynomial (κ × ι) K) :=
  Ideal.span {p | ∃ j : κ → ℕ, t ≤ ∑ h, (j h : ℝ) / d h ∧ p = ∏ h, blockForm M h ^ j h}

end Subst

/-! ### The index along the forms -/

section Index

variable [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [Fintype κ] in
theorem substFormInv_blockForm {i₀ : κ → ι} {M : κ → ι → K} (hM : ∀ h, M h (i₀ h) ≠ 0) (h : κ) :
    substFormInv i₀ M (blockForm M h) = X (h, i₀ h) := by
  have := substFormInv_substForm hM (X ((h, i₀ h) : κ × ι))
  rwa [substForm_X_self] at this

/-- **The change of coordinates carries the monomial ideal to the ideal of Definition
7.5.17.** -/
theorem mem_formIdeal_iff {i₀ : κ → ι} {M : κ → ι → K} (hM : ∀ h, M h (i₀ h) ≠ 0) (t : ℝ)
    (d : κ → ℝ) (P : MvPolynomial (κ × ι) K) :
    P ∈ formIdeal t d M ↔ substFormInv i₀ M P ∈ monIdeal t d i₀ := by
  have hfwd : formIdeal t d M ≤ Ideal.comap (substFormInv i₀ M).toRingHom (monIdeal t d i₀) := by
    refine Ideal.span_le.mpr ?_
    rintro p ⟨j, hj, rfl⟩
    refine Ideal.mem_comap.mpr (Ideal.subset_span ⟨j, hj, ?_⟩)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_prod]
    exact Finset.prod_congr rfl fun h _ ↦ by rw [map_pow, substFormInv_blockForm hM]
  have hbwd : monIdeal t d i₀ ≤ Ideal.comap (substForm i₀ M).toRingHom (formIdeal t d M) := by
    refine Ideal.span_le.mpr ?_
    rintro p ⟨j, hj, rfl⟩
    refine Ideal.mem_comap.mpr (Ideal.subset_span ⟨j, hj, ?_⟩)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_prod]
    exact Finset.prod_congr rfl fun h _ ↦ by rw [map_pow, substForm_X_self]
  refine ⟨fun hP ↦ hfwd hP, fun hP ↦ ?_⟩
  have := hbwd hP
  rwa [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    substForm_substFormInv hM] at this

/-- **Layer 5.3. The index of `P` along the forms `M`** (Bombieri–Gubler, Definition 7.5.17):
the supremum of the `t` for which `P` lies in the ideal `I(t; d; M)`. -/
def formIndex (d : κ → ℝ) (M : κ → ι → K) (P : MvPolynomial (κ × ι) K) : ℝ≥0∞ :=
  ⨆ t : ℝ, ⨆ _ : P ∈ formIdeal t d M, ENNReal.ofReal t

/-- **The index along the forms is the weighted order in the transformed coordinates.**
Everything below is this identity and a theorem of
`DiophantineApproximation/WeightedOrder.lean`. -/
theorem formIndex_eq_weightedOrder {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) {i₀ : κ → ι} {M : κ → ι → K}
    (hM : ∀ h, M h (i₀ h) ≠ 0) (P : MvPolynomial (κ × ι) K) :
    formIndex d M P = weightedOrder (formWeight i₀ d) (substFormInv i₀ M P) := by
  have hmem : ∀ t : ℝ, P ∈ formIdeal t d M ↔
      ENNReal.ofReal t ≤ weightedOrder (formWeight i₀ d) (substFormInv i₀ M P) := fun t ↦ by
    rw [mem_formIdeal_iff hM, mem_monIdeal_iff hd]
  refine le_antisymm (iSup_le fun t ↦ iSup_le fun ht ↦ (hmem t).mp ht) (le_of_forall_lt ?_)
  intro c hc
  obtain ⟨c', hcc', hc'ω⟩ := exists_between hc
  have hc'top : c' ≠ ⊤ := ne_top_of_lt hc'ω
  have hc'eq : ENNReal.ofReal c'.toReal = c' := ENNReal.ofReal_toReal hc'top
  refine lt_of_lt_of_le hcc' ?_
  rw [← hc'eq]
  exact le_iSup_of_le c'.toReal
    (le_iSup_of_le ((hmem c'.toReal).mpr (by rw [hc'eq]; exact hc'ω.le)) le_rfl)

end Index

/-! ### Multihomogeneity -/

section MultiHom

variable [Fintype ι] [DecidableEq ι] [Finite κ] [DecidableEq κ]

omit [DecidableEq ι] [Finite κ] in
theorem isWeightedHomogeneous_blockForm (M : κ → ι → K) (h : κ) (i : ι) :
    IsWeightedHomogeneous (blockWeight κ ι) (blockForm M h) (blockWeight κ ι (h, i)) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun i' _ ↦ ?_
  have hX := isWeightedHomogeneous_X K (blockWeight κ ι) ((h, i') : κ × ι)
  simpa [blockWeight] using hX.C_mul (M h i')

omit [DecidableEq ι] in
theorem isMultiHomogeneous_aeval {d : κ → ℕ} {g : κ × ι → MvPolynomial (κ × ι) K}
    (hg : ∀ p, IsWeightedHomogeneous (blockWeight κ ι) (g p) (blockWeight κ ι p))
    {P : MvPolynomial (κ × ι) K} (hP : IsMultiHomogeneous d P) :
    IsMultiHomogeneous d (aeval g P) := by
  rw [isMultiHomogeneous_iff] at hP ⊢
  exact IsWeightedHomogeneous.aeval hg hP

omit [DecidableEq κ] in
/-- **The change of coordinates preserves multihomogeneity**: it is linear in each block. -/
theorem IsMultiHomogeneous.substForm {d : κ → ℕ} {P : MvPolynomial (κ × ι) K}
    (hP : IsMultiHomogeneous d P) (i₀ : κ → ι) (M : κ → ι → K) :
    IsMultiHomogeneous d (MvPolynomial.substForm i₀ M P) := by
  classical
  refine isMultiHomogeneous_aeval (fun p ↦ ?_) hP
  obtain ⟨h, i⟩ := p
  by_cases hi : i = i₀ h
  · simpa [hi] using isWeightedHomogeneous_blockForm M h i
  · simpa [hi] using isWeightedHomogeneous_X K (blockWeight κ ι) ((h, i) : κ × ι)

omit [DecidableEq κ] in
/-- **The inverse change of coordinates preserves multihomogeneity.** -/
theorem IsMultiHomogeneous.substFormInv {d : κ → ℕ} {P : MvPolynomial (κ × ι) K}
    (hP : IsMultiHomogeneous d P) (i₀ : κ → ι) (M : κ → ι → K) :
    IsMultiHomogeneous d (MvPolynomial.substFormInv i₀ M P) := by
  classical
  refine isMultiHomogeneous_aeval (fun p ↦ ?_) hP
  obtain ⟨h, i⟩ := p
  by_cases hi : i = i₀ h
  · have hsum : IsWeightedHomogeneous (blockWeight κ ι)
        (∑ i' ∈ univ.erase (i₀ h), C (M h i') * X ((h, i') : κ × ι))
        (blockWeight κ ι ((h, i) : κ × ι)) := by
      refine IsWeightedHomogeneous.sum _ _ _ fun i' _ ↦ ?_
      have hX := isWeightedHomogeneous_X K (blockWeight κ ι) ((h, i') : κ × ι)
      simpa [blockWeight] using hX.C_mul (M h i')
    have hX := isWeightedHomogeneous_X K (blockWeight κ ι) ((h, i) : κ × ι)
    have hsub := (hX.sub hsum).C_mul (M h (i₀ h))⁻¹
    simpa [hi] using hsub
  · simpa [hi] using isWeightedHomogeneous_X K (blockWeight κ ι) ((h, i) : κ × ι)

end MultiHom

/-! ### The valuation properties -/

section Valuation

variable [Fintype ι] [DecidableEq ι] [Fintype κ] {d : κ → ℝ} {M : κ → ι → K}

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
theorem exists_forall_apply_ne_zero (hM : ∀ h, M h ≠ 0) : ∃ i₀ : κ → ι, ∀ h, M h (i₀ h) ≠ 0 := by
  have hex : ∀ h, ∃ i, M h i ≠ 0 := fun h ↦ Function.ne_iff.mp (hM h)
  choose i₀ hi₀ using hex
  exact ⟨i₀, hi₀⟩

omit [Fintype ι] [Fintype κ] in
theorem formWeight_ne_top (i₀ : κ → ι) (dd : κ → ℝ) (p : κ × ι) : formWeight i₀ dd p ≠ ⊤ := by
  simp only [formWeight]
  split <;> simp

/-- A monomial of the transformed polynomial bounds the index from above. -/
theorem formIndex_le (hd : ∀ h, 0 ≤ d h) {i₀ : κ → ι} (hM : ∀ h, M h (i₀ h) ≠ 0)
    {P : MvPolynomial (κ × ι) K} {ν : κ × ι →₀ ℕ} (hν : (substFormInv i₀ M P).coeff ν ≠ 0) :
    formIndex d M P ≤ ENNReal.ofReal (∑ h, (ν (h, i₀ h) : ℝ) / d h) := by
  rw [formIndex_eq_weightedOrder hd hM, ← weight_formWeight hd i₀ ν]
  exact weightedOrder_le_of_coeff_ne_zero hν

/-- To bound the index from below, bound every monomial of the transformed polynomial. -/
theorem le_formIndex (hd : ∀ h, 0 ≤ d h) {i₀ : κ → ι} (hM : ∀ h, M h (i₀ h) ≠ 0)
    {P : MvPolynomial (κ × ι) K} {c : ℝ≥0∞}
    (h : ∀ ν : κ × ι →₀ ℕ, (substFormInv i₀ M P).coeff ν ≠ 0 →
      c ≤ ENNReal.ofReal (∑ h, (ν (h, i₀ h) : ℝ) / d h)) :
    c ≤ formIndex d M P := by
  rw [formIndex_eq_weightedOrder hd hM]
  exact le_weightedOrder fun ν hν ↦ by rw [weight_formWeight hd]; exact h ν hν

omit [DecidableEq ι] in
/-- **The index is `⊤` exactly at the zero polynomial.** -/
theorem formIndex_eq_top_iff (hd : ∀ h, 0 ≤ d h) (hM : ∀ h, M h ≠ 0)
    (P : MvPolynomial (κ × ι) K) : formIndex d M P = ⊤ ↔ P = 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_forall_apply_ne_zero hM
  rw [formIndex_eq_weightedOrder hd hi₀, weightedOrder_eq_top_iff (formWeight_ne_top i₀ d),
    map_eq_zero_iff _ (substFormInv_injective hi₀)]

omit [DecidableEq ι] in
/-- **The ultrametric inequality.** -/
theorem le_formIndex_add (hd : ∀ h, 0 ≤ d h) (hM : ∀ h, M h ≠ 0)
    (P Q : MvPolynomial (κ × ι) K) :
    min (formIndex d M P) (formIndex d M Q) ≤ formIndex d M (P + Q) := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_forall_apply_ne_zero hM
  rw [formIndex_eq_weightedOrder hd hi₀ P, formIndex_eq_weightedOrder hd hi₀ Q,
    formIndex_eq_weightedOrder hd hi₀ (P + Q), map_add]
  exact le_weightedOrder_add _ _ _

omit [DecidableEq ι] in
/-- **The index is additive on products.** -/
theorem formIndex_mul (hd : ∀ h, 0 ≤ d h) (hM : ∀ h, M h ≠ 0) (P Q : MvPolynomial (κ × ι) K) :
    formIndex d M (P * Q) = formIndex d M P + formIndex d M Q := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_forall_apply_ne_zero hM
  rw [formIndex_eq_weightedOrder hd hi₀ P, formIndex_eq_weightedOrder hd hi₀ Q,
    formIndex_eq_weightedOrder hd hi₀ (P * Q), map_mul]
  exact weightedOrder_mul (formWeight_ne_top i₀ d) _ _

omit [DecidableEq ι] in
@[simp]
theorem formIndex_zero :
    formIndex d M (0 : MvPolynomial (κ × ι) K) = ⊤ := by
  refine eq_top_iff.mpr (le_of_forall_lt fun c hc ↦ ?_)
  have hctop : c ≠ ⊤ := hc.ne
  refine lt_of_lt_of_le (ENNReal.lt_add_right hctop one_ne_zero) ?_
  refine le_iSup_of_le (c + 1).toReal (le_iSup_of_le (Submodule.zero_mem _) ?_)
  exact le_of_eq (ENNReal.ofReal_toReal (by simp [hctop])).symm

omit [DecidableEq ι] in
/-- **The index does not change when the forms are rescaled**: the ideal they generate does
not. -/
theorem formIndex_smul {a : κ → K} (ha : ∀ h, a h ≠ 0) (P : MvPolynomial (κ × ι) K) :
    formIndex d (fun h i ↦ a h * M h i) P = formIndex d M P := by
  have hform : ∀ h, blockForm (fun h i ↦ a h * M h i) h = C (a h) * blockForm M h := by
    intro h
    rw [blockForm, blockForm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, mul_assoc]
  have hexp : ∀ j : κ → ℕ, ∏ h, blockForm (fun h i ↦ a h * M h i) h ^ j h
      = C (∏ h, a h ^ j h) * ∏ h, blockForm M h ^ j h := by
    intro j
    rw [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun h _ ↦ by rw [hform, mul_pow, map_pow]
  have hideal : ∀ t : ℝ, formIdeal t d (fun h i ↦ a h * M h i) = formIdeal t d M := by
    intro t
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro p ⟨j, hj, rfl⟩
      rw [SetLike.mem_coe, hexp j]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, hj, rfl⟩)
    · rintro p ⟨j, hj, rfl⟩
      have hane : (∏ h, a h ^ j h) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun h _ ↦ pow_ne_zero _ (ha h)
      have hback : ∏ h, blockForm M h ^ j h
          = C (∏ h, a h ^ j h)⁻¹ * ∏ h, blockForm (fun h i ↦ a h * M h i) h ^ j h := by
        rw [hexp j, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hane, map_one, one_mul]
      rw [SetLike.mem_coe, hback]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, hj, rfl⟩)
  simp only [formIndex, hideal]

end Valuation

end MvPolynomial

end
end
end Upstream114

-- Upstream file DiophantineApproximation/PolynomialGrid.lean
section Upstream115
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/








/-!
# The grid lemma

A nonzero polynomial of degree at most `e j` in the variable `X j` cannot have all its Hasse
derivatives of order at most `e j / B` in each variable vanish at every point of the grid of
integers `|z j| ≤ B`: there are too many conditions for the degree. This is Bombieri–Gubler's
Lemma 7.5.24, the elementary ingredient of Step V of the proof of the Subspace Theorem, where the
polynomial is the auxiliary polynomial of Layer 5.2 restricted to a product of subspaces and the
grid is a box of lattice points in them.

The proof is an induction on the variables. In one variable it is a root count: each of the
`2 B + 1` integers of the grid is a root of multiplicity at least `e / B + 1`, so the polynomial
has more roots with multiplicity than its degree allows.

## Main results

* `Polynomial.exists_eval_hasseDeriv_ne_zero`: **the grid lemma in one variable**, over any
  integral domain of characteristic zero.
* `MvPolynomial.exists_eval_hasseDeriv_ne_zero`: **the grid lemma**, over a field of
  characteristic zero.
* `MvPolynomial.toPolynomial`: the specialization of all variables but one, with the degree bound
  `MvPolynomial.natDegree_toPolynomial_le` and the compatibility with the Hasse derivative in the
  surviving variable, `MvPolynomial.eval_hasseDeriv_toPolynomial`.

## Implementation notes

⚠ **The one-variable case is a count of roots, not a divisibility.** Bombieri–Gubler argue that
`f` cannot be divisible by `(∏_{|b| ≤ B} (x − b)) ^ (e/B + 1)`, whose degree exceeds `e`. Turning
that into a proof means knowing that the factors `x − b` are pairwise coprime, which over the
coefficient ring an induction on the variables would supply is a statement about a polynomial ring
in the remaining variables. Counting roots **with multiplicity** — `Polynomial.roots` already
carries them, and `Polynomial.card_roots'` bounds their number by the degree — needs no
coprimality and no unique factorization.

⚠ **The induction on the variables never substitutes a variable, and so never has to commute a
Hasse derivative past a substitution.** The statement carried along is that the derivative taken
so far does not vanish identically on the affine subspace on which the variables already handled
sit at their grid values; the inductive step specializes *all* the other variables, at an
arbitrary point of the field, to a polynomial in one variable and applies the one-variable lemma
to that. The only transport needed is `MvPolynomial.eval_hasseDeriv_toPolynomial`, between
`Polynomial.hasseDeriv` and `MvPolynomial.hasseDeriv` along a full specialization, and it is
proved monomial by monomial.

⚠ **Characteristic zero is used twice and for different reasons.** The `2 B + 1` integers of the
grid have to be distinct in the field, and a nonzero polynomial has to have a point where it does
not vanish — which is `MvPolynomial.funext` and needs the field to be infinite. Neither use needs
division, and the one-variable lemma is stated over an integral domain.

⚠ **`B` is a natural number here and a positive real in the book.** The conclusion is written
`B * i j ≤ e j` rather than `i j ≤ e j / B`, which is the same statement and avoids a floor; the
caller who wants a real bound takes the ceiling of it, and nothing in the proof cares.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Lemma 7.5.24.

This is part of Layer 5.5 of the `DiophantineApproximation` roadmap.
-/

section

open Finset

noncomputable section

namespace Polynomial

/-! ### One variable -/

/-- **The grid lemma in one variable**, Bombieri–Gubler, Lemma 7.5.24 for `N = 1`. A nonzero
polynomial of degree at most `e` over an integral domain of characteristic zero has, for every
`B ≥ 1`, an integer `z` with `|z| ≤ B` and an order `i` with `B i ≤ e` at which its `i`-th Hasse
derivative does not vanish. Otherwise each of the `2 B + 1` integers of the grid is a root of
multiplicity at least `e / B + 1`, and `(2 B + 1) (e / B + 1) > e` roots are more than the degree
allows. -/
theorem exists_eval_hasseDeriv_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {F : R[X]} (hF : F ≠ 0) {e B : ℕ} (hB : 0 < B) (hdeg : F.natDegree ≤ e) :
    ∃ z : ℤ, z.natAbs ≤ B ∧ ∃ i : ℕ, B * i ≤ e ∧ (hasseDeriv i F).eval (z : R) ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hMB : B * (e / B) ≤ e := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self e B
  have hdvd : ∀ z : ℤ, z.natAbs ≤ B → (X - C ((z : R))) ^ (e / B + 1) ∣ F := by
    intro z hz
    have h0 : (X : R[X]) ^ (e / B + 1) ∣ taylor (z : R) F := by
      rw [X_pow_dvd_iff]
      intro d hd
      rw [taylor_coeff]
      exact hcon z hz d (le_trans (Nat.mul_le_mul_left B (by omega)) hMB)
    obtain ⟨q, hq⟩ := h0
    refine ⟨taylor (-(z : R)) q, ?_⟩
    have hinv : taylor (-(z : R)) (taylor (z : R) F) = F := by
      rw [taylor_taylor, neg_add_cancel, taylor_zero]
    calc F = taylor (-(z : R)) (taylor (z : R) F) := hinv.symm
      _ = taylorAlgHom (-(z : R)) ((X : R[X]) ^ (e / B + 1) * q) := by rw [hq]; rfl
      _ = (X - C (z : R)) ^ (e / B + 1) * taylor (-(z : R)) q := by
          rw [map_mul, map_pow]
          have hx : (taylorAlgHom (-(z : R))) X = X - C (z : R) := by
            rw [show (taylorAlgHom (-(z : R))) X = taylor (-(z : R)) X from rfl, taylor_X, map_neg,
              ← sub_eq_add_neg]
          rw [hx]
          rfl
  have hmul : ∀ z : ℤ, z.natAbs ≤ B → e / B + 1 ≤ rootMultiplicity ((z : R)) F :=
    fun z hz ↦ (le_rootMultiplicity_iff hF).mpr (hdvd z hz)
  set Z : Finset R := (Finset.Icc (-(B : ℤ)) (B : ℤ)).image (fun z : ℤ ↦ (z : R)) with hZ
  have hcard : #Z = 2 * B + 1 := by
    rw [hZ, Finset.card_image_of_injective _ Int.cast_injective, Int.card_Icc]
    omega
  have hcount : ∀ z ∈ Z, e / B + 1 ≤ F.roots.count z := by
    intro z hzZ
    rw [hZ, Finset.mem_image] at hzZ
    obtain ⟨w, hw, rfl⟩ := hzZ
    rw [Finset.mem_Icc] at hw
    rw [count_roots]
    exact hmul w (by omega)
  have hsub : Z ⊆ F.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, ← Multiset.count_pos]
    exact lt_of_lt_of_le (Nat.succ_pos _) (hcount z hz)
  have h1 : ∑ z ∈ Z, F.roots.count z ≤ Multiset.card F.roots := by
    rw [← Multiset.toFinset_sum_count_eq F.roots]
    exact Finset.sum_le_sum_of_subset hsub
  have h2 : #Z * (e / B + 1) ≤ ∑ z ∈ Z, F.roots.count z := by
    rw [Finset.card_eq_sum_ones, Finset.sum_mul]
    exact Finset.sum_le_sum fun z hz ↦ by simpa using hcount z hz
  have h3 : Multiset.card F.roots ≤ e := le_trans (card_roots' F) hdeg
  have h4 : e < B * (e / B + 1) := by
    have h5 := Nat.div_add_mod e B
    have h6 := Nat.mod_lt e hB
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have h7 : B * (e / B + 1) ≤ #Z * (e / B + 1) := by
    rw [hcard]
    exact Nat.mul_le_mul_right _ (by omega)
  omega


end Polynomial

namespace MvPolynomial

variable {σ R : Type*} [CommRing R] [DecidableEq σ]

/-! ### Specializing every variable but one -/

/-- Splitting a `Finsupp.prod` at one index, when the family has been updated there. The index
need not be in the support: the factor is then `t ^ 0`. -/
theorem prod_update_eq (n : σ →₀ ℕ) (g : σ → R) (a : σ) (t : R) :
    (n.prod fun j k ↦ (Function.update g a t) j ^ k)
      = t ^ n a * ∏ j ∈ n.support.erase a, g j ^ n j := by
  classical
  rw [Finsupp.prod]
  by_cases ha : a ∈ n.support
  · rw [← Finset.mul_prod_erase _ _ ha, Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  · rw [Finset.erase_eq_of_notMem ha, Finsupp.notMem_support_iff.mp ha, pow_zero, one_mul]
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (by rintro rfl; exact ha hj)]

/-- Lowering the exponent of `X a` changes the support only at `a`. -/
theorem erase_support_sub_single (m : σ →₀ ℕ) (a : σ) (i : ℕ) :
    (m - Finsupp.single a i).support.erase a = m.support.erase a := by
  ext j
  simp only [Finset.mem_erase, Finsupp.mem_support_iff, Finsupp.tsub_apply, ne_eq,
    and_congr_right_iff]
  intro hj
  rw [Finsupp.single_eq_of_ne hj, Nat.sub_zero]

/-- **Specializing every variable but one**: the `R`-algebra map `MvPolynomial σ R → R[X]` that
sends `X a` to `X` and every other variable to its value at `u`. -/
noncomputable def toPolynomial (a : σ) (u : σ → R) : MvPolynomial σ R →ₐ[R] Polynomial R :=
  aeval (Function.update (fun j ↦ Polynomial.C (u j)) a Polynomial.X)

/-- The specialization of a monomial is a monomial in the surviving variable. -/
theorem toPolynomial_monomial (a : σ) (u : σ → R) (m : σ →₀ ℕ) (b : R) :
    toPolynomial a u (monomial m b)
      = Polynomial.C (b * ∏ j ∈ m.support.erase a, u j ^ m j) * Polynomial.X ^ m a := by
  rw [toPolynomial, aeval_monomial, prod_update_eq]
  simp only [map_mul, map_prod, map_pow, Polynomial.algebraMap_eq]
  ring

/-- Specializing the other variables cannot raise the degree in the surviving one. -/
theorem natDegree_toPolynomial_le (a : σ) (u : σ → R) (P : MvPolynomial σ R) :
    (toPolynomial a u P).natDegree ≤ P.degreeOf a := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  rw [toPolynomial_monomial, Polynomial.C_mul_X_pow_eq_monomial]
  exact le_trans (Polynomial.natDegree_monomial_le _) (degreeOf_le_iff.mp (le_refl _) m hm)

/-- **The specialization carries the Hasse derivative in the surviving variable to Mathlib's
one-variable Hasse derivative**, and its value at `t` to the value of the several-variable one at
the point that reads `t` in that variable. This is the only transport the induction on the
variables needs. -/
theorem eval_hasseDeriv_toPolynomial (a : σ) (u : σ → R) (t : R) (i : ℕ)
    (P : MvPolynomial σ R) :
    (Polynomial.hasseDeriv i (toPolynomial a u P)).eval t
      = eval (Function.update u a t) (hasseDeriv (Finsupp.single a i) P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m b =>
      rw [toPolynomial_monomial, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial, hasseDeriv_monomial,
        Finsupp.prod_single_index (by simp), eval_monomial, prod_update_eq,
        Finsupp.tsub_apply, Finsupp.single_eq_same, erase_support_sub_single]
      have hj : ∀ j ∈ m.support.erase a, u j ^ (m - Finsupp.single a i) j = u j ^ m j := by
        intro j hj
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), Nat.sub_zero]
      rw [Finset.prod_congr rfl hj]
      ring
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, Polynomial.eval_add, hp, hq]


/-! ### Several variables -/

/-- **The grid lemma**, Bombieri–Gubler, Lemma 7.5.24. A nonzero polynomial over a field of
characteristic zero, of degree at most `e j` in the variable `X j`, has for every `B ≥ 1` a Hasse
derivative of order `i` with `B * i j ≤ e j` in every variable that does not vanish at some point
of the grid of integers `|z j| ≤ B`.

The induction is on the set of variables already handled, and what it carries is that the
derivative taken so far does not vanish identically on the affine subspace on which those
variables sit at their grid values. -/
theorem exists_eval_hasseDeriv_ne_zero {k : Type*} [Field k] [CharZero k] {σ : Type*}
    [Finite σ] {f : MvPolynomial σ k} (hf : f ≠ 0) {e : σ → ℕ}
    (he : ∀ j, f.degreeOf j ≤ e j) {B : ℕ} (hB : 0 < B) :
    ∃ z : σ → ℤ, (∀ j, (z j).natAbs ≤ B) ∧ ∃ i : σ →₀ ℕ, (∀ j, B * i j ≤ e j) ∧
      eval (fun j ↦ ((z j : k))) (hasseDeriv i f) ≠ 0 := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  have : Infinite k := CharZero.infinite k
  obtain ⟨w, hw⟩ : ∃ w : σ → k, eval w f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hf (MvPolynomial.funext fun x ↦ by rw [hcon x, map_zero])
  have key : ∀ s : Finset σ, ∃ z : σ → ℤ, (∀ j, (z j).natAbs ≤ B) ∧ ∃ i : σ →₀ ℕ,
      (∀ j, B * i j ≤ e j) ∧ (∀ j, j ∉ s → i j = 0) ∧
      eval (fun j ↦ if j ∈ s then ((z j : k)) else w j) (hasseDeriv i f) ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨fun _ ↦ 0, fun j ↦ by simp, 0, fun j ↦ by simp, fun j _ ↦ rfl, ?_⟩
        simpa [hasseDeriv_zero_apply] using hw
    | insert a s ha ih =>
        obtain ⟨z, hz, i, hi, hisupp, hne⟩ := ih
        set u : σ → k := fun j ↦ if j ∈ s then ((z j : k)) else w j with hu
        set g : MvPolynomial σ k := hasseDeriv i f with hg
        have hF0 : toPolynomial a u g ≠ 0 := by
          intro hc
          refine hne ?_
          have := eval_hasseDeriv_toPolynomial a u (u a) 0 g
          rw [hc] at this
          simp only [map_zero, Polynomial.eval_zero, Finsupp.single_zero,
            hasseDeriv_zero_apply] at this
          rw [Function.update_eq_self] at this
          exact this.symm
        have hdeg : (toPolynomial a u g).natDegree ≤ e a :=
          le_trans (natDegree_toPolynomial_le a u g)
            (le_trans (le_trans (degreeOf_hasseDeriv_le i f a) (Nat.sub_le _ _)) (he a))
        obtain ⟨za, hza, ia, hia, hval⟩ :=
          Polynomial.exists_eval_hasseDeriv_ne_zero hF0 hB hdeg
        rw [eval_hasseDeriv_toPolynomial] at hval
        refine ⟨Function.update z a za, ?_, Finsupp.single a ia + i, ?_, ?_, ?_⟩
        · intro j
          rcases eq_or_ne j a with rfl | hj
          · rwa [Function.update_self]
          · rw [Function.update_of_ne hj]; exact hz j
        · intro j
          rcases eq_or_ne j a with rfl | hj
          · rw [Finsupp.add_apply, Finsupp.single_eq_same, hisupp j ha, Nat.add_zero]
            exact hia
          · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj, Nat.zero_add]
            exact hi j
        · intro j hj
          rw [Finset.mem_insert] at hj
          push Not at hj
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj.1, Nat.zero_add]
          exact hisupp j hj.2
        · have hdisj : Disjoint (Finsupp.single a ia).support i.support := by
            refine Finset.disjoint_left.mpr fun j hj1 hj2 ↦ ?_
            have hja : j = a := by simpa using Finsupp.support_single_subset hj1
            subst hja
            exact Finsupp.mem_support_iff.mp hj2 (hisupp j ha)
          rw [← hasseDeriv_comp_of_disjoint hdisj]
          have hpt : (fun j ↦ if j ∈ insert a s then ((Function.update z a za j : k)) else w j)
              = Function.update u a ((za : k)) := by
            funext j
            rcases eq_or_ne j a with rfl | hj
            · rw [Function.update_self, Function.update_self,
                ite_eq_left (Finset.mem_insert_self _ _)]
            · rw [Function.update_of_ne hj, Function.update_of_ne hj, hu]
              simp only [Finset.mem_insert, hj, false_or]
          rw [hpt]
          exact hval
  obtain ⟨z, hz, i, hi, _, hne⟩ := key Finset.univ
  exact ⟨z, hz, i, hi, by simpa using hne⟩

end MvPolynomial

/-! ### Acceptance criteria -/

section Acceptance

open Polynomial in
/-- **Acceptance test: a derivative of positive order is unavoidable.** The polynomial
`X ^ 3 - X` over `ℚ` is nonzero of degree `3` and vanishes at every integer of the grid `|z| ≤ 1`,
so the grid lemma cannot be strengthened to `i = 0`; with `B = 1` and `e = 3` it allows orders up
to `3`, and order `1` already works at `z = 0`. -/
example : (∀ z : ℤ, z.natAbs ≤ 1 → ((X : ℚ[X]) ^ 3 - X).eval ((z : ℚ)) = 0) ∧
    (hasseDeriv 1 ((X : ℚ[X]) ^ 3 - X)).eval 0 ≠ 0 := by
  constructor
  · intro z hz
    have h : z = -1 ∨ z = 0 ∨ z = 1 := by omega
    rcases h with rfl | rfl | rfl <;> norm_num
  · rw [hasseDeriv_one, derivative_sub, derivative_X_pow, derivative_X]
    norm_num

/-- **Acceptance test: the grid lemma.** -/
example {k : Type*} [Field k] [CharZero k] {σ : Type*} [Finite σ]
    {f : MvPolynomial σ k} (hf : f ≠ 0) {e : σ → ℕ} (he : ∀ j, f.degreeOf j ≤ e j)
    {B : ℕ} (hB : 0 < B) :
    ∃ z : σ → ℤ, (∀ j, (z j).natAbs ≤ B) ∧ ∃ i : σ →₀ ℕ, (∀ j, B * i j ≤ e j) ∧
      MvPolynomial.eval (fun j ↦ ((z j : k))) (MvPolynomial.hasseDeriv i f) ≠ 0 :=
  MvPolynomial.exists_eval_hasseDeriv_ne_zero hf he hB

end Acceptance

end
end
end Upstream115

-- Upstream file DiophantineApproximation/SmallPoint.lean
section Upstream116
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






/-!
# Non-vanishing at a small point

After Layer 5.3 the auxiliary polynomial of Layer 5.2 is known to have a Hasse derivative of
small order that does not vanish *identically* on a product of subspaces
`V(Q 1) × ⋯ × V(Q m)`. What the proof of the Subspace Theorem needs is a **point** of that
product, of controlled height, at which a derivative of small order does not vanish. This file is
that step, Bombieri–Gubler's 7.5.23 and Lemma 7.5.25 (a): parametrize each subspace by a family
spanning it, apply the grid lemma of `DiophantineApproximation/PolynomialGrid.lean` to the
parametrized polynomial, and read the result back through the parametrization.

Reading it back is where the work is. The grid lemma produces a derivative in the *parameters*,
and what is wanted is a derivative in the original variables; the dictionary between the two is
the chain rule, which is not proved here and not needed. All the argument consumes is which
orders can occur, and that is multihomogeneity: the parametrization takes a monomial of block
degrees `(∑ i, μ (h, i))` to a polynomial multihomogeneous of the same multidegree, so a
coefficient of the parametrized polynomial at `J` sees only orders `μ` with
`∑ i, μ (h, i) = ∑ l, J (h, l)`.

## Main results

* `MvPolynomial.shift` and `MvPolynomial.coeff_shift`: the shift `X j ↦ X j + c j`, whose
  coefficients are the Hasse derivatives at `c`.
* `MvPolynomial.linSubst`: the **block-wise linear parametrization**
  `X (h, i) ↦ ∑ l, y h l i • X (h, l)`, with `MvPolynomial.eval_linSubst` — evaluating it is
  evaluating at the parametrized point — `MvPolynomial.shift_linSubst`,
  `MvPolynomial.IsMultiHomogeneous.linSubst` and
  `MvPolynomial.exists_coeff_ne_zero_of_coeff_linSubst_ne_zero`.
* `MvPolynomial.exists_eval_hasseDeriv_add_ne_zero`: **non-vanishing at a small point**. If
  `∂_I P` does not vanish identically on the product of the spans, then for every `B ≥ 1` a
  further derivative, of order at most `(card ρ) d h / B` in each block, does not vanish at a
  point whose coordinates in the given families are integers bounded by `B`.
* `MvPolynomial.exists_eval_hasseDeriv_ne_zero_of_sum_div_le`: the same with `B = 2 n / η`, which
  is Bombieri–Gubler's (7.37) — an order of weighted order at most `m η / 2` is replaced by one
  of weighted order at most `m η`.

## Implementation notes

⚠ **The chain rule is neither needed nor proved.** Bombieri–Gubler write that `∂_J R` is a linear
combination of derivatives `∂_{I'} P` evaluated at the point, which is the chain rule for a linear
substitution together with the composition law for Hasse derivatives. What the argument consumes
is only the *support* of that combination — that the orders occurring have the block degrees of
`J` — and that is multihomogeneity. The combination is never named, exactly as in Layer 5.2, where
`MvPolynomial.coeff_blockSubst_hasseDeriv_eq_zero` replaced the expansion coefficients
`a(L v; J; I)` by an induction that never writes them down.

⚠ **The bridge is the shift, not the Taylor evaluation.** `MvPolynomial.coeff_shift` turns "the
derivative of order `μ` does not vanish at `c`" into "the coefficient at `μ` of `P (X + c)` is
nonzero", and the shift commutes with the parametrization: shifting the parameters by `z` is
shifting the point by the parametrized point of `z`. The two evaluations — one in the parameters,
one in the original variables — thereby become two coefficient extractions from *the same*
polynomial, and the proof is that identity and nothing else.

⚠ **The order gained is measured per block, and `card ρ` enters exactly once.** The grid lemma
bounds the new order in each parameter separately, `B * J (h, l) ≤ d h`; summing over the
parameters of a block gives Bombieri–Gubler's `|i*_h| ≤ n d_h / B`. Nothing else in the file
counts parameters.

⚠ **`B` is rounded up, and `⊔ 1` is what allows an empty family.** The coefficients of the point
are bounded by `2 n / η + 1` rather than the book's `2 n / η`; the rounding is absorbed in 5.6 by
constants that do not depend on it. With no parameters at all the grid still has to contain a
point, and `⊔ 1` supplies it.

⚠ **Multihomogeneity is used only for the degree in each block.** A multihomogeneous `P` of
multidegree `d` has `degreeOf (h, i) P ≤ d h`, and that — after differentiating and
parametrizing, neither of which raises it — is the only thing the grid lemma consumes about `P`.

⚠ **Nothing here knows about `V(Q)`, heights or places.** The hypothesis is that the derivative
does not vanish identically on the product of the spans of the *given* families, which is what
`MvPolynomial.eval_linSubst` says the nonvanishing of the parametrized polynomial means. That
those spans are the `V(Q h)` and that the families lie in the approximation domains is Layer 5.6's
business, and it is what turns `|z h l| ≤ B` into a height bound for the point. Properties (b),
(c) and (d) of Lemma 7.5.25 are Layer 5.2's conclusions read at the new order `I'`, and are not
restated here.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
7.5.23 and Lemma 7.5.25.

This is part of Layer 5.5 of the `DiophantineApproximation` roadmap.
-/

section

open Finset

noncomputable section

namespace MvPolynomial

/-! ### The shift by a point -/

section Shift

variable {σ R : Type*} [CommRing R]

/-- **The shift by a point**, `X j ↦ X j + c j`. -/
def shift (c : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun j ↦ C (c j) + X j

@[simp]
theorem shift_X (c : σ → R) (j : σ) : shift c (X j) = C (c j) + X j := by simp [shift]

/-- **The coefficients of a shifted polynomial are its Hasse derivatives at the point.** This is
the substitution formula of Layer 2.1 with the second family of variables evaluated at `c`. -/
theorem coeff_shift (c : σ → R) (P : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (shift c P).coeff μ = eval c (hasseDeriv μ P) := by
  have hmap : (MvPolynomial.map (eval c)).comp
      ((aeval (fun j ↦ C (X j) + X j) :
          MvPolynomial σ R →ₐ[R] MvPolynomial σ (MvPolynomial σ R)) :
        MvPolynomial σ R →+* MvPolynomial σ (MvPolynomial σ R))
      = (shift c : MvPolynomial σ R →+* MvPolynomial σ R) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun j ↦ ?_)
    · simp [shift]
    · simp [shift]
  have h := congrArg (fun f ↦ (f P).coeff μ) hmap
  simp only [RingHom.coe_comp, Function.comp_apply, coeff_map, RingHom.coe_coe] at h
  rw [← h, coeff_taylor]

end Shift

/-! ### Multihomogeneity of a monomial -/

section Homogeneous

variable {κ ι R : Type*} [CommRing R] [Fintype ι]

/-- A monomial is multihomogeneous, of the multidegree given by its own block degrees. -/
theorem isMultiHomogeneous_monomial (μ : κ × ι →₀ ℕ) (c : R) :
    IsMultiHomogeneous (fun h ↦ ∑ i, μ (h, i)) (monomial μ c) := by
  classical
  intro ν hν h
  rcases eq_or_ne μ ν with rfl | hne
  · rfl
  · rw [coeff_monomial, ite_eq_right hne] at hν
    exact absurd rfl hν

/-- Every exponent of a multihomogeneous polynomial is at most the degree of its block. -/
theorem IsMultiHomogeneous.degreeOf_le {d : κ → ℕ} {P : MvPolynomial (κ × ι) R}
    (hP : IsMultiHomogeneous d P) (h : κ) (i : ι) : P.degreeOf (h, i) ≤ d h := by
  classical
  rw [degreeOf_le_iff]
  intro m hm
  rw [← hP (mem_support_iff.mp hm) h]
  exact Finset.single_le_sum (f := fun i ↦ m (h, i)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

end Homogeneous

/-! ### The block-wise linear parametrization -/

section LinSubst

variable {κ ι ρ R : Type*} [CommRing R] [Fintype ι] [Fintype ρ]

/-- The **block-wise linear parametrization** `X (h, i) ↦ ∑ l, y h l i • X (h, l)`: in each
block, the coordinates of the general point of the span of the family `y h`. -/
def linSubst (y : κ → ρ → ι → R) :
    MvPolynomial (κ × ι) R →ₐ[R] MvPolynomial (κ × ρ) R :=
  aeval fun p : κ × ι ↦ ∑ l, C (y p.1 l p.2) * X (p.1, l)

omit [Fintype ι] in
@[simp]
theorem linSubst_X (y : κ → ρ → ι → R) (h : κ) (i : ι) :
    linSubst y (X (h, i)) = ∑ l, C (y h l i) * X ((h, l) : κ × ρ) := by
  simp [linSubst]

omit [Fintype ι] in
/-- **Evaluating a parametrized polynomial is evaluating it at the parametrized point.** This is
what "vanishes identically on the product of the spans" means. -/
theorem eval_linSubst (y : κ → ρ → ι → R) (u : κ × ρ → R) (P : MvPolynomial (κ × ι) R) :
    eval u (linSubst y P) = eval (fun p : κ × ι ↦ ∑ l, u (p.1, l) * y p.1 l p.2) P := by
  have h : ((aeval u : MvPolynomial (κ × ρ) R →ₐ[R] R).comp (linSubst y))
      = aeval (fun p : κ × ι ↦ ∑ l, u (p.1, l) * y p.1 l p.2) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    rw [AlgHom.comp_apply, linSubst_X, map_sum, aeval_X]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [map_mul, aeval_C, aeval_X, mul_comm]; simp
  have h2 := congrArg (fun f ↦ f P) h
  simpa [aeval_eq_eval] using h2

omit [Fintype ι] in
/-- **The shift and the parametrization commute**: shifting the parameters by `z` is shifting the
point by the parametrized point of `z`. -/
theorem shift_linSubst (y : κ → ρ → ι → R) (z : κ × ρ → R) (P : MvPolynomial (κ × ι) R) :
    shift z (linSubst y P)
      = linSubst y (shift (fun p : κ × ι ↦ ∑ l, z (p.1, l) * y p.1 l p.2) P) := by
  have h : (shift z).comp (linSubst y)
      = (linSubst y).comp (shift (fun p : κ × ι ↦ ∑ l, z (p.1, l) * y p.1 l p.2)) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    have hL : shift z (linSubst y (X ((h, i) : κ × ι)))
        = ∑ l, (C (y h l i) * C (z (h, l)) + C (y h l i) * X ((h, l) : κ × ρ)) := by
      rw [linSubst_X, map_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, shift_X, mul_add]
    have hR : linSubst y
          (shift (fun p : κ × ι ↦ ∑ l, z (p.1, l) * y p.1 l p.2) (X ((h, i) : κ × ι)))
        = (∑ l, C (y h l i) * C (z (h, l))) + ∑ l, C (y h l i) * X ((h, l) : κ × ρ) := by
      rw [shift_X, map_add, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, linSubst_X]
      refine congrArg (fun q ↦ q + ∑ l, C (y h l i) * X ((h, l) : κ × ρ)) ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [map_mul, mul_comm]
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hL, hR, Finset.sum_add_distrib]
  exact congrArg (fun f ↦ f P) h

variable [Finite κ]

/-- **The parametrization preserves multihomogeneity**: each new variable carries the degree of
the block it parametrizes. -/
theorem IsMultiHomogeneous.linSubst {d : κ → ℕ} {P : MvPolynomial (κ × ι) R}
    (hP : IsMultiHomogeneous d P) (y : κ → ρ → ι → R) :
    IsMultiHomogeneous d (MvPolynomial.linSubst y P) := by
  classical
  rw [isMultiHomogeneous_iff] at hP ⊢
  refine IsWeightedHomogeneous.aeval (fun p ↦ ?_) hP
  obtain ⟨h, i⟩ := p
  refine IsWeightedHomogeneous.finset_sum fun l _ ↦ ?_
  have hX : IsWeightedHomogeneous (blockWeight κ ρ)
      (X ((h, l) : κ × ρ) : MvPolynomial (κ × ρ) R) (blockWeight κ ρ (h, l)) :=
    isWeightedHomogeneous_X R (blockWeight κ ρ) (h, l)
  simpa [blockWeight] using hX.C_mul (y h l i)

/-- **The parametrization mixes only monomials of equal block degrees**: a surviving coefficient
of `linSubst y Q` at `J` comes from a coefficient of `Q` at an order with the same degree in
every block. -/
theorem exists_coeff_ne_zero_of_coeff_linSubst_ne_zero (y : κ → ρ → ι → R)
    (Q : MvPolynomial (κ × ι) R) {J : κ × ρ →₀ ℕ} (hJ : (linSubst y Q).coeff J ≠ 0) :
    ∃ μ : κ × ι →₀ ℕ, Q.coeff μ ≠ 0 ∧ ∀ h, ∑ l, J (h, l) = ∑ i, μ (h, i) := by
  classical
  have hsum : (linSubst y Q).coeff J
      = ∑ μ ∈ Q.support, (linSubst y (monomial μ (Q.coeff μ))).coeff J := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum, coeff_sum]
  rw [hsum] at hJ
  obtain ⟨μ, hμsupp, hμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hJ
  exact ⟨μ, mem_support_iff.mp hμsupp,
    fun h ↦ ((isMultiHomogeneous_monomial μ (Q.coeff μ)).linSubst y) hμ h⟩

end LinSubst

/-! ### The small point -/

section SmallPoint

variable {k : Type*} [Field k] [CharZero k] {κ ι ρ : Type*} [Fintype ι] [Fintype ρ]
  [Finite κ]

/-- **Non-vanishing at a small point**, Bombieri–Gubler, Lemma 7.5.25 (a). If a Hasse derivative
of order `I` of a multihomogeneous `P` does not vanish identically on the product of the spans of
the families `y h`, then, for every `B ≥ 1`, a further derivative, of order at most
`(card ρ) * d h / B` in each block, does not vanish at a point of the product whose coordinates
in the given families are integers bounded by `B`. -/
theorem exists_eval_hasseDeriv_add_ne_zero {d : κ → ℕ} {P : MvPolynomial (κ × ι) k}
    (hP : IsMultiHomogeneous d P) (y : κ → ρ → ι → k) (I : κ × ι →₀ ℕ)
    (hne : linSubst y (hasseDeriv I P) ≠ 0) {B : ℕ} (hB : 0 < B) :
    ∃ z : κ → ρ → ℤ, (∀ h l, (z h l).natAbs ≤ B) ∧ ∃ I' : κ × ι →₀ ℕ,
      (∀ h, B * ∑ i, I' (h, i) ≤ Fintype.card ρ * d h) ∧
      eval (fun p : κ × ι ↦ ∑ l, (z p.1 l : k) * y p.1 l p.2) (hasseDeriv (I + I') P) ≠ 0 := by
  classical
  have hRmh : IsMultiHomogeneous (fun h ↦ d h - ∑ i, I (h, i))
      (linSubst y (hasseDeriv I P)) := (hP.hasseDeriv I).linSubst y
  have hdeg : ∀ p : κ × ρ, (linSubst y (hasseDeriv I P)).degreeOf p ≤ d p.1 := by
    intro p
    obtain ⟨h, l⟩ := p
    exact le_trans (hRmh.degreeOf_le h l) (Nat.sub_le _ _)
  obtain ⟨Z, hZ, J, hJ, hval⟩ := exists_eval_hasseDeriv_ne_zero hne hdeg hB
  have h1 : (shift (fun p ↦ ((Z p : k))) (linSubst y (hasseDeriv I P))).coeff J ≠ 0 := by
    rw [coeff_shift]
    exact hval
  rw [shift_linSubst] at h1
  obtain ⟨μ, hμ, hdegs⟩ := exists_coeff_ne_zero_of_coeff_linSubst_ne_zero y _ h1
  rw [coeff_shift, hasseDeriv_comp] at hμ
  refine ⟨fun h l ↦ Z (h, l), fun h l ↦ hZ (h, l), μ, fun h ↦ ?_, ?_⟩
  · calc B * ∑ i, μ (h, i) = B * ∑ l, J (h, l) := by rw [hdegs h]
      _ = ∑ l, B * J (h, l) := Finset.mul_sum _ _ _
      _ ≤ ∑ _l : ρ, d h := Finset.sum_le_sum fun l _ ↦ hJ (h, l)
      _ = Fintype.card ρ * d h := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  · rw [add_comm I μ]
    refine right_ne_zero_of_mul (a := ((μ.prod fun j m ↦ (m + I j).choose m : ℕ) : k)) ?_
    rw [← nsmul_eq_mul, ← map_nsmul]
    exact hμ

variable [Fintype κ]

/-- **The order of the new derivative**, Bombieri–Gubler's (7.37). Taking the grid `B = 2 n / η`
of Lemma 7.5.25, where `n` is the number of parameters in each block, the further differentiation
costs at most `card κ * η / 2` in the weighted order `∑ h, (∑ i, I (h, i)) / d h`, so a derivative
of weighted order at most `card κ * η / 2` that does not vanish identically on the product of the
spans is replaced by one of weighted order at most `card κ * η` that does not vanish at an
explicit point of the product. -/
theorem exists_eval_hasseDeriv_ne_zero_of_sum_div_le {d : κ → ℕ} {P : MvPolynomial (κ × ι) k}
    (hP : IsMultiHomogeneous d P) (y : κ → ρ → ι → k) {η : ℝ} (hη : 0 < η) (I : κ × ι →₀ ℕ)
    (hI : ∑ h, (∑ i, (I (h, i) : ℝ)) / (d h : ℝ) ≤ Fintype.card κ * η / 2)
    (hne : linSubst y (hasseDeriv I P) ≠ 0) :
    ∃ z : κ → ρ → ℤ, (∀ h l, ((z h l).natAbs : ℝ) ≤ 2 * Fintype.card ρ / η + 1) ∧
      ∃ I' : κ × ι →₀ ℕ, I ≤ I' ∧
        ∑ h, (∑ i, (I' (h, i) : ℝ)) / (d h : ℝ) ≤ Fintype.card κ * η ∧
        eval (fun p : κ × ι ↦ ∑ l, (z p.1 l : k) * y p.1 l p.2) (hasseDeriv I' P) ≠ 0 := by
  classical
  set B : ℕ := max ⌈2 * (Fintype.card ρ : ℝ) / η⌉₊ 1 with hBdef
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hnn : (0 : ℝ) ≤ 2 * (Fintype.card ρ : ℝ) / η := by positivity
  have hBge : 2 * (Fintype.card ρ : ℝ) / η ≤ B := by
    rw [hBdef, Nat.cast_max]
    exact le_max_of_le_left (Nat.le_ceil _)
  have hBle : (B : ℝ) ≤ 2 * Fintype.card ρ / η + 1 := by
    rw [hBdef, Nat.cast_max]
    exact max_le (le_of_lt (Nat.ceil_lt_add_one hnn)) (by linarith)
  obtain ⟨z, hz, I₀, hI₀, hval⟩ := exists_eval_hasseDeriv_add_ne_zero hP y I hne hB
  have hcardρ : (Fintype.card ρ : ℝ) ≤ η / 2 * B := by
    rw [div_le_iff₀ hη] at hBge
    linarith
  have hterm : ∀ h, (∑ i, (I₀ (h, i) : ℝ)) / (d h : ℝ) ≤ η / 2 := by
    intro h
    have hcast : (B : ℝ) * ∑ i, (I₀ (h, i) : ℝ) ≤ (Fintype.card ρ : ℝ) * (d h : ℝ) := by
      have h0 : ((B * ∑ i, I₀ (h, i) : ℕ) : ℝ) ≤ ((Fintype.card ρ * d h : ℕ) : ℝ) := by
        exact_mod_cast hI₀ h
      push_cast at h0
      exact h0
    rcases Nat.eq_zero_or_pos (d h) with hd | hd
    · rw [hd, Nat.cast_zero, div_zero]
      linarith
    · have hdR : (0 : ℝ) < d h := by exact_mod_cast hd
      rw [div_le_iff₀ hdR]
      refine le_of_mul_le_mul_left ?_ hBR
      calc (B : ℝ) * ∑ i, (I₀ (h, i) : ℝ) ≤ (Fintype.card ρ : ℝ) * (d h : ℝ) := hcast
        _ ≤ (η / 2 * B) * (d h : ℝ) := mul_le_mul_of_nonneg_right hcardρ (le_of_lt hdR)
        _ = B * (η / 2 * (d h : ℝ)) := by ring
  have hI₀sum : ∑ h, (∑ i, (I₀ (h, i) : ℝ)) / (d h : ℝ) ≤ Fintype.card κ * η / 2 := by
    calc ∑ h, (∑ i, (I₀ (h, i) : ℝ)) / (d h : ℝ) ≤ ∑ _h : κ, η / 2 :=
          Finset.sum_le_sum fun h _ ↦ hterm h
      _ = Fintype.card κ * η / 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hsplit : ∑ h, (∑ i, (((I + I₀) (h, i) : ℕ) : ℝ)) / (d h : ℝ)
      = (∑ h, (∑ i, (I (h, i) : ℝ)) / (d h : ℝ))
        + ∑ h, (∑ i, (I₀ (h, i) : ℝ)) / (d h : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← add_div, ← Finset.sum_add_distrib]
    exact congrArg (fun q ↦ q / (d h : ℝ))
      (Finset.sum_congr rfl fun i _ ↦ by rw [Finsupp.add_apply]; push_cast; ring)
  refine ⟨z, fun h l ↦ le_trans (by exact_mod_cast hz h l) hBle, I + I₀, le_self_add, ?_, hval⟩
  rw [hsplit]
  linarith

end SmallPoint

/-! ### Acceptance criteria -/

section Acceptance

/-- **Acceptance test: the hypothesis is not automatic.** A nonzero polynomial can vanish
identically on the product of the spans: over `ℚ`, in one block of two variables parametrized by
the single direction `(1, 1)`, the form `X 0 - X 1` restricts to `0`. This is why Layer 5.3 has
to produce a derivative that survives the restriction. -/
example : linSubst (fun _ : Unit ↦ fun _ : Fin 1 ↦ ![(1 : ℚ), 1])
    (X ((), 0) - X ((), 1)) = 0 := by
  rw [map_sub, linSubst_X, linSubst_X]
  simp

/-- **Acceptance test: non-vanishing at a small point.** -/
example {k : Type*} [Field k] [CharZero k] {κ ι ρ : Type*} [Fintype ι] [Fintype ρ] [Finite κ]
    {d : κ → ℕ} {P : MvPolynomial (κ × ι) k} (hP : IsMultiHomogeneous d P) (y : κ → ρ → ι → k)
    (I : κ × ι →₀ ℕ) (hne : linSubst y (hasseDeriv I P) ≠ 0) {B : ℕ} (hB : 0 < B) :
    ∃ z : κ → ρ → ℤ, (∀ h l, (z h l).natAbs ≤ B) ∧ ∃ I' : κ × ι →₀ ℕ,
      (∀ h, B * ∑ i, I' (h, i) ≤ Fintype.card ρ * d h) ∧
      eval (fun p : κ × ι ↦ ∑ l, (z p.1 l : k) * y p.1 l p.2) (hasseDeriv (I + I') P) ≠ 0 :=
  exists_eval_hasseDeriv_add_ne_zero hP y I hne hB

end Acceptance

end MvPolynomial

end
end
end Upstream116

-- Upstream file DiophantineApproximation/FormIndexSubspace.lean
section Upstream117
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# From the index along the forms to a derivative surviving on the product

Layer 5.3 bounds the **index** of the auxiliary polynomial along the forms `M h` cutting out the
subspaces `V(Q h)`, and Layer 5.5 asks for a Hasse derivative `∂_I P` of small order that does
**not vanish identically** on the product `V(Q 1) × ⋯ × V(Q m)`. This file is the bridge between
the two, Bombieri–Gubler's "it follows that there is `I` with `(I/d) ≤ m η / 2` such that `∂_I P`
does not vanish identically on the product space" at the end of 7.5.22.

The two statements live in different coordinate systems. The index is the weighted order of `P`
read in the coordinates in which the forms are variables
(`MvPolynomial.formIndex_eq_weightedOrder`),
and counts only the exponents of those variables; the nonvanishing is about Hasse derivatives
in the *original* coordinates, whose order is counted in all of them. Passing between the two is
the chain rule for a linear substitution — and, as in Layers 5.2 and 5.5, it is not needed. The
change of coordinates is itself a block-wise linear parametrization
(`MvPolynomial.substFormInv_eq_linSubst`), so the shift commutes with it, and
`MvPolynomial.exists_coeff_ne_zero_of_coeff_linSubst_ne_zero` turns a surviving coefficient in
one system into a surviving coefficient in the other **with the same degree in every block**.
Since the two orders are then equal block by block, they have the same weighted order, and that
is all the argument uses.

## Main definitions

* `MvPolynomial.zeroCoords`: setting a set of variables to zero.
* `MvPolynomial.formCoordInv`: the matrix of `MvPolynomial.substFormInv`.

## Main results

* `MvPolynomial.exists_eval_ne_zero_of_coeff_ne_zero`: a polynomial with a monomial avoiding a
  set of variables does not vanish identically on the coordinate subspace they cut out.
* `MvPolynomial.substFormInv_eq_linSubst`: **the change of coordinates is a parametrization**.
* `MvPolynomial.exists_linSubst_hasseDeriv_ne_zero_of_formIndex_le`: **the bridge.** If the index
  of `P` along the forms is at most `t ≥ 0`, then some Hasse derivative of `P` of block-weighted
  order at most `t` does not vanish identically on the product of the spans.

## Implementation notes

⚠ **The transverse part of a monomial is its own derivative order.** The monomial `ν` of the
transformed polynomial realizing the index is differentiated exactly along the variables that the
index sees, `J := ν.filter (fun p ↦ p.2 = i₀ p.1)`; the binomial factor of that Hasse derivative
is a product of `Nat.choose (ν p) (ν p)` and `Nat.choose (ν p) 0`, so it is `1` and no
characteristic hypothesis is needed. What *is* needed is that `K` be infinite, to pass from a
nonzero polynomial to a point where it does not vanish.

⚠ **The hypothesis `0 ≤ t` is not decoration.** For `t < 0` the bound `formIndex ≤ ENNReal.ofReal t`
reads `formIndex = 0`, which every nonzero polynomial satisfies, while the conclusion asks for a
nonnegative sum to be at most `t`; the statement is false there and true, as stated, everywhere
the caller uses it.

⚠ **The spanning hypothesis is one-sided.** The family `y h` has only to *span* the kernel of
`M h`; it need not be a basis, and the parameter type `ρ` is unrelated to `ι`. Layer 5.6 feeds it
a basis drawn from the approximation domain, which is what makes the point it produces small.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
7.5.22 and 7.5.23.

This is part of Layer 5.6 of the `DiophantineApproximation` roadmap.
-/

section

noncomputable section

open Finset

open scoped ENNReal

namespace MvPolynomial

section ZeroCoords

variable {σ K : Type*} [Field K] {s : σ → Prop} [DecidablePred s]

/-- Setting the variables in `s` to zero. -/
def zeroCoords (s : σ → Prop) [DecidablePred s] :
    MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun j ↦ if s j then 0 else X j

theorem zeroCoords_monomial_of_forall {ν : σ →₀ ℕ} (hν : ∀ j, s j → ν j = 0) (a : K) :
    zeroCoords s (monomial ν a) = monomial ν a := by
  rw [zeroCoords, aeval_monomial, MvPolynomial.algebraMap_eq, monomial_eq]
  refine congrArg (fun q ↦ C a * q) (Finsupp.prod_congr fun j hj ↦ ?_)
  have hsj : ¬ s j := fun h ↦ (Finsupp.mem_support_iff.mp hj) (hν j h)
  simp only [hsj, ite_false]

theorem zeroCoords_monomial_of_exists {ν : σ →₀ ℕ} {j : σ} (hj : s j) (hν : ν j ≠ 0) (a : K) :
    zeroCoords s (monomial ν a) = 0 := by
  rw [zeroCoords, aeval_monomial]
  refine mul_eq_zero_of_right _ ?_
  refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hν) ?_
  simp only [hj, ite_true]
  exact zero_pow hν

theorem coeff_zeroCoords (P : MvPolynomial σ K) {μ : σ →₀ ℕ} (hμ : ∀ j, s j → μ j = 0) :
    (zeroCoords s P).coeff μ = P.coeff μ := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  rw [Finset.sum_eq_single μ]
  · by_cases hm : μ ∈ P.support
    · rw [zeroCoords_monomial_of_forall hμ, coeff_monomial, ite_eq_left rfl]
    · rw [notMem_support_iff.mp hm]
      simp
  · intro ν _ hne
    by_cases hall : ∀ j, s j → ν j = 0
    · rw [zeroCoords_monomial_of_forall hall, coeff_monomial, ite_eq_right hne]
    · push Not at hall
      obtain ⟨j, hj, hjν⟩ := hall
      rw [zeroCoords_monomial_of_exists hj hjν]
      simp
  · intro hm
    rw [notMem_support_iff.mp hm]
    simp

theorem eval_zeroCoords (u : σ → K) (P : MvPolynomial σ K) :
    eval u (zeroCoords s P) = eval (fun j ↦ if s j then 0 else u j) P := by
  have key : ((aeval u : MvPolynomial σ K →ₐ[K] K).comp (zeroCoords s))
      = aeval (fun j ↦ if s j then (0 : K) else u j) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    rw [AlgHom.comp_apply, zeroCoords, aeval_X, aeval_X]
    by_cases h : s j <;> simp [h]
  have h2 := congrArg (fun f ↦ f P) key
  simpa [aeval_eq_eval] using h2

variable [Infinite K]

omit [DecidablePred s] in
/-- **A polynomial with a monomial avoiding the variables of `s` does not vanish identically on
the coordinate subspace they cut out.** -/
theorem exists_eval_ne_zero_of_coeff_ne_zero {P : MvPolynomial σ K} {μ : σ →₀ ℕ}
    (hμ : ∀ j, s j → μ j = 0) (hcoeff : P.coeff μ ≠ 0) :
    ∃ w : σ → K, (∀ j, s j → w j = 0) ∧ eval w P ≠ 0 := by
  classical
  have hne : zeroCoords s P ≠ 0 := fun h ↦ hcoeff (by rw [← coeff_zeroCoords P hμ, h]; simp)
  have : ∃ u : σ → K, eval u (zeroCoords s P) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (MvPolynomial.funext fun u ↦ by rw [hc u, map_zero])
  obtain ⟨u, hu⟩ := this
  refine ⟨fun j ↦ if s j then 0 else u j, fun j hj ↦ by simp only [hj, ite_true], ?_⟩
  rwa [eval_zeroCoords] at hu

end ZeroCoords

section FormCoord

variable {K κ ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- The matrix of `MvPolynomial.substFormInv`: the `l`-th coordinate of the image of the `i`-th
basis vector of the block. -/
def formCoordInv (i₀ : κ → ι) (M : κ → ι → K) (h : κ) (l i : ι) : K :=
  if i = i₀ h then (M h (i₀ h))⁻¹ * (if l = i₀ h then 1 else -(M h l))
  else if l = i then 1 else 0

omit [Fintype ι] in
theorem formCoordInv_of_eq (i₀ : κ → ι) (M : κ → ι → K) (h : κ) (l : ι) :
    formCoordInv i₀ M h l (i₀ h) = (M h (i₀ h))⁻¹ * (if l = i₀ h then 1 else -(M h l)) := by
  simp [formCoordInv]

omit [Fintype ι] in
theorem formCoordInv_of_ne (i₀ : κ → ι) (M : κ → ι → K) (h : κ) (l : ι) {i : ι}
    (hi : i ≠ i₀ h) : formCoordInv i₀ M h l i = if l = i then 1 else 0 := by
  simp [formCoordInv, hi]

/-- **The inverse change of coordinates is a block-wise linear parametrization.** -/
theorem substFormInv_eq_linSubst (i₀ : κ → ι) (M : κ → ι → K) :
    substFormInv i₀ M = linSubst (formCoordInv i₀ M) := by
  refine MvPolynomial.algHom_ext fun p ↦ ?_
  obtain ⟨h, i⟩ := p
  rw [linSubst_X]
  rcases eq_or_ne i (i₀ h) with rfl | hi
  · rw [substFormInv_X_self, ← Finset.add_sum_erase _ _ (Finset.mem_univ (i₀ h))]
    have hsum : ∑ l ∈ univ.erase (i₀ h), C (formCoordInv i₀ M h l (i₀ h)) * X ((h, l) : κ × ι)
        = -(C (M h (i₀ h))⁻¹ * ∑ i ∈ univ.erase (i₀ h), C (M h i) * X ((h, i) : κ × ι)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' : l ≠ i₀ h := (Finset.mem_erase.mp hl).1
      rw [formCoordInv_of_eq]
      simp only [hl', ite_false, C_mul, C_neg]
      ring
    rw [hsum, formCoordInv_of_eq, ite_eq_left (rfl : i₀ h = i₀ h), mul_one]
    ring
  · rw [substFormInv_X_of_ne i₀ M hi, Finset.sum_eq_single i]
    · rw [formCoordInv_of_ne i₀ M h i hi, ite_eq_left (rfl : i = i), C_1, one_mul]
    · intro l _ hl
      rw [formCoordInv_of_ne i₀ M h l hi, ite_eq_right hl, C_0, zero_mul]
    · intro hc
      exact absurd (Finset.mem_univ i) hc

end FormCoord

section Bridge

variable {K κ ι ρ : Type*} [Field K] [Infinite K] [Fintype κ] [Fintype ι] [DecidableEq ι]
  [Fintype ρ]

omit [DecidableEq ι] in
/-- **From the index along the forms to a derivative that survives on the product of the
kernels.** -/
theorem exists_linSubst_hasseDeriv_ne_zero_of_formIndex_le
    {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) {M : κ → ι → K} (hM : ∀ h, M h ≠ 0)
    {y : κ → ρ → ι → K}
    (hy : ∀ (h : κ) (x : ι → K), ∑ i, M h i * x i = 0 →
      x ∈ Submodule.span K (Set.range (y h)))
    {P : MvPolynomial (κ × ι) K} (hP : P ≠ 0) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : formIndex d M P ≤ ENNReal.ofReal t) :
    ∃ I : κ × ι →₀ ℕ, ∑ h, (∑ i, (I (h, i) : ℝ)) / d h ≤ t ∧
      linSubst y (hasseDeriv I P) ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_forall_apply_ne_zero hM
  set Q := substFormInv i₀ M P with hQdef
  have hQ0 : Q ≠ 0 := fun h ↦ hP (substFormInv_injective hi₀ (by rw [hQdef] at h; rw [h, map_zero]))
  obtain ⟨ν, hν, hweq⟩ := exists_coeff_ne_zero_weightedOrder_eq (formWeight i₀ d) hQ0
  have hνt : ∑ h, (ν (h, i₀ h) : ℝ) / d h ≤ t := by
    have h1 : ENNReal.ofReal (∑ h, (ν (h, i₀ h) : ℝ) / d h) ≤ ENNReal.ofReal t := by
      rw [← weight_formWeight hd i₀ ν, ← hweq, ← formIndex_eq_weightedOrder hd hi₀ P]
      exact ht
    exact (ENNReal.ofReal_le_ofReal_iff ht0).mp h1
  set J : κ × ι →₀ ℕ := ν.filter (fun p ↦ p.2 = i₀ p.1) with hJdef
  have hJapply : ∀ p : κ × ι, J p = if p.2 = i₀ p.1 then ν p else 0 := fun p ↦ by
    rw [hJdef, Finsupp.filter_apply]
  have hJle : J ≤ ν := by
    rw [Finsupp.le_def]
    intro p
    rw [hJapply p]
    split
    · exact le_rfl
    · exact Nat.zero_le _
  have hJsum : ∀ h : κ, ∑ i, J (h, i) = ν (h, i₀ h) := fun h ↦ by
    rw [Finset.sum_eq_single (i₀ h)]
    · rw [hJapply, ite_eq_left (rfl : i₀ h = i₀ h)]
    · intro i _ hi
      rw [hJapply, ite_eq_right hi]
    · intro hc
      exact absurd (Finset.mem_univ (i₀ h)) hc
  have hsub0 : ∀ p : κ × ι, p.2 = i₀ p.1 → (ν - J) p = 0 := fun p hp ↦ by
    rw [Finsupp.tsub_apply, hJapply p, ite_eq_left hp, Nat.sub_self]
  have hcoeff : (hasseDeriv J Q).coeff (ν - J) ≠ 0 := by
    rw [hasseDeriv_coeff, tsub_add_cancel_of_le hJle]
    have hone : (J.prod fun j k ↦ ((ν - J) j + k).choose k) = 1 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hjne : J j ≠ 0 := Finsupp.mem_support_iff.mp hj
      have hjp : j.2 = i₀ j.1 := by
        by_contra hc
        exact hjne (by rw [hJapply j, ite_eq_right hc])
      rw [hsub0 j hjp, Nat.zero_add, Nat.choose_self]
    rw [hone, Nat.cast_one, one_mul]
    exact hν
  obtain ⟨w', hw'0, hw'⟩ :=
    exists_eval_ne_zero_of_coeff_ne_zero (s := fun p : κ × ι ↦ p.2 = i₀ p.1)
      (P := hasseDeriv J Q) hsub0 hcoeff
  have hshift : (shift w' Q).coeff J ≠ 0 := by rw [coeff_shift]; exact hw'
  set pt : κ × ι → K := fun p ↦ ∑ l, w' (p.1, l) * formCoordInv i₀ M p.1 l p.2 with hptdef
  have hsl : shift w' Q = linSubst (formCoordInv i₀ M) (shift pt P) := by
    rw [hQdef, substFormInv_eq_linSubst, shift_linSubst]
  obtain ⟨I, hI, hIdeg⟩ :=
    exists_coeff_ne_zero_of_coeff_linSubst_ne_zero (formCoordInv i₀ M) (shift pt P)
      (by rw [← hsl]; exact hshift)
  refine ⟨I, ?_, ?_⟩
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun h _ ↦ ?_)) hνt
    congr 1
    rw [← Nat.cast_sum, ← hIdeg h, hJsum h]
  · have hev : eval pt (hasseDeriv I P) ≠ 0 := by rw [← coeff_shift]; exact hI
    have hker : ∀ h : κ, ∑ i, M h i * pt (h, i) = 0 := by
      intro h
      have h1 : eval pt (blockForm M h) = eval w' (substFormInv i₀ M (blockForm M h)) := by
        rw [substFormInv_eq_linSubst, eval_linSubst]
      rw [substFormInv_blockForm hi₀] at h1
      have h2 : eval pt (blockForm M h) = ∑ i, M h i * pt (h, i) := by
        rw [blockForm, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, eval_C, eval_X]
      rw [h2] at h1
      rw [h1, eval_X, hw'0 (h, i₀ h) rfl]
    have hmem : ∀ h : κ, ∃ u : ρ → K, ∀ i, ∑ l, u l * y h l i = pt (h, i) := by
      intro h
      obtain ⟨u, hu⟩ := Submodule.mem_span_range_iff_exists_fun K |>.mp
        (hy h (fun i ↦ pt (h, i)) (hker h))
      refine ⟨u, fun i ↦ ?_⟩
      have := congrFun hu i
      simpa using this
    choose u hu using hmem
    intro hzero
    have h3 := eval_linSubst y (fun p : κ × ρ ↦ u p.1 p.2) (hasseDeriv I P)
    rw [hzero, map_zero] at h3
    exact hev (by simpa [hu] using h3.symm)

end Bridge

end MvPolynomial



end

end

end Upstream117

-- Upstream file DiophantineApproximation/FormSpecialization.lean
section Upstream118
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# Specializing a block of variables to two coordinates

The first half of the proof of the generalized Roth lemma (Bombieri–Gubler, Lemma 7.5.19). A
multihomogeneous polynomial in `m` blocks of `n + 1` variables has to be turned into a
polynomial in `m` variables, so that Layer 2.7 can be applied to it, and this has to be done
**without raising its height** and **without lowering its index** along the forms.

Both are achieved by specializing, in every block, all variables but two to `0` — one at a time,
after dividing out the largest power of the variable being killed. Dividing and specializing is
one operation on coefficients: the result has a subfamily of the coefficients of the original,
so its height cannot go up. The index does not go down because the whole procedure is a
monomial-by-monomial condition in the transformed coordinates, where the forms have become
variables. What is left, a multihomogeneous polynomial in two variables per block, is
dehomogenized to one variable per block by setting the second kept coordinate to `1`.

## Main definitions

* `MvPolynomial.evalZeroAt`: the substitution setting one variable to `0`.
* `MvPolynomial.zeroAt` and `MvPolynomial.zeroOut`: the forms with the coefficients at one
  variable, or at a set of variables, set to `0`.
* `MvPolynomial.deHom`: the dehomogenization `X (h, i₀ h) ↦ X h`, `X (h, i₁ h) ↦ 1`, everything
  else `↦ 0`, and `MvPolynomial.blockProj` the exponent it induces.

## Main results

* `MvPolynomial.coeff_evalZeroAt`: the coefficients of a specialization, and
  `MvPolynomial.evalZeroAt_eq_self_iff`, which says that a polynomial is fixed by it exactly
  when it does not involve the variable.
* `MvPolynomial.evalZeroAt_substFormInv`: **setting a variable to zero commutes with the change
  of coordinates**, after the coefficient of the forms at that variable has been set to zero.
* `MvPolynomial.exists_layer`: one step of the specialization, and
  `MvPolynomial.exists_elimination`: **the specialization to two coordinates in every block**.
* `MvPolynomial.deHom_monomial` and `MvPolynomial.deHom_coeff_correspondence`: the
  dehomogenization is a bijection on the monomials of a multihomogeneous polynomial that
  involves only the two kept coordinates.
* `MvPolynomial.formIndex_eq_index_deHom`: **the index along the forms is the index of Layer 2.3
  after dehomogenization** — Bombieri–Gubler 7.5.18, in the generality Lemma 7.5.19 needs.

## Implementation notes

⚠ **Dividing out and specializing is Mathlib's division by a monomial.** `MvPolynomial.divMonomial`
shifts the coefficients, `MvPolynomial.modMonomial` vanishes exactly when the monomial divides,
and the composite "divide by `X t ^ k`, then set `X t = 0`" reads off the coefficients of the
original at the exponents whose `t`-component is exactly `k`. No polynomial division has to be
written and the height statement is immediate from the coefficient formula.

⚠ **The variables have to be eliminated one at a time.** Taking the componentwise minimum of the
exponents and slicing once does not work: `X 1 + X 2` has no monomial in which both exponents
are minimal, and the slice would be `0`. Killing one variable at a time always leaves something,
because the minimum of a single exponent is attained. The composite of the steps *is* a single
slice, but at an exponent that no direct formula produces.

⚠ **The forms must be truncated as the variables are dropped.** `evalZeroAt_substFormInv` says
`evalZeroAt t ∘ substFormInv i₀ M = substFormInv i₀ (zeroAt t M) ∘ evalZeroAt t`: the
specialization commutes with the change of coordinates only after the coefficient of the form at
`t` has been set to `0` as well. Keeping the untruncated forms gives an inequality in the wrong
direction, and this is the one place in Layer 5.3 where the argument could silently break.

⚠ **Only one half of the book's claim is proved, and it is the half that is needed.**
Bombieri–Gubler assert that the specialization leaves the index unchanged, which is true and
needs the uniqueness of the decomposition of a polynomial in powers of the forms. What
`exists_elimination` gives is that the index does not *decrease*, which is all Lemma 7.5.19
consumes and which needs nothing beyond the monomial-by-monomial description of the ideal.

⚠ **Normalizing `M h (i₀ h)` to `1` removes a scaling of the variables.** Without it,
dehomogenization intertwines the inverse change of coordinates with a translation *composed
with* the diagonal scaling `X h ↦ (M h (i₀ h))⁻¹ X h`; the scaling does not move any support and
so does not move the order, but it has to be written down and carried. The normalization costs
nothing, because `MvPolynomial.formIndex_smul` says the index does not see it and the projective
height of a form does not either.

⚠ **Dehomogenization is injective on multihomogeneous polynomials, and that is the point.** A
monomial of multidegree `r` in two variables per block is determined by the exponent of one of
them, so `blockProj` is injective on the support and the coefficients of the dehomogenization
are the coefficients of the polynomial, not sums of them. Multihomogeneity is not decoration
here: in one block with variables `x₀`, `x₁` and the form `M = x₁`, the polynomial
`x₁ + x₀ ^ 2 - x₀` is not divisible by `M`, so its index along `M` is `0`, while its
dehomogenization at `x₀ = 1` is `t`, whose index at `0` is `1`.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
7.5.18 and the proof of Lemma 7.5.19.

This is Layer 5.3 of the `DiophantineApproximation` roadmap.
-/

section

noncomputable section

open Finset

open scoped ENNReal

namespace MvPolynomial

/-! ### Setting one variable to zero -/

section EvalZeroAt

variable {σ R : Type*} [CommRing R] [DecidableEq σ]

/-- The substitution that sets the variable `t` to `0` and leaves every other variable alone. -/
def evalZeroAt (t : σ) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun s ↦ if s = t then 0 else X s

theorem coeff_evalZeroAt (t : σ) (P : MvPolynomial σ R) (ν : σ →₀ ℕ) :
    (evalZeroAt t P).coeff ν = if ν t = 0 then P.coeff ν else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial μ a =>
      by_cases hμ : μ t = 0
      · have hprod : (μ.prod fun s k ↦ (if s = t then (0 : MvPolynomial σ R) else X s) ^ k)
            = μ.prod fun s k ↦ X s ^ k :=
          Finset.prod_congr rfl fun s hs ↦ by
            have hst : s ≠ t := fun hc ↦ (Finsupp.mem_support_iff.mp hs) (hc ▸ hμ)
            simp [hst]
        have hev : evalZeroAt t (monomial μ a) = monomial μ a := by
          rw [evalZeroAt, aeval_monomial, hprod, MvPolynomial.algebraMap_eq, ← monomial_eq]
        rw [hev]
        split_ifs with hν
        · rfl
        · have hne : μ ≠ ν := fun hc ↦ hν (hc ▸ hμ)
          simp [MvPolynomial.coeff_monomial, hne]
      · have hts : t ∈ μ.support := Finsupp.mem_support_iff.mpr hμ
        have hev : evalZeroAt t (monomial μ a) = 0 := by
          rw [evalZeroAt, aeval_monomial]
          have hz : (μ.prod fun s k ↦ (if s = t then (0 : MvPolynomial σ R) else X s) ^ k) = 0 := by
            rw [Finsupp.prod, ← Finset.prod_erase_mul _ _ hts]
            simp [hμ]
          rw [hz, mul_zero]
        rw [hev]
        split_ifs with hν
        · have hne : μ ≠ ν := fun hc ↦ hμ (hc ▸ hν)
          simp [MvPolynomial.coeff_monomial, hne]
        · simp
  | add p q hp hq =>
      have hsum : ((evalZeroAt t p + evalZeroAt t q).coeff ν)
          = (evalZeroAt t p).coeff ν + (evalZeroAt t q).coeff ν := by simp
      have hpq : ((p + q).coeff ν) = p.coeff ν + q.coeff ν := by simp
      rw [map_add, hsum, hp, hq, hpq]
      split_ifs <;> simp

theorem coeff_evalZeroAt_ne_zero {t : σ} {P : MvPolynomial σ R} {ν : σ →₀ ℕ}
    (h : (evalZeroAt t P).coeff ν ≠ 0) : ν t = 0 ∧ P.coeff ν ≠ 0 := by
  rw [coeff_evalZeroAt] at h
  by_cases hν : ν t = 0
  · exact ⟨hν, by rwa [ite_eq_left hν] at h⟩
  · exact absurd (ite_eq_right hν) h

theorem weightedOrder_le_weightedOrder_evalZeroAt (w : σ → ℝ≥0∞) (t : σ)
    (P : MvPolynomial σ R) :
    weightedOrder w P ≤ weightedOrder w (evalZeroAt t P) :=
  le_weightedOrder fun _ hν ↦
    weightedOrder_le_of_coeff_ne_zero (coeff_evalZeroAt_ne_zero hν).2

end EvalZeroAt

/-! ### The commutation with the change of coordinates -/

section Commute

variable {K : Type*} [Field K] {κ ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem evalZeroAt_X_self {σ R : Type*} [CommRing R] [DecidableEq σ] (t : σ) :
    evalZeroAt t (X t : MvPolynomial σ R) = 0 := by simp [evalZeroAt]

omit [Fintype ι] [DecidableEq ι] in
theorem evalZeroAt_X_of_ne {σ R : Type*} [CommRing R] [DecidableEq σ] {s t : σ} (h : s ≠ t) :
    evalZeroAt t (X s : MvPolynomial σ R) = X s := by simp [evalZeroAt, h]

/-- The forms `M` with the coefficient at the variable `t` set to zero. -/
def zeroAt (t : κ × ι) (M : κ → ι → K) : κ → ι → K :=
  fun h i ↦ if (h, i) = t then 0 else M h i

omit [Fintype ι] in
theorem zeroAt_apply_of_ne {t : κ × ι} (M : κ → ι → K) {h : κ} {i : ι}
    (hc : ((h, i) : κ × ι) ≠ t) : zeroAt t M h i = M h i := by simp [zeroAt, hc]

/-- **Setting a variable to zero commutes with the inverse change of coordinates**, provided the
form is also truncated at that variable. -/
theorem evalZeroAt_substFormInv {i₀ : κ → ι} (M : κ → ι → K) {t : κ × ι} (ht : t.2 ≠ i₀ t.1)
    (P : MvPolynomial (κ × ι) K) :
    evalZeroAt t (substFormInv i₀ M P) = substFormInv i₀ (zeroAt t M) (evalZeroAt t P) := by
  have key : (evalZeroAt t).comp (substFormInv i₀ M)
      = (substFormInv i₀ (zeroAt t M)).comp (evalZeroAt t) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    have hne : ((h, i₀ h) : κ × ι) ≠ t := fun hc ↦ ht (by rw [← hc])
    simp only [AlgHom.comp_apply]
    by_cases hi : i = i₀ h
    · subst hi
      have hsum : ∑ i' ∈ univ.erase (i₀ h), evalZeroAt t (C (M h i') * X ((h, i') : κ × ι))
          = ∑ i' ∈ univ.erase (i₀ h), C (zeroAt t M h i') * X ((h, i') : κ × ι) := by
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]
        by_cases hc : ((h, i') : κ × ι) = t
        · rw [hc, evalZeroAt_X_self, mul_zero, zeroAt]
          simp [← hc]
        · rw [evalZeroAt_X_of_ne hc, zeroAt_apply_of_ne M hc]
      rw [evalZeroAt_X_of_ne hne, substFormInv_X_self, substFormInv_X_self,
        zeroAt_apply_of_ne M hne, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
        map_sub, evalZeroAt_X_of_ne hne, map_sum, hsum]
    · rw [substFormInv_X_of_ne i₀ M hi]
      by_cases hc : ((h, i) : κ × ι) = t
      · rw [hc, evalZeroAt_X_self, map_zero]
      · rw [evalZeroAt_X_of_ne hc, substFormInv_X_of_ne i₀ _ hi]
  exact congrArg (fun f ↦ f P) key

end Commute

/-! ### Eliminating one variable -/

section Elim

variable {K : Type*} [Field K] {κ ι : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- **One step of the specialization.** Divide `P` by the largest power of the variable `t`
dividing it and then set `t` to zero. The result is nonzero, its coefficients are coefficients
of `P`, it is multihomogeneous of a smaller multidegree, and its index along the truncated forms
is at least the index of `P`. -/
theorem exists_layer {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) {i₀ : κ → ι} {M : κ → ι → K}
    (hM : ∀ h, M h (i₀ h) ≠ 0) {t : κ × ι} (ht : t.2 ≠ i₀ t.1)
    {r : κ → ℕ} {P : MvPolynomial (κ × ι) K} (hP0 : P ≠ 0) (hP : IsMultiHomogeneous r P) :
    ∃ (e : κ × ι →₀ ℕ) (Q : MvPolynomial (κ × ι) K), (∀ s, s ≠ t → e s = 0) ∧ Q ≠ 0 ∧
      (∀ ν, Q.coeff ν ≠ 0 → Q.coeff ν = P.coeff (ν + e)) ∧
      (∀ ν ∈ Q.support, ν t = 0) ∧
      (∃ r' : κ → ℕ, (∀ h, r' h ≤ r h) ∧ IsMultiHomogeneous r' Q) ∧
      formIndex d M P ≤ formIndex d (zeroAt t M) Q := by
  classical
  obtain ⟨t₁, t₂⟩ := t
  have hsupp : P.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun hc ↦ hP0 (support_eq_empty.mp hc)
  have hSne : (P.support.image fun ν ↦ ν ((t₁, t₂) : κ × ι)).Nonempty := hsupp.image _
  set k := (P.support.image fun ν ↦ ν ((t₁, t₂) : κ × ι)).min' hSne with hkdef
  have hkle : ∀ ν ∈ P.support, k ≤ ν ((t₁, t₂) : κ × ι) := fun ν hν ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hν)
  obtain ⟨ν₀, hν₀, hν₀t⟩ : ∃ ν₀ ∈ P.support, ν₀ ((t₁, t₂) : κ × ι) = k :=
    Finset.mem_image.mp (Finset.min'_mem _ hSne)
  set e : κ × ι →₀ ℕ := Finsupp.single ((t₁, t₂) : κ × ι) k with hedef
  have hezero : ∀ s, s ≠ ((t₁, t₂) : κ × ι) → e s = 0 := fun s hs ↦ by
    rw [hedef, Finsupp.single_apply, ite_eq_right (Ne.symm hs)]
  have hele : ∀ ν ∈ P.support, e ≤ ν := by
    intro ν hν s
    rcases eq_or_ne s ((t₁, t₂) : κ × ι) with rfl | hs
    · rw [hedef, Finsupp.single_eq_same]
      exact hkle ν hν
    · rw [hezero s hs]
      exact Nat.zero_le _
  have hmod : modMonomial P e = 0 := by
    ext ν
    by_cases hle : e ≤ ν
    · rw [coeff_modMonomial_of_le _ hle]
      simp
    · rw [coeff_modMonomial_of_not_le _ hle]
      have hns : ν ∉ P.support := fun hc ↦ hle (hele ν hc)
      simp [notMem_support_iff.mp hns]
  have hPR : monomial e 1 * divMonomial P e = P := by
    have h := divMonomial_add_modMonomial P e
    rwa [hmod, add_zero] at h
  set R := divMonomial P e with hRdef
  have hcoeffR : ∀ ν, R.coeff ν = P.coeff (ν + e) := fun ν ↦ by
    rw [hRdef, coeff_divMonomial, add_comm]
  set Q := evalZeroAt ((t₁, t₂) : κ × ι) R with hQdef
  have hcoeffQ : ∀ ν, Q.coeff ν ≠ 0 → Q.coeff ν = P.coeff (ν + e) := by
    intro ν hν
    rw [hQdef, coeff_evalZeroAt, ite_eq_left (coeff_evalZeroAt_ne_zero (by rwa [← hQdef])).1,
      hcoeffR]
  have hsuppQ : ∀ ν ∈ Q.support, ν ((t₁, t₂) : κ × ι) = 0 := fun ν hν ↦
    (coeff_evalZeroAt_ne_zero (by rw [← hQdef]; exact mem_support_iff.mp hν)).1
  have hQ0 : Q ≠ 0 := by
    have hle0 : e ≤ ν₀ := hele ν₀ hν₀
    refine fun hc ↦ (mem_support_iff.mp hν₀) ?_
    have hcq : Q.coeff (ν₀ - e) = 0 := by rw [hc]; simp
    rw [hQdef, coeff_evalZeroAt] at hcq
    have hz : (ν₀ - e) ((t₁, t₂) : κ × ι) = 0 := by
      have : e ((t₁, t₂) : κ × ι) = k := by rw [hedef, Finsupp.single_eq_same]
      simp [Finsupp.tsub_apply, this, hν₀t]
    rw [ite_eq_left hz, hcoeffR, tsub_add_cancel_of_le hle0] at hcq
    exact hcq
  refine ⟨e, Q, hezero, hQ0, hcoeffQ, hsuppQ,
    ⟨fun h ↦ r h - ∑ i, e (h, i), fun h ↦ Nat.sub_le _ _, ?_⟩, ?_⟩
  · intro ν hν h
    have hPc : P.coeff (ν + e) ≠ 0 := by rw [← hcoeffQ ν hν]; exact hν
    have hr := hP hPc h
    have hsplit : ∑ i, (ν + e) (h, i) = (∑ i, ν (h, i)) + ∑ i, e (h, i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    change ∑ i, ν (h, i) = r h - ∑ i, e (h, i)
    omega
  · have hne : ((t₁, i₀ t₁) : κ × ι) ≠ (t₁, t₂) := fun hc ↦ ht (congrArg Prod.snd hc).symm
    have hM' : ∀ h, zeroAt ((t₁, t₂) : κ × ι) M h (i₀ h) ≠ 0 := by
      intro h
      rw [zeroAt_apply_of_ne M (fun hc ↦ ht (by rw [← hc]))]
      exact hM h
    have hw : formWeight i₀ d ((t₁, t₂) : κ × ι) = 0 := by simp [formWeight, ht]
    have hXt : substFormInv i₀ M (X ((t₁, t₂) : κ × ι)) = X (t₁, t₂) :=
      substFormInv_X_of_ne i₀ M ht
    have hmone : substFormInv i₀ M (monomial e 1) = monomial e 1 := by
      rw [hedef, ← X_pow_eq_monomial, map_pow, hXt]
    have hsubP : substFormInv i₀ M P = monomial e 1 * substFormInv i₀ M R := by
      rw [← hPR, map_mul, hmone]
    have hweight : Finsupp.weight (formWeight i₀ d) e = 0 := by
      rw [hedef, Finsupp.weight_apply, Finsupp.sum_single_index (by simp), hw, smul_zero]
    rw [formIndex_eq_weightedOrder hd hM, formIndex_eq_weightedOrder hd hM', hsubP,
      weightedOrder_mul (formWeight_ne_top i₀ d), weightedOrder_monomial one_ne_zero, hweight,
      zero_add, hQdef, ← evalZeroAt_substFormInv M ht]
    exact weightedOrder_le_weightedOrder_evalZeroAt _ _ _

end Elim

/-! ### Eliminating a set of variables -/

section ElimSet

variable {K : Type*} [Field K] {κ ι : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- The forms `M` with the coefficients at the variables of `T` set to zero. -/
def zeroOut (T : Finset (κ × ι)) (M : κ → ι → K) : κ → ι → K :=
  fun h i ↦ if (h, i) ∈ T then 0 else M h i

omit [Fintype ι] [Fintype κ] in
@[simp]
theorem zeroOut_empty (M : κ → ι → K) : zeroOut ∅ M = M := by
  funext h i
  simp [zeroOut]

omit [Fintype ι] [Fintype κ] in
theorem zeroOut_zeroAt (t : κ × ι) (T : Finset (κ × ι)) (M : κ → ι → K) :
    zeroOut T (zeroAt t M) = zeroOut (insert t T) M := by
  funext h i
  simp only [zeroOut, zeroAt, Finset.mem_insert]
  split_ifs <;> tauto

omit [Fintype ι] [Fintype κ] in
theorem zeroOut_apply_of_mem {T : Finset (κ × ι)} (M : κ → ι → K) {h : κ} {i : ι}
    (hc : ((h, i) : κ × ι) ∈ T) : zeroOut T M h i = 0 := by simp [zeroOut, hc]

omit [Fintype ι] [Fintype κ] in
theorem zeroOut_apply_of_notMem {T : Finset (κ × ι)} (M : κ → ι → K) {h : κ} {i : ι}
    (hc : ((h, i) : κ × ι) ∉ T) : zeroOut T M h i = M h i := by simp [zeroOut, hc]

/-- **The specialization to two coordinates in every block.** Eliminating the variables of `T`
one at a time produces a nonzero polynomial whose coefficients are coefficients of `P`, which
does not involve any variable of `T`, which is multihomogeneous of a smaller multidegree, and
whose index along the truncated forms is at least the index of `P`. -/
theorem exists_elimination {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) {i₀ : κ → ι} (T : Finset (κ × ι)) :
    (∀ t ∈ T, t.2 ≠ i₀ t.1) → ∀ (M : κ → ι → K), (∀ h, M h (i₀ h) ≠ 0) →
      ∀ (r : κ → ℕ) (P : MvPolynomial (κ × ι) K), P ≠ 0 → IsMultiHomogeneous r P →
      ∃ (k : κ × ι →₀ ℕ) (Q : MvPolynomial (κ × ι) K),
        (∀ s, s ∉ T → k s = 0) ∧ Q ≠ 0 ∧
        (∀ ν, Q.coeff ν ≠ 0 → Q.coeff ν = P.coeff (ν + k)) ∧
        (∀ t ∈ T, ∀ ν ∈ Q.support, ν t = 0) ∧
        (∃ r' : κ → ℕ, (∀ h, r' h ≤ r h) ∧ IsMultiHomogeneous r' Q) ∧
        formIndex d M P ≤ formIndex d (zeroOut T M) Q := by
  classical
  induction T using Finset.induction with
  | empty =>
      intro _ M _ r P hP0 hP
      refine ⟨0, P, fun s _ ↦ rfl, hP0, fun ν _ ↦ by simp, fun t ht ↦ absurd ht (by simp),
        ⟨r, fun _ ↦ le_rfl, hP⟩, ?_⟩
      rw [zeroOut_empty]
  | insert t T htT ih =>
      intro hT M hM r P hP0 hP
      have htne : t.2 ≠ i₀ t.1 := hT t (Finset.mem_insert_self t T)
      obtain ⟨e, P₁, hezero, hP₁0, hP₁coeff, hP₁supp, ⟨r₁, hr₁, hP₁⟩, hP₁idx⟩ :=
        exists_layer hd hM htne hP0 hP
      have hM₁ : ∀ h, zeroAt t M h (i₀ h) ≠ 0 := by
        intro h
        rw [zeroAt_apply_of_ne M (fun hc ↦ htne (by rw [← hc]))]
        exact hM h
      obtain ⟨k, Q, hkzero, hQ0, hQcoeff, hQsupp, ⟨r₂, hr₂, hQ⟩, hQidx⟩ :=
        ih (fun t' ht' ↦ hT t' (Finset.mem_insert_of_mem ht')) (zeroAt t M) hM₁ r₁ P₁ hP₁0 hP₁
      have hkt : k t = 0 := hkzero t htT
      have hQt : ∀ ν, Q.coeff ν ≠ 0 → ν t = 0 := by
        intro ν hν
        have h1 : P₁.coeff (ν + k) ≠ 0 := by rw [← hQcoeff ν hν]; exact hν
        have h2 := hP₁supp (ν + k) (mem_support_iff.mpr h1)
        simpa [hkt] using h2
      refine ⟨k + e, Q, ?_, hQ0, ?_, ?_, ⟨r₂, fun h ↦ (hr₂ h).trans (hr₁ h), hQ⟩, ?_⟩
      · intro s hs
        rw [Finset.mem_insert] at hs
        push Not at hs
        simp [hkzero s hs.2, hezero s hs.1]
      · intro ν hν
        have h1 : P₁.coeff (ν + k) ≠ 0 := by rw [← hQcoeff ν hν]; exact hν
        rw [hQcoeff ν hν, hP₁coeff (ν + k) h1, add_assoc]
      · intro t' ht' ν hν
        rw [Finset.mem_insert] at ht'
        rcases ht' with rfl | ht'
        · exact hQt ν (mem_support_iff.mp hν)
        · exact hQsupp t' ht' ν hν
      · rw [← zeroOut_zeroAt]
        exact le_trans hP₁idx hQidx

end ElimSet

/-! ### Dehomogenizing the two remaining coordinates -/

theorem sum_single_apply {α : Type*} [Fintype α] (c : α → ℕ) (a : α) :
    (∑ b, Finsupp.single b (c b)) a = c a := by
  classical
  rw [Finset.sum_apply',
    Finset.sum_eq_single_of_mem (f := fun b ↦ (Finsupp.single b (c b) : α →₀ ℕ) a) a
      (Finset.mem_univ a) (fun b _ hb ↦ by simp [hb])]
  exact Finsupp.single_eq_same

theorem monomial_eq_prod_X_pow {σ K : Type*} [Field K] [Fintype σ] (ν : σ →₀ ℕ) (a : K) :
    monomial ν a = C a * ∏ p : σ, X p ^ ν p := by
  classical
  rw [monomial_eq, Finsupp.prod]
  refine congrArg _ (Finset.prod_subset (Finset.subset_univ _) fun p _ hp ↦ ?_)
  rw [Finsupp.notMem_support_iff.mp hp, pow_zero]

section DeHom

variable {K : Type*} [Field K] {κ ι : Type*} [DecidableEq ι]

/-- The dehomogenization that sends `X (h, i₀ h)` to `X h`, the second kept coordinate to `1`,
and every other variable to `0`. -/
def deHom (i₀ i₁ : κ → ι) : MvPolynomial (κ × ι) K →ₐ[K] MvPolynomial κ K :=
  aeval fun p : κ × ι ↦ if p.2 = i₀ p.1 then X p.1 else if p.2 = i₁ p.1 then 1 else 0

variable (i₀ i₁ : κ → ι)

@[simp]
theorem deHom_X_i₀ (h : κ) : deHom i₀ i₁ (X ((h, i₀ h) : κ × ι)) = (X h : MvPolynomial κ K) := by
  simp [deHom]

theorem deHom_X_i₁ {h : κ} (hne : i₁ h ≠ i₀ h) :
    deHom i₀ i₁ (X ((h, i₁ h) : κ × ι)) = (1 : MvPolynomial κ K) := by
  simp [deHom, hne]

theorem deHom_X_other {h : κ} {i : ι} (h0 : i ≠ i₀ h) (h1 : i ≠ i₁ h) :
    deHom i₀ i₁ (X ((h, i) : κ × ι)) = (0 : MvPolynomial κ K) := by
  simp [deHom, h0, h1]

variable [Finite ι] [Fintype κ]

omit [DecidableEq ι] in
/-- The exponent obtained by keeping only the coordinates `i₀ h`. -/
def blockProj (ν : κ × ι →₀ ℕ) : κ →₀ ℕ :=
  ∑ h, Finsupp.single h (ν (h, i₀ h))

omit [DecidableEq ι] [Finite ι] in
theorem blockProj_apply (ν : κ × ι →₀ ℕ) (h : κ) : blockProj i₀ ν h = ν (h, i₀ h) :=
  sum_single_apply _ h

/-- **The dehomogenization of a monomial that involves only the two kept coordinates.** -/
theorem deHom_monomial (hne : ∀ h, i₁ h ≠ i₀ h) {ν : κ × ι →₀ ℕ}
    (hdrop : ∀ h i, i ≠ i₀ h → i ≠ i₁ h → ν (h, i) = 0) (a : K) :
    deHom i₀ i₁ (monomial ν a) = monomial (blockProj i₀ ν) a := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hblock : ∀ h : κ, ∏ i, deHom i₀ i₁ (X ((h, i) : κ × ι)) ^ ν (h, i)
      = (X h : MvPolynomial κ K) ^ ν (h, i₀ h) := by
    intro h
    rw [Finset.prod_eq_single_of_mem (i₀ h) (Finset.mem_univ _) (fun i _ hi ↦ ?_), deHom_X_i₀]
    by_cases h1 : i = i₁ h
    · rw [h1, deHom_X_i₁ i₀ i₁ (hne h), one_pow]
    · rw [deHom_X_other i₀ i₁ hi h1, hdrop h i hi h1, pow_zero]
  rw [monomial_eq_prod_X_pow, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
    map_prod, Fintype.prod_prod_type]
  simp only [map_pow]
  rw [Finset.prod_congr rfl fun h _ ↦ hblock h, blockProj, prod_X_pow_eq_monomial_finset_sum,
    C_mul_monomial, mul_one]

end DeHom

/-! ### The index after dehomogenization -/

section Compare

variable {K : Type*} [Field K] {κ ι : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] (i₀ i₁ : κ → ι) {M : κ → ι → K}

omit [Fintype ι] [Fintype κ] in
theorem evalZeroAt_eq_self_iff {t : κ × ι} {P : MvPolynomial (κ × ι) K} :
    evalZeroAt t P = P ↔ ∀ ν ∈ P.support, ν t = 0 := by
  constructor
  · intro h ν hν
    rw [← h] at hν
    exact (coeff_evalZeroAt_ne_zero (mem_support_iff.mp hν)).1
  · intro h
    ext ν
    rw [coeff_evalZeroAt]
    split_ifs with hν
    · rfl
    · exact (notMem_support_iff.mp fun hc ↦ hν (h ν hc)).symm

omit [Fintype κ] [DecidableEq κ] in
/-- **Dehomogenizing intertwines the inverse change of coordinates with a translation.** -/
theorem deHom_substFormInv (hne : ∀ h, i₁ h ≠ i₀ h) (hM1 : ∀ h, M h (i₀ h) = 1)
    (P : MvPolynomial (κ × ι) K) :
    deHom i₀ i₁ (substFormInv i₀ M P)
      = taylorAt (fun h ↦ -(M h (i₁ h))) (deHom i₀ i₁ P) := by
  have key : (deHom i₀ i₁).comp (substFormInv i₀ M)
      = (taylorAt (fun h ↦ -(M h (i₁ h)))).comp (deHom i₀ i₁) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    simp only [AlgHom.comp_apply]
    by_cases hi : i = i₀ h
    · subst hi
      have hsum : ∑ i ∈ univ.erase (i₀ h), deHom i₀ i₁ (C (M h i) * X ((h, i) : κ × ι))
          = C (M h (i₁ h)) := by
        rw [Finset.sum_eq_single_of_mem (i₁ h)
          (Finset.mem_erase.mpr ⟨hne h, Finset.mem_univ _⟩) (fun i hi hi1 ↦ ?_)]
        · rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
            deHom_X_i₁ i₀ i₁ (hne h), mul_one]
        · rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
            deHom_X_other i₀ i₁ (Finset.mem_erase.mp hi).1 hi1, mul_zero]
      rw [substFormInv_X_self, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
        map_sub, deHom_X_i₀, map_sum, hsum, hM1 h, inv_one, map_one, one_mul,
        taylorAt_X]
      rw [map_neg]
      ring
    · rw [substFormInv_X_of_ne i₀ M hi]
      by_cases h1 : i = i₁ h
      · rw [h1, deHom_X_i₁ i₀ i₁ (hne h), map_one]
      · rw [deHom_X_other i₀ i₁ hi h1, map_zero]
  exact congrArg (fun f ↦ f P) key

omit [Fintype ι] [Fintype κ] in
theorem zeroAt_eq_self {t : κ × ι} (M : κ → ι → K) (ht : M t.1 t.2 = 0) : zeroAt t M = M := by
  obtain ⟨t₁, t₂⟩ := t
  funext h i
  simp only [zeroAt]
  split_ifs with hc
  · have h1 : h = t₁ := congrArg Prod.fst hc
    have h2 : i = t₂ := congrArg Prod.snd hc
    subst h1
    subst h2
    exact ht.symm
  · rfl

omit [DecidableEq κ] in
/-- **The coefficients of the dehomogenization are the coefficients of the polynomial.** For a
multihomogeneous polynomial that involves only the two kept coordinates in each block, the
projection `MvPolynomial.blockProj` is a bijection from its monomials to those of its
dehomogenization. -/
theorem deHom_coeff_correspondence (hne : ∀ h, i₁ h ≠ i₀ h) {r : κ → ℕ}
    {S : MvPolynomial (κ × ι) K} (hS : IsMultiHomogeneous r S)
    (hSdrop : ∀ h i, i ≠ i₀ h → i ≠ i₁ h → ∀ ν ∈ S.support, ν (h, i) = 0) :
    (∀ ν ∈ S.support, (deHom i₀ i₁ S).coeff (blockProj i₀ ν) = S.coeff ν) ∧
      ∀ l : κ →₀ ℕ, (deHom i₀ i₁ S).coeff l ≠ 0 → ∃ ν ∈ S.support, blockProj i₀ ν = l := by
  classical
  have hdeHom : deHom i₀ i₁ S
      = ∑ ν ∈ S.support, monomial (blockProj i₀ ν) (S.coeff ν) := by
    conv_lhs => rw [S.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun ν hν ↦
      deHom_monomial i₀ i₁ hne (fun h i hi0 hi1 ↦ hSdrop h i hi0 hi1 ν hν) _
  have hpair : ∀ ν ∈ S.support, ∀ h, ν (h, i₀ h) + ν (h, i₁ h) = r h := by
    intro ν hν h
    rw [← hS (mem_support_iff.mp hν) h,
      ← Finset.sum_subset (Finset.subset_univ ({i₀ h, i₁ h} : Finset ι))
        (fun i _ hi ↦ hSdrop h i (fun hc ↦ hi (by simp [hc])) (fun hc ↦ hi (by simp [hc])) ν hν),
      Finset.sum_pair (Ne.symm (hne h))]
  have hinj : ∀ ν ∈ S.support, ∀ ν' ∈ S.support, blockProj i₀ ν = blockProj i₀ ν' → ν = ν' := by
    intro ν hν ν' hν' hbp
    ext p
    obtain ⟨h, i⟩ := p
    have h0 : ν (h, i₀ h) = ν' (h, i₀ h) := by
      rw [← blockProj_apply i₀ ν h, ← blockProj_apply i₀ ν' h, hbp]
    by_cases hi0 : i = i₀ h
    · rw [hi0]; exact h0
    · by_cases hi1 : i = i₁ h
      · have e1 := hpair ν hν h
        have e2 := hpair ν' hν' h
        rw [hi1]
        omega
      · rw [hSdrop h i hi0 hi1 ν hν, hSdrop h i hi0 hi1 ν' hν']
  refine ⟨fun ν hν ↦ ?_, fun l hl ↦ ?_⟩
  · rw [hdeHom, coeff_sum, Finset.sum_eq_single_of_mem ν hν (fun ν' hν' hne' ↦ ?_)]
    · simp [coeff_monomial]
    · rw [coeff_monomial]
      exact ite_eq_right (fun hc ↦ hne' (hinj ν' hν' ν hν hc))
  · by_contra hc
    push Not at hc
    rw [hdeHom, coeff_sum] at hl
    exact hl (Finset.sum_eq_zero fun ν hν ↦ by
      rw [coeff_monomial]
      exact ite_eq_right (hc ν hν))

omit [DecidableEq κ] in
/-- **The index along the forms is the index of Layer 2.3 after dehomogenization.** This is
Bombieri–Gubler 7.5.18, in the generality the generalized Roth lemma needs it. -/
theorem formIndex_eq_index_deHom {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) (hne : ∀ h, i₁ h ≠ i₀ h)
    (hM1 : ∀ h, M h (i₀ h) = 1) (hMdrop : ∀ h i, i ≠ i₀ h → i ≠ i₁ h → M h i = 0)
    {r : κ → ℕ} {Q : MvPolynomial (κ × ι) K} (hQ : IsMultiHomogeneous r Q)
    (hQdrop : ∀ h i, i ≠ i₀ h → i ≠ i₁ h → ∀ ν ∈ Q.support, ν (h, i) = 0) :
    formIndex d M Q = index d (fun h ↦ -(M h (i₁ h))) (deHom i₀ i₁ Q) := by
  classical
  have hM0 : ∀ h, M h (i₀ h) ≠ 0 := fun h ↦ by rw [hM1 h]; exact one_ne_zero
  have hRdrop : ∀ (h : κ) (i : ι), i ≠ i₀ h → i ≠ i₁ h →
      ∀ ν ∈ (substFormInv i₀ M Q).support, ν (h, i) = 0 := by
    intro h i hi0 hi1
    have hQt : evalZeroAt ((h, i) : κ × ι) Q = Q :=
      evalZeroAt_eq_self_iff.mpr (fun ν hν ↦ hQdrop h i hi0 hi1 ν hν)
    have hcomm := evalZeroAt_substFormInv (t := ((h, i) : κ × ι)) M hi0 Q
    rw [hQt, zeroAt_eq_self M (hMdrop h i hi0 hi1)] at hcomm
    exact evalZeroAt_eq_self_iff.mp hcomm
  obtain ⟨hcoeff, hsurj⟩ :=
    deHom_coeff_correspondence i₀ i₁ hne (hQ.substFormInv i₀ M) hRdrop
  have hwt : ∀ ν : κ × ι →₀ ℕ,
      Finsupp.weight (fun h ↦ ENNReal.ofReal (d h)⁻¹) (blockProj i₀ ν)
        = Finsupp.weight (formWeight i₀ d) ν := by
    intro ν
    rw [weight_formWeight hd, Finsupp.weight_ofReal_inv d hd,
      Finsupp.sum_fintype _ _ (by simp)]
    exact congrArg _ (Finset.sum_congr rfl fun h _ ↦ by rw [blockProj_apply])
  have hord : weightedOrder (formWeight i₀ d) (substFormInv i₀ M Q)
      = weightedOrder (fun h ↦ ENNReal.ofReal (d h)⁻¹)
          (deHom i₀ i₁ (substFormInv i₀ M Q)) := by
    refine le_antisymm (le_weightedOrder fun l hl ↦ ?_) (le_weightedOrder fun ν hν ↦ ?_)
    · obtain ⟨ν, hν, rfl⟩ := hsurj l hl
      rw [hwt]
      exact weightedOrder_le_of_coeff_ne_zero (mem_support_iff.mp hν)
    · rw [← hwt ν]
      exact weightedOrder_le_of_coeff_ne_zero
        (by rw [hcoeff ν (mem_support_iff.mpr hν)]; exact hν)
  rw [formIndex_eq_weightedOrder hd hM0, index_eq_weightedOrder d hd,
    ← deHom_substFormInv i₀ i₁ hne hM1]
  exact hord

end Compare

end MvPolynomial

end
end
end Upstream118

-- Upstream file DiophantineApproximation/GeneralizedRothLemma.lean
section Upstream119
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# The generalized Roth lemma

**Bombieri–Gubler, Lemma 7.5.19.** Let `P` be a nonzero multihomogeneous polynomial in `m + 1`
blocks of `n + 1` variables over a number field, of multidegree at most `d`, let `M h` be a
nonzero linear form on the `h`-th block, and let `0 < σ ≤ 1 / 2`. If the degrees drop,
`d (h + 1) ≤ σ d h`, and the forms have large height,
`n σ⁻¹ (h(P) + 4 (m + 1) d 0) ≤ d h · h(M h)` for every `h`, then the index of `P` along the
forms is at most `2 (m + 1) σ ^ ((1 / 2) ^ m)`.

This is Layer 2.7 in multihomogeneous dress, and the proof is the reduction to it:
`DiophantineApproximation/FormSpecialization.lean` specializes every block to two coordinates
without raising the height or lowering the index and then dehomogenizes to one variable per
block, and what is left is the height statement that picks the second coordinate — the height of
a tuple is at most the product of the heights of its ratios to one nonvanishing coordinate, so
one of the `n` ratios carries at least `1 / n` of it.

## Main results

* `Height.mulHeight_le_prod_mulHeight₁_div` and
  `Height.exists_logHeight_le_mul_logHeight₁_div`: **the height of a tuple against the heights
  of its ratios**, in multiplicative and logarithmic form. The second is the book's
  `h(b) ≤ n max_i h((b 0, b i))`.
* `MvPolynomial.mulHeight_le_of_coeff_subfamily` and
  `MvPolynomial.logHeight_le_of_coeff_subfamily`: a polynomial whose coefficients are
  coefficients of another has at most its height.
* `MvPolynomial.formIndex_le_of_degree_ratio`: **the generalized Roth lemma**.

## Implementation notes

⚠ **The factor `n` in the book's bound for the restricted form is the multiplication table.**
After normalizing one nonvanishing coordinate to `1`, each local factor of the tuple is a maximum
of numbers one of which is `1`, hence at most the product of the `n` local factors of the pairs;
and the product of the heights of the pairs is the height of the tuple of all products of subsets,
by Mathlib's `Height.mulHeight_fun_prod_eq`. No inequality between local factors has to be
transported by hand: the tuple of ratios is a re-indexing of that multiplication table, and
`Height.mulHeight_comp_le` finishes.

⚠ **`1 ≤ n` is load-bearing, and it is the only place it is used.** With `n = 0` there is no
second coordinate to keep, the block has one variable, and the dehomogenization has nothing to
dehomogenize. It enters as the nonemptiness of `Finset.univ.erase (i₀ h)`.

⚠ **The second kept coordinate need not be one where the form survives.** The book arranges
`b (j 1) ≠ 0` so as to have a genuine point `ξ j = -b (j 0) / b (j 1)`; here the point is
`-M h (i₁ h)` whatever that is, and the hypothesis on the heights is passed to Layer 2.7
verbatim. The case `M h (i₁ h) = 0` cannot occur under that hypothesis — it would force
`h(M h) = 0` against `h(P) + 4 (m + 1) d 0 > 0` — but the proof never has to know that.

⚠ **The book's "partial degrees at most `d`" is multihomogeneity of multidegree at most `d`.**
The dehomogenization needs a multidegree, not just a degree bound: it is the multidegree that
makes the map injective on monomials. The statement therefore carries an explicit multidegree
`r` with `r h ≤ d h`, which is what Layer 5.2's auxiliary polynomial supplies.

⚠ **Heights are Mathlib's relative ones**, so the constant term `4 (m + 1) d 0` of the
hypothesis carries the factor `totalWeight K`, exactly as in Layer 2.7; dividing every height by
`totalWeight K = [K : ℚ]` gives the book's statement in absolute logarithmic heights.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Lemma 7.5.19.

This is Layer 5.3 of the `DiophantineApproximation` roadmap.
-/

section

noncomputable section

open Finset Height AdmissibleAbsValues

open scoped ENNReal

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The height of a tuple is at most the product of the heights of its ratios** to one
nonvanishing coordinate. The ratios normalize that coordinate to `1`, and then each local factor
is a maximum of numbers at least one of which is `1`, hence at most the product. -/
theorem mulHeight_le_prod_mulHeight₁_div (b : ι → K) (i₀ : ι) (hb : b i₀ ≠ 0) :
    mulHeight b ≤ ∏ i ∈ univ.erase i₀, mulHeight₁ (b i / b i₀) := by
  classical
  have hci₀ : b i₀ / b i₀ = 1 := div_self hb
  have hbc : mulHeight (fun i ↦ b i / b i₀) = mulHeight b := by
    have hsmul : (fun i ↦ b i / b i₀) = (b i₀)⁻¹ • b := by
      funext i
      simp [div_eq_inv_mul, mul_comm]
    rw [hsmul, mulHeight_smul_eq_mulHeight b (inv_ne_zero hb)]
  have hx : ∀ a : {i : ι // i ∈ univ.erase i₀},
      (![b a.val / b i₀, 1] : Fin 2 → K) ≠ 0 := by
    intro a hc0
    have h1 := congrFun hc0 1
    simp at h1
  have htab := mulHeight_fun_prod_eq (x := fun a : {i : ι // i ∈ univ.erase i₀} ↦
    (![b a.val / b i₀, 1] : Fin 2 → K)) hx
  have hcomp : (fun i ↦ b i / b i₀)
      = (fun I : {i : ι // i ∈ univ.erase i₀} → Fin 2 ↦
          ∏ a, (![b a.val / b i₀, 1] : Fin 2 → K) (I a)) ∘
        (fun i ↦ fun a : {i : ι // i ∈ univ.erase i₀} ↦ if a.val = i then 0 else 1) := by
    funext i
    simp only [Function.comp_apply]
    by_cases hi : i = i₀
    · rw [hi, hci₀]
      refine (Finset.prod_eq_one fun a _ ↦ ?_).symm
      have hane : a.val ≠ i₀ := (Finset.mem_erase.mp a.prop).1
      simp [hane]
    · have hmem : i ∈ univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      rw [Finset.prod_eq_single_of_mem (⟨i, hmem⟩ : {i : ι // i ∈ univ.erase i₀})
        (Finset.mem_univ _) (fun a _ ha ↦ ?_)]
      · simp
      · have hav : a.val ≠ i := fun hc2 ↦ ha (Subtype.ext hc2)
        simp [hav]
  rw [← hbc, hcomp]
  refine le_trans (mulHeight_comp_le _ _) ?_
  rw [htab, ← Finset.prod_coe_sort (univ.erase i₀) (fun i ↦ mulHeight₁ (b i / b i₀))]
  exact le_of_eq (Finset.prod_congr rfl fun a _ ↦ (mulHeight₁_eq_mulHeight _).symm)

/-- **The logarithmic form**: some ratio to a nonvanishing coordinate carries at least the
fraction `1 / (card ι - 1)` of the height of the tuple. -/
theorem exists_logHeight_le_mul_logHeight₁_div (b : ι → K) (i₀ : ι) (hb : b i₀ ≠ 0)
    (hne : (univ.erase i₀).Nonempty) :
    ∃ i₁, i₁ ≠ i₀ ∧
      logHeight b ≤ (#(univ.erase i₀) : ℝ) * logHeight₁ (b i₁ / b i₀) := by
  classical
  obtain ⟨i₁, hi₁, hmax⟩ :=
    Finset.exists_max_image (univ.erase i₀) (fun i ↦ logHeight₁ (b i / b i₀)) hne
  refine ⟨i₁, (Finset.mem_erase.mp hi₁).1, ?_⟩
  have h1 : logHeight b ≤ ∑ i ∈ univ.erase i₀, logHeight₁ (b i / b i₀) := by
    simp only [logHeight_eq_log_mulHeight, logHeight₁_eq_log_mulHeight₁]
    rw [← Real.log_prod (fun i (_ : i ∈ univ.erase i₀) ↦ (mulHeight₁_pos (b i / b i₀)).ne')]
    exact Real.log_le_log (mulHeight_pos b) (mulHeight_le_prod_mulHeight₁_div b i₀ hb)
  refine h1.trans ?_
  have h2 := Finset.sum_le_card_nsmul (univ.erase i₀) (fun i ↦ logHeight₁ (b i / b i₀))
    (logHeight₁ (b i₁ / b i₀)) hmax
  rwa [nsmul_eq_mul] at h2

end Height


namespace MvPolynomial

/-! ### The height of a polynomial whose coefficients are coefficients of another -/

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

theorem mulHeight_le_of_coeff_subfamily {σ τ : Type*} {P : MvPolynomial σ K}
    {Q : MvPolynomial τ K} (h : ∀ ν ∈ P.support, ∃ μ ∈ Q.support, P.coeff ν = Q.coeff μ) :
    P.mulHeight ≤ Q.mulHeight := by
  classical
  choose f hf hval using h
  rw [MvPolynomial.mulHeight, MvPolynomial.mulHeight,
    Finsupp.mulHeight_eq_mulHeight_subtype P.coeff (le_of_eq rfl),
    Finsupp.mulHeight_eq_mulHeight_subtype Q.coeff (le_of_eq rfl)]
  have key := Height.mulHeight_comp_le
      (fun ν : {ν // ν ∈ P.coeff.support} ↦ (⟨f ν.val ν.prop, hf ν.val ν.prop⟩ :
        {μ // μ ∈ Q.coeff.support}))
      (fun μ : {μ // μ ∈ Q.coeff.support} ↦ Q.coeff μ.val)
  refine le_trans (le_of_eq ?_) key
  -- Give the equality of functions its expected subtype before
  -- projecting the support membership proof from the index.
  refine congrArg Height.mulHeight ?_
  funext ν
  exact hval ν.val ν.prop

theorem logHeight_le_of_coeff_subfamily {σ τ : Type*} {P : MvPolynomial σ K}
    {Q : MvPolynomial τ K} (h : ∀ ν ∈ P.support, ∃ μ ∈ Q.support, P.coeff ν = Q.coeff μ) :
    P.logHeight ≤ Q.logHeight :=
  Real.log_le_log (Finsupp.mulHeight_pos _) (mulHeight_le_of_coeff_subfamily h)


/-! ### The generalized Roth lemma -/

section Main

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- **Layer 5.3. The generalized Roth lemma** (Bombieri–Gubler, Lemma 7.5.19): a nonzero
multihomogeneous polynomial of multidegree at most `d`, with degrees dropping by a factor `σ` at
every step and linear forms whose heights are large against the height of the polynomial, has
index at most `2 (m + 1) σ ^ ((1 / 2) ^ m)` along those forms. -/
theorem formIndex_le_of_degree_ratio {n m : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    {d : Fin (m + 1) → ℕ} (hd1 : ∀ h, 1 ≤ d h)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (hratio : ∀ h : Fin m, (d h.succ : ℝ) ≤ σ * d h.castSucc)
    {r : Fin (m + 1) → ℕ} {P : MvPolynomial (Fin (m + 1) × ι) K} (hP0 : P ≠ 0)
    (hP : IsMultiHomogeneous r P) (hrd : ∀ h, r h ≤ d h)
    {M : Fin (m + 1) → ι → K} (hM : ∀ h, M h ≠ 0)
    (hheight : ∀ h, (n : ℝ) * σ⁻¹ * (P.logHeight + 4 * (m + 1) * d 0 * totalWeight K)
      ≤ d h * Height.logHeight (M h)) :
    formIndex (fun h ↦ (d h : ℝ)) M P
      ≤ ENNReal.ofReal (2 * ((m : ℝ) + 1) * σ ^ ((1 / 2 : ℝ) ^ m)) := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_forall_apply_ne_zero hM
  obtain ⟨N, hNeq, hN1, hNH⟩ : ∃ N : Fin (m + 1) → ι → K,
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
  obtain ⟨T, hTmem⟩ : ∃ T : Finset (Fin (m + 1) × ι),
      ∀ t : Fin (m + 1) × ι, t ∈ T ↔ (t.2 ≠ i₀ t.1 ∧ t.2 ≠ i₁ t.1) :=
    ⟨univ.filter (fun t ↦ t.2 ≠ i₀ t.1 ∧ t.2 ≠ i₁ t.1), fun t ↦ by simp⟩
  obtain ⟨k, Q, hkzero, hQ0, hQcoeff, hQsupp, ⟨r', hr', hQhom⟩, hidx⟩ :=
    exists_elimination (d := fun h ↦ (d h : ℝ)) (fun _ ↦ Nat.cast_nonneg _) (i₀ := i₀) T
      (fun t htT ↦ ((hTmem t).mp htT).1) N hN0 r P hP0 hP
  have hM1 : ∀ h, zeroOut T N h (i₀ h) = 1 := fun h ↦ by
    rw [zeroOut_apply_of_notMem N (fun hc ↦ ((hTmem _).mp hc).1 rfl), hN1 h]
  have hMi₁ : ∀ h, zeroOut T N h (i₁ h) = N h (i₁ h) := fun h ↦
    zeroOut_apply_of_notMem N (fun hc ↦ ((hTmem _).mp hc).2 rfl)
  have hMdrop : ∀ h i, i ≠ i₀ h → i ≠ i₁ h → zeroOut T N h i = 0 := fun h i h0 h1 ↦
    zeroOut_apply_of_mem N ((hTmem _).mpr ⟨h0, h1⟩)
  have hQdrop : ∀ (h : Fin (m + 1)) (i : ι), i ≠ i₀ h → i ≠ i₁ h →
      ∀ ν ∈ Q.support, ν (h, i) = 0 :=
    fun h i h0 h1 ν hν ↦ hQsupp (h, i) ((hTmem _).mpr ⟨h0, h1⟩) ν hν
  have heq := formIndex_eq_index_deHom i₀ i₁ (d := fun h ↦ (d h : ℝ))
    (fun _ ↦ Nat.cast_nonneg _) hi₁ne hM1 hMdrop hQhom hQdrop
  obtain ⟨hcorr, hsurj⟩ := deHom_coeff_correspondence i₀ i₁ hi₁ne hQhom hQdrop
  have hQ'0 : deHom i₀ i₁ Q ≠ 0 := by
    obtain ⟨ν₀, hν₀⟩ : Q.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun hc ↦ hQ0 (support_eq_empty.mp hc)
    intro hc
    refine (mem_support_iff.mp hν₀) ?_
    rw [← hcorr ν₀ hν₀, hc]
    simp
  have hQ'deg : ∀ h, (deHom i₀ i₁ Q).degreeOf h ≤ d h := by
    intro h
    rw [degreeOf_le_iff]
    intro l hl
    obtain ⟨ν, hν, rfl⟩ := hsurj l (mem_support_iff.mp hl)
    rw [blockProj_apply]
    calc ν (h, i₀ h) ≤ ∑ i, ν (h, i) :=
          Finset.single_le_sum (f := fun i ↦ ν (h, i)) (fun _ _ ↦ Nat.zero_le _) (mem_univ _)
      _ = r' h := hQhom (mem_support_iff.mp hν) h
      _ ≤ r h := hr' h
      _ ≤ d h := hrd h
  have hlh : (deHom i₀ i₁ Q).logHeight ≤ P.logHeight := by
    refine logHeight_le_of_coeff_subfamily fun l hl ↦ ?_
    obtain ⟨ν, hν, rfl⟩ := hsurj l (mem_support_iff.mp hl)
    refine ⟨ν + k, ?_, ?_⟩
    · rw [mem_support_iff, ← hQcoeff ν (mem_support_iff.mp hν)]
      exact mem_support_iff.mp hν
    · rw [hcorr ν hν, hQcoeff ν (mem_support_iff.mp hν)]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hrothheight : ∀ h, (deHom i₀ i₁ Q).logHeight + 4 * (m + 1) * d 0 * totalWeight K
      ≤ σ * (d h * Height.logHeight₁ (-(zeroOut T N h (i₁ h)))) := by
    intro h
    rw [hMi₁ h, Height.logHeight₁_neg]
    have hstep : (n : ℝ) * σ⁻¹ * (P.logHeight + 4 * (m + 1) * d 0 * totalWeight K)
        ≤ (d h : ℝ) * ((n : ℝ) * Height.logHeight₁ (N h (i₁ h))) := by
      refine le_trans (hheight h) ?_
      rw [← hNH h]
      exact mul_le_mul_of_nonneg_left (hi₁le h) (Nat.cast_nonneg _)
    have hA : P.logHeight + 4 * (m + 1) * d 0 * totalWeight K
        ≤ σ * ((d h : ℝ) * Height.logHeight₁ (N h (i₁ h))) := by
      have hfac : (0 : ℝ) < σ / (n : ℝ) := div_pos hσ0 hnpos
      have h3 := mul_le_mul_of_nonneg_left hstep hfac.le
      calc P.logHeight + 4 * (m + 1) * d 0 * totalWeight K
          = (σ / (n : ℝ)) * ((n : ℝ) * σ⁻¹ *
              (P.logHeight + 4 * (m + 1) * d 0 * totalWeight K)) := by
            field_simp
        _ ≤ (σ / (n : ℝ)) * ((d h : ℝ) * ((n : ℝ) * Height.logHeight₁ (N h (i₁ h)))) := h3
        _ = σ * ((d h : ℝ) * Height.logHeight₁ (N h (i₁ h))) := by
            field_simp
    linarith
  have hroth := index_le_of_degree_ratio hd1 hσ0 hσ1 hratio hQ'0 hQ'deg
    (fun h ↦ -(zeroOut T N h (i₁ h))) hrothheight
  rw [← hNeq]
  exact le_trans hidx (le_trans (le_of_eq heq) hroth)

end Main

/-! ### Acceptance criteria -/

section Acceptance

/-- **Bombieri–Gubler 7.5.18**: for `n = 1` and the forms `M h = X (h, 1) - α h * X (h, 0)` the
index along the forms is the index of Layer 2.3 at the point `α` of the dehomogenization. -/
example {K : Type*} [Field K] {m : ℕ} (α : Fin (m + 1) → K) {d : Fin (m + 1) → ℝ}
    (hd : ∀ h, 0 ≤ d h) {r : Fin (m + 1) → ℕ} {Q : MvPolynomial (Fin (m + 1) × Fin 2) K}
    (hQ : IsMultiHomogeneous r Q) :
    formIndex d (fun h ↦ ![-(α h), 1]) Q
      = index d α (deHom (fun _ ↦ 1) (fun _ ↦ 0) Q) := by
  have hvac : ∀ i : Fin 2, i ≠ 1 → i ≠ 0 → False := by decide
  have key := formIndex_eq_index_deHom (M := fun h ↦ ![-(α h), (1 : K)])
    (fun _ : Fin (m + 1) ↦ (1 : Fin 2)) (fun _ ↦ (0 : Fin 2)) hd (fun _ ↦ by decide)
    (fun _ ↦ by simp) (fun _ i h0 h1 ↦ (hvac i h0 h1).elim) hQ
    (fun _ i h0 h1 ↦ (hvac i h0 h1).elim)
  have hα : (fun h ↦ -((![-(α h), (1 : K)] : Fin 2 → K) 0)) = α := by
    funext h
    simp
  rw [hα] at key
  exact key

/-- **The index of a power of one form is its weight.** This is the test that the definition
measures divisibility by the forms and nothing else. -/
example {K : Type*} [Field K] {κ ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) {i₀ : κ → ι} {M : κ → ι → K}
    (hM : ∀ h, M h (i₀ h) ≠ 0) (h₀ : κ) (j : ℕ) :
    formIndex d M (blockForm M h₀ ^ j) = ENNReal.ofReal (j / d h₀) := by
  rw [formIndex_eq_weightedOrder hd hM, map_pow, substFormInv_blockForm hM,
    X_pow_eq_monomial, weightedOrder_monomial one_ne_zero, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  simp only [formWeight, ite_true]
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    div_eq_mul_inv]

end Acceptance

end MvPolynomial

end
end
end Upstream119

-- Upstream file DiophantineApproximation/MonomialDeviation.lean
section Upstream120
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# How many monomials have a small exponent in one variable

Step I of the Subspace Theorem's proof counts the monomials that the auxiliary polynomial is
required to omit. Over `m` blocks of `n + 1` variables, a monomial of multidegree `d` is a tuple
`J = (j_1, …, j_m)` with `|j_h| = d h`, and the condition imposed is that the exponent of one
fixed variable be small in the weighted sense,

`(J_i / d) = ∑ h, j h i / d h ≤ m / (n + 1) − m η`.

Since the mean of `j h i / d h` is `1 / (n + 1)`, this is a large-deviation event, and the count
is smaller than the total by a factor `exp (−(n+1)(n+2) η² m / 4)`. That is the content of this
file, and it is what makes Siegel's lemma applicable in Layer 5.2.

## Main results

* `Nat.sum_range_choose_mul_choose`: the convolution `∑ a, C(a, k) C(M − a, r) = C(M + 1, k+r+1)`.
* `Finset.sum_choose_apply_finsuppAntidiag`: **the moments** — the sum of `C(j i₀, k)` over the
  monomials of degree `N` in `n + 1` variables is `C(N + n, n + k)`. The cases `k = 0, 1, 2` are
  the cardinality and the first two moments of the exponent of one variable.
* `Finset.sum_exp_le`: **the exponential moment** — `E[exp (−λ j i₀ / N)]` is at most
  `exp (−λ/(n+1) + λ²/((n+1)(n+2)) + λ²/(2 N (n+1)))`.
* `Finset.card_le_of_subset_deviation`: the Chernoff bound over the `m` blocks.
* `Finset.card_le_of_subset_eta`: the same at the book's choice `λ = η (n+1)(n+2)/2`.
* `Finset.sum_exp_le_variance`, `Finset.card_le_of_subset_chernoffRate`: **the variance form** —
  the exponential moment charged with the variance `n / ((n+1)² (n+2))` of `j i₀ / N` instead of
  its raw second moment `2 / ((n+1)(n+2))`, at a Bennett factor `1 + 4λ/(9(n+1))`.
* `Finset.card_le_of_subset_layerRate`: the better of the two at the rate `Finset.layerRate n η`,
  which is the form Layer 5.2 consumes; `Finset.layerRate_one_ge`: `layerRate 1 η ≥ 6η² - 16η³`,
  four times the book's `3η²/2` for small `η`.

## Implementation notes

⚠ **The book's volume computation is not needed, and neither is its "sufficiently large `d`".**
Bombieri–Gubler estimate the number of lattice points by the volume of a region and then majorize
the characteristic function by an exponential. The exponential moment is exact on the lattice:
the uniform distribution on the monomials of degree `N` in `n + 1` variables has
`E[j i₀] = N/(n+1)` and `E[C(j i₀, 2)] = N(N−1)/((n+1)(n+2))` on the nose — two binomial
identities — and `exp(−t) ≤ 1 − t + t²/2` for `t ≥ 0` turns them into the bound above. The only
trace of the passage to the continuum is the term `λ²/(2 N (n+1))`, which is explicit and is
what the caller makes small by taking `d` large.

⚠ **The restriction `0 < λ ≤ n + 4` of the book's proof disappears**, because the quadratic
majorant of `exp (−t)` is valid for every `t ≥ 0`; the book needs it to truncate a MacLaurin
series.

⚠ **`n ≥ 1` is needed, and it is not a convenience.** The moment identity is proved by splitting
off the variable `i₀` and convolving with the count in the remaining `n` variables; that count is
`C(b + n − 1, n − 1)`, which is the wrong thing when `n = 0`. For the Subspace Theorem `n ≥ 1`
always, since `n = 0` makes the ambient projective space a point.

⚠ **The statement is about an arbitrary subset, not a filter**, so that no `DecidablePred`
instance is needed for the real inequality that cuts it out; the caller passes the `Finset` it
has together with the two facts about it.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Lemma 7.5.15, (7.23)–(7.25).

[Ste26] R. Stephan, *Line counts and a census for the exceptions to `‖(3/2)^n‖ ≥ (3/4)^n`, with an
application to Waring's problem*, preprint (2026), doi:10.13140/RG.2.2.15019.20008,
§7.3, item (g) and (12): the variance form of the Chernoff bound and its rate `Λ = layerRate 1`.

This is part of Layer 5.2 of the `DiophantineApproximation` roadmap.
-/

section

open Finset Real

namespace Nat

/-- **The convolution of two binomial coefficients in the upper index.** -/
theorem sum_range_choose_mul_choose (k : ℕ) : ∀ r M : ℕ,
    ∑ a ∈ Finset.range (M + 1), a.choose k * (M - a).choose r = (M + 1).choose (k + r + 1) := by
  intro r
  induction r with
  | zero =>
      intro M
      simp only [Nat.choose_zero_right, mul_one, Nat.add_zero]
      rw [← Nat.sum_Icc_choose M k]
      refine (Finset.sum_subset ?_ ?_).symm
      · intro a ha
        simp only [Finset.mem_Icc] at ha
        exact Finset.mem_range.mpr (by omega)
      · intro a ha ha'
        simp only [Finset.mem_range] at ha
        simp only [Finset.mem_Icc] at ha'
        exact Nat.choose_eq_zero_of_lt (by omega)
  | succ r ih =>
      intro M
      induction M with
      | zero => simp [Nat.choose_eq_zero_of_lt]
      | succ M ihM =>
          rw [Finset.sum_range_succ]
          have h0 : (M + 1 - (M + 1)).choose (r + 1) = 0 := by
            rw [Nat.sub_self]; exact Nat.choose_eq_zero_of_lt (by omega)
          rw [h0, mul_zero, Nat.add_zero]
          have key : ∀ a ∈ Finset.range (M + 1),
              a.choose k * (M + 1 - a).choose (r + 1)
                = a.choose k * (M - a).choose r + a.choose k * (M - a).choose (r + 1) := by
            intro a ha
            simp only [Finset.mem_range] at ha
            have : M + 1 - a = (M - a) + 1 := by omega
            rw [this, Nat.choose_succ_succ, Nat.mul_add]
          rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, ih M, ihM,
            show k + (r + 1) + 1 = (k + r + 1) + 1 by ring,
            Nat.choose_succ_succ (M + 1) (k + r + 1)]

end Nat

namespace Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem card_fiber_finsuppAntidiag (i₀ : ι) {N a : ℕ} (ha : a ≤ N) :
    #{f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N | f i₀ = a}
      = #(Finset.finsuppAntidiag (Finset.univ.erase i₀) (N - a)) := by
  have hmem : ∀ f : ι →₀ ℕ, f ∈ {f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N | f i₀ = a}
      ↔ (∑ x, f x = N ∧ f i₀ = a) := by
    intro f
    simp [Finset.mem_finsuppAntidiag]
  have hmem' : ∀ g : ι →₀ ℕ, g ∈ Finset.finsuppAntidiag (Finset.univ.erase i₀) (N - a)
      ↔ (∑ x ∈ Finset.univ.erase i₀, g x = N - a ∧ g.support ⊆ Finset.univ.erase i₀) := by
    intro g; simp [Finset.mem_finsuppAntidiag]
  refine Finset.card_nbij' (fun f ↦ Finsupp.erase i₀ f) (fun g ↦ Finsupp.update g i₀ a)
    (fun f hf ↦ ?_) (fun g hg ↦ ?_) (fun f hf ↦ ?_) (fun g hg ↦ ?_)
  · rw [Finset.mem_coe, hmem] at hf
    rw [Finset.mem_coe, hmem']
    refine ⟨?_, fun x hx ↦ ?_⟩
    · have : ∑ x ∈ Finset.univ.erase i₀, (Finsupp.erase i₀ f) x
          = ∑ x ∈ Finset.univ.erase i₀, f x :=
        Finset.sum_congr rfl fun x hx ↦ Finsupp.erase_ne (Finset.ne_of_mem_erase hx)
      rw [this]
      have := Finset.add_sum_erase Finset.univ (f ·) (Finset.mem_univ i₀)
      omega
    · rw [Finsupp.support_erase] at hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
  · rw [Finset.mem_coe, hmem'] at hg
    rw [Finset.mem_coe, hmem]
    refine ⟨?_, by simp⟩
    change ∑ x, (Finsupp.update g i₀ a) x = N
    have h1 := Finset.add_sum_erase Finset.univ (fun x ↦ (Finsupp.update g i₀ a) x)
      (Finset.mem_univ i₀)
    have h2 : ∑ x ∈ Finset.univ.erase i₀, (Finsupp.update g i₀ a) x
        = ∑ x ∈ Finset.univ.erase i₀, g x :=
      Finset.sum_congr rfl fun x hx ↦ by
        simp [Finsupp.coe_update, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    rw [show ((Finsupp.update g i₀ a) i₀) = a from by simp] at h1
    rw [h2, hg.1] at h1
    omega
  · rw [Finset.mem_coe, hmem] at hf
    ext x
    by_cases hx : x = i₀
    · subst hx; simp [hf.2]
    · simp [hx]
  · rw [Finset.mem_coe, hmem'] at hg
    ext x
    by_cases hx : x = i₀
    · subst hx
      have : g x = 0 := Finsupp.notMem_support_iff.mp
        (fun h ↦ (Finset.mem_erase.mp (hg.2 h)).1 rfl)
      simp [this]
    · simp [hx]

theorem sum_choose_apply_finsuppAntidiag {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    (N k : ℕ) :
    ∑ f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N, (f i₀).choose k
      = (N + n).choose (n + k) := by
  have herase : #(Finset.univ.erase i₀ : Finset ι) = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, hcard]
    omega
  have hmaps : ∀ f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N,
      f i₀ ∈ Finset.range (N + 1) := by
    intro f hf
    rw [Finset.mem_finsuppAntidiag] at hf
    have : f i₀ ≤ ∑ x, f x := Finset.single_le_sum (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
    have h1 : ∑ x, f x = N := hf.1
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hstep : ∀ a ∈ Finset.range (N + 1),
      (∑ f ∈ {f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N | f i₀ = a},
        (f i₀).choose k) = a.choose k * (N + n - 1 - a).choose (n - 1) := by
    intro a ha
    rw [Finset.mem_range] at ha
    rw [Finset.sum_congr rfl (fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]),
      Finset.sum_const, smul_eq_mul, card_fiber_finsuppAntidiag i₀ (by omega), mul_comm]
    congr 1
    rw [Finset.card_finsuppAntidiag_nat_eq_choose, herase]
    have h1 : n + (N - a) - 1 = N + n - 1 - a := by omega
    rw [h1, ← Nat.choose_symm (show N - a ≤ N + n - 1 - a by omega)]
    congr 1
    omega
  rw [Finset.sum_congr rfl hstep]
  have hext : ∑ a ∈ Finset.range (N + 1), a.choose k * (N + n - 1 - a).choose (n - 1)
      = ∑ a ∈ Finset.range (N + n - 1 + 1), a.choose k * (N + n - 1 - a).choose (n - 1) := by
    have hsub : Finset.range (N + 1) ⊆ Finset.range (N + n - 1 + 1) := by
      intro x hx
      rw [Finset.mem_range] at hx ⊢
      omega
    refine Finset.sum_subset hsub (fun a ha ha' ↦ ?_)
    rw [Finset.mem_range] at ha ha'
    have : (N + n - 1 - a).choose (n - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [this, Nat.mul_zero]
  rw [hext, Nat.sum_range_choose_mul_choose k (n - 1) (N + n - 1)]
  congr 1 <;> omega


theorem exp_neg_le_quadratic {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have h1 : 1 + t + t ^ 2 / 2 ≤ Real.exp t := Real.quadratic_le_exp_of_nonneg ht
  have h2 : (0 : ℝ) < 1 + t + t ^ 2 / 2 := by positivity
  have h3 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-t), Real.exp_pos t, sq_nonneg t, sq_nonneg (t ^ 2)]

theorem sq_eq_two_mul_choose_add (k : ℕ) : k ^ 2 = 2 * k.choose 2 + k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]
      ring_nf
      ring_nf at ih
      omega

variable {n : ℕ}

theorem sum_exp_le (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∑ f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N,
        Real.exp (-(lam * (f i₀ : ℝ) / N))
      ≤ #(Finset.finsuppAntidiag (Finset.univ : Finset ι) N) *
        Real.exp (-(lam / (n + 1)) + lam ^ 2 / ((n + 1) * (n + 2))
          + lam ^ 2 / (2 * N * (n + 1))) := by
  set A := Finset.finsuppAntidiag (Finset.univ : Finset ι) N with hA
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  -- the three moments
  have hC : (#A : ℕ) = (N + n).choose n := by
    simpa using sum_choose_apply_finsuppAntidiag hn hcard i₀ N 0
  have h1 : ∑ f ∈ A, (f i₀) = (N + n).choose (n + 1) := by
    simpa using sum_choose_apply_finsuppAntidiag hn hcard i₀ N 1
  have h2 : ∑ f ∈ A, (f i₀).choose 2 = (N + n).choose (n + 2) :=
    sum_choose_apply_finsuppAntidiag hn hcard i₀ N 2
  -- the two binomial relations, in ℝ
  have e1 : ((N + n).choose (n + 1) : ℝ) * ((n : ℝ) + 1)
      = ((N + n).choose n : ℝ) * N := by
    have := Nat.choose_succ_right_eq (N + n) n
    have h : N + n - n = N := by omega
    rw [h] at this
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) this
  have e2 : ((N + n).choose (n + 2) : ℝ) * ((n : ℝ) + 2)
      = ((N + n).choose (n + 1) : ℝ) * ((N : ℝ) - 1) := by
    have := Nat.choose_succ_right_eq (N + n) (n + 1)
    have h : N + n - (n + 1) = N - 1 := by omega
    rw [h] at this
    have hc : (((N - 1 : ℕ)) : ℝ) = (N : ℝ) - 1 := by
      have : (1 : ℕ) ≤ N := hN
      push_cast [Nat.cast_sub this]
      ring
    calc ((N + n).choose (n + 2) : ℝ) * ((n : ℝ) + 2)
        = (((N + n).choose (n + 1 + 1) * (n + 1 + 1) : ℕ) : ℝ) := by push_cast; ring
      _ = (((N + n).choose (n + 1) * (N - 1) : ℕ) : ℝ) := by rw [this]
      _ = ((N + n).choose (n + 1) : ℝ) * ((N : ℝ) - 1) := by push_cast [hc]; ring
  set C : ℝ := ((N + n).choose n : ℝ) with hCdef
  set S1 : ℝ := ((N + n).choose (n + 1) : ℝ) with hS1def
  set S2 : ℝ := ((N + n).choose (n + 2) : ℝ) with hS2def
  have hC0 : (0 : ℝ) ≤ C := by positivity
  have hcardC : (#A : ℝ) = C := by rw [hCdef, hC]
  -- the sum of the quadratic majorants
  have hsum : ∑ f ∈ A, (1 - lam * (f i₀ : ℝ) / N + (lam * (f i₀ : ℝ) / N) ^ 2 / 2)
      = C - lam / N * S1 + lam ^ 2 / (2 * N ^ 2) * (2 * S2 + S1) := by
    have hs1 : ∑ f ∈ A, ((f i₀ : ℕ) : ℝ) = S1 := by
      rw [← Nat.cast_sum, h1]
    have hs2 : ∑ f ∈ A, (((f i₀ : ℕ) : ℝ)) ^ 2 = 2 * S2 + S1 := by
      have : ∑ f ∈ A, (f i₀) ^ 2 = 2 * ((N + n).choose (n + 2)) + (N + n).choose (n + 1) := by
        rw [Finset.sum_congr rfl fun f _ ↦ sq_eq_two_mul_choose_add (f i₀),
          Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
      calc ∑ f ∈ A, (((f i₀ : ℕ) : ℝ)) ^ 2 = ((∑ f ∈ A, (f i₀) ^ 2 : ℕ) : ℝ) := by push_cast; ring
        _ = 2 * S2 + S1 := by rw [this]; push_cast; ring
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      hcardC]
    rw [show ∑ f ∈ A, lam * (f i₀ : ℝ) / N = lam / N * ∑ f ∈ A, ((f i₀ : ℕ) : ℝ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ ↦ by ring, hs1]
    have hq : ∑ f ∈ A, (lam * (f i₀ : ℝ) / N) ^ 2 / 2
        = lam ^ 2 / (2 * N ^ 2) * ∑ f ∈ A, (((f i₀ : ℕ) : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      field_simp
    rw [hq, hs2]
  -- the algebra
  have hS1eq : S1 = C * N / ((n : ℝ) + 1) := by
    rw [eq_div_iff (ne_of_gt hn1)]; exact e1
  have h3 : S2 * (((n : ℝ) + 1) * ((n : ℝ) + 2)) = C * N * ((N : ℝ) - 1) := by
    rw [hS1eq] at e2
    field_simp at e2 ⊢
    linarith
  have key : C - lam / N * S1 + lam ^ 2 / (2 * N ^ 2) * (2 * S2 + S1)
      ≤ C * (1 + (-(lam / ((n : ℝ) + 1)) + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
        + lam ^ 2 / (2 * N * ((n : ℝ) + 1)))) := by
    rw [← sub_nonneg, hS1eq]
    have expand : C * (1 + (-(lam / ((n : ℝ) + 1)) + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
          + lam ^ 2 / (2 * N * ((n : ℝ) + 1))))
        - (C - lam / N * (C * N / ((n : ℝ) + 1))
          + lam ^ 2 / (2 * N ^ 2) * (2 * S2 + C * N / ((n : ℝ) + 1)))
        = lam ^ 2 * (C * N ^ 2 - S2 * (((n : ℝ) + 1) * ((n : ℝ) + 2)))
            / (N ^ 2 * (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
      field_simp
      ring
    rw [expand, h3]
    have : C * (N : ℝ) ^ 2 - C * N * ((N : ℝ) - 1) = C * N := by ring
    rw [this]
    positivity
  calc ∑ f ∈ A, Real.exp (-(lam * (f i₀ : ℝ) / N))
      ≤ ∑ f ∈ A, (1 - lam * (f i₀ : ℝ) / N + (lam * (f i₀ : ℝ) / N) ^ 2 / 2) :=
        Finset.sum_le_sum fun f _ ↦ exp_neg_le_quadratic (by positivity)
    _ = C - lam / N * S1 + lam ^ 2 / (2 * N ^ 2) * (2 * S2 + S1) := hsum
    _ ≤ C * (1 + (-(lam / ((n : ℝ) + 1)) + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
          + lam ^ 2 / (2 * N * ((n : ℝ) + 1)))) := key
    _ ≤ C * Real.exp (-(lam / ((n : ℝ) + 1)) + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
          + lam ^ 2 / (2 * N * ((n : ℝ) + 1))) := by
        gcongr
        linarith [Real.add_one_le_exp (-(lam / ((n : ℝ) + 1))
          + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) + lam ^ 2 / (2 * N * ((n : ℝ) + 1)))]
    _ = _ := by rw [hcardC]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The Chernoff bound over the blocks, from any bound on one block.** If the exponential moment
of each block is at most `#A · exp (a + b / d h)`, then the monomials whose weighted exponent of
`i₀` is at most `θ` number at most `#P · exp (λ θ + |κ| a + b ∑ h, 1 / d h)`. -/
theorem card_le_of_subset_of_sum_exp_le (i₀ : ι) (d : κ → ℕ) {θ lam a b : ℝ} (hlam : 0 ≤ lam)
    (hblock : ∀ h, ∑ j ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h),
        Real.exp (-(lam * (j i₀ : ℝ) / d h))
      ≤ #(Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h))
        * Real.exp (a + b * ((d h : ℝ))⁻¹))
    (E : Finset (κ → ι →₀ ℕ))
    (hE : E ⊆ Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h))
    (hEθ : ∀ J ∈ E, ∑ h, (J h i₀ : ℝ) / d h ≤ θ) :
    (#E : ℝ)
      ≤ #(Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h)) *
        Real.exp (lam * θ + Fintype.card κ * a + b * ∑ h, ((d h : ℝ))⁻¹) := by
  set A : κ → Finset (ι →₀ ℕ) :=
    fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h) with hAdef
  set P := Fintype.piFinset A with hPdef
  set g : (κ → ι →₀ ℕ) → ℝ := fun J ↦ Real.exp (lam * (θ - ∑ h, (J h i₀ : ℝ) / d h)) with hgdef
  have hsplit : ∀ J : κ → ι →₀ ℕ,
      g J = Real.exp (lam * θ) * ∏ h, Real.exp (-(lam * (J h i₀ : ℝ) / d h)) := by
    intro J
    rw [← Real.exp_sum, ← Real.exp_add]
    change Real.exp (lam * (θ - ∑ h, (J h i₀ : ℝ) / d h)) = _
    congr 1
    have hneg : ∑ x, -(lam * (J x i₀ : ℝ) / d x) = -(lam * ∑ h, (J h i₀ : ℝ) / d h) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun h _ ↦ by ring
    rw [hneg]
    ring
  have step1 : (#E : ℝ) ≤ ∑ J ∈ P, g J := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hE
      (fun J _ _ ↦ (Real.exp_pos _).le))
    have hcast : (#E : ℝ) = ∑ _J ∈ E, (1 : ℝ) := by simp
    rw [hcast]
    exact Finset.sum_le_sum fun J hJ ↦ Real.one_le_exp (mul_nonneg hlam (by linarith [hEθ J hJ]))
  have step2 : ∑ J ∈ P, g J
      = Real.exp (lam * θ) * ∏ h, ∑ j ∈ A h, Real.exp (-(lam * (j i₀ : ℝ) / d h)) := by
    rw [Finset.prod_univ_sum A (fun h j ↦ Real.exp (-(lam * (j i₀ : ℝ) / d h))), Finset.mul_sum]
    exact Finset.sum_congr rfl fun J _ ↦ hsplit J
  have step3 : ∏ h, ∑ j ∈ A h, Real.exp (-(lam * (j i₀ : ℝ) / d h))
      ≤ ∏ h : κ, ((#(A h) : ℝ) * Real.exp (a + b * ((d h : ℝ))⁻¹)) :=
    Finset.prod_le_prod₀ (fun h _ ↦ Finset.sum_nonneg fun j _ ↦ (Real.exp_pos _).le)
      fun h _ ↦ hblock h
  have step4 : ∏ h : κ, ((#(A h) : ℝ) * Real.exp (a + b * ((d h : ℝ))⁻¹))
      = (#P : ℝ) * Real.exp (Fintype.card κ * a + b * ∑ h, ((d h : ℝ))⁻¹) := by
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, hPdef, Fintype.card_piFinset,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    rfl
  calc (#E : ℝ) ≤ ∑ J ∈ P, g J := step1
    _ = Real.exp (lam * θ) * ∏ h, ∑ j ∈ A h, Real.exp (-(lam * (j i₀ : ℝ) / d h)) := step2
    _ ≤ Real.exp (lam * θ) * ∏ h : κ, ((#(A h) : ℝ) * Real.exp (a + b * ((d h : ℝ))⁻¹)) :=
        mul_le_mul_of_nonneg_left step3 (Real.exp_pos _).le
    _ = (#P : ℝ) * Real.exp (lam * θ + Fintype.card κ * a + b * ∑ h, ((d h : ℝ))⁻¹) := by
        rw [step4, ← mul_assoc, mul_comm (Real.exp (lam * θ)) ((#P : ℝ)), mul_assoc,
          ← Real.exp_add, add_assoc]

theorem card_le_of_subset_deviation (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    (d : κ → ℕ) (hd : ∀ h, 1 ≤ d h) {θ lam : ℝ} (hlam : 0 ≤ lam)
    (E : Finset (κ → ι →₀ ℕ))
    (hE : E ⊆ Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h))
    (hEθ : ∀ J ∈ E, ∑ h, (J h i₀ : ℝ) / d h ≤ θ) :
    (#E : ℝ)
      ≤ #(Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h)) *
        Real.exp (lam * θ - Fintype.card κ * (lam / ((n : ℝ) + 1))
          + Fintype.card κ * (lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
          + lam ^ 2 / (2 * ((n : ℝ) + 1)) * ∑ h, ((d h : ℝ))⁻¹) := by
  refine (card_le_of_subset_of_sum_exp_le i₀ d hlam (a := -(lam / ((n : ℝ) + 1))
      + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) (b := lam ^ 2 / (2 * ((n : ℝ) + 1)))
    (fun h ↦ ?_) E hE hEθ).trans_eq ?_
  · refine (sum_exp_le hn hcard i₀ (hd h) hlam).trans_eq ?_
    congr 2
    field_simp
  · congr 2
    ring

theorem card_le_of_subset_eta (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    (d : κ → ℕ) (hd : ∀ h, 1 ≤ d h) {η : ℝ} (hη : 0 ≤ η)
    (E : Finset (κ → ι →₀ ℕ))
    (hE : E ⊆ Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h))
    (hEθ : ∀ J ∈ E, ∑ h, (J h i₀ : ℝ) / d h
      ≤ Fintype.card κ / ((n : ℝ) + 1) - Fintype.card κ * η) :
    (#E : ℝ)
      ≤ #(Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h)) *
        Real.exp (-(((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * Fintype.card κ / 4)
          + (η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ 2 / (2 * ((n : ℝ) + 1))
            * ∑ h, ((d h : ℝ))⁻¹) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hθ : (η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2)
        * (Fintype.card κ / ((n : ℝ) + 1) - Fintype.card κ * η)
      - Fintype.card κ * ((η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) / ((n : ℝ) + 1))
      + Fintype.card κ * ((η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ 2
          / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
      = -(((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * Fintype.card κ / 4) := by
    field_simp
    ring
  refine (card_le_of_subset_deviation hn hcard i₀ d hd
    (show (0:ℝ) ≤ η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 by positivity) E hE hEθ).trans_eq ?_
  rw [hθ]

/-! ### The variance form

`sum_exp_le` charges the raw second moment `2 / ((n + 1)(n + 2))` of `j i₀ / N`; the Chernoff
bound only needs its variance `n / ((n + 1)² (n + 2))`, which is four times smaller at `n = 1`.
Centring at the mean costs a Bennett factor: the centred exponent `u = -λ (j i₀ / N - 1/(n+1))`
is at most `λ / (n + 1)`, and `exp u ≤ 1 + u + (u²/2)(1 + 4c/9)` for `u ≤ c ≤ 1`. -/

/-- **The variance of the exponent of one variable**, `n / ((n + 1)² (n + 2))`: the limit, as the
degree grows, of the variance of `j i₀ / N` over the monomials of degree `N` in `n + 1`
variables. -/
noncomputable def monomialVariance (n : ℕ) : ℝ := n / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2))

/-- **The rate of the variance form of the Chernoff bound** at the parameter `λ`:
`λ η - (λ²/2) (1 + 4λ/(9(n+1))) V` with `V = monomialVariance n`. -/
noncomputable def chernoffRate (n : ℕ) (η lam : ℝ) : ℝ :=
  lam * η - lam ^ 2 / 2 * (1 + 4 * lam / (9 * ((n : ℝ) + 1))) * monomialVariance n

/-- The parameter `λ = min (n + 1) (η / V)` at which `layerRate` evaluates `chernoffRate`. -/
noncomputable def chernoffParam (n : ℕ) (η : ℝ) : ℝ := min ((n : ℝ) + 1) (η / monomialVariance n)

/-- **The rate of Layer 5.2's count**: the larger of the book's `(n + 1)(n + 2) η² / 4` and the
variance rate `chernoffRate n η (chernoffParam n η)`. For small `η` the second is about
`2 (n + 1) / n` times the first. At `n = 1` this is the `Λ` of [Ste26], (12) and item (g). -/
noncomputable def layerRate (n : ℕ) (η : ℝ) : ℝ :=
  max (((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 / 4) (chernoffRate n η (chernoffParam n η))

/-- The coefficient of `∑ h, 1 / d h` in the Chernoff bound at `layerRate`. -/
noncomputable def layerError (n : ℕ) (η : ℝ) : ℝ :=
  max ((η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ 2 / (2 * ((n : ℝ) + 1)))
    (chernoffParam n η ^ 2 / 2 * (1 + 4 * chernoffParam n η / (9 * ((n : ℝ) + 1)))
      * ((n : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2))))

theorem monomialVariance_nonneg (n : ℕ) : 0 ≤ monomialVariance n := by
  unfold monomialVariance
  positivity

theorem chernoffParam_nonneg {η : ℝ} (hη : 0 ≤ η) : 0 ≤ chernoffParam n η :=
  le_min (by positivity) (div_nonneg hη (monomialVariance_nonneg n))

theorem chernoffParam_le (η : ℝ) : chernoffParam n η ≤ n + 1 := min_le_left _ _

/-- The book's rate is at most `layerRate`. -/
theorem le_layerRate (n : ℕ) (η : ℝ) :
    ((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 / 4 ≤ layerRate n η :=
  le_max_left _ _

/-- The book's condition `4 x < (n + 1)(n + 2) η² k` implies `x < k · layerRate n η`. -/
theorem lt_mul_layerRate {x k η : ℝ} (h : 4 * x < ((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * k)
    (hk : 0 ≤ k) : x < k * layerRate n η := by
  have := mul_le_mul_of_nonneg_left (le_layerRate n η) hk
  linarith

/-- **`layerRate` at small `η`**: for `η (n + 1)(n + 2) ≤ n` it is at least
`η² (n + 1)² (n + 2) / (2n) · (1 - 4 η (n + 1)(n + 2) / (9n))`. -/
theorem layerRate_ge (hn : 1 ≤ n) {η : ℝ}
    (hη : η * (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ n) :
    η ^ 2 * (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) / (2 * n)
        * (1 - 4 * η * (((n : ℝ) + 1) * ((n : ℝ) + 2)) / (9 * n)) ≤ layerRate n η := by
  refine le_trans (le_of_eq ?_) (le_max_right _ _)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : chernoffParam n η = η / monomialVariance n := by
    refine min_eq_right ?_
    unfold monomialVariance
    rw [div_div_eq_mul_div, div_le_iff₀ hn0]
    nlinarith
  rw [chernoffRate, hp, monomialVariance]
  field_simp
  ring

/-- **`layerRate` at `n = 1`**: `6 η² - 16 η³ ≤ layerRate 1 η` for `η ≤ 1/6` ([Ste26], (12)). -/
theorem layerRate_one_ge {η : ℝ} (hη : η ≤ 1 / 6) :
    6 * η ^ 2 - 16 * η ^ 3 ≤ layerRate 1 η := by
  refine le_trans (le_of_eq ?_) (layerRate_ge le_rfl (by norm_num; linarith))
  norm_num
  ring

/-- **The Bennett-type quadratic majorant**: `exp u ≤ 1 + u + (u²/2)(1 + 4c/9)` for `u ≤ c ≤ 1`. -/
theorem exp_le_quadratic_of_le {c u : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hu : u ≤ c) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 * (1 + 4 * c / 9) := by
  rcases le_or_gt u 0 with h | h
  · have h' := exp_neg_le_quadratic (t := -u) (by linarith)
    rw [neg_neg] at h'
    nlinarith [mul_nonneg (sq_nonneg u) hc0]
  · have hb := Real.exp_bound' h.le (hu.trans hc1) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg u)]

/-- **The first two moments**, in the form the variance computation consumes:
`∑ j i₀ · (n + 1) = #A · N` and `∑ (j i₀)² · (n + 1)(n + 2) = #A · N (2N + n)`. -/
theorem sum_apply_finsuppAntidiag_moments (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    (i₀ : ι) {N : ℕ} (hN : 1 ≤ N) :
    (∑ f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N, (f i₀ : ℝ)) * ((n : ℝ) + 1)
        = #(Finset.finsuppAntidiag (Finset.univ : Finset ι) N) * N ∧
      (∑ f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N, (f i₀ : ℝ) ^ 2)
          * (((n : ℝ) + 1) * ((n : ℝ) + 2))
        = #(Finset.finsuppAntidiag (Finset.univ : Finset ι) N) * N * (2 * N + n) := by
  set A := Finset.finsuppAntidiag (Finset.univ : Finset ι) N with hA
  have hC : (#A : ℕ) = (N + n).choose n := by
    simpa using sum_choose_apply_finsuppAntidiag hn hcard i₀ N 0
  have h1 : ∑ f ∈ A, (f i₀) = (N + n).choose (n + 1) := by
    simpa using sum_choose_apply_finsuppAntidiag hn hcard i₀ N 1
  have h2 : ∑ f ∈ A, (f i₀).choose 2 = (N + n).choose (n + 2) :=
    sum_choose_apply_finsuppAntidiag hn hcard i₀ N 2
  have e1 : ((N + n).choose (n + 1) : ℝ) * ((n : ℝ) + 1)
      = ((N + n).choose n : ℝ) * N := by
    have := Nat.choose_succ_right_eq (N + n) n
    have h : N + n - n = N := by omega
    rw [h] at this
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) this
  have e2 : ((N + n).choose (n + 2) : ℝ) * ((n : ℝ) + 2)
      = ((N + n).choose (n + 1) : ℝ) * ((N : ℝ) - 1) := by
    have := Nat.choose_succ_right_eq (N + n) (n + 1)
    have h : N + n - (n + 1) = N - 1 := by omega
    rw [h] at this
    have hc : (((N - 1 : ℕ)) : ℝ) = (N : ℝ) - 1 := by
      have : (1 : ℕ) ≤ N := hN
      push_cast [Nat.cast_sub this]
      ring
    calc ((N + n).choose (n + 2) : ℝ) * ((n : ℝ) + 2)
        = (((N + n).choose (n + 1 + 1) * (n + 1 + 1) : ℕ) : ℝ) := by push_cast; ring
      _ = (((N + n).choose (n + 1) * (N - 1) : ℕ) : ℝ) := by rw [this]
      _ = ((N + n).choose (n + 1) : ℝ) * ((N : ℝ) - 1) := by push_cast [hc]; ring
  have hs1 : ∑ f ∈ A, (f i₀ : ℝ) = ((N + n).choose (n + 1) : ℝ) := by
    rw [← Nat.cast_sum, h1]
  have hs2 : ∑ f ∈ A, (f i₀ : ℝ) ^ 2
      = 2 * ((N + n).choose (n + 2) : ℝ) + ((N + n).choose (n + 1) : ℝ) := by
    have : ∑ f ∈ A, (f i₀) ^ 2 = 2 * ((N + n).choose (n + 2)) + (N + n).choose (n + 1) := by
      rw [Finset.sum_congr rfl fun f _ ↦ sq_eq_two_mul_choose_add (f i₀),
        Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
    exact_mod_cast this
  have hcardC : (#A : ℝ) = ((N + n).choose n : ℝ) := by rw [hC]
  rw [hs1, hs2, hcardC]
  refine ⟨e1, ?_⟩
  linear_combination (2 * ((n : ℝ) + 1)) * e2 + (2 * (N : ℝ) + n) * e1

/-- **The exponential moment, variance form**: for `0 ≤ λ ≤ n + 1`,
`∑ exp (-λ j i₀ / N) ≤ #A · exp (-λ/(n+1) + (λ²/2) K (V + n / (N (n+1)(n+2))))`, where
`K = 1 + 4λ/(9(n+1))` and `V = monomialVariance n` ([Ste26], item (g)). -/
theorem sum_exp_le_variance (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 ≤ lam) (hlam1 : lam ≤ n + 1) :
    ∑ f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N,
        Real.exp (-(lam * (f i₀ : ℝ) / N))
      ≤ #(Finset.finsuppAntidiag (Finset.univ : Finset ι) N) *
        Real.exp ((-(lam / ((n : ℝ) + 1)) + lam ^ 2 / 2 * (1 + 4 * lam / (9 * ((n : ℝ) + 1)))
            * monomialVariance n)
          + lam ^ 2 / 2 * (1 + 4 * lam / (9 * ((n : ℝ) + 1)))
            * ((n : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * ((N : ℝ))⁻¹) := by
  set A := Finset.finsuppAntidiag (Finset.univ : Finset ι) N with hA
  obtain ⟨m1, m2⟩ := sum_apply_finsuppAntidiag_moments hn hcard i₀ hN
  rw [← hA] at m1 m2
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  set K : ℝ := 1 + 4 * lam / (9 * ((n : ℝ) + 1)) with hK
  set c : ℝ := lam / ((n : ℝ) + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by rw [hc, div_le_one hn1]; exact hlam1
  have hKc : K = 1 + 4 * c / 9 := by rw [hK, hc]; field_simp
  set X : ℝ := lam ^ 2 / 2 * K * (monomialVariance n
    + (n : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) * ((N : ℝ))⁻¹) with hX
  -- each term, by the quadratic majorant of the centred exponent
  have hterm : ∀ f ∈ A, Real.exp (-(lam * (f i₀ : ℝ) / N))
      ≤ Real.exp (-c) * ((1 + c + c ^ 2 / 2 * K)
        + (-(lam / N) - lam * c * K / N) * (f i₀ : ℝ)
        + lam ^ 2 * K / (2 * (N : ℝ) ^ 2) * (f i₀ : ℝ) ^ 2) := by
    intro f _
    have hx : (0 : ℝ) ≤ lam * (f i₀ : ℝ) / N := by positivity
    have hu : -(lam * (f i₀ : ℝ) / N) + c ≤ c := by linarith
    have h := exp_le_quadratic_of_le hc0 hc1 hu
    rw [← hKc] at h
    calc Real.exp (-(lam * (f i₀ : ℝ) / N))
        = Real.exp (-c) * Real.exp (-(lam * (f i₀ : ℝ) / N) + c) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-c) * (1 + (-(lam * (f i₀ : ℝ) / N) + c)
          + (-(lam * (f i₀ : ℝ) / N) + c) ^ 2 / 2 * K) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = _ := by
          congr 1
          field_simp
          ring
  -- the sum of the majorants, by the two moments
  have hS1 : ∑ f ∈ A, (f i₀ : ℝ) = #A * N / ((n : ℝ) + 1) := by
    rw [eq_div_iff hn1.ne']; exact m1
  have hS2 : ∑ f ∈ A, (f i₀ : ℝ) ^ 2 = #A * N * (2 * N + n) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    rw [eq_div_iff (by positivity)]; exact m2
  have hsum : ∑ f ∈ A, ((1 + c + c ^ 2 / 2 * K)
        + (-(lam / N) - lam * c * K / N) * (f i₀ : ℝ)
        + lam ^ 2 * K / (2 * (N : ℝ) ^ 2) * (f i₀ : ℝ) ^ 2) = #A * (1 + X) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum, hS1, hS2, hX, hc, monomialVariance]
    field_simp
    ring
  calc ∑ f ∈ A, Real.exp (-(lam * (f i₀ : ℝ) / N))
      ≤ ∑ f ∈ A, Real.exp (-c) * ((1 + c + c ^ 2 / 2 * K)
        + (-(lam / N) - lam * c * K / N) * (f i₀ : ℝ)
        + lam ^ 2 * K / (2 * (N : ℝ) ^ 2) * (f i₀ : ℝ) ^ 2) := Finset.sum_le_sum hterm
    _ = Real.exp (-c) * (#A * (1 + X)) := by rw [← Finset.mul_sum, hsum]
    _ ≤ Real.exp (-c) * (#A * Real.exp X) := by
        gcongr
        linarith [Real.add_one_le_exp X]
    _ = _ := by
        rw [mul_left_comm, ← Real.exp_add, hX, hc]
        congr 2
        ring

/-- **The Chernoff bound over the blocks, variance form**, at the deviation `η` of
`card_le_of_subset_eta` and any `0 ≤ λ ≤ n + 1`. -/
theorem card_le_of_subset_chernoffRate (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    (d : κ → ℕ) (hd : ∀ h, 1 ≤ d h) {η lam : ℝ} (hlam : 0 ≤ lam) (hlam1 : lam ≤ n + 1)
    (E : Finset (κ → ι →₀ ℕ))
    (hE : E ⊆ Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h))
    (hEθ : ∀ J ∈ E, ∑ h, (J h i₀ : ℝ) / d h
      ≤ Fintype.card κ / ((n : ℝ) + 1) - Fintype.card κ * η) :
    (#E : ℝ)
      ≤ #(Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h)) *
        Real.exp (-(Fintype.card κ * chernoffRate n η lam)
          + lam ^ 2 / 2 * (1 + 4 * lam / (9 * ((n : ℝ) + 1)))
            * ((n : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * ∑ h, ((d h : ℝ))⁻¹) := by
  refine (card_le_of_subset_of_sum_exp_le i₀ d hlam
    (fun h ↦ sum_exp_le_variance hn hcard i₀ (hd h) hlam hlam1) E hE hEθ).trans_eq ?_
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  congr 2
  rw [chernoffRate]
  field_simp
  ring

/-- **The Chernoff bound at `layerRate`**: the monomials whose weighted exponent of `i₀` falls
`|κ| η` below its mean number at most `#P · exp (-|κ| layerRate n η + layerError n η ∑ 1 / d h)`.
This is the form Layer 5.2 consumes. -/
theorem card_le_of_subset_layerRate (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    (d : κ → ℕ) (hd : ∀ h, 1 ≤ d h) {η : ℝ} (hη : 0 ≤ η)
    (E : Finset (κ → ι →₀ ℕ))
    (hE : E ⊆ Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h))
    (hEθ : ∀ J ∈ E, ∑ h, (J h i₀ : ℝ) / d h
      ≤ Fintype.card κ / ((n : ℝ) + 1) - Fintype.card κ * η) :
    (#E : ℝ)
      ≤ #(Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h)) *
        Real.exp (-(Fintype.card κ * layerRate n η) + layerError n η * ∑ h, ((d h : ℝ))⁻¹) := by
  have hS : 0 ≤ ∑ h, ((d h : ℝ))⁻¹ := Finset.sum_nonneg fun h _ ↦ by positivity
  have hκ : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  rcases le_total (((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 / 4)
    (chernoffRate n η (chernoffParam n η)) with h | h
  · refine (card_le_of_subset_chernoffRate hn hcard i₀ d hd (chernoffParam_nonneg hη)
      (chernoffParam_le η) E hE hEθ).trans ?_
    rw [layerRate, max_eq_right h]
    gcongr
    exact le_max_right _ _
  · refine (card_le_of_subset_eta hn hcard i₀ d hd hη E hE hEθ).trans ?_
    rw [layerRate, max_eq_left h]
    gcongr
    · linarith
    · exact le_max_left _ _

end Finset

end
end Upstream120
