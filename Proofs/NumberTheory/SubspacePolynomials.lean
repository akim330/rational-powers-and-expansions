import Proofs.NumberTheory.SubspaceLattices
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Basic.ENNReal.Real
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Data.Nat.Choose.Bounds

/-!
Standalone adaptation for Lean 4.36.0 of selected proofs from
rwst/Subspace-Theorems at e345643c2531c6902c38d316c3490f5b55b182cc.
Original authors and licenses are indicated at each source boundary.
Changes include regrouping imports and delimiting module scopes.
-/

-- Upstream file ArithmeticHeights/Polynomial.lean
section Upstream42
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






/-!
# The height of a polynomial

The height of a polynomial is the height of its tuple of coefficients. A univariate polynomial
over `K` *is* a `ℕ →₀ K` and a multivariate one *is* a `(σ →₀ ℕ) →₀ K`, so Mathlib's
`Finsupp.mulHeight` is the definition and nothing new is constructed:
`Polynomial.mulHeight p = Finsupp.mulHeight p.coeff`, and likewise for `MvPolynomial`.

What has to be built is the API, because `Finsupp.mulHeight` has none: Mathlib declares it and
its logarithmic companion and stops. The first section below supplies it, on top of the one lemma
everything else follows from — `Finsupp.mulHeight_eq_mulHeight_comp`, which computes the height of
a `Finsupp` as the height of the tuple obtained by any injective reindexing whose range covers the
support. Every statement about polynomials in this file is a corollary of that lemma.

## Main definitions

* `Polynomial.mulHeight` and `Polynomial.logHeight`: the height of a univariate polynomial.
* `MvPolynomial.mulHeight` and `MvPolynomial.logHeight`: the multivariate form.

## Main results

* `Finsupp.mulHeight_eq_mulHeight_comp` and `Finsupp.mulHeight_eq_mulHeight_subtype`: the height
  of a finitely supported function is the height of the tuple it induces on any index set that
  covers its support.
* `Finsupp.bddAbove_range_apply` and `Finsupp.iSup_apply_eq_iSup_support`: the local factor
  `⨆ i, v (x i)` of the height is bounded and is the supremum over the support, for an index type
  that is not assumed finite. Layer 2.2 uses both.
* `Finsupp.mulHeight_coe_eq`: the height of a `Finsupp` is the height of the *function* it
  coerces to, over the whole — possibly infinite — index type. This is what makes
  `Finsupp.logHeight` the logarithm of `Finsupp.mulHeight`; see the implementation notes.
* `Polynomial.mulHeight_eq_mulHeight_coeff`: the height of `p` is the height of its coefficient
  vector on `Fin (p.natDegree + 1)`.
* `Polynomial.mulHeight_monomial` and `Polynomial.mulHeight_C`: monomials, and in particular
  constants, have height `1`.
* `Polynomial.mulHeight_smul` and `Polynomial.mulHeight_C_mul`: invariance under scaling by a
  nonzero constant, and `Polynomial.mulHeight_mul_X_pow` under multiplication by a power of `X`.
* `Polynomial.mulHeight_X_sub_C`: the compatibility with Mathlib's affine height,
  `mulHeight (X - C a) = mulHeight₁ a`.
* `Polynomial.mulHeight_map` and `Polynomial.mulHeight_pow_finrank`: the behaviour under
  `Polynomial.map` along a field embedding, and its number-field form — the polynomial shadow of
  Layer 0.3.

## Implementation notes

⚠ `Finsupp.mulHeight` and `Finsupp.logHeight` are declared inside Mathlib's `namespace Height`,
where the bare name `mulHeight` resolves to `Height.mulHeight`. So `Finsupp.logHeight x` unfolds
to `log (Height.mulHeight ⇑x)` — the height of the *coerced function on the whole index type* —
and the lemma named `Finsupp.logHeight_eq_log_mulHeight` does not mention `Finsupp.logHeight` at
all. The two heights do agree, but that is a theorem, `Finsupp.mulHeight_coe_eq`, and it is not a
corollary of `Height.mulHeight_eq_mulHeight_restrict_support`, which assumes a finite index type:
for polynomials the index type is `ℕ`. The local factor `⨆ i : α, v (x i)` is computed instead
directly, using that `v` is nonnegative and vanishes off the support. Without this lemma
`Polynomial.logHeight` could not be defined as the logarithm of `Polynomial.mulHeight` and still
be connected to `Finsupp.logHeight`.

Mathlib's `Polynomial.coeff` and `MvPolynomial.coeff` are the coefficient `Finsupp` itself, not a
function, so `p.coeff.support = p.support` holds by `rfl` and no `toFinsupp` or
`AddMonoidAlgebra.coeff` detour is needed in the definition.

The zero polynomial takes the junk value `1`, as everywhere in Mathlib's height API. This is why
`Polynomial.mulHeight_smul` needs `c ≠ 0`: at `c = 0` the left side collapses to `1`.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
§1.6. M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*, Springer (2000),
§B.7.

This is Layer 2.1 of the `ArithmeticHeights` roadmap.
-/

section

namespace Finsupp

open Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {α : Type*}

/-!
### The height of a finitely supported function

Mathlib defines `Finsupp.mulHeight` and `Finsupp.logHeight` and proves nothing about them. This
section is the missing API.
-/

omit [AdmissibleAbsValues K] in
/-- The values of an absolute value on a finitely supported function are bounded: off the
support they are `0`, and the support is finite. -/
lemma bddAbove_range_apply (x : α →₀ K) (v : AbsoluteValue K ℝ) :
    BddAbove (Set.range fun i : α ↦ v (x i)) := by
  classical
  refine (Set.Finite.subset (Finset.finite_toSet
    (insert 0 (x.support.image fun a ↦ v (x a)))) ?_).bddAbove
  rintro _ ⟨i, rfl⟩
  rcases eq_or_ne (x i) 0 with h | h
  · simp [h]
  · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr h)))

omit [AdmissibleAbsValues K] in
/-- The supremum of an absolute value over the whole index type is the supremum over the
support. The index type is not assumed finite, and `x` is not assumed nonzero: at `x = 0` both
sides are `0`, since an absolute value vanishes only at `0`. -/
lemma iSup_apply_eq_iSup_support (x : α →₀ K) (v : AbsoluteValue K ℝ) :
    (⨆ i : α, v (x i)) = ⨆ i : x.support, v (x i.val) := by
  refine le_antisymm (Real.iSup_le (fun i ↦ ?_) (Real.iSup_nonneg fun _ ↦ v.nonneg _))
    (Real.iSup_le (fun i ↦ le_ciSup (bddAbove_range_apply x v) i.val)
      (Real.iSup_nonneg fun _ ↦ v.nonneg _))
  rcases eq_or_ne (x i) 0 with h | h
  · simp only [h, map_zero]
    exact Real.iSup_nonneg fun _ ↦ v.nonneg _
  · exact Finite.le_ciSup_of_le (⟨i, Finsupp.mem_support_iff.mpr h⟩ : x.support) le_rfl

/-- The height of a finitely supported function is the height of the function it coerces to, over
the whole index type. The index type is not assumed finite — it is `ℕ` for a polynomial — so this
is not `Height.mulHeight_eq_mulHeight_restrict_support`; the local suprema are compared directly,
using that an absolute value is nonnegative and vanishes off the support. -/
theorem mulHeight_coe_eq (x : α →₀ K) : Height.mulHeight ⇑x = x.mulHeight := by
  rcases eq_or_ne x 0 with rfl | hx
  · have : IsEmpty ((0 : α →₀ K).support : Type _) := by
      simp only [Finsupp.support_zero]; infer_instance
    rw [Finsupp.coe_zero, Height.mulHeight_zero, Finsupp.mulHeight]
    exact (Height.mulHeight_eq_one_of_subsingleton _).symm
  have hx' : ⇑x ≠ 0 := fun h ↦ hx (DFunLike.coe_injective h)
  have hxs : (fun i : x.support ↦ x i.val) ≠ 0 := by
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
    exact Function.ne_iff.mpr ⟨⟨i, hi⟩, Finsupp.mem_support_iff.mp hi⟩
  rw [Height.mulHeight_eq hx', Finsupp.mulHeight, Height.mulHeight_eq hxs]
  congr 1
  · congr 2
    ext1 v
    exact iSup_apply_eq_iSup_support x v
  · exact finprod_congr fun v ↦ iSup_apply_eq_iSup_support x v.val

/-- The logarithmic form of `Finsupp.mulHeight_coe_eq`. -/
theorem logHeight_coe_eq (x : α →₀ K) : Height.logHeight ⇑x = x.logHeight := rfl

/-- The logarithmic height of a `Finsupp` is the logarithm of its multiplicative height. This is
**not** what `Finsupp.logHeight_eq_log_mulHeight` says: that lemma's `mulHeight` is
`Height.mulHeight` applied to the coercion. -/
theorem logHeight_eq (x : α →₀ K) : x.logHeight = Real.log x.mulHeight :=
  congrArg Real.log (mulHeight_coe_eq x)

/-- **The height of a `Finsupp` along a reindexing.** If `f` is injective and its range contains
the support of `x`, then the height of `x` is the height of the tuple `fun i ↦ x (f i)`. Every
statement about the height of a polynomial in this file is an instance of this lemma. -/
theorem mulHeight_eq_mulHeight_comp {ι : Type*} [Finite ι] (x : α →₀ K) (f : ι → α)
    (hf : Function.Injective f) (hx : ∀ a ∈ x.support, a ∈ Set.range f) :
    x.mulHeight = Height.mulHeight fun i ↦ x (f i) := by
  have hbij : Function.Bijective
      (fun i : Function.support (fun i ↦ x (f i)) ↦
        (⟨f i.val, Finsupp.mem_support_iff.mpr i.prop⟩ : x.support)) := by
    refine ⟨fun i j h ↦ Subtype.ext (hf (congrArg Subtype.val h)), fun ⟨a, ha⟩ ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hx a ha
    exact ⟨⟨i, Finsupp.mem_support_iff.mp ha⟩, rfl⟩
  rw [Height.mulHeight_eq_mulHeight_restrict_support fun i ↦ x (f i), Finsupp.mulHeight,
    ← Height.mulHeight_comp_equiv (Equiv.ofBijective _ hbij)]
  rfl

/-- The height of a `Finsupp` is the height of its restriction to any finite set containing its
support. -/
theorem mulHeight_eq_mulHeight_subtype {s : Finset α} (x : α →₀ K) (hx : x.support ⊆ s) :
    x.mulHeight = Height.mulHeight fun i : s ↦ x i.val :=
  x.mulHeight_eq_mulHeight_comp Subtype.val Subtype.val_injective fun _ ha ↦ ⟨⟨_, hx ha⟩, rfl⟩

@[simp]
theorem mulHeight_zero : (0 : α →₀ K).mulHeight = 1 := by
  rw [← mulHeight_coe_eq, Finsupp.coe_zero, Height.mulHeight_zero]

@[simp]
theorem logHeight_zero : (0 : α →₀ K).logHeight = 0 := by
  rw [logHeight_eq, mulHeight_zero, Real.log_one]

theorem one_le_mulHeight (x : α →₀ K) : 1 ≤ x.mulHeight :=
  Height.one_le_mulHeight _

theorem mulHeight_pos (x : α →₀ K) : 0 < x.mulHeight :=
  Height.mulHeight_pos _

theorem mulHeight_ne_zero (x : α →₀ K) : x.mulHeight ≠ 0 :=
  Height.mulHeight_ne_zero _

theorem logHeight_nonneg (x : α →₀ K) : 0 ≤ x.logHeight :=
  (logHeight_eq x).symm ▸ Real.log_nonneg x.one_le_mulHeight

/-- The height of a `Finsupp` is invariant under scaling by a nonzero constant. -/
theorem mulHeight_smul (x : α →₀ K) {c : K} (hc : c ≠ 0) : (c • x).mulHeight = x.mulHeight := by
  rw [mulHeight_eq_mulHeight_subtype (c • x) (Finsupp.support_smul_eq hc).subset,
    mulHeight_eq_mulHeight_subtype x subset_rfl,
    ← Height.mulHeight_smul_eq_mulHeight (fun i : x.support ↦ x i.val) hc]
  congr 1

/-- The logarithmic form of `Finsupp.mulHeight_smul`. -/
theorem logHeight_smul (x : α →₀ K) {c : K} (hc : c ≠ 0) : (c • x).logHeight = x.logHeight := by
  rw [logHeight_eq, logHeight_eq, mulHeight_smul x hc]

@[simp]
theorem mulHeight_neg (x : α →₀ K) : (-x).mulHeight = x.mulHeight := by
  rw [← neg_one_smul K x, mulHeight_smul x (neg_ne_zero.mpr one_ne_zero)]

@[simp]
theorem logHeight_neg (x : α →₀ K) : (-x).logHeight = x.logHeight := by
  rw [logHeight_eq, logHeight_eq, mulHeight_neg]

/-- A `Finsupp` supported at one point has height `1`: a one-entry tuple has height `1` by the
product formula. -/
@[simp]
theorem mulHeight_single (a : α) (b : K) : (Finsupp.single a b).mulHeight = 1 := by
  rw [mulHeight_eq_mulHeight_comp _ (fun _ : Fin 1 ↦ a) (fun i j _ ↦ Subsingleton.elim i j)
    fun _ ha ↦ ⟨0, (Finset.mem_singleton.mp (Finsupp.support_single_subset ha)).symm⟩]
  exact Height.mulHeight_eq_one_of_subsingleton _

@[simp]
theorem logHeight_single (a : α) (b : K) : (Finsupp.single a b).logHeight = 0 := by
  rw [logHeight_eq, mulHeight_single, Real.log_one]

end Finsupp

namespace Polynomial

open Height

section General

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

/-!
### The height of a univariate polynomial
-/

/-- **The height of a polynomial** is the height of its coefficient `Finsupp`. `Polynomial.coeff`
*is* that `Finsupp`, so this constructs nothing new. The zero polynomial takes the junk value `1`,
as `Height.mulHeight` does. -/
noncomputable def mulHeight (p : K[X]) : ℝ := Finsupp.mulHeight p.coeff

/-- The logarithmic height of a polynomial. As everywhere in this development, it is *defined* as
the logarithm of the multiplicative height and never independently. -/
noncomputable def logHeight (p : K[X]) : ℝ := Real.log p.mulHeight

theorem logHeight_eq_log_mulHeight (p : K[X]) : p.logHeight = Real.log p.mulHeight := rfl

/-- The height of `p` is the height of its coefficient vector on `Fin (p.natDegree + 1)`. -/
theorem mulHeight_eq_mulHeight_coeff (p : K[X]) :
    p.mulHeight = Height.mulHeight fun i : Fin (p.natDegree + 1) ↦ p.coeff i.val :=
  Finsupp.mulHeight_eq_mulHeight_comp _ Fin.val Fin.val_injective fun n hn ↦
    ⟨⟨n, Nat.lt_succ_of_le (le_natDegree_of_mem_supp n hn)⟩, rfl⟩

/-- The logarithmic form of `Polynomial.mulHeight_eq_mulHeight_coeff`. -/
theorem logHeight_eq_logHeight_coeff (p : K[X]) :
    p.logHeight = Height.logHeight fun i : Fin (p.natDegree + 1) ↦ p.coeff i.val :=
  congrArg Real.log (mulHeight_eq_mulHeight_coeff p)

theorem one_le_mulHeight (p : K[X]) : 1 ≤ p.mulHeight := Finsupp.one_le_mulHeight _

theorem mulHeight_pos (p : K[X]) : 0 < p.mulHeight := Finsupp.mulHeight_pos _

theorem mulHeight_ne_zero (p : K[X]) : p.mulHeight ≠ 0 := Finsupp.mulHeight_ne_zero _

theorem logHeight_nonneg (p : K[X]) : 0 ≤ p.logHeight := Real.log_nonneg p.one_le_mulHeight

@[simp]
theorem mulHeight_zero : (0 : K[X]).mulHeight = 1 := Finsupp.mulHeight_zero

@[simp]
theorem logHeight_zero : (0 : K[X]).logHeight = 0 := by
  rw [logHeight_eq_log_mulHeight, mulHeight_zero, Real.log_one]

/-- A monomial has height `1`: its coefficient tuple has one entry, and a one-entry tuple has
height `1` by the product formula. -/
@[simp]
theorem mulHeight_monomial (n : ℕ) (a : K) : (monomial n a).mulHeight = 1 := by
  have hcov : ∀ m ∈ (monomial n a : K[X]).coeff.support, m ∈ Set.range fun _ : Fin 1 ↦ n :=
    fun m hm ↦ ⟨0, (Finset.mem_singleton.mp (support_monomial_subset n a hm)).symm⟩
  rw [Polynomial.mulHeight,
    Finsupp.mulHeight_eq_mulHeight_comp _ _ (fun i j _ ↦ Subsingleton.elim i j) hcov]
  exact Height.mulHeight_eq_one_of_subsingleton _

@[simp]
theorem logHeight_monomial (n : ℕ) (a : K) : (monomial n a).logHeight = 0 := by
  rw [logHeight_eq_log_mulHeight, mulHeight_monomial, Real.log_one]

/-- ⚠ A constant polynomial has height `1`, whatever the constant. It is **not**
`Height.mulHeight₁ a`, which is the height of the two-entry tuple `![a, 1]`. -/
@[simp]
theorem mulHeight_C (a : K) : (C a).mulHeight = 1 := by
  rw [← monomial_zero_left, mulHeight_monomial]

@[simp]
theorem logHeight_C (a : K) : (C a).logHeight = 0 := by
  rw [logHeight_eq_log_mulHeight, mulHeight_C, Real.log_one]

@[simp]
theorem mulHeight_one : (1 : K[X]).mulHeight = 1 := by rw [← C_1, mulHeight_C]

@[simp]
theorem mulHeight_X_pow (n : ℕ) : ((X : K[X]) ^ n).mulHeight = 1 := by
  rw [X_pow_eq_monomial, mulHeight_monomial]

@[simp]
theorem mulHeight_X : (X : K[X]).mulHeight = 1 := by
  rw [← monomial_one_one_eq_X, mulHeight_monomial]

/-- The height of a polynomial is invariant under scaling by a nonzero constant. -/
theorem mulHeight_smul (p : K[X]) {c : K} (hc : c ≠ 0) : (c • p).mulHeight = p.mulHeight := by
  rw [Polynomial.mulHeight, Polynomial.mulHeight,
    show (c • p).coeff = c • p.coeff from Finsupp.ext fun n ↦ by simp,
    Finsupp.mulHeight_smul _ hc]

/-- The logarithmic form of `Polynomial.mulHeight_smul`. -/
theorem logHeight_smul (p : K[X]) {c : K} (hc : c ≠ 0) : (c • p).logHeight = p.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_smul p hc]

theorem mulHeight_C_mul (p : K[X]) {c : K} (hc : c ≠ 0) : (C c * p).mulHeight = p.mulHeight := by
  rw [← smul_eq_C_mul, mulHeight_smul p hc]

theorem logHeight_C_mul (p : K[X]) {c : K} (hc : c ≠ 0) : (C c * p).logHeight = p.logHeight := by
  rw [← smul_eq_C_mul, logHeight_smul p hc]

@[simp]
theorem mulHeight_neg (p : K[X]) : (-p).mulHeight = p.mulHeight := by
  rw [← neg_one_smul K p, mulHeight_smul p (neg_ne_zero.mpr one_ne_zero)]

@[simp]
theorem logHeight_neg (p : K[X]) : (-p).logHeight = p.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_neg]

/-- The height sees the coefficients, not where they sit: multiplying by a power of `X` shifts the
support and leaves the height alone. -/
@[simp]
theorem mulHeight_mul_X_pow (p : K[X]) (n : ℕ) : (p * X ^ n).mulHeight = p.mulHeight := by
  have hinj : Function.Injective fun i : p.support ↦ i.val + n :=
    fun i j h ↦ Subtype.ext (Nat.add_right_cancel h)
  have hcov : ∀ m ∈ (p * X ^ n).coeff.support, m ∈ Set.range fun i : p.support ↦ i.val + n := by
    intro m hm
    have hm' : (p * X ^ n).coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
    rw [coeff_mul_X_pow'] at hm'
    split_ifs at hm' with h
    · exact ⟨⟨m - n, mem_support_iff.mpr hm'⟩, show m - n + n = m by omega⟩
    · exact absurd rfl hm'
  have hfun : (fun i : p.support ↦ (p * X ^ n).coeff (i.val + n))
      = fun i : p.support ↦ p.coeff i.val := by
    funext i
    exact coeff_mul_X_pow p n i.val
  rw [Polynomial.mulHeight, Finsupp.mulHeight_eq_mulHeight_comp _ _ hinj hcov, hfun,
    Polynomial.mulHeight,
    Finsupp.mulHeight_eq_mulHeight_subtype p.coeff (Finset.Subset.refl p.support)]

@[simp]
theorem logHeight_mul_X_pow (p : K[X]) (n : ℕ) : (p * X ^ n).logHeight = p.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_mul_X_pow]

/-- **The compatibility with Mathlib's affine height.** The monic linear polynomial with root `a`
has the height of `a`: its coefficient tuple is `![-a, 1]`, which has the height of `![a, 1]`. -/
theorem mulHeight_X_sub_C (a : K) : ((X : K[X]) - C a).mulHeight = Height.mulHeight₁ a := by
  have hcov : ∀ m ∈ ((X : K[X]) - C a).coeff.support, m ∈ Set.range (Fin.val : Fin 2 → ℕ) := by
    intro m hm
    have hm2 : m ∈ ((X : K[X]) - C a).support := hm
    have h1 := le_natDegree_of_mem_supp m hm2
    rw [natDegree_X_sub_C] at h1
    exact ⟨⟨m, by omega⟩, rfl⟩
  have hfun : (fun i : Fin 2 ↦ ((X : K[X]) - C a).coeff i.val) = ![-a, 1] := by
    funext i
    fin_cases i <;> simp
  rw [Polynomial.mulHeight, Finsupp.mulHeight_eq_mulHeight_comp _ _ Fin.val_injective hcov, hfun,
    ← Height.mulHeight₁_eq_mulHeight, Height.mulHeight₁_neg]

/-- The logarithmic form of `Polynomial.mulHeight_X_sub_C`. -/
theorem logHeight_X_sub_C (a : K) : ((X : K[X]) - C a).logHeight = Height.logHeight₁ a :=
  congrArg Real.log (mulHeight_X_sub_C a)

omit [AdmissibleAbsValues K] in
/-- **The behaviour under `Polynomial.map`.** Along an embedding of fields the support is
unchanged, so the height of the image is the height of the tuple of mapped coefficients. Heights
over different fields are not comparable in general; `Polynomial.mulHeight_pow_finrank` is the
case where they are. -/
theorem mulHeight_map {L : Type*} [Field L] [AdmissibleAbsValues L] (f : K →+* L) (p : K[X]) :
    (p.map f).mulHeight = Height.mulHeight fun i : p.support ↦ f (p.coeff i.val) := by
  have hsupp : (p.map f).coeff.support ⊆ p.support :=
    (support_map_of_injective p f.injective).subset
  have hfun : (fun i : p.support ↦ (p.map f).coeff i.val)
      = fun i : p.support ↦ f (p.coeff i.val) := by
    funext i
    exact coeff_map f i.val
  rw [Polynomial.mulHeight, Finsupp.mulHeight_eq_mulHeight_subtype (p.map f).coeff hsupp, hfun]

omit [AdmissibleAbsValues K] in
/-- The logarithmic form of `Polynomial.mulHeight_map`. -/
theorem logHeight_map {L : Type*} [Field L] [AdmissibleAbsValues L] (f : K →+* L) (p : K[X]) :
    (p.map f).logHeight = Height.logHeight fun i : p.support ↦ f (p.coeff i.val) :=
  congrArg Real.log (mulHeight_map f p)

end General

section NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- **The height of a polynomial over `L` is the `[L : K]`-th power of its height over `K`.** The
polynomial form of `NumberField.mulHeight_pow_finrank`. -/
theorem mulHeight_pow_finrank (p : K[X]) :
    p.mulHeight ^ Module.finrank K L = (p.map (algebraMap K L)).mulHeight := by
  rw [mulHeight_map, Polynomial.mulHeight, Finsupp.mulHeight,
    NumberField.mulHeight_pow_finrank (L := L) fun i : p.coeff.support ↦ p.coeff i.val]
  rfl

/-- The logarithmic form of `Polynomial.mulHeight_pow_finrank`. -/
theorem finrank_nsmul_logHeight (p : K[X]) :
    Module.finrank K L • p.logHeight = (p.map (algebraMap K L)).logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, ← mulHeight_pow_finrank (L := L),
    Real.log_pow, nsmul_eq_mul]

end NumberField

end Polynomial

namespace MvPolynomial

open Height

section General

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {σ : Type*}

/-!
### The height of a multivariate polynomial
-/

/-- **The height of a multivariate polynomial** is the height of its coefficient `Finsupp`, as in
the univariate case. -/
noncomputable def mulHeight (p : MvPolynomial σ K) : ℝ := Finsupp.mulHeight p.coeff

/-- The logarithmic height of a multivariate polynomial. -/
noncomputable def logHeight (p : MvPolynomial σ K) : ℝ := Real.log p.mulHeight

theorem logHeight_eq_log_mulHeight (p : MvPolynomial σ K) :
    p.logHeight = Real.log p.mulHeight := rfl

theorem one_le_mulHeight (p : MvPolynomial σ K) : 1 ≤ p.mulHeight := Finsupp.one_le_mulHeight _

theorem mulHeight_pos (p : MvPolynomial σ K) : 0 < p.mulHeight := Finsupp.mulHeight_pos _

theorem mulHeight_ne_zero (p : MvPolynomial σ K) : p.mulHeight ≠ 0 := Finsupp.mulHeight_ne_zero _

theorem logHeight_nonneg (p : MvPolynomial σ K) : 0 ≤ p.logHeight :=
  Real.log_nonneg p.one_le_mulHeight

@[simp]
theorem mulHeight_zero : (0 : MvPolynomial σ K).mulHeight = 1 := Finsupp.mulHeight_zero

@[simp]
theorem logHeight_zero : (0 : MvPolynomial σ K).logHeight = 0 := by
  rw [logHeight_eq_log_mulHeight, mulHeight_zero, Real.log_one]

/-- A monomial has height `1`, whatever its exponent vector and coefficient. -/
@[simp]
theorem mulHeight_monomial (m : σ →₀ ℕ) (a : K) : (monomial m a).mulHeight = 1 := by
  have hcov : ∀ s ∈ (monomial m a : MvPolynomial σ K).coeff.support,
      s ∈ Set.range fun _ : Fin 1 ↦ m :=
    fun s hs ↦ ⟨0, (Finset.mem_singleton.mp (support_monomial_subset hs)).symm⟩
  rw [MvPolynomial.mulHeight,
    Finsupp.mulHeight_eq_mulHeight_comp _ _ (fun i j _ ↦ Subsingleton.elim i j) hcov]
  exact Height.mulHeight_eq_one_of_subsingleton _

@[simp]
theorem logHeight_monomial (m : σ →₀ ℕ) (a : K) : (monomial m a).logHeight = 0 := by
  rw [logHeight_eq_log_mulHeight, mulHeight_monomial, Real.log_one]

/-- ⚠ As in the univariate case, a constant has height `1`, not `Height.mulHeight₁` of it. -/
@[simp]
theorem mulHeight_C (a : K) : (C a : MvPolynomial σ K).mulHeight = 1 := by
  rw [← monomial_zero', mulHeight_monomial]

@[simp]
theorem logHeight_C (a : K) : (C a : MvPolynomial σ K).logHeight = 0 := by
  rw [logHeight_eq_log_mulHeight, mulHeight_C, Real.log_one]

@[simp]
theorem mulHeight_one : (1 : MvPolynomial σ K).mulHeight = 1 := by rw [← C_1, mulHeight_C]

/-- The height of a multivariate polynomial is invariant under scaling by a nonzero constant. -/
theorem mulHeight_smul (p : MvPolynomial σ K) {c : K} (hc : c ≠ 0) :
    (c • p).mulHeight = p.mulHeight := by
  rw [MvPolynomial.mulHeight, MvPolynomial.mulHeight,
    show (c • p).coeff = c • p.coeff from Finsupp.ext fun n ↦ by simp,
    Finsupp.mulHeight_smul _ hc]

/-- The logarithmic form of `MvPolynomial.mulHeight_smul`. -/
theorem logHeight_smul (p : MvPolynomial σ K) {c : K} (hc : c ≠ 0) :
    (c • p).logHeight = p.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_smul p hc]

theorem mulHeight_C_mul (p : MvPolynomial σ K) {c : K} (hc : c ≠ 0) :
    (C c * p).mulHeight = p.mulHeight := by
  rw [C_mul', mulHeight_smul p hc]

@[simp]
theorem mulHeight_neg (p : MvPolynomial σ K) : (-p).mulHeight = p.mulHeight := by
  rw [← neg_one_smul K p, mulHeight_smul p (neg_ne_zero.mpr one_ne_zero)]

@[simp]
theorem logHeight_neg (p : MvPolynomial σ K) : (-p).logHeight = p.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_neg]

omit [AdmissibleAbsValues K] in
/-- The multivariate form of `Polynomial.mulHeight_map`. -/
theorem mulHeight_map {L : Type*} [Field L] [AdmissibleAbsValues L] (f : K →+* L)
    (p : MvPolynomial σ K) :
    (map f p).mulHeight = Height.mulHeight fun i : p.support ↦ f (p.coeff i.val) := by
  have hsupp : (map f p).coeff.support ⊆ p.support :=
    (support_map_of_injective p f.injective).subset
  have hfun : (fun i : p.support ↦ (map f p).coeff i.val)
      = fun i : p.support ↦ f (p.coeff i.val) := by
    funext i
    exact coeff_map f p i.val
  rw [MvPolynomial.mulHeight, Finsupp.mulHeight_eq_mulHeight_subtype (map f p).coeff hsupp, hfun]

end General

section NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable {σ : Type*}

/-- The multivariate form of `Polynomial.mulHeight_pow_finrank`. -/
theorem mulHeight_pow_finrank (p : MvPolynomial σ K) :
    p.mulHeight ^ Module.finrank K L = (map (algebraMap K L) p).mulHeight := by
  rw [mulHeight_map, MvPolynomial.mulHeight, Finsupp.mulHeight,
    NumberField.mulHeight_pow_finrank (L := L) fun i : p.coeff.support ↦ p.coeff i.val]
  rfl

/-- The logarithmic form of `MvPolynomial.mulHeight_pow_finrank`. -/
theorem finrank_nsmul_logHeight (p : MvPolynomial σ K) :
    Module.finrank K L • p.logHeight = (map (algebraMap K L) p).logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, ← mulHeight_pow_finrank (L := L),
    Real.log_pow, nsmul_eq_mul]

end NumberField

end MvPolynomial

/-!
### Examples

The rejection tests the roadmap pins for this layer, and the ones that fix the shape of the
statements above.
-/

section Examples

open Height Polynomial

/-- **Rejection test.** A constant polynomial has height `1`, whatever the constant, so
`mulHeight (C a) = mulHeight₁ a` is false: at `a = 2` over `ℚ` the left side is `1` and the right
side is `2`. -/
example : (C (2 : ℚ)).mulHeight = 1 ∧ Height.mulHeight₁ (2 : ℚ) = 2 :=
  ⟨mulHeight_C 2, by simpa using Rat.mulHeight₁_natCast 2⟩

/-- **Acceptance test.** The monic linear polynomial with root `2` has height `2`. -/
example : ((X : ℚ[X]) - C 2).mulHeight = 2 := by
  rw [mulHeight_X_sub_C]
  simpa using Rat.mulHeight₁_natCast 2

/-- **Rejection test.** Scaling invariance needs `c ≠ 0`: at `c = 0` the left side collapses to
the junk value of the zero polynomial. -/
example : (C (0 : ℚ) * ((X : ℚ[X]) - C 2)).mulHeight = 1 ∧ ((X : ℚ[X]) - C 2).mulHeight = 2 := by
  refine ⟨by rw [map_zero, zero_mul, Polynomial.mulHeight_zero], ?_⟩
  rw [mulHeight_X_sub_C]
  simpa using Rat.mulHeight₁_natCast 2

/-- **Rejection test.** The height is not multiplicative: `X + 1` has height `1` over `ℚ`, while
its square, with coefficient vector `![1, 2, 1]`, has height at least `2`. This is why Layer 2.3
carries a factor `2 ^ (deg p + deg q)` and why the Mahler measure, which *is* multiplicative, is
the sharper tool. -/
example : ((X : ℚ[X]) + 1).mulHeight = 1 ∧ 2 ≤ (((X : ℚ[X]) + 1) ^ 2).mulHeight := by
  have hdeg : (((X : ℚ[X]) + 1) ^ 2).natDegree = 2 := by
    rw [← C_1, natDegree_pow, natDegree_X_add_C]
  have hcoeff : (fun i : Fin 3 ↦ (((X : ℚ[X]) + 1) ^ 2).coeff i.val) = ![1, 2, 1] := by
    have h : ((X : ℚ[X]) + 1) ^ 2 = X ^ 2 + C 2 * X + C 1 := by
      rw [map_ofNat, map_one]; ring
    funext i
    fin_cases i <;> simp [h, coeff_one]
  have hcov : ∀ m ∈ (((X : ℚ[X]) + 1) ^ 2).coeff.support,
      m ∈ Set.range (Fin.val : Fin 3 → ℕ) := by
    intro m hm
    have hm2 : m ∈ (((X : ℚ[X]) + 1) ^ 2).support := hm
    have h1 := le_natDegree_of_mem_supp m hm2
    rw [hdeg] at h1
    exact ⟨⟨m, by omega⟩, rfl⟩
  have h2 : Height.mulHeight ![(2 : ℚ), 1] = 2 := by
    rw [← Height.mulHeight₁_eq_mulHeight]
    simpa using Rat.mulHeight₁_natCast 2
  have hle : Height.mulHeight ![(2 : ℚ), 1] ≤ Height.mulHeight ![(1 : ℚ), 2, 1] := by
    have h : (![(1 : ℚ), 2, 1] ∘ ![1, 0]) = ![(2 : ℚ), 1] := by
      funext i
      fin_cases i <;> simp
    calc Height.mulHeight ![(2 : ℚ), 1]
        = Height.mulHeight (![(1 : ℚ), 2, 1] ∘ ![1, 0]) := by rw [h]
      _ ≤ Height.mulHeight ![(1 : ℚ), 2, 1] := Height.mulHeight_comp_le _ _
  refine ⟨by rw [show ((X : ℚ[X]) + 1) = X - C (-1) by simp, mulHeight_X_sub_C,
    Height.mulHeight₁_neg, Height.mulHeight₁_one], ?_⟩
  rw [Polynomial.mulHeight, Finsupp.mulHeight_eq_mulHeight_comp _ _ Fin.val_injective hcov, hcoeff]
  exact le_of_eq_of_le h2.symm hle

/-- **Conformance.** The height sees neither the degree nor the position of the coefficients: a
scaled power of `X` still has height `1`. -/
example : (C (3 : ℚ) * X ^ 7).mulHeight = 1 := by
  rw [mulHeight_C_mul _ (by norm_num), mulHeight_X_pow]

end Examples

end

end Upstream42

-- Upstream file DiophantineApproximation/MvHasseDeriv.lean
section Upstream43
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






-- Used only by the acceptance criteria.


/-!
# Hasse derivatives in several variables

The `μ`-th Hasse derivative of `∑ a_m X^m` is `∑ (∏ j, (m j).choose (μ j)) a_m X^(m - μ)`, the
divided derivative `(1 / μ!) ∂^μ` written so that it makes sense in every characteristic. It is
Bombieri–Gubler's (6.1), and it is what Roth's machinery differentiates with: the index of a
polynomial at a point, Layer 2.3, is defined by the orders `μ` at which a Hasse derivative fails
to vanish, and with `pderiv` in its place that definition is wrong in characteristic `p`.

Mathlib has the one-variable Hasse derivative, `Polynomial.hasseDeriv`, and this file is its
several-variable companion, with the same API: the value on a monomial, the coefficients, the
composition law, and the comparison with the iterated `pderiv`.

## Main definitions

* `MvPolynomial.hasseDeriv`: the `μ`-th Hasse derivative, as an `R`-linear map.

## Main results

* `MvPolynomial.hasseDeriv_monomial` and `MvPolynomial.hasseDeriv_coeff`: the two computation
  rules, on a monomial and on a coefficient.
* `MvPolynomial.hasseDeriv_comp`: the composition law
  `∂_μ ∘ ∂_ν = (∏ j, (μ j + ν j).choose (μ j)) • ∂_(μ + ν)`, and with it
  `MvPolynomial.hasseDeriv_commute` and the exact form
  `MvPolynomial.hasseDeriv_comp_of_disjoint` at monomials with disjoint supports.
* `MvPolynomial.hasseDeriv_single_one`: `∂_(single j 1)` is `pderiv j`, and
  `MvPolynomial.factorial_smul_hasseDeriv_single`: `k ! • ∂_(single j k)` is the `k`-th iterate
  of `pderiv j`.
* `MvPolynomial.uniqueAlgEquiv_hasseDeriv`: agreement with `Polynomial.hasseDeriv` in one
  variable.
* `MvPolynomial.degreeOf_hasseDeriv_le` and `MvPolynomial.totalDegree_hasseDeriv_le`: a Hasse
  derivative of order `μ` drops the degree in the variable `j` by at least `μ j`, and the total
  degree by at least the degree of `μ`.

## Implementation notes

⚠ **The truncated subtraction `m - μ` in the definition is harmless, and no hypothesis `μ ≤ m` is
needed.** A binomial coefficient `(m j).choose (μ j)` with `μ j > m j` vanishes, so every monomial
the subtraction would misplace carries the coefficient `0`; `MvPolynomial.prod_choose_eq_zero` is
that observation, and it is what makes `MvPolynomial.hasseDeriv_coeff` an equality with no side
condition.

⚠ **The binomial factor is a `Finsupp.prod` over `μ.support`, not a product over `σ`**, which is
not assumed finite. The two agree, because `(m j).choose 0 = 1`, and
`Finsupp.prod_of_support_subset` is what moves between products over different supports — it is
the only tool the composition law needs beyond the trinomial identity
`MvPolynomial.choose_add_mul_choose`.

⚠ **The composition law is not stated as a `Finsupp.prod` of single-variable operators.** It would
have to be a product in `Module.End R (MvPolynomial σ R)`, which is a monoid and not a commutative
one, so `Finsupp.prod` does not typecheck there; `MvPolynomial.hasseDeriv_comp_of_disjoint` is the
usable form, and it is exact — the binomial factor is `1` precisely when the supports are
disjoint.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
§6.3 — the definition is (6.1) and the composition law is used without comment throughout §6.4.

This is part of Layer 2.1 of the `DiophantineApproximation` roadmap.
-/

section

open Nat

noncomputable section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-! ### The trinomial identity -/

/-- The trinomial revision `(a + b)!/(a! b!) · (a + b + c)!/((a+b)! c!) = (a+b+c)!/(a! b! c!)`,
written without division: both sides count the ways of splitting `a + b + c` objects into
groups of sizes `a`, `b` and `c`. This is the one arithmetic fact behind the composition law. -/
theorem choose_add_mul_choose (a b c : ℕ) :
    (a + b).choose b * (a + b + c).choose c
      = (b + c).choose b * (a + (b + c)).choose (b + c) := by
  have e1 : (a + b).choose b * a ! * b ! = (a + b)! :=
    Nat.add_choose_mul_factorial_mul_factorial a b
  have e2 : (a + b + c).choose c * (a + b)! * c ! = (a + b + c)! :=
    Nat.add_choose_mul_factorial_mul_factorial (a + b) c
  have e3 : (b + c).choose c * b ! * c ! = (b + c)! :=
    Nat.add_choose_mul_factorial_mul_factorial b c
  have e4 : (a + (b + c)).choose (b + c) * a ! * (b + c)! = (a + (b + c))! :=
    Nat.add_choose_mul_factorial_mul_factorial a (b + c)
  refine Nat.eq_of_mul_eq_mul_right (m := a ! * b ! * c !)
    (Nat.mul_pos (Nat.mul_pos a.factorial_pos b.factorial_pos) c.factorial_pos) ?_
  calc (a + b).choose b * (a + b + c).choose c * (a ! * b ! * c !)
      = ((a + b).choose b * a ! * b !) * ((a + b + c).choose c * c !) := by ring
    _ = (a + b + c).choose c * (a + b)! * c ! := by rw [e1]; ring
    _ = (a + b + c)! := e2
    _ = (a + (b + c))! := by rw [add_assoc]
    _ = (a + (b + c)).choose (b + c) * a ! * (b + c)! := e4.symm
    _ = (a + (b + c)).choose (b + c) * a ! * ((b + c).choose c * b ! * c !) := by rw [e3]
    _ = (b + c).choose c * (a + (b + c)).choose (b + c) * (a ! * b ! * c !) := by ring
    _ = (b + c).choose b * (a + (b + c)).choose (b + c) * (a ! * b ! * c !) := by
        rw [Nat.choose_symm_add]

/-- The binomial factor vanishes unless `μ ≤ m`: one variable in which `μ` exceeds `m` sends one
factor, and so the whole product, to zero. -/
theorem prod_choose_eq_zero {μ m : σ →₀ ℕ} (h : ¬ μ ≤ m) :
    (μ.prod fun j k ↦ (m j).choose k) = 0 := by
  rw [Finsupp.le_def] at h
  push Not at h
  obtain ⟨j, hj⟩ := h
  exact Finset.prod_eq_zero (i := j) (Finsupp.mem_support_iff.mpr (by omega))
    (Nat.choose_eq_zero_of_lt hj)

/-! ### The definition and its two computation rules -/

/-- The `μ`-th **Hasse derivative** `∂_μ = (1 / μ!) ∂^μ` of a polynomial in several variables,
defined on monomials by Bombieri–Gubler's (6.1),
`∂_μ (a X^m) = (∏ j, (m j).choose (μ j)) a X^(m - μ)`. The truncated subtraction is harmless: a
binomial coefficient `(m j).choose (μ j)` with `μ j > m j` vanishes. -/
def hasseDeriv (μ : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  (basisMonomials σ R).constr R fun m ↦
    monomial (m - μ) ((μ.prod fun j k ↦ (m j).choose k : ℕ) : R)

/-- The Hasse derivative as a sum over the support. -/
theorem hasseDeriv_apply (μ : σ →₀ ℕ) (P : MvPolynomial σ R) :
    hasseDeriv μ P = ∑ m ∈ P.support,
      monomial (m - μ) ((μ.prod fun j k ↦ (m j).choose k : ℕ) * P.coeff m) := by
  rw [hasseDeriv, Module.Basis.constr_apply]
  rw [show (basisMonomials σ R).repr P = AddMonoidAlgebra.coeff P from rfl, sum_def]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_monomial, smul_eq_mul, mul_comm]

/-- **The value on a monomial**, Bombieri–Gubler's (6.1). -/
@[simp]
theorem hasseDeriv_monomial (μ m : σ →₀ ℕ) (a : R) :
    hasseDeriv μ (monomial m a) = monomial (m - μ) ((μ.prod fun j k ↦ (m j).choose k : ℕ) * a) := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [hasseDeriv_apply]
    simp [support_monomial, ha, coeff_monomial]

/-- **The coefficients of a Hasse derivative**, the several-variable form of
`Polynomial.hasseDeriv_coeff`. -/
theorem hasseDeriv_coeff (μ : σ →₀ ℕ) (P : MvPolynomial σ R) (n : σ →₀ ℕ) :
    (hasseDeriv μ P).coeff n
      = ((μ.prod fun j k ↦ (n j + k).choose k : ℕ) : R) * P.coeff (n + μ) := by
  classical
  rw [hasseDeriv_apply, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single (n + μ)]
  · rw [ite_eq_left (add_tsub_cancel_right n μ)]
    have h : (μ.prod fun j k ↦ ((n + μ) j).choose k) = μ.prod fun j k ↦ (n j + k).choose k :=
      Finsupp.prod_congr fun j _ ↦ by rw [Finsupp.add_apply]
    rw [h]
  · intro m _ hne
    by_cases h : m - μ = n
    · rw [ite_eq_left h]
      have hle : ¬ μ ≤ m := fun hle ↦ hne (by rw [← h, tsub_add_cancel_of_le hle])
      rw [prod_choose_eq_zero hle]
      simp
    · rw [ite_eq_right h]
  · intro h
    rw [notMem_support_iff.mp h]
    simp

/-- The zeroth Hasse derivative is the identity. -/
@[simp]
theorem hasseDeriv_zero : (hasseDeriv 0 : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) = .id := by
  ext P n
  simp [hasseDeriv_coeff]

/-- The zeroth Hasse derivative is the identity, applied form. -/
theorem hasseDeriv_zero_apply (P : MvPolynomial σ R) : hasseDeriv 0 P = P := by
  rw [hasseDeriv_zero]; rfl

/-! ### The composition law -/

/-- The binomial factors of two Hasse derivatives, recombined. This is the trinomial identity
`MvPolynomial.choose_add_mul_choose` one variable at a time, with all four products moved onto
the common index set `μ.support ∪ ν.support`. -/
theorem prod_choose_comp (μ ν n : σ →₀ ℕ) :
    (μ.prod fun j k ↦ (n j + k).choose k) * (ν.prod fun j k ↦ ((n + μ) j + k).choose k)
      = (μ.prod fun j k ↦ (k + ν j).choose k) * ((μ + ν).prod fun j k ↦ (n j + k).choose k) := by
  classical
  set s : Finset σ := μ.support ∪ ν.support with hs
  have h1 : (μ.prod fun j k ↦ (n j + k).choose k) = ∏ j ∈ s, (n j + μ j).choose (μ j) :=
    Finsupp.prod_of_support_subset _ Finset.subset_union_left _ (by simp)
  have h2 : (ν.prod fun j k ↦ ((n + μ) j + k).choose k)
      = ∏ j ∈ s, (n j + μ j + ν j).choose (ν j) :=
    Finsupp.prod_of_support_subset _ Finset.subset_union_right _ (by simp)
  have h3 : (μ.prod fun j k ↦ (k + ν j).choose k) = ∏ j ∈ s, (μ j + ν j).choose (μ j) :=
    Finsupp.prod_of_support_subset _ Finset.subset_union_left _ (by simp)
  have h4 : ((μ + ν).prod fun j k ↦ (n j + k).choose k)
      = ∏ j ∈ s, (n j + (μ j + ν j)).choose (μ j + ν j) :=
    Finsupp.prod_of_support_subset _
      (Finsupp.support_add.trans (Finset.union_subset_union subset_rfl subset_rfl)) _ (by simp)
  rw [h1, h2, h3, h4, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ choose_add_mul_choose (n j) (μ j) (ν j)

/-- **The composition law**, `∂_μ ∘ ∂_ν = (∏ j, (μ j + ν j).choose (μ j)) • ∂_(μ + ν)`, the
several-variable form of `Polynomial.hasseDeriv_comp`. The scalar is written as a `Finsupp.prod`
over `μ.support`, where the omitted factors are `(ν j).choose 0 = 1`. -/
theorem hasseDeriv_comp (μ ν : σ →₀ ℕ) (P : MvPolynomial σ R) :
    hasseDeriv μ (hasseDeriv ν P)
      = (μ.prod fun j k ↦ (k + ν j).choose k) • hasseDeriv (μ + ν) P := by
  ext n
  rw [coeff_smul, hasseDeriv_coeff, hasseDeriv_coeff, hasseDeriv_coeff, nsmul_eq_mul,
    ← add_assoc, ← mul_assoc, ← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul,
    prod_choose_comp μ ν n]

/-- **Hasse derivatives commute.** -/
theorem hasseDeriv_commute (μ ν : σ →₀ ℕ) (P : MvPolynomial σ R) :
    hasseDeriv μ (hasseDeriv ν P) = hasseDeriv ν (hasseDeriv μ P) := by
  classical
  have key : (μ.prod fun j k ↦ (k + ν j).choose k) = ν.prod fun j k ↦ (k + μ j).choose k := by
    set s : Finset σ := μ.support ∪ ν.support with hs
    have h1 : (μ.prod fun j k ↦ (k + ν j).choose k) = ∏ j ∈ s, (μ j + ν j).choose (μ j) :=
      Finsupp.prod_of_support_subset _ Finset.subset_union_left _ (by simp)
    have h2 : (ν.prod fun j k ↦ (k + μ j).choose k) = ∏ j ∈ s, (ν j + μ j).choose (ν j) :=
      Finsupp.prod_of_support_subset _ Finset.subset_union_right _ (by simp)
    rw [h1, h2]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [add_comm (ν j) (μ j), Nat.choose_symm_add]
  rw [hasseDeriv_comp, hasseDeriv_comp, add_comm ν μ, key]

/-- **The composition law is exact when the orders use disjoint variables**: every binomial
factor is then `k.choose k = 1`. -/
theorem hasseDeriv_comp_of_disjoint {μ ν : σ →₀ ℕ} (h : Disjoint μ.support ν.support)
    (P : MvPolynomial σ R) :
    hasseDeriv μ (hasseDeriv ν P) = hasseDeriv (μ + ν) P := by
  rw [hasseDeriv_comp]
  have : (μ.prod fun j k ↦ (k + ν j).choose k) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hν : ν j = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h hj)
    simp only [hν, add_zero, Nat.choose_self]
  rw [this, one_smul]

/-! ### One variable at a time -/

/-- The first Hasse derivative in one variable is the partial derivative. -/
theorem hasseDeriv_single_one (j : σ) (P : MvPolynomial σ R) :
    hasseDeriv (Finsupp.single j 1) P = pderiv j P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
      rw [hasseDeriv_monomial, pderiv_monomial]
      rw [Finsupp.prod_single_index (by simp)]
      rw [Nat.choose_one_right, mul_comm]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

/-- **`k ! • ∂_(single j k)` is the `k`-th iterate of `pderiv j`**, the several-variable form of
`Polynomial.factorial_smul_hasseDeriv`. -/
theorem factorial_smul_hasseDeriv_single (j : σ) (k : ℕ) (P : MvPolynomial σ R) :
    (k ! : ℕ) • hasseDeriv (Finsupp.single j k) P = (pderiv j)^[k] P := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ← ih, ← hasseDeriv_single_one, map_nsmul,
        hasseDeriv_comp, Finsupp.prod_single_index (by simp), Finsupp.single_eq_same,
        ← Finsupp.single_add, smul_smul, Nat.choose_one_right, Nat.factorial_succ,
        add_comm 1 k, Nat.mul_comm]

/-! ### Agreement with the one-variable Hasse derivative -/

/-- **Agreement with `Polynomial.hasseDeriv`** along `MvPolynomial.uniqueAlgEquiv`, the
identification of a polynomial ring in one variable with `R[X]`. -/
theorem uniqueAlgEquiv_hasseDeriv [Unique σ] (k : ℕ) (P : MvPolynomial σ R) :
    uniqueAlgEquiv R σ (hasseDeriv (Finsupp.single default k) P) =
      Polynomial.hasseDeriv k (uniqueAlgEquiv R σ P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
      rw [hasseDeriv_monomial, uniqueAlgEquiv_monomial, uniqueAlgEquiv_monomial,
        Polynomial.hasseDeriv_monomial, Finsupp.prod_single_index (by simp),
        Finsupp.tsub_apply, Finsupp.single_eq_same]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]

/-! ### Degrees -/

/-- A Hasse derivative of order `μ` drops the degree in the variable `j` by at least `μ j`. -/
theorem degreeOf_hasseDeriv_le (μ : σ →₀ ℕ) (P : MvPolynomial σ R) (j : σ) :
    (hasseDeriv μ P).degreeOf j ≤ P.degreeOf j - μ j := by
  classical
  rw [degreeOf_le_iff]
  intro m hm
  have hne : P.coeff (m + μ) ≠ 0 := by
    intro h
    rw [mem_support_iff, hasseDeriv_coeff, h, mul_zero] at hm
    exact hm rfl
  have := (degreeOf_le_iff).mp (le_refl (P.degreeOf j)) (m + μ) (mem_support_iff.mpr hne)
  rw [Finsupp.add_apply] at this
  omega

/-- A Hasse derivative of order `μ` drops the total degree by at least the degree of `μ`. -/
theorem totalDegree_hasseDeriv_le (μ : σ →₀ ℕ) (P : MvPolynomial σ R) :
    (hasseDeriv μ P).totalDegree ≤ P.totalDegree - μ.sum fun _ k ↦ k := by
  classical
  refine Finset.sup_le fun m hm ↦ ?_
  have hne : P.coeff (m + μ) ≠ 0 := by
    intro h
    rw [mem_support_iff, hasseDeriv_coeff, h, mul_zero] at hm
    exact hm rfl
  have hle : ((m + μ).sum fun _ k ↦ k) ≤ P.totalDegree :=
    le_totalDegree (mem_support_iff.mpr hne)
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at hle
  omega

/-! ### Acceptance criteria -/

/-- **Acceptance test: the value on a monomial is Bombieri–Gubler's (6.1).** -/
example (μ m : σ →₀ ℕ) (a : R) :
    hasseDeriv μ (monomial m a) = monomial (m - μ) ((μ.prod fun j k ↦ (m j).choose k : ℕ) * a) :=
  hasseDeriv_monomial μ m a

/-- **Acceptance test: the composition law.** -/
example (μ ν : σ →₀ ℕ) (P : MvPolynomial σ R) :
    hasseDeriv μ (hasseDeriv ν P)
      = (μ.prod fun j k ↦ (k + ν j).choose k) • hasseDeriv (μ + ν) P :=
  hasseDeriv_comp μ ν P

/-- **Rejection test: the iterated `pderiv` is not the Hasse derivative, and in characteristic
`p` it is not even a substitute.** Over `ZMod 2` the second Hasse derivative of `X ^ 2` is `1`
— so the index of `X ^ 2` at `0` is `2` and not `⊤` — while the second iterate of `pderiv`
vanishes. This is why Layer 2.3 is a valuation in every characteristic. -/
example : hasseDeriv (Finsupp.single () 2) ((X () : MvPolynomial Unit (ZMod 2)) ^ 2) = 1 := by
  rw [X_pow_eq_monomial, hasseDeriv_monomial, Finsupp.prod_single_index (by simp),
    Finsupp.single_eq_same, Nat.choose_self]
  simp

/-- **Rejection test**, the other half: `pderiv` already kills `X ^ 2` over `ZMod 2`, so every
iterate of it does. -/
example : pderiv () ((X () : MvPolynomial Unit (ZMod 2)) ^ 2) = 0 := by
  rw [X_pow_eq_monomial, pderiv_monomial, Finsupp.single_eq_same]
  simp only [cast_ofNat, one_mul, monomial_eq_zero]
  decide

end MvPolynomial

end
end
end Upstream43

-- Upstream file DiophantineApproximation/BoxMonomial.lean
section Upstream44
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# Polynomials of bounded partial degrees

Roth's auxiliary polynomial is bounded **one variable at a time**: `degreeOf j P ≤ d j`, not
`totalDegree P ≤ D`. Its coefficients therefore sit on the box `∏ j, {0, …, d j}` rather than on
the simplex of monomials of bounded total degree, and this file is the dictionary between the
two descriptions — the box analogue of `ArithmeticHeights/MonomialIndex.lean`, which does the
same work for the simplex.

The index type is `∀ j, Fin (d j + 1)`, so that its cardinality is `∏ j, (d j + 1)` by
`Fintype.card_pi` and no separate counting lemma is needed, and so that a vector indexed by it is
literally a multiplication table — which is what makes the height of a row of the condition
matrix a product of one-variable heights in
`DiophantineApproximation/MonomialHeight.lean`.

## Main results

* `MvPolynomial.boxMonomial`: the exponent named by a point of the box, and
  `MvPolynomial.boxMonomial_injective` and `MvPolynomial.exists_boxMonomial_eq`, which say it
  names each exponent of the box exactly once.
* `MvPolynomial.ofBox`: the polynomial named by a coefficient vector, with
  `MvPolynomial.coeff_ofBox`, `MvPolynomial.degreeOf_ofBox_le`, `MvPolynomial.ofBox_coeff` and
  `MvPolynomial.ofBox_injective`.
* `MvPolynomial.mulHeight_eq_mulHeight_coeff_box` and
  `MvPolynomial.absMulHeight_coeff_box`: the height of such a polynomial is the height of its
  coefficient vector on the box.
* `MvPolynomial.hasseDeriv_eq_zero_of_lt`: a Hasse derivative of an order that leaves the box in
  some variable vanishes — the reason the conditions imposed outside the box are free.

## Implementation notes

⚠ **The index type is a `Pi` type and not a subtype, and that is the whole point.** The obvious
choice, `{ν : σ →₀ ℕ // ∀ j, ν j ≤ d j}`, needs a separate `Fintype` instance, a separate
cardinality computation, and then an equivalence with `∀ j, Fin (d j + 1)` anyway before the
Segre relation `Height.mulHeight_fun_prod_eq` can be applied to a row. Naming the box by
`∀ j, Fin (d j + 1)` from the start removes all three, at the cost of one injection
`MvPolynomial.boxMonomial` into the exponents, which is what every statement here is about.

⚠ **`Fintype (∀ j, Fin (d j + 1))` needs `DecidableEq σ`**, so the variables carry it from
`MvPolynomial.ofBox` on; the statements about `MvPolynomial.boxMonomial` alone do not.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Lemma 6.3.4.

This is part of Layer 2.6 of the `DiophantineApproximation` roadmap.
-/

section

open Finsupp

noncomputable section

namespace MvPolynomial

/-! ### The exponents of the box -/

section Monomials

variable {σ : Type*} [Fintype σ] {d : σ → ℕ}

/-- **The exponent named by a point of the box** `∀ j, Fin (d j + 1)`. -/
def boxMonomial (d : σ → ℕ) (I : ∀ j, Fin (d j + 1)) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j ↦ (I j : ℕ)

@[simp]
theorem boxMonomial_apply (d : σ → ℕ) (I : ∀ j, Fin (d j + 1)) (j : σ) :
    boxMonomial d I j = (I j : ℕ) := rfl

/-- Every exponent named by the box lies in the box. -/
theorem boxMonomial_le (d : σ → ℕ) (I : ∀ j, Fin (d j + 1)) (j : σ) :
    boxMonomial d I j ≤ d j := by
  simpa using Nat.lt_succ_iff.mp (I j).isLt

/-- Distinct points of the box name distinct exponents. -/
theorem boxMonomial_injective : Function.Injective (boxMonomial d) := by
  intro I J h
  funext j
  exact Fin.ext (by simpa using congrFun (congrArg (⇑) h) j)

/-- Every exponent of the box is named by the box. -/
theorem exists_boxMonomial_eq {ν : σ →₀ ℕ} (h : ∀ j, ν j ≤ d j) :
    ∃ I : ∀ j, Fin (d j + 1), boxMonomial d I = ν := by
  refine ⟨fun j ↦ ⟨ν j, Nat.lt_succ_of_le (h j)⟩, ?_⟩
  ext j
  simp

/-- The support of a polynomial with the partial degrees of the box is named by the box. -/
theorem mem_range_boxMonomial_of_mem_support {R : Type*} [CommSemiring R] {P : MvPolynomial σ R}
    (hP : ∀ j, P.degreeOf j ≤ d j) {ν : σ →₀ ℕ} (hν : ν ∈ P.support) :
    ν ∈ Set.range (boxMonomial d) :=
  exists_boxMonomial_eq fun j ↦ le_trans (degreeOf_le_iff.mp le_rfl ν hν) (hP j)

omit [Fintype σ] in
/-- **A Hasse derivative of an order that leaves the box vanishes** on a polynomial of bounded
partial degrees: the binomial factor `(m j).choose (μ j)` of `MvPolynomial.hasseDeriv_monomial`
is zero at every monomial `m` that occurs. -/
theorem hasseDeriv_eq_zero_of_lt {R : Type*} [CommSemiring R] {P : MvPolynomial σ R} {j : σ}
    {μ : σ →₀ ℕ} (h : P.degreeOf j < μ j) : hasseDeriv μ P = 0 := by
  classical
  rw [hasseDeriv_apply]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hmj : m j < μ j := lt_of_le_of_lt (degreeOf_le_iff.mp le_rfl m hm) h
  rw [prod_choose_eq_zero (fun hle ↦ absurd (hle j) (by omega))]
  simp

end Monomials

/-! ### The coefficient vector of a polynomial with bounded partial degrees -/

section OfBox

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {K : Type*} [Field K] {d : σ → ℕ}

/-- **The polynomial named by a coefficient vector on the box.** -/
def ofBox (d : σ → ℕ) : ((∀ j, Fin (d j + 1)) → K) →ₗ[K] MvPolynomial σ K :=
  ∑ I : (∀ j, Fin (d j + 1)), (monomial (boxMonomial d I)).comp (LinearMap.proj I)

/-- `MvPolynomial.ofBox` as a sum of monomials. -/
theorem ofBox_apply (x : (∀ j, Fin (d j + 1)) → K) :
    ofBox d x = ∑ I : (∀ j, Fin (d j + 1)), monomial (boxMonomial d I) (x I) := by
  simp [ofBox, LinearMap.sum_apply]

@[simp]
theorem coeff_ofBox (x : (∀ j, Fin (d j + 1)) → K) (I : ∀ j, Fin (d j + 1)) :
    (ofBox d x).coeff (boxMonomial d I) = x I := by
  classical
  rw [ofBox_apply, MvPolynomial.coeff_sum, Finset.sum_eq_single I ?_ (by simp)]
  · simp [coeff_monomial]
  · intro J _ hJ
    rw [coeff_monomial]
    exact ite_eq_right fun h ↦ absurd (boxMonomial_injective h) hJ

/-- Outside the box the polynomial named by a coefficient vector has no coefficients. -/
theorem coeff_ofBox_of_not_le (x : (∀ j, Fin (d j + 1)) → K) {ν : σ →₀ ℕ}
    (hν : ¬ ∀ j, ν j ≤ d j) : (ofBox d x).coeff ν = 0 := by
  classical
  rw [ofBox_apply, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun I _ ↦ ?_
  have hne : boxMonomial d I ≠ ν := fun h ↦ hν (h ▸ boxMonomial_le d I)
  simp [coeff_monomial, hne]

/-- The polynomial named by a coefficient vector on the box has the partial degrees of the box. -/
theorem degreeOf_ofBox_le (x : (∀ j, Fin (d j + 1)) → K) (j : σ) :
    (ofBox d x).degreeOf j ≤ d j := by
  rw [degreeOf_le_iff]
  intro ν hν
  by_contra h
  exact (mem_support_iff.mp hν) (coeff_ofBox_of_not_le x fun hle ↦ h (hle j))

/-- A polynomial with the partial degrees of the box is the one named by its own coefficient
vector. -/
theorem ofBox_coeff (P : MvPolynomial σ K) (hP : ∀ j, P.degreeOf j ≤ d j) :
    ofBox d (fun I ↦ P.coeff (boxMonomial d I)) = P := by
  refine MvPolynomial.ext _ _ fun ν ↦ ?_
  by_cases hν : ∀ j, ν j ≤ d j
  · obtain ⟨I, rfl⟩ := exists_boxMonomial_eq hν
    exact coeff_ofBox _ I
  · rw [coeff_ofBox_of_not_le _ hν]
    by_contra h
    exact hν fun j ↦
      le_trans (degreeOf_le_iff.mp le_rfl ν (mem_support_iff.mpr (Ne.symm h))) (hP j)

/-- Distinct coefficient vectors name distinct polynomials. -/
theorem ofBox_injective : Function.Injective (ofBox (K := K) (σ := σ) d) := by
  intro x y h
  funext I
  rw [← coeff_ofBox x I, h, coeff_ofBox]

end OfBox

/-! ### The row of a condition -/

section Row

variable {σ : Type*} [Fintype σ] {R : Type*} [CommSemiring R]

/-- **The row of the condition matrix** attached to the Hasse derivative of order `μ` at `α`:
the linear form in the coefficients of a polynomial of the box whose vanishing says that
`∂_μ P` vanishes at `α`. -/
def hasseDerivRow (d : σ → ℕ) (α : σ → R) (μ : σ →₀ ℕ) : (∀ j, Fin (d j + 1)) → R :=
  fun I ↦ ((μ.prod fun j k ↦ (I j : ℕ).choose k : ℕ) : R) * ∏ j, α j ^ ((I j : ℕ) - μ j)

/-- **The row is a multiplication table** over the variables: both the binomial factor and the
monomial factor are products over `σ`. -/
theorem hasseDerivRow_eq_prod (d : σ → ℕ) (α : σ → R) (μ : σ →₀ ℕ) (I : ∀ j, Fin (d j + 1)) :
    hasseDerivRow d α μ I
      = ∏ j, (((I j : ℕ).choose (μ j) : ℕ) : R) * α j ^ ((I j : ℕ) - μ j) := by
  classical
  rw [hasseDerivRow, Finset.prod_mul_distrib]
  congr 1
  rw [← Nat.cast_prod]
  congr 1
  exact Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp)

end Row

/-! ### The height of a polynomial with bounded partial degrees -/

section Height

variable {σ : Type*} [Fintype σ] {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
  {d : σ → ℕ}

/-- **The height of a polynomial with the partial degrees of the box is the height of its
coefficient vector** on the box. -/
theorem mulHeight_eq_mulHeight_coeff_box (P : MvPolynomial σ K) (hP : ∀ j, P.degreeOf j ≤ d j) :
    P.mulHeight = Height.mulHeight fun I : (∀ j, Fin (d j + 1)) ↦ P.coeff (boxMonomial d I) :=
  Finsupp.mulHeight_eq_mulHeight_comp _ (boxMonomial d) boxMonomial_injective
    fun _ ha ↦ mem_range_boxMonomial_of_mem_support hP ha

end Height

section Absolute

variable {σ : Type*} [Fintype σ] {K : Type*} [Field K] [NumberField K] {d : σ → ℕ}

/-- The absolute form of `MvPolynomial.mulHeight_eq_mulHeight_coeff_box`: the translation Layer
2.6 makes between the vector Siegel's lemma produces and the polynomial the milestone is
about. -/
theorem absMulHeight_coeff_box (P : MvPolynomial σ K) (hP : ∀ j, P.degreeOf j ≤ d j) :
    NumberField.absMulHeight (fun I : (∀ j, Fin (d j + 1)) ↦ P.coeff (boxMonomial d I))
      = P.mulHeight ^ ((Module.finrank ℚ K : ℝ))⁻¹ := by
  rw [NumberField.absMulHeight_eq, mulHeight_eq_mulHeight_coeff_box P hP]

end Absolute

/-! ### Acceptance criteria -/

section Acceptance

/-- **Acceptance test: the box has `∏ j, (d j + 1)` monomials**, which is what makes the
coefficient count of Lemma 6.3.4 a product and not a binomial coefficient. -/
example {σ : Type*} [Fintype σ] [DecidableEq σ] (d : σ → ℕ) :
    Fintype.card (∀ j, Fin (d j + 1)) = ∏ j, (d j + 1) := by simp

/-- **Acceptance test: at order `0` the row is the tuple of monomials at `α`**, so that the
condition of order `0` is the vanishing of `P` at `α` itself. -/
example {σ : Type*} [Fintype σ] {R : Type*} [CommSemiring R] (d : σ → ℕ) (α : σ → R)
    (I : ∀ j, Fin (d j + 1)) : hasseDerivRow d α 0 I = ∏ j, α j ^ (I j : ℕ) := by
  simp [hasseDerivRow]

/-- **Rejection test: `MvPolynomial.hasseDeriv_eq_zero_of_lt` needs the strict inequality.** At
`μ j = degreeOf j P` the derivative survives: `∂_(X 0) (X 0) = 1`. -/
example : hasseDeriv (Finsupp.single (0 : Fin 1) 1) (X 0 : MvPolynomial (Fin 1) ℚ) = 1 := by
  rw [X, hasseDeriv_monomial]
  simp

end Acceptance

end MvPolynomial

end

end
end Upstream44

-- Upstream file DiophantineApproximation/CountingVolume.lean
section Upstream45
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/







/-!
# Counting and volume

Three elementary estimates, all needed with explicit constants, behind the auxiliary polynomial
of Roth's theorem and of the Subspace Theorem. Write `𝒱_m(t)` for the part of the unit cube below
a hyperplane, `{x ∈ [0,1]^m | ∑ j, x j ≤ t}`, and `V_m(t)` for its volume.

*Lattice points.* For `d : Fin m → ℕ` with every `d j` positive, the number of `i : Fin m → ℕ`
with `i j ≤ d j` and `∑ j, i j / d j ≤ t` lies between `V_m(t) ∏ j, d j` and
`V_m(t) (1 + max 1 t⁻¹ ∑ j, 1 / d j) ^ m ∏ j, d j`. This is the count of linear conditions the
auxiliary polynomial of Bombieri–Gubler's Lemma 6.3.4 has to satisfy.

*The tail.* `V_m((1/2 - ε) m) ≤ exp (-6 m ε²)`.

*The multihomogeneous tail.* For a fixed coordinate of each of `m` blocks of `n + 1` variables,
the proportion of exponent tuples whose weighted sum is below `m / (n + 1) - m η` is at most
`exp (-(n+1)(n+2) η² m / 4)`.

All three rest on one **exponential-moment estimate**,
`MeasureTheory.setIntegral_prod_le_exp_mul_pow`: for a nonnegative weight `g` on the line,
`∫_{∑ x j ≤ s} ∏ j, g (x j) ≤ exp (λ s) (∫ exp (-λ x) g x) ^ m`. The two tails are that lemma at
two weights — the indicator of `[0, 1]`, and the density `n (1 - x) ^ (n - 1)` of one coordinate
of a point taken uniformly in the standard `n`-simplex — and each needs exactly one pointwise
inequality about `exp` to finish.

The file imports no number theory.

## Main results

* `MeasureTheory.cubeSimplex` and `MeasureTheory.cubeSimplexVolume`: the region and `V_m(t)`.
* `MeasureTheory.cubeSimplexVolume_mul_prod_le_card` and
  `MeasureTheory.card_latticePoints_le`: **the lattice-point comparison**, both directions.
* `MeasureTheory.setIntegral_prod_le_exp_mul_pow`: **the Chernoff bound**, the one lemma the two
  tails share.
* `MeasureTheory.cubeSimplexVolume_le_exp_neg`: **the tail**, `V_m((1/2-ε)m) ≤ exp (-6 m ε²)`.
* `MeasureTheory.setIntegral_prod_simplexCoordDensity_le_exp`: **the multihomogeneous tail**.
* `Real.sinh_le_mul_exp_sq_div_six` and `Real.exp_neg_le_one_sub_add_sq_div_two`: the two
  pointwise bounds on `exp` that the two tails turn on, and
  `Nat.six_pow_mul_factorial_le` for the first.
* `MeasureTheory.simplexCoordDensity` and `MeasureTheory.integral_simplexCoordDensity`: the
  density, and the fact that it is a probability density — which is what makes the third
  estimate a statement about a proportion.

## Implementation notes

⚠ **The two tails are the same lemma at two weights.** The milestone said "one exponential-moment
estimate each"; it is one estimate for both, and what separates them is a pointwise bound on
`exp` — `sinh u ≤ u exp (u²/6)` for the uniform weight, `exp (-u) ≤ 1 - u + u²/2` for the simplex
weight. The first is the termwise comparison `6 ^ k * k ! ≤ (2k+1)!`, sharp at `k = 1`, which is
where the `6` in `exp (-6 m ε²)` comes from.

⚠ **Every restriction the book puts on the parameters is an artefact of its proof.** Lemma 6.3.5
assumes `ε ≤ 1/2` and (7.24)–(7.25) assume `0 < λ ≤ n + 4` and `η ≤ 2/(n+1)`; none of the three is
needed. The first is vacuous — beyond `ε = 1/2` the region is empty — and the other two are the
price of the book's argument, which truncates the alternating series `∑ (-λ)^k / (n+k)!` after
three terms and so has to pair off the tail. The pointwise inequality
`exp (-u) ≤ 1 - u + u²/2` gives the same three terms for **every** `u ≥ 0`, and it follows in
three lines from Mathlib's `Real.quadratic_le_exp_of_nonneg` and the identity
`(1 + u + u²/2)(1 - u + u²/2) = 1 + u⁴/4`.

⚠ **The multihomogeneous tail is stated as a proportion, not as a volume.** The book's `V` is an
`m n`-dimensional volume, which it reduces in the very next display to an integral over `[0,1]^m`
against the density of one simplex coordinate; that reduction is the volume `r ^ k / k !` of a
simplex, which Mathlib does not have. Against the *normalised* density `n (1 - x)^(n-1)` the
factor `V₀ = (n !)^(-m)` cancels from both sides of the book's `V / V₀`, and what is left is
literally the proportion the milestone asks for.

⚠ **Only the upper lattice-point bound needs `t > 0`, and it needs it.** At `t = 0` the origin is
always an admissible lattice point while `V_m(0) = 0`, so the bound fails; the acceptance criteria
below record this. The lower bound holds at every `t`, with no hypothesis beyond `0 < d j`.

⚠ **Both lattice-point bounds are one covering argument.** Attach to each admissible `i` the
half-open box `∏ j, [i j / d j, (i j + 1) / d j)`. Rounding each coordinate of a point of `𝒱_m(t)`
down lands in such a box, which gives the lower bound with no disjointness needed; and the boxes,
which are disjoint, fit inside `(1 + ρ) 𝒱_m(t)` for `ρ = max 1 t⁻¹ ∑ j, 1/d j`, which gives the
upper bound from `Measure.addHaar_smul` alone.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
6.3.3 and the counting inside the proof of Lemma 6.3.4, Lemma 6.3.5, and (7.23)–(7.25).

This is Layer 2.5 of the `DiophantineApproximation` roadmap.
-/
section

noncomputable section

open Set
open scoped Pointwise ENNReal Nat

namespace Nat

/-- `6 ^ k * k ! ≤ (2 k + 1)!`: the termwise comparison between the series of `sinh` and the
series of `exp (u ^ 2 / 6)`. -/
theorem six_pow_mul_factorial_le (k : ℕ) : 6 ^ k * k ! ≤ (2 * k + 1)! := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 : 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 := by ring
    rw [e1, Nat.factorial_succ, Nat.factorial_succ, pow_succ, Nat.factorial_succ]
    calc 6 ^ k * 6 * ((k + 1) * k !)
        = 6 * (k + 1) * (6 ^ k * k !) := by ring
      _ ≤ (2 * k + 1 + 1 + 1) * (2 * k + 1 + 1) * (2 * k + 1)! :=
          Nat.mul_le_mul (by nlinarith) ih
      _ = (2 * k + 1 + 1 + 1) * ((2 * k + 1 + 1) * (2 * k + 1)!) := by ring

end Nat

namespace Real

/-- **`sinh u ≤ u exp (u ² / 6)`** for `u ≥ 0`. Comparing the two power series term by term,
this is `6 ^ k * k ! ≤ (2 k + 1)!`. -/
theorem sinh_le_mul_exp_sq_div_six {u : ℝ} (hu : 0 ≤ u) : sinh u ≤ u * exp (u ^ 2 / 6) := by
  have hexp : ∀ v : ℝ, HasSum (fun n : ℕ ↦ v ^ n / n !) (exp v) := fun v ↦ by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp v
  have hAB : HasSum (fun n : ℕ ↦ (u ^ n / (n ! : ℝ) - (-u) ^ n / (n ! : ℝ)) / 2) (sinh u) := by
    rw [Real.sinh_eq]; exact ((hexp u).sub (hexp (-u))).div_const 2
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b h ↦ by
    dsimp only at h; omega
  have hzero : ∀ n ∉ Set.range (fun k : ℕ ↦ 2 * k + 1),
      (u ^ n / (n ! : ℝ) - (-u) ^ n / (n ! : ℝ)) / 2 = 0 := by
    intro n hn
    have hn' : Even n := by
      rcases Nat.even_or_odd n with h | h
      · exact h
      · obtain ⟨k, hk⟩ := h
        exact absurd (⟨k, by dsimp only; omega⟩ : n ∈ Set.range (fun k : ℕ ↦ 2 * k + 1)) hn
    rw [hn'.neg_pow]
    ring
  rw [← hinj.hasSum_iff hzero] at hAB
  have hodd : HasSum (fun k : ℕ ↦ u ^ (2 * k + 1) / ((2 * k + 1)! : ℝ)) (sinh u) := by
    refine hAB.congr_fun fun k ↦ ?_
    have : Odd (2 * k + 1) := ⟨k, by ring⟩
    simp only [Function.comp_apply, this.neg_pow]
    ring
  have hC : HasSum (fun k : ℕ ↦ u * ((u ^ 2 / 6) ^ k / (k ! : ℝ))) (u * exp (u ^ 2 / 6)) :=
    (hexp (u ^ 2 / 6)).mul_left u
  refine hasSum_le (fun k ↦ ?_) hodd hC
  have h1 : u * ((u ^ 2 / 6) ^ k / (k ! : ℝ)) = u ^ (2 * k + 1) / (6 ^ k * (k ! : ℝ)) := by
    rw [div_pow, ← pow_mul]
    field_simp
    ring
  have h2 : ((6 ^ k * k ! : ℕ) : ℝ) ≤ (((2 * k + 1)! : ℕ) : ℝ) := by
    exact_mod_cast Nat.six_pow_mul_factorial_le k
  push_cast at h2
  rw [h1]
  gcongr

/-- `exp (-u) ≤ 1 - u + u ² / 2` for `u ≥ 0`. From `Real.quadratic_le_exp_of_nonneg` and the
identity `(1 + u + u²/2) (1 - u + u²/2) = 1 + u⁴/4`. -/
theorem exp_neg_le_one_sub_add_sq_div_two {u : ℝ} (hu : 0 ≤ u) :
    exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have hq : 1 + u + u ^ 2 / 2 ≤ exp u := quadratic_le_exp_of_nonneg hu
  have hpos : (0 : ℝ) < 1 - u + u ^ 2 / 2 := by nlinarith [sq_nonneg (u - 1)]
  have key : 1 ≤ exp u * (1 - u + u ^ 2 / 2) := by
    have h3 := mul_le_mul_of_nonneg_right hq hpos.le
    rw [show (1 + u + u ^ 2 / 2) * (1 - u + u ^ 2 / 2) = 1 + u ^ 4 / 4 by ring] at h3
    nlinarith [pow_nonneg hu 4]
  have he : (0 : ℝ) < exp u := exp_pos u
  have h2 : exp (-u) * exp u = 1 := by rw [← exp_add]; simp
  nlinarith [key, h2, he]

/-- **The exponential moment of the uniform distribution on `[0, 1]`**:
`(1 - exp (-λ)) / λ ≤ exp (-λ/2 + λ²/24)`. This is the whole analytic content of the tail
estimate; `λ = 12 ε` turns it into `exp (-6 m ε²)`. -/
theorem one_sub_exp_neg_div_le_exp {lam : ℝ} (hlam : 0 < lam) :
    (1 - exp (-lam)) / lam ≤ exp (-(lam / 2) + lam ^ 2 / 24) := by
  have h := sinh_le_mul_exp_sq_div_six (u := lam / 2) (by linarith)
  rw [Real.sinh_eq, show (lam / 2) ^ 2 / 6 = lam ^ 2 / 24 by ring] at h
  have h2 : exp (lam / 2) - exp (-(lam / 2)) ≤ lam * exp (lam ^ 2 / 24) := by linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (exp_pos (-(lam / 2))).le
  have e1 : (exp (lam / 2) - exp (-(lam / 2))) * exp (-(lam / 2)) = 1 - exp (-lam) := by
    rw [sub_mul, ← exp_add, ← exp_add, show lam / 2 + -(lam / 2) = 0 by ring,
      show -(lam / 2) + -(lam / 2) = -lam by ring, exp_zero]
  have e2 : lam * exp (lam ^ 2 / 24) * exp (-(lam / 2))
      = lam * exp (-(lam / 2) + lam ^ 2 / 24) := by
    rw [mul_assoc, ← exp_add, add_comm]
  rw [e1, e2] at h3
  rwa [div_le_iff₀ hlam, mul_comm]

end Real

namespace MeasureTheory

/-! ### The region and its volume -/

variable {m : ℕ}

/-- The part of the unit cube below the hyperplane `∑ x j = t`, Bombieri–Gubler's `𝒱_m(t)`. -/
def cubeSimplex (m : ℕ) (t : ℝ) : Set (Fin m → ℝ) :=
  (univ.pi fun _ ↦ Icc (0 : ℝ) 1) ∩ {x | ∑ j, x j ≤ t}

/-- The volume `V_m(t)` of `MeasureTheory.cubeSimplex`. -/
def cubeSimplexVolume (m : ℕ) (t : ℝ) : ℝ := (volume (cubeSimplex m t)).toReal

theorem mem_cubeSimplex {t : ℝ} {x : Fin m → ℝ} :
    x ∈ cubeSimplex m t ↔ (∀ j, x j ∈ Icc (0 : ℝ) 1) ∧ ∑ j, x j ≤ t := by
  simp [cubeSimplex, Pi.le_def, forall_and]

theorem measurableSet_cubeSimplex (m : ℕ) (t : ℝ) : MeasurableSet (cubeSimplex m t) :=
  (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).inter
    (measurableSet_le (by fun_prop) measurable_const)

/-- The unit cube has volume one. -/
theorem volume_unitCube (m : ℕ) : volume (univ.pi fun _ : Fin m ↦ Icc (0 : ℝ) 1) = 1 := by
  rw [volume_pi_pi]
  simp

theorem cubeSimplex_subset_unitCube (m : ℕ) (t : ℝ) :
    cubeSimplex m t ⊆ univ.pi fun _ ↦ Icc (0 : ℝ) 1 := inter_subset_left

theorem volume_cubeSimplex_ne_top (m : ℕ) (t : ℝ) : volume (cubeSimplex m t) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
    (measure_mono (cubeSimplex_subset_unitCube m t))

theorem cubeSimplexVolume_nonneg (m : ℕ) (t : ℝ) : 0 ≤ cubeSimplexVolume m t :=
  ENNReal.toReal_nonneg

theorem cubeSimplexVolume_le_one (m : ℕ) (t : ℝ) : cubeSimplexVolume m t ≤ 1 := by
  rw [cubeSimplexVolume, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top
    ((measure_mono (cubeSimplex_subset_unitCube m t)).trans_eq (volume_unitCube m))

/-- **The region has positive volume as soon as `t` is positive**: it contains the cube of side
`min 1 (t / m)`, which is nondegenerate. This is what makes the hypothesis
`r * ∑ k, V_m (t k) < 1` of Layer 2.6 a genuine restriction on the number of points. -/
theorem cubeSimplexVolume_pos (m : ℕ) {t : ℝ} (ht : 0 < t) : 0 < cubeSimplexVolume m t := by
  set c : ℝ := min 1 (t / m) with hcdef
  have hc0 : 0 ≤ c := le_min zero_le_one (by positivity)
  have hsub : (univ.pi fun _ : Fin m ↦ Icc (0 : ℝ) c) ⊆ cubeSimplex m t := by
    intro x hx
    simp only [mem_univ_pi, mem_Icc] at hx
    refine mem_cubeSimplex.mpr ⟨fun j ↦ ⟨(hx j).1, (hx j).2.trans (min_le_left _ _)⟩, ?_⟩
    have hle : ∑ j, x j ≤ (m : ℝ) * c := by
      calc ∑ j, x j ≤ ∑ _j : Fin m, c := Finset.sum_le_sum fun j _ ↦ (hx j).2
        _ = (m : ℝ) * c := by simp
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact ht.le
    · have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
      have : (m : ℝ) * c ≤ t := by
        have : c ≤ t / m := min_le_right _ _
        calc (m : ℝ) * c ≤ (m : ℝ) * (t / m) := by nlinarith
          _ = t := by field_simp
      linarith
  have hvol : volume (univ.pi fun _ : Fin m ↦ Icc (0 : ℝ) c) = ENNReal.ofReal c ^ m := by
    rw [volume_pi_pi]
    simp [Real.volume_Icc]
  have hne : (ENNReal.ofReal c) ^ m ≠ 0 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · refine pow_ne_zero _ ?_
      have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le, hcdef]
      exact lt_min zero_lt_one (by positivity)
  rw [cubeSimplexVolume, ENNReal.toReal_pos_iff]
  refine ⟨lt_of_lt_of_le (pos_iff_ne_zero.mpr ?_) (measure_mono hsub),
    lt_top_iff_ne_top.mpr (volume_cubeSimplex_ne_top m t)⟩
  rw [hvol]
  exact hne

/-- The region is star-shaped about the origin: `c • 𝒱_m(t) ⊆ 𝒱_m(ct)` for `0 ≤ c ≤ 1`. -/
theorem smul_cubeSimplex_subset {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (m : ℕ) (t : ℝ) :
    c • cubeSimplex m t ⊆ cubeSimplex m (c * t) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_cubeSimplex] at hx ⊢
  simp only [Pi.smul_apply, smul_eq_mul]
  refine ⟨fun j ↦ ⟨by nlinarith [(hx.1 j).1], by nlinarith [(hx.1 j).1, (hx.1 j).2]⟩, ?_⟩
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hx.2 hc0

/-- The volume of the region shrinks by at most `c ^ m` when `t` is shrunk by `c ≤ 1`. -/
theorem pow_mul_cubeSimplexVolume_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (m : ℕ) (t : ℝ) :
    c ^ m * cubeSimplexVolume m t ≤ cubeSimplexVolume m (c * t) := by
  have hsm : volume (c • cubeSimplex m t) = ENNReal.ofReal (c ^ m) * volume (cubeSimplex m t) := by
    rw [Measure.addHaar_smul]
    simp [abs_of_nonneg (pow_nonneg hc0 m)]
  have hle : volume (c • cubeSimplex m t) ≤ volume (cubeSimplex m (c * t)) :=
    measure_mono (smul_cubeSimplex_subset hc0 hc1 m t)
  rw [hsm] at hle
  have := ENNReal.toReal_mono (volume_cubeSimplex_ne_top m (c * t)) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hc0 m)] at this

/-! ### Lattice points -/

/-- The lattice points `i` of the box `∏ j, [0, d j]` with `∑ j, i j / d j ≤ t`: the conditions
that Bombieri–Gubler's auxiliary polynomial has to satisfy. -/
def latticePoints (d : Fin m → ℕ) (t : ℝ) : Finset (Fin m → ℕ) :=
  {i ∈ Fintype.piFinset fun j ↦ Finset.range (d j + 1) | ∑ j, (i j : ℝ) / (d j : ℝ) ≤ t}

@[simp] theorem mem_latticePoints {d : Fin m → ℕ} {t : ℝ} {i : Fin m → ℕ} :
    i ∈ latticePoints d t ↔ (∀ j, i j ≤ d j) ∧ ∑ j, (i j : ℝ) / (d j : ℝ) ≤ t := by
  simp [latticePoints]

/-- The half-open box of side `1 / d j` attached to a lattice point. -/
def latticeBox (d : Fin m → ℕ) (i : Fin m → ℕ) : Set (Fin m → ℝ) :=
  univ.pi fun j ↦ Ico ((i j : ℝ) / (d j : ℝ)) (((i j : ℝ) + 1) / (d j : ℝ))

theorem mem_latticeBox_iff {d : Fin m → ℕ} (hd : ∀ j, 0 < d j) {i : Fin m → ℕ} {x : Fin m → ℝ} :
    x ∈ latticeBox d i ↔ ∀ j, (i j : ℝ) ≤ x j * d j ∧ x j * d j < (i j : ℝ) + 1 := by
  have hpos : ∀ j, (0 : ℝ) < d j := fun j ↦ by exact_mod_cast hd j
  simp only [latticeBox, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ico,
    div_le_iff₀ (hpos _), lt_div_iff₀ (hpos _)]

/-- A point lies in at most one of the boxes: the box determines the lattice point. -/
theorem eq_of_mem_latticeBox {d : Fin m → ℕ} (hd : ∀ j, 0 < d j) {i i' : Fin m → ℕ}
    {x : Fin m → ℝ} (h : x ∈ latticeBox d i) (h' : x ∈ latticeBox d i') : i = i' := by
  rw [mem_latticeBox_iff hd] at h h'
  funext j
  have h1 : (i j : ℝ) < (i' j : ℝ) + 1 := lt_of_le_of_lt (h j).1 (h' j).2
  have h2 : (i' j : ℝ) < (i j : ℝ) + 1 := lt_of_le_of_lt (h' j).1 (h j).2
  have h1' : i j < i' j + 1 := by exact_mod_cast h1
  have h2' : i' j < i j + 1 := by exact_mod_cast h2
  omega

/-- The boxes attached to distinct lattice points are disjoint. -/
theorem pairwiseDisjoint_latticeBox {d : Fin m → ℕ} (hd : ∀ j, 0 < d j) (s : Set (Fin m → ℕ)) :
    s.PairwiseDisjoint (latticeBox d) := fun i _ i' _ hne ↦ by
  rw [Function.onFun, Set.disjoint_left]
  exact fun x hx hx' ↦ hne (eq_of_mem_latticeBox hd hx hx')

theorem volume_latticeBox {d : Fin m → ℕ} (hd : ∀ j, 0 < d j) (i : Fin m → ℕ) :
    volume (latticeBox d i) = ENNReal.ofReal (∏ j, (d j : ℝ))⁻¹ := by
  have hpos : ∀ j, (0 : ℝ) < d j := fun j ↦ by exact_mod_cast hd j
  rw [latticeBox, volume_pi_pi]
  have : ∀ j : Fin m, volume (Ico ((i j : ℝ) / (d j : ℝ)) (((i j : ℝ) + 1) / (d j : ℝ)))
      = ENNReal.ofReal ((d j : ℝ))⁻¹ := by
    intro j
    rw [Real.volume_Ico, div_sub_div_same, add_sub_cancel_left, one_div]
  rw [Finset.prod_congr rfl fun j _ ↦ this j, ← ENNReal.ofReal_prod_of_nonneg
    (fun j _ ↦ by positivity), ← Finset.prod_inv_distrib]

theorem measurableSet_latticeBox (d : Fin m → ℕ) (i : Fin m → ℕ) :
    MeasurableSet (latticeBox d i) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

/-- Rounding each coordinate down lands in a box attached to an admissible lattice point: the
boxes cover the region. -/
theorem cubeSimplex_subset_iUnion_latticeBox {d : Fin m → ℕ} (hd : ∀ j, 0 < d j) (t : ℝ) :
    cubeSimplex m t ⊆ ⋃ i ∈ latticePoints d t, latticeBox d i := by
  have hpos : ∀ j, (0 : ℝ) < d j := fun j ↦ by exact_mod_cast hd j
  intro x hx
  rw [mem_cubeSimplex] at hx
  have hxnn : ∀ j, (0 : ℝ) ≤ x j * d j := fun j ↦ mul_nonneg (hx.1 j).1 (hpos j).le
  have hle : ∀ j, ((⌊x j * d j⌋₊ : ℕ) : ℝ) ≤ x j * d j := fun j ↦ Nat.floor_le (hxnn j)
  have hlt : ∀ j, x j * d j < ((⌊x j * d j⌋₊ : ℕ) : ℝ) + 1 := fun j ↦ Nat.lt_floor_add_one _
  have hdiv : ∀ j, ((⌊x j * d j⌋₊ : ℕ) : ℝ) / (d j : ℝ) ≤ x j := fun j ↦
    (div_le_iff₀ (hpos j)).2 (hle j)
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨fun j ↦ ⌊x j * d j⌋₊, ?_, (mem_latticeBox_iff hd).2 fun j ↦ ⟨hle j, hlt j⟩⟩
  · refine mem_latticePoints.2 ⟨fun j ↦ ?_, ?_⟩
    · have : x j * d j ≤ (d j : ℝ) := by nlinarith [(hx.1 j).2, hpos j]
      simpa using Nat.floor_mono this
    · exact le_trans (Finset.sum_le_sum fun j _ ↦ hdiv j) hx.2

/-- **Lattice points, the lower bound** (Bombieri–Gubler 6.3.4): at least `V_m(t) ∏ d j` lattice
points of the box `∏ j, [0, d j]` satisfy `∑ j, i j / d j ≤ t`. -/
theorem cubeSimplexVolume_mul_prod_le_card {d : Fin m → ℕ} (hd : ∀ j, 0 < d j) (t : ℝ) :
    cubeSimplexVolume m t * ∏ j, (d j : ℝ) ≤ ((latticePoints d t).card : ℝ) := by
  have hpos : ∀ j, (0 : ℝ) < d j := fun j ↦ by exact_mod_cast hd j
  have hprod : (0 : ℝ) < ∏ j, (d j : ℝ) := Finset.prod_pos fun j _ ↦ hpos j
  have key : volume (cubeSimplex m t)
      ≤ ((latticePoints d t).card : ℝ≥0∞) * ENNReal.ofReal (∏ j, (d j : ℝ))⁻¹ := by
    refine (measure_mono (cubeSimplex_subset_iUnion_latticeBox hd t)).trans ?_
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [Finset.sum_congr rfl fun i _ ↦ volume_latticeBox hd i, Finset.sum_const, nsmul_eq_mul]
  have key' := ENNReal.toReal_mono (by finiteness) key
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)] at key'
  rw [← le_div_iff₀ hprod, div_eq_mul_inv]
  exact key'

/-- **Lattice points, the upper bound** (Bombieri–Gubler 6.3.4): at most
`V_m(t) (1 + max 1 t⁻¹ ∑ j, 1 / d j) ^ m ∏ d j` of them do. -/
theorem card_latticePoints_le {d : Fin m → ℕ} (hd : ∀ j, 0 < d j) {t : ℝ} (ht : 0 < t) :
    ((latticePoints d t).card : ℝ)
      ≤ cubeSimplexVolume m t * (1 + max 1 t⁻¹ * ∑ j, (d j : ℝ)⁻¹) ^ m * ∏ j, (d j : ℝ) := by
  have hpos : ∀ j, (0 : ℝ) < d j := fun j ↦ by exact_mod_cast hd j
  have hprod : (0 : ℝ) < ∏ j, (d j : ℝ) := Finset.prod_pos fun j _ ↦ hpos j
  obtain ⟨del, hdel⟩ : ∃ del, del = ∑ j, (d j : ℝ)⁻¹ := ⟨_, rfl⟩
  obtain ⟨rho, hrho⟩ : ∃ rho, rho = max 1 t⁻¹ * del := ⟨_, rfl⟩
  have hdel0 : 0 ≤ del := hdel ▸ Finset.sum_nonneg fun j _ ↦ by positivity
  have hmax1 : (1 : ℝ) ≤ max 1 t⁻¹ := le_max_left _ _
  have hrho0 : 0 ≤ rho := hrho ▸ mul_nonneg (by linarith) hdel0
  have hdelrho : del ≤ rho := by rw [hrho]; nlinarith
  have hdrho : ∀ j, (d j : ℝ)⁻¹ ≤ rho := fun j ↦ le_trans
    (hdel ▸ Finset.single_le_sum (f := fun j ↦ (d j : ℝ)⁻¹) (fun j _ ↦ by positivity)
      (Finset.mem_univ j)) hdelrho
  have htrho : del ≤ t * rho := by
    have h1 : t⁻¹ * del ≤ max 1 t⁻¹ * del := mul_le_mul_of_nonneg_right (le_max_right _ _) hdel0
    calc del = t * (t⁻¹ * del) := by field_simp
      _ ≤ t * (max 1 t⁻¹ * del) := mul_le_mul_of_nonneg_left h1 ht.le
      _ = t * rho := by rw [hrho]
  have h1rho : (0 : ℝ) < 1 + rho := by linarith
  -- the boxes fit, after shrinking by `1 + rho`, inside the region
  have hsub : (⋃ i ∈ latticePoints d t, latticeBox d i) ⊆ (1 + rho) • cubeSimplex m t := by
    intro x hx
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    rw [mem_latticePoints] at hi
    rw [mem_latticeBox_iff hd] at hxi
    have hxl : ∀ j, (i j : ℝ) / (d j : ℝ) ≤ x j := fun j ↦ (div_le_iff₀ (hpos j)).2 (hxi j).1
    have hxu : ∀ j, x j < (i j : ℝ) / (d j : ℝ) + (d j : ℝ)⁻¹ := fun j ↦ by
      have h := (lt_div_iff₀ (hpos j)).2 (hxi j).2
      rwa [add_div, one_div] at h
    have hxnn : ∀ j, 0 ≤ x j := fun j ↦
      le_trans (by positivity : (0 : ℝ) ≤ (i j : ℝ) / (d j : ℝ)) (hxl j)
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ h1rho.ne']
    rw [mem_cubeSimplex]
    refine ⟨fun j ↦ ⟨?_, ?_⟩, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) (hxnn j)
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [inv_mul_le_iff₀ h1rho, mul_one]
      have h1 : (i j : ℝ) / (d j : ℝ) ≤ 1 :=
        (div_le_one (hpos j)).2 (by exact_mod_cast hi.1 j)
      linarith [hxu j, hdrho j]
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [inv_mul_le_iff₀ h1rho]
      have hsum : ∑ j, x j ≤ (∑ j, (i j : ℝ) / (d j : ℝ)) + del := by
        rw [hdel, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ ↦ (hxu j).le
      nlinarith [hi.2, htrho]
  -- volumes
  have hunion : volume (⋃ i ∈ latticePoints d t, latticeBox d i)
      = ((latticePoints d t).card : ℝ≥0∞) * ENNReal.ofReal (∏ j, (d j : ℝ))⁻¹ := by
    rw [measure_biUnion_finset (pairwiseDisjoint_latticeBox hd _)
      (fun i _ ↦ measurableSet_latticeBox d i),
      Finset.sum_congr rfl fun i _ ↦ volume_latticeBox hd i, Finset.sum_const, nsmul_eq_mul]
  have hsmulvol : volume ((1 + rho) • cubeSimplex m t)
      = ENNReal.ofReal ((1 + rho) ^ m) * volume (cubeSimplex m t) := by
    rw [Measure.addHaar_smul]
    simp [abs_of_nonneg (pow_nonneg h1rho.le m)]
  have hle : volume (⋃ i ∈ latticePoints d t, latticeBox d i)
      ≤ volume ((1 + rho) • cubeSimplex m t) := measure_mono hsub
  rw [hunion, hsmulvol] at hle
  have hle' := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by finiteness) (volume_cubeSimplex_ne_top m t)) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hle'
  rw [← hdel, ← hrho]
  calc ((latticePoints d t).card : ℝ)
      = ((latticePoints d t).card : ℝ) * (∏ j, (d j : ℝ))⁻¹ * ∏ j, (d j : ℝ) := by
        field_simp
    _ ≤ (1 + rho) ^ m * cubeSimplexVolume m t * ∏ j, (d j : ℝ) := by
        exact mul_le_mul_of_nonneg_right hle' hprod.le
    _ = cubeSimplexVolume m t * (1 + rho) ^ m * ∏ j, (d j : ℝ) := by ring

/-! ### The exponential-moment bound -/

/-- A continuous function cut down to a compact interval is integrable. -/
theorem integrable_indicator_Icc {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    Integrable (Set.indicator (Icc a b) f) :=
  (hf.integrableOn_Icc).integrable_indicator measurableSet_Icc

/-- **The Chernoff bound in `m` coordinates.** For a nonnegative weight `g` on the line, the
integral of `∏ j, g (x j)` over the half-space `∑ j, x j ≤ s` is at most `exp (λ s)` times the
`m`-th power of the one-variable exponential moment `∫ exp (-λ x) g x`. Both estimates of this
file are this lemma at a different `g`: the indicator of `[0, 1]`, and the density of one
coordinate of a point of the standard simplex. -/
theorem setIntegral_prod_le_exp_mul_pow {g : ℝ → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hg : Integrable g)
    {lam : ℝ} (hlam : 0 ≤ lam) (hgl : Integrable fun x ↦ Real.exp (-(lam * x)) * g x)
    (m : ℕ) (s : ℝ) :
    ∫ x in {y : Fin m → ℝ | ∑ j, y j ≤ s}, ∏ j, g (x j)
      ≤ Real.exp (lam * s) * (∫ x, Real.exp (-(lam * x)) * g x) ^ m := by
  have hS : MeasurableSet {y : Fin m → ℝ | ∑ j, y j ≤ s} :=
    measurableSet_le (by fun_prop) measurable_const
  have hvol : (volume : Measure (Fin m → ℝ)) = Measure.pi fun _ ↦ volume := volume_pi
  have hint1 : Integrable fun x : Fin m → ℝ ↦ ∏ j, g (x j) := by
    rw [hvol]
    exact Integrable.fintype_prod (f := fun _ : Fin m => g) (μ := fun _ => volume) fun _ => hg
  have hint2 : Integrable fun x : Fin m → ℝ ↦ ∏ j, Real.exp (-(lam * x j)) * g (x j) := by
    rw [hvol]
    exact Integrable.fintype_prod (f := fun _ : Fin m => fun x => Real.exp (-(lam * x)) * g x)
      (μ := fun _ => volume) fun _ => hgl
  rw [← integral_indicator hS]
  calc ∫ x : Fin m → ℝ, Set.indicator {y : Fin m → ℝ | ∑ j, y j ≤ s} (fun x ↦ ∏ j, g (x j)) x
      ≤ ∫ x : Fin m → ℝ, Real.exp (lam * s) * ∏ j, Real.exp (-(lam * x j)) * g (x j) := by
        refine integral_mono (hint1.indicator hS) (hint2.const_mul _) fun x ↦ ?_
        have hprodnn : 0 ≤ ∏ j, g (x j) := Finset.prod_nonneg fun j _ ↦ hg0 _
        have hfac : ∏ j, Real.exp (-(lam * x j)) * g (x j)
            = Real.exp (-(lam * ∑ j, x j)) * ∏ j, g (x j) := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum]
          congr 1
          simp [Finset.mul_sum]
        rcases le_or_gt (∑ j, x j) s with h | h
        · rw [Set.indicator_of_mem (show x ∈ {y : Fin m → ℝ | ∑ j, y j ≤ s} from h), hfac,
            ← mul_assoc, ← Real.exp_add]
          refine le_mul_of_one_le_left hprodnn (Real.one_le_exp ?_)
          have h2 := mul_nonneg hlam (sub_nonneg.2 h)
          rw [mul_sub] at h2
          linarith
        · rw [Set.indicator_of_notMem
            (show x ∉ {y : Fin m → ℝ | ∑ j, y j ≤ s} from not_le.2 h), hfac]
          positivity
    _ = Real.exp (lam * s) * ∫ x : Fin m → ℝ, ∏ j, Real.exp (-(lam * x j)) * g (x j) :=
        integral_const_mul _ _
    _ = Real.exp (lam * s) * (∫ x, Real.exp (-(lam * x)) * g x) ^ m := by
        rw [integral_fintype_prod_volume_eq_pow fun x ↦ Real.exp (-(lam * x)) * g x,
          Fintype.card_fin]

/-! ### The tail estimate -/

/-- The indicator of the unit cube is the product of the indicators of `[0, 1]`. -/
theorem prod_indicator_Icc (m : ℕ) (x : Fin m → ℝ) :
    ∏ j, Set.indicator (Icc (0 : ℝ) 1) (1 : ℝ → ℝ) (x j)
      = Set.indicator (univ.pi fun _ : Fin m ↦ Icc (0 : ℝ) 1) (1 : (Fin m → ℝ) → ℝ) x := by
  by_cases h : ∀ j, x j ∈ Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem (show x ∈ univ.pi fun _ : Fin m ↦ Icc (0 : ℝ) 1 from
      fun j _ ↦ h j)]
    exact Finset.prod_eq_one fun j _ ↦ Set.indicator_of_mem (h j) _
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have hx : x ∉ univ.pi fun _ : Fin m ↦ Icc (0 : ℝ) 1 := fun hall ↦ hj (hall j (mem_univ j))
    rw [Set.indicator_of_notMem hx]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)

/-- `V_m(t)` as the integral of a product of one-variable weights: the form the Chernoff bound
consumes. -/
theorem cubeSimplexVolume_eq_setIntegral (m : ℕ) (t : ℝ) :
    cubeSimplexVolume m t
      = ∫ x in {y : Fin m → ℝ | ∑ j, y j ≤ t},
          ∏ j, Set.indicator (Icc (0 : ℝ) 1) (1 : ℝ → ℝ) (x j) := by
  have hS : MeasurableSet {y : Fin m → ℝ | ∑ j, y j ≤ t} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [← integral_indicator hS]
  simp_rw [prod_indicator_Icc]
  rw [Set.indicator_indicator, integral_indicator_one (hS.inter
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)), measureReal_def, cubeSimplexVolume,
    cubeSimplex, Set.inter_comm]

theorem integrable_indicator_unitInterval :
    Integrable (Set.indicator (Icc (0 : ℝ) 1) (1 : ℝ → ℝ)) :=
  integrable_indicator_Icc (by fun_prop)

theorem integrable_exp_mul_indicator_unitInterval (lam : ℝ) :
    Integrable fun x ↦ Real.exp (-(lam * x)) * Set.indicator (Icc (0 : ℝ) 1) (1 : ℝ → ℝ) x := by
  have : (fun x ↦ Real.exp (-(lam * x)) * Set.indicator (Icc (0 : ℝ) 1) (1 : ℝ → ℝ) x)
      = Set.indicator (Icc (0 : ℝ) 1) fun x ↦ Real.exp (-(lam * x)) := by
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  rw [this]
  exact integrable_indicator_Icc (by fun_prop)

/-- The exponential moment of the unit interval: `∫_0^1 exp (-λ x) dx = (1 - exp (-λ)) / λ`. -/
theorem integral_exp_mul_indicator_unitInterval {lam : ℝ} (hlam : lam ≠ 0) :
    ∫ x, Real.exp (-(lam * x)) * Set.indicator (Icc (0 : ℝ) 1) (1 : ℝ → ℝ) x
      = (1 - Real.exp (-lam)) / lam := by
  have hrw : (fun x ↦ Real.exp (-(lam * x)) * Set.indicator (Icc (0 : ℝ) 1) (1 : ℝ → ℝ) x)
      = Set.indicator (Icc (0 : ℝ) 1) fun x ↦ Real.exp (-lam * x) := by
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, neg_mul]
  rw [hrw, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (fun x ↦ Real.exp x) (neg_ne_zero.2 hlam)]
  simp only [mul_zero, mul_one, integral_exp, Real.exp_zero, smul_eq_mul]
  field_simp
  ring

/-- **The tail estimate** (Bombieri–Gubler, Lemma 6.3.5): `V_m((1/2 - ε) m) ≤ exp (-6 m ε²)`.
The exponent `-6 m ε²` comes out of the Chernoff bound at `λ = 12 ε`, where
`Real.one_sub_exp_neg_div_le_exp` is sharp to second order. -/
theorem cubeSimplexVolume_le_exp_neg (m : ℕ) {eps : ℝ} (heps : 0 ≤ eps) :
    cubeSimplexVolume m ((1 / 2 - eps) * m) ≤ Real.exp (-(6 * m * eps ^ 2)) := by
  rcases eq_or_lt_of_le heps with h | h
  · rw [show -(6 * (m : ℝ) * eps ^ 2) = 0 by rw [← h]; ring, Real.exp_zero]
    exact cubeSimplexVolume_le_one _ _
  · have hlam : (0 : ℝ) < 12 * eps := by linarith
    have hmom := setIntegral_prod_le_exp_mul_pow
      (g := Set.indicator (Icc (0 : ℝ) 1) (1 : ℝ → ℝ))
      (Set.indicator_nonneg fun y _ ↦ zero_le_one) integrable_indicator_unitInterval
      hlam.le (integrable_exp_mul_indicator_unitInterval _) m ((1 / 2 - eps) * m)
    rw [← cubeSimplexVolume_eq_setIntegral,
      integral_exp_mul_indicator_unitInterval hlam.ne'] at hmom
    have hone : Real.exp (-(12 * eps)) ≤ 1 := by
      have := Real.exp_le_exp.2 (show -(12 * eps) ≤ 0 by linarith)
      rwa [Real.exp_zero] at this
    have hbase : (0 : ℝ) ≤ (1 - Real.exp (-(12 * eps))) / (12 * eps) :=
      div_nonneg (by linarith) hlam.le
    have hstep : (1 - Real.exp (-(12 * eps))) / (12 * eps)
        ≤ Real.exp (-((12 * eps) / 2) + (12 * eps) ^ 2 / 24) :=
      Real.one_sub_exp_neg_div_le_exp hlam
    refine hmom.trans ?_
    calc Real.exp (12 * eps * ((1 / 2 - eps) * m))
            * ((1 - Real.exp (-(12 * eps))) / (12 * eps)) ^ m
        ≤ Real.exp (12 * eps * ((1 / 2 - eps) * m))
            * Real.exp (-((12 * eps) / 2) + (12 * eps) ^ 2 / 24) ^ m := by gcongr
      _ = Real.exp (-(6 * m * eps ^ 2)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          ring

/-! ### The multihomogeneous tail -/

/-- `∫_0^1 (1 - x) ^ k dx = 1 / (k + 1)`. -/
theorem integral_one_sub_pow (k : ℕ) : ∫ x in (0 : ℝ)..1, (1 - x) ^ k = 1 / ((k : ℝ) + 1) := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) (fun u ↦ u ^ k) 1
  simp only [sub_zero, sub_self] at h
  rw [h, integral_pow]
  simp

/-- `∫_0^1 (1 - x) ^ k x dx = 1 / ((k + 1) (k + 2))`. -/
theorem integral_one_sub_pow_mul_self (k : ℕ) :
    ∫ x in (0 : ℝ)..1, (1 - x) ^ k * x = 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun u ↦ u ^ k * (1 - u)) 1
  simp only [sub_zero, sub_self, sub_sub_cancel] at h
  have i1 : IntervalIntegrable (fun x : ℝ ↦ x ^ k) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ k).intervalIntegrable 0 1
  have i2 : IntervalIntegrable (fun x : ℝ ↦ x ^ (k + 1)) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ (k + 1)).intervalIntegrable 0 1
  rw [h, intervalIntegral.integral_congr (g := fun x : ℝ ↦ x ^ k - x ^ (k + 1))
      (fun x _ ↦ by ring), intervalIntegral.integral_sub i1 i2, integral_pow, integral_pow]
  have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- `∫_0^1 (1 - x) ^ k x² dx = 2 / ((k + 1) (k + 2) (k + 3))`. -/
theorem integral_one_sub_pow_mul_sq (k : ℕ) :
    ∫ x in (0 : ℝ)..1, (1 - x) ^ k * x ^ 2
      = 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun u ↦ u ^ k * (1 - u) ^ 2) 1
  simp only [sub_zero, sub_self, sub_sub_cancel] at h
  have i1 : IntervalIntegrable (fun x : ℝ ↦ x ^ k - 2 * x ^ (k + 1)) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ k - 2 * x ^ (k + 1)).intervalIntegrable 0 1
  have i2 : IntervalIntegrable (fun x : ℝ ↦ x ^ (k + 2)) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ (k + 2)).intervalIntegrable 0 1
  have i3 : IntervalIntegrable (fun x : ℝ ↦ x ^ k) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ k).intervalIntegrable 0 1
  have i4 : IntervalIntegrable (fun x : ℝ ↦ 2 * x ^ (k + 1)) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ 2 * x ^ (k + 1)).intervalIntegrable 0 1
  rw [h, intervalIntegral.integral_congr
      (g := fun x : ℝ ↦ x ^ k - 2 * x ^ (k + 1) + x ^ (k + 2)) (fun x _ ↦ by ring),
    intervalIntegral.integral_add i1 i2, intervalIntegral.integral_sub i3 i4,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  have h3 : ((k : ℝ) + 3) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- The quadratic moments of `(k + 1) (1 - x) ^ k` on `[0, 1]`, which is a probability density,
in the one combination the exponential-moment bound needs. -/
theorem integral_quadratic_mul_one_sub_pow (k : ℕ) (a b c : ℝ) :
    ∫ x in (0 : ℝ)..1, (a + b * x + c * x ^ 2) * (((k : ℝ) + 1) * (1 - x) ^ k)
      = a + b / ((k : ℝ) + 2) + c * 2 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
  have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  have h3 : ((k : ℝ) + 3) ≠ 0 := by positivity
  have i1 : IntervalIntegrable (fun x : ℝ ↦ ((k : ℝ) + 1) * a * (1 - x) ^ k) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ ((k : ℝ) + 1) * a * (1 - x) ^ k).intervalIntegrable 0 1
  have i2 : IntervalIntegrable (fun x : ℝ ↦ ((k : ℝ) + 1) * b * ((1 - x) ^ k * x)
      + ((k : ℝ) + 1) * c * ((1 - x) ^ k * x ^ 2)) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ ((k : ℝ) + 1) * b * ((1 - x) ^ k * x)
      + ((k : ℝ) + 1) * c * ((1 - x) ^ k * x ^ 2)).intervalIntegrable 0 1
  have i3 : IntervalIntegrable (fun x : ℝ ↦ ((k : ℝ) + 1) * b * ((1 - x) ^ k * x)) volume 0 1 :=
    (by fun_prop :
      Continuous fun x : ℝ ↦ ((k : ℝ) + 1) * b * ((1 - x) ^ k * x)).intervalIntegrable 0 1
  have i4 : IntervalIntegrable
      (fun x : ℝ ↦ ((k : ℝ) + 1) * c * ((1 - x) ^ k * x ^ 2)) volume 0 1 :=
    (by fun_prop :
      Continuous fun x : ℝ ↦ ((k : ℝ) + 1) * c * ((1 - x) ^ k * x ^ 2)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_congr
      (g := fun x : ℝ ↦ ((k : ℝ) + 1) * a * (1 - x) ^ k
        + (((k : ℝ) + 1) * b * ((1 - x) ^ k * x) + ((k : ℝ) + 1) * c * ((1 - x) ^ k * x ^ 2)))
      (fun x _ ↦ by ring),
    intervalIntegral.integral_add i1 i2, intervalIntegral.integral_add i3 i4,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_one_sub_pow, integral_one_sub_pow_mul_self,
    integral_one_sub_pow_mul_sq]
  field_simp
  ring

/-- The density of one coordinate of a point taken uniformly in the standard `n`-dimensional
simplex: the Beta`(1, n)` density `n (1 - x) ^ (n - 1)` on `[0, 1]`. Its `j`-th moment is
`j ! n ! / (n + j)!`, and the two the estimate needs are `1 / (n + 1)` and `2 / ((n+1)(n+2))`. -/
def simplexCoordDensity (n : ℕ) : ℝ → ℝ :=
  Set.indicator (Icc (0 : ℝ) 1) fun x ↦ (n : ℝ) * (1 - x) ^ (n - 1)

theorem simplexCoordDensity_nonneg (n : ℕ) (x : ℝ) : 0 ≤ simplexCoordDensity n x :=
  Set.indicator_nonneg (fun y hy ↦ mul_nonneg (Nat.cast_nonneg n)
    (pow_nonneg (by linarith [hy.2]) _)) x

theorem integrable_simplexCoordDensity (n : ℕ) : Integrable (simplexCoordDensity n) :=
  integrable_indicator_Icc (by fun_prop)

theorem integrable_exp_mul_simplexCoordDensity (n : ℕ) (lam : ℝ) :
    Integrable fun x ↦ Real.exp (-(lam * x)) * simplexCoordDensity n x := by
  have hrw : (fun x ↦ Real.exp (-(lam * x)) * simplexCoordDensity n x)
      = Set.indicator (Icc (0 : ℝ) 1)
        fun x ↦ Real.exp (-(lam * x)) * ((n : ℝ) * (1 - x) ^ (n - 1)) := by
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;>
      simp [simplexCoordDensity, Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  rw [hrw]
  exact integrable_indicator_Icc (by fun_prop)

/-- Every integral against the density is an integral over `[0, 1]`. -/
theorem integral_mul_simplexCoordDensity (f : ℝ → ℝ) (n : ℕ) :
    ∫ x, f x * simplexCoordDensity n x
      = ∫ x in (0 : ℝ)..1, f x * ((n : ℝ) * (1 - x) ^ (n - 1)) := by
  have hrw : (fun x ↦ f x * simplexCoordDensity n x)
      = Set.indicator (Icc (0 : ℝ) 1) fun x ↦ f x * ((n : ℝ) * (1 - x) ^ (n - 1)) := by
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;>
      simp [simplexCoordDensity, Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  rw [hrw, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

/-- **The exponential moment of the simplex density.** ⚠ The pointwise bound
`exp (-u) ≤ 1 - u + u² / 2`, valid for every `u ≥ 0`, gives the book's estimate with no upper
restriction on `λ` at all; the book's `0 < λ ≤ n + 4` is forced by its alternating-series
argument, not by the statement. -/
theorem integral_exp_mul_simplexCoordDensity_le {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ x, Real.exp (-(lam * x)) * simplexCoordDensity n x
      ≤ 1 - lam / (n + 1) + lam ^ 2 / ((n + 1) * (n + 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hpoint : ∀ x, Real.exp (-(lam * x)) * simplexCoordDensity (k + 1) x
      ≤ (1 + (-lam) * x + (lam ^ 2 / 2) * x ^ 2) * simplexCoordDensity (k + 1) x := by
    intro x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · refine mul_le_mul_of_nonneg_right ?_ (simplexCoordDensity_nonneg _ x)
      have hux : 0 ≤ lam * x := mul_nonneg hlam hx.1
      have := Real.exp_neg_le_one_sub_add_sq_div_two hux
      nlinarith [this]
    · simp [simplexCoordDensity, Set.indicator_of_notMem, hx]
  have hint : ∫ x, (1 + (-lam) * x + (lam ^ 2 / 2) * x ^ 2) * simplexCoordDensity (k + 1) x
      = 1 - lam / ((k + 1 : ℕ) + 1) + lam ^ 2 / (((k + 1 : ℕ) + 1) * ((k + 1 : ℕ) + 2)) := by
    rw [integral_mul_simplexCoordDensity]
    have hcast : ∀ x : ℝ, ((k + 1 : ℕ) : ℝ) * (1 - x) ^ (k + 1 - 1)
        = ((k : ℝ) + 1) * (1 - x) ^ k := by
      intro x; push_cast; simp
    rw [intervalIntegral.integral_congr (g := fun x : ℝ ↦
      (1 + (-lam) * x + (lam ^ 2 / 2) * x ^ 2) * (((k : ℝ) + 1) * (1 - x) ^ k))
      (fun x _ ↦ by rw [hcast]), integral_quadratic_mul_one_sub_pow]
    have h2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    have h3 : ((k : ℝ) + 3) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  calc ∫ x, Real.exp (-(lam * x)) * simplexCoordDensity (k + 1) x
      ≤ ∫ x, (1 + (-lam) * x + (lam ^ 2 / 2) * x ^ 2) * simplexCoordDensity (k + 1) x := by
        refine integral_mono (integrable_exp_mul_simplexCoordDensity _ _) ?_ hpoint
        have hrw : (fun x ↦ (1 + (-lam) * x + (lam ^ 2 / 2) * x ^ 2)
            * simplexCoordDensity (k + 1) x)
            = Set.indicator (Icc (0 : ℝ) 1) fun x ↦ (1 + (-lam) * x + (lam ^ 2 / 2) * x ^ 2)
              * ((((k : ℕ) + 1 : ℕ) : ℝ) * (1 - x) ^ (k + 1 - 1)) := by
          funext x
          by_cases hx : x ∈ Icc (0 : ℝ) 1 <;>
            simp [simplexCoordDensity, Set.indicator_of_mem, Set.indicator_of_notMem, hx]
        rw [hrw]
        exact integrable_indicator_Icc (by fun_prop)
    _ = _ := hint

/-- **The multihomogeneous tail, the exponential-moment form.** -/
theorem setIntegral_prod_simplexCoordDensity_le {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam)
    (m : ℕ) (s : ℝ) :
    ∫ x in {y : Fin m → ℝ | ∑ j, y j ≤ s}, ∏ j, simplexCoordDensity n (x j)
      ≤ Real.exp (lam * s + m * (-(lam / (n + 1)) + lam ^ 2 / ((n + 1) * (n + 2)))) := by
  have hcher := setIntegral_prod_le_exp_mul_pow (g := simplexCoordDensity n)
    (simplexCoordDensity_nonneg n) (integrable_simplexCoordDensity n) hlam
    (integrable_exp_mul_simplexCoordDensity n lam) m s
  refine hcher.trans ?_
  have hmgf0 : 0 ≤ ∫ x, Real.exp (-(lam * x)) * simplexCoordDensity n x :=
    integral_nonneg fun x ↦ mul_nonneg (Real.exp_pos _).le (simplexCoordDensity_nonneg n x)
  have hexp : (∫ x, Real.exp (-(lam * x)) * simplexCoordDensity n x)
      ≤ Real.exp (-(lam / (n + 1)) + lam ^ 2 / ((n + 1) * (n + 2))) := by
    refine (integral_exp_mul_simplexCoordDensity_le hn hlam).trans ?_
    have := Real.add_one_le_exp (-(lam / ((n : ℝ) + 1)) + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
    linarith
  calc Real.exp (lam * s) * (∫ x, Real.exp (-(lam * x)) * simplexCoordDensity n x) ^ m
      ≤ Real.exp (lam * s)
        * Real.exp (-(lam / (n + 1)) + lam ^ 2 / ((n + 1) * (n + 2))) ^ m := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]

/-- **The multihomogeneous tail** (Bombieri–Gubler (7.23)–(7.25)). ⚠ The hypothesis
`η ≤ 2 / (n + 1)` of the book is not needed. -/
theorem setIntegral_prod_simplexCoordDensity_le_exp {n : ℕ} (hn : 1 ≤ n) {eta : ℝ}
    (heta : 0 ≤ eta) (m : ℕ) :
    ∫ x in {y : Fin m → ℝ | ∑ j, y j ≤ m / (n + 1) - m * eta},
        ∏ j, simplexCoordDensity n (x j)
      ≤ Real.exp (-((n + 1) * (n + 2) * eta ^ 2 * m / 4)) := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  refine (setIntegral_prod_simplexCoordDensity_le hn
    (lam := eta * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) (by positivity) m _).trans ?_
  refine le_of_eq (congrArg Real.exp ?_)
  field_simp
  ring

/-- The simplex density is a **probability** density: it integrates to `1`, so the third estimate
is a bound on a proportion. -/
theorem integral_simplexCoordDensity {n : ℕ} (hn : 1 ≤ n) :
    ∫ x, simplexCoordDensity n x = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 : ∫ x, simplexCoordDensity (k + 1) x
      = ∫ x, (1 + 0 * x + 0 * x ^ 2) * simplexCoordDensity (k + 1) x := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  have hcast : ∀ x : ℝ, ((k + 1 : ℕ) : ℝ) * (1 - x) ^ (k + 1 - 1)
      = ((k : ℝ) + 1) * (1 - x) ^ k := by
    intro x; push_cast; simp
  rw [h1, integral_mul_simplexCoordDensity, intervalIntegral.integral_congr
    (g := fun x : ℝ ↦ (1 + 0 * x + 0 * x ^ 2) * (((k : ℝ) + 1) * (1 - x) ^ k))
    (fun x _ ↦ by rw [hcast]), integral_quadratic_mul_one_sub_pow]
  ring

/-- **The region is the whole cube once `t` reaches `m`**: beyond the far corner of the cube the
hyperplane cuts nothing off. Layer 2.6 consumes the case `m = 0`, where the region has volume `1`
for every nonnegative `t` and the feasibility hypothesis of the index theorem therefore forbids
any point at all. -/
theorem cubeSimplexVolume_eq_one (m : ℕ) {t : ℝ} (ht : (m : ℝ) ≤ t) :
    cubeSimplexVolume m t = 1 := by
  have hset : cubeSimplex m t = univ.pi fun _ ↦ Icc (0 : ℝ) 1 := by
    refine Set.Subset.antisymm (cubeSimplex_subset_unitCube m t) fun x hx ↦ ?_
    refine mem_cubeSimplex.2 ⟨fun j ↦ hx j (mem_univ j), ?_⟩
    calc ∑ j, x j ≤ ∑ _j : Fin m, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ (hx j (mem_univ j)).2
      _ = m := by simp
      _ ≤ t := ht
  rw [cubeSimplexVolume, hset, volume_unitCube]
  simp

/-! ### Acceptance criteria -/

/-- **Acceptance test: `V_m(t) = 1` once `t` reaches `m`.** -/
example (m : ℕ) {t : ℝ} (ht : (m : ℝ) ≤ t) : cubeSimplexVolume m t = 1 :=
  cubeSimplexVolume_eq_one m ht

/-- **Acceptance test: `V_m(t) = 0` for negative `t`.** -/
example (m : ℕ) {t : ℝ} (ht : t < 0) : cubeSimplexVolume m t = 0 := by
  have hset : cubeSimplex m t = ∅ := by
    ext x
    simp only [mem_cubeSimplex, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ (h1 j).1
    linarith
  simp [cubeSimplexVolume, hset]

/-- **Acceptance test: in one variable `V_1(t)` is a length.** This is what pins the
normalisation: `V_1(t) = min 1 t`, and in particular `V_1(t) = t` on `[0, 1]`. -/
example {t : ℝ} (ht : 0 ≤ t) : cubeSimplexVolume 1 t = min 1 t := by
  have hset : cubeSimplex 1 t = univ.pi fun _ : Fin 1 ↦ Icc (0 : ℝ) (min 1 t) := by
    ext x
    simp only [mem_cubeSimplex, Fin.sum_univ_one, Set.mem_pi, Set.mem_univ, forall_const,
      Set.mem_Icc, le_min_iff, Fin.forall_fin_one]
    tauto
  rw [cubeSimplexVolume, hset, volume_pi_pi, Finset.prod_congr rfl fun j _ ↦ Real.volume_Icc,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, sub_zero,
    ENNReal.toReal_ofReal (le_min zero_le_one ht)]

/-- **Rejection test: the upper lattice-point bound really does need `t > 0`.** At `t = 0` the
origin is an admissible lattice point while the region has no volume, so the count exceeds the
bound. The lower bound, which holds at every `t`, says only `0 ≤ 1`. -/
example : ¬ (((latticePoints (fun _ : Fin 1 ↦ 1) 0).card : ℝ)
    ≤ cubeSimplexVolume 1 0
      * (1 + max 1 (0 : ℝ)⁻¹ * ∑ _ : Fin 1, ((1 : ℕ) : ℝ)⁻¹) ^ 1
        * ∏ _ : Fin 1, ((1 : ℕ) : ℝ)) := by
  have hzero : cubeSimplexVolume 1 0 = 0 := by
    have hsub : cubeSimplex 1 0 ⊆ univ.pi fun _ : Fin 1 ↦ Icc (0 : ℝ) 0 := by
      intro x hx
      rw [mem_cubeSimplex, Fin.sum_univ_one] at hx
      exact fun j _ ↦ ⟨(hx.1 j).1, by simpa [Fin.eq_zero j] using hx.2⟩
    have : volume (cubeSimplex 1 0) = 0 := by
      refine measure_mono_null hsub ?_
      rw [volume_pi_pi]
      simp
    simp [cubeSimplexVolume, this]
  have hmem : (fun _ : Fin 1 ↦ 0) ∈ latticePoints (fun _ : Fin 1 ↦ 1) 0 :=
    mem_latticePoints.2 ⟨fun j ↦ by norm_num, by norm_num⟩
  have hcard : 1 ≤ (latticePoints (fun _ : Fin 1 ↦ 1) 0).card :=
    Finset.card_pos.2 ⟨_, hmem⟩
  rw [hzero]
  push Not
  have : (1 : ℝ) ≤ ((latticePoints (fun _ : Fin 1 ↦ 1) 0).card : ℝ) := by exact_mod_cast hcard
  linarith

/-- **Acceptance test: the density of the third estimate is a probability density.** Its mean is
`1 / (n + 1)` and its second moment `2 / ((n+1)(n+2))`, which are the two numbers the estimate
consumes; here is the zeroth. -/
example {n : ℕ} (hn : 1 ≤ n) : ∫ x, simplexCoordDensity n x = 1 :=
  integral_simplexCoordDensity hn

end MeasureTheory

end

end

end Upstream45

-- Upstream file DiophantineApproximation/MvHasseDerivTaylor.lean
section Upstream46
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# The Taylor expansion and the Leibniz rule for Hasse derivatives

The Hasse derivatives of `P` are the coefficients of `P (X + Y)` read as a polynomial in the
second family of variables: substituting `X j + Y j` for `X j` turns `P` into
`∑ μ, (∂_μ P)(X) Y^μ`. This file proves that, and reads three consequences off it — the Leibniz
rule, which is what the ring homomorphism property of the substitution says about coefficients;
the Taylor expansion at a point; and the product rule against a single variable, which is
actually the *input* to the substitution formula rather than a corollary of it.

The route matters. Differentiating `P X j` by hand costs one application of Pascal's rule; the
substitution formula then follows by an induction over `C`, `+` and `· * X j`, and the Leibniz
rule is `coeff_mul` applied to `Φ (P Q) = Φ P · Φ Q`. Proving the Leibniz rule directly would
mean reindexing a double sum over two antidiagonals, and proving the substitution formula
directly would mean the multivariate binomial theorem; neither is needed.

## Main results

* `MvPolynomial.hasseDeriv_mul_X`: the product rule against a variable,
  `∂_μ (P X j) = (∂_μ P) X j + ∂_(μ - single j 1) P`, the second term present only when
  `μ j ≠ 0`. This is Pascal's rule.
* `MvPolynomial.coeff_taylor`: **the substitution formula**, `coeff μ (P (C X + X)) = ∂_μ P`,
  inside `MvPolynomial σ (MvPolynomial σ R)`.
* `MvPolynomial.hasseDeriv_mul`: **the Leibniz rule**,
  `∂_μ (P Q) = ∑_(ν + ρ = μ) (∂_ν P) (∂_ρ Q)`, the several-variable form of
  `Polynomial.hasseDeriv_mul`.
* `MvPolynomial.eval_add_eq_sum_hasseDeriv`: **the Taylor expansion**,
  `P (x + y) = ∑ μ, (∂_μ P)(x) y^μ`.

## Implementation notes

⚠ **The Leibniz rule cannot be reached by induction on `μ` from the one-variable case.** The
composition law `∂_(single j 1) ∘ ∂_ν = (ν j + 1) • ∂_(ν + single j 1)` would have to be divided
by `ν j + 1`, which is not invertible in a general commutative semiring — and it is exactly in
characteristic `p` that the Hasse derivative is worth having. The substitution formula avoids the
division because it is an identity between ring homomorphisms.

⚠ **The Taylor expansion is stated over an arbitrary finset `s` carrying the orders at which the
derivative survives**, rather than over a canonical one. There is no `LocallyFiniteOrderBot`
instance on `σ →₀ ℕ`, so `Finset.Iic m` does not exist, and the support of the substituted
polynomial — the honest index set — is not available to a caller who has only `P` in hand. The
hypothesis `∀ μ, ∂_μ P ≠ 0 → μ ∈ s` is what every caller can supply and is all the proof needs.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
§6.3.

This is part of Layer 2.1 of the `DiophantineApproximation` roadmap.
-/

section

open Nat

noncomputable section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-! ### Pascal's rule -/

/-- Pascal's rule in the shape the binomial factor needs it. -/
theorem choose_pascal_aux {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a + b).choose b = (a - 1 + b).choose b + (a + (b - 1)).choose (b - 1) := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [show a + 1 + (b + 1) = a + b + 1 + 1 by ring, Nat.choose_succ_succ,
    show a + (b + 1) = a + b + 1 by ring, show a + 1 + b = a + b + 1 by ring]
  exact add_comm _ _

/-- Off `j`, subtracting `single j 1` changes nothing. -/
theorem sub_single_apply_of_ne (n : σ →₀ ℕ) {j i : σ} (h : i ≠ j) :
    (n - (Finsupp.single j 1 : σ →₀ ℕ)) i = n i := by
  rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne h, Nat.sub_zero]

/-- Moving `single j 1` past a summand on the left. -/
theorem add_sub_single_left {n μ : σ →₀ ℕ} {j : σ} (h : n j ≠ 0) :
    n + μ - (Finsupp.single j 1 : σ →₀ ℕ) = n - (Finsupp.single j 1 : σ →₀ ℕ) + μ := by
  ext i
  rcases eq_or_ne i j with rfl | hij
  · simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  · have h1 : (Finsupp.single j 1 : σ →₀ ℕ) i = 0 := Finsupp.single_eq_of_ne hij
    simp only [Finsupp.tsub_apply, Finsupp.add_apply, h1]
    omega

/-- Moving `single j 1` past a summand on the right. -/
theorem add_sub_single_right {n μ : σ →₀ ℕ} {j : σ} (h : μ j ≠ 0) :
    n + μ - (Finsupp.single j 1 : σ →₀ ℕ) = n + (μ - (Finsupp.single j 1 : σ →₀ ℕ)) := by
  ext i
  rcases eq_or_ne i j with rfl | hij
  · simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  · have h1 : (Finsupp.single j 1 : σ →₀ ℕ) i = 0 := Finsupp.single_eq_of_ne hij
    simp only [Finsupp.tsub_apply, Finsupp.add_apply, h1]
    omega

/-- When the order does not touch `j`, the binomial factor does not see `single j 1` either. -/
theorem prod_choose_sub_single_left {μ n : σ →₀ ℕ} {j : σ} (hm : μ j = 0) :
    (μ.prod fun i k ↦ (n i + k).choose k)
      = μ.prod fun i k ↦ ((n - (Finsupp.single j 1 : σ →₀ ℕ)) i + k).choose k :=
  Finsupp.prod_congr fun i hi ↦ by
    have hij : i ≠ j := by
      rintro rfl
      exact (Finsupp.mem_support_iff.mp hi) hm
    rw [sub_single_apply_of_ne n hij]

/-- At an order that does touch `j` but a monomial that does not, the binomial factor does not
notice the step down either: both `j`-factors are `1`. -/
theorem prod_choose_sub_single_right {μ n : σ →₀ ℕ} {j : σ} (hn : n j = 0) (hμ : μ j ≠ 0) :
    (μ.prod fun i k ↦ (n i + k).choose k)
      = (μ - (Finsupp.single j 1 : σ →₀ ℕ)).prod fun i k ↦ (n i + k).choose k := by
  classical
  have hjs : j ∈ μ.support := Finsupp.mem_support_iff.mpr hμ
  have hsub : (μ - (Finsupp.single j 1 : σ →₀ ℕ)).support ⊆ μ.support := by
    intro i hi
    rw [Finsupp.mem_support_iff] at hi ⊢
    rw [Finsupp.tsub_apply] at hi
    omega
  rw [Finsupp.prod_of_support_subset _ hsub _ (by simp),
    show (μ.prod fun i k ↦ (n i + k).choose k)
      = (n j + μ j).choose (μ j) * ∏ i ∈ μ.support.erase j, (n i + μ i).choose (μ i) from
      (Finset.mul_prod_erase _ _ hjs).symm,
    ← Finset.mul_prod_erase _ _ hjs, Finsupp.tsub_apply, Finsupp.single_eq_same, hn]
  congr 1
  · rw [Nat.zero_add, Nat.zero_add, Nat.choose_self, Nat.choose_self]
  · exact Finset.prod_congr rfl fun i hi ↦ by
      rw [sub_single_apply_of_ne μ (Finset.ne_of_mem_erase hi)]

/-- **Pascal's rule for the binomial factor of a Hasse derivative.** -/
theorem prod_choose_pascal {μ n : σ →₀ ℕ} {j : σ} (hn : n j ≠ 0) (hμ : μ j ≠ 0) :
    (μ.prod fun i k ↦ (n i + k).choose k)
      = (μ.prod fun i k ↦ ((n - (Finsupp.single j 1 : σ →₀ ℕ)) i + k).choose k)
        + ((μ - (Finsupp.single j 1 : σ →₀ ℕ)).prod fun i k ↦ (n i + k).choose k) := by
  classical
  have hjs : j ∈ μ.support := Finsupp.mem_support_iff.mpr hμ
  have hA : (μ.prod fun i k ↦ (n i + k).choose k)
      = (n j + μ j).choose (μ j) * ∏ i ∈ μ.support.erase j, (n i + μ i).choose (μ i) :=
    (Finset.mul_prod_erase _ _ hjs).symm
  have hB : (μ.prod fun i k ↦ ((n - (Finsupp.single j 1 : σ →₀ ℕ)) i + k).choose k)
      = (n j - 1 + μ j).choose (μ j) * ∏ i ∈ μ.support.erase j, (n i + μ i).choose (μ i) := by
    have h0 : (μ.prod fun i k ↦ ((n - (Finsupp.single j 1 : σ →₀ ℕ)) i + k).choose k)
        = ((n - (Finsupp.single j 1 : σ →₀ ℕ)) j + μ j).choose (μ j)
          * ∏ i ∈ μ.support.erase j,
              ((n - (Finsupp.single j 1 : σ →₀ ℕ)) i + μ i).choose (μ i) :=
      (Finset.mul_prod_erase _ _ hjs).symm
    rw [h0, Finsupp.tsub_apply, Finsupp.single_eq_same]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [sub_single_apply_of_ne n (Finset.ne_of_mem_erase hi)]
  have hsub : (μ - (Finsupp.single j 1 : σ →₀ ℕ)).support ⊆ μ.support := by
    intro i hi
    rw [Finsupp.mem_support_iff] at hi ⊢
    rw [Finsupp.tsub_apply] at hi
    omega
  have hC : ((μ - (Finsupp.single j 1 : σ →₀ ℕ)).prod fun i k ↦ (n i + k).choose k)
      = (n j + (μ j - 1)).choose (μ j - 1)
        * ∏ i ∈ μ.support.erase j, (n i + μ i).choose (μ i) := by
    rw [Finsupp.prod_of_support_subset _ hsub _ (by simp),
      ← Finset.mul_prod_erase _ _ hjs, Finsupp.tsub_apply, Finsupp.single_eq_same]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [sub_single_apply_of_ne μ (Finset.ne_of_mem_erase hi)]
  rw [hA, hB, hC, ← add_mul, choose_pascal_aux hn hμ]

/-! ### The product rule against a variable -/

/-- Coefficients of a sum, in the form the rewrites below want. -/
theorem coeff_add_apply (p q : MvPolynomial σ R) (n : σ →₀ ℕ) :
    (p + q).coeff n = p.coeff n + q.coeff n := by simp

/-- **The product rule against a variable**: `∂_μ (P X j)` is `(∂_μ P) X j`, with the extra term
`∂_(μ - single j 1) P` when `μ j ≠ 0`. It is Pascal's rule, and it is the only differentiation
the substitution formula below needs. -/
theorem hasseDeriv_mul_X (μ : σ →₀ ℕ) (P : MvPolynomial σ R) (j : σ) :
    hasseDeriv μ (P * X j)
      = hasseDeriv μ P * X j
        + if μ j = 0 then 0 else hasseDeriv (μ - (Finsupp.single j 1 : σ →₀ ℕ)) P := by
  classical
  by_cases hm : μ j = 0
  · rw [ite_eq_left hm, add_zero]
    ext n
    rw [hasseDeriv_coeff, coeff_mul_X', coeff_mul_X']
    by_cases hn : n j = 0
    · have h1 : j ∉ (n + μ).support := by
        simp [Finsupp.mem_support_iff, Finsupp.add_apply, hn, hm]
      rw [ite_eq_right h1, ite_eq_right (by simpa using hn), mul_zero]
    · have h1 : j ∈ (n + μ).support := by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply]; omega
      rw [ite_eq_left h1, ite_eq_left (by simpa using hn), hasseDeriv_coeff,
        add_sub_single_left hn, prod_choose_sub_single_left (n := n) hm]
  · rw [ite_eq_right hm]
    ext n
    have h1 : j ∈ (n + μ).support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply]; omega
    rw [coeff_add_apply, hasseDeriv_coeff, coeff_mul_X', coeff_mul_X', ite_eq_left h1]
    by_cases hn : n j = 0
    · rw [ite_eq_right (by simpa using hn), zero_add, hasseDeriv_coeff,
        add_sub_single_right hm, prod_choose_sub_single_right hn hm]
    · rw [ite_eq_left (by simpa using hn), hasseDeriv_coeff, hasseDeriv_coeff,
        prod_choose_pascal hn hm, Nat.cast_add, add_mul]
      congr 1
      · rw [add_sub_single_left hn]
      · rw [add_sub_single_right hm]

/-! ### The substitution formula -/

/-- **The substitution formula.** Inside `MvPolynomial σ (MvPolynomial σ R)`, substituting
`C (X j) + X j` for `X j` produces the polynomial whose coefficient at `μ` is the `μ`-th Hasse
derivative: `P (X + Y) = ∑ μ, (∂_μ P)(X) Y^μ`. -/
theorem coeff_taylor (P : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (aeval (fun j ↦ C (X j) + X j) P : MvPolynomial σ (MvPolynomial σ R)).coeff μ
      = hasseDeriv μ P := by
  classical
  induction P using MvPolynomial.induction_on generalizing μ with
  | C a =>
      rw [aeval_C, show algebraMap R (MvPolynomial σ (MvPolynomial σ R)) a = C (C a) from rfl,
        coeff_C, ← monomial_zero', hasseDeriv_monomial]
      by_cases h : μ = 0
      · subst h; simp
      · rw [ite_eq_right (fun hz ↦ h hz.symm),
          prod_choose_eq_zero (m := 0) (by simpa using h),
          Nat.cast_zero, zero_mul, monomial_zero]
  | add p q hp hq => rw [map_add, coeff_add_apply, hp, hq, map_add]
  | mul_X p j hp =>
      rw [map_mul, aeval_X, mul_add, coeff_add_apply, mul_comm (aeval _ p) (C (X j)),
        coeff_C_mul, coeff_mul_X', hp, hasseDeriv_mul_X, mul_comm (X j) (hasseDeriv μ p)]
      congr 1
      by_cases h : μ j = 0
      · rw [ite_eq_right (by simpa using h), ite_eq_left h]
      · rw [ite_eq_left (Finsupp.mem_support_iff.mpr h), ite_eq_right h, hp]

/-! ### The Leibniz rule -/

/-- **The Leibniz rule**, `∂_μ (P Q) = ∑_(ν + ρ = μ) (∂_ν P) (∂_ρ Q)`, the several-variable form
of `Polynomial.hasseDeriv_mul`. It is the substitution formula together with the fact that the
substitution is a ring homomorphism. -/
theorem hasseDeriv_mul [DecidableEq σ] (μ : σ →₀ ℕ) (P Q : MvPolynomial σ R) :
    hasseDeriv μ (P * Q)
      = ∑ x ∈ Finset.antidiagonal μ, hasseDeriv x.1 P * hasseDeriv x.2 Q := by
  classical
  rw [← coeff_taylor, map_mul, coeff_mul]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [coeff_taylor, coeff_taylor]

/-! ### The Taylor expansion at a point -/

/-- **The Taylor expansion**, `P (x + y) = ∑ μ, (∂_μ P)(x) y^μ`. The finset `s` may be any one
containing every order at which the Hasse derivative survives. -/
theorem eval_add_eq_sum_hasseDeriv (P : MvPolynomial σ R) (x y : σ → R)
    {s : Finset (σ →₀ ℕ)} (hs : ∀ μ, hasseDeriv μ P ≠ 0 → μ ∈ s) :
    eval (x + y) P = ∑ μ ∈ s, eval x (hasseDeriv μ P) * μ.prod fun j k ↦ y j ^ k := by
  classical
  have hev : ∀ Q : MvPolynomial σ R,
      eval₂ (eval x) y (aeval (fun j ↦ C (X j) + X j) Q : MvPolynomial σ (MvPolynomial σ R))
        = eval (x + y) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, eval₂_add, hp, hq, map_add]
    | mul_X p j hp =>
        rw [map_mul, aeval_X, eval₂_mul, hp, map_mul, eval_X]
        simp [Pi.add_apply]
  have hsub : (aeval (fun j ↦ C (X j) + X j) P :
      MvPolynomial σ (MvPolynomial σ R)).support ⊆ s := fun μ hμ ↦
    hs μ (by rw [← coeff_taylor]; exact mem_support_iff.mp hμ)
  rw [← hev P, eval₂_eq]
  refine Eq.trans (Finset.sum_subset hsub fun μ _ hμ ↦ ?_) (Finset.sum_congr rfl fun μ _ ↦ ?_)
  · rw [notMem_support_iff.mp hμ, map_zero, zero_mul]
  · rw [coeff_taylor]
    rfl

/-! ### Acceptance criteria -/

/-- **Acceptance test: the Leibniz rule.** -/
example [DecidableEq σ] (μ : σ →₀ ℕ) (P Q : MvPolynomial σ R) :
    hasseDeriv μ (P * Q)
      = ∑ x ∈ Finset.antidiagonal μ, hasseDeriv x.1 P * hasseDeriv x.2 Q :=
  hasseDeriv_mul μ P Q

/-- **Acceptance test: the Taylor expansion.** -/
example (P : MvPolynomial σ R) (x y : σ → R) {s : Finset (σ →₀ ℕ)}
    (hs : ∀ μ, hasseDeriv μ P ≠ 0 → μ ∈ s) :
    eval (x + y) P = ∑ μ ∈ s, eval x (hasseDeriv μ P) * μ.prod fun j k ↦ y j ^ k :=
  eval_add_eq_sum_hasseDeriv P x y hs

end MvPolynomial

end
end
end Upstream46

-- Upstream file DiophantineApproximation/WeightedOrder.lean
section Upstream47
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# The weighted order of a multivariate polynomial

Give each variable a weight `w j : ℝ≥0∞` and the monomial `X^μ` the weight `∑ j, μ j * w j`. The
**weighted order** of a polynomial is the least weight of a monomial occurring in it, and `⊤` for
the zero polynomial, which has no monomials at all — the empty infimum. It is the exact dual of
Mathlib's `MvPolynomial.weightedTotalDegree`, and it is what the index of Layer 2.3 becomes once
the polynomial has been translated so that the point in question is the origin.

The content of the file is one theorem: the weighted order is **additive on products** over a
ring with no zero divisors. The usual proof picks a monomial order refining the weight, so as to
name a unique lowest term in each factor; that needs a well-order on the variables, which the
statement does not mention. The proof here does not order anything. The lowest weighted
homogeneous parts `P₀` and `Q₀` of the two factors are polynomials, not terms, and the identity
`coeff μ (P * Q) = coeff μ (P₀ * Q₀)` at every `μ` of the lowest weight holds because a pair from
the antidiagonal with both coefficients nonzero cannot have either weight above its minimum
without pushing the other below it. Then `P₀ * Q₀ ≠ 0` is all that is left, and that is where the
hypothesis on the ring enters — the one place it is used.

## Main results

* `MvPolynomial.weightedOrder`: the definition, as a `Finset.inf` over the support, so that the
  zero polynomial gets `⊤` from `Finset.inf_empty` and not from a special case.
* `MvPolynomial.weightedOrder_eq_top_iff`: `⊤` exactly at the zero polynomial, provided no
  variable has infinite weight.
* `MvPolynomial.le_weightedOrder_add`: the ultrametric inequality, with no hypothesis at all.
* `MvPolynomial.weightedOrder_mul`: **additivity on products**, and `weightedOrder_pow` with it.
* `MvPolynomial.weightedOrder_map`: a ring homomorphism that is injective changes nothing.

## Implementation notes

⚠ **The weights are `ℝ≥0∞`, and `⊤` is a real value, not a junk one.** A variable of weight `⊤`
is one that the order is unwilling to see: every polynomial in which it occurs at all has order
`⊤`. That is the only reason `weightedOrder_eq_top_iff` and `weightedOrder_mul` carry the
hypothesis `∀ j, w j ≠ ⊤`, and it is the only hypothesis either of them carries. Layer 2.3
supplies weights of the form `ENNReal.ofReal _`, which are never `⊤`, so the hypothesis
disappears there.

⚠ **Nothing is assumed about `σ`.** In particular the variables are not ordered, not well-ordered
and not finite in number, and the weights are not assumed positive, injective or anything else. A
weight of `0` is allowed and makes its variable invisible to the order.

⚠ **`NoZeroDivisors` is used once**, to know `P₀ * Q₀ ≠ 0`. Everything else in the file, the
inequality `weightedOrder P + weightedOrder Q ≤ weightedOrder (P * Q)` included, holds over any
commutative semiring, and a rejection test below shows that the missing inequality really does
fail without it.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
§6.3 — the index of 6.3.2 is the weighted order of the translated polynomial, and its
multiplicativity is the first of the valuation properties collected there.

This is Layer 2.3 of the `DiophantineApproximation` roadmap.
-/

section

noncomputable section

open scoped ENNReal

namespace Finsupp

/-- The weight of an exponent is finite as soon as the weight of every variable is. -/
theorem weight_ne_top {σ : Type*} {w : σ → ℝ≥0∞} (hw : ∀ j, w j ≠ ⊤) (μ : σ →₀ ℕ) :
    Finsupp.weight w μ ≠ ⊤ := by
  rw [Finsupp.weight_apply, Finsupp.sum, ← lt_top_iff_ne_top, ENNReal.sum_lt_top]
  exact fun j _ ↦ lt_top_iff_ne_top.mpr
    (by rw [nsmul_eq_mul]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hw j))

end Finsupp

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R] {w : σ → ℝ≥0∞} {μ : σ →₀ ℕ} {P Q : MvPolynomial σ R}

/-- **The weighted order** of `P`: the least weight `∑ j, μ j * w j` of a monomial `X^μ`
occurring in `P`, and `⊤` for `P = 0`. -/
def weightedOrder (w : σ → ℝ≥0∞) (P : MvPolynomial σ R) : ℝ≥0∞ :=
  P.support.inf (Finsupp.weight w)

/-- A monomial occurring in `P` has weight at least the weighted order. -/
theorem weightedOrder_le_of_coeff_ne_zero (h : P.coeff μ ≠ 0) :
    weightedOrder w P ≤ Finsupp.weight w μ :=
  Finset.inf_le (mem_support_iff.mpr h)

/-- The weighted order is the greatest lower bound: to bound it from below, bound every monomial
that occurs. -/
theorem le_weightedOrder {c : ℝ≥0∞} (h : ∀ μ, P.coeff μ ≠ 0 → c ≤ Finsupp.weight w μ) :
    c ≤ weightedOrder w P :=
  Finset.le_inf fun _ hμ ↦ h _ (mem_support_iff.mp hμ)

/-- The weighted order of a nonzero polynomial is the weight of one of its monomials. -/
theorem exists_coeff_ne_zero_weightedOrder_eq (w : σ → ℝ≥0∞) (hP : P ≠ 0) :
    ∃ μ, P.coeff μ ≠ 0 ∧ weightedOrder w P = Finsupp.weight w μ := by
  obtain ⟨μ, hμ, h⟩ :=
    Finset.exists_mem_eq_inf P.support (support_nonempty.mpr hP) (Finsupp.weight w)
  exact ⟨μ, mem_support_iff.mp hμ, h⟩

@[simp]
theorem weightedOrder_zero : weightedOrder w (0 : MvPolynomial σ R) = ⊤ := by
  rw [weightedOrder, support_zero, Finset.inf_empty]

/-- **The weighted order is `⊤` exactly at the zero polynomial**, provided no variable is given
infinite weight. -/
theorem weightedOrder_eq_top_iff (hw : ∀ j, w j ≠ ⊤) : weightedOrder w P = ⊤ ↔ P = 0 := by
  refine ⟨fun h ↦ by_contra fun hP ↦ ?_, fun h ↦ by rw [h, weightedOrder_zero]⟩
  obtain ⟨μ, _, hval⟩ := exists_coeff_ne_zero_weightedOrder_eq w hP
  exact Finsupp.weight_ne_top hw μ (hval ▸ h)

/-- The weight of a monomial is its weighted order. -/
theorem weightedOrder_monomial {a : R} (ha : a ≠ 0) :
    weightedOrder w (monomial μ a) = Finsupp.weight w μ := by
  classical
  rw [weightedOrder, support_monomial, ite_eq_right ha, Finset.inf_singleton]

@[simp]
theorem weightedOrder_one [Nontrivial R] : weightedOrder w (1 : MvPolynomial σ R) = 0 := by
  have h1 : (1 : MvPolynomial σ R) = monomial 0 1 := by rw [monomial_zero', C_1]
  rw [h1, weightedOrder_monomial (one_ne_zero (α := R)), map_zero]

/-- **The ultrametric inequality.** No hypothesis: at `P + Q = 0` the left side is at most `⊤`. -/
theorem le_weightedOrder_add (w : σ → ℝ≥0∞) (P Q : MvPolynomial σ R) :
    min (weightedOrder w P) (weightedOrder w Q) ≤ weightedOrder w (P + Q) := by
  refine le_weightedOrder fun μ hμ ↦ ?_
  have hor : P.coeff μ ≠ 0 ∨ Q.coeff μ ≠ 0 := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    exact hμ (by simp [hc.1, hc.2])
  rcases hor with h | h
  · exact le_trans (min_le_left _ _) (weightedOrder_le_of_coeff_ne_zero h)
  · exact le_trans (min_le_right _ _) (weightedOrder_le_of_coeff_ne_zero h)

/-- A bound below on `weightedOrder w Q + c` is a bound on the weight of every monomial of `Q`
raised by `c`; the zero polynomial is the case where there are none. -/
theorem le_weightedOrder_add_const {c A : ℝ≥0∞}
    (h : ∀ μ, Q.coeff μ ≠ 0 → A ≤ Finsupp.weight w μ + c) : A ≤ weightedOrder w Q + c := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · rw [weightedOrder_zero, top_add]; exact le_top
  · obtain ⟨μ, hμ, hval⟩ := exists_coeff_ne_zero_weightedOrder_eq w hQ
    rw [hval]
    exact h μ hμ

/-- **Half of multiplicativity**, and the half that needs nothing: every monomial of a product is
a sum of a monomial of each factor. -/
theorem add_le_weightedOrder_mul (w : σ → ℝ≥0∞) (P Q : MvPolynomial σ R) :
    weightedOrder w P + weightedOrder w Q ≤ weightedOrder w (P * Q) := by
  classical
  refine le_weightedOrder fun μ hμ ↦ ?_
  rw [coeff_mul] at hμ
  obtain ⟨⟨a, b⟩, hab, H⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  rw [Finset.mem_antidiagonal] at hab
  calc weightedOrder w P + weightedOrder w Q
      ≤ Finsupp.weight w a + Finsupp.weight w b :=
        add_le_add (weightedOrder_le_of_coeff_ne_zero (left_ne_zero_of_mul H))
          (weightedOrder_le_of_coeff_ne_zero (right_ne_zero_of_mul H))
    _ = Finsupp.weight w μ := by rw [← map_add, hab]

/-- **The weighted order is additive on products.** The hypothesis on the ring is used once, to
know that the product of the two lowest weighted homogeneous parts is not zero. -/
theorem weightedOrder_mul [NoZeroDivisors R] (hw : ∀ j, w j ≠ ⊤) (P Q : MvPolynomial σ R) :
    weightedOrder w (P * Q) = weightedOrder w P + weightedOrder w Q := by
  classical
  rcases eq_or_ne P 0 with rfl | hP
  · rw [zero_mul, weightedOrder_zero, top_add]
  rcases eq_or_ne Q 0 with rfl | hQ
  · rw [mul_zero, weightedOrder_zero, add_top]
  refine le_antisymm ?_ (add_le_weightedOrder_mul w P Q)
  obtain ⟨ν, hν, hmν⟩ := exists_coeff_ne_zero_weightedOrder_eq w hP
  obtain ⟨ρ, hρ, hmρ⟩ := exists_coeff_ne_zero_weightedOrder_eq w hQ
  set m := weightedOrder w P with hm
  set n := weightedOrder w Q with hn
  have hmtop : m ≠ ⊤ := hmν ▸ Finsupp.weight_ne_top hw ν
  have hntop : n ≠ ⊤ := hmρ ▸ Finsupp.weight_ne_top hw ρ
  have hP₀ : weightedHomogeneousComponent w m P ≠ 0 := fun h ↦ hν <| by
    have h2 := coeff_weightedHomogeneousComponent (w := w) m P ν
    rw [h, ite_eq_left hmν.symm] at h2
    simpa using h2.symm
  have hQ₀ : weightedHomogeneousComponent w n Q ≠ 0 := fun h ↦ hρ <| by
    have h2 := coeff_weightedHomogeneousComponent (w := w) n Q ρ
    rw [h, ite_eq_left hmρ.symm] at h2
    simpa using h2.symm
  obtain ⟨μ, hμ⟩ := ne_zero_iff.mp (mul_ne_zero hP₀ hQ₀)
  have hdeg : Finsupp.weight w μ = m + n :=
    IsWeightedHomogeneous.mul (weightedHomogeneousComponent_isWeightedHomogeneous m P)
      (weightedHomogeneousComponent_isWeightedHomogeneous n Q) hμ
  have key : ∀ p : (σ →₀ ℕ) × (σ →₀ ℕ), p.1 + p.2 = μ → P.coeff p.1 ≠ 0 → Q.coeff p.2 ≠ 0 →
      Finsupp.weight w p.1 = m ∧ Finsupp.weight w p.2 = n := by
    intro p hp h1 h2
    have e1 : m ≤ Finsupp.weight w p.1 := weightedOrder_le_of_coeff_ne_zero h1
    have e2 : n ≤ Finsupp.weight w p.2 := weightedOrder_le_of_coeff_ne_zero h2
    have esum : Finsupp.weight w p.1 + Finsupp.weight w p.2 = m + n := by
      rw [← map_add, hp, hdeg]
    exact ⟨(ENNReal.add_left_inj hntop).mp (le_antisymm
        (le_trans (add_le_add le_rfl e2) (le_of_eq esum)) (add_le_add e1 le_rfl)),
      (ENNReal.add_right_inj hmtop).mp (le_antisymm
        (le_trans (add_le_add e1 le_rfl) (le_of_eq esum)) (add_le_add le_rfl e2))⟩
  have hcoeff : (P * Q).coeff μ = (weightedHomogeneousComponent w m P *
      weightedHomogeneousComponent w n Q).coeff μ := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
    by_cases h1 : P.coeff p.1 = 0
    · rw [h1]; simp
    by_cases h2 : Q.coeff p.2 = 0
    · rw [h2]; simp
    obtain ⟨e1, e2⟩ := key p hp h1 h2
    rw [ite_eq_left e1, ite_eq_left e2]
  calc weightedOrder w (P * Q)
      ≤ Finsupp.weight w μ := weightedOrder_le_of_coeff_ne_zero (hcoeff ▸ hμ)
    _ = m + n := hdeg

/-- **The weighted order of a power.** At `n = 0` both sides are `0`, including at `P = 0`. -/
theorem weightedOrder_pow [NoZeroDivisors R] [Nontrivial R] (hw : ∀ j, w j ≠ ⊤)
    (P : MvPolynomial σ R) (k : ℕ) : weightedOrder w (P ^ k) = k * weightedOrder w P := by
  induction k with
  | zero => rw [pow_zero, weightedOrder_one, Nat.cast_zero, zero_mul]
  | succ k ih =>
      rw [pow_succ, weightedOrder_mul hw, ih, Nat.cast_succ, add_mul, one_mul]

/-- Renaming the coefficients along an injective ring homomorphism changes nothing: the support
is the same. -/
theorem weightedOrder_map {S : Type*} [CommSemiring S] {f : R →+* S}
    (hf : Function.Injective f) (P : MvPolynomial σ R) :
    weightedOrder w (map f P) = weightedOrder w P := by
  rw [weightedOrder, weightedOrder, support_map_of_injective P hf]

/-- **Homogeneity in the weights.** The hypothesis is needed only at `P = 0`, where the right
side is `c * ⊤`. -/
theorem weightedOrder_const_mul {c : ℝ≥0∞} (hc : c ≠ 0) (w : σ → ℝ≥0∞) (P : MvPolynomial σ R) :
    weightedOrder (fun j ↦ c * w j) P = c * weightedOrder w P := by
  have hweight : ∀ μ : σ →₀ ℕ,
      Finsupp.weight (fun j ↦ c * w j) μ = c * Finsupp.weight w μ := by
    intro μ
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [nsmul_eq_mul, nsmul_eq_mul, mul_left_comm]
  rcases eq_or_ne P 0 with rfl | hP
  · rw [weightedOrder_zero, weightedOrder_zero, ENNReal.mul_top hc]
  obtain ⟨μ, hμ, hval⟩ := exists_coeff_ne_zero_weightedOrder_eq w hP
  refine le_antisymm ?_ (le_weightedOrder fun ν hν ↦ ?_)
  · rw [hval, ← hweight μ]
    exact weightedOrder_le_of_coeff_ne_zero hμ
  · rw [hweight ν]
    gcongr
    exact weightedOrder_le_of_coeff_ne_zero hν

/-! ### Acceptance criteria -/

/-- **Acceptance test: the order of a monomial is the weight of its exponent.** -/
example {a : R} (ha : a ≠ 0) : weightedOrder w (monomial μ a) = Finsupp.weight w μ :=
  weightedOrder_monomial ha

/-- **Acceptance test: additivity on products.** -/
example [NoZeroDivisors R] (hw : ∀ j, w j ≠ ⊤) (P Q : MvPolynomial σ R) :
    weightedOrder w (P * Q) = weightedOrder w P + weightedOrder w Q :=
  weightedOrder_mul hw P Q

/-- **Rejection test: `NoZeroDivisors` is not decoration.** Over `ZMod 4` the product of
`2 X` with itself is `0`, whose order is `⊤`, while the two orders add up to `2`. -/
example : weightedOrder (fun _ ↦ (1 : ℝ≥0∞))
      ((C 2 * X () : MvPolynomial Unit (ZMod 4)) * (C 2 * X ())) = ⊤ ∧
    weightedOrder (fun _ ↦ (1 : ℝ≥0∞)) (C 2 * X () : MvPolynomial Unit (ZMod 4))
      + weightedOrder (fun _ ↦ (1 : ℝ≥0∞)) (C 2 * X () : MvPolynomial Unit (ZMod 4)) = 2 := by
  have h2 : (2 : ZMod 4) ≠ 0 := by decide
  have horder : weightedOrder (fun _ ↦ (1 : ℝ≥0∞))
      (C 2 * X () : MvPolynomial Unit (ZMod 4)) = 1 := by
    rw [C_mul_X_eq_monomial, weightedOrder_monomial h2]
    simp [Finsupp.weight_single]
  refine ⟨?_, by rw [horder]; norm_num⟩
  rw [C_mul_X_eq_monomial, monomial_mul_monomial, show (2 : ZMod 4) * 2 = 0 from by decide,
    monomial_zero, weightedOrder_zero]

/-- **Rejection test: a variable of infinite weight.** Then `weightedOrder w P = ⊤` no longer
says that `P` is zero, which is why `weightedOrder_eq_top_iff` asks for finite weights. -/
example : weightedOrder (fun _ ↦ (⊤ : ℝ≥0∞)) (X () : MvPolynomial Unit ℚ) = ⊤ ∧
    (X () : MvPolynomial Unit ℚ) ≠ 0 := by
  refine ⟨?_, X_ne_zero ()⟩
  have hX : (X () : MvPolynomial Unit ℚ) = monomial (Finsupp.single () 1) 1 := by
    rw [← C_mul_X_eq_monomial, C_1, one_mul]
  rw [hX, weightedOrder_monomial (one_ne_zero (α := ℚ))]
  simp [Finsupp.weight_single]

end MvPolynomial

end

end

end Upstream47

-- Upstream file DiophantineApproximation/PolynomialIndex.lean
section Upstream48
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/







-- Used only by the acceptance criteria.


/-!
# The index of a polynomial at a point

Fix weights `d j` on the variables. The **index** of `P` at `α` is the least weighted order
`∑ j, μ j / d j` of a Hasse derivative `∂_μ P` that does not vanish at `α`, and `⊤` when there is
none, which happens only for `P = 0`. It measures how strongly `P` vanishes at `α`, counting a
derivative in the variable `j` as `1 / d j` of a vanishing; in Roth's theorem the `d j` are the
degrees of `P` in each variable, so that the index lies between `0` and the number of variables.

The file is short because the index is not a new construction. Translating `P` so that `α`
becomes the origin turns the Hasse derivatives at `α` into the coefficients at `0`:
`coeff μ (P (X + α)) = (∂_μ P)(α)`, which is the Taylor expansion of Layer 2.1 read as a
statement about one polynomial rather than two. So the index is the **weighted order of the
translate**, and every property the roadmap asks for is a property of the weighted order —
proved once, in `DiophantineApproximation/WeightedOrder.lean`, for a polynomial in any variables
over any commutative semiring.

## Main results

* `MvPolynomial.taylorAt` and `MvPolynomial.coeff_taylorAt`: the translation `P ↦ P (X + α)`,
  whose coefficients are the Hasse derivatives of `P` at `α`. It is the several-variable form of
  `Polynomial.taylor`, which Mathlib has only in one variable.
* `MvPolynomial.index`: **the index** (Bombieri–Gubler 6.3.2), and
  `MvPolynomial.index_eq_weightedOrder`, the identity the rest of the file runs on.
* `MvPolynomial.index_eq_top_iff`: `⊤` exactly at `P = 0`.
* `MvPolynomial.le_index_add` and `MvPolynomial.index_mul`: **the index is a valuation**, the
  second over a domain, in any characteristic.
* `MvPolynomial.index_le_hasseDeriv_add`: differentiating `μ` times costs at most the weight of
  `μ`, which is the form Roth's lemma uses.
* `MvPolynomial.index_map`, `MvPolynomial.index_taylorAt` and
  `MvPolynomial.index_const_mul_weights`: invariance under an injective ring homomorphism, under
  translation of the point to the origin, and homogeneity in the weights.
* `MvPolynomial.index_of_unique`: in one variable with weight `1` the index is
  `Polynomial.rootMultiplicity`, which is the test that the definition means what it should.

## Implementation notes

⚠ **Hasse derivatives, not `pderiv` — and this is where Layer 2.1 pays.** In characteristic `p`
the ordinary partial derivative of `X^p` is zero, so a `pderiv`-based index would report `⊤` for
polynomials that do not vanish identically, and the valuation properties would be false. The
rejection test below is `X ^ 2` over `ZMod 2`: its index at the origin is `2`, while its `pderiv`
is `0`.

⚠ **The whole milestone is one identity about coefficients.** `coeff_taylorAt` says that the
index is the weighted order of the translate; `index_eq_weightedOrder` says it in the form the
proofs use; everything else in this file is three lines of rewriting. In particular
multiplicativity is *not* proved here — it is `MvPolynomial.weightedOrder_mul`, a statement about
supports with no derivative and no point in it.

⚠ **`0 ≤ d j` is enough; strict positivity is never used.** Bombieri–Gubler ask for `d j > 0`,
and the theorems below ask only that the weights be nonnegative, which is what turns
`ENNReal.ofReal (∑ j, μ j / d j)` into a sum of weights. The reason to keep reading `d j > 0`
anyway is that Lean's `k / 0 = 0` makes a variable of weight `0` *invisible* to the index rather
than making the index infinite, which is the opposite of the intended degenerate behaviour: with
`d j = 0` the index of `X j` is `0`, not `⊤`. The generalisation is therefore harmless and the
reading is not.

⚠ **The nonvanishing hypothesis of `index_of_unique` is Mathlib's junk value, not ours.**
`index d α 0 = ⊤` is the correct value of a valuation at `0`, while
`Polynomial.rootMultiplicity a 0 = 0`; the two agree exactly when `P ≠ 0`.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Definition 6.3.2 and the valuation properties collected after it.

This is Layer 2.3 of the `DiophantineApproximation` roadmap.
-/

section

noncomputable section

open scoped ENNReal

namespace MvPolynomial

variable {σ R : Type*} [CommRing R]

/-! ### Translation to the origin -/

/-- **Translation**: `taylorAt α P` is `P (X + α)`, the several-variable `Polynomial.taylor`. -/
def taylorAt (α : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun j ↦ X j + C (α j)

@[simp]
theorem taylorAt_X (α : σ → R) (j : σ) : taylorAt α (X j) = X j + C (α j) :=
  aeval_X _ _

theorem taylorAt_C (α : σ → R) (a : R) : taylorAt α (C a) = C a :=
  aeval_C _ _

/-- Translating twice translates by the sum. -/
theorem taylorAt_comp (α β : σ → R) : (taylorAt α).comp (taylorAt β) = taylorAt (α + β) := by
  refine MvPolynomial.algHom_ext fun j ↦ ?_
  rw [AlgHom.comp_apply, taylorAt_X, map_add, taylorAt_X, taylorAt_C, taylorAt_X, add_assoc,
    ← C_add]
  rfl

theorem taylorAt_taylorAt (α β : σ → R) (P : MvPolynomial σ R) :
    taylorAt α (taylorAt β P) = taylorAt (α + β) P :=
  AlgHom.congr_fun (taylorAt_comp α β) P

@[simp]
theorem taylorAt_zero (P : MvPolynomial σ R) : taylorAt (0 : σ → R) P = P := by
  have h : taylorAt (0 : σ → R) = AlgHom.id R (MvPolynomial σ R) :=
    MvPolynomial.algHom_ext fun j ↦ by simp
  rw [h, AlgHom.id_apply]

/-- Translation is injective, being invertible: `⊤` below is a value of the index and not a
failure of one. -/
theorem taylorAt_eq_zero_iff {α : σ → R} {P : MvPolynomial σ R} :
    taylorAt α P = 0 ↔ P = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have h2 := congrArg (taylorAt (-α)) h
  rwa [map_zero, taylorAt_taylorAt, neg_add_cancel, taylorAt_zero] at h2

/-- The substitution formula of Layer 2.1, with the first family of variables specialised to the
point `α`. -/
theorem map_eval_aeval (α : σ → R) (P : MvPolynomial σ R) :
    map (eval α) (aeval (fun j ↦ C (X j) + X j) P : MvPolynomial σ (MvPolynomial σ R))
      = taylorAt α P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      rw [aeval_C, show algebraMap R (MvPolynomial σ (MvPolynomial σ R)) a = C (C a) from rfl,
        map_C, eval_C, taylorAt_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp =>
      simp only [map_mul, aeval_X, taylorAt_X, map_add, map_C, eval_X, map_X, hp]
      ring

/-- **The coefficients of the translate are the Hasse derivatives at the point.** This one
identity is the whole of Layer 2.3. -/
theorem coeff_taylorAt (α : σ → R) (P : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (taylorAt α P).coeff μ = eval α (hasseDeriv μ P) := by
  rw [← map_eval_aeval, coeff_map, coeff_taylor]

/-- Translation commutes with a change of coefficient ring. -/
theorem map_taylorAt {S : Type*} [CommRing S] (f : R →+* S) (α : σ → R) (P : MvPolynomial σ R) :
    map f (taylorAt α P) = taylorAt (fun j ↦ f (α j)) (map f P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [taylorAt_C, map_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, taylorAt_X, map_add, map_X, map_C, hp]

/-! ### The index -/

variable (d : σ → ℝ)

/-- **Layer 2.3. The index of `P` at `α` with respect to the weights `d`** (Bombieri–Gubler,
Definition 6.3.2): the least weighted order `∑ j, μ j / d j` of a Hasse derivative that does not
vanish at `α`. It is `⊤` exactly at `P = 0`, which is its value as a valuation and not a junk
value. -/
def index (d : σ → ℝ) (α : σ → R) (P : MvPolynomial σ R) : ℝ≥0∞ :=
  ⨅ (μ : σ →₀ ℕ) (_ : eval α (hasseDeriv μ P) ≠ 0), ENNReal.ofReal (μ.sum fun j k ↦ k / d j)

/-- A Hasse derivative that survives at `α` bounds the index from above. -/
theorem index_le {α : σ → R} {P : MvPolynomial σ R} {μ : σ →₀ ℕ}
    (h : eval α (hasseDeriv μ P) ≠ 0) :
    index d α P ≤ ENNReal.ofReal (μ.sum fun j k ↦ k / d j) :=
  iInf_le_of_le μ (iInf_le _ h)

/-- The index is the greatest lower bound: to bound it from below, bound every surviving Hasse
derivative. -/
theorem le_index {α : σ → R} {P : MvPolynomial σ R} {c : ℝ≥0∞}
    (h : ∀ μ : σ →₀ ℕ, eval α (hasseDeriv μ P) ≠ 0 →
      c ≤ ENNReal.ofReal (μ.sum fun j k ↦ k / d j)) : c ≤ index d α P :=
  le_iInf fun μ ↦ le_iInf fun hμ ↦ h μ hμ

@[simp]
theorem index_zero (α : σ → R) : index d α (0 : MvPolynomial σ R) = ⊤ := by
  simp [index]

end MvPolynomial

namespace Finsupp

/-- The weight attached to `d` is the sum the index is defined by. Nonnegative weights are what
lets the single `ENNReal.ofReal` of the definition be distributed over the sum. -/
theorem weight_ofReal_inv {σ : Type*} (d : σ → ℝ) (hd : ∀ j, 0 ≤ d j) (μ : σ →₀ ℕ) :
    Finsupp.weight (fun j ↦ ENNReal.ofReal (d j)⁻¹) μ
      = ENNReal.ofReal (μ.sum fun j k ↦ k / d j) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    ENNReal.ofReal_sum_of_nonneg fun j _ ↦ div_nonneg (Nat.cast_nonneg _) (hd j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    div_eq_mul_inv]

end Finsupp

namespace MvPolynomial

variable {σ R : Type*} [CommRing R] (d : σ → ℝ)

/-- **The index is the weighted order of the translate.** Everything below is this identity and
a theorem of `DiophantineApproximation/WeightedOrder.lean`. -/
theorem index_eq_weightedOrder (hd : ∀ j, 0 ≤ d j) (α : σ → R) (P : MvPolynomial σ R) :
    index d α P = weightedOrder (fun j ↦ ENNReal.ofReal (d j)⁻¹) (taylorAt α P) := by
  refine le_antisymm (le_weightedOrder fun μ hμ ↦ ?_) (le_index d fun μ hμ ↦ ?_)
  · rw [Finsupp.weight_ofReal_inv d hd]
    exact index_le d (by rwa [coeff_taylorAt] at hμ)
  · rw [← Finsupp.weight_ofReal_inv d hd]
    exact weightedOrder_le_of_coeff_ne_zero (by rwa [coeff_taylorAt])

/-- **The index is `⊤` exactly at the zero polynomial.** -/
theorem index_eq_top_iff (hd : ∀ j, 0 ≤ d j) (α : σ → R) (P : MvPolynomial σ R) :
    index d α P = ⊤ ↔ P = 0 := by
  rw [index_eq_weightedOrder d hd, weightedOrder_eq_top_iff fun _ ↦ ENNReal.ofReal_ne_top,
    taylorAt_eq_zero_iff]

/-- **The ultrametric inequality.** -/
theorem le_index_add (hd : ∀ j, 0 ≤ d j) (α : σ → R) (P Q : MvPolynomial σ R) :
    min (index d α P) (index d α Q) ≤ index d α (P + Q) := by
  rw [index_eq_weightedOrder d hd, index_eq_weightedOrder d hd, index_eq_weightedOrder d hd,
    map_add]
  exact le_weightedOrder_add _ _ _

/-- **The index is a valuation on a domain** — in any characteristic, because the derivatives are
Hasse derivatives, and under `NoZeroDivisors` alone, which is one hypothesis less than a domain:
nothing here needs `R` to be nontrivial. -/
theorem index_mul [NoZeroDivisors R] (hd : ∀ j, 0 ≤ d j) (α : σ → R) (P Q : MvPolynomial σ R) :
    index d α (P * Q) = index d α P + index d α Q := by
  rw [index_eq_weightedOrder d hd, index_eq_weightedOrder d hd, index_eq_weightedOrder d hd,
    map_mul, weightedOrder_mul fun _ ↦ ENNReal.ofReal_ne_top]

/-- The index of a power. -/
theorem index_pow [NoZeroDivisors R] [Nontrivial R] (hd : ∀ j, 0 ≤ d j) (α : σ → R)
    (P : MvPolynomial σ R) (k : ℕ) :
    index d α (P ^ k) = k * index d α P := by
  rw [index_eq_weightedOrder d hd, index_eq_weightedOrder d hd, map_pow,
    weightedOrder_pow (fun _ ↦ ENNReal.ofReal_ne_top)]

/-- **Differentiating costs at most the weight of the order.** This is the estimate Roth's lemma
uses, in the form that avoids truncated subtraction in `ℝ≥0∞`. -/
theorem index_le_hasseDeriv_add (hd : ∀ j, 0 ≤ d j) (α : σ → R) (P : MvPolynomial σ R)
    (μ : σ →₀ ℕ) :
    index d α P
      ≤ index d α (hasseDeriv μ P) + ENNReal.ofReal (μ.sum fun j k ↦ k / d j) := by
  rw [index_eq_weightedOrder d hd, index_eq_weightedOrder d hd, ← Finsupp.weight_ofReal_inv d hd]
  refine le_weightedOrder_add_const fun ν hν ↦ ?_
  rw [coeff_taylorAt, hasseDeriv_comp, map_nsmul] at hν
  have hne : eval α (hasseDeriv (ν + μ) P) ≠ 0 := fun h ↦ hν (by rw [h, smul_zero])
  calc weightedOrder (fun j ↦ ENNReal.ofReal (d j)⁻¹) (taylorAt α P)
      ≤ Finsupp.weight (fun j ↦ ENNReal.ofReal (d j)⁻¹) (ν + μ) :=
        weightedOrder_le_of_coeff_ne_zero (by rw [coeff_taylorAt]; exact hne)
    _ = _ := map_add _ _ _

/-- **Invariance under an injective change of coefficient ring.** -/
theorem index_map {S : Type*} [CommRing S] {f : R →+* S} (hf : Function.Injective f)
    (hd : ∀ j, 0 ≤ d j) (α : σ → R) (P : MvPolynomial σ R) :
    index d (fun j ↦ f (α j)) (map f P) = index d α P := by
  rw [index_eq_weightedOrder d hd, index_eq_weightedOrder d hd, ← map_taylorAt,
    weightedOrder_map hf]

/-- **Invariance under translation of the point to the origin.** -/
theorem index_taylorAt (hd : ∀ j, 0 ≤ d j) (α : σ → R) (P : MvPolynomial σ R) :
    index d 0 (taylorAt α P) = index d α P := by
  rw [index_eq_weightedOrder d hd, index_eq_weightedOrder d hd, taylorAt_zero]

/-- **Homogeneity in the weights**: scaling every `d j` scales the index inversely. -/
theorem index_const_mul_weights {c : ℝ} (hc : 0 < c) (hd : ∀ j, 0 ≤ d j) (α : σ → R)
    (P : MvPolynomial σ R) :
    index (fun j ↦ c * d j) α P = ENNReal.ofReal c⁻¹ * index d α P := by
  have hcd : ∀ j, 0 ≤ c * d j := fun j ↦ mul_nonneg hc.le (hd j)
  have hw : (fun j ↦ ENNReal.ofReal (c * d j)⁻¹)
      = fun j ↦ ENNReal.ofReal c⁻¹ * ENNReal.ofReal (d j)⁻¹ := by
    funext j
    rw [mul_inv, ENNReal.ofReal_mul (by positivity)]
  rw [index_eq_weightedOrder _ hcd, index_eq_weightedOrder d hd, hw,
    weightedOrder_const_mul (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc)).ne' _ _]

/-! ### One variable: the index is the multiplicity of the root -/

/-- Evaluation of a polynomial in one variable, read through `MvPolynomial.uniqueAlgEquiv`. -/
theorem eval_eq_polynomial_eval [Unique σ] (a : R) (P : MvPolynomial σ R) :
    eval (fun _ ↦ a) P = Polynomial.eval a (uniqueAlgEquiv R σ P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

/-- **In one variable with weight `1` the index is the multiplicity of the root.** The
nonvanishing hypothesis is forced by `Polynomial.rootMultiplicity a 0 = 0`, where the index is
`⊤`. -/
theorem index_of_unique [Unique σ] (a : R) {P : MvPolynomial σ R} (hP : P ≠ 0) :
    index (fun _ ↦ 1) (fun _ ↦ a) P
      = ((uniqueAlgEquiv R σ P).rootMultiplicity a : ℝ≥0∞) := by
  set p : Polynomial R := uniqueAlgEquiv R σ P with hpdef
  have hp0 : p ≠ 0 := fun h ↦ hP ((uniqueAlgEquiv R σ).injective (by rw [← hpdef, h, map_zero]))
  have htp : Polynomial.taylor a p ≠ 0 := fun h ↦ hp0 (Polynomial.taylor_injective a
    (by rw [h, map_zero]))
  set m : ℕ := (Polynomial.taylor a p).natTrailingDegree with hmdef
  have hroot : p.rootMultiplicity a = m := by
    rw [hmdef, Polynomial.taylor_apply, Polynomial.rootMultiplicity_eq_natTrailingDegree]
  have hkey : ∀ k : ℕ, eval (fun _ ↦ a) (hasseDeriv (Finsupp.single default k) P)
      = (Polynomial.taylor a p).coeff k := by
    intro k
    rw [eval_eq_polynomial_eval, uniqueAlgEquiv_hasseDeriv, Polynomial.taylor_coeff, ← hpdef]
  have hweight : ∀ k : ℕ,
      ((Finsupp.single (default : σ) k).sum fun _ e ↦ (e : ℝ) / 1) = (k : ℝ) := by
    intro k
    rw [Finsupp.sum_single_index (by norm_num), div_one]
  rw [hroot]
  refine le_antisymm ?_ (le_index _ fun μ hμ ↦ ?_)
  · have hne : eval (fun _ ↦ a) (hasseDeriv (Finsupp.single (default : σ) m) P) ≠ 0 := by
      rw [hkey m, hmdef]
      exact Polynomial.trailingCoeff_ne_zero.mpr htp
    have := index_le (fun _ ↦ (1 : ℝ)) hne
    rwa [hweight m, ENNReal.ofReal_natCast] at this
  · obtain ⟨k, rfl⟩ : ∃ k, μ = Finsupp.single (default : σ) k :=
      ⟨μ default, Finsupp.unique_single μ⟩
    rw [hweight k, ENNReal.ofReal_natCast, Nat.cast_le]
    rw [hkey k] at hμ
    exact Polynomial.natTrailingDegree_le_of_ne_zero hμ

/-! ### Acceptance criteria -/

/-- **Acceptance test (the roadmap's): the index sees the weights.** A polynomial vanishing on
the diagonal has small index when the weights are unbalanced — which is why Roth's lemma needs
`d (j + 1) / d j ≤ σ`. -/
example {d : Fin 2 → ℝ} (hd : ∀ j, 0 < d j) (a : ℚ) (k : ℕ) :
    index d (fun _ ↦ a) ((X 0 - X 1 : MvPolynomial (Fin 2) ℚ) ^ k)
      = ENNReal.ofReal (k / max (d 0) (d 1)) := by
  classical
  have hd0 : ∀ j, 0 ≤ d j := fun j ↦ (hd j).le
  have hX : taylorAt (fun _ ↦ a) (X 0 - X 1 : MvPolynomial (Fin 2) ℚ) = X 0 - X 1 := by
    rw [map_sub, taylorAt_X, taylorAt_X]
    ring
  have hne : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
    simpa using congrArg (fun f ↦ f 0) h
  have hc : ∀ μ : Fin 2 →₀ ℕ, (X 0 - X 1 : MvPolynomial (Fin 2) ℚ).coeff μ
      = (if Finsupp.single 0 1 = μ then (1 : ℚ) else 0)
        - if Finsupp.single 1 1 = μ then (1 : ℚ) else 0 := fun μ ↦ by
    rw [show (X 0 - X 1 : MvPolynomial (Fin 2) ℚ).coeff μ
        = (X 0 : MvPolynomial (Fin 2) ℚ).coeff μ - (X 1 : MvPolynomial (Fin 2) ℚ).coeff μ from
      by simp, coeff_X, coeff_X]
  have hbase : index d (fun _ ↦ a) (X 0 - X 1 : MvPolynomial (Fin 2) ℚ)
      = ENNReal.ofReal (max (d 0) (d 1))⁻¹ := by
    have hmin : ENNReal.ofReal (max (d 0) (d 1))⁻¹
        = min (ENNReal.ofReal (d 0)⁻¹) (ENNReal.ofReal (d 1)⁻¹) := by
      rcases le_total (d 0) (d 1) with h | h
      · rw [max_eq_right h, min_eq_right (ENNReal.ofReal_le_ofReal (inv_anti₀ (hd 0) h))]
      · rw [max_eq_left h, min_eq_left (ENNReal.ofReal_le_ofReal (inv_anti₀ (hd 1) h))]
    rw [index_eq_weightedOrder d hd0, hX, hmin]
    refine le_antisymm (le_min ?_ ?_) (le_weightedOrder fun μ hμ ↦ ?_)
    · have h := weightedOrder_le_of_coeff_ne_zero
        (w := fun j ↦ ENNReal.ofReal (d j)⁻¹) (P := (X 0 - X 1 : MvPolynomial (Fin 2) ℚ))
        (μ := Finsupp.single 0 1) (by rw [hc]; simp [hne.symm])
      rwa [Finsupp.weight_single, one_smul] at h
    · have h := weightedOrder_le_of_coeff_ne_zero
        (w := fun j ↦ ENNReal.ofReal (d j)⁻¹) (P := (X 0 - X 1 : MvPolynomial (Fin 2) ℚ))
        (μ := Finsupp.single 1 1) (by rw [hc]; simp [hne])
      rwa [Finsupp.weight_single, one_smul] at h
    · by_cases h0 : Finsupp.single (0 : Fin 2) 1 = μ
      · rw [← h0, Finsupp.weight_single, one_smul]
        exact min_le_left _ _
      by_cases h1 : Finsupp.single (1 : Fin 2) 1 = μ
      · rw [← h1, Finsupp.weight_single, one_smul]
        exact min_le_right _ _
      · exact absurd (by rw [hc]; simp [h0, h1]) hμ
  rw [index_pow d hd0, hbase, ← ENNReal.ofReal_natCast k,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), div_eq_mul_inv]

/-- **Acceptance test: the index is a valuation.** -/
example [IsDomain R] (hd : ∀ j, 0 ≤ d j) (α : σ → R) (P Q : MvPolynomial σ R) :
    index d α (P * Q) = index d α P + index d α Q ∧
      min (index d α P) (index d α Q) ≤ index d α (P + Q) ∧
      (index d α P = ⊤ ↔ P = 0) :=
  ⟨index_mul d hd α P Q, le_index_add d hd α P Q, index_eq_top_iff d hd α P⟩

/-- **Acceptance test: one variable, weight one.** -/
example [Unique σ] (a : R) {P : MvPolynomial σ R} (hP : P ≠ 0) :
    index (fun _ ↦ 1) (fun _ ↦ a) P = ((uniqueAlgEquiv R σ P).rootMultiplicity a : ℝ≥0∞) :=
  index_of_unique a hP

/-- **Rejection test: Hasse derivatives, not `pderiv`.** Over `ZMod 2` the square of a variable
has index `2` at the origin, while its ordinary partial derivative is the zero polynomial — a
`pderiv`-based index would call it `⊤`, and the valuation properties above would be false. -/
example : index (fun _ ↦ (1 : ℝ)) (0 : Unit → ZMod 2) (X () ^ 2 : MvPolynomial Unit (ZMod 2))
      = 2 ∧ pderiv () (X () ^ 2 : MvPolynomial Unit (ZMod 2)) = 0 := by
  constructor
  · rw [index_eq_weightedOrder _ (fun _ ↦ zero_le_one), taylorAt_zero, X_pow_eq_monomial,
      weightedOrder_monomial (one_ne_zero (α := ZMod 2)), Finsupp.weight_single, inv_one]
    simp
  · have h2 : (X () + X () : MvPolynomial Unit (ZMod 2)) = 0 := by
      calc (X () + X () : MvPolynomial Unit (ZMod 2))
          = C (1 + 1) * X () := by rw [C_add, add_mul, C_1, one_mul]
        _ = 0 := by rw [show (1 + 1 : ZMod 2) = 0 from by decide, C_0, zero_mul]
    rw [pow_two, pderiv_mul, pderiv_X_self, one_mul, mul_one, h2]

/-- **Rejection test: the domain hypothesis is not decoration.** Over `ZMod 4` the square of
`2 X` is `0`, so the index of the product is `⊤` while the indices add up to `2`. -/
example : index (fun _ ↦ (1 : ℝ)) (0 : Unit → ZMod 4)
      ((C 2 * X () : MvPolynomial Unit (ZMod 4)) * (C 2 * X ())) = ⊤ ∧
    index (fun _ ↦ (1 : ℝ)) (0 : Unit → ZMod 4) (C 2 * X () : MvPolynomial Unit (ZMod 4))
      + index (fun _ ↦ (1 : ℝ)) (0 : Unit → ZMod 4)
        (C 2 * X () : MvPolynomial Unit (ZMod 4)) = 2 := by
  have h2 : (2 : ZMod 4) ≠ 0 := by decide
  have hone : index (fun _ ↦ (1 : ℝ)) (0 : Unit → ZMod 4)
      (C 2 * X () : MvPolynomial Unit (ZMod 4)) = 1 := by
    rw [index_eq_weightedOrder _ (fun _ ↦ zero_le_one), taylorAt_zero, C_mul_X_eq_monomial,
      weightedOrder_monomial h2, Finsupp.weight_single, inv_one]
    simp
  refine ⟨(index_eq_top_iff _ (fun _ ↦ zero_le_one) _ _).mpr ?_, by rw [hone]; norm_num⟩
  rw [C_mul_X_eq_monomial, monomial_mul_monomial, show (2 : ZMod 4) * 2 = 0 from by decide,
    monomial_zero]

end MvPolynomial

end

end

end Upstream48

-- Upstream file DiophantineApproximation/IndexConditions.lean
section Upstream49
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# The vanishing conditions behind the index

"`P` has index at least `t` at `α` for the weights `d`" is a **finite system of linear
conditions** on the coefficients of `P`, once the partial degrees of `P` are bounded by `d`:
`∂_μ P` must vanish at `α` for every `μ` of weight `∑ j, μ j / d j < t`. This file turns the
index into that system and counts it.

Two things make the system finite. A derivative of an order that leaves the box vanishes
identically (`MvPolynomial.hasseDeriv_eq_zero_of_lt`), so only orders inside the box carry a
condition; and the orders inside the box of weight less than `t` are counted by Layer 2.5's
lattice-point comparison, since they are exactly the lattice points of
`MeasureTheory.latticePoints` with a strict inequality.

## Main results

* `MvPolynomial.eval_hasseDeriv_eq_sum`: the condition, as a linear form in the coefficients on
  the box, with `MvPolynomial.hasseDerivRow` for its row.
* `MvPolynomial.le_index_of_forall_eval_eq_zero`: the conditions imply the bound on the index.
* `MvPolynomial.card_boxOrder_le_card_latticePoints`: the number of conditions per point, by
  Layer 2.5.
* `MvPolynomial.degreeOf_map_le`: partial degrees do not grow under a ring homomorphism, which
  is what lets a polynomial over `K` be tested against points of an extension `F`.

## Implementation notes

⚠ **Only the orders inside the box carry a condition, and that is a theorem rather than a
convention.** The index is an infimum over *all* orders `μ`, and the ones with `μ j > d j` are
not in the coefficient space of the auxiliary polynomial. They need no condition:
`MvPolynomial.hasseDeriv_eq_zero_of_lt` says that a polynomial whose partial degree in `j` is at
most `d j` is killed by any derivative of order greater than `d j` in `j`. So the system imposed
by Layer 2.6 is indexed by the box and nothing is lost.

⚠ **The weight of an order is a `Finsupp.sum` in the definition of the index and a `Finset.sum`
in Layer 2.5's counting, and the two are the same number.** Off the support of `μ` the summand
`μ j / d j` is `0 / d j = 0`, so `Finsupp.sum_of_support_subset` moves the sum onto `univ` with
no hypothesis on `d` at all — not even that it is nonzero.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Definition 6.3.2 and Lemma 6.3.4.

This is part of Layer 2.6 of the `DiophantineApproximation` roadmap.
-/

section

noncomputable section

open scoped ENNReal

namespace MvPolynomial

/-! ### The conditions as linear forms -/

section Conditions

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {R : Type*} [CommRing R]

/-- **A Hasse derivative evaluated at a point is a linear form in the coefficients on the box**,
with `MvPolynomial.hasseDerivRow` for its row. -/
theorem eval_hasseDeriv_eq_sum {d : σ → ℕ} {Q : MvPolynomial σ R} (hQ : ∀ j, Q.degreeOf j ≤ d j)
    (α : σ → R) (μ : σ →₀ ℕ) :
    eval α (hasseDeriv μ Q)
      = ∑ I : (∀ j, Fin (d j + 1)), hasseDerivRow d α μ I * Q.coeff (boxMonomial d I) := by
  classical
  set w : (σ →₀ ℕ) → R := fun ν ↦
    ((μ.prod fun j k ↦ (ν j).choose k : ℕ) : R) * (∏ j, α j ^ (ν j - μ j)) * Q.coeff ν with hw
  have hL : eval α (hasseDeriv μ Q) = ∑ ν ∈ Q.support, w ν := by
    rw [hasseDeriv_apply, map_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [eval_monomial, hw]
    have hprod : ((ν - μ).prod fun j e ↦ α j ^ e) = ∏ j, α j ^ (ν j - μ j) := by
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp)]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [Finsupp.tsub_apply]
    rw [hprod]
    ring
  have hR : ∑ I : (∀ j, Fin (d j + 1)), w (boxMonomial d I) = ∑ ν ∈ Q.support, w ν := by
    rw [← Finset.sum_image (g := boxMonomial d) (f := w) fun a _ b _ h ↦ boxMonomial_injective h]
    refine (Finset.sum_subset (fun ν hν ↦ ?_) fun ν _ hν ↦ ?_).symm
    · obtain ⟨I, rfl⟩ := mem_range_boxMonomial_of_mem_support hQ hν
      exact Finset.mem_image.mpr ⟨I, Finset.mem_univ I, rfl⟩
    · simp [hw, notMem_support_iff.mp hν]
  rw [hL, ← hR]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [hw, hasseDerivRow]
  simp only [boxMonomial_apply]

omit [Fintype σ] [DecidableEq σ] in
/-- **Partial degrees do not grow under a ring homomorphism.** -/
theorem degreeOf_map_le {S : Type*} [CommRing S] (f : R →+* S) (P : MvPolynomial σ R) (j : σ) :
    (P.map f).degreeOf j ≤ P.degreeOf j := by
  rw [degreeOf_le_iff]
  exact fun ν hν ↦ degreeOf_le_iff.mp le_rfl ν (support_map_subset f P hν)

end Conditions

/-! ### From the conditions to the index -/

section Index

variable {σ : Type*} {R : Type*} [CommRing R]

/-- **The conditions imply the bound on the index**: if every Hasse derivative of weight less
than `t` vanishes at `α`, then the index of `P` at `α` is at least `t`. -/
theorem le_index_of_forall_eval_eq_zero (d : σ → ℝ) (α : σ → R) (P : MvPolynomial σ R) {t : ℝ}
    (h : ∀ μ : σ →₀ ℕ, (μ.sum fun j k ↦ (k : ℝ) / d j) < t → eval α (hasseDeriv μ P) = 0) :
    ENNReal.ofReal t ≤ index d α P :=
  le_index d fun μ hμ ↦ ENNReal.ofReal_le_ofReal (not_lt.mp fun hlt ↦ hμ (h μ hlt))

end Index

/-! ### Counting the conditions -/

section Counting

open MeasureTheory

variable {m : ℕ}

/-- The weight of an order of the box, as a sum over all the variables. -/
theorem sum_weight_boxMonomial (d : Fin m → ℕ) (I : ∀ j, Fin (d j + 1)) :
    ((boxMonomial d I).sum fun j k ↦ (k : ℝ) / (d j : ℝ))
      = ∑ j, ((I j : ℕ) : ℝ) / (d j : ℝ) := by
  rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by simp)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [boxMonomial_apply]

/-- **The conditions attached to one point are counted by Layer 2.5.** -/
theorem card_boxOrder_le_card_latticePoints (d : Fin m → ℕ) (t : ℝ) :
    Fintype.card {I : ∀ j, Fin (d j + 1) // ∑ j, ((I j : ℕ) : ℝ) / (d j : ℝ) < t}
      ≤ (latticePoints d t).card := by
  classical
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun I ↦ fun j ↦ ((I : ∀ j, Fin (d j + 1)) j : ℕ))
    (fun I _ ↦ mem_latticePoints.mpr ⟨fun j ↦ Nat.lt_succ_iff.mp (I.1 j).isLt, I.2.le⟩)
    fun I _ J _ h ↦ Subtype.ext (funext fun j ↦ Fin.ext (congrFun h j))

end Counting

/-! ### Acceptance criteria -/

section Acceptance

/-- **Acceptance test: the condition of order `0` is evaluation.** The system of Lemma 6.3.4
begins with "`P` vanishes at `α`", and this is that row read back. -/
example {σ : Type*} [Fintype σ] [DecidableEq σ] {R : Type*} [CommRing R] {d : σ → ℕ}
    {Q : MvPolynomial σ R} (hQ : ∀ j, Q.degreeOf j ≤ d j) (α : σ → R) :
    eval α Q
      = ∑ I : (∀ j, Fin (d j + 1)), (∏ j, α j ^ (I j : ℕ)) * Q.coeff (boxMonomial d I) := by
  have h := eval_hasseDeriv_eq_sum hQ α 0
  rw [hasseDeriv_zero_apply] at h
  rw [h]
  exact Finset.sum_congr rfl fun I _ ↦ by simp [hasseDerivRow]

/-- **Acceptance test: an order that leaves the box carries no condition.** -/
example {σ : Type*} {R : Type*} [CommRing R] {d : σ → ℕ} {Q : MvPolynomial σ R}
    (hQ : ∀ j, Q.degreeOf j ≤ d j) {μ : σ →₀ ℕ} {j : σ} (hj : d j < μ j) (α : σ → R) :
    eval α (hasseDeriv μ Q) = 0 := by
  rw [hasseDeriv_eq_zero_of_lt (lt_of_le_of_lt (hQ j) hj), map_zero]

end Acceptance

end MvPolynomial

end

end
end Upstream49

-- Upstream file DiophantineApproximation/MvHasseDerivHeight.lean
section Upstream50
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.



/-!
# The size of a Hasse derivative

Roth's machinery differentiates an auxiliary polynomial many times and then needs to know that the
result is not much larger than what it started from. This file is that estimate, at the level of
the **local factor** `⨆ m, v (coeff m P)` of the height at a single absolute value `v`: a Hasse
derivative does not increase it at a nonarchimedean absolute value, and multiplies it by at most
`2 ^ (total degree)` at any absolute value at all.

Everything rests on one arithmetic fact: the binomial factor `∏ j, (m j).choose (μ j)` of
`MvPolynomial.hasseDeriv_coeff` is a natural number at most `2 ^ (∑ j, m j)`, and the monomials
`m` that occur are the ones in the support of `P`.

## Main results

* `MvPolynomial.prod_choose_le_two_pow`: the binomial factor is at most `2 ^ (deg m)`.
* `MvPolynomial.iSup_coeff_hasseDeriv_le`: **at any absolute value**, differentiating multiplies
  the local factor by at most `2 ^ P.totalDegree`.
* `MvPolynomial.iSup_coeff_hasseDeriv_le_of_isNonarchimedean`: **at a nonarchimedean absolute
  value it does not increase the local factor at all**, because a rational integer has absolute
  value at most `1` there.

## Implementation notes

⚠ **The constant is `2 ^ P.totalDegree`, not `2 ^ (∑ j, degreeOf j P)` as the roadmap writes
it.** The sum over `j` is not defined when `σ` is infinite, which it is allowed to be here, and
`totalDegree` is the sharper of the two whenever both make sense — the binomial factor is bounded
monomial by monomial, and a monomial of `P` has degree at most `P.totalDegree`.

⚠ **No hypothesis on the order `μ` is needed and none on `P`.** The zero polynomial is covered
because its local factor is `0`, and an order `μ` exceeding the degree is covered because the
binomial factor then vanishes; the estimate is stated for every `μ` and every `P`.

⚠ **This stops at the local factor and does not produce a height.** Passing from a bound at every
absolute value to a bound on `Finsupp.mulHeight` needs a transport lemma with **one** input and a
**one-sided** nonarchimedean hypothesis; `ArithmeticHeights`'s
`Finsupp.mulHeight_le_of_forall_iSup_le` has two inputs and demands *equality* at the
nonarchimedean places, which is what Gauss's lemma supplies for a product and what a Hasse
derivative does not supply. Writing that transport means a monotonicity step for the `finprod`
over the nonarchimedean places, and it belongs in that roadmap, not this one.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
§6.3 — the estimate is the last sentence of 6.3.1.

This is part of Layer 2.1 of the `DiophantineApproximation` roadmap.
-/

section

open Nat

noncomputable section

namespace AbsoluteValue

variable {K : Type*} [Field K]

/-- An absolute value of a rational integer is at most that integer: the triangle inequality,
`|K| + 1` times. -/
theorem apply_natCast_le (v : AbsoluteValue K ℝ) (n : ℕ) : v (n : K) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h1 : ((n + 1 : ℕ) : K) = (n : K) + 1 := by push_cast; ring
      have h2 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [h1, h2]
      calc v ((n : K) + 1) ≤ v (n : K) + v 1 := v.add_le _ _
        _ ≤ (n : ℝ) + 1 := by rw [v.map_one]; linarith

end AbsoluteValue

namespace MvPolynomial

variable {σ K : Type*} [Field K]

/-- **The binomial factor of a Hasse derivative is at most `2 ^ (deg m)`.** -/
theorem prod_choose_le_two_pow (μ m : σ →₀ ℕ) :
    (μ.prod fun j k ↦ (m j).choose k) ≤ 2 ^ (m.sum fun _ k ↦ k) := by
  classical
  calc (μ.prod fun j k ↦ (m j).choose k) ≤ ∏ j ∈ μ.support, 2 ^ m j :=
        Finset.prod_le_prod fun j _ ↦ Nat.choose_le_two_pow (m j) (μ j)
    _ = 2 ^ ∑ j ∈ μ.support, m j := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ 2 ^ ∑ j ∈ μ.support ∪ m.support, m j :=
        Nat.pow_le_pow_right (by norm_num)
          (Finset.sum_le_sum_of_subset Finset.subset_union_left)
    _ = 2 ^ (m.sum fun _ k ↦ k) := by
        rw [Finsupp.sum]
        congr 1
        exact (Finset.sum_subset Finset.subset_union_right fun j _ hj ↦
          Finsupp.notMem_support_iff.mp hj).symm

/-- The degree of a monomial occurring in `P` is at most the total degree of `P`. -/
theorem sum_le_totalDegree_of_coeff_ne_zero {P : MvPolynomial σ K} {m : σ →₀ ℕ}
    (h : P.coeff m ≠ 0) : (m.sum fun _ k ↦ k) ≤ P.totalDegree :=
  le_totalDegree (mem_support_iff.mpr h)

/-- **At any absolute value, differentiating multiplies the local factor by at most
`2 ^ P.totalDegree`.** -/
theorem iSup_coeff_hasseDeriv_le (v : AbsoluteValue K ℝ) (μ : σ →₀ ℕ) (P : MvPolynomial σ K) :
    (⨆ n : σ →₀ ℕ, v ((hasseDeriv μ P).coeff n))
      ≤ 2 ^ P.totalDegree * ⨆ n : σ →₀ ℕ, v (P.coeff n) := by
  have hnn : (0 : ℝ) ≤ ⨆ n : σ →₀ ℕ, v (P.coeff n) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  refine Real.iSup_le (fun n ↦ ?_) (by positivity)
  rw [hasseDeriv_coeff, map_mul]
  rcases eq_or_ne (P.coeff (n + μ)) 0 with h | h
  · rw [h, map_zero, mul_zero]
    positivity
  · have hc : v ((μ.prod fun j k ↦ (n j + k).choose k : ℕ) : K) ≤ 2 ^ P.totalDegree := by
      refine (v.apply_natCast_le _).trans ?_
      have h1 : (μ.prod fun j k ↦ (n j + k).choose k) ≤ 2 ^ ((n + μ).sum fun _ k ↦ k) := by
        refine le_trans (le_of_eq ?_) (prod_choose_le_two_pow μ (n + μ))
        exact Finsupp.prod_congr fun j _ ↦ by rw [Finsupp.add_apply]
      have h2 : ((n + μ).sum fun _ k ↦ k) ≤ P.totalDegree := sum_le_totalDegree_of_coeff_ne_zero h
      calc ((μ.prod fun j k ↦ (n j + k).choose k : ℕ) : ℝ)
          ≤ ((2 ^ ((n + μ).sum fun _ k ↦ k) : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ ((2 ^ P.totalDegree : ℕ) : ℝ) := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) h2
        _ = 2 ^ P.totalDegree := by push_cast; ring
    exact mul_le_mul hc (le_ciSup (Finsupp.bddAbove_range_apply P.coeff v) (n + μ))
      (v.nonneg _) (by positivity)

/-- **At a nonarchimedean absolute value a Hasse derivative does not increase the local factor.**
The binomial factor is a rational integer, and a rational integer has absolute value at most `1`
at a nonarchimedean absolute value. -/
theorem iSup_coeff_hasseDeriv_le_of_isNonarchimedean {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (μ : σ →₀ ℕ) (P : MvPolynomial σ K) :
    (⨆ n : σ →₀ ℕ, v ((hasseDeriv μ P).coeff n)) ≤ ⨆ n : σ →₀ ℕ, v (P.coeff n) := by
  have hnn : (0 : ℝ) ≤ ⨆ n : σ →₀ ℕ, v (P.coeff n) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  refine Real.iSup_le (fun n ↦ ?_) hnn
  rw [hasseDeriv_coeff, map_mul]
  have hc : v ((μ.prod fun j k ↦ (n j + k).choose k : ℕ) : K) ≤ 1 :=
    hv.apply_natCast_le_one (by simp) (by simp)
  calc v ((μ.prod fun j k ↦ (n j + k).choose k : ℕ) : K) * v (P.coeff (n + μ))
      ≤ 1 * v (P.coeff (n + μ)) := by gcongr
    _ = v (P.coeff (n + μ)) := one_mul _
    _ ≤ ⨆ n : σ →₀ ℕ, v (P.coeff n) :=
        le_ciSup (Finsupp.bddAbove_range_apply P.coeff v) (n + μ)

/-! ### Acceptance criteria -/

/-- **Acceptance test: the archimedean estimate.** -/
example (v : AbsoluteValue K ℝ) (μ : σ →₀ ℕ) (P : MvPolynomial σ K) :
    (⨆ n : σ →₀ ℕ, v ((hasseDeriv μ P).coeff n))
      ≤ 2 ^ P.totalDegree * ⨆ n : σ →₀ ℕ, v (P.coeff n) :=
  iSup_coeff_hasseDeriv_le v μ P

/-- **Acceptance test: the nonarchimedean estimate, with no constant.** -/
example {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (μ : σ →₀ ℕ) (P : MvPolynomial σ K) :
    (⨆ n : σ →₀ ℕ, v ((hasseDeriv μ P).coeff n)) ≤ ⨆ n : σ →₀ ℕ, v (P.coeff n) :=
  iSup_coeff_hasseDeriv_le_of_isNonarchimedean hv μ P

end MvPolynomial

end
end
end Upstream50

-- Upstream file DiophantineApproximation/MonomialHeight.lean
section Upstream51
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# The height of a row of the index conditions

A condition "`∂_μ P` vanishes at `α`" is a linear form in the coefficients of `P`, and Siegel's
lemma charges for it through the height of that form. This file computes the charge. The entry
of the row at the monomial `X ^ I` is

`(∏ j, (I j).choose (μ j)) * ∏ j, α j ^ (I j - μ j)`,

a **multiplication table** over the variables, so `Height.mulHeight_fun_prod_eq` turns its height
into a product of one-variable heights, and each of those splits — by
`Height.mulHeight_mul_le` — into a binomial part and a monomial part. The binomial part is a
tuple of natural numbers at most `2 ^ d j`, the monomial part is the tuple of powers
`α j ^ k, k ≤ d j`, whose height is exactly `H(α j) ^ d j`. The answer is Bombieri–Gubler's
`∏ j, (2 H(α j)) ^ d j`.

## Main results

* `Height.mulHeight_le_pow_totalWeight`: **the transport**, from a bound on the local factors to
  a bound on the height, for a single tuple.
* `Height.mulHeight_natCast_le`: the height of a tuple of natural numbers at most `N` is at most
  `N ^ totalWeight K`.
* `Height.mulHeight_pow_range`: the height of the tuple of powers `α ^ k`, `k ≤ d`, is
  `H(α) ^ d` — *exactly*, and with no hypothesis on `α`.
* `MvPolynomial.hasseDerivRow`: the row, and `MvPolynomial.hasseDerivRow_eq_prod`, which is the
  observation that it is a multiplication table.
* `MvPolynomial.mulHeight_hasseDerivRow_le`: **the estimate**,
  `H(row) ≤ (2 ^ ∑ j, d j) ^ totalWeight K * ∏ j, H(α j) ^ d j`.

## Implementation notes

⚠ **The transport lemma the roadmap records as missing is the one-input, one-sided one, and it
is three lines.** `ArithmeticHeights/GaussLemma.lean` has
`Finsupp.mulHeight_le_of_forall_iSup_le`, which compares the local factor of one object with the
*product* of those of two others and demands **equality** at the nonarchimedean absolute values —
what Gauss's lemma supplies and what a row of binomial coefficients does not. What is needed here
is the inequality at both kinds of place with a single tuple on each side, and it follows from
`Multiset.prod_map_le_prod_map₀` at the archimedean places and `finprod_le_finprod₀` at the
others. Only the constant form (the second tuple being `1`) is stated, because that is the only
form used: the rest of the estimate is carried by the Segre relation, which is an equality.

⚠ **The whole estimate is one equality and two comparisons, and none of them is an induction on
the number of variables.** `Height.mulHeight_fun_prod_eq` is Mathlib's Segre relation for an
arbitrary finite family, so the passage from `m` variables to one is free; and
`Height.mulHeight_pow_range` is an equality rather than an estimate, so the only loss in the
whole file is the binomial factor `2 ^ ∑ j, d j` — which is exactly the `log 2` that Lemma 6.3.4
carries in its bound.

⚠ **`Height.mulHeight_pow_range` compares the tuple of powers with the pair `![α ^ d, 1]`.** The
supremum of `v (α ^ k)` over `k ≤ d` is `max (v α) 1 ^ d` whichever side of `1` the value `v α`
falls on, and that is the local factor of the pair; so the two tuples have the same height at
every absolute value at once, and `Height.mulHeight_eq_of_forall_iSup_eq` turns that into an
equality of heights. Computing the product over the places directly would need the product
formula and would not be shorter.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Lemma 6.3.4.

This is part of Layer 2.6 of the `DiophantineApproximation` roadmap.
-/

section

open Height Height.AdmissibleAbsValues Real

noncomputable section

namespace Height

/-! ### Transport from local factors to the height -/

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι ι' : Type*} [Finite ι] [Finite ι']

omit [Finite ι] [Finite ι'] in
/-- **Two tuples with the same local factors have the same height.** -/
theorem mulHeight_eq_of_forall_iSup_eq {x : ι → K} {y : ι' → K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ v : AbsoluteValue K ℝ, (⨆ i, v (x i)) = ⨆ i, v (y i)) :
    mulHeight x = mulHeight y := by
  rw [mulHeight_eq hx, mulHeight_eq hy]
  congr 1
  · exact congrArg _ (Multiset.map_congr rfl fun v _ ↦ h v)
  · exact finprod_congr fun v ↦ h v.val

omit [Finite ι] [Finite ι'] in
/-- **The transport, in the form Layer 2.6 uses it**: a tuple whose local factor is at most `C`
at every archimedean absolute value and at most `1` at every nonarchimedean one has height at
most `C ^ totalWeight K`. -/
theorem mulHeight_le_pow_totalWeight {x : ι → K} {C : ℝ} (hC : 1 ≤ C)
    (harch : ∀ v ∈ archAbsVal (K := K), (⨆ i, v (x i)) ≤ C)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), (⨆ i, v (x i)) ≤ 1) :
    mulHeight x ≤ C ^ totalWeight K := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using one_le_pow₀ hC
  rw [mulHeight_eq hx]
  have h1 : (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod ≤ C ^ totalWeight K := by
    calc (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod
        ≤ (archAbsVal.map fun _ : AbsoluteValue K ℝ ↦ C).prod :=
          Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ ↦ Real.iSup_nonneg fun _ ↦ v.nonneg _) fun v hv ↦ harch v hv
      _ = C ^ totalWeight K := by rw [Multiset.map_const', Multiset.prod_replicate]; rfl
  have h2 : ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (x i) ≤ 1 :=
    (finprod_induction (f := fun v : nonarchAbsVal (K := K) ↦ ⨆ i, v.val (x i))
      (fun y ↦ 0 ≤ y ∧ y ≤ 1) ⟨zero_le_one, le_rfl⟩
      (fun y z hy hz ↦ ⟨mul_nonneg hy.1 hz.1, by nlinarith [hy.1, hy.2, hz.1, hz.2]⟩)
      fun v ↦ ⟨Real.iSup_nonneg fun _ ↦ v.val.nonneg _, hnon v.val v.prop⟩).2
  have hnn : (0 : ℝ) ≤ ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (x i) :=
    finprod_nonneg fun v ↦ Real.iSup_nonneg fun _ ↦ v.val.nonneg _
  calc (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod
          * ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (x i)
      ≤ C ^ totalWeight K * 1 := mul_le_mul h1 h2 hnn (by positivity)
    _ = C ^ totalWeight K := mul_one _

/-! ### Two tuples whose height is known -/

omit [Finite ι] [Finite ι'] in
/-- **The height of a tuple of natural numbers** is at most `N ^ totalWeight K`, `N` a bound on
the entries: a rational integer has absolute value at most itself at an archimedean absolute
value and at most `1` at a nonarchimedean one. -/
theorem mulHeight_natCast_le {n : ι → ℕ} {N : ℕ} (hN : 1 ≤ N) (hn : ∀ i, n i ≤ N) :
    mulHeight (fun i ↦ (n i : K)) ≤ (N : ℝ) ^ totalWeight K := by
  refine mulHeight_le_pow_totalWeight (by exact_mod_cast hN) (fun v _ ↦ ?_) fun v hv ↦ ?_
  · exact Real.iSup_le
      (fun i ↦ (v.apply_natCast_le (n i)).trans (by exact_mod_cast hn i)) (by positivity)
  · exact Real.iSup_le
      (fun i ↦ (isNonarchimedean v hv).apply_natCast_le_one (by simp) (by simp)) zero_le_one

/-- **The height of the tuple of powers `α ^ k`, `k ≤ d`, is `H(α) ^ d`.** -/
theorem mulHeight_pow_range (α : K) (d : ℕ) :
    mulHeight (fun k : Fin (d + 1) ↦ α ^ (k : ℕ)) = mulHeight₁ α ^ d := by
  have hx : (fun k : Fin (d + 1) ↦ α ^ (k : ℕ)) ≠ 0 := Function.ne_iff.mpr ⟨0, by simp⟩
  have hy : (![α ^ d, 1] : Fin 2 → K) ≠ 0 := Function.ne_iff.mpr ⟨1, by simp⟩
  have key : ∀ v : AbsoluteValue K ℝ,
      (⨆ k : Fin (d + 1), v (α ^ (k : ℕ))) = ⨆ i : Fin 2, v (![α ^ d, 1] i) := by
    intro v
    have hr : (⨆ i : Fin 2, v (![α ^ d, 1] i)) = max (v α ^ d) 1 := by
      refine le_antisymm (ciSup_le fun i ↦ ?_) (max_le ?_ ?_)
      · fin_cases i <;> simp [map_pow]
      · exact Finite.le_ciSup_of_le 0 (by simp [map_pow])
      · exact Finite.le_ciSup_of_le 1 (by simp)
    rw [hr]
    refine le_antisymm (Real.iSup_le (fun k ↦ ?_) (by positivity)) (max_le ?_ ?_)
    · rw [map_pow]
      rcases le_total (v α) 1 with h | h
      · exact le_trans (pow_le_one₀ (v.nonneg _) h) (le_max_right _ _)
      · exact le_trans (pow_le_pow_right₀ h (by omega)) (le_max_left _ _)
    · exact Finite.le_ciSup_of_le (Fin.last d) (by simp [map_pow])
    · exact Finite.le_ciSup_of_le 0 (by simp)
  rw [mulHeight_eq_of_forall_iSup_eq hx hy key, ← mulHeight₁_pow, mulHeight₁_eq_mulHeight,
    mulHeight_swap]

end Height

/-! ### The row of a condition, and its height -/

namespace MvPolynomial

open Height

variable {σ : Type*} [Fintype σ] {F : Type*} [Field F] [Height.AdmissibleAbsValues F]

/-- **The height of a condition row** (Bombieri–Gubler, Lemma 6.3.4): a row of the conditions on
the box `∏ j, {0, …, d j}` at the point `α` has height at most
`(2 ^ ∑ j, d j) ^ totalWeight F * ∏ j, H(α j) ^ d j`. -/
theorem mulHeight_hasseDerivRow_le {d : σ → ℕ} (α : σ → F) {μ : σ →₀ ℕ} (hmu : ∀ j, μ j ≤ d j) :
    Height.mulHeight (hasseDerivRow d α μ)
      ≤ ((2 : ℝ) ^ (∑ j, d j)) ^ Height.totalWeight F
        * ∏ j, Height.mulHeight₁ (α j) ^ d j := by
  have hx : ∀ j : σ,
      (fun k : Fin (d j + 1) ↦ (((k : ℕ).choose (μ j) : ℕ) : F) * α j ^ ((k : ℕ) - μ j)) ≠ 0 := by
    intro j
    have h := hmu j
    exact Function.ne_iff.mpr ⟨⟨μ j, by omega⟩, by simp⟩
  have hfac : ∀ j : σ,
      Height.mulHeight (fun k : Fin (d j + 1) ↦
          (((k : ℕ).choose (μ j) : ℕ) : F) * α j ^ ((k : ℕ) - μ j))
        ≤ ((2 : ℝ) ^ d j) ^ Height.totalWeight F * Height.mulHeight₁ (α j) ^ d j := by
    intro j
    have hmuj := hmu j
    have hsplit :
        (fun k : Fin (d j + 1) ↦ (((k : ℕ).choose (μ j) : ℕ) : F) * α j ^ ((k : ℕ) - μ j))
          = (fun k : Fin (d j + 1) ↦ (((k : ℕ).choose (μ j) : ℕ) : F))
            * (fun k : Fin (d j + 1) ↦ α j ^ ((k : ℕ) - μ j)) := rfl
    have hc : Height.mulHeight (fun k : Fin (d j + 1) ↦ (((k : ℕ).choose (μ j) : ℕ) : F))
        ≤ ((2 : ℝ) ^ d j) ^ Height.totalWeight F := by
      have := Height.mulHeight_natCast_le (K := F)
        (n := fun k : Fin (d j + 1) ↦ (k : ℕ).choose (μ j)) (N := 2 ^ d j) Nat.one_le_two_pow
        fun k ↦ (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      simpa using this
    have hg : Height.mulHeight (fun k : Fin (d j + 1) ↦ α j ^ ((k : ℕ) - μ j))
        ≤ Height.mulHeight₁ (α j) ^ d j := by
      rw [← Height.mulHeight_pow_range (α j) (d j),
        show (fun k : Fin (d j + 1) ↦ α j ^ ((k : ℕ) - μ j))
            = (fun k : Fin (d j + 1) ↦ α j ^ (k : ℕ))
              ∘ fun k : Fin (d j + 1) ↦ (⟨(k : ℕ) - μ j, by omega⟩ : Fin (d j + 1)) from rfl]
      exact Height.mulHeight_comp_le _ _
    calc Height.mulHeight (fun k : Fin (d j + 1) ↦
            (((k : ℕ).choose (μ j) : ℕ) : F) * α j ^ ((k : ℕ) - μ j))
        ≤ Height.mulHeight (fun k : Fin (d j + 1) ↦ (((k : ℕ).choose (μ j) : ℕ) : F))
            * Height.mulHeight (fun k : Fin (d j + 1) ↦ α j ^ ((k : ℕ) - μ j)) := by
          rw [hsplit]; exact Height.mulHeight_mul_le _ _
      _ ≤ ((2 : ℝ) ^ d j) ^ Height.totalWeight F * Height.mulHeight₁ (α j) ^ d j := by gcongr
  rw [funext (hasseDerivRow_eq_prod d α μ), Height.mulHeight_fun_prod_eq hx]
  calc ∏ j, Height.mulHeight (fun k : Fin (d j + 1) ↦
          (((k : ℕ).choose (μ j) : ℕ) : F) * α j ^ ((k : ℕ) - μ j))
      ≤ ∏ j, (((2 : ℝ) ^ d j) ^ Height.totalWeight F * Height.mulHeight₁ (α j) ^ d j) :=
        Finset.prod_le_prod₀ (fun j _ ↦ (Height.mulHeight_pos _).le) fun j _ ↦ hfac j
    _ = ((2 : ℝ) ^ (∑ j, d j)) ^ Height.totalWeight F * ∏ j, Height.mulHeight₁ (α j) ^ d j := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow_eq_pow_sum]

/-! ### Acceptance criteria -/

section Acceptance

/-- **Acceptance test: the tuple of powers `α ^ k`, `k ≤ d`, has height exactly `H(α) ^ d`.** -/
example {K : Type*} [Field K] [Height.AdmissibleAbsValues K] (α : K) :
    Height.mulHeight (fun k : Fin 4 ↦ α ^ (k : ℕ)) = Height.mulHeight₁ α ^ 3 :=
  Height.mulHeight_pow_range α 3

/-- **Acceptance test: the transport at `C = 1`.** A tuple whose local factor is at most `1` at
every absolute value has height exactly `1`, since the height is always at least `1`. -/
example {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*} [Finite ι] {x : ι → K}
    (h : ∀ v : AbsoluteValue K ℝ, (⨆ i, v (x i)) ≤ 1) : Height.mulHeight x = 1 :=
  le_antisymm
    (by simpa using
      Height.mulHeight_le_pow_totalWeight le_rfl (fun v _ ↦ h v) fun v _ ↦ h v)
    (Height.one_le_mulHeight x)

end Acceptance

end MvPolynomial

end

end
end Upstream51

-- Upstream file DiophantineApproximation/AuxiliaryPolynomial.lean
section Upstream52
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# The auxiliary polynomial

Roth's method starts by manufacturing a polynomial that vanishes to high order at every one of
finitely many algebraic points and is not much larger than it has to be. This file is that
construction, Bombieri–Gubler's Lemma 6.3.4 — **the index theorem**.

Let `F / K` be a finite extension of number fields of degree `r`, let `α k : Fin m → F` be `N`
points and let `t k > 0` satisfy `r ∑ k, V_m (t k) < 1`, with `V_m` the volume of Layer 2.5. For
every `δ > 0` there is a `D₀` such that every multidegree `d` with `D₀ ≤ d j` carries a nonzero
`P` over `K` with `degreeOf j P ≤ d j`, with index at least `t k` at `α k` for every `k`, and
with

`h(P) ≤ r / (1 - r ∑ k, V_m (t k)) * ∑ k, ∑ j, V_m (t k) * (h (α k j) + log 2 + δ) * d j`,

all heights absolute and logarithmic. That is the `ε`–`D₀` reading of the book's `o(1)`, and it
is the form every application uses, because every application lets `d j → ∞` with `m` fixed.

The construction is Siegel's lemma on the coefficient space of the box `∏ j, {0, …, d j}`: the
conditions are the vanishing of `∂_μ P` at `α k` for every order `μ` of weight `∑ j, μ j / d j`
less than `t k`, they are counted by Layer 2.5 and their rows are measured by Layer 2.1.

## Main results

* `MvPolynomial.exists_ne_zero_le_index_logHeight_le`: **the milestone**, in the `ε`–`D₀` form.
* `MvPolynomial.exists_ne_zero_le_index_logHeight_le_of_pow_le`: the same at a **fixed**
  multidegree, with the lattice-point correction `κ` as a hypothesis. This is the whole of the
  construction; the milestone is this plus a choice of `D₀`.
* `MvPolynomial.absLogHeight_hasseDerivRow_le`: the absolute Arakelov height of a condition row,
  `½ log M + ∑ j, d j (log 2 + h (α j))`.
* `MvPolynomial.auxiliaryPolynomial_numeric_bound`: the numerical core — the passage from the
  constant Siegel's lemma produces to the constant the milestone states.
* `Real.log_add_one_le_mul` and `Real.one_add_pow_le_one_add`: the two elementary estimates that
  say what "large enough `D₀`" means, with `Real.log_le_two_mul_sqrt` and
  `Real.one_add_pow_le_of_le_one` behind them.

## Implementation notes

⚠ **`ArithmeticHeights` 5.7 is the wrong packaging, and 2.6 repackages 5.6 itself.** Layer 5.7
puts Siegel's lemma on the coefficient space of `totalDegree P ≤ D` — the *simplex* of monomials
— and Lemma 6.3.4 bounds the partial degrees, `degreeOf j P ≤ d j`, which is a *box*. No
inclusion mediates: shrinking `D` until the simplex fits inside the box throws away the monomials
of large total degree that carry the construction, and enlarging it breaks the degree bound the
index estimate of Layer 2.7 will need. So the milestone consumes Layer 5.6 —
`NumberField.exists_ne_zero_mem_ker_absMulHeight_le_relative_rank`, the relative Siegel lemma on
an arbitrary finite index type — directly, and supplies its own dictionary between coefficient
vectors and polynomials in `DiophantineApproximation/BoxMonomial.lean`. The roadmap's route,
"5.7 with the relative Siegel lemma of 5.6 behind it", was half right: 5.7 is a sibling of this
file rather than an ancestor of it.

⚠ **The rank form of 5.6 is not what 2.6 needed.** Layer 5.7 sent 5.6 back for a feasibility
hypothesis stated with `rank A` rather than with the number of rows, and that strengthening is
invisible here: what Layer 2.5 counts is the number of *conditions*, the estimate used is
`Matrix.rank_le_card_height`, and the row form of 5.6 would have served equally. The conditions
imposed at distinct orders at distinct points are visibly distinct rows, and nothing in Roth's
method asks whether they are independent.

⚠ **The `log 2` of the milestone is the binomial coefficient, and it is the only loss in the row
height.** The entry of a row at the monomial `X ^ I` is
`(∏ j, (I j).choose (μ j)) * ∏ j, α j ^ (I j - μ j)`, a multiplication table over the variables,
so Mathlib's Segre relation gives its height as a product of one-variable heights **exactly**;
the tuple of powers `α j ^ k, k ≤ d j`, has height exactly `H(α j) ^ d j`; and the only estimate
made anywhere is `(I j).choose (μ j) ≤ 2 ^ d j`. That is where `h (α k j) + log 2` comes from,
and the `+ δ` is not part of it.

⚠ **Three quantities have to be negligible and they are of three different orders.** The
lattice-point correction `(1 + ρ) ^ m - 1` is `O(m² / D₀)`; the `√M` by which the Arakelov
normalization of Siegel's lemma exceeds the sup-norm one contributes `½ log M = O(∑ j log d j)`;
and the discriminant of `K` contributes a constant. All three are `o(∑ j, d j)`, which is the
only reason the book can write `o(1)`, and the `δ` of the statement is exactly the room they
need. The elementary inequality behind the second is `log y ≤ 2 √y`, and behind the first
`(1 + x) ^ m ≤ 1 + x m 2 ^ m`; neither is sharp and neither needs to be.

⚠ **`m = 0` is excluded by the hypothesis rather than handled by the proof, and that is the
rejection test.** `V₀(t) = 1` for every `t ≥ 0`, so `r ∑ k, V₀(t k) = r N`, and the feasibility
hypothesis forces `N = 0`. That is as it should be: with no variables and one point there is no
auxiliary polynomial at all, since a nonzero constant has index `0` at every point. The
acceptance criteria record it.

⚠ **The numerical core is a separate statement because it is about nothing.** The passage from
the constant `r κ / (1 - r κ S)` that Siegel's lemma produces to the constant `r / (1 - r S)`
that the milestone states, at the price of `δ` per unit of degree, mentions no polynomial, no
height and no place; it is one inequality between eleven real numbers, and it is where the choice
of `ε` is made.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Lemma 6.3.4. M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*, Springer
GTM 201 (2000), Section D.4, for the shape of the Siegel lemma this consumes.

This is Layer 2.6 of the `DiophantineApproximation` roadmap.
-/

section

open Finset Height MeasureTheory Module MvPolynomial NumberField Real

noncomputable section

namespace Real

/-- `log y ≤ 2 √y`, the crude comparison that makes `log` negligible beside its argument. -/
theorem log_le_two_mul_sqrt {y : ℝ} (hy : 0 < y) : log y ≤ 2 * Real.sqrt y := by
  have h1 : log y = 2 * log (Real.sqrt y) := by rw [Real.log_sqrt hy.le]; ring
  have h2 : log (Real.sqrt y) ≤ Real.sqrt y - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)
  nlinarith [Real.sqrt_nonneg y]

/-- `(1 + x) ^ m ≤ 1 + x * m * 2 ^ m` for `0 ≤ x ≤ 1`: the crude form of the binomial theorem
that makes the lattice-point correction `(1 + ρ) ^ m` tend to `1`. -/
theorem one_add_pow_le_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    (1 + x) ^ m ≤ 1 + x * m * 2 ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
      have h2 : (0 : ℝ) < 2 ^ n := by positivity
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      calc (1 + x) ^ (n + 1) = (1 + x) ^ n * (1 + x) := by ring
        _ ≤ (1 + x * n * 2 ^ n) * (1 + x) := mul_le_mul_of_nonneg_right ih (by linarith)
        _ ≤ 1 + x * ((n : ℝ) + 1) * 2 ^ (n + 1) := by
            have hxx : x * x ≤ x := by nlinarith
            have hB : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
            have hA : x * x * ((n : ℝ) * 2 ^ n) ≤ x * ((n : ℝ) * 2 ^ n) := by
              have h := mul_nonneg hn h2.le
              nlinarith
            rw [pow_succ]
            nlinarith
        _ = 1 + x * ((n + 1 : ℕ) : ℝ) * 2 ^ (n + 1) := by push_cast; ring

/-- **The logarithm is negligible beside its argument**, in the explicit form Layer 2.6 needs:
`log (x + 1) ≤ ε x` as soon as `x ≥ 9 / ε ^ 2`. -/
theorem log_add_one_le_mul {ε x : ℝ} (hε0 : 0 < ε) (hx : 1 ≤ x) (h9 : 9 / ε ^ 2 ≤ x) :
    Real.log (x + 1) ≤ ε * x := by
  have hsq : 3 / ε ≤ Real.sqrt x := by
    rw [show (3 : ℝ) / ε = Real.sqrt ((3 / ε) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt ?_
    rw [div_pow]
    norm_num
    exact h9
  have hl1 : Real.log (x + 1) ≤ 2 * Real.sqrt (x + 1) := log_le_two_mul_sqrt (by linarith)
  have hl2 : Real.sqrt (x + 1) ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt (by linarith)
  have hl3 : Real.sqrt (2 * x) ≤ 1.5 * Real.sqrt x := by
    rw [Real.sqrt_mul (by norm_num)]
    have h2 : Real.sqrt 2 ≤ 1.5 := by
      rw [show (1.5 : ℝ) = Real.sqrt (1.5 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg x]
  have hsq0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  have hsqsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
  have h3 : 3 ≤ ε * Real.sqrt x := by
    rw [div_le_iff₀ hε0] at hsq
    linarith
  calc Real.log (x + 1) ≤ 2 * Real.sqrt (x + 1) := hl1
    _ ≤ 2 * (1.5 * Real.sqrt x) := by linarith
    _ = 3 * Real.sqrt x := by ring
    _ ≤ (ε * Real.sqrt x) * Real.sqrt x := by nlinarith
    _ = ε * x := by rw [mul_assoc, hsqsq]

/-- **The lattice-point correction tends to `1`**, in the explicit form Layer 2.6 needs. -/
theorem one_add_pow_le_one_add {ρ ε : ℝ} {m : ℕ} (hρ0 : 0 ≤ ρ) (hε1 : ε ≤ 1)
    (hmpow : (1 : ℝ) ≤ (m : ℝ) * 2 ^ m) (hρ : ρ ≤ ε / ((m : ℝ) * 2 ^ m)) :
    (1 + ρ) ^ m ≤ 1 + ε := by
  have hmp : (0 : ℝ) < (m : ℝ) * 2 ^ m := by linarith
  have hεnn : 0 ≤ ε := by
    have h := hρ0.trans hρ
    rwa [le_div_iff₀ hmp, zero_mul] at h
  have hρ1 : ρ ≤ 1 := by
    refine hρ.trans ?_
    rw [div_le_one hmp]
    linarith
  refine (Real.one_add_pow_le_of_le_one hρ0 hρ1 m).trans ?_
  rw [le_div_iff₀ hmp] at hρ
  nlinarith

end Real

namespace MvPolynomial

/-- **The numerical core of the index theorem.** The Siegel bound produces the constant
`r κ / (1 − r κ S)` with `κ` the lattice-point correction, and the milestone asks for
`r / (1 − r S)` at the price of `δ` per unit of degree; this lemma is the bookkeeping that
turns one into the other once `κ ≤ 1 + ε`, the logarithm `lm` of the number of monomials and the
discriminant term `Δ` are all at most `ε` times the total degree `D`. -/
theorem auxiliaryPolynomial_numeric_bound {r S κ ε δ Δ lm G D L : ℝ}
    (hr : 0 < r) (hS : 0 < S) (hrS : r * S < 1)
    (hκ1 : 1 ≤ κ) (hκ : κ ≤ 1 + ε) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hεa : ε * (r * S) ≤ (1 - r * S) / 2)
    (hlm0 : 0 ≤ lm) (hlmD : lm ≤ ε * D) (hΔD : Δ ≤ ε * D)
    (hD0 : 0 ≤ D) (hGD : G ≤ S * D * L) (hL0 : 0 < L)
    (hfin : ε * (1 + 2 * r * S * L / (1 - r * S) ^ 2 + 2 * r * S / (1 - r * S))
      ≤ r * δ * S / (1 - r * S)) :
    Δ + r * κ / (1 - r * κ * S) * (G + S / 2 * lm) ≤ r / (1 - r * S) * (G + δ * S * D) := by
  have ha0 : (0 : ℝ) < 1 - r * S := by linarith
  have hb2 : (1 - r * S) / 2 ≤ 1 - r * κ * S := by nlinarith
  have hb0 : (0 : ℝ) < 1 - r * κ * S := by linarith
  have hba : 1 - r * κ * S ≤ 1 - r * S := by
    nlinarith [mul_nonneg (mul_nonneg hr.le hS.le) (sub_nonneg.mpr hκ1)]
  have hC1 : r * κ / (1 - r * κ * S) ≤ 4 * r / (1 - r * S) := by
    rw [div_le_div_iff₀ hb0 ha0]
    nlinarith [mul_nonneg (mul_pos hr ha0).le (by linarith : (0 : ℝ) ≤ 2 - κ),
      mul_nonneg hr.le (sub_nonneg.mpr hb2)]
  have hkey : r * κ / (1 - r * κ * S) - r / (1 - r * S)
      = r * (κ - 1) / ((1 - r * S) * (1 - r * κ * S)) := by field_simp; ring
  have hdiff : r * κ / (1 - r * κ * S) - r / (1 - r * S) ≤ 2 * r * ε / (1 - r * S) ^ 2 := by
    rw [hkey, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hr.le (sq_nonneg (1 - r * S)))
        (by linarith : (0 : ℝ) ≤ ε - (κ - 1)),
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr.le) hε0.le)
        (mul_nonneg ha0.le (sub_nonneg.mpr hb2))]
  have hp1 : (r * κ / (1 - r * κ * S) - r / (1 - r * S)) * G
      ≤ 2 * r * ε / (1 - r * S) ^ 2 * (S * D * L) := by
    have h1 : (0 : ℝ) ≤ r * κ / (1 - r * κ * S) - r / (1 - r * S) := by rw [hkey]; positivity
    calc (r * κ / (1 - r * κ * S) - r / (1 - r * S)) * G
        ≤ (r * κ / (1 - r * κ * S) - r / (1 - r * S)) * (S * D * L) :=
          mul_le_mul_of_nonneg_left hGD h1
      _ ≤ 2 * r * ε / (1 - r * S) ^ 2 * (S * D * L) :=
          mul_le_mul_of_nonneg_right hdiff (by positivity)
  have hp2 : r * κ / (1 - r * κ * S) * (S / 2 * lm)
      ≤ 4 * r / (1 - r * S) * (S / 2 * (ε * D)) :=
    mul_le_mul hC1 (by nlinarith) (by positivity) (by positivity)
  have hexp : Δ + r * κ / (1 - r * κ * S) * (G + S / 2 * lm)
      = Δ + (r * κ / (1 - r * κ * S) - r / (1 - r * S)) * G
        + r * κ / (1 - r * κ * S) * (S / 2 * lm) + r / (1 - r * S) * G := by ring
  have hsum : Δ + (r * κ / (1 - r * κ * S) - r / (1 - r * S)) * G
      + r * κ / (1 - r * κ * S) * (S / 2 * lm)
      ≤ ε * D * (1 + 2 * r * S * L / (1 - r * S) ^ 2 + 2 * r * S / (1 - r * S)) := by
    have e1 : 2 * r * ε / (1 - r * S) ^ 2 * (S * D * L)
        = ε * D * (2 * r * S * L / (1 - r * S) ^ 2) := by field_simp
    have e2 : 4 * r / (1 - r * S) * (S / 2 * (ε * D))
        = ε * D * (2 * r * S / (1 - r * S)) := by field_simp; ring
    calc Δ + (r * κ / (1 - r * κ * S) - r / (1 - r * S)) * G
          + r * κ / (1 - r * κ * S) * (S / 2 * lm)
        ≤ ε * D + 2 * r * ε / (1 - r * S) ^ 2 * (S * D * L)
            + 4 * r / (1 - r * S) * (S / 2 * (ε * D)) := by linarith
      _ = ε * D * (1 + 2 * r * S * L / (1 - r * S) ^ 2 + 2 * r * S / (1 - r * S)) := by
          rw [e1, e2]; ring
  have hlast : ε * D * (1 + 2 * r * S * L / (1 - r * S) ^ 2 + 2 * r * S / (1 - r * S))
      ≤ r / (1 - r * S) * (δ * S * D) := by
    have h := mul_le_mul_of_nonneg_left hfin hD0
    calc ε * D * (1 + 2 * r * S * L / (1 - r * S) ^ 2 + 2 * r * S / (1 - r * S))
        = D * (ε * (1 + 2 * r * S * L / (1 - r * S) ^ 2 + 2 * r * S / (1 - r * S))) := by ring
      _ ≤ D * (r * δ * S / (1 - r * S)) := h
      _ = r / (1 - r * S) * (δ * S * D) := by field_simp
  rw [hexp, show r / (1 - r * S) * (G + δ * S * D)
    = r / (1 - r * S) * (δ * S * D) + r / (1 - r * S) * G by ring]
  linarith


end MvPolynomial

/-! ### The absolute height of a condition row -/

namespace NumberField

/-- The absolute logarithmic height of a field element, in terms of Mathlib's relative one. -/
theorem absLogHeight₁_eq_inv_mul {F : Type*} [Field F] [NumberField F] (y : F) :
    absLogHeight₁ y = ((finrank ℚ F : ℝ))⁻¹ * Real.log (Height.mulHeight₁ y) := by
  rw [← absLogHeight_eq_absLogHeight₁, absLogHeight_eq, Height.logHeight_eq_log_mulHeight,
    ← Height.mulHeight₁_eq_mulHeight]

end NumberField

namespace MvPolynomial

/-- **The absolute Arakelov height of a condition row** (Bombieri–Gubler, Lemma 6.3.4): the
sup-norm estimate of `MvPolynomial.mulHeight_hasseDerivRow_le` in the normalization Siegel's
lemma charges in. The square root of the number of monomials is the whole difference between the
two normalizations, and it is what the `δ` of the milestone absorbs. -/
theorem absLogHeight_hasseDerivRow_le {F : Type*} [Field F] [NumberField F] {m : ℕ}
    (d : Fin m → ℕ) (α : Fin m → F) {μ : Fin m →₀ ℕ} (hmu : ∀ j, μ j ≤ d j) :
    Real.log (arakelovMulHeight (hasseDerivRow d α μ)) / (finrank ℚ F : ℝ)
      ≤ 2⁻¹ * Real.log (Fintype.card (∀ j : Fin m, Fin (d j + 1)))
        + ∑ j, (d j : ℝ) * (Real.log 2 + absLogHeight₁ (α j)) := by
  have hdF : (0 : ℝ) < (finrank ℚ F : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have htw : (Height.totalWeight F : ℝ) = (finrank ℚ F : ℝ) := by
    rw [NumberField.totalWeight_eq_finrank]
  have hne : Nonempty (∀ j : Fin m, Fin (d j + 1)) := ⟨fun j ↦ 0⟩
  have hcard : (0 : ℝ) < (Fintype.card (∀ j : Fin m, Fin (d j + 1)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hpos1 : 0 < Height.mulHeight (hasseDerivRow d α μ) := Height.mulHeight_pos _
  have h1 := Real.log_le_log (arakelovMulHeight_pos (hasseDerivRow d α μ))
    (arakelovMulHeight_le_mulHeight (hasseDerivRow d α μ))
  rw [Real.log_mul (by positivity) hpos1.ne', Real.log_rpow hcard, htw] at h1
  have h2 := Real.log_le_log hpos1 (mulHeight_hasseDerivRow_le α hmu)
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_prod (fun j _ ↦ by positivity)] at h2
  have h3 : Real.log (((2 : ℝ) ^ (∑ j, d j)) ^ Height.totalWeight F)
      = (finrank ℚ F : ℝ) * ((∑ j, (d j : ℝ)) * Real.log 2) := by
    rw [← pow_mul, Real.log_pow, ← htw]
    push_cast
    ring
  have h4 : ∑ j, Real.log (Height.mulHeight₁ (α j) ^ d j)
      = ∑ j, (d j : ℝ) * Real.log (Height.mulHeight₁ (α j)) :=
    Finset.sum_congr rfl fun j _ ↦ Real.log_pow _ _
  rw [h3, h4] at h2
  rw [div_le_iff₀ hdF]
  have hterm : ∀ j : Fin m, (d j : ℝ) * (Real.log 2 + NumberField.absLogHeight₁ (α j))
        * (finrank ℚ F : ℝ)
      = (finrank ℚ F : ℝ) * ((d j : ℝ) * Real.log 2)
        + (d j : ℝ) * Real.log (Height.mulHeight₁ (α j)) := by
    intro j
    rw [NumberField.absLogHeight₁_eq_inv_mul]
    field_simp
  have hexp : (2⁻¹ * Real.log (Fintype.card (∀ j : Fin m, Fin (d j + 1)))
        + ∑ j, (d j : ℝ) * (Real.log 2 + NumberField.absLogHeight₁ (α j))) * (finrank ℚ F : ℝ)
      = (finrank ℚ F : ℝ) / 2 * Real.log (Fintype.card (∀ j : Fin m, Fin (d j + 1)))
        + ((finrank ℚ F : ℝ) * ((∑ j, (d j : ℝ)) * Real.log 2)
          + ∑ j, (d j : ℝ) * Real.log (Height.mulHeight₁ (α j))) := by
    rw [add_mul, Finset.sum_mul, Finset.sum_congr rfl fun j _ ↦ hterm j,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hexp]
  linarith only [h1, h2]

/-! ### The index theorem at a fixed multidegree -/

/-- **Layer 2.6 at a fixed multidegree.** -/
theorem exists_ne_zero_le_index_logHeight_le_of_pow_le
    {K : Type*} [Field K] [NumberField K] {F : Type*} [Field F] [NumberField F] [Algebra K F]
    {m N : ℕ} (α : Fin N → Fin m → F) {t : Fin N → ℝ} (ht : ∀ k, 0 < t k)
    {d : Fin m → ℕ} (hd : ∀ j, 0 < d j) {κ : ℝ} (hκ1 : 1 ≤ κ)
    (hκ : ∀ k, (1 + max 1 (t k)⁻¹ * ∑ j, ((d j : ℝ))⁻¹) ^ m ≤ κ)
    (hfeas : (finrank K F : ℝ) * κ * ∑ k, cubeSimplexVolume m (t k) < 1) :
    ∃ P : MvPolynomial (Fin m) K, P ≠ 0 ∧ (∀ j, P.degreeOf j ≤ d j) ∧
      (∀ k, ENNReal.ofReal (t k) ≤ index (fun j ↦ (d j : ℝ)) (α k) (P.map (algebraMap K F))) ∧
      Real.log P.mulHeight / (finrank ℚ K : ℝ)
        ≤ (2 * (finrank ℚ K : ℝ))⁻¹ * Real.log |(NumberField.discr K : ℝ)|
          + (finrank K F : ℝ) * κ
              / (1 - (finrank K F : ℝ) * κ * ∑ k, cubeSimplexVolume m (t k))
            * ((∑ k, cubeSimplexVolume m (t k)
                  * ∑ j, (Real.log 2 + absLogHeight₁ (α k j)) * (d j : ℝ))
              + (∑ k, cubeSimplexVolume m (t k)) / 2
                * Real.log (Fintype.card (∀ j : Fin m, Fin (d j + 1)))) := by
  classical
  have hst : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hFin : Module.Finite K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have hrpos : 0 < finrank K F := Module.finrank_pos
  have hr1 : (1 : ℝ) ≤ (finrank K F : ℝ) := by exact_mod_cast hrpos
  set rr : ℝ := (finrank K F : ℝ) with hrrdef
  set S : ℝ := ∑ k, cubeSimplexVolume m (t k) with hSdef
  set G : ℝ := ∑ k, cubeSimplexVolume m (t k)
    * ∑ j, (Real.log 2 + absLogHeight₁ (α k j)) * (d j : ℝ) with hGdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ cubeSimplexVolume_nonneg m (t k)
  have hκ0 : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  have hb0 : 0 < 1 - rr * κ * S := by linarith
  have hProd0 : (0 : ℝ) ≤ ∏ j, (d j : ℝ) := Finset.prod_nonneg fun j _ ↦ Nat.cast_nonneg _
  -- the bracket is nonnegative
  have hB0 : ∀ k, 0 ≤ ∑ j, (Real.log 2 + absLogHeight₁ (α k j)) * (d j : ℝ) := fun k ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg
      (by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
          have := absLogHeight₁_nonneg (α k j)
          linarith) (Nat.cast_nonneg _)
  have hG0 : 0 ≤ G :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (cubeSimplexVolume_nonneg m (t k)) (hB0 k)
  -- the box
  have hne : Nonempty (∀ j : Fin m, Fin (d j + 1)) := ⟨fun j ↦ 0⟩
  set MM : ℕ := Fintype.card (∀ j : Fin m, Fin (d j + 1)) with hMMdef
  have hMpos : 0 < MM := Fintype.card_pos
  have hM0 : (0 : ℝ) < (MM : ℝ) := by exact_mod_cast hMpos
  have hM1 : (1 : ℝ) ≤ (MM : ℝ) := by exact_mod_cast hMpos
  have hlm0 : 0 ≤ Real.log (MM : ℝ) := Real.log_nonneg hM1
  have hMprod : (MM : ℝ) = ∏ j, ((d j : ℝ) + 1) := by
    rw [hMMdef, Fintype.card_pi]
    push_cast
    simp
  have hProdM : ∏ j, (d j : ℝ) ≤ (MM : ℝ) := by
    rw [hMprod]
    exact Finset.prod_le_prod₀ (fun j _ ↦ Nat.cast_nonneg _)
      fun j _ ↦ le_add_of_nonneg_right zero_le_one
  -- the rows
  obtain ⟨n, e⟩ : Σ' n : ℕ, Fin n ≃ (Σ k : Fin N, {I : ∀ j, Fin (d j + 1) //
      ∑ j, ((I j : ℕ) : ℝ) / (d j : ℝ) < t k}) := ⟨_, (Fintype.equivFin _).symm⟩
  have hncard : n = Fintype.card (Σ k : Fin N, {I : ∀ j, Fin (d j + 1) //
      ∑ j, ((I j : ℕ) : ℝ) / (d j : ℝ) < t k} : Type _) := by
    simpa using Fintype.card_congr e
  have hcardk : ∀ k, (Fintype.card {I : ∀ j, Fin (d j + 1) //
        ∑ j, ((I j : ℕ) : ℝ) / (d j : ℝ) < t k} : ℝ)
      ≤ cubeSimplexVolume m (t k) * (κ * ∏ j, (d j : ℝ)) := by
    intro k
    have h1 : (Fintype.card {I : ∀ j, Fin (d j + 1) //
        ∑ j, ((I j : ℕ) : ℝ) / (d j : ℝ) < t k} : ℝ) ≤ ((latticePoints d (t k)).card : ℝ) := by
      exact_mod_cast card_boxOrder_le_card_latticePoints d (t k)
    refine h1.trans ((card_latticePoints_le hd (ht k)).trans ?_)
    have hk := hκ k
    have hV := cubeSimplexVolume_nonneg m (t k)
    calc cubeSimplexVolume m (t k) * (1 + max 1 (t k)⁻¹ * ∑ j, ((d j : ℝ))⁻¹) ^ m
          * ∏ j, (d j : ℝ)
        ≤ cubeSimplexVolume m (t k) * κ * ∏ j, (d j : ℝ) := by gcongr
      _ = cubeSimplexVolume m (t k) * (κ * ∏ j, (d j : ℝ)) := by ring
  have hcount : (n : ℝ) ≤ κ * S * ∏ j, (d j : ℝ) := by
    have h1 : (n : ℝ) = ∑ k, (Fintype.card {I : ∀ j, Fin (d j + 1) //
        ∑ j, ((I j : ℕ) : ℝ) / (d j : ℝ) < t k} : ℝ) := by
      rw [hncard, Fintype.card_sigma]
      push_cast
      ring
    calc (n : ℝ) = ∑ k, (Fintype.card {I : ∀ j, Fin (d j + 1) //
            ∑ j, ((I j : ℕ) : ℝ) / (d j : ℝ) < t k} : ℝ) := h1
      _ ≤ ∑ k, cubeSimplexVolume m (t k) * (κ * ∏ j, (d j : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ hcardk k
      _ = S * (κ * ∏ j, (d j : ℝ)) := by rw [hSdef, ← Finset.sum_mul]
      _ = κ * S * ∏ j, (d j : ℝ) := by ring
  -- the condition matrix
  let _ : LinearOrder (∀ j : Fin m, Fin (d j + 1)) := linearOrderOfSTO WellOrderingRel
  obtain ⟨A, hAdef⟩ : ∃ A : Matrix (Fin n) (∀ j : Fin m, Fin (d j + 1)) F,
      A = fun i ↦ hasseDerivRow d (α (e i).1) (boxMonomial d (e i).2.1) := ⟨_, rfl⟩
  have hrankn : (A.rank : ℝ) ≤ (n : ℝ) := by
    have h : A.rank ≤ n := by simpa using A.rank_le_card_height
    exact_mod_cast h
  have hrr0 : (0 : ℝ) ≤ rr := by linarith only [hr1]
  have hrκS0 : (0 : ℝ) ≤ rr * κ * S := by positivity
  have hrankM : rr * (A.rank : ℝ) ≤ rr * κ * S * (MM : ℝ) := by
    have h2 : rr * (A.rank : ℝ) ≤ rr * (κ * S * ∏ j, (d j : ℝ)) :=
      mul_le_mul_of_nonneg_left (hrankn.trans hcount) hrr0
    have h3 : rr * (κ * S * ∏ j, (d j : ℝ)) ≤ rr * κ * S * (MM : ℝ) := by
      rw [show rr * (κ * S * ∏ j, (d j : ℝ)) = rr * κ * S * ∏ j, (d j : ℝ) by ring]
      exact mul_le_mul_of_nonneg_left hProdM hrκS0
    linarith only [h2, h3]
  have hfeas' : finrank K F * A.rank < MM := by
    have h1 : ((finrank K F * A.rank : ℕ) : ℝ) = rr * (A.rank : ℝ) := by
      rw [hrrdef]; push_cast; ring
    have h4 : rr * κ * S * (MM : ℝ) < (MM : ℝ) := by
      calc rr * κ * S * (MM : ℝ) < 1 * (MM : ℝ) := by
            refine mul_lt_mul_of_pos_right ?_ hM0
            rw [hrrdef]; exact hfeas
        _ = (MM : ℝ) := one_mul _
    have h5 : ((finrank K F * A.rank : ℕ) : ℝ) < ((MM : ℕ) : ℝ) := by
      rw [h1]; linarith only [hrankM, h4]
    exact_mod_cast h5
  obtain ⟨x, hx0, hxker, hxint, hxle⟩ :=
    NumberField.exists_ne_zero_mem_ker_absMulHeight_le_relative_rank (K := K) A
      (by rw [hMMdef] at hfeas'; exact hfeas')
  rw [← hMMdef] at hxle
  -- the auxiliary polynomial
  obtain ⟨P, hPdef⟩ : ∃ P : MvPolynomial (Fin m) K, P = ofBox d x := ⟨_, rfl⟩
  have hPdeg : ∀ j, P.degreeOf j ≤ d j := by rw [hPdef]; exact degreeOf_ofBox_le x
  have hPcoeff : ∀ I, P.coeff (boxMonomial d I) = x I := by rw [hPdef]; exact coeff_ofBox x
  have hP0 : P ≠ 0 := by
    rw [hPdef]
    exact fun h ↦ hx0 (ofBox_injective (h.trans (map_zero (ofBox d)).symm))
  have hQdeg : ∀ j, (P.map (algebraMap K F)).degreeOf j ≤ d j := fun j ↦
    (degreeOf_map_le _ P j).trans (hPdeg j)
  refine ⟨P, hP0, hPdeg, ?_, ?_⟩
  · -- the index conditions
    intro k
    refine le_index_of_forall_eval_eq_zero (fun j ↦ (d j : ℝ)) (α k) _ fun μ hμ ↦ ?_
    by_cases hbox : ∀ j, μ j ≤ d j
    · obtain ⟨I, rfl⟩ := exists_boxMonomial_eq hbox
      have hw : ∑ j, ((I j : ℕ) : ℝ) / (d j : ℝ) < t k := by
        rw [← sum_weight_boxMonomial d I]; exact hμ
      obtain ⟨i, hi⟩ : ∃ i : Fin n, e i = ⟨k, ⟨I, hw⟩⟩ :=
        ⟨e.symm _, Equiv.apply_symm_apply e _⟩
      have hAi : A i = hasseDerivRow d (α k) (boxMonomial d I) := by
        simp only [hAdef]
        rw [hi]
      have hmv : ∑ I', A i I' * algebraMap K F (x I') = 0 := by
        rw [← Matrix.mulVec_apply_eq_sum, hxker]
        rfl
      rw [eval_hasseDeriv_eq_sum hQdeg]
      refine Eq.trans (Finset.sum_congr rfl fun I' _ ↦ ?_) hmv
      rw [hAi, coeff_map, hPcoeff]
    · push Not at hbox
      obtain ⟨j, hj⟩ := hbox
      rw [hasseDeriv_eq_zero_of_lt (lt_of_le_of_lt (hQdeg j) hj), map_zero]
  · -- the height bound
    have hdF : (0 : ℝ) < (finrank ℚ F : ℝ) := by
      exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
    have hdisc : (0 : ℝ) < |(NumberField.discr K : ℝ)| := by
      have h : (NumberField.discr K : ℝ) ≠ 0 := by
        exact_mod_cast NumberField.discr_ne_zero (K := K)
      positivity
    have hlm0' : 0 ≤ Real.log (MM : ℝ) := hlm0
    have hZ0 : 0 ≤ G + S / 2 * Real.log (MM : ℝ) :=
      add_nonneg hG0 (mul_nonneg (by linarith) hlm0')
    -- the row estimate
    have hrowi : ∀ i : Fin n, Real.log (arakelovMulHeight (A i)) / (finrank ℚ F : ℝ)
        ≤ 2⁻¹ * Real.log (MM : ℝ)
          + ∑ j, (Real.log 2 + absLogHeight₁ (α (e i).1 j)) * (d j : ℝ) := by
      intro i
      have h := absLogHeight_hasseDerivRow_le d (α (e i).1) (boxMonomial_le d (e i).2.1)
      rw [← hMMdef] at h
      have hcomm : ∑ j, (d j : ℝ) * (Real.log 2 + absLogHeight₁ (α (e i).1 j))
          = ∑ j, (Real.log 2 + absLogHeight₁ (α (e i).1 j)) * (d j : ℝ) :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      simp only [hAdef]
      rw [← hcomm]
      exact h
    have hW : ∑ i, Real.log (arakelovMulHeight (A i)) / (finrank ℚ F : ℝ)
        ≤ κ * (∏ j, (d j : ℝ)) * (G + S / 2 * Real.log (MM : ℝ)) := by
      have h1 : ∑ i, Real.log (arakelovMulHeight (A i)) / (finrank ℚ F : ℝ)
          ≤ ∑ i : Fin n, (2⁻¹ * Real.log (MM : ℝ)
              + ∑ j, (Real.log 2 + absLogHeight₁ (α (e i).1 j)) * (d j : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ hrowi i
      have h2 : ∑ i : Fin n, (2⁻¹ * Real.log (MM : ℝ)
              + ∑ j, (Real.log 2 + absLogHeight₁ (α (e i).1 j)) * (d j : ℝ))
          = ∑ k, (Fintype.card {I : ∀ j, Fin (d j + 1) //
                ∑ j, ((I j : ℕ) : ℝ) / (d j : ℝ) < t k} : ℝ)
              * (2⁻¹ * Real.log (MM : ℝ)
                + ∑ j, (Real.log 2 + absLogHeight₁ (α k j)) * (d j : ℝ)) := by
        rw [Equiv.sum_comp e (fun ρ ↦ 2⁻¹ * Real.log (MM : ℝ)
            + ∑ j, (Real.log 2 + absLogHeight₁ (α ρ.1 j)) * (d j : ℝ)),
          ← Finset.univ_sigma_univ, Finset.sum_sigma]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h3 : ∑ k, (Fintype.card {I : ∀ j, Fin (d j + 1) //
                ∑ j, ((I j : ℕ) : ℝ) / (d j : ℝ) < t k} : ℝ)
              * (2⁻¹ * Real.log (MM : ℝ)
                + ∑ j, (Real.log 2 + absLogHeight₁ (α k j)) * (d j : ℝ))
          ≤ ∑ k, cubeSimplexVolume m (t k) * (κ * ∏ j, (d j : ℝ))
              * (2⁻¹ * Real.log (MM : ℝ)
                + ∑ j, (Real.log 2 + absLogHeight₁ (α k j)) * (d j : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hcardk k)
          (add_nonneg (by positivity) (hB0 k))
      have h4 : ∑ k, cubeSimplexVolume m (t k) * (κ * ∏ j, (d j : ℝ))
              * (2⁻¹ * Real.log (MM : ℝ)
                + ∑ j, (Real.log 2 + absLogHeight₁ (α k j)) * (d j : ℝ))
          = κ * (∏ j, (d j : ℝ)) * (G + S / 2 * Real.log (MM : ℝ)) := by
        have hterm : ∀ k : Fin N, cubeSimplexVolume m (t k) * (κ * ∏ j, (d j : ℝ))
              * (2⁻¹ * Real.log (MM : ℝ)
                + ∑ j, (Real.log 2 + absLogHeight₁ (α k j)) * (d j : ℝ))
            = (κ * ∏ j, (d j : ℝ)) * (cubeSimplexVolume m (t k) * (2⁻¹ * Real.log (MM : ℝ)))
              + (κ * ∏ j, (d j : ℝ)) * (cubeSimplexVolume m (t k)
                  * ∑ j, (Real.log 2 + absLogHeight₁ (α k j)) * (d j : ℝ)) := fun k ↦ by ring
        rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Finset.sum_mul, ← hGdef, ← hSdef]
        ring
      linarith [h1, h3]
    -- the logarithm of the Siegel bound
    have hRk0 : (0 : ℝ)
        < ∏ i, (arakelovMulHeight (A i) ^ ((finrank ℚ F : ℝ))⁻¹) ^ finrank K F :=
      Finset.prod_pos fun i _ ↦ pow_pos (Real.rpow_pos_of_pos (arakelovMulHeight_pos _) _) _
    have hlogRk : Real.log (∏ i, (arakelovMulHeight (A i) ^ ((finrank ℚ F : ℝ))⁻¹)
          ^ finrank K F)
        = rr * ∑ i, Real.log (arakelovMulHeight (A i)) / (finrank ℚ F : ℝ) := by
      rw [Real.log_prod (f := fun i : Fin n ↦
          (arakelovMulHeight (A i) ^ ((finrank ℚ F : ℝ))⁻¹) ^ finrank K F)
        (fun i _ ↦ (pow_pos (Real.rpow_pos_of_pos (arakelovMulHeight_pos _) _) _).ne'),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.log_pow, Real.log_rpow (arakelovMulHeight_pos _), hrrdef]
      ring
    have hxP : absMulHeight x = P.mulHeight ^ ((finrank ℚ K : ℝ))⁻¹ := by
      rw [← funext hPcoeff]
      exact absMulHeight_coeff_box P hPdeg
    have hlogle := Real.log_le_log (absMulHeight_pos x) hxle
    rw [hxP, Real.log_rpow (MvPolynomial.mulHeight_pos P),
      Real.log_mul (Real.rpow_pos_of_pos hdisc _).ne' (Real.rpow_pos_of_pos hRk0 _).ne',
      Real.log_rpow hdisc, Real.log_rpow hRk0, hlogRk] at hlogle
    -- the denominator
    have hden2 : (MM : ℝ) * (1 - rr * κ * S) ≤ (MM : ℝ) - rr * (A.rank : ℝ) := by
      linarith [hrankM]
    have hden1 : (0 : ℝ) < (MM : ℝ) * (1 - rr * κ * S) := mul_pos hM0 hb0
    have hden0 : (0 : ℝ) < (MM : ℝ) - rr * (A.rank : ℝ) := lt_of_lt_of_le hden1 hden2
    have hCnn : (0 : ℝ) ≤ rr * κ / (1 - rr * κ * S) * (G + S / 2 * Real.log (MM : ℝ)) :=
      mul_nonneg (div_nonneg (mul_nonneg hrr0 hκ0.le) hb0.le) hZ0
    have hkey : ((MM : ℝ) - rr * (A.rank : ℝ))⁻¹
          * (rr * ∑ i, Real.log (arakelovMulHeight (A i)) / (finrank ℚ F : ℝ))
        ≤ rr * κ / (1 - rr * κ * S) * (G + S / 2 * Real.log (MM : ℝ)) := by
      rw [← div_eq_inv_mul, div_le_iff₀ hden0]
      have e1 : rr * κ / (1 - rr * κ * S) * (G + S / 2 * Real.log (MM : ℝ))
            * ((MM : ℝ) * (1 - rr * κ * S))
          = rr * κ * (MM : ℝ) * (G + S / 2 * Real.log (MM : ℝ)) := by
        field_simp
      have e2 : rr * ∑ i, Real.log (arakelovMulHeight (A i)) / (finrank ℚ F : ℝ)
          ≤ rr * κ * (MM : ℝ) * (G + S / 2 * Real.log (MM : ℝ)) := by
        calc rr * ∑ i, Real.log (arakelovMulHeight (A i)) / (finrank ℚ F : ℝ)
            ≤ rr * (κ * (∏ j, (d j : ℝ)) * (G + S / 2 * Real.log (MM : ℝ))) :=
              mul_le_mul_of_nonneg_left hW hrr0
          _ ≤ rr * κ * (MM : ℝ) * (G + S / 2 * Real.log (MM : ℝ)) := by
              rw [show rr * (κ * (∏ j, (d j : ℝ)) * (G + S / 2 * Real.log (MM : ℝ)))
                  = rr * κ * (G + S / 2 * Real.log (MM : ℝ)) * ∏ j, (d j : ℝ) by ring,
                show rr * κ * (MM : ℝ) * (G + S / 2 * Real.log (MM : ℝ))
                  = rr * κ * (G + S / 2 * Real.log (MM : ℝ)) * (MM : ℝ) by ring]
              exact mul_le_mul_of_nonneg_left hProdM
                (mul_nonneg (mul_nonneg hrr0 hκ0.le) hZ0)
      have e3 : rr * κ / (1 - rr * κ * S) * (G + S / 2 * Real.log (MM : ℝ))
            * ((MM : ℝ) * (1 - rr * κ * S))
          ≤ rr * κ / (1 - rr * κ * S) * (G + S / 2 * Real.log (MM : ℝ))
            * ((MM : ℝ) - rr * (A.rank : ℝ)) :=
        mul_le_mul_of_nonneg_left hden2 hCnn
      linarith [e1, e2, e3]
    rw [div_eq_inv_mul]
    linarith [hlogle, hkey]

/-! ### The index theorem -/

-- The auxiliary polynomial proof has several nested weighted sums.
set_option maxHeartbeats 900000 in
/-- **Layer 2.6 — the auxiliary polynomial** (Bombieri–Gubler, Lemma 6.3.4). -/
theorem exists_ne_zero_le_index_logHeight_le
    {K : Type*} [Field K] [NumberField K] {F : Type*} [Field F] [NumberField F] [Algebra K F]
    {m N : ℕ} (α : Fin N → Fin m → F) {t : Fin N → ℝ} (ht : ∀ k, 0 < t k)
    (hfeas : (finrank K F : ℝ) * ∑ k, cubeSimplexVolume m (t k) < 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ D₀ : ℕ, ∀ d : Fin m → ℕ, (∀ j, D₀ ≤ d j) →
      ∃ P : MvPolynomial (Fin m) K, P ≠ 0 ∧ (∀ j, P.degreeOf j ≤ d j) ∧
        (∀ k, ENNReal.ofReal (t k)
            ≤ index (fun j ↦ (d j : ℝ)) (α k) (P.map (algebraMap K F))) ∧
        Real.log P.mulHeight / (finrank ℚ K : ℝ)
          ≤ (finrank K F : ℝ) / (1 - (finrank K F : ℝ) * ∑ k, cubeSimplexVolume m (t k))
            * ∑ k, ∑ j, cubeSimplexVolume m (t k)
                * (absLogHeight₁ (α k j) + Real.log 2 + δ) * (d j : ℝ) := by
  classical
  have hst : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hFin : Module.Finite K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have hrpos : 0 < finrank K F := Module.finrank_pos
  have hr1 : (1 : ℝ) ≤ (finrank K F : ℝ) := by exact_mod_cast hrpos
  -- No points: the constant polynomial `1` does the job.
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · subst hN0
    exact ⟨0, fun d _ ↦ ⟨1, one_ne_zero, fun j ↦ by simp, fun k ↦ k.elim0,
      by simp [MvPolynomial.mulHeight_one]⟩⟩
  -- No variables: the feasibility hypothesis is contradictory.
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · exfalso
    subst hm0
    have hV : ∀ k : Fin N, cubeSimplexVolume 0 (t k) = 1 := fun k ↦
      cubeSimplexVolume_eq_one 0 (by simpa using (ht k).le)
    have hS : ∑ k, cubeSimplexVolume 0 (t k) = (N : ℝ) := by simp [hV]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
    rw [hS] at hfeas
    nlinarith
  have : NeZero N := ⟨hNpos.ne'⟩
  have : NeZero m := ⟨hmpos.ne'⟩
  -- The data of the estimate.
  have hVpos : ∀ k, 0 < cubeSimplexVolume m (t k) := fun k ↦ cubeSimplexVolume_pos m (ht k)
  have hSpos : 0 < ∑ k, cubeSimplexVolume m (t k) :=
    Finset.sum_pos (fun k _ ↦ hVpos k) Finset.univ_nonempty
  set rr : ℝ := (finrank K F : ℝ) with hrrdef
  set S : ℝ := ∑ k, cubeSimplexVolume m (t k) with hSdef
  have ha0 : 0 < 1 - rr * S := by linarith
  -- a uniform bound for the local heights
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log 2 + ∑ k, ∑ j, absLogHeight₁ (α k j) := ⟨_, rfl⟩
  have hL0 : 0 < L := by
    have h1 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have h2 : (0 : ℝ) ≤ ∑ k, ∑ j, absLogHeight₁ (α k j) :=
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ absLogHeight₁_nonneg _
    rw [hLdef]; linarith
  have hLle : ∀ k j, Real.log 2 + absLogHeight₁ (α k j) ≤ L := by
    intro k j
    have h1 : absLogHeight₁ (α k j) ≤ ∑ j', absLogHeight₁ (α k j') :=
      Finset.single_le_sum (fun j' _ ↦ absLogHeight₁_nonneg _) (Finset.mem_univ j)
    have h2 : (∑ j', absLogHeight₁ (α k j')) ≤ ∑ k', ∑ j', absLogHeight₁ (α k' j') :=
      Finset.single_le_sum
        (fun k' _ ↦ Finset.sum_nonneg fun j' _ ↦ absLogHeight₁_nonneg (α k' j')) (Finset.mem_univ k)
    rw [hLdef]; linarith
  -- the small parameter
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ,
      Q = 1 + 2 * rr * S * L / (1 - rr * S) ^ 2 + 2 * rr * S / (1 - rr * S) := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by
    rw [hQdef]
    have h1 : (0 : ℝ) < 2 * rr * S * L / (1 - rr * S) ^ 2 := by positivity
    have h2 : (0 : ℝ) < 2 * rr * S / (1 - rr * S) := by positivity
    linarith
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ,
      ε = min 1 (min ((1 - rr * S) / (2 * rr * S)) ((rr * δ * S / (1 - rr * S)) / Q)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hεdef]
    exact lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hε1 : ε ≤ 1 := by rw [hεdef]; exact min_le_left _ _
  have hεa : ε * (rr * S) ≤ (1 - rr * S) / 2 := by
    have h : ε ≤ (1 - rr * S) / (2 * rr * S) :=
      le_trans (by rw [hεdef]; exact min_le_right _ _) (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hfin : ε * Q ≤ rr * δ * S / (1 - rr * S) := by
    have h : ε ≤ (rr * δ * S / (1 - rr * S)) / Q :=
      le_trans (by rw [hεdef]; exact min_le_right _ _) (min_le_right _ _)
    rw [le_div_iff₀ hQ0] at h
    exact h
  -- the threshold
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = 1 + ∑ k, (t k)⁻¹ := ⟨_, rfl⟩
  have hT1 : (1 : ℝ) ≤ T := by
    rw [hTdef]
    have : (0 : ℝ) ≤ ∑ k, (t k)⁻¹ :=
      Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (ht k).le
    linarith
  have hTk : ∀ k, max 1 (t k)⁻¹ ≤ T := by
    intro k
    refine max_le hT1 ?_
    have h1 : (t k)⁻¹ ≤ ∑ k', (t k')⁻¹ :=
      Finset.single_le_sum (f := fun k' ↦ (t k')⁻¹)
        (fun k' _ ↦ inv_nonneg.mpr (ht k').le) (Finset.mem_univ k)
    rw [hTdef]; linarith
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ : ℝ,
      Δ = (2 * (finrank ℚ K : ℝ))⁻¹ * Real.log |(NumberField.discr K : ℝ)| := ⟨_, rfl⟩
  have hdisc1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have h : (1 : ℤ) ≤ |NumberField.discr K| :=
      Int.one_le_abs (NumberField.discr_ne_zero K)
    calc (1 : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
      _ ≤ ((|NumberField.discr K| : ℤ) : ℝ) := by exact_mod_cast h
      _ = |(NumberField.discr K : ℝ)| := by push_cast [abs_abs]; rfl
  have hΔ0 : 0 ≤ Δ := by
    rw [hΔdef]
    have : (0 : ℝ) ≤ Real.log |(NumberField.discr K : ℝ)| := Real.log_nonneg hdisc1
    positivity
  refine ⟨⌈max (max (T * m ^ 2 * 2 ^ m / ε) (9 / ε ^ 2)) (Δ / ε)⌉₊ + 1, fun d hd ↦ ?_⟩
  have hdX : ∀ j, max (max (T * m ^ 2 * 2 ^ m / ε) (9 / ε ^ 2)) (Δ / ε) ≤ (d j : ℝ) := by
    intro j
    refine le_trans (Nat.le_ceil _) ?_
    exact_mod_cast le_trans (Nat.le_succ _) (hd j)
  have hd1 : ∀ j, 1 ≤ d j := fun j ↦ le_trans (Nat.le_add_left 1 _) (hd j)
  have hdpos : ∀ j, 0 < d j := fun j ↦ hd1 j
  have hd1R : ∀ j, (1 : ℝ) ≤ (d j : ℝ) := fun j ↦ by exact_mod_cast hd1 j
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmpos
  -- The lattice-point correction is at most `κ = 1 + ε`.
  have hκ0 : (0 : ℝ) < 1 + ε := by linarith
  have hκ1 : (1 : ℝ) ≤ 1 + ε := by linarith
  have hrκS : rr * (1 + ε) * S < 1 := by linarith only [hεa, hfeas]
  have hXpos : (0 : ℝ) < T * (m : ℝ) ^ 2 * 2 ^ m := by positivity
  have hinv : ∀ j, ((d j : ℝ))⁻¹ ≤ ε / (T * (m : ℝ) ^ 2 * 2 ^ m) := by
    intro j
    have h1 : T * (m : ℝ) ^ 2 * 2 ^ m / ε ≤ (d j : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hdX j)
    rw [div_le_iff₀ hε0] at h1
    rw [← one_div, div_le_div_iff₀ (by linarith [hd1R j]) hXpos]
    nlinarith [hd1R j]
  have hsuminv : ∑ j, ((d j : ℝ))⁻¹ ≤ ε / (T * (m : ℝ) * 2 ^ m) := by
    calc ∑ j, ((d j : ℝ))⁻¹ ≤ ∑ _j : Fin m, ε / (T * (m : ℝ) ^ 2 * 2 ^ m) :=
          Finset.sum_le_sum fun j _ ↦ hinv j
      _ = (m : ℝ) * (ε / (T * (m : ℝ) ^ 2 * 2 ^ m)) := by simp
      _ = ε / (T * (m : ℝ) * 2 ^ m) := by field_simp
  have hmpow : (1 : ℝ) ≤ (m : ℝ) * 2 ^ m := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    nlinarith
  have hpow : ∀ k, (1 + max 1 (t k)⁻¹ * ∑ j, ((d j : ℝ))⁻¹) ^ m ≤ 1 + ε := by
    intro k
    have hs0 : (0 : ℝ) ≤ ∑ j, ((d j : ℝ))⁻¹ := Finset.sum_nonneg fun j _ ↦ by positivity
    have hmax0 : (0 : ℝ) ≤ max 1 (t k)⁻¹ := le_trans zero_le_one (le_max_left _ _)
    have h0 : 0 ≤ max 1 (t k)⁻¹ * ∑ j, ((d j : ℝ))⁻¹ := mul_nonneg hmax0 hs0
    have hrhok : max 1 (t k)⁻¹ * ∑ j, ((d j : ℝ))⁻¹ ≤ ε / ((m : ℝ) * 2 ^ m) := by
      calc max 1 (t k)⁻¹ * ∑ j, ((d j : ℝ))⁻¹ ≤ T * (ε / (T * (m : ℝ) * 2 ^ m)) :=
            mul_le_mul (hTk k) hsuminv hs0 (by linarith)
        _ = ε / ((m : ℝ) * 2 ^ m) := by field_simp
    exact Real.one_add_pow_le_one_add h0 hε1 hmpow hrhok
  -- Apply the index theorem at this multidegree.
  obtain ⟨P, hP0, hPdeg, hPindex, hPheight⟩ :=
    exists_ne_zero_le_index_logHeight_le_of_pow_le α ht hdpos hκ1 hpow
      (by rw [← hrrdef, ← hSdef]; exact hrκS)
  refine ⟨P, hP0, hPdeg, hPindex, le_trans hPheight ?_⟩
  -- The bookkeeping.
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = ∑ k, cubeSimplexVolume m (t k)
      * ∑ j, (Real.log 2 + absLogHeight₁ (α k j)) * (d j : ℝ) := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = ∑ j, (d j : ℝ) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hDdef]; exact Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg _
  have hGD : G ≤ S * D * L := by
    rw [hGdef, hSdef, hDdef]
    have hk : ∀ k : Fin N, ∑ j, (Real.log 2 + absLogHeight₁ (α k j)) * (d j : ℝ)
        ≤ (∑ j, (d j : ℝ)) * L := by
      intro k
      calc ∑ j, (Real.log 2 + absLogHeight₁ (α k j)) * (d j : ℝ)
          ≤ ∑ j, L * (d j : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hLle k j) (Nat.cast_nonneg _)
        _ = (∑ j, (d j : ℝ)) * L := by rw [← Finset.mul_sum]; ring
    calc ∑ k, cubeSimplexVolume m (t k) * ∑ j, (Real.log 2 + absLogHeight₁ (α k j)) * (d j : ℝ)
        ≤ ∑ k, cubeSimplexVolume m (t k) * ((∑ j, (d j : ℝ)) * L) :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hk k) (cubeSimplexVolume_nonneg m (t k))
      _ = (∑ k, cubeSimplexVolume m (t k)) * (∑ j, (d j : ℝ)) * L := by
          rw [← Finset.sum_mul]; ring
  -- the number of monomials is negligible
  have hMprod : ((Fintype.card (∀ j : Fin m, Fin (d j + 1))) : ℝ) = ∏ j, ((d j : ℝ) + 1) := by
    rw [Fintype.card_pi]
    push_cast
    simp
  have hlogd : ∀ j, Real.log ((d j : ℝ) + 1) ≤ ε * (d j : ℝ) := fun j ↦
    Real.log_add_one_le_mul hε0 (hd1R j)
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hdX j))
  have hlmD : Real.log ((Fintype.card (∀ j : Fin m, Fin (d j + 1))) : ℝ) ≤ ε * D := by
    rw [hMprod, Real.log_prod (f := fun j : Fin m ↦ (d j : ℝ) + 1)
      (fun j _ ↦ by have := hd1R j; positivity), hDdef, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ hlogd j
  have hlm0 : 0 ≤ Real.log ((Fintype.card (∀ j : Fin m, Fin (d j + 1))) : ℝ) := by
    refine Real.log_nonneg ?_
    exact_mod_cast Fintype.card_pos
  have hΔD : Δ ≤ ε * D := by
    obtain ⟨j0⟩ : Nonempty (Fin m) := ⟨⟨0, hmpos⟩⟩
    have h1 : Δ / ε ≤ (d j0 : ℝ) := le_trans (le_max_right _ _) (hdX j0)
    have h2 : (d j0 : ℝ) ≤ D := by
      rw [hDdef]
      exact Finset.single_le_sum (f := fun j ↦ (d j : ℝ))
        (fun j _ ↦ Nat.cast_nonneg _) (Finset.mem_univ j0)
    rw [div_le_iff₀ hε0] at h1
    nlinarith
  -- the target, rewritten
  have htarget : ∑ k, ∑ j, cubeSimplexVolume m (t k)
      * (absLogHeight₁ (α k j) + Real.log 2 + δ) * (d j : ℝ) = G + δ * S * D := by
    rw [hGdef, hSdef, hDdef]
    have hk : ∀ k : Fin N, ∑ j, cubeSimplexVolume m (t k)
          * (absLogHeight₁ (α k j) + Real.log 2 + δ) * (d j : ℝ)
        = cubeSimplexVolume m (t k) * ∑ j, (Real.log 2 + absLogHeight₁ (α k j)) * (d j : ℝ)
          + δ * (cubeSimplexVolume m (t k) * ∑ j, (d j : ℝ)) := by
      intro k
      rw [Finset.mul_sum, show δ * (cubeSimplexVolume m (t k) * ∑ j, (d j : ℝ))
          = ∑ j, δ * (cubeSimplexVolume m (t k) * (d j : ℝ)) by
            rw [Finset.mul_sum, Finset.mul_sum], ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Finset.sum_congr rfl fun k _ ↦ hk k, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  rw [← hrrdef, ← hSdef, ← hGdef, ← hΔdef, htarget]
  rw [hQdef] at hfin
  exact auxiliaryPolynomial_numeric_bound (by linarith) hSpos hfeas hκ1 le_rfl hε0 hε1 hεa
    hlm0 hlmD hΔD hD0 hGD hL0 hfin

/-! ### Acceptance criteria -/

/-- **Rejection test: with no variables the feasibility hypothesis forbids every point.** The
region `𝒱₀(t)` is a point of volume `1` as soon as `t ≥ 0`, so `r ∑ k, V₀(t k) = r N`, and
`r ≥ 1` leaves no room for a single point. This is not an artefact: a nonzero polynomial in no
variables is a nonzero constant, whose index at any point is `0`. -/
example {K : Type*} [Field K] [NumberField K] {F : Type*} [Field F] [NumberField F] [Algebra K F]
    {N : ℕ} {t : Fin N → ℝ} (ht : ∀ k, 0 < t k)
    (hfeas : (finrank K F : ℝ) * ∑ k, cubeSimplexVolume 0 (t k) < 1) : N = 0 := by
  have hst : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hFin : Module.Finite K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have hr1 : (1 : ℝ) ≤ (finrank K F : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := K) (M := F)
  have hV : ∀ k : Fin N, cubeSimplexVolume 0 (t k) = 1 := fun k ↦
    cubeSimplexVolume_eq_one 0 (by simpa using (ht k).le)
  rw [show ∑ k, cubeSimplexVolume 0 (t k) = (N : ℝ) by simp [hV]] at hfeas
  by_contra h
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  nlinarith

/-- **Rejection test: the smallness of `ε` is not decoration.** The feasibility hypothesis of
the construction is `r κ S < 1` with `κ = 1 + ε` the lattice-point correction, and it does not
follow from the milestone's `r S < 1`: at `r = 1` and `S = 1/2` the hypothesis survives `ε` up to
`1` and no further. This is what `D₀` is chosen to guarantee, and it is why the choice of `ε`
comes before the choice of `D₀` and not after. -/
example : (1 : ℝ) * (1 / 2) < 1 ∧ ¬ ((1 : ℝ) * (1 + 1) * (1 / 2) < 1) := by norm_num

end MvPolynomial

end

end
end Upstream52
