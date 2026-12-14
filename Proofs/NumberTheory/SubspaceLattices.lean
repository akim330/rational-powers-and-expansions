import Proofs.NumberTheory.SubspaceVolumes
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Analysis.Matrix.LDL
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Order.Sum.Order
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Data.Fintype.Order
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Basic.Real.Pointwise
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Height.Basic

/-!
Standalone adaptation for Lean 4.36.0 of selected proofs from
rwst/Subspace-Theorems at e345643c2531c6902c38d316c3490f5b55b182cc.
Original authors and licenses are indicated at each source boundary.
Changes include regrouping imports and delimiting module scopes.
-/

-- Upstream file ArithmeticHeights/MixedLattice.lean
section Upstream28
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/







/-!
# The mixed space of tuples, and the archimedean local factor as a determinant

For a number field `K` and a finite index type `ι`, the euclidean mixed space of `ι`-tuples is
`mixedPi K ι = PiLp 2 (fun _ : ι ↦ euclidean.mixedSpace K)`: the real carrier `(K ⊗ ℝ)ⁱ` of `Kⁱ`,
with the inner product for which the image of `(𝓞 K)ⁱ` is a lattice of the covolume Mathlib's
`covolume_integerLattice` computes. This file gives that space its trace form, attaches to a
matrix `Y` over the mixed space the `ℝ`-linear map of tuple spaces it defines, and identifies the
determinant of the associated Gram endomorphism `Y Yᴴ` with the archimedean local factor of the
Arakelov height of the Plücker point of `Y`.

That last identification is **Schmidt's Lemma 4**, and it is the archimedean half of the covolume
identity of Layer 4.3.

## Main definitions

* `NumberField.mixedEmbedding.mixedTrace`: the real trace functional on the mixed space, the sum
  of the real coordinates and of the real parts of the complex ones.
* `NumberField.mixedEmbedding.mixedPi`: the euclidean mixed space of `ι`-tuples.
* `NumberField.mixedEmbedding.toMixedPi`: the identification of `ι → mixedSpace K` with it.
* `NumberField.mixedEmbedding.mixedPiMap`: the `ℝ`-linear map `mixedPi K κ → mixedPi K ι` a matrix
  `Y : Matrix κ ι (mixedSpace K)` defines, acting by `u ↦ Yᵀ *ᵥ u`.
* `NumberField.mixedEmbedding.mixedPiEnd`: the endomorphism `Y Yᴴ` of `mixedPi K κ`.

## Main results

* `NumberField.mixedEmbedding.inner_euclidean`: `⟪a, b⟫ = mixedTrace (star a * b)`. The inner
  product of the euclidean mixed space is a trace form, so multiplication by an element of the
  mixed space has `star` for its adjoint.
* `NumberField.mixedEmbedding.inner_mixedPiMap`: `⟪Y x, Y y⟫ = ⟪(Y Yᴴ) x, y⟫`, the statement that
  `mixedPiEnd Y` is the Gram operator of `mixedPiMap Y`.
* `NumberField.mixedEmbedding.det_mixedPiEnd`: its determinant is `Algebra.norm ℝ (det (Y Yᴴ))`.
* `NumberField.mixedEmbedding.norm_mixedSpace`: the algebra norm on the mixed space is
  `∏_{w real} z_w · ∏_{w complex} |z_w|²`.
* `NumberField.mixedEmbedding.norm_det_gram`: **Schmidt's Lemma 4**, the composite
  `Algebra.norm ℝ (det (ι(Y) ι(Y)ᴴ)) = ∏_{v | ∞} (∑ₛ v(pₛ)²)^{mult v}` for `p` the Plücker point
  of a matrix `Y` over `K`.

## Implementation notes

⚠ **The archimedean half is Cauchy–Binet over the commutative star ring `mixedSpace K`, not a
place-by-place computation.** The mixed space is a product of copies of `ℝ` and `ℂ`, hence a
commutative `ℝ`-algebra with a star operation — the identity on the real factors and complex
conjugation on the complex ones. Over it, `Matrix.det_mul_conjTranspose_self_eq_sum` of Layer 3.4
computes `det (Y Yᴴ)` as `∑ₛ pₛ · star pₛ` in one step, and `exteriorPower.plucker_map` identifies
`p` with the mixed embedding of the Plücker point over `K`. The descent to `ℝ` is then
`LinearMap.det_restrictScalars`: the real determinant of a `mixedSpace K`-linear endomorphism is
the algebra norm of its mixed determinant. **Nothing is ever decomposed by place**, and the
`2^{−r₂}` of the milestone never appears here — it enters only through the covolume of `𝓞 K`.

⚠ **The adjoint is never constructed.** `ZLattice.det_gram_of_inner` asks only for *some* operator
`A` with `⟪f x, f y⟫ = ⟪A x, y⟫`, and `mixedPiEnd Y` is that operator by a one-line matrix identity
(`sum_star_mulVec`) together with the trace-form description of the inner product. So
`LinearMap.adjoint` and its finite-dimensional hypotheses stay out of the development.

⚠ **Instance search on this space is expensive**, because `mixedPi K ι` is a `PiLp` over a `WithLp`
of a product of two `PiLp`s, and the index types of the last two are subtypes of `InfinitePlace K`
that only a classical `Fintype` instance sees. The `Prop`-valued instances (`BorelSpace`,
`FiniteDimensional`) are therefore declared once here rather than rediscovered at every use site;
without them the elaboration of the covolume identity exceeds the default heartbeat budget.

## References

W. M. Schmidt, "On heights of algebraic subspaces and diophantine approximations", *Annals of
Mathematics* **85** (1967), 430–472, §3, Lemma 4, which is `norm_det_gram` composed with the
covolume of `𝓞 K`.

This is Layer 4.3 of the `ArithmeticHeights` roadmap, the archimedean half of the number-field
case.
-/

section

noncomputable section

namespace NumberField.mixedEmbedding

open Module MeasureTheory Matrix NumberField.InfinitePlace
open scoped ComplexConjugate

variable (K : Type*) [Field K] [NumberField K]

open scoped Classical in
/-- The **real trace functional** on the mixed space: the sum of the real coordinates and of the
real parts of the complex ones. It is the functional for which the euclidean inner product of the
mixed space is `⟪a, b⟫ = mixedTrace (star a * b)`, so that multiplication by an element of the
mixed space has `star` for its adjoint. -/
def mixedTrace : mixedSpace K →ₗ[ℝ] ℝ where
  toFun z := (∑ w, z.1 w) + ∑ w, (z.2 w).re
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Complex.add_re, Finset.sum_add_distrib]
    ring
  map_smul' c a := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply,
      mul_add, Finset.mul_sum]

variable {K}

omit [NumberField K] in
@[simp] theorem star_fst (z : mixedSpace K) (w : {w : InfinitePlace K // IsReal w}) :
    (star z).1 w = z.1 w := rfl

omit [NumberField K] in
@[simp] theorem star_snd (z : mixedSpace K) (w : {w : InfinitePlace K // IsComplex w}) :
    (star z).2 w = conj (z.2 w) := rfl

open scoped Classical in
/-- **The inner product of the euclidean mixed space is a trace form.** -/
theorem inner_euclidean (a b : euclidean.mixedSpace K) :
    inner ℝ a b = mixedTrace K (star (euclidean.toMixed K a) * (euclidean.toMixed K b)) := by
  rw [show (inner ℝ a b : ℝ) = inner ℝ a.ofLp.1 b.ofLp.1 + inner ℝ a.ofLp.2 b.ofLp.2 from rfl,
    PiLp.inner_apply, PiLp.inner_apply]
  simp only [mixedTrace, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_mul, Prod.snd_mul,
    Pi.mul_apply, star_fst, star_snd, RCLike.inner_apply, Complex.inner, conj_trivial]
  congr 1
  · exact Finset.sum_congr rfl fun w _ ↦ by rw [mul_comm]; rfl
  · exact Finset.sum_congr rfl fun w _ ↦ by rw [mul_comm]; rfl

variable (K)

open scoped Classical in
/-- The mixed space of `ι`-tuples, as a euclidean space: this is the ambient in which the lattice
of integral points of a subspace of `Kⁱ` lives. -/
abbrev mixedPi (ι : Type*) := PiLp 2 (fun _ : ι ↦ euclidean.mixedSpace K)

open scoped Classical in
/-- Reading a tuple of mixed-space points as a point of the euclidean tuple space. -/
def toMixedPi (ι : Type*) : (ι → mixedSpace K) ≃ₗ[ℝ] mixedPi K ι :=
  (LinearEquiv.piCongrRight fun _ ↦ (euclidean.toMixed K).symm.toLinearEquiv).trans
    (WithLp.linearEquiv 2 ℝ (∀ _ : ι, euclidean.mixedSpace K)).symm

open scoped Classical in
/-- The Borel structure of the euclidean tuple space, declared once so that instance search does
not have to rediscover it through the nested `WithLp` structure at every use site. -/
instance instBorelSpaceMixedPi (ι : Type*) [Finite ι] : BorelSpace (mixedPi K ι) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  infer_instance

open scoped Classical in
/-- The euclidean tuple space is finite-dimensional, declared once for the same reason. -/
instance instFiniteDimensionalMixedPi (ι : Type*) [Finite ι] :
    FiniteDimensional ℝ (mixedPi K ι) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  infer_instance

variable {K}

open scoped Classical in
@[simp] theorem toMixedPi_apply {ι : Type*} (u : ι → mixedSpace K) :
    toMixedPi K ι u = (WithLp.linearEquiv 2 ℝ (∀ _ : ι, euclidean.mixedSpace K)).symm
      (fun l ↦ (euclidean.toMixed K).symm (u l)) := rfl

open scoped Classical in
/-- **The inner product of the euclidean tuple space is the sum of the local trace forms.** -/
theorem inner_toMixedPi {ι : Type*} [Fintype ι] (u v : ι → mixedSpace K) :
    inner ℝ (toMixedPi K ι u) (toMixedPi K ι v) = ∑ l, mixedTrace K (star (u l) * v l) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [inner_euclidean]
  congr 1

section Matrices

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [NumberField K] [DecidableEq κ] in
/-- **The mixed-space identity behind the adjoint.** Pairing two images of the matrix `Y` against
the trace form is pairing against the Gram matrix `Y Yᴴ`. -/
theorem sum_star_mulVec (Y : Matrix κ ι (mixedSpace K)) (u v : κ → mixedSpace K) :
    ∑ l, star ((Yᵀ *ᵥ u) l) * ((Yᵀ *ᵥ v) l) = ∑ j, star ((((Y * Yᴴ)ᵀ) *ᵥ u) j) * v j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum, star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact Finset.sum_congr rfl fun l _ ↦ by ring

open scoped Classical in
/-- The `ℝ`-linear map of euclidean tuple spaces attached to a matrix over the mixed space. -/
def mixedPiMap (Y : Matrix κ ι (mixedSpace K)) : mixedPi K κ →ₗ[ℝ] mixedPi K ι :=
  (toMixedPi K ι).toLinearMap ∘ₗ (LinearMap.restrictScalars ℝ (Matrix.toLin' Yᵀ)) ∘ₗ
    (toMixedPi K κ).symm.toLinearMap

open scoped Classical in
/-- The self-adjoint endomorphism `Y Yᴴ` attached to a matrix over the mixed space. -/
def mixedPiEnd (Y : Matrix κ ι (mixedSpace K)) : mixedPi K κ →ₗ[ℝ] mixedPi K κ :=
  (toMixedPi K κ).toLinearMap ∘ₗ (LinearMap.restrictScalars ℝ (Matrix.toLin' ((Y * Yᴴ)ᵀ))) ∘ₗ
    (toMixedPi K κ).symm.toLinearMap

open scoped Classical in
/-- **The Gram form of `Y` is pairing against `Y Yᴴ`.** -/
theorem inner_mixedPiMap (Y : Matrix κ ι (mixedSpace K)) (x y : mixedPi K κ) :
    inner ℝ (mixedPiMap Y x) (mixedPiMap Y y) = inner ℝ (mixedPiEnd Y x) y := by
  set u := (toMixedPi K κ).symm x with hu
  set v := (toMixedPi K κ).symm y with hv
  have hx : x = toMixedPi K κ u := by rw [hu]; simp
  have hy : y = toMixedPi K κ v := by rw [hv]; simp
  rw [mixedPiMap, mixedPiEnd]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.coe_restrictScalars, Matrix.toLin'_apply, ← hu, ← hv]
  rw [inner_toMixedPi, hy, inner_toMixedPi, ← map_sum, ← map_sum, sum_star_mulVec]

open scoped Classical in
/-- **The determinant of the Gram endomorphism is the algebra norm of `det (Y Yᴴ)`.** -/
theorem det_mixedPiEnd (Y : Matrix κ ι (mixedSpace K)) :
    LinearMap.det (mixedPiEnd Y) = Algebra.norm ℝ (Y * Yᴴ).det := by
  rw [mixedPiEnd, LinearMap.det_conj, LinearMap.det_restrictScalars, LinearMap.det_toLin',
    Matrix.det_transpose]

end Matrices

section Archimedean

open exteriorPower

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

open scoped Classical in
/-- **The algebra norm on the mixed space.** -/
theorem norm_mixedSpace (z : mixedSpace K) :
    Algebra.norm ℝ z = (∏ w, z.1 w) * ∏ w, Complex.normSq (z.2 w) := by
  rw [Algebra.norm_prod, Algebra.norm_pi, Algebra.norm_pi]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    have h := Algebra.norm_algebraMap (R := ℝ) (S := ℝ) (z.1 w)
    rwa [Module.finrank_self, pow_one, Algebra.algebraMap_self_apply] at h
  · exact Finset.prod_congr rfl fun w _ ↦ Algebra.norm_complex_apply _

open scoped Classical in
/-- **Schmidt's Lemma 4, the local content.** The algebra norm of the Gram determinant of the
mixed embedding of a matrix over `K` is the archimedean local factor of the Arakelov height of its
Plücker point, with each infinite place weighted by its multiplicity. -/
theorem norm_det_gram (Y : Matrix (Fin m) ι K) :
    Algebra.norm ℝ ((Y.map (mixedEmbedding K)) * (Y.map (mixedEmbedding K))ᴴ).det
      = ∏ w : InfinitePlace K,
        (∑ s : Set.powersetCard ι m, w (plucker m Y.row s) ^ 2) ^ w.mult := by
  classical
  set p : Set.powersetCard ι m → K := plucker m Y.row with hp
  set z : mixedSpace K := ∑ s, (mixedEmbedding K (p s)) * star (mixedEmbedding K (p s)) with hz
  have hdet : ((Y.map (mixedEmbedding K)) * (Y.map (mixedEmbedding K))ᴴ).det = z := by
    rw [Matrix.det_mul_conjTranspose_self_eq_sum, hz]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [Matrix.plucker_row_map]
  have h1 : ∀ w : {w : InfinitePlace K // IsReal w},
      z.1 w = ∑ s : Set.powersetCard ι m, w.1 (p s) ^ 2 := by
    intro w
    rw [hz]
    simp only [Prod.fst_sum, Finset.sum_apply, Prod.fst_mul, Pi.mul_apply, star_fst]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hw : w.1 (p s) = ‖(mixedEmbedding K (p s)).1 ⟨w.1, w.2⟩‖ := by
      rw [← normAtPlace_apply_of_isReal w.2, normAtPlace_apply]
    rw [hw, Real.norm_eq_abs, sq_abs, sq]
  have h2 : ∀ w : {w : InfinitePlace K // IsComplex w},
      Complex.normSq (z.2 w) = (∑ s : Set.powersetCard ι m, w.1 (p s) ^ 2) ^ 2 := by
    intro w
    have hzw : z.2 w = ((∑ s : Set.powersetCard ι m, w.1 (p s) ^ 2 : ℝ) : ℂ) := by
      rw [hz]
      simp only [Prod.snd_sum, Finset.sum_apply, Prod.snd_mul, Pi.mul_apply, star_snd]
      push_cast
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hw : w.1 (p s) = ‖(mixedEmbedding K (p s)).2 ⟨w.1, w.2⟩‖ := by
        rw [← normAtPlace_apply_of_isComplex w.2, normAtPlace_apply]
      rw [hw, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    rw [hzw, Complex.normSq_ofReal, sq]
  rw [hdet, norm_mixedSpace, InfinitePlace.prod_eq_prod_mul_prod]
  congr 1
  · exact Finset.prod_congr rfl fun w _ ↦ by rw [h1 w, InfinitePlace.mult_isReal, pow_one]
  · exact Finset.prod_congr rfl fun w _ ↦ by rw [h2 w, InfinitePlace.mult_isComplex]

end Archimedean

end NumberField.mixedEmbedding

end

end

end Upstream28

-- Upstream file ArithmeticHeights/PseudoBasis.lean
section Upstream29
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# Pseudo-bases of finitely generated modules over a Dedekind domain

A finitely generated `A`-submodule `M` of `Kⁱ`, with `A` a Dedekind domain and `K` its field of
fractions, is a direct sum of fractional ideals:

```text
M  =  𝔞₁ y₁ ⊕ ⋯ ⊕ 𝔞_k y_k,
```

with `y₁, …, y_k` independent over `K` and `𝔞₁, …, 𝔞_k` nonzero fractional ideals. This is the
existence half of the Steinitz classification of finitely generated torsion-free modules over a
Dedekind domain, in the form a lattice computation needs: not an abstract isomorphism, but a
decomposition realized inside `Kⁱ`, so that the `y i` can be taken inside `M` and the Plücker
coordinates of the family are the ones the height of the span is computed from.

## Main results

* `Submodule.exists_pseudoBasis`: the decomposition, stated as a membership criterion —
  `x ∈ M ↔ ∃ c, (∀ i, c i ∈ 𝔞 i) ∧ x = ∑ i, c i • y i`.
* `Submodule.exists_pseudoBasis_mem`: the same with every `y i` in `M`, which is what makes the
  Plücker coordinates integral when `M ⊆ Aⁱ`.
* `Submodule.exists_smul_mem_of_mem_span`: every element of the `K`-span of `M` has a nonzero
  `A`-multiple in `M`.
* `FractionalIdeal.exists_dual_finset`: a nonzero fractional ideal has a finite dual basis
  `∑ aⱼ bⱼ = 1` with `aⱼ ∈ 𝔞`, `bⱼ ∈ 𝔞⁻¹`.

## Implementation notes

⚠ **No projectivity is invoked, and no splitting lemma.** The induction peels off one rank at a
time with a `K`-linear functional `f` that is nonzero on `M`; the image `f(M)` is a nonzero
fractional ideal `𝔞`, and a dual basis `∑ aⱼbⱼ = 1` for `𝔞` produces the splitting vector
`y := ∑ⱼ bⱼ • mⱼ` explicitly, where `f mⱼ = aⱼ` and `mⱼ ∈ M`. That `y` satisfies `f y = 1` and
`𝔞 • y ⊆ M` — the second because `a bⱼ ∈ 𝔞 𝔞⁻¹ = A` for `a ∈ 𝔞`. Invertibility of a nonzero
fractional ideal is therefore the only input, and `Module.Projective` never appears.

⚠ **The `y i` can be normalized into `M`.** Scaling `y i` by a nonzero `a ∈ 𝔞 i` and `𝔞 i` by
`a⁻¹` changes neither the module nor the `K`-span, and puts `y i = a • y i` inside `M`. This is
what makes the Plücker coordinates of the family integral, and hence readable by the finite places.

## References

E. Steinitz, "Rechteckige Systeme und Moduln in algebraischen Zahlkörpern", *Mathematische
Annalen* **71** (1911), 328–354, and **72** (1912), 297–345. See also H. Cohen, *Advanced Topics
in Computational Number Theory*, Springer (2000), §1.2, where the decomposition above is called a
pseudo-basis and is the data an algorithm carries in place of a basis.

This is Layer 4.3 of the `ArithmeticHeights` roadmap, infrastructure for the number-field case:
it replaces the `ℤ`-basis of the rational case, which exists because `ℤ` is principal.
-/

section

open FractionalIdeal Module
open scoped nonZeroDivisors

variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K]
  [IsFractionRing A K] {ι : Type*}

/-- **A nonzero fractional ideal has a finite dual basis.** -/
theorem FractionalIdeal.exists_dual_finset (I : FractionalIdeal A⁰ K) (hI : I ≠ 0) :
    ∃ (s : Finset K) (a b : K → K), (∀ x ∈ s, a x ∈ I) ∧ (∀ x ∈ s, b x ∈ I⁻¹) ∧
      ∑ x ∈ s, a x * b x = 1 := by
  classical
  have h1 : (1 : K) ∈ (I * I⁻¹ : FractionalIdeal A⁰ K) := by
    rw [mul_inv_cancel₀ hI]
    exact (FractionalIdeal.mem_one_iff _).2 ⟨1, by simp⟩
  rw [← FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.coeToSubmodule_mul,
    Submodule.mul_eq_span_mul_set, Submodule.mem_span_set] at h1
  obtain ⟨c, hc, hsum⟩ := h1
  have hmem : ∀ x ∈ c.support, ∃ p q : K, p ∈ I ∧ q ∈ I⁻¹ ∧ p * q = x := by
    intro x hx
    obtain ⟨p, hp, q, hq, hpq⟩ := Set.mem_mul.1 (hc hx)
    exact ⟨p, q, hp, hq, hpq⟩
  choose! p q hp hq hpq using hmem
  refine ⟨c.support, fun x ↦ c x • p x, q, fun x hx ↦ ?_, fun x hx ↦ hq x hx, ?_⟩
  · exact (I : Submodule A K).smul_mem _ (hp x hx)
  · rw [← hsum, Finsupp.sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [smul_mul_assoc, hpq x hx]

/-- Splitting off one rank: a `K`-linear functional nonzero on `M` produces a vector `y` with
`f y = 1` and `𝔞 • y ⊆ M`, where `𝔞 = f(M)`. -/
private theorem exists_split (M : Submodule A (ι → K)) (hM : M.FG)
    (f : (ι → K) →ₗ[K] K) (hf : ∃ m ∈ M, f m ≠ 0) :
    ∃ (y : ι → K) (𝔞 : FractionalIdeal A⁰ K), 𝔞 ≠ 0 ∧ f y = 1 ∧
      (∀ c ∈ 𝔞, c • y ∈ M) ∧ (∀ x ∈ M, f x ∈ 𝔞) := by
  classical
  set I₀ : Submodule A K := Submodule.map (f.restrictScalars A) M with hI₀
  have hI₀fg : I₀.FG := hM.map _
  set 𝔞 : FractionalIdeal A⁰ K := ⟨I₀, isFractional_of_fg hI₀fg⟩ with h𝔞
  have hmem𝔞 : ∀ z : K, z ∈ 𝔞 ↔ z ∈ I₀ := fun _ ↦ Iff.rfl
  have h𝔞ne : 𝔞 ≠ 0 := by
    obtain ⟨m, hm, hfm⟩ := hf
    intro h
    apply hfm
    have : f m ∈ 𝔞 := (hmem𝔞 _).2 ⟨m, hm, rfl⟩
    rw [h] at this
    simpa using this
  obtain ⟨s, a, b, ha, hb, hab⟩ := FractionalIdeal.exists_dual_finset 𝔞 h𝔞ne
  have hpre : ∀ x ∈ s, ∃ m ∈ M, f m = a x := fun x hx ↦ ha x hx
  choose! m hmM hfm using hpre
  refine ⟨∑ x ∈ s, b x • m x, 𝔞, h𝔞ne, ?_, ?_, fun x hx ↦ (hmem𝔞 _).2 ⟨x, hx, rfl⟩⟩
  · rw [map_sum]
    simp_rw [map_smul, smul_eq_mul]
    rw [← hab]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [hfm x hx, mul_comm]
  · intro c hc
    rw [Finset.smul_sum]
    refine Submodule.sum_mem _ fun x hx ↦ ?_
    have hone : c * b x ∈ (1 : FractionalIdeal A⁰ K) := by
      rw [← mul_inv_cancel₀ h𝔞ne]
      exact FractionalIdeal.mul_mem_mul hc (hb x hx)
    obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).1 hone
    rw [smul_smul, ← hr, algebraMap_smul]
    exact Submodule.smul_mem _ _ (hmM x hx)

omit [IsDedekindDomain A] in
/-- **Clearing denominators.** Every element of the `K`-span of `M` has a nonzero `A`-multiple
in `M`. -/
theorem Submodule.exists_smul_mem_of_mem_span (M : Submodule A (ι → K)) {v : ι → K}
    (hv : v ∈ Submodule.span K (M : Set (ι → K))) : ∃ d : A⁰, (d : A) • v ∈ M := by
  classical
  set S : Submodule K (ι → K) :=
    { carrier := {w | ∃ d : A⁰, (d : A) • w ∈ M}
      add_mem' := by
        rintro x y ⟨d, hd⟩ ⟨e, he⟩
        refine ⟨d * e, ?_⟩
        have : ((d * e : A⁰) : A) • (x + y)
            = (e : A) • ((d : A) • x) + (d : A) • ((e : A) • y) := by
          simp [smul_add, smul_smul, mul_comm]
        rw [this]
        exact M.add_mem (M.smul_mem _ hd) (M.smul_mem _ he)
      zero_mem' := ⟨1, by simp⟩
      smul_mem' := by
        rintro c x ⟨d, hd⟩
        obtain ⟨⟨r, q⟩, hrq⟩ := IsLocalization.surj (M := A⁰) (S := K) c
        refine ⟨q * d, ?_⟩
        have hc : c * (algebraMap A K (q : A)) = algebraMap A K r := hrq
        have : ((q * d : A⁰) : A) • (c • x) = r • ((d : A) • x) := by
          funext l
          rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply]
          simp only [Submonoid.coe_mul, smul_eq_mul, Algebra.smul_def, map_mul]
          rw [← hc]; ring
        rw [this]
        exact M.smul_mem _ hd } with hS
  have hMS : (M : Set (ι → K)) ⊆ (S : Set (ι → K)) := fun x hx ↦ ⟨1, by simpa using hx⟩
  exact (Submodule.span_le.2 hMS) hv

/-- **A finitely generated module over a Dedekind domain has a pseudo-basis.** -/
theorem Submodule.exists_pseudoBasis [Finite ι] : ∀ (k : ℕ) (M : Submodule A (ι → K)), M.FG →
    finrank K (Submodule.span K (M : Set (ι → K))) = k →
    ∃ (y : Fin k → (ι → K)) (𝔞 : Fin k → FractionalIdeal A⁰ K),
      LinearIndependent K y ∧ (∀ i, 𝔞 i ≠ 0) ∧
      (∀ x, x ∈ M ↔ ∃ c : Fin k → K, (∀ i, c i ∈ 𝔞 i) ∧ x = ∑ i, c i • y i) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  intro k
  induction k with
  | zero =>
    intro M hM hk
    have hbot : Submodule.span K (M : Set (ι → K)) = ⊥ := Submodule.finrank_eq_zero.1 hk
    refine ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, linearIndependent_empty_type,
      fun i ↦ i.elim0, fun x ↦ ?_⟩
    constructor
    · intro hx
      refine ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
      have hx' : x ∈ Submodule.span K (M : Set (ι → K)) := Submodule.subset_span hx
      rw [hbot, Submodule.mem_bot] at hx'
      simp [hx']
    · rintro ⟨c, -, rfl⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact M.zero_mem
  | succ k ih =>
    intro M hM hk
    -- a nonzero element of M
    have hne : ∃ m ∈ M, m ≠ 0 := by
      by_contra h
      push Not at h
      have : Submodule.span K (M : Set (ι → K)) = ⊥ := Submodule.span_eq_bot.2 (fun x hx ↦ h x hx)
      rw [this] at hk
      simp at hk
    obtain ⟨m, hmM, hm0⟩ := hne
    obtain ⟨l, hl⟩ : ∃ l, m l ≠ 0 := by
      by_contra h
      push Not at h
      exact hm0 (funext h)
    set f : (ι → K) →ₗ[K] K := LinearMap.proj l with hf
    obtain ⟨y₀, 𝔞₀, h𝔞₀, hfy₀, hsmul, hfM⟩ := exists_split M hM f ⟨m, hmM, hl⟩
    set M' : Submodule A (ι → K) := M ⊓ (LinearMap.ker f).restrictScalars A with hM'
    have hM'le : M' ≤ M := inf_le_left
    have hM'fg : M'.FG := by
      have hN : IsNoetherian A ↥M := isNoetherian_of_fg_of_noetherian M hM
      have h1 : (M'.comap M.subtype).FG := IsNoetherian.noetherian _
      have h2 : M' = Submodule.map M.subtype (M'.comap M.subtype) :=
        (Submodule.map_comap_eq_self (by simpa using hM'le)).symm
      rw [h2]
      exact h1.map _
    have hspanM' : Submodule.span K (M' : Set (ι → K))
        = Submodule.span K (M : Set (ι → K)) ⊓ LinearMap.ker f := by
      refine le_antisymm (Submodule.span_le.2 ?_) ?_
      · rintro x ⟨hxM, hxk⟩
        exact ⟨Submodule.subset_span hxM, hxk⟩
      · rintro v ⟨hv1, hv2⟩
        obtain ⟨d, hd⟩ := M.exists_smul_mem_of_mem_span hv1
        have hdK : (algebraMap A K (d : A)) ≠ 0 :=
          IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
        have hfv : f v = 0 := hv2
        have hdM' : ((d : A) • v) ∈ M' := by
          refine Submodule.mem_inf.2 ⟨hd, ?_⟩
          rw [Submodule.restrictScalars_mem, LinearMap.mem_ker,
            ← algebraMap_smul (R := A) K (d : A) v, map_smul, hfv, smul_zero]
        have hvv : v = (algebraMap A K (d : A))⁻¹ • ((d : A) • v) := by
          rw [← algebraMap_smul (R := A) K (d : A) v, inv_smul_smul₀ hdK]
        rw [hvv]
        exact Submodule.smul_mem _ _ (Submodule.subset_span hdM')
    have hrank' : finrank K (Submodule.span K (M' : Set (ι → K))) = k := by
      set W := Submodule.span K (M : Set (ι → K)) with hW
      set g : W →ₗ[K] K := f.domRestrict W with hg
      have hsurj : LinearMap.range g = ⊤ := by
        refine LinearMap.range_eq_top.2 ?_
        intro z
        refine ⟨(z / f m) • ⟨m, Submodule.subset_span hmM⟩, ?_⟩
        simp only [hg, LinearMap.domRestrict_apply, map_smul]
        have hfm : f m ≠ 0 := hl
        rw [smul_eq_mul, div_mul_cancel₀ _ hfm]
      have h1 := LinearMap.finrank_range_add_finrank_ker g
      rw [hsurj, finrank_top, Module.finrank_self] at h1
      have h2 : finrank K ↥(LinearMap.ker g) = k := by omega
      have hkerg : LinearMap.ker g = Submodule.comap W.subtype (LinearMap.ker f) := rfl
      have h3 : Submodule.map W.subtype (LinearMap.ker g) = W ⊓ LinearMap.ker f := by
        rw [hkerg]; exact Submodule.map_comap_subtype W (LinearMap.ker f)
      have h4 : finrank K ↥(Submodule.map W.subtype (LinearMap.ker g))
          = finrank K ↥(LinearMap.ker g) :=
        (Submodule.equivMapOfInjective W.subtype W.injective_subtype
          (LinearMap.ker g)).finrank_eq.symm
      rw [hspanM', ← h3, h4, h2]
    obtain ⟨y', 𝔞', hli', h𝔞', hchar'⟩ := ih M' hM'fg hrank'
    have hy'ker : ∀ i, f (y' i) = 0 := by
      intro i
      obtain ⟨a, ha, ha0⟩ : ∃ a ∈ 𝔞' i, a ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h𝔞' i (FractionalIdeal.eq_zero_iff.2 hcon)
      have hmem : a • y' i ∈ M' := by
        refine (hchar' _).2 ⟨Pi.single i a, fun j ↦ ?_, ?_⟩
        · rcases eq_or_ne j i with rfl | hj
          · simpa using ha
          · simp [hj, (𝔞' j).zero_mem]
        · rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [hj]
          · simp
      have : f (a • y' i) = 0 := hmem.2
      rw [map_smul, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left ha0
    have hy₀notin : y₀ ∉ Submodule.span K (Set.range y') := by
      intro hcon
      have hle : Submodule.span K (Set.range y') ≤ LinearMap.ker f :=
        Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hy'ker i)
      have : f y₀ = 0 := hle hcon
      rw [hfy₀] at this
      exact one_ne_zero this
    refine ⟨Fin.cons y₀ y', Fin.cons 𝔞₀ 𝔞', linearIndependent_finCons.2 ⟨hli', hy₀notin⟩,
      fun i ↦ Fin.cases h𝔞₀ h𝔞' i, fun x ↦ ?_⟩
    constructor
    · intro hx
      have hc₀ : f x ∈ 𝔞₀ := hfM x hx
      have hrest : x - (f x) • y₀ ∈ M' := by
        refine Submodule.mem_inf.2 ⟨M.sub_mem hx (hsmul _ hc₀), ?_⟩
        rw [Submodule.restrictScalars_mem, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul,
          hfy₀, mul_one, sub_self]
      obtain ⟨c', hc', heq⟩ := (hchar' _).1 hrest
      refine ⟨Fin.cons (f x) c', fun i ↦ Fin.cases hc₀ hc' i, ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← heq]
      abel
    · rintro ⟨c, hc, rfl⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      refine M.add_mem (hsmul _ (by simpa using hc 0)) (hM'le ((hchar' _).2 ⟨fun i ↦ c i.succ,
        fun i ↦ by simpa using hc i.succ, rfl⟩))

omit [IsDedekindDomain A] in
/-- Membership in a fractional ideal scaled by a nonzero element. -/
private theorem mem_spanSingleton_mul' {b : K} (hb : b ≠ 0) (I : FractionalIdeal A⁰ K) (z : K) :
    z ∈ FractionalIdeal.spanSingleton A⁰ b * I ↔ b⁻¹ * z ∈ I := by
  constructor
  · intro h
    have h2 : b⁻¹ * z ∈ FractionalIdeal.spanSingleton A⁰ b⁻¹ *
        (FractionalIdeal.spanSingleton A⁰ b * I) :=
      FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) h
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hb,
      map_one, one_mul] at h2
  · intro h
    have h2 := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self A⁰ b) h
    rwa [mul_inv_cancel_left₀ hb] at h2

omit [IsDedekindDomain A] [IsFractionRing A K] in
/-- A nonzero fractional ideal has a nonzero element. -/
private theorem exists_ne_zero_mem' {I : FractionalIdeal A⁰ K} (hI : I ≠ 0) : ∃ a ∈ I, a ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact hI (FractionalIdeal.eq_zero_iff.2 hcon)

/-- **A pseudo-basis with all its vectors inside the module.** -/
theorem Submodule.exists_pseudoBasis_mem [Finite ι] (k : ℕ) (M : Submodule A (ι → K)) (hM : M.FG)
    (hk : finrank K (Submodule.span K (M : Set (ι → K))) = k) :
    ∃ (y : Fin k → (ι → K)) (𝔞 : Fin k → FractionalIdeal A⁰ K),
      LinearIndependent K y ∧ (∀ i, 𝔞 i ≠ 0) ∧ (∀ i, y i ∈ M) ∧
      (∀ x, x ∈ M ↔ ∃ c : Fin k → K, (∀ i, c i ∈ 𝔞 i) ∧ x = ∑ i, c i • y i) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨y, 𝔞, hli, h𝔞, hchar⟩ := Submodule.exists_pseudoBasis k M hM hk
  choose a ha ha0 using fun i ↦ exists_ne_zero_mem' (h𝔞 i)
  have hmem𝔞' : ∀ (i : Fin k) (z : K),
      z ∈ FractionalIdeal.spanSingleton A⁰ (a i)⁻¹ * 𝔞 i ↔ a i * z ∈ 𝔞 i := fun i z ↦ by
    rw [mem_spanSingleton_mul' (inv_ne_zero (ha0 i)), inv_inv]
  refine ⟨fun i ↦ a i • y i, fun i ↦ FractionalIdeal.spanSingleton A⁰ (a i)⁻¹ * 𝔞 i,
    ?_, ?_, ?_, ?_⟩
  · exact hli.units_smul (fun i ↦ Units.mk0 (a i) (ha0 i))
  · intro i
    exact mul_ne_zero
      ((FractionalIdeal.spanSingleton_ne_zero_iff).2 (inv_ne_zero (ha0 i))) (h𝔞 i)
  · intro i
    refine (hchar _).2 ⟨Pi.single i (a i), fun j ↦ ?_, ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · simpa using ha j
      · simp [hj, (𝔞 j).zero_mem]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
  · intro x
    rw [hchar x]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun i ↦ (a i)⁻¹ * c i, fun i ↦ ?_, ?_⟩
      · rw [hmem𝔞' i, mul_inv_cancel_left₀ (ha0 i)]
        exact hc i
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [smul_smul]
        congr 1
        rw [mul_comm ((a i)⁻¹) (c i), mul_assoc, inv_mul_cancel₀ (ha0 i), mul_one]
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun i ↦ a i * c i, fun i ↦ (hmem𝔞' i _).1 (hc i), ?_⟩
      exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_smul, mul_comm]

end

end Upstream29

-- Upstream file ArithmeticHeights/FinitePlaceIdeal.lean
section Upstream30
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# The finite part of a height is the inverse norm of an ideal

For a tuple `x` of algebraic integers of a number field `K`, not all zero,

```text
∏ᶠ_{v ∤ ∞} ⨆ i, v (x i)  =  (N 𝔞)⁻¹,   𝔞 = the ideal generated by the x i.
```

This is the tuple form of Mathlib's `NumberField.FinitePlace.prod_eq_inv_abs_norm_int`, which is
the case of a single generator, and it is what turns the finite local factor of a height into an
ideal-theoretic invariant. In the covolume identity of Layer 4.3 it is the whole finite half: the
covolume of the lattice of integral points of a subspace acquires the index of a free sublattice,
and that index is the norm of the ideal generated by the Plücker coordinates.

## Main results

* `NumberField.FinitePlace.finprod_iSup_eq_inv_absNorm`: the display above.
* `NumberField.FinitePlace.apply_le_one`: an algebraic integer has all finite absolute values at
  most `1`. Mathlib has this as `FinitePlace.norm_le_one`, stated for the embedding into the
  completion rather than for the place.

## Implementation notes

Over `ℚ` the same statement is `Rat.iSup_finitePlace_apply_eq_one_of_gcd_eq_one`: a coprime tuple
has *every* finite factor equal to `1`, because `ℤ` is a principal ideal domain and the ideal
generated by a coprime tuple is the unit ideal. Over a number field the ideal need not be
principal, and the content of the proof is exactly that the local factor at `v` reads the
`𝔭`-multiplicity of the ideal rather than of any one generator: with `i₀` an index at which the
supremum is attained, `𝔭`-multiplicity of the ideal equals that of `span {x i₀}`, because the
tuple's entries all lie in `𝔭 ^ e` precisely when their absolute values are at most `v (x i₀)`.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
§1.4 and §1.5, where the finite local factors of a height are described by the fractional ideal
generated by the coordinates.

This is Layer 4.3 of the `ArithmeticHeights` roadmap, the finite half of the number-field case.
-/

section

open Ideal IsDedekindDomain

namespace NumberField.FinitePlace

variable {K : Type*} [Field K] [NumberField K] {σ : Type*} [Finite σ]

private theorem one_lt_absNorm_real (v : FinitePlace K) :
    (1 : ℝ) < (absNorm v.maximalIdeal.asIdeal : ℝ) := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.maximalIdeal

private theorem apply_eq_inv_pow (v : FinitePlace K) {x : 𝓞 K} (hx : x ≠ 0) :
    v (x : K) = (((absNorm v.maximalIdeal.asIdeal : ℝ))
      ^ (multiplicity v.maximalIdeal.asIdeal (span {x})))⁻¹ :=
  eq_inv_of_mul_eq_one_left (FinitePlace.apply_mul_absNorm_pow_eq_one v hx)

/-- **An algebraic integer has finite absolute values at most `1`.** -/
theorem apply_le_one (v : FinitePlace K) (z : 𝓞 K) : v ((z : K)) ≤ 1 := by
  rcases eq_or_ne z 0 with h | h
  · simp [h]
  · rw [apply_eq_inv_pow v h,
      inv_le_one₀ (pow_pos (lt_trans zero_lt_one (one_lt_absNorm_real v)) _)]
    exact one_le_pow₀ (one_lt_absNorm_real v).le

omit [Finite σ] in
private theorem mem_pow_of_le (v : FinitePlace K) {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : v ((x : K)) ≤ v ((y : K))) :
    x ∈ v.maximalIdeal.asIdeal ^ (multiplicity v.maximalIdeal.asIdeal (span {y})) := by
  set 𝔭 := v.maximalIdeal.asIdeal
  set n := multiplicity 𝔭 (span {y})
  set m := multiplicity 𝔭 (span {x})
  have hN := one_lt_absNorm_real v
  rw [apply_eq_inv_pow v hx, apply_eq_inv_pow v hy] at h
  have hnm : n ≤ m := by
    have h2 : ((absNorm 𝔭 : ℝ)) ^ n ≤ ((absNorm 𝔭 : ℝ)) ^ m := by
      have hp : (0 : ℝ) < ((absNorm 𝔭 : ℝ)) ^ n := by positivity
      have hq : (0 : ℝ) < ((absNorm 𝔭 : ℝ)) ^ m := by positivity
      rwa [inv_le_inv₀ hq hp] at h
    exact (pow_le_pow_iff_right₀ hN).1 h2
  have hdvd : 𝔭 ^ n ∣ span {x} := dvd_trans (pow_dvd_pow _ hnm) (pow_multiplicity_dvd _ _)
  exact (Ideal.span_singleton_le_iff_mem _).1 (Ideal.dvd_iff_le.1 hdvd)

omit [Finite σ] in
/-- At a finite place, the multiplicity of `𝔭` in the ideal generated by a tuple is its
multiplicity in the entry at which the supremum of the local absolute values is attained. -/
private theorem multiplicity_span_range (v : FinitePlace K) {x : σ → 𝓞 K} {i₀ : σ}
    (hi₀ : x i₀ ≠ 0) (hmax : ∀ i, v ((x i : K)) ≤ v ((x i₀ : K))) :
    multiplicity v.maximalIdeal.asIdeal (span (Set.range x))
      = multiplicity v.maximalIdeal.asIdeal (span {x i₀}) := by
  set 𝔭 := v.maximalIdeal.asIdeal with h𝔭
  have hprime : Prime 𝔭 := v.maximalIdeal.prime
  have hI0 : span (Set.range x) ≠ (⊥ : Ideal (𝓞 K)) := fun h ↦
    hi₀ (by simpa using (Ideal.span_eq_bot.1 h) (x i₀) ⟨i₀, rfl⟩)
  have hs0 : span {x i₀} ≠ (⊥ : Ideal (𝓞 K)) := by
    simpa using mt Ideal.span_singleton_eq_bot.mp hi₀
  have hfI : FiniteMultiplicity 𝔭 (span (Set.range x)) :=
    FiniteMultiplicity.of_prime_left hprime hI0
  have hf0 : FiniteMultiplicity 𝔭 (span {x i₀}) := FiniteMultiplicity.of_prime_left hprime hs0
  refine le_antisymm (hf0.pow_dvd_iff_le_multiplicity.1 ?_) (hfI.pow_dvd_iff_le_multiplicity.1 ?_)
  · exact dvd_trans (pow_multiplicity_dvd _ _) (Ideal.dvd_iff_le.2
      (Ideal.span_le.2 (Set.singleton_subset_iff.2 (Ideal.subset_span ⟨i₀, rfl⟩))))
  · refine Ideal.dvd_iff_le.2 (Ideal.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    rcases eq_or_ne (x i) 0 with h | h
    · simp [h]
    · exact mem_pow_of_le v h hi₀ (hmax i)

private theorem iSup_mul_absNorm_pow_eq_one (v : FinitePlace K) {x : σ → 𝓞 K}
    (hx : ∃ i, x i ≠ 0) :
    (⨆ i, v ((x i : K))) * ((absNorm v.maximalIdeal.asIdeal : ℝ)
      ^ (multiplicity v.maximalIdeal.asIdeal (span (Set.range x)))) = 1 := by
  have : Nonempty σ := ⟨hx.choose⟩
  obtain ⟨i₀, hmax⟩ := Finite.exists_max (fun i ↦ v ((x i : K)))
  have hi₀ : x i₀ ≠ 0 := by
    obtain ⟨j, hj⟩ := hx
    intro h
    have hle : v ((x j : K)) ≤ v ((x i₀ : K)) := hmax j
    rw [h] at hle
    have hpos : 0 < v ((x j : K)) := FinitePlace.pos_iff.2 (by simpa using hj)
    simp only [map_zero] at hle
    linarith
  have hsup : (⨆ i, v ((x i : K))) = v ((x i₀ : K)) :=
    le_antisymm (ciSup_le hmax)
      (le_ciSup (f := fun i ↦ v ((x i : K))) (Finite.bddAbove_range _) i₀)
  rw [hsup, multiplicity_span_range v hi₀ hmax]
  exact FinitePlace.apply_mul_absNorm_pow_eq_one v hi₀

/-- **The finite part of a height is the inverse norm of the ideal generated by the tuple.** For a
tuple of algebraic integers, not all zero, the product over the finite places of the supremum of
the local absolute values is `(N 𝔞)⁻¹`, with `𝔞` the ideal they generate. -/
theorem finprod_iSup_eq_inv_absNorm {x : σ → 𝓞 K} (hx : ∃ i, x i ≠ 0) :
    ∏ᶠ v : FinitePlace K, (⨆ i, v ((x i : K))) = ((absNorm (span (Set.range x)) : ℝ))⁻¹ := by
  have : Nonempty σ := ⟨hx.choose⟩
  obtain ⟨i₁, hi₁⟩ := hx
  have hI : span (Set.range x) ≠ (⊥ : Ideal (𝓞 K)) := fun h ↦
    hi₁ (by simpa using (Ideal.span_eq_bot.1 h) (x i₁) ⟨i₁, rfl⟩)
  have h1 : (Function.mulSupport fun v : FinitePlace K ↦ ⨆ i, v ((x i : K))).Finite := by
    refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport_int hi₁) ?_
    intro v hv
    simp only [Function.mem_mulSupport] at hv ⊢
    intro hcon
    exact hv (le_antisymm (ciSup_le fun i ↦ apply_le_one v (x i))
      (hcon ▸ le_ciSup (f := fun i ↦ v ((x i : K))) (Finite.bddAbove_range _) i₁))
  have h2 : (Function.mulSupport fun v : FinitePlace K ↦
      ((absNorm v.maximalIdeal.asIdeal : ℝ) ^
        multiplicity v.maximalIdeal.asIdeal (span (Set.range x)))).Finite :=
    FinitePlace.hasFiniteMulSupport_fun_pow_multiplicity (span (Set.range x)) (fun J ↦ ((absNorm J : ℝ)))
  refine eq_inv_of_mul_eq_one_left ?_
  have habs : ((absNorm (span (Set.range x)) : ℕ) : ℝ) = ∏ᶠ v : FinitePlace K,
      ((absNorm v.maximalIdeal.asIdeal : ℝ) ^
        multiplicity v.maximalIdeal.asIdeal (span (Set.range x))) := by
    have key := ((Nat.castRingHom ℝ).toMonoidHom.comp
        absNorm.toMonoidHom).map_finprod_of_preimage_one (by simp)
      (fun v : FinitePlace K ↦
        v.maximalIdeal.asIdeal ^ multiplicity v.maximalIdeal.asIdeal (span (Set.range x)))
    rw [FinitePlace.finprod_finitePlace_pow_multiplicity hI] at key
    simpa using key
  rw [habs, ← finprod_mul_distrib h1 h2]
  exact finprod_eq_one_of_forall_eq_one fun v ↦ iSup_mul_absNorm_pow_eq_one v ⟨i₁, hi₁⟩

end NumberField.FinitePlace

end

end Upstream30

-- Upstream file ArithmeticHeights/GramCovolume.lean
section Upstream31
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# The covolume of a lattice as a Gram determinant

For a `ℤ`-lattice `L` in a finite-dimensional real inner product space, the covolume of `L` — the
volume of a fundamental domain for the canonical measure, the one giving the parallelepiped of an
orthonormal basis volume `1` — is the square root of the Gram determinant `det ⟪b i, b j⟫` of any
`ℤ`-basis `b` of `L`.

This is the form in which a covolume is computed in the geometry of numbers whenever the lattice
is presented by generators rather than by a fundamental domain, and it is the step that turns the
covolume of a lattice of rational points into a sum of squares of maximal minors: composed with the
Cauchy–Binet identity it says that the squared covolume of the lattice spanned by the rows of a
matrix is the sum of the squares of its maximal minors.

Mathlib has `ZLattice.covolume_eq_det`, the corresponding statement in `ι → ℝ` with the Lebesgue
measure, where the answer is the determinant of the basis matrix; in an inner product space there
is no ambient basis to take a determinant against, and the Gram matrix is what replaces it.

## Main results

* `ZLattice.covolume_eq_abs_det_orthonormalBasis`: the covolume is the absolute determinant of the
  coordinate matrix of a `ℤ`-basis in any orthonormal basis of the ambient space.
* `ZLattice.covolume_sq_eq_det_gram`: the squared covolume is the Gram determinant of any
  `ℤ`-basis.
* `ZLattice.covolume_eq_sqrt_det_gram`: the covolume is the square root of that determinant.

## Implementation notes

Mathlib's naming convention in `Mathlib/Algebra/Module/ZLattice/Covolume.lean` is that a result
about `ι → ℝ` carries the plain name and its `InnerProductSpace` counterpart carries a prime. The
three results here are not primed counterparts of anything: `covolume_eq_det` has no Gram matrix
in it, and the Gram determinant is not available in `ι → ℝ` without choosing an inner product.

The index type of the `ℤ`-basis is arbitrary; the orthonormal basis of the ambient space is
obtained from `stdOrthonormalBasis` by reindexing along the equivalence that
`ZLattice.rank`— through `Basis.ofZLatticeBasis` — provides, so no hypothesis relating the index
type to `Module.finrank` is needed.

## References

J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Springer (1959), Chapter III, §5,
where the covolume of a lattice given by a basis matrix `A` is `|det A|`, and the Gram form
`√(det (A Aᵀ))` is the one used when the lattice sits in a subspace of larger dimension.

This is Layer 4.3 of the `ArithmeticHeights` roadmap, the infrastructure half: the covolume
identity of that milestone is proved by computing both sides of it against a Gram determinant.
-/

section

noncomputable section

namespace ZLattice

open Module MeasureTheory Matrix Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The covolume against an orthonormal basis.** The parallelepiped of an orthonormal basis has
volume `1`, so the covolume of a lattice is the absolute determinant of the coordinates of any of
its `ℤ`-bases in any orthonormal basis of the ambient space. -/
theorem covolume_eq_abs_det_orthonormalBasis (b : Basis κ ℤ L) (o : OrthonormalBasis κ ℝ E) :
    covolume L = |(o.toBasis.toMatrix ((↑) ∘ b)).det| := by
  have hfd : (volume : Measure E).real (ZSpan.fundamentalDomain o.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis volume)]
    simp [measureReal_def, o.volume_parallelepiped]
  rw [covolume_eq_det_mul_measureReal L volume b o.toBasis, hfd, mul_one, Basis.det_apply]

/-- **The squared covolume is the Gram determinant of any `ℤ`-basis.** -/
theorem covolume_sq_eq_det_gram (b : Basis κ ℤ L) :
    covolume L ^ 2 = (Matrix.of fun i j ↦ inner ℝ (b i : E) (b j : E)).det := by
  have hcard : Fintype.card κ = finrank ℝ E :=
    (finrank_eq_card_basis (b.ofZLatticeBasis ℝ L)).symm
  let o : OrthonormalBasis κ ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (Fintype.equivFinOfCardEq hcard).symm
  have hG : (Matrix.of fun i j ↦ inner ℝ (b i : E) (b j : E))
      = (o.toBasis.toMatrix ((↑) ∘ b))ᵀ * o.toBasis.toMatrix ((↑) ∘ b) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Basis.toMatrix_apply, Function.comp_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, Matrix.of_apply]
    rw [← o.sum_inner_mul_inner (b i : E) (b j : E)]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [real_inner_comm]
  rw [hG, covolume_eq_abs_det_orthonormalBasis L b o, Matrix.det_mul, Matrix.det_transpose, ← sq,
    sq_abs]

/-- **The covolume is the square root of the Gram determinant of any `ℤ`-basis.** -/
theorem covolume_eq_sqrt_det_gram (b : Basis κ ℤ L) :
    covolume L = √((Matrix.of fun i j ↦ inner ℝ (b i : E) (b j : E)).det) := by
  rw [← covolume_sq_eq_det_gram L b, Real.sqrt_sq (covolume_pos L volume).le]

section Comp

omit [MeasurableSpace E] [BorelSpace E]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- **A linear map multiplies a Gram determinant by the determinant of its Gram operator.** If
`A` satisfies `⟪f x, f y⟫ = ⟪A x, y⟫` — that is, `A = f* f` — then the Gram matrix of the image of
a basis is `Mᵀ G`, with `G` the Gram matrix of the basis and `M` the matrix of `A`. This is the
linear-algebra form of the statement that a linear map scales volume by `√(det (f* f))`, which is
the factor by which it scales a covolume. -/
theorem det_gram_of_inner (f : E →ₗ[ℝ] F) (A : E →ₗ[ℝ] E) (b : Basis κ ℝ E)
    (h : ∀ x y, inner ℝ (f x) (f y) = inner ℝ (A x) y) :
    (Matrix.of fun i j ↦ inner ℝ (f (b i)) (f (b j))).det
      = A.det * (Matrix.of fun i j ↦ inner ℝ (b i) (b j)).det := by
  classical
  set M := LinearMap.toMatrix b b A with hM
  have key : (Matrix.of fun i j ↦ inner ℝ (f (b i)) (f (b j)))
      = Mᵀ * (Matrix.of fun i j ↦ inner ℝ (b i) (b j)) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, Matrix.transpose_apply]
    rw [h (b i) (b j), ← b.sum_repr (A (b i)), sum_inner]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [real_inner_smul_left, hM, LinearMap.toMatrix_apply]
  rw [key, Matrix.det_mul, Matrix.det_transpose, hM, LinearMap.det_toMatrix]

/-- The adjoint form of `ZLattice.det_gram_of_inner`. -/
theorem det_gram_comp (f : E →ₗ[ℝ] F) (b : Basis κ ℝ E) :
    (Matrix.of fun i j ↦ inner ℝ (f (b i)) (f (b j))).det
      = (LinearMap.adjoint f ∘ₗ f).det * (Matrix.of fun i j ↦ inner ℝ (b i) (b j)).det :=
  det_gram_of_inner f _ b fun x y ↦ by simp [LinearMap.adjoint_inner_left]

variable [MeasurableSpace F] [BorelSpace F]

omit [FiniteDimensional ℝ E] in
/-- **The covolume of the image of a lattice under a linear map.** If a `ℤ`-basis of a lattice
sitting in a subspace `W` of `F` is the image under `f` of an `ℝ`-basis `b`, then its squared
covolume is `det A` times the Gram determinant of `b`, for any `A` with `⟪f x, f y⟫ = ⟪A x, y⟫`.
This is the form in which the archimedean half of a covolume identity is computed: the lattice is
transported from a space where its covolume is known, and the transport factor is an operator
determinant. -/
theorem covolume_sq_eq_det_gram_comp {W : Submodule ℝ F} (L : Submodule ℤ ↥W)
    [DiscreteTopology L] [IsZLattice ℝ L] (c : Basis κ ℤ L) (f : E →ₗ[ℝ] F) (A : E →ₗ[ℝ] E)
    (b : Basis κ ℝ E) (h : ∀ x y, inner ℝ (f x) (f y) = inner ℝ (A x) y)
    (hc : ∀ i, ((c i : ↥W) : F) = f (b i)) :
    covolume L ^ 2 = A.det * (Matrix.of fun i j ↦ inner ℝ (b i) (b j)).det := by
  rw [covolume_sq_eq_det_gram L c, ← det_gram_of_inner f A b h]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  simp only [Matrix.of_apply]
  rw [← hc i, ← hc j]
  exact rfl

end Comp

end ZLattice

end

end

end Upstream31

-- Upstream file ArithmeticHeights/NumberFieldLattice.lean
section Upstream32
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/








/-!
# The lattice of integral points of a subspace of a number field

For a subspace `V ⊆ Kⁱ` of dimension `k` over a number field `K`, the integral points
`V ∩ (𝓞 K)ⁱ` form a lattice of rank `[K : ℚ] · k` in the real span of `V` inside the euclidean
mixed space of `ι`-tuples, and its covolume is

```text
covol (V ∩ (𝓞 K)ⁱ)  =  (2^{−r₂} |discr K|^{1/2}) ^ k · H_Ar(V)
                    =  2^{−r₂ k} · |discr K|^{k/2} · H_Ar(V),
```

with `H_Ar` the Arakelov subspace height of Layer 3.2 relative to `K` — so the *absolute* height
enters with the exponent `[K : ℚ]`. This is **W. M. Schmidt 1967, §3, Theorem 1**, and it is the
computation that converts the lattice statement of Minkowski's second theorem into a height
statement. Over `ℚ` every constant is `1` and the identity is
`Submodule.covolume_intLattice` of `ArithmeticHeights/RationalLattice.lean`.

## Main definitions

* `NumberField.integralTuples`: the tuples of algebraic integers, inside `Kⁱ`.
* `Submodule.integerPoints`: the integral points `V ∩ (𝓞 K)ⁱ` of a subspace, an `𝓞 K`-submodule.
* `NumberField.mixedPiEmb`: the embedding of `Kⁱ` into the euclidean mixed space of tuples.
* `Submodule.mixedSpan`: the real span of `V` there.
* `Submodule.mixedLattice`: the integral points read inside that span — the object whose covolume
  the milestone computes.

## Main results

* `Submodule.covolume_mixedLattice`: the covolume identity displayed above.
* `Submodule.prod_mul_plucker_eq_one`: **primitivity** — for a pseudo-basis `(𝔞ᵢ, yᵢ)` of the
  integral points, `(∏ᵢ 𝔞ᵢ) · (p) = 𝓞 K`, with `(p)` the ideal generated by the Plücker
  coordinates of `y`. This is the finite half, and the only place saturation is used.
* `Submodule.exists_pseudoBasis_integerPoints`: the integral points have a pseudo-basis whose
  vectors are themselves integral points, so that the Plücker coordinates are integral.
* `NumberField.exists_idealBasis`: a nonzero fractional ideal is a lattice of covolume
  `N(𝔞) · 2^{−r₂} |discr K|^{1/2}` in the euclidean mixed space, with a `ℤ`-basis indexed by
  `Fin [K : ℚ]`.
* `NumberField.det_gram_pi`: the Gram determinant of a basis of `(K ⊗ ℝ)^k` assembled from bases of
  the factors is the product of theirs — the euclidean space of `k`-tuples is an orthogonal sum.
* `Submodule.finrank_mixedSpan`: the real span has dimension `[K : ℚ] · dim V`, and the
  `DiscreteTopology` and `IsZLattice` instances that make the covolume meaningful.

## Implementation notes

⚠ **Schmidt's Lemmas 5 and 6 — the local counting behind `[σ(Λ) : Λ₀] = N(𝔞)` — are not needed.**
They exist in his proof to compare the possibly non-free module `Λ = V ∩ (𝓞 K)ⁱ` with the free
`Λ₀ = ⊕ 𝓞 K yᵢ` generated by a `K`-basis inside it. A **pseudo-basis** `Λ = ⊕ 𝔞ᵢ yᵢ` removes the
comparison: the covolume of `⊕ 𝔞ᵢ` is `∏ᵢ N(𝔞ᵢ)` times that of `(𝓞 K)^k` by an orthogonal
block-diagonal Gram determinant, and what remains of the finite half is the single statement
`(∏ᵢ 𝔞ᵢ) · (p) = 𝓞 K`. No index of lattices is ever computed.

⚠ **Primitivity needs no localization and no uniformizer.** Suppose the Plücker ideal `𝔠` were
contained in a maximal `𝔮`. Choose `aᵢ ∈ 𝔞ᵢ ∖ 𝔮𝔞ᵢ`; then all the maximal minors of the integral
family `aᵢ yᵢ` lie in `𝔮`, so their reductions are dependent over the residue field —
`exteriorPower.plucker_eq_zero_iff` of Layer 3.1 read over `𝓞 K ⧸ 𝔮` — and some combination
`u = ∑ cᵢ aᵢ yᵢ` has all coordinates in `𝔮`. Multiplying `u` by any `t ∈ 𝔮⁻¹` therefore lands in
`(𝓞 K)ⁱ`, hence in `V ∩ (𝓞 K)ⁱ` by **saturation**; reading off coefficients gives
`𝔮⁻¹ cᵢaᵢ ⊆ 𝔞ᵢ`, so `cᵢaᵢ ∈ 𝔮𝔞ᵢ` and `cᵢ ∈ 𝔮` for every `i` — a contradiction. The only
arithmetic used is `𝔮 𝔮⁻¹ = 𝓞 K`. Over `ℚ` this argument degenerates to the division by a prime
`q` of `Submodule.gcd_plucker_eq_one`.

⚠ **The integrality of the Plücker point is a normalization of the pseudo-basis, not a lemma.**
Scaling `yᵢ` by a nonzero `a ∈ 𝔞ᵢ` and `𝔞ᵢ` by `a⁻¹` changes neither the module nor the span and
puts every `yᵢ` inside `V ∩ (𝓞 K)ⁱ`; the minors are then algebraic integers, which is what lets
the finite places read them through `NumberField.FinitePlace.finprod_iSup_eq_inv_absNorm`.

⚠ **Instances are declared, not searched.** `MeasureSpace`, `BorelSpace`, `FiniteDimensional` and
`IsAddHaarMeasure` for the real span are given once each; the nested `WithLp` structure of the
mixed space otherwise makes every use site re-derive them and exceed the heartbeat budget.

## References

W. M. Schmidt, "On heights of algebraic subspaces and diophantine approximations", *Annals of
Mathematics* **85** (1967), 430–472, §3, Theorem 1 (`H'(S) = H(S)`), whose normalization this is:
his `ρ` is the `(Re, Im)` embedding and his `Δ = 2^{−r₂} |𝔡|^{1/2}` the covolume of `𝓞 K`.

J. L. Thunder, "An adelic Minkowski–Hlawka theorem and an application to Siegel's lemma",
*Journal für die reine und angewandte Mathematik* **475** (1996), 167–185, and
"Siegel's lemma for function fields", where the same identity is stated in a conjugate-pairs
embedding, which is why no `2^{−r₂}` appears there.

E. Steinitz, "Rechteckige Systeme und Moduln in algebraischen Zahlkörpern", *Mathematische
Annalen* **71** (1911), 328–354, for the pseudo-basis that replaces Schmidt's free sublattice.

This is Layer 4.3 of the `ArithmeticHeights` roadmap, over a number field.
-/

section

noncomputable section

open Module NumberField NumberField.mixedEmbedding

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

/-- The tuples of algebraic integers, as an `𝓞 K`-submodule of `ι → K`. -/
def NumberField.integralTuples (K : Type*) [Field K] (ι : Type*) :
    Submodule (𝓞 K) (ι → K) :=
  Submodule.pi Set.univ fun _ ↦ (1 : Submodule (𝓞 K) K)

omit [NumberField K] in
theorem NumberField.mem_integralTuples {x : ι → K} :
    x ∈ integralTuples K ι ↔ ∀ l, ∃ z : 𝓞 K, (z : K) = x l := by
  simp [integralTuples, Submodule.mem_pi, Submodule.one_eq_range]

/-- The **integral points** `V ∩ (𝓞 K)ⁱ` of a subspace of `Kⁱ`. -/
def Submodule.integerPoints (V : Submodule K (ι → K)) : Submodule (𝓞 K) (ι → K) :=
  V.restrictScalars (𝓞 K) ⊓ integralTuples K ι

omit [NumberField K] in
theorem Submodule.mem_integerPoints {V : Submodule K (ι → K)} {x : ι → K} :
    x ∈ V.integerPoints ↔ x ∈ V ∧ ∀ l, ∃ z : 𝓞 K, (z : K) = x l := by
  rw [Submodule.integerPoints, Submodule.mem_inf, NumberField.mem_integralTuples]
  exact Iff.rfl

/-!
### The integral points are a finitely generated module spanning the subspace
-/

section Data

open scoped nonZeroDivisors

variable [Finite ι]

variable (K ι) in
/-- Entrywise inclusion of integral tuples. -/
def NumberField.piIntCast : (ι → 𝓞 K) →ₗ[𝓞 K] (ι → K) :=
  LinearMap.pi fun l ↦ (Algebra.linearMap (𝓞 K) K).comp (LinearMap.proj l)

omit [Finite ι] [NumberField K] in
theorem NumberField.range_piIntCast :
    LinearMap.range (piIntCast K ι) = integralTuples K ι := by
  ext x
  rw [LinearMap.mem_range, NumberField.mem_integralTuples]
  constructor
  · rintro ⟨z, rfl⟩ l
    exact ⟨z l, rfl⟩
  · intro h
    choose z hz using h
    exact ⟨z, funext fun l ↦ hz l⟩

omit [NumberField K] in
theorem NumberField.fg_integralTuples : (integralTuples K ι).FG := by
  rw [← NumberField.range_piIntCast, LinearMap.range_eq_map]
  exact Submodule.FG.map _ (Module.Finite.fg_top)

theorem Submodule.fg_integerPoints (V : Submodule K (ι → K)) : V.integerPoints.FG := by
  have hle : V.integerPoints ≤ integralTuples K ι := inf_le_right
  have hN : IsNoetherian (𝓞 K) ↥(integralTuples K ι) :=
    isNoetherian_of_fg_of_noetherian _ NumberField.fg_integralTuples
  have h1 : (V.integerPoints.comap (integralTuples K ι).subtype).FG := IsNoetherian.noetherian _
  have h2 : V.integerPoints
      = Submodule.map (integralTuples K ι).subtype
          (V.integerPoints.comap (integralTuples K ι).subtype) :=
    (Submodule.map_comap_eq_self (by simpa using hle)).symm
  rw [h2]
  exact h1.map _

theorem Submodule.span_integerPoints (V : Submodule K (ι → K)) :
    Submodule.span K (V.integerPoints : Set (ι → K)) = V := by
  refine le_antisymm (Submodule.span_le.2 fun x hx ↦ hx.1) fun v hv ↦ ?_
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (𝓞 K)⁰ (Finset.univ : Finset ι) v
  have hdv : ((d : 𝓞 K) : K) • v ∈ V.integerPoints := by
    refine ⟨V.smul_mem _ hv, NumberField.mem_integralTuples.2 fun l ↦ ?_⟩
    obtain ⟨z, hz⟩ := hd l (Finset.mem_univ l)
    exact ⟨z, by simpa [Algebra.smul_def] using hz⟩
  have hdK : ((d : 𝓞 K) : K) ≠ 0 := by
    simp [IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) d.2]
  have : v = (((d : 𝓞 K) : K))⁻¹ • (((d : 𝓞 K) : K) • v) := by
    rw [inv_smul_smul₀ hdK]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hdv)

/-- **The pseudo-basis of the integral points of a subspace.** -/
theorem Submodule.exists_pseudoBasis_integerPoints (V : Submodule K (ι → K)) :
    ∃ (y : Fin (finrank K V) → (ι → K)) (𝔞 : Fin (finrank K V) → FractionalIdeal (𝓞 K)⁰ K),
      LinearIndependent K y ∧ (∀ i, 𝔞 i ≠ 0) ∧ (∀ i, y i ∈ V.integerPoints) ∧
      (∀ x, x ∈ V.integerPoints ↔
        ∃ c : Fin (finrank K V) → K, (∀ i, c i ∈ 𝔞 i) ∧ x = ∑ i, c i • y i) :=
  Submodule.exists_pseudoBasis_mem _ V.integerPoints V.fg_integerPoints
    (by rw [V.span_integerPoints])

end Data

section Defs

variable [Finite ι]

open scoped Classical in
/-- The embedding of `Kⁱ` into the euclidean mixed space of `ι`-tuples. -/
def mixedPiEmb (K : Type*) [Field K] [NumberField K] (ι : Type*) :
    (ι → K) →ₗ[ℤ] mixedPi K ι :=
  (LinearMap.restrictScalars ℤ (toMixedPi K ι).toLinearMap) ∘ₗ
    AddMonoidHom.toIntLinearMap (AddMonoidHom.pi fun l ↦
      (mixedEmbedding K).toAddMonoidHom.comp (Pi.evalAddMonoidHom (fun _ : ι ↦ K) l))

omit [Finite ι] in
open scoped Classical in
@[simp] theorem mixedPiEmb_apply (x : ι → K) :
    mixedPiEmb K ι x = toMixedPi K ι (fun l ↦ mixedEmbedding K (x l)) := rfl

open scoped Classical in
/-- The **real span** of a subspace of `Kⁱ` in the euclidean mixed space of tuples. -/
def Submodule.mixedSpan (V : Submodule K (ι → K)) : Submodule ℝ (mixedPi K ι) :=
  Submodule.span ℝ (mixedPiEmb K ι '' (V : Set (ι → K)))

open scoped Classical in
/-- The Borel structure on the real span of a subspace. Declaring it once keeps instance search
off the nested `WithLp` structure of the mixed space at every use site. -/
instance instBorelSpaceMixedSpan (V : Submodule K (ι → K)) :
    BorelSpace ↥V.mixedSpan :=
  Subtype.borelSpace _

open scoped Classical in
/-- The real span of a subspace is finite-dimensional. -/
instance instFiniteDimensionalMixedSpan (V : Submodule K (ι → K)) :
    FiniteDimensional ℝ ↥V.mixedSpan :=
  inferInstance

open scoped Classical in
/-- The **lattice of integral points** of a subspace, inside its real span: the object whose
covolume the milestone computes. -/
def Submodule.mixedLattice (V : Submodule K (ι → K)) : Submodule ℤ ↥V.mixedSpan :=
  Submodule.comap ((V.mixedSpan.subtype).restrictScalars ℤ)
    (Submodule.map (mixedPiEmb K ι) (V.integerPoints.restrictScalars ℤ))

end Defs

variable [Fintype ι]

open scoped Classical in
/-- The euclidean measure on the real span of a subspace. Declaring it once keeps instance search
off the nested `WithLp` structure of the mixed space at every use site. -/
noncomputable instance instMeasureSpaceMixedSpan (V : Submodule K (ι → K)) :
    MeasureTheory.MeasureSpace ↥V.mixedSpan :=
  measureSpaceOfInnerProductSpace

open scoped Classical in
/-- The euclidean measure on the real span of a subspace is a Haar measure. -/
instance instIsAddHaarMeasureMixedSpan (V : Submodule K (ι → K)) :
    (MeasureTheory.volume : MeasureTheory.Measure ↥V.mixedSpan).IsAddHaarMeasure :=
  inferInstance

/-!
### The lattice of a fractional ideal in the euclidean mixed space
-/

section IdealBasis

open scoped nonZeroDivisors

open Real NumberField.InfinitePlace

open scoped Classical in
/-- **A fractional ideal is a lattice in the euclidean mixed space, with a known covolume.**
This is Mathlib's `fractionalIdealLatticeBasis` read in the euclidean mixed space and reindexed by
`Fin d`, `d = [K : ℚ]`, so that the `k` factors of a pseudo-basis can be assembled into one
`ℝ`-basis of the euclidean space of `k`-tuples. -/
theorem NumberField.exists_idealBasis (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ (a : Fin (finrank ℚ K) → K) (b : Basis (Fin (finrank ℚ K)) ℝ (euclidean.mixedSpace K)),
      (∀ j, euclidean.toMixed K (b j) = mixedEmbedding K (a j)) ∧
      (∀ x : K, x ∈ Submodule.span ℤ (Set.range a) ↔ x ∈ (I : FractionalIdeal (𝓞 K)⁰ K)) ∧
      ZLattice.covolume (Submodule.span ℤ (Set.range b))
        = (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)
          * (2 : ℝ)⁻¹ ^ nrComplexPlaces K * √|NumberField.discr K| := by
  classical
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ I) = finrank ℚ K := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, fractionalIdeal_rank, RingOfIntegers.rank]
  set e := Fintype.equivFinOfCardEq hcard with he
  set b : Basis (Fin (finrank ℚ K)) ℝ (euclidean.mixedSpace K) :=
    ((fractionalIdealLatticeBasis K I).map (euclidean.toMixed K).symm.toLinearEquiv).reindex e
    with hb
  set φ : mixedSpace K →ₗ[ℤ] euclidean.mixedSpace K :=
    (euclidean.toMixed K).symm.toLinearMap.restrictScalars ℤ with hφ
  have hbj : ∀ j, b j = φ (fractionalIdealLatticeBasis K I (e.symm j)) := fun j ↦ by
    rw [hb]; simp [hφ]
  refine ⟨basisOfFractionalIdeal K I ∘ e.symm, b, fun j ↦ ?_, fun x ↦ ?_, ?_⟩
  · rw [hbj j]
    simp [hφ]
  · rw [show Set.range (basisOfFractionalIdeal K I ∘ e.symm)
        = Set.range (basisOfFractionalIdeal K I) by
      rw [Set.range_comp, e.symm.range_eq_univ, Set.image_univ]]
    exact mem_span_basisOfFractionalIdeal K
  · have hrange : Set.range b
        = (euclidean.toMixed K).symm '' Set.range (fractionalIdealLatticeBasis K I) := by
      rw [show (b : Fin (finrank ℚ K) → euclidean.mixedSpace K)
          = (fun x ↦ (euclidean.toMixed K).symm x) ∘ ((fractionalIdealLatticeBasis K I) ∘ e.symm)
          from funext hbj, Set.range_comp, Set.range_comp, e.symm.range_eq_univ, Set.image_univ]
    have hspan : Submodule.span ℤ (Set.range b)
        = ZLattice.comap ℝ (idealLattice K I) (euclidean.toMixed K).toLinearMap := by
      have hmap : Submodule.span ℤ (Set.range b)
          = Submodule.map φ
            (Submodule.span ℤ (Set.range (fractionalIdealLatticeBasis K I))) := by
        rw [← Submodule.span_image]
        exact congrArg (Submodule.span ℤ) hrange
      rw [hmap, span_idealLatticeBasis]
      ext x
      simp only [Submodule.mem_map, hφ, LinearMap.coe_restrictScalars,
        ZLattice.comap, Submodule.mem_comap]
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · intro h
        exact ⟨euclidean.toMixed K x, h, by simp⟩
    rw [hspan, ZLattice.covolume_comap _ _ _ (euclidean.volumePreserving_toMixed K),
      covolume_idealLattice]

end IdealBasis

/-!
### The Gram determinant of a product basis
-/

section Product

open Matrix

open scoped Classical in
/-- **The Gram determinant of a product basis is the product of the Gram determinants.** The
euclidean space of `k`-tuples is the orthogonal sum of `k` copies of the euclidean mixed space, so
a basis whose members are supported in a single coordinate has block diagonal Gram matrix. -/
theorem NumberField.det_gram_pi {k d : ℕ} (c : Fin k → Basis (Fin d) ℝ (euclidean.mixedSpace K))
    (bE : Fin d × Fin k → mixedPi K (Fin k))
    (hbE : ∀ (j : Fin d) (i : Fin k),
      bE (j, i) = toMixedPi K (Fin k) (Pi.single i ((euclidean.toMixed K) (c i j)))) :
    (Matrix.of fun p q : Fin d × Fin k ↦ inner ℝ (bE p) (bE q)).det
      = ∏ i, (Matrix.of fun j j' : Fin d ↦ inner ℝ (c i j) (c i j')).det := by
  classical
  have key : (Matrix.of fun p q : Fin d × Fin k ↦ inner ℝ (bE p) (bE q))
      = Matrix.blockDiagonal
        (fun i ↦ Matrix.of fun j j' : Fin d ↦ (inner ℝ (c i j) (c i j') : ℝ)) := by
    ext ⟨j, i⟩ ⟨j', i'⟩
    simp only [Matrix.of_apply]
    rw [hbE j i, hbE j' i', inner_toMixedPi]
    by_cases h : i = i'
    · subst h
      rw [Matrix.blockDiagonal_apply_eq, Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, Pi.single_eq_same, ← inner_euclidean]
        rfl
      · intro l _ hl
        rw [Pi.single_eq_of_ne hl]
        simp
      · simp
    · rw [Matrix.blockDiagonal_apply_ne _ _ _ h]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rcases eq_or_ne l i with rfl | hl
      · rw [Pi.single_eq_of_ne h]
        simp
      · rw [Pi.single_eq_of_ne hl]
        simp
  rw [key, Matrix.det_blockDiagonal]

end Product

/-!
### Primitivity of the Plücker point
-/

section Primitive

open exteriorPower

open scoped nonZeroDivisors

omit [Fintype ι] in
/-- If every product of elements of the `I i` lies in `J`, then the product of the `I i` does. -/
private theorem prod_le_of_forall {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] :
    ∀ (n : ℕ) (I : Fin n → Submodule R A) (J : Submodule R A),
    (∀ a : Fin n → A, (∀ i, a i ∈ I i) → (∏ i, a i) ∈ J) → (∏ i, I i) ≤ J := by
  intro n
  induction n with
  | zero =>
    intro I J h
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have h1 := h (fun i ↦ i.elim0) (fun i ↦ i.elim0)
    simp only [Finset.univ_eq_empty, Finset.prod_empty] at h1
    rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
    exact h1
  | succ n ih =>
    intro I J h
    rw [Fin.prod_univ_succ]
    refine Submodule.mul_le.2 fun x hx y hy ↦ ?_
    have hy' := ih (fun i ↦ I i.succ) (Submodule.comap (LinearMap.mulLeft R x) J) ?_ hy
    · simpa using hy'
    · intro a ha
      have h2 := h (Fin.cons x a) (Fin.cases hx ha)
      rw [Fin.prod_cons] at h2
      simpa using h2

variable [LinearOrder ι]

omit [NumberField K] in
/-- The Plücker coordinates of a family of integral tuples are integral. -/
theorem NumberField.exists_plucker_int {k : ℕ} {y : Fin k → (ι → K)}
    (hy : ∀ i, y i ∈ integralTuples K ι) (s : Set.powersetCard ι k) :
    ∃ z : 𝓞 K, (z : K) = plucker k y s := by
  choose w hw using fun i ↦ NumberField.mem_integralTuples.1 (hy i)
  refine ⟨plucker k w s, ?_⟩
  have hy' : y = fun i ↦ (algebraMap (𝓞 K) K) ∘ (w i) := by
    funext i l
    exact (hw i l).symm
  rw [hy', plucker_map (algebraMap (𝓞 K) K) k w s]

omit [Fintype ι] [LinearOrder ι] [NumberField K] in
private theorem coe_prod_fractionalIdeal : ∀ (n : ℕ) (I : Fin n → FractionalIdeal (𝓞 K)⁰ K),
    ((∏ i, I i : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)
      = ∏ i, ((I i : Submodule (𝓞 K) K)) := by
  intro n
  induction n with
  | zero => intro I; simp
  | succ n ih =>
    intro I
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, FractionalIdeal.coeToSubmodule_mul, ih]

variable (V : Submodule K (ι → K)) {k : ℕ} {y : Fin k → (ι → K)}
  {𝔞 : Fin k → FractionalIdeal (𝓞 K)⁰ K} {p : Set.powersetCard ι k → 𝓞 K}

omit [Fintype ι] [LinearOrder ι] in
/-- A scalar from `𝔞 i` times `y i` is an integral point. -/
private theorem smul_mem_integerPoints
    (hchar : ∀ x, x ∈ V.integerPoints ↔
      ∃ c : Fin k → K, (∀ i, c i ∈ 𝔞 i) ∧ x = ∑ i, c i • y i)
    {i : Fin k} {a : K} (ha : a ∈ 𝔞 i) : a • y i ∈ V.integerPoints := by
  classical
  refine (hchar _).2 ⟨Pi.single i a, fun j ↦ ?_, ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · simpa using ha
    · simp [hj, (𝔞 j).zero_mem]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp

/-- **The Plücker ideal of a saturated module is integral.** -/
theorem Submodule.prod_mul_plucker_le_one
    (hchar : ∀ x, x ∈ V.integerPoints ↔
      ∃ c : Fin k → K, (∀ i, c i ∈ 𝔞 i) ∧ x = ∑ i, c i • y i)
    (hp : ∀ s, (p s : K) = plucker k y s) :
    (∏ i, 𝔞 i) * (Ideal.span (Set.range p) : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
  classical
  set P : Submodule (𝓞 K) K :=
    ((Ideal.span (Set.range p) : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) with hP
  set Q : Submodule (𝓞 K) K :=
    { carrier := {x | ∀ z ∈ P, x * z ∈ (1 : Submodule (𝓞 K) K)}
      add_mem' := fun hx hy z hz ↦ by
        rw [add_mul]; exact Submodule.add_mem _ (hx z hz) (hy z hz)
      zero_mem' := fun z _ ↦ by rw [zero_mul]; exact Submodule.zero_mem _
      smul_mem' := fun r x hx z hz ↦ by
        rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ (hx z hz) } with hQ
  have hgen : ∀ (a : Fin k → K), (∀ i, a i ∈ 𝔞 i) → ∀ s,
      (∏ i, a i) * ((p s : K)) ∈ (1 : Submodule (𝓞 K) K) := by
    intro a ha s
    have hint : ∀ i, a i • y i ∈ integralTuples K ι := fun i ↦
      (smul_mem_integerPoints V hchar (ha i)).2
    obtain ⟨z, hz⟩ := NumberField.exists_plucker_int hint s
    refine Submodule.mem_one.2 ⟨z, ?_⟩
    rw [show (algebraMap (𝓞 K) K) z = (z : K) from rfl, hz, hp s, exteriorPower.plucker_smul]
  have hQle : (∏ i, ((𝔞 i : Submodule (𝓞 K) K))) ≤ Q := by
    refine prod_le_of_forall k _ _ fun a ha ↦ ?_
    intro z hz
    obtain ⟨z', hz', rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hz
    clear hz
    induction hz' using Submodule.span_induction with
    | mem x hx => obtain ⟨s, rfl⟩ := hx; exact hgen a ha s
    | zero => simp
    | add u v _ _ hu hv => rw [map_add, mul_add]; exact Submodule.add_mem _ hu hv
    | smul r u _ hu =>
      rw [smul_eq_mul, map_mul, ← mul_assoc, mul_comm ((∏ i, a i)) _, mul_assoc]
      exact Submodule.smul_mem _ r hu
  rw [← FractionalIdeal.coeToSubmodule_le_coeToSubmodule, FractionalIdeal.coeToSubmodule_mul, coe_prod_fractionalIdeal,
    FractionalIdeal.coeToSubmodule_one]
  exact Submodule.mul_le.2 fun x hx z hz ↦ hQle hx z hz

omit [Fintype ι] [LinearOrder ι] [NumberField K] in
private theorem prod_mem_prod_fractionalIdeal : ∀ (n : ℕ) (I : Fin n → FractionalIdeal (𝓞 K)⁰ K)
    (a : Fin n → K), (∀ i, a i ∈ I i) → (∏ i, a i) ∈ (∏ i, I i) := by
  intro n
  induction n with
  | zero =>
    intro I a _
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact (FractionalIdeal.mem_one_iff _).2 ⟨1, by simp⟩
  | succ n ih =>
    intro I a ha
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    exact FractionalIdeal.mul_mem_mul (ha 0) (ih _ _ fun i ↦ ha i.succ)

/-- **Primitivity: the Plücker ideal of the integral points of a subspace is the unit ideal.**
This is Schmidt's Lemmas 5 and 6 over a number field, and the only place the saturation of
`V ∩ (𝓞 K)ⁱ` is used. -/
theorem Submodule.prod_mul_plucker_eq_one
    (hy : LinearIndependent K y) (h𝔞 : ∀ i, 𝔞 i ≠ 0)
    (hchar : ∀ x, x ∈ V.integerPoints ↔
      ∃ c : Fin k → K, (∀ i, c i ∈ 𝔞 i) ∧ x = ∑ i, c i • y i)
    (hp : ∀ s, (p s : K) = plucker k y s) :
    (∏ i, 𝔞 i) * (Ideal.span (Set.range p) : FractionalIdeal (𝓞 K)⁰ K) = 1 := by
  classical
  have hle := Submodule.prod_mul_plucker_le_one V hchar hp
  obtain ⟨𝔠₀, h𝔠₀⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 hle
  suffices h : 𝔠₀ = ⊤ by rw [← h𝔠₀, h]; simp
  by_contra hne
  obtain ⟨𝔮, h𝔮max, h𝔮le⟩ := Ideal.exists_le_maximal 𝔠₀ hne
  have h𝔮inst : 𝔮.IsMaximal := h𝔮max
  have hsm : ∀ (J : FractionalIdeal (𝓞 K)⁰ K) (r : 𝓞 K) (x : K), x ∈ J → (r : K) * x ∈ J :=
    fun J r x hx ↦ by
      have h := Submodule.smul_mem ((J : Submodule (𝓞 K) K)) r hx
      rwa [Algebra.smul_def] at h
  have h𝔮bot : 𝔮 ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField h𝔮max (NumberField.RingOfIntegers.not_isField K)
  have h𝔮ne : (𝔮 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    simp [h𝔮bot]
  -- choose `a i ∈ 𝔞 i` outside `𝔮 𝔞 i`
  have hstep : ∀ i, ∃ a ∈ 𝔞 i, a ∉ (𝔮 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞 i := by
    intro i
    by_contra hcon
    push Not at hcon
    have hle2 : 𝔞 i ≤ (𝔮 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞 i := hcon
    have hone : (1 : FractionalIdeal (𝓞 K)⁰ K) ≤ (𝔮 : FractionalIdeal (𝓞 K)⁰ K) := by
      calc (1 : FractionalIdeal (𝓞 K)⁰ K) = 𝔞 i * (𝔞 i)⁻¹ := (mul_inv_cancel₀ (h𝔞 i)).symm
        _ ≤ ((𝔮 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞 i) * (𝔞 i)⁻¹ := by
            gcongr
        _ = (𝔮 : FractionalIdeal (𝓞 K)⁰ K) := by
            rw [mul_assoc, mul_inv_cancel₀ (h𝔞 i), mul_one]
    rw [show (1 : FractionalIdeal (𝓞 K)⁰ K) = ((⊤ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
      by simp, FractionalIdeal.coeIdeal_le_coeIdeal] at hone
    exact h𝔮max.ne_top (top_le_iff.1 hone)
  choose a ha hanot using hstep
  have hint : ∀ i, a i • y i ∈ integralTuples K ι := fun i ↦
    (smul_mem_integerPoints V hchar (ha i)).2
  choose w hw using fun i ↦ NumberField.mem_integralTuples.1 (hint i)
  have hwy : (fun i ↦ (algebraMap (𝓞 K) K) ∘ (w i)) = fun i ↦ a i • y i := by
    funext i l; exact hw i l
  have hplk : ∀ s, ((plucker k w s : 𝓞 K) : K) = (∏ i, a i) * ((p s : K)) := by
    intro s
    have h1 := plucker_map (algebraMap (𝓞 K) K) k w s
    rw [hwy, exteriorPower.plucker_smul, ← hp s] at h1
    exact h1.symm
  have hq𝔮 : ∀ s, plucker k w s ∈ 𝔮 := by
    intro s
    have h1 : ((plucker k w s : 𝓞 K) : K) ∈
        ((∏ i, 𝔞 i) * (Ideal.span (Set.range p) : FractionalIdeal (𝓞 K)⁰ K)) := by
      rw [hplk s]
      exact FractionalIdeal.mul_mem_mul (prod_mem_prod_fractionalIdeal k 𝔞 a ha)
        ((FractionalIdeal.mem_coeIdeal _).2 ⟨p s, Ideal.subset_span ⟨s, rfl⟩, rfl⟩)
    rw [← h𝔠₀] at h1
    obtain ⟨q', hq', hq'eq⟩ := (FractionalIdeal.mem_coeIdeal _).1 h1
    have : q' = plucker k w s := by
      exact_mod_cast hq'eq
    exact h𝔮le (this ▸ hq')
  -- the reductions of the `a i • y i` are dependent over the residue field
  have hzero : plucker k (fun i ↦ (Ideal.Quotient.mk 𝔮) ∘ (w i)) = 0 := by
    funext s
    rw [plucker_map (Ideal.Quotient.mk 𝔮) k w s]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hq𝔮 s)
  let _ : Field (𝓞 K ⧸ 𝔮) := Ideal.Quotient.field 𝔮
  obtain ⟨cq, hcqsum, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1
    ((exteriorPower.plucker_eq_zero_iff (K := 𝓞 K ⧸ 𝔮) k _).1 hzero)
  choose c hc using fun i ↦ Ideal.Quotient.mk_surjective (cq i)
  set u : ι → K := fun l ↦ ∑ i, ((c i : K) * a i) * (y i l) with hu
  have huV : u ∈ V.integerPoints := by
    refine (hchar u).2 ⟨fun i ↦ (c i : K) * a i, fun i ↦ ?_, ?_⟩
    · exact hsm (𝔞 i) (c i) _ (ha i)
    · funext l
      simp [hu, Finset.sum_apply]
  have huq : ∀ l, u l ∈ ((𝔮 : FractionalIdeal (𝓞 K)⁰ K)) := by
    intro l
    have h1 : (∑ i, c i * w i l : 𝓞 K) ∈ 𝔮 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
      have h2 := congrFun hcqsum l
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
        Pi.zero_apply] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hc i]
    refine (FractionalIdeal.mem_coeIdeal _).2 ⟨∑ i, c i * w i l, h1, ?_⟩
    rw [hu, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_mul, show (algebraMap (𝓞 K) K) (w i l) = ((w i l : 𝓞 K) : K) from rfl, hw i l]
      simp [mul_assoc]
  have hmul : ∀ t ∈ ((𝔮 : FractionalIdeal (𝓞 K)⁰ K))⁻¹, ∀ i, t * ((c i : K) * a i) ∈ 𝔞 i := by
    intro t ht
    have htu : t • u ∈ V.integerPoints := by
      refine ⟨V.smul_mem t huV.1, NumberField.mem_integralTuples.2 fun l ↦ ?_⟩
      have h3 : t * u l ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
        rw [← inv_mul_cancel₀ h𝔮ne]
        exact FractionalIdeal.mul_mem_mul ht (huq l)
      obtain ⟨z, hz⟩ := (FractionalIdeal.mem_one_iff _).1 h3
      exact ⟨z, by simpa using hz⟩
    obtain ⟨d, hd, hdeq⟩ := (hchar _).1 htu
    have heq : ∀ i, d i - t * ((c i : K) * a i) = 0 := by
      refine Fintype.linearIndependent_iff.1 hy _ ?_
      have h4 : ∑ i, (t * ((c i : K) * a i)) • y i = t • u := by
        rw [hu]
        funext l
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      simp only [sub_smul, Finset.sum_sub_distrib, h4, ← hdeq, sub_self]
    intro i
    rw [← sub_eq_zero.1 (heq i)]
    exact hd i
  have hcq : ∀ i, c i ∈ 𝔮 := by
    intro i
    by_contra hci
    have hsub : ((𝔮 : FractionalIdeal (𝓞 K)⁰ K))⁻¹ *
        FractionalIdeal.spanSingleton (𝓞 K)⁰ ((c i : K) * a i) ≤ 𝔞 i := by
      refine FractionalIdeal.mul_le.2 fun t ht z hz ↦ ?_
      obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).1 hz
      rw [Algebra.smul_def, ← mul_assoc, mul_comm t _, mul_assoc]
      exact hsm (𝔞 i) r _ (hmul t ht i)
    have hmem : ((c i : K) * a i) ∈ ((𝔮 : FractionalIdeal (𝓞 K)⁰ K)) * 𝔞 i := by
      have h5 : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((c i : K) * a i)
          ≤ (𝔮 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞 i := by
        calc FractionalIdeal.spanSingleton (𝓞 K)⁰ ((c i : K) * a i)
            = (𝔮 : FractionalIdeal (𝓞 K)⁰ K) * (((𝔮 : FractionalIdeal (𝓞 K)⁰ K))⁻¹ *
                FractionalIdeal.spanSingleton (𝓞 K)⁰ ((c i : K) * a i)) := by
              rw [← mul_assoc, mul_inv_cancel₀ h𝔮ne, one_mul]
          _ ≤ (𝔮 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞 i := by gcongr
      exact h5 (FractionalIdeal.mem_spanSingleton_self _ _)
    obtain ⟨r, m, hm, hrm⟩ := Ideal.IsMaximal.exists_inv h𝔮max hci
    refine hanot i ?_
    have hai : a i = (r : K) * ((c i : K) * a i) + (m : K) * a i := by
      have : ((r * c i + m : 𝓞 K) : K) = 1 := by rw [hrm]; simp
      push_cast at this
      calc a i = (((r : K) * (c i : K) + (m : K))) * a i := by rw [this]; ring
        _ = (r : K) * ((c i : K) * a i) + (m : K) * a i := by ring
    rw [hai]
    refine Submodule.add_mem _ ?_ ?_
    · exact hsm ((𝔮 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞 i) r _ hmem
    · exact FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_coeIdeal _).2 ⟨m, hm, rfl⟩) (ha i)
  exact hi₀ (by rw [← hc i₀, Ideal.Quotient.eq_zero_iff_mem]; exact hcq i₀)

end Primitive

/-!
### The map attached to a `K`-basis of the subspace
-/

section Assembly

open exteriorPower Matrix

variable [LinearOrder ι]

omit [LinearOrder ι] [Fintype ι] in
open scoped Classical in
/-- The map of euclidean tuple spaces attached to a family `y` sends the mixed embedding of a
coefficient tuple to the mixed embedding of the corresponding combination. -/
theorem NumberField.mixedPiMap_emb {k : ℕ} (y : Fin k → (ι → K)) (c : Fin k → K) :
    mixedPiMap ((Matrix.of y).map (mixedEmbedding K))
        (toMixedPi K (Fin k) (fun i ↦ mixedEmbedding K (c i)))
      = mixedPiEmb K ι (∑ i, c i • y i) := by
  rw [mixedPiMap]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.coe_restrictScalars, LinearEquiv.symm_apply_apply, Matrix.toLin'_apply,
    mixedPiEmb_apply]
  congr 1
  funext l
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

open scoped Classical in
/-- **The Gram endomorphism of an independent family has positive determinant.** -/
theorem NumberField.det_mixedPiEnd_pos {k : ℕ} {y : Fin k → (ι → K)} (hy : LinearIndependent K y) :
    0 < LinearMap.det (mixedPiEnd ((Matrix.of y).map (mixedEmbedding K))) := by
  rw [det_mixedPiEnd, norm_det_gram]
  obtain ⟨s₀, hs₀⟩ : ∃ s, plucker k ((Matrix.of y).row) s ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact exteriorPower.plucker_ne_zero hy (funext hcon)
  refine Finset.prod_pos fun w _ ↦ pow_pos ?_ _
  refine Finset.sum_pos' (fun s _ ↦ by positivity) ⟨s₀, Finset.mem_univ s₀, ?_⟩
  exact pow_pos (w.1.pos hs₀) 2

omit [LinearOrder ι] in
open scoped Classical in
/-- **The map attached to a family with invertible Gram endomorphism is injective.** -/
theorem NumberField.mixedPiMap_injective {k : ℕ} (Y : Matrix (Fin k) ι (mixedSpace K))
    (hdet : LinearMap.det (mixedPiEnd Y) ≠ 0) : Function.Injective (mixedPiMap Y) := by
  have hA : Function.Injective (mixedPiEnd Y) := by
    have h1 : IsUnit (mixedPiEnd Y) :=
      (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
    exact LinearMap.ker_eq_bot.1 ((LinearMap.isUnit_iff_ker_eq_bot _).1 h1)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  refine hA ?_
  rw [map_zero]
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_zero_left, ← inner_mixedPiMap Y x v, hx, inner_zero_left]

open Real NumberField.InfinitePlace in
open scoped Classical nonZeroDivisors in
/-- The covolume computation, with the pseudo-basis data supplied. -/
private theorem covolume_of_data {k : ℕ} {V : Submodule K (ι → K)}
    (y : Fin k → (ι → K)) (𝔞 : Fin k → FractionalIdeal (𝓞 K)⁰ K)
    (hy : LinearIndependent K y) (h𝔞 : ∀ i, 𝔞 i ≠ 0)
    (hchar : ∀ x, x ∈ V.integerPoints ↔
      ∃ c : Fin k → K, (∀ i, c i ∈ 𝔞 i) ∧ x = ∑ i, c i • y i)
    (hyM : ∀ i, y i ∈ V.integerPoints)
    (hspanY : Submodule.span K (Set.range y) = V) :
    ∃ b : Basis (Fin (finrank ℚ K) × Fin k) ℝ ↥V.mixedSpan,
      V.mixedLattice = Submodule.span ℤ (Set.range b) ∧
      ZLattice.covolume (Submodule.span ℤ (Set.range b))
        = ((2 : ℝ)⁻¹ ^ nrComplexPlaces K * √|NumberField.discr K|) ^ k
          * V.arakelovMulHeight := by
  classical
  -- the integral Plücker coordinates
  have hint : ∀ i, y i ∈ integralTuples K ι := fun i ↦ (hyM i).2
  choose p hp using fun s ↦ NumberField.exists_plucker_int hint s
  -- a `ℤ`-basis of each fractional ideal, read in the euclidean mixed space
  choose a bi hab hspan_a hcov0 using fun i ↦
    NumberField.exists_idealBasis (Units.mk0 (𝔞 i) (h𝔞 i))
  have hcov : ∀ i, ZLattice.covolume (Submodule.span ℤ (Set.range (bi i)))
      = (FractionalIdeal.absNorm (𝔞 i) : ℝ)
        * (2 : ℝ)⁻¹ ^ nrComplexPlaces K * √|NumberField.discr K| := fun i ↦ by
    simpa using hcov0 i
  have ha𝔞 : ∀ i j, a i j ∈ 𝔞 i := fun i j ↦
    (hspan_a i (a i j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  -- the `ℝ`-basis of the euclidean space of `k`-tuples
  set bE : Basis (Fin (finrank ℚ K) × Fin k) ℝ (mixedPi K (Fin k)) :=
    (((Pi.basis (fun i ↦ bi i)).reindex
      ((Equiv.sigmaEquivProd (Fin k) (Fin (finrank ℚ K))).trans (Equiv.prodComm _ _))).map
      (WithLp.linearEquiv 2 ℝ (∀ _ : Fin k, euclidean.mixedSpace K)).symm) with hbEdef
  have hbE : ∀ (j : Fin (finrank ℚ K)) (i : Fin k),
      bE (j, i) = toMixedPi K (Fin k) (Pi.single i ((euclidean.toMixed K) (bi i j))) := by
    intro j i
    rw [hbEdef]
    simp only [Basis.map_apply, Basis.coe_reindex, Function.comp_apply, Equiv.symm_trans_apply,
      Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk,
      Equiv.sigmaEquivProd_symm_apply, Pi.basis_apply, toMixedPi_apply]
    refine congrArg _ (funext fun i' ↦ ?_)
    rcases eq_or_ne i' i with rfl | hne
    · simp
    · simp [Pi.single_eq_of_ne hne]
  -- the integral points are the `ℤ`-span of the products `a i j • y i`
  have haM : ∀ (i : Fin k) (j : Fin (finrank ℚ K)), (a i j) • y i ∈ V.integerPoints :=
    fun i j ↦ smul_mem_integerPoints V hchar (ha𝔞 i j)
  have hZ : V.integerPoints.restrictScalars ℤ
      = Submodule.span ℤ (Set.range (fun q : Fin (finrank ℚ K) × Fin k ↦ (a q.2 q.1) • y q.2)) := by
    refine le_antisymm (fun z hz ↦ ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨c, hc, rfl⟩ := (hchar z).1 hz
      have hcj : ∀ i, ∃ n : Fin (finrank ℚ K) → ℤ, ∑ j, n j • a i j = c i := fun i ↦
        (Submodule.mem_span_range_iff_exists_fun ℤ).1 ((hspan_a i (c i)).2 (hc i))
      choose n hn using hcj
      refine (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨fun q ↦ n q.2 q.1, ?_⟩
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hn i, Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_assoc]
    · rintro _ ⟨q, rfl⟩
      exact haM q.2 q.1
  -- the map attached to the family, and its image
  set Ym : Matrix (Fin k) ι (mixedSpace K) := (Matrix.of y).map (mixedEmbedding K) with hYm
  have hfbE : ∀ (j : Fin (finrank ℚ K)) (i : Fin k),
      mixedPiMap Ym (bE (j, i)) = mixedPiEmb K ι ((a i j) • y i) := by
    intro j i
    have h1 : (fun i' ↦ mixedEmbedding K ((Pi.single i (a i j) : Fin k → K) i'))
        = Pi.single i (mixedEmbedding K (a i j)) := by
      funext i'
      rcases eq_or_ne i' i with rfl | hne
      · simp
      · simp [Pi.single_eq_of_ne hne]
    have h2 : ∑ i', ((Pi.single i (a i j) : Fin k → K) i') • y i' = (a i j) • y i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hne; simp [Pi.single_eq_of_ne hne]
      · simp
    rw [hbE j i, hab i j, hYm, ← h1, NumberField.mixedPiMap_emb y (Pi.single i (a i j)), h2]
  have hinj : Function.Injective (mixedPiMap Ym) :=
    NumberField.mixedPiMap_injective Ym (ne_of_gt (hYm ▸ NumberField.det_mixedPiEnd_pos hy))
  have hrange : LinearMap.range (mixedPiMap Ym) = V.mixedSpan := by
    refine le_antisymm ?_ ?_
    · rw [LinearMap.range_eq_map, ← bE.span_eq, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
      obtain ⟨j, i⟩ := q
      rw [hfbE j i]
      exact Submodule.subset_span ⟨(a i j) • y i, V.smul_mem _ (hyM i).1, rfl⟩
    · rw [Submodule.mixedSpan, Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (by rw [hspanY]; exact hv)
      exact ⟨toMixedPi K (Fin k) (fun i ↦ mixedEmbedding K (c i)),
        NumberField.mixedPiMap_emb y c⟩
  set e : mixedPi K (Fin k) ≃ₗ[ℝ] ↥V.mixedSpan :=
    (LinearEquiv.ofInjective (mixedPiMap Ym) hinj).trans (LinearEquiv.ofEq _ _ hrange) with he
  have hbWcoe : ∀ q, (((bE.map e) q : ↥V.mixedSpan) : mixedPi K ι) = mixedPiMap Ym (bE q) := by
    intro q
    rw [Basis.map_apply, he]
    rfl
  have hLmap : Submodule.map ((V.mixedSpan.subtype).restrictScalars ℤ) V.mixedLattice
      = Submodule.span ℤ (Set.range (fun q ↦ (((bE.map e) q : ↥V.mixedSpan) : mixedPi K ι))) := by
    rw [Submodule.mixedLattice, Submodule.map_comap_eq_self, hZ, Submodule.map_span,
      ← Set.range_comp]
    · refine congrArg _ (congrArg Set.range (funext fun q ↦ ?_))
      obtain ⟨j, i⟩ := q
      rw [Function.comp_apply, hbWcoe (j, i), hfbE j i]
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨_, Submodule.subset_span ⟨z, hz.1, rfl⟩⟩, rfl⟩
  have hL : V.mixedLattice = Submodule.span ℤ (Set.range (bE.map e)) := by
    refine Submodule.map_injective_of_injective
      (f := (V.mixedSpan.subtype).restrictScalars ℤ) (Submodule.injective_subtype _) ?_
    rw [hLmap, Submodule.map_span, ← Set.range_comp]
    rfl
  refine ⟨bE.map e, hL, ?_⟩
  -- the squared covolume
  have hsq : ZLattice.covolume (Submodule.span ℤ (Set.range (bE.map e))) ^ 2
      = LinearMap.det (mixedPiEnd Ym)
        * (Matrix.of fun q q' ↦ inner ℝ (bE q) (bE q')).det :=
    ZLattice.covolume_sq_eq_det_gram_comp _ ((bE.map e).restrictScalars ℤ) (mixedPiMap Ym)
      (mixedPiEnd Ym) bE (inner_mixedPiMap Ym) (fun q ↦ by
        rw [Basis.restrictScalars_apply]; exact hbWcoe q)
  -- the Gram determinant of the product basis
  have hgram : (Matrix.of fun q q' ↦ inner ℝ (bE q) (bE q')).det
      = ∏ i, ((FractionalIdeal.absNorm (𝔞 i) : ℝ)
          * ((2 : ℝ)⁻¹ ^ nrComplexPlaces K * √|NumberField.discr K|)) ^ 2 := by
    rw [NumberField.det_gram_pi bi (fun q ↦ bE q) (fun j i ↦ hbE j i)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, ← hcov i, ZLattice.covolume_sq_eq_det_gram _ ((bi i).restrictScalars ℤ)]
    exact congrArg Matrix.det (Matrix.ext fun j j' ↦ by simp [Basis.restrictScalars_apply])
  -- the archimedean factor
  have hdet : LinearMap.det (mixedPiEnd Ym)
      = ∏ w : NumberField.InfinitePlace K,
        (∑ s : Set.powersetCard ι k, w (plucker k y s) ^ 2) ^ w.mult := by
    rw [hYm, det_mixedPiEnd, norm_det_gram (Matrix.of y)]
    rfl
  -- the finite factor
  have hplk0 : plucker k y ≠ 0 := exteriorPower.plucker_ne_zero hy
  have hpne : ∃ s, p s ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hplk0 (funext fun s ↦ ?_)
    rw [← hp s, hcon s]
    simp
  have hnorm : (∏ i, (FractionalIdeal.absNorm (𝔞 i) : ℝ))
      = ((Ideal.absNorm (Ideal.span (Set.range p)) : ℝ))⁻¹ := by
    have h := congrArg FractionalIdeal.absNorm
      (Submodule.prod_mul_plucker_eq_one V hy h𝔞 hchar hp)
    rw [map_mul, map_prod, FractionalIdeal.coeIdeal_absNorm, map_one] at h
    have h2 : (∏ i, (FractionalIdeal.absNorm (𝔞 i) : ℝ))
        * ((Ideal.absNorm (Ideal.span (Set.range p)) : ℝ)) = 1 := by
      exact_mod_cast congrArg (fun q : ℚ ↦ (q : ℝ)) h
    have hne : ((Ideal.absNorm (Ideal.span (Set.range p)) : ℝ)) ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at h2
      exact zero_ne_one h2
    field_simp at h2 ⊢
    linarith [h2]
  have hH : V.arakelovMulHeight
      = (∏ w : NumberField.InfinitePlace K,
          (∑ s : Set.powersetCard ι k, w (plucker k y s) ^ 2) ^ (w.mult / 2 : ℝ))
        * ((Ideal.absNorm (Ideal.span (Set.range p)) : ℝ))⁻¹ := by
    rw [← hspanY, Submodule.arakelovMulHeight_span_range hy,
      NumberField.arakelovMulHeight_eq hplk0]
    congr 1
    rw [← NumberField.FinitePlace.finprod_iSup_eq_inv_absNorm hpne]
    exact finprod_congr fun v ↦ by simp only [hp]
  -- squaring the archimedean factor
  have hA2 : (∏ w : NumberField.InfinitePlace K,
        (∑ s : Set.powersetCard ι k, w (plucker k y s) ^ 2) ^ (w.mult / 2 : ℝ)) ^ 2
      = ∏ w : NumberField.InfinitePlace K,
        (∑ s : Set.powersetCard ι k, w (plucker k y s) ^ 2) ^ w.mult := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    have hx : (0 : ℝ) ≤ ∑ s : Set.powersetCard ι k, w (plucker k y s) ^ 2 :=
      Finset.sum_nonneg fun s _ ↦ sq_nonneg _
    rw [← Real.rpow_natCast ((∑ s : Set.powersetCard ι k, w (plucker k y s) ^ 2)
        ^ ((w.mult : ℝ) / 2)) 2, ← Real.rpow_mul hx, ← Real.rpow_natCast _ w.mult]
    congr 1
    push_cast
    ring
  -- the product of the ideal norms
  have hp2 : ∏ i : Fin k, ((FractionalIdeal.absNorm (𝔞 i) : ℝ)
        * ((2 : ℝ)⁻¹ ^ nrComplexPlaces K * √|NumberField.discr K|)) ^ 2
      = ((∏ i : Fin k, (FractionalIdeal.absNorm (𝔞 i) : ℝ))
          * ((2 : ℝ)⁻¹ ^ nrComplexPlaces K * √|NumberField.discr K|) ^ k) ^ 2 := by
    rw [Finset.prod_pow]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- both sides have the same square
  have hsq2 : ZLattice.covolume (Submodule.span ℤ (Set.range (bE.map e))) ^ 2
      = (((2 : ℝ)⁻¹ ^ nrComplexPlaces K * √|NumberField.discr K|) ^ k
          * V.arakelovMulHeight) ^ 2 := by
    rw [hsq, hdet, hgram, hp2, hH, hnorm, ← hA2]
    ring
  have hnn : (0 : ℝ) ≤ ((2 : ℝ)⁻¹ ^ nrComplexPlaces K * √|NumberField.discr K|) ^ k
      * V.arakelovMulHeight := by
    exact mul_nonneg
      (pow_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)) _)
      V.arakelovMulHeight_pos.le
  have hcovnn : 0 ≤ ZLattice.covolume (Submodule.span ℤ (Set.range (bE.map e))) :=
    (ZLattice.covolume_pos _ MeasureTheory.volume).le
  rw [← Real.sqrt_sq hcovnn, hsq2, Real.sqrt_sq hnn]

open scoped Classical in
private theorem exists_lattice_basis (V : Submodule K (ι → K)) :
    ∃ b : Basis (Fin (finrank ℚ K) × Fin (finrank K V)) ℝ ↥V.mixedSpan,
      V.mixedLattice = Submodule.span ℤ (Set.range b) ∧
      ZLattice.covolume (Submodule.span ℤ (Set.range b))
        = ((2 : ℝ)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K
            * √|NumberField.discr K|) ^ finrank K V * V.arakelovMulHeight := by
  obtain ⟨y, 𝔞, hy, h𝔞, hyM, hchar⟩ := V.exists_pseudoBasis_integerPoints
  have hle : Submodule.span K (Set.range y) ≤ V :=
    Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (hyM i).1)
  have hrk : finrank K ↥(Submodule.span K (Set.range y)) = finrank K V := by
    rw [finrank_span_eq_card hy, Fintype.card_fin]
  exact covolume_of_data y 𝔞 hy h𝔞 hchar hyM (Submodule.eq_of_le_of_finrank_eq hle hrk)

section Finiteness

omit [Fintype ι]

variable [Finite ι]

open scoped Classical in
theorem Submodule.mixedLattice_eq_span (V : Submodule K (ι → K)) :
    ∃ b : Basis (Fin (finrank ℚ K) × Fin (finrank K V)) ℝ ↥V.mixedSpan,
      V.mixedLattice = Submodule.span ℤ (Set.range b) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨b, hL, -⟩ := exists_lattice_basis V
  exact ⟨b, hL⟩

open scoped Classical in
instance instDiscreteTopologyMixedLattice (V : Submodule K (ι → K)) :
    DiscreteTopology V.mixedLattice := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨b, hL⟩ := V.mixedLattice_eq_span
  rw [hL]
  infer_instance

open scoped Classical in
instance instIsZLatticeMixedLattice (V : Submodule K (ι → K)) :
    IsZLattice ℝ V.mixedLattice := by
  constructor
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨b, hL⟩ := V.mixedLattice_eq_span
  rw [hL]
  exact ZSpan.span_top b

open scoped Classical in
/-- **The real span of a subspace of `Kⁱ` has dimension `[K : ℚ] · dim V`.** -/
theorem Submodule.finrank_mixedSpan (V : Submodule K (ι → K)) :
    finrank ℝ ↥V.mixedSpan = finrank ℚ K * finrank K V := by
  obtain ⟨b, -⟩ := V.mixedLattice_eq_span
  simpa using finrank_eq_card_basis b

end Finiteness

open scoped Classical in
/-- **The covolume identity over a number field** (Layer 4.3; W. M. Schmidt, "On heights of
algebraic subspaces and diophantine approximations", *Annals of Mathematics* **85** (1967),
§3, Theorem 1). The lattice of integral points of a subspace `V ⊆ Kⁱ` has covolume the covolume
of `𝓞 K` raised to the dimension of `V`, times the Arakelov height of `V`:

```text
covol (V ∩ (𝓞 K)ⁱ) = (2^{-r₂} |discr K|^{1/2}) ^ k · H_Ar(V),
```

with `H_Ar` the height relative to `K`, so that the absolute height enters with the exponent
`[K : ℚ]`. Over `ℚ` every constant is `1` and this is `Submodule.covolume_intLattice`. -/
theorem Submodule.covolume_mixedLattice (V : Submodule K (ι → K)) :
    ZLattice.covolume V.mixedLattice
      = ((2 : ℝ)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K
          * √|NumberField.discr K|) ^ finrank K V * V.arakelovMulHeight := by
  obtain ⟨b, hL, hcov⟩ := exists_lattice_basis V
  rw [hL, hcov]

end Assembly

/-!
### Two readings of integrality

The finite half of the height of an integral tuple, and the membership test for the lattice of
integral points. Both are consumed by the Bombieri–Vaaler milestones of Layer 5, which differ in
their convex body but not in how they read integrality.
-/

namespace NumberField.mixedEmbedding

open Module NumberField NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι]

open scoped Classical in
/-- **The finite places cost nothing for an integral tuple.** The product over the finite places
of the sup norms is the inverse of the absolute norm of the ideal the coordinates generate, which
is a positive integer. -/
theorem finprod_finitePlace_le_one {x : ι → K} (hx : x ≠ 0)
    (hint : ∀ l, ∃ z : 𝓞 K, (z : K) = x l) :
    (∏ᶠ v : FinitePlace K, ⨆ i, v (x i)) ≤ 1 := by
  choose z hz using hint
  have hzne : ∃ i, z i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx (funext fun i ↦ by rw [← hz i, hcon i]; simp)
  have heq : (∏ᶠ v : FinitePlace K, ⨆ i, v (x i))
      = ∏ᶠ v : FinitePlace K, ⨆ i, v ((z i : K)) :=
    finprod_congr fun v ↦ iSup_congr fun i ↦ by rw [hz i]
  rw [heq, NumberField.FinitePlace.finprod_iSup_eq_inv_absNorm hzne]
  have hI : Ideal.span (Set.range z) ≠ (⊥ : Ideal (𝓞 K)) := by
    obtain ⟨i, hi⟩ := hzne
    exact fun h ↦ hi ((Ideal.span_eq_bot.1 h) (z i) ⟨i, rfl⟩)
  have h1 : (1 : ℝ) ≤ (Ideal.absNorm (Ideal.span (Set.range z)) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun h ↦ hI (Ideal.absNorm_eq_zero_iff.1 h))
  rw [inv_le_one_iff₀]
  exact Or.inr h1

omit [Finite ι] in
open scoped Classical in
/-- **Membership in the lattice of integral points**, read in `Kⁱ` rather than in the real
span. -/
theorem mem_mixedLattice_iff (V : Submodule K (ι → K)) {y : ↥V.mixedSpan} :
    y ∈ V.mixedLattice ↔ ∃ z ∈ V.integerPoints, mixedPiEmb K ι z = (y : mixedPi K ι) := by
  rw [Submodule.mixedLattice, Submodule.mem_comap, Submodule.mem_map]
  simp

end NumberField.mixedEmbedding


end

end

end Upstream32

-- Upstream file ArithmeticHeights/MixedBall.lean
section Upstream33
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# The ℓ² body of a number field and the volume of its slices

For a number field `K` and a finite index type `κ`, the euclidean tuple space `mixedPi K κ` of
Layer 4.3 carries the convex body

```text
mixedBall K κ  =  { x : ∀ v | ∞, ‖x_v‖₂ ≤ 1 },
```

the product over the infinite places of the unit balls of the ℓ² norms of the local coordinates.
This file computes the volume of its slice by the real span of a `K`-subspace `V ⊆ Kⁱ`:

```text
vol (mixedBall K ι ∩ V_ℝ)  =  ω_k ^ r₁ · ω_{2k} ^ r₂,      k = dim_K V,
```

`ω_n` the volume of the unit ball of `ℝⁿ`. **At each infinite place the slice of a euclidean ball
by a subspace is a euclidean ball of the smaller dimension**, which is why Layer 5.3 needs no
slicing inequality — unlike Layer 5.4, whose body is a product of cubes and polydiscs.

## Main definitions

* `NumberField.mixedEmbedding.mixedIndex`: the index type of the standard real coordinates of the
  euclidean tuple space, one block per infinite place.
* `NumberField.mixedEmbedding.toMixedTuple`, `NumberField.mixedEmbedding.mixedPiIsometry`: those
  coordinates, as a linear equivalence and as a linear isometry from a euclidean space.
* `NumberField.mixedEmbedding.realPart`, `NumberField.mixedEmbedding.complexPart`: the local
  coordinate tuple at a real, respectively complex, place.
* `NumberField.mixedEmbedding.mixedBall`: the body itself.
* `NumberField.mixedEmbedding.ofLocal`: the matrix over the mixed space assembled from a family
  of matrices over `ℝ` and `ℂ`, one per infinite place.

## Main results

* `NumberField.mixedEmbedding.volume_mixedBall`: the volume of the body is
  `ω_{#κ} ^ r₁ · ω_{2 #κ} ^ r₂`.
* `NumberField.mixedEmbedding.volume_preimage_mixedBall_mixedSpan`: **the slice bound**, the
  displayed identity above, with the slice measured inside the real span of `V`.
* `Matrix.exists_mul_conjTranspose_eq_one`: **local orthonormalization**, a matrix over `ℝ` or `ℂ`
  with nonzero Gram determinant becomes orthonormal after an invertible row operation.
* `NumberField.mixedEmbedding.exists_ofLocal_eq_mul`: the same over the mixed space, place by
  place, which is what produces an *isometry* onto the real span.
* `MeasureTheory.measurePreserving_uncurry`: a product measure over a product index type is the
  iterated product measure.
* `MeasureTheory.volume_prodSqBall`: the volume of a product of ℓ² unit balls.

## Implementation notes

⚠ **The slice is computed by moving the lattice's ambient space, not by slicing.** A `K`-basis `y`
of `V` gives a map `mixedPiMap Y` of euclidean tuple spaces whose range is the real span of `V`,
but which is not an isometry. Orthonormalizing `Y` *at each infinite place* — `LDL` over `ℝ` and
over `ℂ`, assembled by `ofLocal` — replaces it by `E = M Y` with `E Eᴴ = 1` locally, and then
`mixedPiMap E` is an isometry with the same range, carrying `mixedBall K (Fin k)` onto the slice.
The volume of the slice is therefore the volume of the *whole* body in a smaller tuple space,
where no subspace appears at all.

⚠ **The ranges are compared by dimension, so `M` never has to be inverted.** `E = M Y` gives
`range (mixedPiMap E) ≤ range (mixedPiMap Y)` for free, both maps are injective, and the real span
of `V` sits inside the second range because every element of `V` is a `K`-combination of the `y`'s.
All three subspaces have dimension `[K : ℚ] · k`, so all three coincide.

⚠ **The volume of the body is a product measure computation in coordinates.** The standard real
coordinates identify `mixedPi K κ` isometrically with `EuclideanSpace ℝ (mixedIndex K κ)`, and the
body becomes a product over the places of ℓ² unit balls in `κ`, respectively `κ ⊕ κ`, coordinates.
Turning that into `∏` of volumes needs the currying `Measure.pi (fun _ : α × β ↦ μ) =
Measure.pi (fun _ : α ↦ Measure.pi fun _ : β ↦ μ)`, which Mathlib has for sums of index types but
not for products; `MeasureTheory.measurePreserving_uncurry` supplies it.

⚠ **`Matrix.PosSemidef` has no square root in Mathlib**, so the local orthonormalization goes
through the `LDL` decomposition: `L S Lᴴ` is diagonal with positive entries, and a diagonal matrix
does have a square root. What is needed is only *some* `M` with `M S Mᴴ = 1`, not the symmetric
one.

## References

E. Bombieri and J. D. Vaaler, *On Siegel's lemma*, Invent. Math. **73** (1983), §I.

J. D. Vaaler, "The best constant in Siegel's lemma", *Monatshefte für Mathematik* **140** (2003),
71–89, where the inequality this file's slice bound feeds is quoted as (1.3).

This is Layer 5.3 (infrastructure) of the `ArithmeticHeights` roadmap.
-/

section

namespace NumberField.mixedEmbedding

open Module MeasureTheory NumberField NumberField.InfinitePlace

variable (K : Type*) [Field K] [NumberField K] (κ : Type*)

/-- The index type of the standard real coordinates of the euclidean tuple space. -/
abbrev mixedIndex : Type _ :=
  ({w : InfinitePlace K // IsReal w} × κ) ⊕ ({w : InfinitePlace K // IsComplex w} × (κ ⊕ κ))

/-- Standard real coordinates on the tuples of mixed-space points. -/
def toMixedTuple : (mixedIndex K κ → ℝ) ≃ₗ[ℝ] (κ → mixedSpace K) where
  toFun c := fun j ↦ (fun w ↦ c (.inl (w, j)),
    fun w ↦ ⟨c (.inr (w, .inl j)), c (.inr (w, .inr j))⟩)
  invFun u := Sum.elim (fun p ↦ (u p.2).1 p.1)
    (fun q ↦ Sum.elim (fun j ↦ ((u j).2 q.1).re) (fun j ↦ ((u j).2 q.1).im) q.2)
  map_add' _ _ := rfl
  map_smul' r c := by
    ext j
    · rfl
    · simp [Complex.ext_iff, Complex.real_smul]
  left_inv c := by
    ext idx
    rcases idx with p | ⟨w, j | j⟩ <;> rfl
  right_inv u := by
    ext j
    · rfl
    · rfl

variable {K κ}

open scoped Classical in
theorem mixedTrace_star_mul_toMixedTuple (c c' : mixedIndex K κ → ℝ) (j : κ) :
    mixedTrace K (star ((toMixedTuple K κ c) j) * ((toMixedTuple K κ c') j))
      = (∑ w : {w : InfinitePlace K // IsReal w}, c (.inl (w, j)) * c' (.inl (w, j)))
        + ∑ w : {w : InfinitePlace K // IsComplex w},
            (c (.inr (w, .inl j)) * c' (.inr (w, .inl j))
              + c (.inr (w, .inr j)) * c' (.inr (w, .inr j))) := by
  simp only [mixedTrace, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have h1 : (star ((toMixedTuple K κ) c j) * (toMixedTuple K κ) c' j).2 w
      = (starRingEnd ℂ) ⟨c (.inr (w, .inl j)), c (.inr (w, .inr j))⟩ *
        ⟨c' (.inr (w, .inl j)), c' (.inr (w, .inr j))⟩ := rfl
  rw [h1, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

variable [Fintype κ]

open scoped Classical in
theorem inner_toMixedPi_toMixedTuple (c c' : mixedIndex K κ → ℝ) :
    inner ℝ (toMixedPi K κ (toMixedTuple K κ c)) (toMixedPi K κ (toMixedTuple K κ c'))
      = ∑ idx, c idx * c' idx := by
  rw [inner_toMixedPi]
  simp only [mixedTrace_star_mul_toMixedTuple]
  rw [Finset.sum_add_distrib, Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type]; exact Finset.sum_comm
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Fintype.sum_sum_type, Finset.sum_add_distrib]

variable (K κ)

open scoped Classical in
/-- The standard real coordinates identify the euclidean tuple space with a euclidean space. -/
noncomputable def mixedPiIsometry :
    EuclideanSpace ℝ (mixedIndex K κ) ≃ₗᵢ[ℝ] mixedPi K κ :=
  LinearEquiv.isometryOfInner
    (((WithLp.linearEquiv 2 ℝ (mixedIndex K κ → ℝ)).trans (toMixedTuple K κ)).trans
      (toMixedPi K κ))
    (fun x y ↦ by
      rw [show (((WithLp.linearEquiv 2 ℝ (mixedIndex K κ → ℝ)).trans (toMixedTuple K κ)).trans
            (toMixedPi K κ)) x
          = toMixedPi K κ (toMixedTuple K κ (WithLp.ofLp x)) from rfl,
        show (((WithLp.linearEquiv 2 ℝ (mixedIndex K κ → ℝ)).trans (toMixedTuple K κ)).trans
            (toMixedPi K κ)) y
          = toMixedPi K κ (toMixedTuple K κ (WithLp.ofLp y)) from rfl,
        inner_toMixedPi_toMixedTuple, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change WithLp.ofLp x i * WithLp.ofLp y i = inner ℝ (WithLp.ofLp x i) (WithLp.ofLp y i)
        rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm])

open scoped Classical in
@[simp] theorem mixedPiIsometry_apply (c : EuclideanSpace ℝ (mixedIndex K κ)) :
    mixedPiIsometry K κ c = toMixedPi K κ (toMixedTuple K κ (WithLp.ofLp c)) := rfl

open scoped Classical in
theorem measurePreserving_mixedPiIsometry :
    MeasurePreserving (mixedPiIsometry K κ) :=
  LinearIsometryEquiv.measurePreserving _

end NumberField.mixedEmbedding

namespace MeasureTheory

/-- The product measure over a product index type is the iterated product measure. -/
theorem measurePreserving_uncurry {α β X : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (fun f : α → β → X ↦ fun p : α × β ↦ f p.1 p.2)
      (Measure.pi fun _ : α ↦ Measure.pi fun _ : β ↦ μ) (Measure.pi fun _ : α × β ↦ μ) := by
  have hmeas : Measurable (fun f : α → β → X ↦ fun p : α × β ↦ f p.1 p.2) := by
    apply Measurable.of_eval
    intro p
    exact (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  refine ⟨hmeas, ?_⟩
  refine (Measure.pi_eq fun t ht ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi ht)]
  have hpre : (fun f : α → β → X ↦ fun p : α × β ↦ f p.1 p.2) ⁻¹' (Set.univ.pi t)
      = Set.univ.pi fun a ↦ Set.univ.pi fun b ↦ t (a, b) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_univ_pi, Prod.forall]
  rw [hpre, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [Fintype.prod_prod_type]

end MeasureTheory

namespace MeasureTheory

open Metric

theorem EuclideanSpace.sq_norm_toLp {α : Type*} [Fintype α] (a : α → ℝ) :
    ‖(WithLp.toLp 2 a : EuclideanSpace ℝ α)‖ ^ 2 = ∑ j, a j ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]

theorem EuclideanSpace.sq_norm_toLp_complex {α : Type*} [Fintype α] (z : α → ℂ) :
    ‖(WithLp.toLp 2 z : EuclideanSpace ℂ α)‖ ^ 2 = ∑ j, Complex.normSq (z j) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Complex.sq_norm]

theorem volume_closedBall_euclideanSpace (α : Type*) [Fintype α] :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ α) 1)
      = ENNReal.ofReal (unitBallVolume (Fintype.card α)) := by
  have h1 : volume (Metric.closedBall (0 : EuclideanSpace ℝ α) 1)
      = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (Fintype.card α))) 1) := by
    rcases isEmpty_or_nonempty α with h | h
    · have hc : Fintype.card α = 0 := Fintype.card_eq_zero
      have he : IsEmpty (Fin (Fintype.card α)) := by rw [hc]; infer_instance
      rw [show (Metric.closedBall (0 : EuclideanSpace ℝ α) 1) = Set.univ from
          Set.eq_univ_of_forall fun x ↦ by simp [Subsingleton.elim x 0],
        show (Metric.ball (0 : EuclideanSpace ℝ (Fin (Fintype.card α))) 1) = Set.univ from
          Set.eq_univ_of_forall fun x ↦ by simp [Subsingleton.elim x 0]]
      rw [volume_euclideanSpace_eq_dirac, volume_euclideanSpace_eq_dirac]
      simp
    · have hne : Nonempty (Fin (Fintype.card α)) := by
        rw [← Fintype.card_pos_iff] at h ⊢
        simpa using h
      rw [EuclideanSpace.volume_closedBall, EuclideanSpace.volume_ball, Fintype.card_fin]
  rw [h1, unitBallVolume, ENNReal.ofReal_toReal measure_ball_lt_top.ne]

theorem volume_sqBall (α : Type*) [Fintype α] :
    volume {a : α → ℝ | ∑ j, a j ^ 2 ≤ 1} = ENNReal.ofReal (unitBallVolume (Fintype.card α)) := by
  have hpre : {a : α → ℝ | ∑ j, a j ^ 2 ≤ 1}
      = (WithLp.toLp 2 : (α → ℝ) → EuclideanSpace ℝ α) ⁻¹' (Metric.closedBall 0 1) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_closedBall_zero_iff,
      EuclideanSpace.norm_eq]
    rw [show (1 : ℝ) = Real.sqrt 1 by simp, Real.sqrt_le_sqrt_iff (by positivity)]
    simp [sq_abs]
  rw [hpre, (PiLp.volume_preserving_toLp α).measure_preimage
      measurableSet_closedBall.nullMeasurableSet, volume_closedBall_euclideanSpace]

theorem measurableSet_prodSqBall {ι α : Type*} [Finite ι] [Fintype α] :
    MeasurableSet {a : ι × α → ℝ | ∀ i, ∑ j, a (i, j) ^ 2 ≤ 1} := by
  have h : {a : ι × α → ℝ | ∀ i, ∑ j, a (i, j) ^ 2 ≤ 1}
      = ⋂ i : ι, {a : ι × α → ℝ | ∑ j, a (i, j) ^ 2 ≤ 1} := by ext a; simp
  rw [h]
  exact MeasurableSet.iInter fun i ↦ (isClosed_le (by fun_prop) continuous_const).measurableSet

/-- The volume of a product over `ι` of ℓ² unit balls in `α` coordinates. -/
theorem volume_prodSqBall {ι α : Type*} [Fintype ι] [Fintype α] :
    volume {a : ι × α → ℝ | ∀ i, ∑ j, a (i, j) ^ 2 ≤ 1}
      = ENNReal.ofReal (unitBallVolume (Fintype.card α)) ^ Fintype.card ι := by
  have hmp := MeasureTheory.measurePreserving_uncurry (α := ι) (β := α) (volume : Measure ℝ)
  have hpre : (fun f : ι → α → ℝ ↦ fun p : ι × α ↦ f p.1 p.2) ⁻¹'
      {a : ι × α → ℝ | ∀ i, ∑ j, a (i, j) ^ 2 ≤ 1}
      = Set.univ.pi fun _ : ι ↦ {a : α → ℝ | ∑ j, a j ^ 2 ≤ 1} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
  rw [volume_pi, ← hmp.measure_preimage measurableSet_prodSqBall.nullMeasurableSet,
    hpre, Measure.pi_pi]
  simp only [← volume_pi, volume_sqBall, Finset.prod_const, Finset.card_univ]

end MeasureTheory

namespace NumberField.mixedEmbedding

open Module MeasureTheory NumberField NumberField.InfinitePlace
open scoped Pointwise

variable (K : Type*) [Field K] [NumberField K] (κ : Type*) [Fintype κ]

open scoped Classical in
/-- The tuple of coordinates of a point of the euclidean tuple space at a real place. -/
noncomputable def realPart (w : {w : InfinitePlace K // IsReal w}) :
    mixedPi K κ →ₗ[ℝ] EuclideanSpace ℝ κ where
  toFun x := WithLp.toLp 2 (fun j ↦ (((toMixedPi K κ).symm x) j).1 w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open scoped Classical in
/-- The tuple of coordinates of a point of the euclidean tuple space at a complex place. -/
noncomputable def complexPart (w : {w : InfinitePlace K // IsComplex w}) :
    mixedPi K κ →ₗ[ℝ] EuclideanSpace ℂ κ where
  toFun x := WithLp.toLp 2 (fun j ↦ (((toMixedPi K κ).symm x) j).2 w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype κ] in
open scoped Classical in
theorem realPart_apply (w : {w : InfinitePlace K // IsReal w}) (x : mixedPi K κ) :
    realPart K κ w x = WithLp.toLp 2 (fun j ↦ (((toMixedPi K κ).symm x) j).1 w) := rfl

omit [Fintype κ] in
open scoped Classical in
theorem complexPart_apply (w : {w : InfinitePlace K // IsComplex w}) (x : mixedPi K κ) :
    complexPart K κ w x = WithLp.toLp 2 (fun j ↦ (((toMixedPi K κ).symm x) j).2 w) := rfl

open scoped Classical in
/-- **The convex body of Layer 5.3**: the product over the infinite places of the unit balls of
the ℓ² norms of the local coordinates. -/
noncomputable def mixedBall : Set (mixedPi K κ) :=
  (⋂ w : {w : InfinitePlace K // IsReal w}, realPart K κ w ⁻¹' Metric.closedBall 0 1) ∩
    ⋂ w : {w : InfinitePlace K // IsComplex w}, complexPart K κ w ⁻¹' Metric.closedBall 0 1

variable {K κ}

open scoped Classical in
theorem mem_mixedBall {x : mixedPi K κ} :
    x ∈ mixedBall K κ ↔ (∀ w, ‖realPart K κ w x‖ ≤ 1) ∧ (∀ w, ‖complexPart K κ w x‖ ≤ 1) := by
  simp [mixedBall]

open scoped Classical in
theorem mem_smul_mixedBall {r : ℝ} (hr : 0 < r) {x : mixedPi K κ} :
    x ∈ r • mixedBall K κ ↔ (∀ w, ‖realPart K κ w x‖ ≤ r) ∧ (∀ w, ‖complexPart K κ w x‖ ≤ r) := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_mixedBall]
  simp only [map_smul, _root_.norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr,
    inv_mul_le_iff₀ hr, mul_one]

open scoped Classical in
theorem convex_mixedBall : Convex ℝ (mixedBall K κ) := by
  refine Convex.inter (convex_iInter fun w ↦ ?_) (convex_iInter fun w ↦ ?_)
  · exact (convex_closedBall _ _).linear_preimage (realPart K κ w)
  · exact (convex_closedBall _ _).linear_preimage (complexPart K κ w)

open scoped Classical in
theorem neg_mem_mixedBall {x : mixedPi K κ} (hx : x ∈ mixedBall K κ) :
    -x ∈ mixedBall K κ := by
  rw [mem_mixedBall] at hx ⊢
  simpa using hx


open scoped Classical in
theorem realPart_mixedPiIsometry (w : {w : InfinitePlace K // IsReal w})
    (c : EuclideanSpace ℝ (mixedIndex K κ)) :
    realPart K κ w (mixedPiIsometry K κ c)
      = WithLp.toLp 2 (fun j ↦ WithLp.ofLp c (.inl (w, j))) := rfl

open scoped Classical in
theorem complexPart_mixedPiIsometry (w : {w : InfinitePlace K // IsComplex w})
    (c : EuclideanSpace ℝ (mixedIndex K κ)) :
    complexPart K κ w (mixedPiIsometry K κ c)
      = WithLp.toLp 2 (fun j ↦ (⟨WithLp.ofLp c (.inr (w, .inl j)),
          WithLp.ofLp c (.inr (w, .inr j))⟩ : ℂ)) := rfl

open scoped Classical in
theorem norm_sq_mixedPi (x : mixedPi K κ) :
    ‖x‖ ^ 2 = (∑ w, ‖realPart K κ w x‖ ^ 2) + ∑ w, ‖complexPart K κ w x‖ ^ 2 := by
  obtain ⟨c, rfl⟩ := (mixedPiIsometry K κ).surjective x
  rw [(mixedPiIsometry K κ).norm_map]
  rw [show ‖c‖ ^ 2 = ∑ idx, (WithLp.ofLp c idx) ^ 2 by
    rw [← EuclideanSpace.sq_norm_toLp (WithLp.ofLp c), WithLp.toLp_ofLp]]
  simp only [realPart_mixedPiIsometry, complexPart_mixedPiIsometry,
    EuclideanSpace.sq_norm_toLp, EuclideanSpace.sq_norm_toLp_complex, Complex.normSq_mk]
  rw [Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

open scoped Classical in
theorem isClosed_mixedBall : IsClosed (mixedBall K κ) := by
  refine IsClosed.inter (isClosed_iInter fun w ↦ ?_) (isClosed_iInter fun w ↦ ?_)
  · exact Metric.isClosed_closedBall.preimage (realPart K κ w).continuous_of_finiteDimensional
  · exact Metric.isClosed_closedBall.preimage (complexPart K κ w).continuous_of_finiteDimensional

open scoped Classical in
theorem isBounded_mixedBall : Bornology.IsBounded (mixedBall K κ) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨(nrRealPlaces K : ℝ) + nrComplexPlaces K + 1, fun x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  rw [mem_mixedBall] at hx
  have hb : ‖x‖ ^ 2 ≤ (nrRealPlaces K : ℝ) + nrComplexPlaces K := by
    rw [norm_sq_mixedPi]
    gcongr with w _ w _
    · calc ∑ w, ‖realPart K κ w x‖ ^ 2 ≤ ∑ _w : {w : InfinitePlace K // IsReal w}, (1 : ℝ) :=
            Finset.sum_le_sum fun w _ ↦ by
              exact pow_le_one₀ (norm_nonneg _) (hx.1 w)
        _ = (nrRealPlaces K : ℝ) := by simp [nrRealPlaces]
    · calc ∑ w, ‖complexPart K κ w x‖ ^ 2 ≤ ∑ _w : {w : InfinitePlace K // IsComplex w}, (1 : ℝ) :=
            Finset.sum_le_sum fun w _ ↦ by
              exact pow_le_one₀ (norm_nonneg _) (hx.2 w)
        _ = (nrComplexPlaces K : ℝ) := by simp [nrComplexPlaces]
  nlinarith [norm_nonneg x, hb, Nat.cast_nonneg (α := ℝ) (nrRealPlaces K),
    Nat.cast_nonneg (α := ℝ) (nrComplexPlaces K)]

open scoped Classical in
theorem interior_mixedBall_nonempty : (interior (mixedBall K κ)).Nonempty := by
  refine ⟨0, ?_⟩
  rw [mem_interior_iff_mem_nhds]
  refine Filter.inter_mem (Filter.iInter_mem.2 fun w ↦ ?_) (Filter.iInter_mem.2 fun w ↦ ?_)
  · refine (realPart K κ w).continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds ?_
    rw [map_zero]
    exact Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ κ) one_pos
  · refine (complexPart K κ w).continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds ?_
    rw [map_zero]
    exact Metric.closedBall_mem_nhds (0 : EuclideanSpace ℂ κ) one_pos

open scoped Classical in
theorem norm_realPart_le_one_iff (w : {w : InfinitePlace K // IsReal w})
    (c : mixedIndex K κ → ℝ) :
    ‖realPart K κ w (mixedPiIsometry K κ (WithLp.toLp 2 c))‖ ≤ 1
      ↔ ∑ j, c (.inl (w, j)) ^ 2 ≤ 1 := by
  rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) (two_ne_zero), realPart_mixedPiIsometry,
    EuclideanSpace.sq_norm_toLp]

open scoped Classical in
theorem norm_complexPart_le_one_iff (w : {w : InfinitePlace K // IsComplex w})
    (c : mixedIndex K κ → ℝ) :
    ‖complexPart K κ w (mixedPiIsometry K κ (WithLp.toLp 2 c))‖ ≤ 1
      ↔ ∑ p : κ ⊕ κ, c (.inr (w, p)) ^ 2 ≤ 1 := by
  rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) (two_ne_zero), complexPart_mixedPiIsometry,
    EuclideanSpace.sq_norm_toLp_complex, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Iff.of_eq (congrArg (· ≤ 1) (Finset.sum_congr rfl fun j _ ↦ ?_))
  rw [Complex.normSq_mk]
  ring

open scoped Classical in
/-- **The volume of the body of Layer 5.3**: the product over the infinite places of the volumes
of the unit balls, `ω_k` at a real place and `ω_{2k}` at a complex one. -/
theorem volume_mixedBall :
    volume (mixedBall K κ)
      = ENNReal.ofReal (unitBallVolume (Fintype.card κ)) ^ nrRealPlaces K
        * ENNReal.ofReal (unitBallVolume (2 * Fintype.card κ)) ^ nrComplexPlaces K := by
  set A : Set (({w : InfinitePlace K // IsReal w} × κ) → ℝ) :=
    {a | ∀ w, ∑ j, a (w, j) ^ 2 ≤ 1} with hAdef
  set B : Set (({w : InfinitePlace K // IsComplex w} × (κ ⊕ κ)) → ℝ) :=
    {b | ∀ w, ∑ p, b (w, p) ^ 2 ≤ 1} with hBdef
  have hmp : MeasurePreserving
      (fun c : mixedIndex K κ → ℝ ↦ mixedPiIsometry K κ (WithLp.toLp 2 c)) :=
    (measurePreserving_mixedPiIsometry K κ).comp (PiLp.volume_preserving_toLp _)
  have hpre : (fun c : mixedIndex K κ → ℝ ↦ mixedPiIsometry K κ (WithLp.toLp 2 c)) ⁻¹'
      mixedBall K κ
      = (MeasurableEquiv.sumPiEquivProdPi (fun _ : mixedIndex K κ ↦ ℝ)) ⁻¹' (A ×ˢ B) := by
    ext c
    simp only [Set.mem_preimage, mem_mixedBall, norm_realPart_le_one_iff,
      norm_complexPart_le_one_iff, Set.mem_prod, hAdef, hBdef, Set.mem_ofPred_eq]
    rfl
  have hsum := measurePreserving_sumPiEquivProdPi (fun _ : mixedIndex K κ ↦ (volume : Measure ℝ))
  have hstep := hsum.measure_preimage
    ((measurableSet_prodSqBall.prod measurableSet_prodSqBall).nullMeasurableSet)
  rw [← hmp.measure_preimage isClosed_mixedBall.measurableSet.nullMeasurableSet, hpre, volume_pi,
    hstep, Measure.prod_prod, ← volume_pi, ← volume_pi, volume_prodSqBall,
    volume_prodSqBall, Fintype.card_sum, two_mul]

end NumberField.mixedEmbedding

namespace Matrix

open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} {ι : Type*} [Fintype ι]

theorem vecMul_injective_of_det_gram_ne_zero (Y : Matrix (Fin k) ι 𝕜)
    (hY : (Y * Yᴴ).det ≠ 0) : Function.Injective (fun v ↦ v ᵥ* Y) := by
  intro a b hab
  simp only at hab
  have h : (a - b) ᵥ* Y = 0 := by rw [sub_vecMul, hab, sub_self]
  have h2 : (Y * Yᴴ)ᵀ *ᵥ (a - b) = (Y * Yᴴ)ᵀ *ᵥ 0 := by
    rw [mulVec_transpose, ← vecMul_vecMul, h, zero_vecMul, mulVec_zero]
  have hdet : ((Y * Yᴴ)ᵀ).det ≠ 0 := by rwa [det_transpose]
  exact sub_eq_zero.1 (Matrix.mulVec_injective_of_det_ne_zero hdet h2)

theorem posDef_mul_conjTranspose_self (Y : Matrix (Fin k) ι 𝕜) (hY : (Y * Yᴴ).det ≠ 0) :
    (Y * Yᴴ).PosDef :=
  Matrix.PosDef.mul_conjTranspose_self Y (vecMul_injective_of_det_gram_ne_zero Y hY)

/-- **Local orthonormalization.** A matrix whose rows are independent — equivalently, whose Gram
determinant is nonzero — becomes orthonormal after an invertible row operation. -/
theorem exists_mul_conjTranspose_eq_one (Y : Matrix (Fin k) ι 𝕜) (hY : (Y * Yᴴ).det ≠ 0) :
    ∃ M : Matrix (Fin k) (Fin k) 𝕜, M.det ≠ 0 ∧ (M * Y) * (M * Y)ᴴ = 1 := by
  classical
  have hPD : (Y * Yᴴ).PosDef := posDef_mul_conjTranspose_self Y hY
  set L := LDL.lowerInv hPD with hL
  have hLinv : Invertible L := LDL.invertibleLowerInv hPD
  have hdiag : LDL.diag hPD = L * (Y * Yᴴ) * Lᴴ := LDL.diag_eq_lowerInv_conj hPD
  have hLvec : Function.Injective (fun v ↦ v ᵥ* L) := by
    intro a b hab
    simp only at hab
    have : (a - b) ᵥ* L = 0 := by rw [sub_vecMul, hab, sub_self]
    have h2 : Lᵀ *ᵥ (a - b) = Lᵀ *ᵥ 0 := by rw [mulVec_transpose, this, mulVec_zero]
    have hdet : (Lᵀ).det ≠ 0 := by
      rw [det_transpose]
      exact (isUnit_iff_ne_zero).1 (isUnit_det_of_invertible L)
    exact sub_eq_zero.1 (Matrix.mulVec_injective_of_det_ne_zero hdet h2)
  have hDPD : (LDL.diag hPD).PosDef := by
    rw [hdiag]; exact hPD.mul_mul_conjTranspose_same hLvec
  have hd : ∀ i, 0 < LDL.diagEntries hPD i := Matrix.posDef_diagonal_iff.1 hDPD
  set r : Fin k → ℝ := fun i ↦ RCLike.re (LDL.diagEntries hPD i) with hr
  have hrpos : ∀ i, 0 < r i := fun i ↦ (RCLike.pos_iff.1 (hd i)).1
  have hdr : ∀ i, LDL.diagEntries hPD i = ((r i : ℝ) : 𝕜) := by
    intro i
    have := (RCLike.pos_iff.1 (hd i)).2
    exact (RCLike.ext (by simp [hr]) (by simp [this])).symm
  set D : Matrix (Fin k) (Fin k) 𝕜 := diagonal (fun i ↦ ((Real.sqrt (r i))⁻¹ : ℝ)) with hD
  refine ⟨D * L, ?_, ?_⟩
  · rw [det_mul, det_diagonal]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ ↦ ?_)
      ((isUnit_iff_ne_zero).1 (isUnit_det_of_invertible L))
    simp only [ne_eq, RCLike.ofReal_eq_zero, inv_eq_zero]
    exact (Real.sqrt_pos.2 (hrpos i)).ne'
  · have hstep : (D * L) * Y * ((D * L) * Y)ᴴ = D * (L * (Y * Yᴴ) * Lᴴ) * Dᴴ := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [hstep, ← hdiag, LDL.diag, hD, diagonal_conjTranspose, diagonal_mul_diagonal,
      diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg _ (funext fun i ↦ ?_)
    simp only [Pi.star_apply, RCLike.star_def, RCLike.conj_ofReal, hdr i]
    rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
    norm_cast
    field_simp
    rw [Real.sq_sqrt (hrpos i).le, div_self (hrpos i).ne']

/-- The ℓ² norm of a combination of the rows of an orthonormal matrix is the ℓ² norm of the
coefficients. -/
theorem sum_norm_sq_mulVec (B : Matrix (Fin k) ι 𝕜) (hB : B * Bᴴ = 1) (a : Fin k → 𝕜) :
    ∑ j, ‖∑ l, B l j * a l‖ ^ 2 = ∑ l, ‖a l‖ ^ 2 := by
  have hδ : ∀ l l' : Fin k, (∑ j, B l j * (starRingEnd 𝕜) (B l' j)) = if l = l' then 1 else 0 := by
    intro l l'
    have h := congrFun (congrFun hB l) l'
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ ↦ rfl
  have main : ∀ j : ι, ((‖∑ l, B l j * a l‖ ^ 2 : ℝ) : 𝕜)
      = ∑ l, ∑ l', (B l j * (starRingEnd 𝕜) (B l' j)) * (a l * (starRingEnd 𝕜) (a l')) := by
    intro j
    rw [RCLike.ofReal_pow, ← RCLike.mul_conj, map_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦ by
      rw [map_mul]; ring
  have hcast : ((∑ j, ‖∑ l, B l j * a l‖ ^ 2 : ℝ) : 𝕜) = ((∑ l, ‖a l‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.ofReal_sum, RCLike.ofReal_sum]
    simp only [main]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm, RCLike.ofReal_pow, ← RCLike.mul_conj]
    calc ∑ l', ∑ j, (B l j * (starRingEnd 𝕜) (B l' j)) * (a l * (starRingEnd 𝕜) (a l'))
        = ∑ l', (∑ j, B l j * (starRingEnd 𝕜) (B l' j)) * (a l * (starRingEnd 𝕜) (a l')) :=
          Finset.sum_congr rfl fun l' _ ↦ (Finset.sum_mul _ _ _).symm
      _ = a l * (starRingEnd 𝕜) (a l) := by
          rw [Finset.sum_eq_single l]
          · simp [hδ l l]
          · intro l' _ hne
            simp [hδ l l', Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ l) h
  exact_mod_cast hcast

end Matrix

namespace NumberField.mixedEmbedding

open Module MeasureTheory NumberField NumberField.InfinitePlace Matrix

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] {k : ℕ}

omit [Fintype ι] in
open scoped Classical in
theorem symm_mixedPiMap (Y : Matrix (Fin k) ι (mixedSpace K)) (u : mixedPi K (Fin k)) :
    (toMixedPi K ι).symm (mixedPiMap Y u) = Yᵀ *ᵥ ((toMixedPi K (Fin k)).symm u) := by
  rw [mixedPiMap]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.coe_restrictScalars, Matrix.toLin'_apply]
  exact (toMixedPi K ι).symm_apply_apply _

variable (K ι k) in
open scoped Classical in
/-- The matrix over the mixed space assembled from a family of local matrices. -/
def ofLocal (A : {w : InfinitePlace K // IsReal w} → Matrix (Fin k) ι ℝ)
    (B : {w : InfinitePlace K // IsComplex w} → Matrix (Fin k) ι ℂ) :
    Matrix (Fin k) ι (mixedSpace K) :=
  Matrix.of fun l j ↦ (fun w ↦ A w l j, fun w ↦ B w l j)

omit [Fintype ι] in
open scoped Classical in
theorem realPart_mixedPiMap (A : {w : InfinitePlace K // IsReal w} → Matrix (Fin k) ι ℝ)
    (B : {w : InfinitePlace K // IsComplex w} → Matrix (Fin k) ι ℂ)
    (w : {w : InfinitePlace K // IsReal w}) (u : mixedPi K (Fin k)) :
    realPart K ι w (mixedPiMap (ofLocal K ι k A B) u)
      = WithLp.toLp 2 (fun j ↦ ∑ l, A w l j * ((toMixedPi K (Fin k)).symm u l).1 w) := by
  rw [realPart_apply, symm_mixedPiMap]
  congr 1
  funext j
  simp [Matrix.mulVec, dotProduct, ofLocal, Prod.fst_sum, Finset.sum_apply]

omit [Fintype ι] in
open scoped Classical in
theorem complexPart_mixedPiMap (A : {w : InfinitePlace K // IsReal w} → Matrix (Fin k) ι ℝ)
    (B : {w : InfinitePlace K // IsComplex w} → Matrix (Fin k) ι ℂ)
    (w : {w : InfinitePlace K // IsComplex w}) (u : mixedPi K (Fin k)) :
    complexPart K ι w (mixedPiMap (ofLocal K ι k A B) u)
      = WithLp.toLp 2 (fun j ↦ ∑ l, B w l j * ((toMixedPi K (Fin k)).symm u l).2 w) := by
  rw [complexPart_apply, symm_mixedPiMap]
  congr 1
  funext j
  simp [Matrix.mulVec, dotProduct, ofLocal, Prod.snd_sum, Finset.sum_apply]

open scoped Classical in
theorem norm_realPart_mixedPiMap
    {A : {w : InfinitePlace K // IsReal w} → Matrix (Fin k) ι ℝ}
    {B : {w : InfinitePlace K // IsComplex w} → Matrix (Fin k) ι ℂ}
    (hA : ∀ w, A w * (A w)ᴴ = 1) (w : {w : InfinitePlace K // IsReal w})
    (u : mixedPi K (Fin k)) :
    ‖realPart K ι w (mixedPiMap (ofLocal K ι k A B) u)‖ = ‖realPart K (Fin k) w u‖ := by
  have h1 : ‖realPart K ι w (mixedPiMap (ofLocal K ι k A B) u)‖ ^ 2
      = ‖realPart K (Fin k) w u‖ ^ 2 := by
    rw [realPart_mixedPiMap, EuclideanSpace.sq_norm_toLp, realPart_apply,
      EuclideanSpace.sq_norm_toLp]
    have h := sum_norm_sq_mulVec (A w) (hA w) (fun l ↦ ((toMixedPi K (Fin k)).symm u l).1 w)
    simpa only [Real.norm_eq_abs, sq_abs] using h
  rw [← Real.sqrt_sq (norm_nonneg (realPart K ι w (mixedPiMap (ofLocal K ι k A B) u))),
    ← Real.sqrt_sq (norm_nonneg (realPart K (Fin k) w u)), h1]

open scoped Classical in
theorem norm_complexPart_mixedPiMap
    {A : {w : InfinitePlace K // IsReal w} → Matrix (Fin k) ι ℝ}
    {B : {w : InfinitePlace K // IsComplex w} → Matrix (Fin k) ι ℂ}
    (hB : ∀ w, B w * (B w)ᴴ = 1) (w : {w : InfinitePlace K // IsComplex w})
    (u : mixedPi K (Fin k)) :
    ‖complexPart K ι w (mixedPiMap (ofLocal K ι k A B) u)‖ = ‖complexPart K (Fin k) w u‖ := by
  have h1 : ‖complexPart K ι w (mixedPiMap (ofLocal K ι k A B) u)‖ ^ 2
      = ‖complexPart K (Fin k) w u‖ ^ 2 := by
    rw [complexPart_mixedPiMap, EuclideanSpace.sq_norm_toLp_complex, complexPart_apply,
      EuclideanSpace.sq_norm_toLp_complex]
    have h := sum_norm_sq_mulVec (B w) (hB w) (fun l ↦ ((toMixedPi K (Fin k)).symm u l).2 w)
    simpa only [Complex.sq_norm] using h
  rw [← Real.sqrt_sq (norm_nonneg (complexPart K ι w (mixedPiMap (ofLocal K ι k A B) u))),
    ← Real.sqrt_sq (norm_nonneg (complexPart K (Fin k) w u)), h1]

open scoped Classical in
/-- **The map attached to a place-wise orthonormal matrix is an isometry.** -/
theorem norm_mixedPiMap_ofLocal
    {A : {w : InfinitePlace K // IsReal w} → Matrix (Fin k) ι ℝ}
    {B : {w : InfinitePlace K // IsComplex w} → Matrix (Fin k) ι ℂ}
    (hA : ∀ w, A w * (A w)ᴴ = 1) (hB : ∀ w, B w * (B w)ᴴ = 1) (u : mixedPi K (Fin k)) :
    ‖mixedPiMap (ofLocal K ι k A B) u‖ = ‖u‖ := by
  have h1 : ‖mixedPiMap (ofLocal K ι k A B) u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_mixedPi, norm_sq_mixedPi]
    congr 1
    · exact Finset.sum_congr rfl fun w _ ↦ by rw [norm_realPart_mixedPiMap hA]
    · exact Finset.sum_congr rfl fun w _ ↦ by rw [norm_complexPart_mixedPiMap hB]
  rw [← Real.sqrt_sq (norm_nonneg (mixedPiMap (ofLocal K ι k A B) u)),
    ← Real.sqrt_sq (norm_nonneg u), h1]

open scoped Classical in
/-- **The body is carried to the body.** -/
theorem preimage_mixedBall_mixedPiMap
    {A : {w : InfinitePlace K // IsReal w} → Matrix (Fin k) ι ℝ}
    {B : {w : InfinitePlace K // IsComplex w} → Matrix (Fin k) ι ℂ}
    (hA : ∀ w, A w * (A w)ᴴ = 1) (hB : ∀ w, B w * (B w)ᴴ = 1) :
    (mixedPiMap (ofLocal K ι k A B)) ⁻¹' mixedBall K ι = mixedBall K (Fin k) := by
  ext u
  simp only [Set.mem_preimage, mem_mixedBall, norm_realPart_mixedPiMap hA,
    norm_complexPart_mixedPiMap hB]

end NumberField.mixedEmbedding

namespace NumberField.mixedEmbedding

open Module MeasureTheory NumberField NumberField.InfinitePlace Matrix

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] {k : ℕ}

open scoped Classical in
/-- Evaluation of the mixed space at a real place. -/
def evalReal (K : Type*) [Field K]
    (w : {w : InfinitePlace K // IsReal w}) : mixedSpace K →+* ℝ :=
  (Pi.evalRingHom _ w).comp (RingHom.fst _ _)

open scoped Classical in
/-- Evaluation of the mixed space at a complex place. -/
def evalComplex (K : Type*) [Field K]
    (w : {w : InfinitePlace K // IsComplex w}) : mixedSpace K →+* ℂ :=
  (Pi.evalRingHom _ w).comp (RingHom.snd _ _)

omit [NumberField K] in
open scoped Classical in
@[simp] theorem evalReal_apply (w : {w : InfinitePlace K // IsReal w}) (z : mixedSpace K) :
    evalReal K w z = z.1 w := rfl

omit [NumberField K] in
open scoped Classical in
@[simp] theorem evalComplex_apply (w : {w : InfinitePlace K // IsComplex w}) (z : mixedSpace K) :
    evalComplex K w z = z.2 w := rfl

omit [Fintype ι] [NumberField K] in
open scoped Classical in
theorem map_conjTranspose_evalReal (w : {w : InfinitePlace K // IsReal w})
    (Z : Matrix (Fin k) ι (mixedSpace K)) :
    (Zᴴ).map (evalReal K w) = ((Z.map (evalReal K w))ᴴ) := by
  ext j l
  simp [Matrix.conjTranspose_apply]

omit [Fintype ι] [NumberField K] in
open scoped Classical in
theorem map_conjTranspose_evalComplex (w : {w : InfinitePlace K // IsComplex w})
    (Z : Matrix (Fin k) ι (mixedSpace K)) :
    (Zᴴ).map (evalComplex K w) = ((Z.map (evalComplex K w))ᴴ) := by
  ext j l
  simp [Matrix.conjTranspose_apply]

omit [NumberField K] in
open scoped Classical in
theorem det_gram_evalReal (w : {w : InfinitePlace K // IsReal w})
    (Z : Matrix (Fin k) ι (mixedSpace K)) :
    ((Z * Zᴴ).det).1 w
      = ((Z.map (evalReal K w)) * (Z.map (evalReal K w))ᴴ).det := by
  have h := RingHom.map_det (evalReal K w) (Z * Zᴴ)
  rw [evalReal_apply] at h
  rw [h]
  congr 1
  rw [RingHom.mapMatrix_apply, Matrix.map_mul, map_conjTranspose_evalReal]

omit [NumberField K] in
open scoped Classical in
theorem det_gram_evalComplex (w : {w : InfinitePlace K // IsComplex w})
    (Z : Matrix (Fin k) ι (mixedSpace K)) :
    ((Z * Zᴴ).det).2 w
      = ((Z.map (evalComplex K w)) * (Z.map (evalComplex K w))ᴴ).det := by
  have h := RingHom.map_det (evalComplex K w) (Z * Zᴴ)
  rw [evalComplex_apply] at h
  rw [h]
  congr 1
  rw [RingHom.mapMatrix_apply, Matrix.map_mul, map_conjTranspose_evalComplex]

open scoped Classical in
/-- **Place-wise orthonormalization.** A matrix over the mixed space with invertible Gram
endomorphism becomes orthonormal at every infinite place after a row operation over the mixed
space. -/
theorem exists_ofLocal_eq_mul (Z : Matrix (Fin k) ι (mixedSpace K))
    (hZ : LinearMap.det (mixedPiEnd Z) ≠ 0) :
    ∃ (A : {w : InfinitePlace K // IsReal w} → Matrix (Fin k) ι ℝ)
      (B : {w : InfinitePlace K // IsComplex w} → Matrix (Fin k) ι ℂ)
      (M : Matrix (Fin k) (Fin k) (mixedSpace K)),
      (∀ w, A w * (A w)ᴴ = 1) ∧ (∀ w, B w * (B w)ᴴ = 1) ∧ ofLocal K ι k A B = M * Z := by
  rw [det_mixedPiEnd, norm_mixedSpace] at hZ
  have hR : ∀ w : {w : InfinitePlace K // IsReal w},
      (((Z * Zᴴ).det).1 w) ≠ 0 := by
    intro w h
    exact hZ (by rw [Finset.prod_eq_zero (Finset.mem_univ w) h, zero_mul])
  have hC : ∀ w : {w : InfinitePlace K // IsComplex w},
      (((Z * Zᴴ).det).2 w) ≠ 0 := by
    intro w h
    refine hZ ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ w) (by rw [h, map_zero]), mul_zero]
  choose MR hMRdet hMR using fun w : {w : InfinitePlace K // IsReal w} ↦
    exists_mul_conjTranspose_eq_one (Z.map (evalReal K w))
      (by rw [← det_gram_evalReal]; exact hR w)
  choose MC hMCdet hMC using fun w : {w : InfinitePlace K // IsComplex w} ↦
    exists_mul_conjTranspose_eq_one (Z.map (evalComplex K w))
      (by rw [← det_gram_evalComplex]; exact hC w)
  refine ⟨fun w ↦ MR w * Z.map (evalReal K w), fun w ↦ MC w * Z.map (evalComplex K w),
    ofLocal K (Fin k) k MR MC, hMR, hMC, ?_⟩
  ext l j w
  · change (MR w * Z.map (evalReal K w)) l j = ((ofLocal K (Fin k) k MR MC * Z) l j).1 w
    rw [Matrix.mul_apply, Matrix.mul_apply, Prod.fst_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun l' _ ↦ rfl
  · change (MC w * Z.map (evalComplex K w)) l j = ((ofLocal K (Fin k) k MR MC * Z) l j).2 w
    rw [Matrix.mul_apply, Matrix.mul_apply, Prod.snd_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun l' _ ↦ rfl

omit [Fintype ι] in
open scoped Classical in
theorem mixedPiMap_mul (M : Matrix (Fin k) (Fin k) (mixedSpace K))
    (Y : Matrix (Fin k) ι (mixedSpace K)) (u : mixedPi K (Fin k)) :
    mixedPiMap (M * Y) u = mixedPiMap Y (mixedPiMap M u) := by
  refine (toMixedPi K ι).symm.injective ?_
  rw [symm_mixedPiMap, symm_mixedPiMap, symm_mixedPiMap, Matrix.transpose_mul,
    Matrix.mulVec_mulVec]

omit [Fintype ι] in
theorem exists_linearIndependent_span_eq [Finite ι] (V : Submodule K (ι → K)) :
    ∃ y : Fin (finrank K V) → (ι → K), LinearIndependent K y ∧
      Submodule.span K (Set.range y) = V := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine ⟨fun l ↦ ((Module.finBasis K V) l : ι → K), ?_, ?_⟩
  · exact (Module.finBasis K V).linearIndependent.map' V.subtype (by simp)
  · rw [show (Set.range fun l ↦ ((Module.finBasis K V) l : ι → K))
        = V.subtype '' (Set.range (Module.finBasis K V)) by rw [← Set.range_comp]; rfl,
      Submodule.span_image, (Module.finBasis K V).span_eq, Submodule.map_top,
      Submodule.range_subtype]

open scoped Classical in
theorem finrank_mixedPi (n : ℕ) : finrank ℝ (mixedPi K (Fin n)) = n * finrank ℚ K := by
  rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ (∀ _ : Fin n, euclidean.mixedSpace K)),
    Module.finrank_pi_fintype ℝ]
  simp [euclidean.finrank]

open scoped Classical in
/-- **The slice of the body of Layer 5.3 by the real span of a subspace has volume
`ω_k^{r₁} · ω_{2k}^{r₂}`.** At each infinite place the slice of a euclidean ball by a subspace is
a euclidean ball of the smaller dimension, so no slicing inequality is needed. -/
theorem volume_preimage_mixedBall_mixedSpan [LinearOrder ι] (V : Submodule K (ι → K)) :
    volume ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedBall K ι)
      = ENNReal.ofReal (unitBallVolume (finrank K V)) ^ nrRealPlaces K
        * ENNReal.ofReal (unitBallVolume (2 * finrank K V)) ^ nrComplexPlaces K := by
  obtain ⟨y, hy, hspan⟩ := exists_linearIndependent_span_eq V
  have hYdet : LinearMap.det (mixedPiEnd ((Matrix.of y).map (mixedEmbedding K))) ≠ 0 :=
    (NumberField.det_mixedPiEnd_pos hy).ne'
  obtain ⟨A, B, M, hA, hB, hEM⟩ :=
    exists_ofLocal_eq_mul ((Matrix.of y).map (mixedEmbedding K)) hYdet
  have hiso : ∀ u, ‖mixedPiMap (ofLocal K ι (finrank K V) A B) u‖ = ‖u‖ :=
    norm_mixedPiMap_ofLocal hA hB
  have hEinj : Function.Injective (mixedPiMap (ofLocal K ι (finrank K V) A B)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have h := hiso u
    rw [hu, norm_zero] at h
    exact norm_eq_zero.1 h.symm
  have hYinj : Function.Injective (mixedPiMap ((Matrix.of y).map (mixedEmbedding K))) :=
    NumberField.mixedPiMap_injective _ hYdet
  have hsubEY : LinearMap.range (mixedPiMap (ofLocal K ι (finrank K V) A B))
      ≤ LinearMap.range (mixedPiMap ((Matrix.of y).map (mixedEmbedding K))) := by
    rintro _ ⟨u, rfl⟩
    rw [hEM, mixedPiMap_mul]
    exact ⟨_, rfl⟩
  have hsubVY : V.mixedSpan
      ≤ LinearMap.range (mixedPiMap ((Matrix.of y).map (mixedEmbedding K))) := by
    rw [Submodule.mixedSpan, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hspan ▸ hx)
    exact ⟨toMixedPi K (Fin (finrank K V)) (fun l ↦ mixedEmbedding K (c l)),
      NumberField.mixedPiMap_emb y c⟩
  have hdimE : finrank ℝ ↥(LinearMap.range (mixedPiMap (ofLocal K ι (finrank K V) A B)))
      = finrank K V * finrank ℚ K := by
    rw [LinearMap.finrank_range_of_inj hEinj, finrank_mixedPi]
  have hdimY : finrank ℝ ↥(LinearMap.range (mixedPiMap ((Matrix.of y).map (mixedEmbedding K))))
      = finrank K V * finrank ℚ K := by
    rw [LinearMap.finrank_range_of_inj hYinj, finrank_mixedPi]
  have hdimV : finrank ℝ ↥V.mixedSpan = finrank K V * finrank ℚ K := by
    rw [V.finrank_mixedSpan, mul_comm]
  have hrange : LinearMap.range (mixedPiMap (ofLocal K ι (finrank K V) A B)) = V.mixedSpan := by
    rw [Submodule.eq_of_le_of_finrank_eq hsubEY (by rw [hdimE, hdimY]),
      Submodule.eq_of_le_of_finrank_eq hsubVY (by rw [hdimV, hdimY])]
  have hmem : ∀ u, mixedPiMap (ofLocal K ι (finrank K V) A B) u ∈ V.mixedSpan :=
    fun u ↦ hrange ▸ LinearMap.mem_range_self _ u
  have hgbij : Function.Bijective
      ((mixedPiMap (ofLocal K ι (finrank K V) A B)).codRestrict V.mixedSpan hmem) := by
    refine ⟨fun a b hab ↦ hEinj (congrArg Subtype.val hab), ?_⟩
    rintro ⟨z, hz⟩
    rw [← hrange] at hz
    obtain ⟨u, hu⟩ := hz
    exact ⟨u, Subtype.ext hu⟩
  let Φ : mixedPi K (Fin (finrank K V)) ≃ₗᵢ[ℝ] ↥V.mixedSpan :=
    { LinearEquiv.ofBijective _ hgbij with norm_map' := fun u ↦ hiso u }
  have hmp := LinearIsometryEquiv.measurePreserving (E := mixedPi K (Fin (finrank K V)))
    (F := ↥V.mixedSpan) Φ
  have hclosed : IsClosed ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedBall K ι) :=
    isClosed_mixedBall.preimage continuous_subtype_val
  have hpre : (Φ : mixedPi K (Fin (finrank K V)) → ↥V.mixedSpan) ⁻¹'
      ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedBall K ι)
      = mixedBall K (Fin (finrank K V)) := by
    rw [← Set.preimage_comp]
    exact preimage_mixedBall_mixedPiMap hA hB
  rw [← hmp.measure_preimage hclosed.measurableSet.nullMeasurableSet, hpre, volume_mixedBall,
    Fintype.card_fin]

end NumberField.mixedEmbedding

end
end Upstream33

-- Upstream file ArithmeticHeights/MixedCube.lean
section Upstream34
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# The sup-norm body of a number field and the slices of its dilates

**The convex body of Layer 5.4.** For a number field `K` and a finite index type `κ` it is the
product over the infinite places of `K` of the sup-norm balls of the local coordinates of a
`κ`-tuple — a cube of half-side `ρ(1) = 1/2` at a real place and a polydisc of radius
`ρ(2) = π^{-1/2}` at a complex one, so that every one-coordinate factor has volume one. In the
standard real coordinates of `MixedBall.lean` the body **is** a product of euclidean balls of
volume one, one per block of a partition with blocks of size one at the real places and size two
at the complex ones, so Vaaler's product-of-balls theorem of Layer 4.5 applies verbatim: every
central slice by a real subspace has volume at least one.

## Main definitions

* `NumberField.mixedEmbedding.mixedBlock`: the partition of the standard real coordinates into the
  blocks of the body, one per place and coordinate.
* `NumberField.mixedEmbedding.realCoord` and `NumberField.mixedEmbedding.complexCoord`: a single
  coordinate of a point of the euclidean tuple space at a real, respectively complex, place.
* `NumberField.mixedEmbedding.mixedCube`: the body.

## Main results

* `NumberField.mixedEmbedding.preimage_mixedCube_mixedPiIsometry`: in the standard real
  coordinates the body is `prodBall (mixedBlock K κ)`.
* `NumberField.mixedEmbedding.one_le_volume_preimage_mixedCube`: **the slice bound** — every
  central slice of the body by a real subspace has volume at least one — through
  `NumberField.mixedEmbedding.hasSliceBound_mixedCube`.
* `NumberField.mixedEmbedding.convex_mixedCube`, `NumberField.mixedEmbedding.neg_mem_mixedCube`,
  `NumberField.mixedEmbedding.isClosed_mixedCube`,
  `NumberField.mixedEmbedding.isBounded_mixedCube` and
  `NumberField.mixedEmbedding.interior_mixedCube_nonempty`: the four hypotheses the geometry of
  numbers carries, plus closedness.
* `NumberField.mixedEmbedding.mem_smul_mixedCube`: membership in a dilate, coordinate by
  coordinate.

## Implementation notes

⚠ **The factors are normalised to volume one, and the anisotropy is paid in the height, not in the
volume.** The body one would write down first is the unit cube at each real place and the unit
polydisc at each complex one; its slices cost `2 ^ k` and `π ^ k` respectively, by Layer 4.5.
Those two normalisations cannot be undone by a dilation, because the factor needed at a real place
(`2`) differs from the one needed at a complex place (`√π`), and an *anisotropic* dilation does not
preserve the subspace being sliced — the slice of the dilate is not the dilate of the slice. So the
body is defined with `ballRadius` in it, the slice bound is a clean `1`, and the two constants
reappear in `BombieriVaalerMaxNorm.lean` when a point of a dilate is converted into a height. This
is also why the body must be a product **over the places**: one bound on the whole tuple cannot be
split back per place without losing a constant.

⚠ **The slice bound is an inequality here, where Layer 5.3's was an identity.** The ℓ² body of
`MixedBall.lean` has an isometry group large enough to compute its slice exactly — orthonormalise
a `K`-basis of the subspace at each infinite place — and Layer 4.5 is not used there at all. The
sup-norm body has no such group, and the bound is Vaaler's cube-slicing theorem, used once. That
is the whole difference between the two milestones, and Vaaler says so: the Hermitian inequality
follows from the max-norm theorem, while the max-norm form "is more difficult because it requires
the cube-slicing inequality".

⚠ **`ω₂ = π` is the only ball volume needed beyond `ω₁ = 2`.** Both are proved in
`CubeSlicing.lean` (`unitBallVolume_one`, `unitBallVolume_two`), and `ballRadius_two` turns the
second into the radius `π ^ (-1/2)` the body is defined with. No other closed form for `ω_n` is
ever required, here or in Layer 4.5.

⚠ **`Fintype κ` is deliberately absent from the statements about the body.** The body is cut out
by individual coordinates, so its definition, and convexity, closedness, boundedness and its
interior, mention only the topology of `mixedPi K κ` — the product topology, which needs no
`Fintype`. The hypothesis is therefore `Finite κ`, and the proofs, which do sum over `κ`, obtain a
`Fintype` from `Fintype.ofFinite`. The ℓ² body of Layer 5.3 is genuinely different: its definition
names the norm of `EuclideanSpace ℝ κ`, so the `Fintype` instance occurs in its type.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Theorem C.3.8; J. D. Vaaler, *A geometric inequality with applications to linear forms*, Pacific
Journal of Mathematics **83** (1979), 543–553.

This is Layer 5.4 (infrastructure) of the `ArithmeticHeights` roadmap.
-/

section

open MeasureTheory Measure Set ENNReal Pointwise
open scoped Real

namespace NumberField.mixedEmbedding

open Module MeasureTheory NumberField NumberField.InfinitePlace

variable (K : Type*) [Field K] [NumberField K] (κ : Type*) [Fintype κ]

/-- The partition of the standard real coordinates into the blocks of the sup-norm body: one
coordinate at a real place, two at a complex one. -/
def mixedBlock : mixedIndex K κ →
    ({w : InfinitePlace K // IsReal w} × κ) ⊕ ({w : InfinitePlace K // IsComplex w} × κ) :=
  Sum.elim Sum.inl fun q ↦ Sum.inr (q.1, Sum.elim id id q.2)

variable {K κ}

omit [Fintype κ] in
/-- A block at a real place is a single coordinate. -/
def realBlockEquiv (w : {w : InfinitePlace K // IsReal w}) (j : κ) :
    {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨Sum.inl (w, j), rfl⟩
  left_inv := by
    rintro ⟨idx | idx, hidx⟩
    · refine Subtype.ext ?_
      simpa [mixedBlock] using hidx.symm
    · simp [mixedBlock] at hidx
  right_inv _ := rfl

omit [Fintype κ] in
/-- A block at a complex place is a pair of coordinates. -/
def complexBlockEquiv (w : {w : InfinitePlace K // IsComplex w}) (j : κ) :
    {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)} ≃ (Unit ⊕ Unit) where
  toFun a :=
    Sum.elim (fun _ ↦ Sum.inl ())
      (fun q ↦ Sum.elim (fun _ ↦ Sum.inl ()) (fun _ ↦ Sum.inr ()) q.2) a.1
  invFun := Sum.elim (fun _ ↦ ⟨Sum.inr (w, Sum.inl j), rfl⟩)
    fun _ ↦ ⟨Sum.inr (w, Sum.inr j), rfl⟩
  left_inv := by
    rintro ⟨idx | ⟨w', s | s⟩, hidx⟩
    · simp [mixedBlock] at hidx
    · refine Subtype.ext ?_
      simp only [mixedBlock, Sum.elim_inr, Sum.inr.injEq, Prod.mk.injEq, Sum.elim_inl,
        id_eq] at hidx
      simp [hidx.1, hidx.2]
    · refine Subtype.ext ?_
      simp only [mixedBlock, Sum.elim_inr, Sum.inr.injEq, Prod.mk.injEq, Sum.elim_inr,
        id_eq] at hidx
      simp [hidx.1, hidx.2]
  right_inv := by rintro (⟨⟩ | ⟨⟩) <;> rfl


open scoped Classical in
omit [Fintype κ] [NumberField K] in
theorem card_realBlock (w : {w : InfinitePlace K // IsReal w}) (j : κ)
    [Fintype {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)}] :
    Fintype.card {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)} = 1 := by
  rw [Fintype.card_congr (realBlockEquiv w j), Fintype.card_punit]

open scoped Classical in
omit [Fintype κ] [NumberField K] in
theorem card_complexBlock (w : {w : InfinitePlace K // IsComplex w}) (j : κ)
    [Fintype {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)}] :
    Fintype.card {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)} = 2 := by
  rw [Fintype.card_congr (complexBlockEquiv w j)]
  simp

open scoped Classical in
omit [Fintype κ] [NumberField K] in
theorem sum_realBlock (w : {w : InfinitePlace K // IsReal w}) (j : κ)
    [Fintype {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)}]
    (f : mixedIndex K κ → ℝ) :
    ∑ idx : {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)}, f idx
      = f (Sum.inl (w, j)) := by
  rw [← Equiv.sum_comp (realBlockEquiv w j).symm
    (fun idx : {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)} ↦ f idx)]
  simp [realBlockEquiv]

open scoped Classical in
omit [Fintype κ] [NumberField K] in
theorem sum_complexBlock (w : {w : InfinitePlace K // IsComplex w}) (j : κ)
    [Fintype {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)}]
    (f : mixedIndex K κ → ℝ) :
    ∑ idx : {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)}, f idx
      = f (Sum.inr (w, Sum.inl j)) + f (Sum.inr (w, Sum.inr j)) := by
  rw [← Equiv.sum_comp (complexBlockEquiv w j).symm
    (fun idx : {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)} ↦ f idx)]
  simp [complexBlockEquiv]

variable (K κ)

open scoped Classical in
/-- The coordinate of a point of the euclidean tuple space at a real place. -/
noncomputable def realCoord (w : {w : InfinitePlace K // IsReal w}) (j : κ) :
    mixedPi K κ →ₗ[ℝ] ℝ where
  toFun x := realPart K κ w x j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open scoped Classical in
/-- The coordinate of a point of the euclidean tuple space at a complex place. -/
noncomputable def complexCoord (w : {w : InfinitePlace K // IsComplex w}) (j : κ) :
    mixedPi K κ →ₗ[ℝ] ℂ where
  toFun x := complexPart K κ w x j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open scoped Classical in
/-- **The convex body of Layer 5.4**: the product over the infinite places of the sup-norm unit
balls of the local coordinates, scaled to make each factor of volume one. -/
noncomputable def mixedCube : Set (mixedPi K κ) :=
  (⋂ (w : {w : InfinitePlace K // IsReal w}) (j : κ),
      realCoord K κ w j ⁻¹' Metric.closedBall 0 (ballRadius 1)) ∩
    ⋂ (w : {w : InfinitePlace K // IsComplex w}) (j : κ),
      complexCoord K κ w j ⁻¹' Metric.closedBall 0 (ballRadius 2)

variable {K κ}

open scoped Classical in
omit [Fintype κ] in
theorem mem_mixedCube {x : mixedPi K κ} :
    x ∈ mixedCube K κ ↔ (∀ w j, |realCoord K κ w j x| ≤ ballRadius 1) ∧
      ∀ w j, ‖complexCoord K κ w j x‖ ≤ ballRadius 2 := by
  simp [mixedCube, Real.norm_eq_abs]

private theorem sq_norm_complex_mk (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_mk]; ring

open scoped Classical in
theorem preimage_mixedCube_mixedPiIsometry :
    (mixedPiIsometry K κ) ⁻¹' mixedCube K κ = prodBall (mixedBlock K κ) := by
  ext c
  have hR : ∀ (w : {w : InfinitePlace K // IsReal w}) (j : κ),
      (|realCoord K κ w j (mixedPiIsometry K κ c)| ≤ ballRadius 1)
        ↔ (∑ idx : {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)},
              WithLp.ofLp c ↑idx ^ 2
            ≤ ballRadius (Fintype.card
                {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)}) ^ 2) := by
    intro w j
    rw [card_realBlock, sum_realBlock w j (fun idx ↦ WithLp.ofLp c idx ^ 2),
      ← sq_le_sq_iff_abs_le (ballRadius_pos 1).le]
    rfl
  have hC : ∀ (w : {w : InfinitePlace K // IsComplex w}) (j : κ),
      (‖complexCoord K κ w j (mixedPiIsometry K κ c)‖ ≤ ballRadius 2)
        ↔ (∑ idx : {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)},
              WithLp.ofLp c ↑idx ^ 2
            ≤ ballRadius (Fintype.card
                {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)}) ^ 2) := by
    intro w j
    rw [card_complexBlock, sum_complexBlock w j (fun idx ↦ WithLp.ofLp c idx ^ 2),
      ← sq_norm_complex_mk, sq_le_sq_iff_abs_le (ballRadius_pos 2).le, abs_norm]
    rfl
  rw [Set.mem_preimage, mem_mixedCube]
  change _ ↔ ∀ k, _
  rw [Sum.forall]
  refine and_congr ?_ ?_
  · rw [Prod.forall]
    exact forall_congr' fun w ↦ forall_congr' fun j ↦ hR w j
  · rw [Prod.forall]
    exact forall_congr' fun w ↦ forall_congr' fun j ↦ hC w j


open scoped Classical in
theorem sq_norm_realPart (w : {w : InfinitePlace K // IsReal w}) (x : mixedPi K κ) :
    ‖realPart K κ w x‖ ^ 2 = ∑ j, realCoord K κ w j x ^ 2 := by
  rw [realPart_apply, EuclideanSpace.sq_norm_toLp]
  rfl

open scoped Classical in
theorem sq_norm_complexPart (w : {w : InfinitePlace K // IsComplex w}) (x : mixedPi K κ) :
    ‖complexPart K κ w x‖ ^ 2 = ∑ j, ‖complexCoord K κ w j x‖ ^ 2 := by
  rw [complexPart_apply, EuclideanSpace.sq_norm_toLp_complex]
  exact Finset.sum_congr rfl fun j _ ↦ (Complex.sq_norm _).symm

open scoped Classical in
omit [Fintype κ] in
theorem convex_mixedCube : Convex ℝ (mixedCube K κ) := by
  refine Convex.inter (convex_iInter fun w ↦ convex_iInter fun j ↦ ?_)
    (convex_iInter fun w ↦ convex_iInter fun j ↦ ?_)
  · exact (convex_closedBall _ _).linear_preimage (realCoord K κ w j)
  · exact (convex_closedBall _ _).linear_preimage (complexCoord K κ w j)

open scoped Classical in
omit [Fintype κ] in
theorem neg_mem_mixedCube {x : mixedPi K κ} (hx : x ∈ mixedCube K κ) : -x ∈ mixedCube K κ := by
  rw [mem_mixedCube] at hx ⊢
  simpa using hx

open scoped Classical in
omit [Fintype κ] in
theorem isClosed_mixedCube [Finite κ] : IsClosed (mixedCube K κ) := by
  let _i : Fintype κ := Fintype.ofFinite κ
  refine IsClosed.inter (isClosed_iInter fun w ↦ isClosed_iInter fun j ↦ ?_)
    (isClosed_iInter fun w ↦ isClosed_iInter fun j ↦ ?_)
  · exact Metric.isClosed_closedBall.preimage
      (realCoord K κ w j).continuous_of_finiteDimensional
  · exact Metric.isClosed_closedBall.preimage
      (complexCoord K κ w j).continuous_of_finiteDimensional

open scoped Classical in
omit [Fintype κ] in
theorem isBounded_mixedCube [Finite κ] : Bornology.IsBounded (mixedCube K κ) := by
  let _i : Fintype κ := Fintype.ofFinite κ
  rw [Metric.isBounded_iff_subset_closedBall 0]
  set c : ℝ := max (ballRadius 1) (ballRadius 2) with hc
  have hc0 : 0 ≤ c := le_trans (ballRadius_pos 1).le (le_max_left _ _)
  set R : ℝ := Real.sqrt
    (((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℝ) * Fintype.card κ * c ^ 2) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hRsq : R ^ 2 = ((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℝ) * Fintype.card κ * c ^ 2 :=
    Real.sq_sqrt (by positivity)
  refine ⟨R, fun x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff, ← abs_norm, ← sq_le_sq_iff_abs_le hR0]
  rw [mem_mixedCube] at hx
  have h1 : ∀ w, ‖realPart K κ w x‖ ^ 2 ≤ (Fintype.card κ : ℝ) * c ^ 2 := by
    intro w
    rw [sq_norm_realPart]
    calc ∑ j, realCoord K κ w j x ^ 2 ≤ ∑ _j : κ, c ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) ((hx.1 w j).trans (le_max_left _ _)) 2
      _ = (Fintype.card κ : ℝ) * c ^ 2 := by simp
  have h2 : ∀ w, ‖complexPart K κ w x‖ ^ 2 ≤ (Fintype.card κ : ℝ) * c ^ 2 := by
    intro w
    rw [sq_norm_complexPart]
    calc ∑ j, ‖complexCoord K κ w j x‖ ^ 2 ≤ ∑ _j : κ, c ^ 2 :=
          Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (norm_nonneg _) ((hx.2 w j).trans (le_max_right _ _)) 2
      _ = (Fintype.card κ : ℝ) * c ^ 2 := by simp
  rw [hRsq, norm_sq_mixedPi]
  have e1 : ∑ w : {w : InfinitePlace K // IsReal w}, ‖realPart K κ w x‖ ^ 2
      ≤ (nrRealPlaces K : ℝ) * ((Fintype.card κ : ℝ) * c ^ 2) := by
    calc ∑ w : {w : InfinitePlace K // IsReal w}, ‖realPart K κ w x‖ ^ 2
        ≤ ∑ _w : {w : InfinitePlace K // IsReal w}, (Fintype.card κ : ℝ) * c ^ 2 :=
          Finset.sum_le_sum fun w _ ↦ h1 w
      _ = (nrRealPlaces K : ℝ) * ((Fintype.card κ : ℝ) * c ^ 2) := by
          simp [nrRealPlaces, mul_comm]
  have e2 : ∑ w : {w : InfinitePlace K // IsComplex w}, ‖complexPart K κ w x‖ ^ 2
      ≤ (nrComplexPlaces K : ℝ) * ((Fintype.card κ : ℝ) * c ^ 2) := by
    calc ∑ w : {w : InfinitePlace K // IsComplex w}, ‖complexPart K κ w x‖ ^ 2
        ≤ ∑ _w : {w : InfinitePlace K // IsComplex w}, (Fintype.card κ : ℝ) * c ^ 2 :=
          Finset.sum_le_sum fun w _ ↦ h2 w
      _ = (nrComplexPlaces K : ℝ) * ((Fintype.card κ : ℝ) * c ^ 2) := by
          simp [nrComplexPlaces, mul_comm]
  push_cast
  nlinarith [e1, e2]

open scoped Classical in
omit [Fintype κ] in
theorem interior_mixedCube_nonempty [Finite κ] : (interior (mixedCube K κ)).Nonempty := by
  let _i : Fintype κ := Fintype.ofFinite κ
  refine ⟨0, ?_⟩
  rw [mem_interior_iff_mem_nhds]
  refine Filter.inter_mem (Filter.iInter_mem.2 fun w ↦ Filter.iInter_mem.2 fun j ↦ ?_)
    (Filter.iInter_mem.2 fun w ↦ Filter.iInter_mem.2 fun j ↦ ?_)
  · refine (realCoord K κ w j).continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds ?_
    rw [map_zero]
    exact Metric.closedBall_mem_nhds (0 : ℝ) (ballRadius_pos 1)
  · refine (complexCoord K κ w j).continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds ?_
    rw [map_zero]
    exact Metric.closedBall_mem_nhds (0 : ℂ) (ballRadius_pos 2)



open scoped Classical in
/-- **Bombieri–Gubler's Theorem C.3.8 for the body of Layer 5.4.** -/
theorem hasSliceBound_mixedCube :
    HasSliceBound (volume : Measure (mixedPi K κ)) gaussDensity (mixedCube K κ) := by
  have hmp : MeasurePreserving ((mixedPiIsometry K κ).symm) (volume : Measure (mixedPi K κ))
      (volume : Measure (EuclideanSpace ℝ (mixedIndex K κ))) :=
    LinearIsometryEquiv.measurePreserving _
  have h := HasSliceBound.of_measurePreserving (mixedPiIsometry K κ).symm.toLinearEquiv hmp
    (mixedPiIsometry K κ).continuous.measurable measurable_gaussDensity
    (measurableSet_prodBall (mixedBlock K κ)) (hasSliceBound_prodBall (mixedBlock K κ))
  have hdens : (fun x : mixedPi K κ ↦ gaussDensity ((mixedPiIsometry K κ).symm.toLinearEquiv x))
      = gaussDensity := by
    funext x
    rw [gaussDensity_def, gaussDensity_def,
      show ((mixedPiIsometry K κ).symm.toLinearEquiv) x = (mixedPiIsometry K κ).symm x from rfl,
      (mixedPiIsometry K κ).symm.norm_map]
  have hset : ((mixedPiIsometry K κ).symm.toLinearEquiv) ⁻¹' prodBall (mixedBlock K κ)
      = mixedCube K κ := by
    rw [← preimage_mixedCube_mixedPiIsometry, Set.preimage_preimage]
    simp
  rw [hdens, hset] at h
  exact h

open scoped Classical in
/-- **The slice bound of Layer 5.4**: every central slice of the body has volume at least one. -/
theorem one_le_volume_preimage_mixedCube (V : Submodule ℝ (mixedPi K κ)) :
    1 ≤ volume {y : V | (y : mixedPi K κ) ∈ mixedCube K κ} :=
  one_le_volume_subtype_mem (E := mixedPi K κ) (Q := mixedCube K κ)
    isClosed_mixedCube.measurableSet convex_mixedCube
    (fun _ hx ↦ neg_mem_mixedCube hx) hasSliceBound_mixedCube V


open scoped Classical in
omit [Fintype κ] in
theorem mem_smul_mixedCube {r : ℝ} (hr : 0 < r) {x : mixedPi K κ} :
    x ∈ r • mixedCube K κ ↔ (∀ w j, |realCoord K κ w j x| ≤ r * ballRadius 1) ∧
      ∀ w j, ‖complexCoord K κ w j x‖ ≤ r * ballRadius 2 := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_mixedCube]
  simp only [map_smul, smul_eq_mul, abs_mul, abs_inv, _root_.norm_smul,
    norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_le_iff₀ hr]
end NumberField.mixedEmbedding

end
end Upstream34

-- Upstream file ArithmeticHeights/BombieriVaalerMaxNorm.lean
section Upstream35
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/







/-!
# Bombieri–Vaaler over a number field: the max-norm form

**Bombieri–Gubler, Theorem 2.9.4; Bombieri–Vaaler 1983, Theorem 8.** Let `K` be a number field of
degree `d` with `r₁` real and `r₂` complex places and discriminant `D`, and let `V ⊆ Kⁱ` be a
subspace of dimension `k`. Then `V` has a basis `x₁, …, x_k` of vectors with coordinates in `𝓞 K`
and

```text
∏_{l} H(x l)  ≤  (2 / π)^{k r₂ / d} · |D|^{k / (2 d)} · H_Ar(V)^{1/d},
```

`H` the **absolute multiplicative height** — the sup norm at every place — and `H_Ar(V)` the
relative Arakelov height of `V`. That is Bombieri–Vaaler's own constant; since `2 / π < 1` it
implies the inequality applications quote,

```text
∏_{l} H(x l)  ≤  |D|^{k / (2 d)} · H_Ar(V)^{1/d},
```

which is strictly weaker exactly when `K` has a complex place. For `V` the solution space of
`A x = 0` the right-hand side is the height of the **row space** of `A`, by the duality theorem of
Layer 3.5.

## Main results

* `NumberField.exists_basis_ker_prod_absMulHeight_le`: the milestone — a basis of the solution
  space of `A x = 0` with coordinates in `𝓞 K`, bounded by the height of the row space of `A`;
  `NumberField.exists_basis_ker_prod_absMulHeight_le'` is the same at Bombieri–Vaaler's constant.
* `NumberField.exists_basis_prod_absMulHeight_le` and
  `NumberField.exists_basis_prod_absMulHeight_le'`: the subspace forms of the two.
* `NumberField.exists_basis_prod_mulHeight_le`: the relative form, in `Height.mulHeight`, which is
  what the proof produces.
* `NumberField.mixedEmbedding.mulHeight_le_pow_of_mem_smul_mixedCube`: the height of an integral
  tuple lying in `λ · mixedCube` is at most `2^{-r₁} π^{-r₂} · λ ^ d`.
* `NumberField.mixedEmbedding.prod_successiveMinimum_mixedCube_le`: Minkowski's second theorem for
  the sup-norm body, with the covolume of Layer 4.3 and the slice bound of `MixedCube.lean`
  inserted.

## Implementation notes

⚠ **This is where Layer 4.5 is spent, and it is the only place.** Layer 5.3 proves the Hermitian
inequality with no cube slicing at all — the slice of the ℓ² body is computed exactly — and pays
the residue `(2^k/ω_k)^{r₁} (2^k/ω_{2k})^{r₂}`, the ratio of a cube to a ball. Replacing the balls
by cubes and polydiscs removes that residue, and the price is Vaaler's theorem. Vaaler states the
dependency in the same direction: the Hermitian inequality follows from the max-norm theorem,
while the max-norm form "is more difficult because it requires the cube-slicing inequality".

⚠ **The constants: `2^{d k}` from Layer 4.2, `2^{−r₂ k}` from Layer 4.3, and `2^{−r₁ k} π^{−r₂ k}`
from the body, leaving `(2/π)^{k r₂}`.** Since `d = r₁ + 2 r₂` the three powers of two combine to
`2^{k r₂}`, and the only surviving transcendental is `π^{−k r₂}`. Over `ℚ` — `r₂ = 0`, `D = 1` —
the constant is `1`, which is Bombieri–Vaaler's Theorem 2 in height form (Layer 5.2).

⚠ **The anisotropy of the body is paid here, not in the slice bound.** `MixedCube.lean` normalises
every factor of the body to volume one, so the slice bound is `1`; converting a point of `λ · B`
into a height then costs `(λ/2)` at each real place and `(λ/√π)^2` at each complex one, which is
where `2^{−r₁ k} π^{−r₂ k}` enters. The two normalisations cannot be undone by a dilation, because
they differ from place to place.

⚠ **The rank hypothesis of the milestone is unnecessary.** The matrix form is stated for an
arbitrary `A`: Layer 3.5's `Matrix.arakelovMulHeight_ker_mulVecLin` identifies the height of the
solution space with the height of the row space with no hypothesis on `A`, and the geometric half
never looks at `A`. Stating `LinearIndependent K A.row` would only fix `k = N − M`.

⚠ **`k = 0` needs no special case**, and the extraction of Layer 4.4 is applied to `ℚ`-linearity:
both as in Layer 5.3, whose implementation notes spell them out. The two milestones share
everything but the body.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Theorem 2.9.4 and Remark 2.9.5.

E. Bombieri and J. D. Vaaler, *On Siegel's lemma*, Invent. Math. **73** (1983), Theorem 8.

J. D. Vaaler, "The best constant in Siegel's lemma", *Monatshefte für Mathematik* **140** (2003),
71–89, (1.4) and the remark on cube slicing.

D. Roy and J. L. Thunder, "A note on Siegel's lemma over number fields", *Monatshefte für
Mathematik* **120** (1995), 307–318, for the fact that some power of the discriminant must appear.

This is Layer 5.4 of the `ArithmeticHeights` roadmap.
-/

section

open scoped Real

namespace NumberField.mixedEmbedding

open Module MeasureTheory NumberField NumberField.InfinitePlace
open scoped Pointwise

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

open scoped Classical in
omit [Fintype ι] in
theorem abs_realCoord_mixedPiEmb (w : {w : InfinitePlace K // IsReal w}) (x : ι → K) (j : ι) :
    |realCoord K ι w j (mixedPiEmb K ι x)| = w.1 (x j) := by
  have hs : (toMixedPi K ι).symm (mixedPiEmb K ι x) = fun l ↦ mixedEmbedding K (x l) := by
    rw [mixedPiEmb_apply]
    exact (toMixedPi K ι).symm_apply_apply _
  have hval : realCoord K ι w j (mixedPiEmb K ι x)
      = (((toMixedPi K ι).symm (mixedPiEmb K ι x)) j).1 w := rfl
  have hw : w.1 (x j) = ‖(mixedEmbedding K (x j)).1 w‖ := by
    rw [← normAtPlace_apply_of_isReal w.2, normAtPlace_apply]
  rw [hval, hs, hw, Real.norm_eq_abs]

open scoped Classical in
omit [Fintype ι] in
theorem norm_complexCoord_mixedPiEmb (w : {w : InfinitePlace K // IsComplex w}) (x : ι → K)
    (j : ι) : ‖complexCoord K ι w j (mixedPiEmb K ι x)‖ = w.1 (x j) := by
  have hs : (toMixedPi K ι).symm (mixedPiEmb K ι x) = fun l ↦ mixedEmbedding K (x l) := by
    rw [mixedPiEmb_apply]
    exact (toMixedPi K ι).symm_apply_apply _
  have hval : complexCoord K ι w j (mixedPiEmb K ι x)
      = (((toMixedPi K ι).symm (mixedPiEmb K ι x)) j).2 w := rfl
  have hw : w.1 (x j) = ‖(mixedEmbedding K (x j)).2 w‖ := by
    rw [← normAtPlace_apply_of_isComplex w.2, normAtPlace_apply]
  rw [hval, hs, hw]

open scoped Classical in
omit [Fintype ι] in
theorem iSup_le_of_mem_smul_mixedCube_isReal {r : ℝ} (hr : 0 < r) {x : ι → K}
    (hmem : mixedPiEmb K ι x ∈ r • mixedCube K ι) (w : {w : InfinitePlace K // IsReal w}) :
    (⨆ j, w.1 (x j)) ≤ r * ballRadius 1 := by
  rw [mem_smul_mixedCube hr] at hmem
  refine Real.iSup_le (fun j ↦ ?_) (mul_nonneg hr.le (ballRadius_pos 1).le)
  rw [← abs_realCoord_mixedPiEmb w x j]
  exact hmem.1 w j

open scoped Classical in
omit [Fintype ι] in
theorem iSup_le_of_mem_smul_mixedCube_isComplex {r : ℝ} (hr : 0 < r) {x : ι → K}
    (hmem : mixedPiEmb K ι x ∈ r • mixedCube K ι) (w : {w : InfinitePlace K // IsComplex w}) :
    (⨆ j, w.1 (x j)) ≤ r * ballRadius 2 := by
  rw [mem_smul_mixedCube hr] at hmem
  refine Real.iSup_le (fun j ↦ ?_) (mul_nonneg hr.le (ballRadius_pos 2).le)
  rw [← norm_complexCoord_mixedPiEmb w x j]
  exact hmem.2 w j

omit [Fintype ι] in
open scoped Classical in
/-- **The sup-norm height of an integral tuple in a dilate of the body.** -/
theorem mulHeight_le_of_mem_smul_mixedCube [Finite ι] {r : ℝ} (hr : 0 < r) {x : ι → K}
    (hx : x ≠ 0)
    (hint : ∀ l, ∃ z : 𝓞 K, (z : K) = x l)
    (hmem : mixedPiEmb K ι x ∈ r • mixedCube K ι) :
    Height.mulHeight x ≤ (r * ballRadius 1) ^ nrRealPlaces K
      * ((r * ballRadius 2) ^ 2) ^ nrComplexPlaces K := by
  have hb1 : (0 : ℝ) ≤ r * ballRadius 1 := mul_nonneg hr.le (ballRadius_pos 1).le
  have hb2 : (0 : ℝ) ≤ r * ballRadius 2 := mul_nonneg hr.le (ballRadius_pos 2).le
  have harch : (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
      ≤ (r * ballRadius 1) ^ nrRealPlaces K * ((r * ballRadius 2) ^ 2) ^ nrComplexPlaces K := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (InfinitePlace K))
      (fun v ↦ v.IsReal)]
    refine mul_le_mul ?_ ?_
      (Finset.prod_nonneg fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg _ _) _)
      (by positivity)
    · calc ∏ v ∈ Finset.univ.filter (fun v : InfinitePlace K ↦ v.IsReal),
              (⨆ i, v (x i)) ^ v.mult
          ≤ ∏ _v ∈ Finset.univ.filter (fun v : InfinitePlace K ↦ v.IsReal), (r * ballRadius 1) := by
            refine Finset.prod_le_prod₀
              (fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg _ _) _) fun v hv ↦ ?_
            rw [Finset.mem_filter] at hv
            rw [show v.mult = 1 from mult_isReal ⟨v, hv.2⟩, pow_one]
            exact iSup_le_of_mem_smul_mixedCube_isReal hr hmem ⟨v, hv.2⟩
        _ = (r * ballRadius 1) ^ nrRealPlaces K := by
            rw [Finset.prod_const, ← Fintype.card_subtype]
    · calc ∏ v ∈ Finset.univ.filter (fun v : InfinitePlace K ↦ ¬ v.IsReal),
              (⨆ i, v (x i)) ^ v.mult
          ≤ ∏ _v ∈ Finset.univ.filter (fun v : InfinitePlace K ↦ ¬ v.IsReal),
              ((r * ballRadius 2) ^ 2) := by
            refine Finset.prod_le_prod₀
              (fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg _ _) _) fun v hv ↦ ?_
            rw [Finset.mem_filter] at hv
            have hc : v.IsComplex := not_isReal_iff_isComplex.1 hv.2
            rw [show v.mult = 2 from mult_isComplex ⟨v, hc⟩]
            exact pow_le_pow_left₀ (Real.iSup_nonneg fun i ↦ apply_nonneg _ _)
              (iSup_le_of_mem_smul_mixedCube_isComplex hr hmem ⟨v, hc⟩) 2
        _ = ((r * ballRadius 2) ^ 2) ^ nrComplexPlaces K := by
            rw [Finset.prod_const, ← Fintype.card_subtype]
            congr 1
            exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_isReal_iff_isComplex)
  have hfin := finprod_finitePlace_le_one hx hint
  have hfin0 : 0 ≤ ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) :=
    finprod_nonneg fun v ↦ Real.iSup_nonneg fun i ↦ apply_nonneg _ _
  have harch0 : 0 ≤ ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult :=
    Finset.prod_nonneg fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg _ _) _
  rw [NumberField.mulHeight_eq hx]
  calc (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) * ∏ᶠ v : FinitePlace K, ⨆ i, v (x i)
      ≤ ((r * ballRadius 1) ^ nrRealPlaces K * ((r * ballRadius 2) ^ 2) ^ nrComplexPlaces K) * 1 :=
        mul_le_mul harch hfin hfin0 (by positivity)
    _ = _ := mul_one _

end NumberField.mixedEmbedding

namespace NumberField.mixedEmbedding

open Module MeasureTheory NumberField NumberField.InfinitePlace
open scoped Pointwise

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

omit [Fintype ι] in
open scoped Classical in
theorem mulHeight_le_pow_of_mem_smul_mixedCube [Finite ι] {r : ℝ} (hr : 0 < r) {x : ι → K}
    (hx : x ≠ 0)
    (hint : ∀ l, ∃ z : 𝓞 K, (z : K) = x l)
    (hmem : mixedPiEmb K ι x ∈ r • mixedCube K ι) :
    Height.mulHeight x ≤ ((2 : ℝ)⁻¹ ^ nrRealPlaces K * (π : ℝ)⁻¹ ^ nrComplexPlaces K)
      * r ^ finrank ℚ K := by
  refine (mulHeight_le_of_mem_smul_mixedCube hr hx hint hmem).trans (le_of_eq ?_)
  have hb2 : (ballRadius 2) ^ 2 = (π : ℝ)⁻¹ := by
    rw [ballRadius_two, div_pow, one_pow, Real.sq_sqrt Real.pi_pos.le, inv_eq_one_div]
  have e1 : (r * ballRadius 1) ^ nrRealPlaces K
      = (2 : ℝ)⁻¹ ^ nrRealPlaces K * r ^ nrRealPlaces K := by
    rw [ballRadius_one, mul_pow, one_div]; ring
  have e2 : ((r * ballRadius 2) ^ 2) ^ nrComplexPlaces K
      = (π : ℝ)⁻¹ ^ nrComplexPlaces K * r ^ (2 * nrComplexPlaces K) := by
    rw [mul_pow, hb2, mul_pow, ← pow_mul]; ring
  rw [e1, e2, ← InfinitePlace.card_add_two_mul_card_eq_rank K, pow_add]
  ring

section Span

variable [LinearOrder ι] (V : Submodule K (ι → K))

omit [Fintype ι] [LinearOrder ι] in
open scoped Classical in
theorem convex_preimage_mixedCube :
    Convex ℝ ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι) :=
  convex_mixedCube.linear_preimage (V.mixedSpan.subtype)

omit [Fintype ι] [LinearOrder ι] in
open scoped Classical in
theorem neg_mem_preimage_mixedCube {x : ↥V.mixedSpan}
    (hx : x ∈ (Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι) :
    -x ∈ (Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι := by
  simpa using neg_mem_mixedCube hx

omit [Fintype ι] [LinearOrder ι] in
open scoped Classical in
theorem isClosed_preimage_mixedCube [Finite ι] :
    IsClosed ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι) :=
  isClosed_mixedCube.preimage continuous_subtype_val

omit [Fintype ι] [LinearOrder ι] in
open scoped Classical in
theorem isBounded_preimage_mixedCube [Finite ι] :
    Bornology.IsBounded ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι) := by
  let _i : Fintype ι := Fintype.ofFinite ι
  obtain ⟨M, hM⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : mixedPi K ι)).1 (isBounded_mixedCube (K := K))
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨M, fun x hx ↦ ?_⟩
  have h := hM hx
  rw [mem_closedBall_zero_iff] at h ⊢
  exact h

omit [Fintype ι] [LinearOrder ι] in
open scoped Classical in
theorem interior_preimage_mixedCube_nonempty [Finite ι] :
    (interior ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι)).Nonempty := by
  let _i : Fintype ι := Fintype.ofFinite ι
  refine ⟨0, ?_⟩
  rw [mem_interior_iff_mem_nhds]
  refine continuous_subtype_val.continuousAt.preimage_mem_nhds ?_
  exact convex_mixedCube.mem_nhds_zero_of_symmetric (fun x hx ↦ neg_mem_mixedCube hx)
    interior_mixedCube_nonempty

open scoped Classical in
/-- **Minkowski's second theorem for the sup-norm body over a number field.** -/
theorem prod_successiveMinimum_mixedCube_le :
    (∏ i ∈ Finset.range (finrank ℚ K * finrank K V),
        ZLattice.successiveMinimum V.mixedLattice
          ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι) i)
      ≤ (2 : ℝ) ^ (finrank ℚ K * finrank K V)
          * (((2 : ℝ)⁻¹ ^ nrComplexPlaces K * Real.sqrt |(NumberField.discr K : ℝ)|)
              ^ finrank K V * V.arakelovMulHeight) := by
  have hmink := ZLattice.prod_successiveMinimum_mul_measure_le V.mixedLattice volume
    (convex_preimage_mixedCube V) (fun x hx ↦ neg_mem_preimage_mixedCube V hx)
    (interior_preimage_mixedCube_nonempty V) (isBounded_preimage_mixedCube V)
  rw [V.finrank_mixedSpan, Submodule.covolume_mixedLattice] at hmink
  have hfinite : volume ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι) ≠ ⊤ :=
    (isBounded_preimage_mixedCube V).measure_lt_top.ne
  have hvol1 : (1 : ℝ)
      ≤ (volume ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι)).toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hfinite (one_le_volume_preimage_mixedCube _)
  have hprod0 : 0 ≤ ∏ i ∈ Finset.range (finrank ℚ K * finrank K V),
      ZLattice.successiveMinimum V.mixedLattice
        ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι) i :=
    Finset.prod_nonneg fun i hi ↦ (ZLattice.successiveMinimum_pos V.mixedLattice
      (convex_preimage_mixedCube V) (fun x hx ↦ neg_mem_preimage_mixedCube V hx)
      (interior_preimage_mixedCube_nonempty V) (isBounded_preimage_mixedCube V)
      (by rw [V.finrank_mixedSpan]; exact Finset.mem_range.1 hi)).le
  refine le_trans ?_ hmink
  nlinarith [hprod0, hvol1]

end Span

end NumberField.mixedEmbedding
namespace NumberField

open Module MeasureTheory NumberField NumberField.InfinitePlace Matrix
open NumberField.mixedEmbedding
open scoped Pointwise

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

section Main

variable [LinearOrder ι] (V : Submodule K (ι → K))

open scoped Classical in
/-- **Layer 5.4, the relative form.** -/
theorem exists_basis_prod_mulHeight_le :
    ∃ x : Fin (finrank K V) → (ι → K), LinearIndependent K x ∧
      (∀ l, x l ∈ V.integerPoints) ∧
      (∏ l, Height.mulHeight (x l))
        ≤ (2 / π) ^ (finrank K V * nrComplexPlaces K)
            * (Real.sqrt |(NumberField.discr K : ℝ)| ^ finrank K V * V.arakelovMulHeight) := by
  set B : Set ↥V.mixedSpan := (Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι with hB
  have hconv := convex_preimage_mixedCube V
  have hsymm : ∀ z ∈ B, -z ∈ B := fun z hz ↦ neg_mem_preimage_mixedCube V hz
  have hintn := interior_preimage_mixedCube_nonempty V
  have hbdd := isBounded_preimage_mixedCube V
  have hcl := isClosed_preimage_mixedCube V
  obtain ⟨v, hvL, hvind, hvmem⟩ :=
    ZLattice.exists_linearIndependent_mem_smul_successiveMinimum V.mixedLattice hconv hsymm hintn
      hbdd hcl
  have hfr : finrank ℝ ↥V.mixedSpan = finrank ℚ K * finrank K V := V.finrank_mixedSpan
  set e : Fin (finrank ℚ K * finrank K V) ≃ Fin (finrank ℝ ↥V.mixedSpan) := finCongr hfr.symm
    with he
  have hlift : ∀ j, ∃ z ∈ V.integerPoints, mixedPiEmb K ι z = ((v (e j) : mixedPi K ι)) :=
    fun j ↦ (mem_mixedLattice_iff V).1 (hvL (e j))
  choose x hxmem hxemb using hlift
  set fQ : (ι → K) →ₗ[ℚ] mixedPi K ι := (mixedPiEmb K ι).toAddMonoidHom.toRatLinearMap with hfQ
  have hindR : LinearIndependent ℝ (fQ ∘ x) := by
    have h1 : LinearIndependent ℝ (fun j ↦ v (e j)) := hvind.comp e e.injective
    have h2 : LinearIndependent ℝ (fun j ↦ ((v (e j) : mixedPi K ι))) :=
      h1.map' (V.mixedSpan.subtype) (Submodule.ker_subtype _)
    have hfQapp : ∀ z, fQ z = mixedPiEmb K ι z := fun z ↦ rfl
    simpa only [Function.comp_def, hfQapp, hxemb] using h2
  obtain ⟨s, hsind, hsle⟩ :=
    LinearIndependent.exists_linearIndependent_comp_finrank_mul (F := ℚ) (E := ℝ) fQ hindR
  refine ⟨x ∘ s, hsind, fun l ↦ hxmem _, ?_⟩
  set lam : ℕ → ℝ := ZLattice.successiveMinimum V.mixedLattice B with hlam
  set C : ℝ := (2 : ℝ)⁻¹ ^ nrRealPlaces K * (π : ℝ)⁻¹ ^ nrComplexPlaces K with hC
  have hCpos : 0 < C := by
    have := Real.pi_pos
    positivity
  have hdpos : 0 < finrank ℚ K := Module.finrank_pos
  have hlampos : ∀ i, i < finrank ℚ K * finrank K V → 0 < lam i := fun i hi ↦
    ZLattice.successiveMinimum_pos V.mixedLattice hconv hsymm hintn hbdd (by rw [hfr]; exact hi)
  have hlamnn : ∀ i, 0 ≤ lam i := by
    intro i
    rcases lt_or_ge i (finrank ℚ K * finrank K V) with h | h
    · exact (hlampos i h).le
    · rw [hlam, ZLattice.successiveMinimum_eq_zero_of_le _ _ (by rw [hfr]; exact h)]
  have hlammono : ∀ i j, i ≤ j → j < finrank ℚ K * finrank K V → lam i ≤ lam j :=
    fun i j hij hj ↦
      ZLattice.successiveMinimum_le_of_le hij (by rw [hfr]; exact hj) hconv hsymm hintn
  have hsmulcoe : ∀ (r : ℝ) (z : ↥V.mixedSpan), z ∈ r • B →
      (z : mixedPi K ι) ∈ r • mixedCube K ι := by
    rintro r z ⟨b, hb, rfl⟩
    exact ⟨(b : mixedPi K ι), hb, by simp⟩
  have hheight : ∀ l : Fin (finrank K V),
      Height.mulHeight ((x ∘ s) l) ≤ C * lam (finrank ℚ K * l.val) ^ finrank ℚ K := by
    intro l
    have hsl : (s l).val < finrank ℚ K * finrank K V := (s l).isLt
    have hdl : finrank ℚ K * l.val < finrank ℚ K * finrank K V :=
      (Nat.mul_lt_mul_left hdpos).2 l.isLt
    have hmem : mixedPiEmb K ι (x (s l)) ∈ (lam (s l).val) • mixedCube K ι := by
      have h := hsmulcoe _ _ (hvmem (e (s l)))
      rwa [← hxemb (s l)] at h
    have hintg : ∀ j, ∃ z : 𝓞 K, (z : K) = (x (s l)) j :=
      (Submodule.mem_integerPoints.1 (hxmem (s l))).2
    have h1 : Height.mulHeight (x (s l)) ≤ C * (lam (s l).val) ^ finrank ℚ K :=
      mulHeight_le_pow_of_mem_smul_mixedCube (hlampos _ hsl) (hsind.ne_zero l) hintg hmem
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hlampos _ hsl).le (hlammono _ _ (hsle l) hdl) _) hCpos.le
  have key : ∀ (t h : ℝ) (a b k : ℕ),
      ((2 : ℝ)⁻¹ ^ a * (π : ℝ)⁻¹ ^ b) ^ k * ((2 : ℝ) ^ ((a + 2 * b) * k)
          * (((2 : ℝ)⁻¹ ^ b * t) ^ k * h))
        = (2 / π : ℝ) ^ (k * b) * (t ^ k * h) := by
    intro t h a b k
    have hπ : π ≠ 0 := Real.pi_ne_zero
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow, ← pow_mul, div_pow]
    simp only [inv_pow]
    field_simp
    ring
  calc (∏ l, Height.mulHeight ((x ∘ s) l))
      ≤ ∏ l : Fin (finrank K V), C * lam (finrank ℚ K * l.val) ^ finrank ℚ K :=
        Finset.prod_le_prod₀ (fun l _ ↦ (Height.mulHeight_pos _).le) fun l _ ↦ hheight l
    _ = C ^ finrank K V * ∏ l : Fin (finrank K V), lam (finrank ℚ K * l.val) ^ finrank ℚ K := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ C ^ finrank K V * ∏ j ∈ Finset.range (finrank ℚ K * finrank K V), lam j := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Fin.prod_univ_eq_prod_range (fun i ↦ lam (finrank ℚ K * i) ^ finrank ℚ K)]
        exact Finset.prod_pow_le_prod_range hlamnn hlammono _ _ le_rfl
    _ ≤ C ^ finrank K V * ((2 : ℝ) ^ (finrank ℚ K * finrank K V)
          * (((2 : ℝ)⁻¹ ^ nrComplexPlaces K * Real.sqrt |(NumberField.discr K : ℝ)|)
              ^ finrank K V * V.arakelovMulHeight)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact prod_successiveMinimum_mixedCube_le V
    _ = (2 / π) ^ (finrank K V * nrComplexPlaces K)
          * (Real.sqrt |(NumberField.discr K : ℝ)| ^ finrank K V * V.arakelovMulHeight) := by
        rw [hC, ← InfinitePlace.card_add_two_mul_card_eq_rank K]
        exact key _ _ _ _ _

open scoped Classical in
/-- **Layer 5.4, the absolute form, at Bombieri–Vaaler's constant.** -/
theorem exists_basis_prod_absMulHeight_le' :
    ∃ x : Fin (finrank K V) → (ι → K), LinearIndependent K x ∧
      (∀ l, x l ∈ V.integerPoints) ∧
      (∏ l, absMulHeight (x l))
        ≤ (2 / π) ^ ((finrank K V * nrComplexPlaces K : ℝ) / finrank ℚ K)
          * |(NumberField.discr K : ℝ)| ^ ((finrank K V : ℝ) / (2 * finrank ℚ K))
          * V.arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹ := by
  obtain ⟨x, hind, hmem, hle⟩ := exists_basis_prod_mulHeight_le V
  refine ⟨x, hind, hmem, ?_⟩
  have hdne : ((finrank ℚ K : ℝ)) ≠ 0 := Nat.cast_ne_zero.2 (Module.finrank_pos).ne'
  have hHpos := V.arakelovMulHeight_pos
  have hprod : (∏ l, absMulHeight (x l))
      = (∏ l, Height.mulHeight (x l)) ^ (finrank ℚ K : ℝ)⁻¹ := by
    rw [← Real.finsetProd_rpow _ _ (fun l _ ↦ (Height.mulHeight_pos _).le) _]
    exact Finset.prod_congr rfl fun l _ ↦ absMulHeight_eq _
  rw [hprod]
  have hstep := Real.rpow_le_rpow (Finset.prod_nonneg fun l _ ↦ (Height.mulHeight_pos _).le)
    hle (by positivity : (0 : ℝ) ≤ (finrank ℚ K : ℝ)⁻¹)
  refine hstep.trans (le_of_eq ?_)
  have hD : (Real.sqrt |(NumberField.discr K : ℝ)| ^ finrank K V) ^ ((finrank ℚ K : ℝ))⁻¹
      = |(NumberField.discr K : ℝ)| ^ ((finrank K V : ℝ) / (2 * finrank ℚ K)) := by
    rw [Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (|(NumberField.discr K : ℝ)| ^ (1 / 2 : ℝ)) (finrank K V),
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    field_simp
  have hpi : ((2 / π : ℝ) ^ (finrank K V * nrComplexPlaces K)) ^ ((finrank ℚ K : ℝ))⁻¹
      = (2 / π : ℝ) ^ ((finrank K V * nrComplexPlaces K : ℝ) / finrank ℚ K) := by
    have h0 : (0 : ℝ) ≤ 2 / π := by positivity
    rw [← Real.rpow_natCast (2 / π : ℝ) (finrank K V * nrComplexPlaces K), ← Real.rpow_mul h0]
    congr 1
    push_cast
    ring
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), hD, hpi]
  ring

open scoped Classical in
/-- **Layer 5.4, the absolute form** in the shape the literature states it. -/
theorem exists_basis_prod_absMulHeight_le :
    ∃ x : Fin (finrank K V) → (ι → K), LinearIndependent K x ∧
      (∀ l, x l ∈ V.integerPoints) ∧
      (∏ l, absMulHeight (x l))
        ≤ |(NumberField.discr K : ℝ)| ^ ((finrank K V : ℝ) / (2 * finrank ℚ K))
          * V.arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹ := by
  obtain ⟨x, hind, hmem, hle⟩ := exists_basis_prod_absMulHeight_le' V
  refine ⟨x, hind, hmem, hle.trans ?_⟩
  have hpi1 : (2 / π : ℝ) ^ ((finrank K V * nrComplexPlaces K : ℝ) / finrank ℚ K) ≤ 1 := by
    refine Real.rpow_le_one (by positivity) ?_ (by positivity)
    rw [div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hpos : (0 : ℝ) ≤ |(NumberField.discr K : ℝ)| ^ ((finrank K V : ℝ) / (2 * finrank ℚ K))
      * V.arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹ :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg V.arakelovMulHeight_pos.le _)
  rw [mul_assoc]
  exact mul_le_of_le_one_left hpos hpi1


end Main

section Kernel

variable [LinearOrder ι] {m : ℕ}

open scoped Classical in
/-- **Layer 5.4 — Bombieri–Vaaler over a number field, max-norm form, at their own constant.** -/
theorem exists_basis_ker_prod_absMulHeight_le' {μ : Type*} (A : Matrix μ ι K) {k : ℕ}
    (hk : finrank K (LinearMap.ker A.mulVecLin) = k) :
    ∃ b : Basis (Fin k) K ↥(LinearMap.ker A.mulVecLin),
      (∀ l j, IsIntegral ℤ ((b l : ι → K) j)) ∧
      (∏ l, absMulHeight (fun j ↦ (b l : ι → K) j)) ≤
        (2 / π) ^ ((k * nrComplexPlaces K : ℝ) / finrank ℚ K)
          * |(NumberField.discr K : ℝ)| ^ ((k : ℝ) / (2 * finrank ℚ K))
          * (Submodule.span K (Set.range A.row)).arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹ := by
  subst hk
  obtain ⟨x, hind, hmem, hle⟩ :=
    exists_basis_prod_absMulHeight_le' (LinearMap.ker A.mulVecLin)
  have hxV : ∀ l, x l ∈ LinearMap.ker A.mulVecLin :=
    fun l ↦ (Submodule.mem_integerPoints.1 (hmem l)).1
  have hind' : LinearIndependent K (fun l ↦ (⟨x l, hxV l⟩ : ↥(LinearMap.ker A.mulVecLin))) :=
    LinearIndependent.of_comp (LinearMap.ker A.mulVecLin).subtype hind
  have hsp : Submodule.span K
      (Set.range (fun l ↦ (⟨x l, hxV l⟩ : ↥(LinearMap.ker A.mulVecLin)))) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hind', Fintype.card_fin]
  refine ⟨Basis.mk hind' (le_of_eq hsp.symm), ?_, ?_⟩
  · intro l j
    rw [Basis.coe_mk]
    obtain ⟨z, hz⟩ := (Submodule.mem_integerPoints.1 (hmem l)).2 j
    rw [show ((⟨x l, hxV l⟩ : ↥(LinearMap.ker A.mulVecLin)) : ι → K) j = x l j from rfl, ← hz]
    exact z.2
  · rw [Basis.coe_mk, ← Matrix.arakelovMulHeight_ker_mulVecLin A]
    exact hle

open scoped Classical in
/-- **Layer 5.4 — Bombieri–Vaaler over a number field, max-norm form: the summit.** -/
theorem exists_basis_ker_prod_absMulHeight_le {μ : Type*} (A : Matrix μ ι K) {k : ℕ}
    (hk : finrank K (LinearMap.ker A.mulVecLin) = k) :
    ∃ b : Basis (Fin k) K ↥(LinearMap.ker A.mulVecLin),
      (∀ l j, IsIntegral ℤ ((b l : ι → K) j)) ∧
      (∏ l, absMulHeight (fun j ↦ (b l : ι → K) j)) ≤
        |(NumberField.discr K : ℝ)| ^ ((k : ℝ) / (2 * finrank ℚ K))
          * (Submodule.span K (Set.range A.row)).arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹ := by
  obtain ⟨b, hint, hle⟩ := exists_basis_ker_prod_absMulHeight_le' A hk
  refine ⟨b, hint, hle.trans ?_⟩
  have hpi1 : (2 / π : ℝ) ^ ((k * nrComplexPlaces K : ℝ) / finrank ℚ K) ≤ 1 := by
    refine Real.rpow_le_one (by positivity) ?_ (by positivity)
    rw [div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hpos : (0 : ℝ) ≤ |(NumberField.discr K : ℝ)| ^ ((k : ℝ) / (2 * finrank ℚ K))
      * (Submodule.span K (Set.range A.row)).arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹ :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (Submodule.arakelovMulHeight_pos _).le _)
  rw [mul_assoc]
  exact mul_le_of_le_one_left hpos hpi1

end Kernel


end NumberField

end
end Upstream35

-- Upstream file ArithmeticHeights/Hadamard.lean
section Upstream36
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs: the lexicographic order on a sum type, the criterion for a vanishing
-- determinant, and the definiteness of the dot product over an ordered ring.




/-!
# The generalized Hadamard inequality

Cut the rows of a matrix into two blocks. The Gram determinant of the whole is at most the product
of the Gram determinants of the blocks:

`det (A Aᵀ) ≤ det (A₁ A₁ᵀ) · det (A₂ A₂ᵀ)`.

Through the Cauchy–Binet identity of Layer 3.4 this says that the ℓ² norm of the tuple of maximal
minors of `A` is at most the product of the ℓ² norms of the tuples of the two blocks — the
archimedean local factor of the Arakelov height of the row space is submultiplicative under cutting
the rows. Iterating down to one row per block gives **Hadamard's inequality**, that the Gram
determinant is at most the product of the squared lengths of the rows, which is the form Layer 5.5
uses to replace the row-space height by the heights of the individual rows.

This is Schmidt's §2 Lemma 2, Bombieri–Vaaler (2.6), and the Fischer inequality of
Bombieri–Gubler's Remark 2.8.9. Everything here is proved over an arbitrary ordered field: the
statements are about determinants, not about norms, and nothing analytic enters.

## Main results

* `Matrix.det_mul_transpose_self_fromRows_le`: the inequality itself, for the two blocks of
  `Matrix.fromRows`. `Matrix.det_mul_transpose_self_le_mul` is the same statement for a matrix whose
  rows are indexed by `Fin (p + q)`, cut at `p`.
* `Matrix.det_mul_transpose_self_le_prod`: **Hadamard's inequality**, the fully split case
  `det (A Aᵀ) ≤ ∏ᵢ ‖Aᵢ‖²`, by induction on the number of rows.
* `Matrix.abs_det_le_prod_sum_abs`: the square case, `|det M| ≤ ∏ᵢ ‖Mᵢ‖₁`, in the ℓ¹ norm rather
  than the ℓ² one so that no square root and no analysis enter. This is the form Layer 6.3 applies
  to the matrix of logarithmic embeddings of a system of units.
* `Matrix.det_mul_transpose_self_le_det_add`: adding a Gram matrix to a Gram matrix does not
  decrease the determinant — Minkowski's monotonicity, in the only case needed.
* `Matrix.det_mul_transpose_self_submatrix_le`: deleting columns does not increase the Gram
  determinant.
* `Matrix.sum_sq_norm_plucker_row_le_prod`: **Hadamard's inequality at a complex place**, the
  Hermitian form `∑ₛ ‖det Bₛ‖² ≤ ∏ᵢ ‖Bᵢ‖²`, deduced from the real one through `Matrix.realify`.

## Implementation notes

Neither Fischer's inequality nor Hadamard's is in Mathlib, and neither is the determinant
monotonicity on the positive semidefinite order that the textbook proof of Fischer runs through
(Schur complement, then `0 ≼ S ≼ G₂₂ ⇒ det S ≤ det G₂₂`). The route taken here replaces that
monotonicity by **Cauchy–Binet over a doubled column index**, which is elementary: if `V` and `W`
have orthogonal row spaces then `(V + W) (V + W)ᵀ = V Vᵀ + W Wᵀ` is the Gram matrix of the single
matrix `Matrix.fromCols V W`, whose maximal minors indexed by the columns of the first copy are
exactly those of `V`, so its sum of squares of minors is a sub-sum of the whole — and a sum of
squares only grows when terms are added. That is `Matrix.det_mul_transpose_self_submatrix_le`
followed by `Matrix.det_mul_transpose_self_le_det_add`.

The doubled index is `ι ⊕ₗ ι`, the lexicographic sum: the plain `ι ⊕ ι` carries Mathlib's
componentwise order, which is not linear, and `exteriorPower.plucker` needs a linear order on the
column type to say which minor a set of columns names. Only the order matters, never which order:
the determinants in the statement do not see it.

⚠ **The real inequality does not cover a complex place, and the fix is not to prove it again.**
At a complex place of a number field the archimedean local factor of the Arakelov height is a
Gram determinant `det (B Bᴴ)` with the *conjugate* transpose, and `ℂ` carries no order in which
the two-block argument above can be run. What is done here instead is to *deduce* the Hermitian
inequality from the real one, by realification: `Matrix.realify B` is the real `2m × 2n` matrix of
the same linear map read on `ℂ ≅ ℝ²`, its `2m` rows come in pairs of the same length as the row of
`B` they come from, and `Matrix.det_realify_mul_transpose` identifies its Gram determinant with
`det (B Bᴴ) ^ 2`. Real Hadamard applied to it therefore gives the complex inequality squared, and
both sides are nonnegative. The one computation is `Matrix.det_fromBlocks_neg_comm`, two unipotent
block operations bringing `fromBlocks X Y (-Y) X` to block triangular form with diagonal blocks
`X ∓ i Y`. ⚠ Realifying the *columns*
alone — the real `m × 2n` matrix `[Re B | Im B]`, whose Gram matrix is the real part of `B Bᴴ` —
does not work: it gives `det (Re (B Bᴴ)) ≤ ∏ᵢ ‖Bᵢ‖²`, and `det (B Bᴴ) ≤ det (Re (B Bᴴ))` is again
a theorem of the same depth, with no term-by-term proof. The rows have to be doubled too.

With that in hand the proof is the classical one. Project the second block orthogonally to the
first — possible exactly when `det (A₁ A₁ᵀ) ≠ 0`, and when it is `0` both sides vanish, by the
Gram criterion — which is a row operation of determinant `1`, so it changes no Gram determinant;
the Gram matrix becomes block diagonal, so its determinant factors; and the projected block has the
smaller Gram determinant by the monotonicity above.

## References

W. M. Schmidt, "On heights of algebraic subspaces and diophantine approximations",
*Annals of Mathematics* **85** (1967), 430–472, §2 Lemma 2. E. Bombieri and J. Vaaler,
"On Siegel's lemma", *Inventiones Mathematicae* **73** (1983), 11–32, equation (2.6).
E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Remark 2.8.9, where it is the Fischer inequality, and 2.9.8 for the use made of it.

This is Layer 3.4 of the `ArithmeticHeights` roadmap, the companion of
`ArithmeticHeights.CauchyBinet`.
-/

section

namespace Matrix

open Module exteriorPower

/-!
### Deleting columns
-/

section Submatrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {q : ℕ}

/-- **The maximal minors of a column submatrix are maximal minors of the matrix.** For an order
embedding of the column index the increasing enumerations agree, so no sign appears. -/
theorem plucker_row_submatrix {κ : Type*} [Fintype κ] [LinearOrder κ]
    (B : Matrix (Fin q) κ R) (f : ι ↪o κ) (s : Set.powersetCard ι q) :
    plucker q (B.submatrix id f).row s
      = plucker q B.row ⟨(s : Finset ι).map f.toEmbedding, Set.powersetCard.mem_iff.2 (by
          simp [Set.powersetCard.card_eq s])⟩ := by
  rw [plucker_apply, plucker_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply,
    Set.powersetCard.ofFinEmbEquiv_symm_apply]
  congr 1
  funext i j
  simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.row]
  congr 1
  exact congrFun (Finset.orderEmbOfFin_unique _
    (fun x ↦ Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem _ _ x))
    (f.strictMono.comp (Finset.orderEmbOfFin _ _).strictMono)) j

end Submatrix

/-!
### Monotonicity of the Gram determinant
-/

section Monotone

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {ι : Type*} [Fintype ι] [LinearOrder ι] {q : ℕ}

/-- **Deleting columns does not increase the Gram determinant.** By Cauchy–Binet each side is a sum
of squares of maximal minors, and the minors on the left are some of the minors on the right. -/
theorem det_mul_transpose_self_submatrix_le {κ : Type*} [Fintype κ] [LinearOrder κ]
    (B : Matrix (Fin q) κ K) (f : ι ↪o κ) :
    ((B.submatrix id f) * (B.submatrix id f)ᵀ).det ≤ (B * Bᵀ).det := by
  classical
  rw [det_mul_transpose_self_eq_sum_sq, det_mul_transpose_self_eq_sum_sq]
  set F : Set.powersetCard ι q → Set.powersetCard κ q := fun s ↦
    ⟨(s : Finset ι).map f.toEmbedding, Set.powersetCard.mem_iff.2 (by
      simp [Set.powersetCard.card_eq s])⟩ with hFdef
  have hF : Function.Injective F := fun s t h ↦
    Subtype.ext (Finset.map_injective _ (congrArg Subtype.val h))
  calc ∑ s : Set.powersetCard ι q, plucker q (B.submatrix id f).row s ^ 2
      = ∑ s : Set.powersetCard ι q, plucker q B.row (F s) ^ 2 :=
        Finset.sum_congr rfl fun s _ ↦ by rw [plucker_row_submatrix]
    _ = ∑ t ∈ Finset.image F Finset.univ, plucker q B.row t ^ 2 :=
        (Finset.sum_image (f := fun t ↦ plucker q B.row t ^ 2) fun x _ y _ h ↦ hF h).symm
    _ ≤ ∑ t : Set.powersetCard κ q, plucker q B.row t ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- **Minkowski's monotonicity, in the case needed.** Adding a Gram matrix to a Gram matrix does not
decrease the determinant: the sum is the Gram matrix of the two matrices side by side, and deleting
the second block of columns is the previous lemma. -/
theorem det_mul_transpose_self_le_det_add (V W : Matrix (Fin q) ι K) :
    (V * Vᵀ).det ≤ (V * Vᵀ + W * Wᵀ).det := by
  set B : Matrix (Fin q) (ι ⊕ₗ ι) K := Matrix.of fun i j ↦ Sum.elim (V i) (W i) (ofLex j) with hB
  have h1 : B.submatrix id (OrderEmbedding.ofStrictMono (⇑toLex ∘ Sum.inl)
      Sum.Lex.inl_strictMono) = V := rfl
  have h2 : B * Bᵀ = V * Vᵀ + W * Wᵀ := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
      show (∑ c : ι ⊕ₗ ι, B i c * Bᵀ c j) = ∑ c : ι ⊕ ι, B i (toLex c) * Bᵀ (toLex c) j from
        Fintype.sum_equiv (toLex (α := ι ⊕ ι)) _ _ fun c ↦ rfl, Fintype.sum_sum_type]
    rfl
  have h := det_mul_transpose_self_submatrix_le B
    (OrderEmbedding.ofStrictMono (⇑toLex ∘ Sum.inl) Sum.Lex.inl_strictMono)
  rwa [h1, h2] at h

end Monotone

/-!
### The generalized Hadamard inequality
-/

section Hadamard

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {ι : Type*} [Fintype ι] [LinearOrder ι] {p q : ℕ}

/-- **The generalized Hadamard inequality**, also called the Fischer inequality: cutting the rows of
a matrix into two blocks can only increase the product of the Gram determinants. Equivalently, by
Cauchy–Binet, the ℓ² norm of the tuple of maximal minors is submultiplicative under cutting the
rows. -/
theorem det_mul_transpose_self_fromRows_le (A : Matrix (Fin p) ι K) (B : Matrix (Fin q) ι K) :
    ((fromRows A B) * (fromRows A B)ᵀ).det ≤ (A * Aᵀ).det * (B * Bᵀ).det := by
  rcases eq_or_ne (A * Aᵀ).det 0 with hA | hA
  · -- The first block is degenerate: both sides vanish.
    rw [hA, zero_mul]
    refine le_of_eq ?_
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hA
    have hx : (c ᵥ* A) ᵥ* Aᵀ = 0 := by rw [Matrix.vecMul_vecMul]; exact hc
    have h2 : (c ᵥ* A) ⬝ᵥ (c ᵥ* A) = 0 := by
      nth_rewrite 2 [← Matrix.mulVec_transpose]
      rw [Matrix.dotProduct_mulVec, hx, zero_dotProduct]
    have hcA : c ᵥ* A = 0 := dotProduct_self_eq_zero.1 h2
    refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨Sum.elim c 0, ?_, ?_⟩
    · exact fun h ↦ hc0 (funext fun i ↦ congrFun h (Sum.inl i))
    · rw [← Matrix.vecMul_vecMul, Matrix.vecMul_fromRows]
      simp [hcA]
  · -- Project the second block orthogonally to the first.
    have hAu : IsUnit (A * Aᵀ).det := isUnit_iff_ne_zero.2 hA
    set X : Matrix (Fin q) (Fin p) K := B * Aᵀ * (A * Aᵀ)⁻¹ with hX
    set B' : Matrix (Fin q) ι K := B - X * A with hB'
    have hXA : X * (A * Aᵀ) = B * Aᵀ := by
      rw [hX, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAu, Matrix.mul_one]
    have hB'A : B' * Aᵀ = 0 := by
      rw [hB', Matrix.sub_mul, Matrix.mul_assoc, hXA, sub_self]
    have hAB' : A * B'ᵀ = 0 := by
      have h := congrArg Matrix.transpose hB'A
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h
    -- The projection is a row operation of determinant `1`.
    have hUdet : (fromBlocks (1 : Matrix (Fin p) (Fin p) K) 0 (-X) 1).det = 1 := by
      rw [Matrix.det_fromBlocks_zero₁₂]
      simp
    have hUM : (fromBlocks (1 : Matrix (Fin p) (Fin p) K) 0 (-X) 1) * fromRows A B
        = fromRows A B' := by
      rw [Matrix.fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero,
        Matrix.one_mul, Matrix.neg_mul, hB']
      congr 1
      abel
    have key : ((fromRows A B') * (fromRows A B')ᵀ).det = (A * Aᵀ).det * (B' * B'ᵀ).det := by
      rw [Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols, hAB',
        Matrix.det_fromBlocks_zero₁₂]
    have hdetM : ((fromRows A B) * (fromRows A B)ᵀ).det
        = ((fromRows A B') * (fromRows A B')ᵀ).det := by
      rw [← hUM, Matrix.transpose_mul, ← Matrix.mul_assoc,
        Matrix.mul_assoc _ (fromRows A B) _, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_transpose, hUdet, one_mul, mul_one]
    -- The projected block has the smaller Gram determinant.
    have hBeq : B = B' + X * A := by rw [hB']; abel
    have hY1 : B' * (X * A)ᵀ = 0 := by
      rw [Matrix.transpose_mul, ← Matrix.mul_assoc, hB'A, Matrix.zero_mul]
    have hY2 : (X * A) * B'ᵀ = 0 := by rw [Matrix.mul_assoc, hAB', Matrix.mul_zero]
    have hsplit : B * Bᵀ = B' * B'ᵀ + (X * A) * (X * A)ᵀ := by
      conv_lhs => rw [hBeq]
      rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hY1, hY2]
      abel
    calc ((fromRows A B) * (fromRows A B)ᵀ).det = (A * Aᵀ).det * (B' * B'ᵀ).det := by
          rw [hdetM, key]
      _ ≤ (A * Aᵀ).det * (B * Bᵀ).det := by
          refine mul_le_mul_of_nonneg_left ?_ (det_mul_transpose_self_nonneg A)
          rw [hsplit]
          exact det_mul_transpose_self_le_det_add B' (X * A)

/-- The generalized Hadamard inequality for a matrix whose rows are indexed by `Fin (p + q)`, cut
into the first `p` and the last `q`. -/
theorem det_mul_transpose_self_le_mul (A : Matrix (Fin (p + q)) ι K) :
    (A * Aᵀ).det
      ≤ ((A.submatrix (Fin.castAdd q) id) * (A.submatrix (Fin.castAdd q) id)ᵀ).det *
          ((A.submatrix (Fin.natAdd p) id) * (A.submatrix (Fin.natAdd p) id)ᵀ).det := by
  have hfr : fromRows (A.submatrix (Fin.castAdd q) id) (A.submatrix (Fin.natAdd p) id)
      = A.submatrix finSumFinEquiv id := by
    ext (i | i) j <;> rfl
  have hre : (A.submatrix finSumFinEquiv id) * (A.submatrix finSumFinEquiv id)ᵀ
      = (A * Aᵀ).submatrix finSumFinEquiv finSumFinEquiv := by
    ext i j
    simp [Matrix.mul_apply]
  have h := det_mul_transpose_self_fromRows_le (A.submatrix (Fin.castAdd q) id)
    (A.submatrix (Fin.natAdd p) id)
  rwa [hfr, hre, Matrix.det_submatrix_equiv_self] at h

/-- **Hadamard's inequality.** The Gram determinant of the rows is at most the product of their
squared lengths: the fully split case of the generalized inequality, by induction on the number of
rows. This is the form Layer 5.5 uses to trade the height of the row space for the heights of the
individual rows. -/
theorem det_mul_transpose_self_le_prod {m : ℕ} (A : Matrix (Fin m) ι K) :
    (A * Aᵀ).det ≤ ∏ i, A.row i ⬝ᵥ A.row i := by
  induction m with
  | zero => simp
  | succ m ih =>
      set A' : Matrix (Fin m) ι K := A.submatrix Fin.castSucc id with hA'
      set a : Matrix (Fin 1) ι K := A.submatrix (fun _ ↦ Fin.last m) id with ha
      have hfr : fromRows A' a = A.submatrix finSumFinEquiv id := by
        ext (i | i) j
        · rfl
        · have hi : i = 0 := Subsingleton.elim _ _
          subst hi
          rfl
      have hre : (A.submatrix finSumFinEquiv id) * (A.submatrix finSumFinEquiv id)ᵀ
          = (A * Aᵀ).submatrix finSumFinEquiv finSumFinEquiv := by
        ext i j
        simp [Matrix.mul_apply]
      have h1 : (a * aᵀ).det = A.row (Fin.last m) ⬝ᵥ A.row (Fin.last m) := by
        rw [Matrix.det_fin_one]
        rfl
      calc (A * Aᵀ).det = ((fromRows A' a) * (fromRows A' a)ᵀ).det := by
            rw [hfr, hre, Matrix.det_submatrix_equiv_self]
        _ ≤ (A' * A'ᵀ).det * (a * aᵀ).det := det_mul_transpose_self_fromRows_le A' a
        _ ≤ (∏ i : Fin m, A'.row i ⬝ᵥ A'.row i) * (a * aᵀ).det := by
            refine mul_le_mul_of_nonneg_right (ih A') ?_
            rw [h1]
            exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
        _ = ∏ i : Fin (m + 1), A.row i ⬝ᵥ A.row i := by
            rw [Fin.prod_univ_castSucc, h1]
            rfl

end Hadamard

/-!
### The square case, against the row norms

For a square matrix `det (M Mᵀ) = (det M) ^ 2`, so Hadamard's inequality bounds the determinant
itself. The form below is the **ℓ¹** one and not the familiar ℓ² one: extracting a square root of a
sum of squares would need `Real.sqrt` and with it the analysis this file does without, while the
ℓ¹ bound stays inside the ordered field, a sum of squares being already at most the square of the
sum of absolute values. Layer 6.3 wants the ℓ¹ form in any case — the rows it feeds in are vectors
of weighted logarithms whose ℓ¹ norm, not whose ℓ² norm, is twice a height.
-/

section Square

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}

/-- **Hadamard's inequality for a square matrix, in the ℓ¹ form.** The absolute value of the
determinant is at most the product of the ℓ¹ norms of the rows. Layer 6.3 applies this to the
matrix of logarithmic embeddings of a system of units, whose rows have ℓ¹ norm at most
`2 [K : ℚ] h(ε)` by Layer 6.1. -/
theorem abs_det_le_prod_sum_abs (M : Matrix (Fin n) (Fin n) K) :
    |M.det| ≤ ∏ i, ∑ j, |M i j| := by
  have hrow : ∀ i : Fin n, M.row i ⬝ᵥ M.row i ≤ (∑ j, |M i j|) ^ 2 := fun i ↦ by
    have hsum : M.row i ⬝ᵥ M.row i = ∑ j, |M i j| ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [sq_abs, pow_two]; rfl
    rw [hsum]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ abs_nonneg _
  have hsq : |M.det| ^ 2 ≤ (∏ i, ∑ j, |M i j|) ^ 2 := by
    rw [sq_abs, ← Finset.prod_pow]
    calc M.det ^ 2 = (M * Mᵀ).det := by rw [Matrix.det_mul, Matrix.det_transpose, ← pow_two]
      _ ≤ ∏ i, M.row i ⬝ᵥ M.row i := det_mul_transpose_self_le_prod M
      _ ≤ ∏ i, (∑ j, |M i j|) ^ 2 :=
          Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)
            fun i _ ↦ hrow i
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (Finset.prod_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) hsq

end Square

/-!
### Hadamard's inequality at a complex place
-/

section Complex

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {m n : ℕ}

/-- The real part of the Hermitian Gram matrix `B Bᴴ`, written out as a sum so that no
`Complex.re` has to be pushed through one. -/
def reGram (B : Matrix (Fin m) ι ℂ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a a' ↦ ∑ j, ((B a j).re * (B a' j).re + (B a j).im * (B a' j).im)

/-- The imaginary part of the Hermitian Gram matrix `B Bᴴ`. -/
def imGram (B : Matrix (Fin m) ι ℂ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a a' ↦ ∑ j, ((B a j).im * (B a' j).re - (B a j).re * (B a' j).im)

/-- **The realification of a complex matrix**: the real `2m × 2n` matrix of the same linear map,
read on `ℂ ≅ ℝ²`. Its rows come in pairs `(X ᵢ, Y ᵢ)` and `(−Y ᵢ, X ᵢ)` of equal length, and its
Gram matrix is the realification of `B Bᴴ`, so the real Hadamard inequality applied to it is the
complex one squared. -/
def realify (B : Matrix (Fin m) ι ℂ) : Matrix (Fin m ⊕ Fin m) (ι ⊕ₗ ι) ℝ :=
  Matrix.of fun i j ↦
    Sum.elim (fun a ↦ Sum.elim (fun b ↦ (B a b).re) (fun b ↦ (B a b).im) (ofLex j))
      (fun a ↦ Sum.elim (fun b ↦ -(B a b).im) (fun b ↦ (B a b).re) (ofLex j)) i

omit [LinearOrder ι] in
/-- A sum over the doubled column index splits, whichever linear order it carries. -/
private theorem sum_lex_mul (f g f' g' : ι → ℝ) :
    (∑ j : ι ⊕ₗ ι, Sum.elim f g (ofLex j) * Sum.elim f' g' (ofLex j))
      = (∑ b, f b * f' b) + ∑ b, g b * g' b := by
  rw [show (∑ j : ι ⊕ₗ ι, Sum.elim f g (ofLex j) * Sum.elim f' g' (ofLex j))
      = ∑ c : ι ⊕ ι, Sum.elim f g c * Sum.elim f' g' c from
    Fintype.sum_equiv (toLex (α := ι ⊕ ι)) _ _ fun c ↦ rfl, Fintype.sum_sum_type]
  simp

omit [LinearOrder ι] in
/-- The Gram matrix of the realification is the realification of the Hermitian Gram matrix. -/
theorem realify_mul_transpose (B : Matrix (Fin m) ι ℂ) :
    realify B * (realify B)ᵀ =
      Matrix.fromBlocks (reGram B) (imGram B) (-(imGram B)) (reGram B) := by
  ext i k
  rw [Matrix.mul_apply]
  simp only [realify, Matrix.of_apply, Matrix.transpose_apply]
  cases i with
  | inl a => cases k with
    | inl a' =>
        simp only [Sum.elim_inl]
        rw [sum_lex_mul, Matrix.fromBlocks_apply₁₁]
        simp only [reGram, Matrix.of_apply]
        rw [← Finset.sum_add_distrib]
    | inr a' =>
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [sum_lex_mul, Matrix.fromBlocks_apply₁₂]
        simp only [imGram, Matrix.of_apply]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
  | inr a => cases k with
    | inl a' =>
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [sum_lex_mul, Matrix.fromBlocks_apply₂₁]
        simp only [imGram, Matrix.neg_apply, Matrix.of_apply]
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    | inr a' =>
        simp only [Sum.elim_inr]
        rw [sum_lex_mul, Matrix.fromBlocks_apply₂₂]
        simp only [reGram, Matrix.of_apply]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring

omit [LinearOrder ι] in
private theorem mul_conj_eq (z w : ℂ) :
    z * (starRingEnd ℂ) w
      = ((z.re * w.re + z.im * w.im : ℝ) : ℂ)
        + Complex.I * ((z.im * w.re - z.re * w.im : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [Complex.mul_re]
  · simp [Complex.mul_im]
    ring

omit [LinearOrder ι] in
/-- The Hermitian Gram matrix in terms of its real and imaginary parts. -/
theorem gram_eq_reGram_add (B : Matrix (Fin m) ι ℂ) :
    B * Bᴴ = (reGram B).map (↑) + Complex.I • (imGram B).map (↑) := by
  ext a a'
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul]
  simp only [reGram, imGram, Matrix.of_apply, Complex.ofReal_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ mul_conj_eq _ _

omit [LinearOrder ι] in
/-- The transpose of the Hermitian Gram matrix is its entrywise conjugate, so the sign of the
imaginary part flips. -/
theorem gram_transpose_eq_reGram_sub (B : Matrix (Fin m) ι ℂ) :
    (B * Bᴴ)ᵀ = (reGram B).map (↑) - Complex.I • (imGram B).map (↑) := by
  ext a a'
  rw [Matrix.transpose_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.map_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  simp only [reGram, imGram, Matrix.of_apply, Complex.ofReal_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show Bᴴ j a = (starRingEnd ℂ) (B a j) from rfl, mul_conj_eq]
  push_cast
  ring

/-- **The determinant of a realified matrix factors.** Two unipotent block row and column
operations bring `fromBlocks X Y (-Y) X` to block triangular form with diagonal blocks
`X − i Y` and `X + i Y`. -/
theorem det_fromBlocks_neg_comm (X Y : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.fromBlocks X Y (-Y) X).det
      = (X - Complex.I • Y).det * (X + Complex.I • Y).det := by
  set L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks 1 (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) 0 1 with hLdef
  set R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks 1 (-(Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))) 0 1 with hRdef
  have hL : L.det = 1 := by rw [hLdef, Matrix.det_fromBlocks_zero₂₁]; simp
  have hR : R.det = 1 := by rw [hRdef, Matrix.det_fromBlocks_zero₂₁]; simp
  have hmul : L * Matrix.fromBlocks X Y (-Y) X * R
      = Matrix.fromBlocks (X - Complex.I • Y) 0 (-Y) (X + Complex.I • Y) := by
    rw [hLdef, hRdef, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1 <;> simp [smul_smul, Complex.I_mul_I] <;> module
  have h := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul, hL, hR, one_mul, mul_one,
    Matrix.det_fromBlocks_zero₁₂] at h
  exact h

omit [LinearOrder ι] in
private theorem map_fromBlocks_cast (P Q : Matrix (Fin m) (Fin m) ℝ) :
    (Matrix.fromBlocks P Q (-Q) P).map ((↑) : ℝ → ℂ)
      = Matrix.fromBlocks (P.map (↑)) (Q.map (↑)) (-(Q.map (↑))) (P.map (↑)) := by
  ext i j
  cases i <;> cases j <;> simp

omit [LinearOrder ι] in
/-- **The Gram determinant of the realification is the square of the Hermitian one.** The two
diagonal blocks of the factorization are `B Bᴴ` and its transpose, which have equal
determinants. -/
theorem det_realify_mul_transpose (B : Matrix (Fin m) ι ℂ) :
    (((realify B * (realify B)ᵀ).det : ℝ) : ℂ) = (B * Bᴴ).det ^ 2 := by
  rw [show (((realify B * (realify B)ᵀ).det : ℝ) : ℂ)
      = ((realify B * (realify B)ᵀ).map ((↑) : ℝ → ℂ)).det from
    Complex.ofRealHom.map_det _, realify_mul_transpose, map_fromBlocks_cast,
    det_fromBlocks_neg_comm, ← gram_transpose_eq_reGram_sub, ← gram_eq_reGram_add,
    Matrix.det_transpose, sq]

omit [LinearOrder ι] in
private theorem norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
  rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg z), Complex.normSq_apply]

omit [LinearOrder ι] in
/-- Both rows of the realification attached to a row of `B` have that row's length. -/
theorem row_dotProduct_realify (B : Matrix (Fin m) ι ℂ) (i : Fin m ⊕ Fin m) :
    (realify B).row i ⬝ᵥ (realify B).row i = ∑ j, ‖B (Sum.elim id id i) j‖ ^ 2 := by
  cases i with
  | inl a =>
      change (∑ j : ι ⊕ₗ ι, _) = _
      simp only [realify, Matrix.row, Matrix.of_apply, Sum.elim_inl, id_eq]
      rw [sum_lex_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (norm_sq_eq _).symm
  | inr a =>
      change (∑ j : ι ⊕ₗ ι, _) = _
      simp only [realify, Matrix.row, Matrix.of_apply, Sum.elim_inr, id_eq]
      rw [sum_lex_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_sq_eq]
      ring

/-- **Hadamard's inequality at a complex place.** The ℓ² norm of the tuple of maximal minors of a
complex matrix is at most the product of the ℓ² norms of its rows — the statement Layer 5.5 needs
at a complex place, where the Gram matrix is `B Bᴴ` and not `B Bᵀ`.

It is deduced from the real inequality, not proved again: the realification has twice the rows,
each of the same length as the row of `B` it comes from, and its Gram determinant is the square of
the Hermitian one. Applied to the image of a matrix over a number field under the embedding of an
infinite place, this covers the real places too, since there the embedding is real and the
conjugate transpose is the transpose. -/
theorem sum_sq_norm_plucker_row_le_prod (B : Matrix (Fin m) ι ℂ) :
    ∑ s : Set.powersetCard ι m, ‖plucker m B.row s‖ ^ 2 ≤ ∏ i, ∑ j, ‖B i j‖ ^ 2 := by
  set S : ℝ := ∑ s : Set.powersetCard ι m, ‖plucker m B.row s‖ ^ 2 with hS
  set T : ℝ := ∏ i, ∑ j, ‖B i j‖ ^ 2 with hT
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun s _ ↦ by positivity
  have hT0 : 0 ≤ T := Finset.prod_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  set D : Matrix (Fin (m + m)) (ι ⊕ₗ ι) ℝ :=
    (realify B).submatrix ⇑finSumFinEquiv.symm id with hD
  have hDD : D * Dᵀ = (realify B * (realify B)ᵀ).submatrix
      ⇑finSumFinEquiv.symm ⇑finSumFinEquiv.symm := by
    ext i k
    simp [hD, Matrix.mul_apply]
  have hdet : (D * Dᵀ).det = S ^ 2 := by
    have h := det_realify_mul_transpose B
    rw [Matrix.det_mul_conjTranspose_self_eq_sum_sq_norm] at h
    rw [hDD, Matrix.det_submatrix_equiv_self, hS]
    exact Complex.ofReal_inj.mp (by push_cast at h ⊢; exact h)
  have hprod : ∏ i, D.row i ⬝ᵥ D.row i = T ^ 2 := by
    rw [show (∏ i, D.row i ⬝ᵥ D.row i)
        = ∏ i : Fin m ⊕ Fin m, (realify B).row i ⬝ᵥ (realify B).row i from
      Fintype.prod_equiv finSumFinEquiv.symm _ _ fun i ↦ rfl, Fintype.prod_sum_type]
    simp only [row_dotProduct_realify, Sum.elim_inl, Sum.elim_inr, id_eq]
    rw [hT, sq]
  have hle : S ^ 2 ≤ T ^ 2 := by
    rw [← hdet, ← hprod]
    exact Matrix.det_mul_transpose_self_le_prod D
  nlinarith [hle, hS0, hT0]

end Complex


end Matrix

section Examples

open Matrix exteriorPower

/-- **Acceptance test.** For the `2 × 3` matrix whose maximal minors are `1`, `3` and `−2`, the Gram
determinant is `14`, while cutting the two rows apart gives `5 · 10 = 50`: the inequality is strict
here, and the gap `50 − 14 = 36` is the square of the inner product `6` of the two rows. -/
example : ((Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ) *
      (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ)ᵀ).det
    ≤ ∏ i, (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row i ⬝ᵥ
        (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row i :=
  Matrix.det_mul_transpose_self_le_prod _

/-- **Rejection test: the inequality goes one way only.** Orthogonal rows make it an equality, so no
reverse inequality with a constant better than `1` is available; and the example above is strict, so
it is not an identity either. -/
example : ((Matrix.of ![![1, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℚ) *
      (Matrix.of ![![1, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℚ)ᵀ).det = 1 ∧
    ((Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ) *
      (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ)ᵀ).det ≠
    ∏ i, (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row i ⬝ᵥ
        (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row i := by
  constructor
  · rw [Matrix.det_fin_two]
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [Matrix.det_fin_two]
    norm_num [Matrix.mul_apply, dotProduct, Fin.sum_univ_succ, Fin.prod_univ_succ]

/-- **Conformance.** The two statements of the milestone's second half: the two-block inequality and
its fully split consequence. -/
example {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι : Type*} [Fintype ι]
    [LinearOrder ι] {p q m : ℕ} (A : Matrix (Fin p) ι K) (B : Matrix (Fin q) ι K)
    (C : Matrix (Fin m) ι K) :
    ((Matrix.fromRows A B) * (Matrix.fromRows A B)ᵀ).det ≤ (A * Aᵀ).det * (B * Bᵀ).det ∧
      (C * Cᵀ).det ≤ ∏ i, C.row i ⬝ᵥ C.row i :=
  ⟨Matrix.det_mul_transpose_self_fromRows_le A B, Matrix.det_mul_transpose_self_le_prod C⟩

end Examples

end

end Upstream36

-- Upstream file ArithmeticHeights/Nonarchimedean.lean
section Upstream37
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/








-- Used only inside proofs.




/-!
# The height of a subspace at a nonarchimedean place

At a finite place `v` the local factor of the height of a `k`-dimensional subspace of `Kⁿ` is the
**Gauss norm** `‖p‖ᵥ = maxₛ |pₛ|ᵥ` of its tuple of Plücker coordinates — the same quantity in both
normalizations of Layer 0, since the sup norm and the ℓ² norm differ only at the infinite places.
This file proves that local factor **submodular**:

`‖p(A;B;C)‖ᵥ · ‖p(A)‖ᵥ ≤ ‖p(A;B)‖ᵥ · ‖p(A;C)‖ᵥ`,

for three families of vectors stacked in the four ways the milestone of Layer 3.6 needs. With the
archimedean half — Koteljanskii's inequality, in `ArithmeticHeights/Submodular.lean` — it gives
Bombieri–Gubler's Theorem 2.8.13, which that file then assembles.

## Main results

* `exteriorPower.iSup_plucker_append_append_mul_le`: the submodular inequality at any
  nonarchimedean absolute value, and `NumberField.FinitePlace.iSup_plucker_append_mul_le` the same
  at a finite place of a number field.
* `exteriorPower.iSup_plucker_append_le`: **submultiplicativity**, `‖p(B;C)‖ᵥ ≤ ‖p(B)‖ᵥ ‖p(C)‖ᵥ`,
  the nonarchimedean counterpart of the generalized Hadamard inequality of Layer 3.4. It is what
  the submodular inequality reduces to.
* `exteriorPower.exists_integral_basis`: **local normalization.** A family with a nonzero Plücker
  point has a change of basis making it integral at `v`, with the minor on a largest Plücker
  coordinate equal to the identity matrix. These are the rows of an `Oᵥ`-basis of the saturated
  lattice `span X ∩ Oᵥⁿ`, and the statement holds at any absolute value, nonarchimedean or not.
* `exteriorPower.apply_det_le_iSup_plucker`: every `k × k` minor on an arbitrary list of columns,
  repetitions and reorderings allowed, is bounded by the largest Plücker coordinate.
* `exteriorPower.plucker_mul` and `exteriorPower.plucker_append_mul`: how the Plücker coordinates
  move under a change of basis, in the general block-triangular form that covers both scaling a
  block and adding one block into another.

## Implementation notes

The archimedean proof of submodularity does not transfer: it projects the later blocks orthogonally
to the first, and there is no orthogonal projection at a finite place. What replaces it is local
normalization, and the shape of the argument is entirely different — the inequality is *deduced
from submultiplicativity*, twice, rather than proved by a determinant identity.

Normalize `A`: let `s₀` be a set of columns where `‖p(A)‖ᵥ` is attained and replace `A` by
`(A_{s₀})⁻¹ A`. Cramer's rule writes each entry of the result as a ratio of a `p × p` minor of `A`
to the maximal one, so the normalized family is integral and its minor on `s₀` is the identity;
its Plücker norm is therefore exactly `1`. This is the `Oᵥ`-basis of the saturated lattice
`span A ∩ Oᵥⁿ` — obtained without any structure theory of modules over the valuation ring, which
Mathlib could not supply in the form needed. Then reduce `B` and `C` modulo `A`, a row operation
that changes no Plücker coordinate of the stacks, so that their `s₀`-columns vanish. Now

`‖p(A;B;C)‖ ≤ ‖p(A)‖ ‖p(B;C)‖ = ‖p(B;C)‖ ≤ ‖p(B)‖ ‖p(C)‖ ≤ ‖p(A;B)‖ ‖p(A;C)‖`,

the first two steps by submultiplicativity and the last because, with `A`'s minor on `s₀` the
identity and `B`'s columns there zero, the minor of `(A;B)` on `s₀ ∪ t` is block triangular and
equals the minor of `B` on `t`.

Submultiplicativity itself is where the nonarchimedean hypothesis enters, and it enters once:
after both families are normalized to integral bases the stack is integral, so every one of its
minors lies in the valuation ring. That is the Leibniz formula and the ultrametric inequality for a
finite sum — **no expansion along a block of rows is needed**, which is worth saying because
`ArithmeticHeights/Laplace.lean` proves that expansion and derives the same submultiplicativity
from it by a different route. Neither route subsumes the other: this one reaches the submodular
inequality, which the expansion alone does not.

Nothing here is specific to a number field until the last section. The statements are proved for an
arbitrary `AbsoluteValue K ℝ` with `IsNonarchimedean`, and `NumberField.FinitePlace` is fed to them
through `NumberField.FinitePlace.isNonarchimedean_val`.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Theorem 2.8.13 and §1.3 for the local Gauss norms.

W. M. Schmidt, *Diophantine Approximation*, Lecture Notes in Mathematics 785, Springer (1980),
Chapter I, Lemma 8A.

T. Struppeck and J. D. Vaaler, *Inequalities for heights of algebraic subspaces and the
Thue–Siegel principle*, in *Analytic Number Theory* (Allerton Park, 1989), Birkhäuser (1990),
493–528.

This is Layer 3.6 of the `ArithmeticHeights` roadmap.
-/
section

namespace exteriorPower

open Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}

/-- A `k × k` minor read off an arbitrary list of `k` columns is, up to sign, a Plücker
coordinate — and it vanishes outright when a column repeats. -/
private theorem det_submatrix_eq_zero_or_eq_or_eq_neg (X : Fin k → (ι → R)) (f : Fin k → ι) :
    (Matrix.of fun i j ↦ X i (f j)).det = 0 ∨
      ∃ s : Set.powersetCard ι k, (Matrix.of fun i j ↦ X i (f j)).det = plucker k X s ∨
        (Matrix.of fun i j ↦ X i (f j)).det = -plucker k X s := by
  classical
  by_cases hf : Function.Injective f
  · right
    have hcard : (Finset.image f Finset.univ).card = k := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    set s : Set.powersetCard ι k := ⟨Finset.image f Finset.univ, by simpa using hcard⟩ with hs
    have hmem (i : Fin k) : f i ∈ (s : Finset ι) := by simp [hs]
    let e : Fin k ≃ (s : Finset ι) :=
      Equiv.ofBijective (fun i ↦ ⟨f i, hmem i⟩)
        ⟨fun i j hij ↦ hf (congrArg Subtype.val hij), by
          rintro ⟨x, hx⟩
          simp only [hs, Finset.mem_image, Finset.mem_univ, true_and] at hx
          obtain ⟨i, hi⟩ := hx
          exact ⟨i, by simp [hi]⟩⟩
    set σ : Equiv.Perm (Fin k) :=
      e.trans (Set.powersetCard.orderIsoOfFin s).symm.toEquiv with hσ
    refine ⟨s, ?_⟩
    have hcoe (j : Fin k) : Set.powersetCard.ofFinEmbEquiv.symm s j
        = ((Set.powersetCard.orderIsoOfFin s j : (s : Finset ι)) : ι) := rfl
    have hfσ (j : Fin k) : Set.powersetCard.ofFinEmbEquiv.symm s (σ j) = f j := by
      rw [hcoe, hσ]
      simp only [Equiv.trans_apply, OrderIso.coe_toEquiv, OrderIso.apply_symm_apply, e]
      rfl
    have hsub : (Matrix.of fun i j ↦ X i (f j)) =
        (Matrix.of fun i j ↦ X i (Set.powersetCard.ofFinEmbEquiv.symm s j)).submatrix id σ := by
      ext i j
      simp [hfσ j]
    rw [hsub, Matrix.det_permute', ← plucker_apply]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
  · left
    rw [Function.not_injective_iff] at hf
    obtain ⟨i, j, hfij, hij⟩ := hf
    exact Matrix.det_zero_of_column_eq hij fun l ↦ by simp [hfij]

/-- **Left multiplication multiplies the Plücker coordinates by a determinant.** Changing the
basis of the span by `g` scales the whole coordinate tuple by `det g`. -/
theorem plucker_mul (g : Matrix (Fin k) (Fin k) R) (X : Fin k → (ι → R)) :
    plucker k (fun i ↦ (g * Matrix.of X) i) = g.det • plucker k X := by
  funext s
  rw [plucker_apply, Pi.smul_apply, smul_eq_mul, plucker_apply, ← Matrix.det_mul]
  congr 1

variable {p q : ℕ}

/-- **A block-triangular change of basis on a two-block family.** Replacing the first block by
`g A` and the second by `x A + h B` — a change of basis inside each block, together with an
arbitrary addition of the first block into the second — multiplies the Plücker coordinates by
`det g * det h`. Taking `x = 0` gives the two blocks scaled independently; taking `g = 1`, `h = 1`
gives the row operations that add multiples of the first block to the second, which change nothing
at all. -/
theorem plucker_append_mul (g : Matrix (Fin p) (Fin p) R) (h : Matrix (Fin q) (Fin q) R)
    (x : Matrix (Fin q) (Fin p) R) (A : Fin p → (ι → R)) (B : Fin q → (ι → R)) :
    plucker (p + q) (Fin.append (fun i ↦ (g * Matrix.of A) i)
        (fun i ↦ (x * Matrix.of A + h * Matrix.of B) i))
      = (g.det * h.det) • plucker (p + q) (Fin.append A B) := by
  classical
  set G : Matrix (Fin (p + q)) (Fin (p + q)) R :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks g 0 x h) with hG
  have hdet : G.det = g.det * h.det := by
    rw [hG, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
  have hentry (i : Fin (p + q)) (j : ι) : (G * Matrix.of (Fin.append A B)) i j
      = (∑ a, Matrix.fromBlocks g 0 x h (finSumFinEquiv.symm i) (Sum.inl a) * A a j) +
        ∑ b, Matrix.fromBlocks g 0 x h (finSumFinEquiv.symm i) (Sum.inr b) * B b j := by
    rw [Matrix.mul_apply, Fin.sum_univ_add]
    simp [hG]
  have hfam : Fin.append (fun i ↦ (g * Matrix.of A) i)
      (fun i ↦ (x * Matrix.of A + h * Matrix.of B) i)
      = fun i ↦ (G * Matrix.of (Fin.append A B)) i := by
    funext i j
    induction i using Fin.addCases with
    | left a => rw [Fin.append_left, hentry]; simp [Matrix.mul_apply]
    | right b =>
        rw [Fin.append_right, hentry]
        simp [Matrix.mul_apply, Matrix.add_apply]
  rw [hfam, plucker_mul, hdet]

variable {K : Type*} [Field K]

/-- **Every minor is bounded by the largest Plücker coordinate.** The `k × k` minor of a family
of `k` vectors on an arbitrary list of `k` columns — repetitions allowed, and in any order — is at
most the largest Plücker coordinate of the family, at every absolute value. -/
theorem apply_det_le_iSup_plucker (v : AbsoluteValue K ℝ) (X : Fin k → (ι → K)) (f : Fin k → ι) :
    v ((Matrix.of fun i j ↦ X i (f j)).det) ≤ ⨆ s : Set.powersetCard ι k, v (plucker k X s) := by
  have hnn : (0 : ℝ) ≤ ⨆ s : Set.powersetCard ι k, v (plucker k X s) :=
    Real.iSup_nonneg fun s ↦ v.nonneg _
  rcases det_submatrix_eq_zero_or_eq_or_eq_neg X f with h | ⟨s, h | h⟩
  · rw [h]
    simpa using hnn
  · rw [h]
    exact Finite.le_ciSup_of_le s le_rfl
  · rw [h, v.map_neg]
    exact Finite.le_ciSup_of_le s le_rfl

/-! ### Normalization at a nonarchimedean place -/

section Nonarchimedean

variable {v : AbsoluteValue K ℝ}

/-- The largest Plücker coordinate is nonnegative, degenerate cases included. -/
theorem iSup_plucker_nonneg (v : AbsoluteValue K ℝ) (X : Fin k → (ι → K)) :
    0 ≤ ⨆ s : Set.powersetCard ι k, v (plucker k X s) :=
  Real.iSup_nonneg fun _ ↦ v.nonneg _

/-- A determinant whose entries lie in the valuation ring lies in the valuation ring. The Leibniz
formula writes it as a sum of products, and at a nonarchimedean place a sum is no larger than its
largest term: no expansion along a block of rows is involved. -/
private theorem apply_det_le_one (hv : IsNonarchimedean v) {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n K} (hM : ∀ i j, v (M i j) ≤ 1) : v M.det ≤ 1 := by
  rw [Matrix.det_apply']
  refine (hv.apply_sum_le_sup Finset.univ_nonempty).trans (Finset.sup'_le _ _ fun σ _ ↦ ?_)
  rw [map_mul]
  have h1 : v ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
  rw [h1, one_mul, map_prod]
  exact Finset.prod_le_one₀ (fun i _ ↦ v.nonneg _) fun i _ ↦ hM _ _

/-- Every Plücker coordinate of an integral family is integral. -/
theorem iSup_plucker_le_one (hv : IsNonarchimedean v) {X : Fin k → (ι → K)}
    (hX : ∀ i j, v (X i j) ≤ 1) : (⨆ s : Set.powersetCard ι k, v (plucker k X s)) ≤ 1 := by
  refine Real.iSup_le (fun s ↦ ?_) zero_le_one
  rw [plucker_apply]
  exact apply_det_le_one hv fun i j ↦ hX _ _

/-- **Local normalization at a nonarchimedean place.** A family with a nonzero Plücker point has a
change of basis `g` making every entry of `g X` integral, whose minor on the columns of a largest
Plücker coordinate is the identity matrix, and whose determinant has absolute value the reciprocal
of that largest coordinate.

The rows of `g X` are an `Oᵥ`-basis of the saturated lattice `span X ∩ Oᵥⁿ`, produced by Cramer's
rule rather than by the structure theory of modules over the valuation ring: the entries of
`(X_{s₀})⁻¹ X` are ratios of `k × k` minors of `X` to the largest one, so they are integral exactly
because `s₀` maximises. -/
theorem exists_integral_basis (v : AbsoluteValue K ℝ) {X : Fin k → (ι → K)}
    (hX : plucker k X ≠ 0) :
    ∃ (g : Matrix (Fin k) (Fin k) K) (s₀ : Set.powersetCard ι k),
      (∀ i j, v ((g * Matrix.of X) i j) ≤ 1) ∧
        (Matrix.of fun i j ↦ (g * Matrix.of X) i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j)) = 1 ∧
          v g.det * (⨆ s : Set.powersetCard ι k, v (plucker k X s)) = 1 := by
  classical
  obtain ⟨s₁, hs₁⟩ := Function.ne_iff.mp hX
  have : Nonempty (Set.powersetCard ι k) := ⟨s₁⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s, v (plucker k X s) = ⨆ s : Set.powersetCard ι k, v (plucker k X s) :=
    exists_eq_ciSup_of_finite
  set M : Matrix (Fin k) (Fin k) K :=
    Matrix.of fun i j ↦ X i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j) with hM
  have hvdet : v M.det = ⨆ s : Set.powersetCard ι k, v (plucker k X s) := by
    rw [hM, ← plucker_apply, hs₀]
  have hpos : 0 < ⨆ s : Set.powersetCard ι k, v (plucker k X s) :=
    lt_of_lt_of_le (v.pos hs₁) (Finite.le_ciSup_of_le s₁ le_rfl)
  have hne : M.det ≠ 0 := by
    intro h
    rw [h, map_zero] at hvdet
    exact hpos.ne' hvdet.symm
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hne
  refine ⟨M⁻¹, s₀, fun i j ↦ ?_, ?_, ?_⟩
  · have hmv : (M.adjugate * Matrix.of X) i j = (M.adjugate *ᵥ fun l ↦ X l j) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have h1 : (M⁻¹ * Matrix.of X) i j = M.det⁻¹ * (M.updateCol i fun l ↦ X l j).det := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
        hmv, ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
    have h2 : M.updateCol i (fun l ↦ X l j)
        = Matrix.of fun l m ↦
            X l (Function.update (⇑(Set.powersetCard.ofFinEmbEquiv.symm s₀)) i j m) := by
      ext l m
      rcases eq_or_ne m i with rfl | hm
      · simp
      · simp [hm, hM]
    rw [h1, h2, map_mul, map_inv₀, hvdet, inv_mul_le_iff₀ hpos, mul_one]
    exact apply_det_le_iSup_plucker v X _
  · have h3 : (Matrix.of fun i j ↦
        (M⁻¹ * Matrix.of X) i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j)) = M⁻¹ * M := by
      ext i j
      simp [Matrix.mul_apply, hM]
    rw [h3, Matrix.nonsing_inv_mul _ hunit]
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, map_inv₀, hvdet,
      inv_mul_cancel₀ hpos.ne']

/-! ### Submultiplicativity -/

variable {p q r : ℕ}

/-- A family with a linearly dependent block has a vanishing Plücker point. -/
private theorem plucker_append_eq_zero_left {B : Fin q → (ι → K)} {C : Fin r → (ι → K)}
    (hB : plucker q B = 0) : plucker (q + r) (Fin.append B C) = 0 := by
  rw [plucker_eq_zero_iff] at hB ⊢
  exact fun h ↦ hB (by
    simpa [Function.comp_def] using h.comp (Fin.castAdd r) (Fin.castAdd_injective _ _))

private theorem plucker_append_eq_zero_right {B : Fin q → (ι → K)} {C : Fin r → (ι → K)}
    (hC : plucker r C = 0) : plucker (q + r) (Fin.append B C) = 0 := by
  rw [plucker_eq_zero_iff] at hC ⊢
  exact fun h ↦ hC (by
    simpa [Function.comp_def] using h.comp (Fin.natAdd q) (Fin.natAdd_injective _ _))

private theorem iSup_plucker_eq_zero {X : Fin k → (ι → K)} (hX : plucker k X = 0) :
    (⨆ s : Set.powersetCard ι k, v (plucker k X s)) = 0 := by
  have h : ∀ s : Set.powersetCard ι k, v (plucker k X s) = 0 := by simp [hX]
  exact le_antisymm (Real.iSup_le (fun s ↦ (h s).le) le_rfl) (iSup_plucker_nonneg v X)

omit [Fintype ι] [LinearOrder ι] in
private theorem append_apply_le_one {B : Fin q → (ι → K)} {C : Fin r → (ι → K)}
    (hB : ∀ i j, v (B i j) ≤ 1) (hC : ∀ i j, v (C i j) ≤ 1) (i : Fin (q + r)) (j : ι) :
    v (Fin.append B C i j) ≤ 1 := by
  induction i using Fin.addCases with
  | left a => rw [Fin.append_left]; exact hB a j
  | right b => rw [Fin.append_right]; exact hC b j

/-- Two blocks scaled independently. -/
theorem plucker_append_mul_left_right (g : Matrix (Fin p) (Fin p) K)
    (h : Matrix (Fin q) (Fin q) K) (A : Fin p → (ι → K)) (B : Fin q → (ι → K)) :
    plucker (p + q) (Fin.append (fun i ↦ (g * Matrix.of A) i) (fun i ↦ (h * Matrix.of B) i))
      = (g.det * h.det) • plucker (p + q) (Fin.append A B) := by
  simpa using plucker_append_mul g h 0 A B

/-- **Row operations across the cut change nothing.** Adding multiples of the rows of the first
block to the rows of the second leaves every Plücker coordinate of the stack alone. -/
theorem plucker_append_add (x : Matrix (Fin q) (Fin p) K) (A : Fin p → (ι → K))
    (B : Fin q → (ι → K)) :
    plucker (p + q) (Fin.append A (fun i ↦ (x * Matrix.of A + Matrix.of B) i))
      = plucker (p + q) (Fin.append A B) := by
  have key := plucker_append_mul 1 1 x A B
  simp only [Matrix.det_one, one_mul, Matrix.one_mul, one_smul] at key
  exact key

/-- **The Plücker norm is submultiplicative at a nonarchimedean place.** Stacking two families
multiplies their largest Plücker coordinates at most: `‖p(B;C)‖ᵥ ≤ ‖p(B)‖ᵥ ‖p(C)‖ᵥ`.

Both families are first replaced by integral bases of their saturated lattices, after which the
stack is integral and every one of its minors lies in the valuation ring — the Leibniz formula and
nothing else. -/
theorem iSup_plucker_append_le (hv : IsNonarchimedean v) (B : Fin q → (ι → K))
    (C : Fin r → (ι → K)) :
    (⨆ s : Set.powersetCard ι (q + r), v (plucker (q + r) (Fin.append B C) s)) ≤
      (⨆ s : Set.powersetCard ι q, v (plucker q B s)) *
        (⨆ s : Set.powersetCard ι r, v (plucker r C s)) := by
  rcases eq_or_ne (plucker q B) 0 with hB0 | hB0
  · rw [iSup_plucker_eq_zero (plucker_append_eq_zero_left hB0), iSup_plucker_eq_zero hB0,
      zero_mul]
  rcases eq_or_ne (plucker r C) 0 with hC0 | hC0
  · rw [iSup_plucker_eq_zero (plucker_append_eq_zero_right hC0), iSup_plucker_eq_zero hC0,
      mul_zero]
  obtain ⟨g, -, hgint, -, hgdet⟩ := exists_integral_basis v hB0
  obtain ⟨h, -, hhint, -, hhdet⟩ := exists_integral_basis v hC0
  have hkey : (⨆ s : Set.powersetCard ι (q + r),
      v (plucker (q + r) (Fin.append (fun i ↦ (g * Matrix.of B) i)
        (fun i ↦ (h * Matrix.of C) i)) s)) ≤ 1 :=
    iSup_plucker_le_one hv (append_apply_le_one hgint hhint)
  rw [plucker_append_mul_left_right] at hkey
  have hconst : ∀ s : Set.powersetCard ι (q + r),
      v (((g.det * h.det) • plucker (q + r) (Fin.append B C)) s)
        = (v g.det * v h.det) * v (plucker (q + r) (Fin.append B C) s) := by
    intro s
    simp [smul_eq_mul, map_mul, mul_assoc]
  simp only [hconst] at hkey
  rw [← Real.mul_iSup_of_nonneg (by positivity)] at hkey
  have hab : 0 < v g.det * v h.det := by
    have h1 : v g.det ≠ 0 := left_ne_zero_of_mul_eq_one hgdet
    have h2 : v h.det ≠ 0 := left_ne_zero_of_mul_eq_one hhdet
    exact mul_pos ((v.nonneg _).lt_of_ne' h1) ((v.nonneg _).lt_of_ne' h2)
  refine le_of_mul_le_mul_right ?_ hab
  calc (⨆ s : Set.powersetCard ι (q + r), v (plucker (q + r) (Fin.append B C) s)) *
        (v g.det * v h.det) ≤ 1 := by rw [mul_comm]; exact hkey
    _ = (⨆ s : Set.powersetCard ι q, v (plucker q B s)) *
          (⨆ s : Set.powersetCard ι r, v (plucker r C s)) * (v g.det * v h.det) := by
        rw [show (⨆ s : Set.powersetCard ι q, v (plucker q B s)) *
              (⨆ s : Set.powersetCard ι r, v (plucker r C s)) * (v g.det * v h.det)
            = (v g.det * (⨆ s : Set.powersetCard ι q, v (plucker q B s))) *
              (v h.det * (⨆ s : Set.powersetCard ι r, v (plucker r C s))) from by ring,
          hgdet, hhdet, one_mul]

/-! ### Submodularity -/

/-- The first block scaled alone. -/
theorem plucker_append_mul_left (g : Matrix (Fin p) (Fin p) K) (A : Fin p → (ι → K))
    (B : Fin q → (ι → K)) :
    plucker (p + q) (Fin.append (fun i ↦ (g * Matrix.of A) i) B)
      = g.det • plucker (p + q) (Fin.append A B) := by
  have key := plucker_append_mul g 1 0 A B
  simp only [Matrix.det_one, mul_one, Matrix.zero_mul, zero_add, Matrix.one_mul] at key
  exact key

private theorem iSup_plucker_of_eq_smul {c : K} {X Y : Fin k → (ι → K)}
    (h : plucker k X = c • plucker k Y) :
    (⨆ s : Set.powersetCard ι k, v (plucker k X s))
      = v c * ⨆ s : Set.powersetCard ι k, v (plucker k Y s) := by
  rw [Real.mul_iSup_of_nonneg (v.nonneg c)]
  exact iSup_congr fun s ↦ by rw [h]; simp [smul_eq_mul, map_mul]

/-- With the first block normalized so that its minor on `s₀` is the identity, and the second block
reduced so that its `s₀`-columns vanish, every Plücker coordinate of the second block alone is a
minor of the stack — so the stack has the larger Plücker norm. -/
private theorem iSup_plucker_le_iSup_plucker_append {A : Fin p → (ι → K)} {B : Fin q → (ι → K)}
    {s₀ : Set.powersetCard ι p}
    (hA : (Matrix.of fun i j ↦ A i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j)) = 1)
    (hB : ∀ i j, B i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j) = 0) :
    (⨆ s : Set.powersetCard ι q, v (plucker q B s)) ≤
      ⨆ s : Set.powersetCard ι (p + q), v (plucker (p + q) (Fin.append A B) s) := by
  have hA' (a b : Fin p) :
      A a (Set.powersetCard.ofFinEmbEquiv.symm s₀ b) = (1 : Matrix (Fin p) (Fin p) K) a b := by
    rw [← hA]
    rfl
  refine Real.iSup_le (fun s ↦ ?_) (iSup_plucker_nonneg v _)
  set f : Fin (p + q) → ι := Fin.append (⇑(Set.powersetCard.ofFinEmbEquiv.symm s₀))
      (⇑(Set.powersetCard.ofFinEmbEquiv.symm s)) with hf
  have hblock : (Matrix.of fun i j ↦ Fin.append A B i (f j))
      = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1
          (Matrix.of fun i j ↦ A i (Set.powersetCard.ofFinEmbEquiv.symm s j)) 0
          (Matrix.of fun i j ↦ B i (Set.powersetCard.ofFinEmbEquiv.symm s j))) := by
    ext i j
    induction i using Fin.addCases with
    | left a =>
        induction j using Fin.addCases with
        | left b => simp [hf, hA']
        | right b => simp [hf]
    | right a =>
        induction j using Fin.addCases with
        | left b => simp [hf, hB]
        | right b => simp [hf]
  have hdet : (Matrix.of fun i j ↦ Fin.append A B i (f j)).det
      = (Matrix.of fun i j ↦ B i (Set.powersetCard.ofFinEmbEquiv.symm s j)).det := by
    rw [hblock, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  rw [plucker_apply, ← hdet]
  exact apply_det_le_iSup_plucker v _ f

omit [Fintype ι] [LinearOrder ι] in
/-- The arithmetic that turns the normalized inequality into the general one. -/
private theorem mul_le_mul_of_normalized {a nA nAB nAC nABC : ℝ} (ha : 0 < a) (hnA : a * nA = 1)
    (hnA' : 0 ≤ nA) (key : a * nABC ≤ a * nAB * (a * nAC)) : nABC * nA ≤ nAB * nAC := by
  have key2 : nABC ≤ a * (nAB * nAC) := by
    refine le_of_mul_le_mul_left ?_ ha
    calc a * nABC ≤ a * nAB * (a * nAC) := key
      _ = a * (a * (nAB * nAC)) := by ring
  calc nABC * nA ≤ a * (nAB * nAC) * nA := mul_le_mul_of_nonneg_right key2 hnA'
    _ = a * nA * (nAB * nAC) := by ring
    _ = nAB * nAC := by rw [hnA, one_mul]

/-- The submodular inequality once the first block has been normalized: its Plücker norm is `1`
and its minor on `s₀` is the identity matrix. Reducing the other two blocks against it — a row
operation, which changes no Plücker coordinate — makes their `s₀`-columns vanish, and then two
applications of submultiplicativity and two of `iSup_plucker_le_iSup_plucker_append` close the
chain. -/
private theorem iSup_plucker_submodular_normalized (hv : IsNonarchimedean v)
    {A : Fin p → (ι → K)} {s₀ : Set.powersetCard ι p}
    (hA : (Matrix.of fun i j ↦ A i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j)) = 1)
    (hAone : (⨆ s : Set.powersetCard ι p, v (plucker p A s)) = 1)
    (B : Fin q → (ι → K)) (C : Fin r → (ι → K)) :
    (⨆ s : Set.powersetCard ι (p + (q + r)),
          v (plucker (p + (q + r)) (Fin.append A (Fin.append B C)) s))
      ≤ (⨆ s : Set.powersetCard ι (p + q), v (plucker (p + q) (Fin.append A B) s)) *
          (⨆ s : Set.powersetCard ι (p + r), v (plucker (p + r) (Fin.append A C) s)) := by
  classical
  have hA' (a b : Fin p) :
      A a (Set.powersetCard.ofFinEmbEquiv.symm s₀ b) = (1 : Matrix (Fin p) (Fin p) K) a b := by
    rw [← hA]
    rfl
  have hAmul {m : ℕ} (X : Matrix (Fin m) (Fin p) K) (i : Fin m) (j : Fin p) :
      (X * Matrix.of A) i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j) = X i j := by
    simp [Matrix.mul_apply, hA', Matrix.one_apply]
  set xB : Matrix (Fin q) (Fin p) K :=
    Matrix.of fun i j ↦ B i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j) with hxB
  set xC : Matrix (Fin r) (Fin p) K :=
    Matrix.of fun i j ↦ C i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j) with hxC
  set B' : Fin q → (ι → K) := fun i ↦ ((-xB) * Matrix.of A + Matrix.of B) i with hB'
  set C' : Fin r → (ι → K) := fun i ↦ ((-xC) * Matrix.of A + Matrix.of C) i with hC'
  have hB'0 (i : Fin q) (j : Fin p) :
      B' i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j) = 0 := by
    rw [hB']
    simp [Matrix.add_apply, hAmul, hxB]
  have hC'0 (i : Fin r) (j : Fin p) :
      C' i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j) = 0 := by
    rw [hC']
    simp [Matrix.add_apply, hAmul, hxC]
  have hpB : plucker (p + q) (Fin.append A B') = plucker (p + q) (Fin.append A B) := by
    rw [hB']
    exact plucker_append_add (-xB) A B
  have hpC : plucker (p + r) (Fin.append A C') = plucker (p + r) (Fin.append A C) := by
    rw [hC']
    exact plucker_append_add (-xC) A C
  have hpBC : plucker (p + (q + r)) (Fin.append A (Fin.append B' C'))
      = plucker (p + (q + r)) (Fin.append A (Fin.append B C)) := by
    have hx : Fin.append B' C' = fun i ↦
        ((-(Matrix.of (Fin.append (fun i ↦ xB i) (fun i ↦ xC i)))) * Matrix.of A
          + Matrix.of (Fin.append B C)) i := by
      funext i j
      induction i using Fin.addCases with
      | left a => simp [hB', Matrix.add_apply, Matrix.mul_apply]
      | right b => simp [hC', Matrix.add_apply, Matrix.mul_apply]
    rw [hx]
    exact plucker_append_add _ A (Fin.append B C)
  calc (⨆ s : Set.powersetCard ι (p + (q + r)),
        v (plucker (p + (q + r)) (Fin.append A (Fin.append B C)) s))
      = ⨆ s : Set.powersetCard ι (p + (q + r)),
          v (plucker (p + (q + r)) (Fin.append A (Fin.append B' C')) s) := by rw [hpBC]
    _ ≤ (⨆ s : Set.powersetCard ι p, v (plucker p A s)) *
          ⨆ s : Set.powersetCard ι (q + r), v (plucker (q + r) (Fin.append B' C') s) :=
        iSup_plucker_append_le hv A (Fin.append B' C')
    _ = ⨆ s : Set.powersetCard ι (q + r), v (plucker (q + r) (Fin.append B' C') s) := by
        rw [hAone, one_mul]
    _ ≤ (⨆ s : Set.powersetCard ι q, v (plucker q B' s)) *
          ⨆ s : Set.powersetCard ι r, v (plucker r C' s) := iSup_plucker_append_le hv B' C'
    _ ≤ (⨆ s : Set.powersetCard ι (p + q), v (plucker (p + q) (Fin.append A B') s)) *
          ⨆ s : Set.powersetCard ι (p + r), v (plucker (p + r) (Fin.append A C') s) :=
        mul_le_mul (iSup_plucker_le_iSup_plucker_append hA hB'0)
          (iSup_plucker_le_iSup_plucker_append hA hC'0) (iSup_plucker_nonneg v C')
          (iSup_plucker_nonneg v _)
    _ = _ := by rw [hpB, hpC]

/-- **The Plücker norm is submodular at a nonarchimedean place.** For three families of vectors
stacked in the four ways that matter,

`‖p(A;B;C)‖ᵥ · ‖p(A)‖ᵥ ≤ ‖p(A;B)‖ᵥ · ‖p(A;C)‖ᵥ`.

This is the nonarchimedean half of the submodularity of the height of a subspace, and the
counterpart of `NumberField.InfinitePlace.sum_sq_plucker_append_mul_le`. Unlike the archimedean
half it is not Koteljanskii's inequality: there is no orthogonal projection at a finite place.
What replaces it is the normalization of `A` to an integral basis of its saturated lattice, after
which `‖p(A)‖ᵥ = 1`, the other two blocks can be reduced so that their columns on `A`'s pivot set
vanish, and the whole statement collapses to submultiplicativity applied twice. -/
theorem iSup_plucker_append_append_mul_le (hv : IsNonarchimedean v) (A : Fin p → (ι → K))
    (B : Fin q → (ι → K)) (C : Fin r → (ι → K)) :
    (⨆ s : Set.powersetCard ι (p + (q + r)),
          v (plucker (p + (q + r)) (Fin.append A (Fin.append B C)) s)) *
        (⨆ s : Set.powersetCard ι p, v (plucker p A s))
      ≤ (⨆ s : Set.powersetCard ι (p + q), v (plucker (p + q) (Fin.append A B) s)) *
          (⨆ s : Set.powersetCard ι (p + r), v (plucker (p + r) (Fin.append A C) s)) := by
  rcases eq_or_ne (plucker p A) 0 with hA0 | hA0
  · rw [iSup_plucker_eq_zero hA0, mul_zero]
    exact mul_nonneg (iSup_plucker_nonneg v _) (iSup_plucker_nonneg v _)
  obtain ⟨g, s₀, -, hgid, hgdet⟩ := exists_integral_basis v hA0
  have ha : 0 < v g.det := (v.nonneg _).lt_of_ne' (left_ne_zero_of_mul_eq_one hgdet)
  have hAone : (⨆ s : Set.powersetCard ι p, v (plucker p (fun i ↦ (g * Matrix.of A) i) s)) = 1 := by
    rw [iSup_plucker_of_eq_smul (plucker_mul g A)]
    exact hgdet
  have key := iSup_plucker_submodular_normalized hv hgid hAone B C
  rw [iSup_plucker_of_eq_smul (plucker_append_mul_left g A B),
    iSup_plucker_of_eq_smul (plucker_append_mul_left g A C),
    iSup_plucker_of_eq_smul (plucker_append_mul_left g A (Fin.append B C))] at key
  exact mul_le_mul_of_normalized ha hgdet (iSup_plucker_nonneg v A) key

end Nonarchimedean

end exteriorPower

/-! ### The finite places of a number field -/

namespace NumberField.FinitePlace

open exteriorPower

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι] {p q r : ℕ}

omit [Fintype ι] [LinearOrder ι] in
/-- A finite place is nonarchimedean, read as a statement about the underlying absolute value. -/
theorem isNonarchimedean_val (v : FinitePlace K) : IsNonarchimedean (v.val : K → ℝ) :=
  fun x y ↦ by simpa only [← coe_apply] using v.add_le x y

/-- **The finite local factor of the height of a subspace is submodular.** At a finite place `v` of
a number field, the local factor `maxₛ v(pₛ)` of the tuple of Plücker coordinates — the quantity
both normalizations of Layer 0 take at a finite place — obeys the inequality of the milestone for
three families of vectors stacked in the four ways that matter.

This is the finite half of the submodularity of the Arakelov height of a subspace; the archimedean
half is `NumberField.InfinitePlace.sum_sq_plucker_append_mul_le`. -/
theorem iSup_plucker_append_mul_le (v : FinitePlace K) (a : Fin p → (ι → K))
    (b : Fin q → (ι → K)) (c : Fin r → (ι → K)) :
    (⨆ s : Set.powersetCard ι (p + (q + r)),
          v (plucker (p + (q + r)) (Fin.append a (Fin.append b c)) s)) *
        (⨆ s : Set.powersetCard ι p, v (plucker p a s))
      ≤ (⨆ s : Set.powersetCard ι (p + q), v (plucker (p + q) (Fin.append a b) s)) *
          (⨆ s : Set.powersetCard ι (p + r), v (plucker (p + r) (Fin.append a c) s)) := by
  simpa only [← coe_apply] using
    exteriorPower.iSup_plucker_append_append_mul_le (isNonarchimedean_val v) a b c

end NumberField.FinitePlace

end

end Upstream37

-- Upstream file ArithmeticHeights/RowEntryHeight.lean
section Upstream38
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






-- Used only inside proofs: the finiteness of the support of the finite-place factor of a height.


/-!
# The height of a row space against the heights of the rows

The Arakelov height of the row space of a matrix is at most the product of the Arakelov heights of
its rows:

`H_Ar^row(A) ≤ ∏ᵢ H_Ar(Aᵢ)`,

and each row is in turn bounded by the height of the *entries*, `H_Ar(Aᵢ) ≤ √N · H(A)` with
`N` the number of columns. Together these turn the row-space bound of Layer 5.4 — which is what
Bombieri–Vaaler prove — into the bound in terms of the entries of `A` that applications quote.

The inequality is one bound per place, assembled by the product formula. At an **infinite** place
the local factor of the minor tuple is a Gram determinant, by Layer 3.4's Cauchy–Binet identity,
and the bound is Hadamard's inequality; at a **finite** place the local factor is the sup norm of
the minors, and the bound is the Leibniz formula together with the ultrametric inequality. Neither
half needs the two-block Fischer inequality: the fully split form is all that is used.

## Main results

* `exteriorPower.iSup_plucker_le_prod`: the nonarchimedean half, `maxₛ v(pₛ) ≤ ∏ᵢ maxⱼ v(Xᵢⱼ)`.
* `Matrix.sum_sq_plucker_row_le_prod`: the archimedean half at an infinite place of a number
  field, `∑ₛ v(pₛ)² ≤ ∏ᵢ ∑ⱼ v(Aᵢⱼ)²` — Hadamard's inequality, read through the embedding.
* `Matrix.arakelovMulHeight_plucker_row_le_prod`: the assembled global inequality for the tuple of
  maximal minors, and `Matrix.arakelovMulHeight_span_range_row_le_prod` for the row space itself.
* `Matrix.arakelovMulHeight_row_le` and `Matrix.arakelovMulHeight_span_range_row_le_pow`: the
  passage to the height of the entries, where the `√N` of Layer 5.5 is produced. The exponent
  there is the rank of `A`, not its number of rows, and the statement carries no hypothesis.

## Implementation notes

⚠ **The archimedean half is Hadamard's inequality at a complex place, not at a real one.** The
local factor at an infinite place `v` is `∑ₛ v(pₛ)²` with `v x = ‖σ x‖` for the embedding `σ`
attached to `v`, so the Gram matrix that Cauchy–Binet produces is `σA (σA)ᴴ` — the conjugate
transpose — whatever the kind of `v`. Layer 3.4's `Matrix.det_mul_transpose_self_le_prod` is an
inequality in an *ordered* field and does not apply. What is used here is
`Matrix.sum_sq_norm_plucker_row_le_prod`, the Hermitian form, which Layer 3.4 deduces from the
real one by realification; a real place needs no separate treatment, since there the embedding
lands in `ℝ` and the two Gram matrices agree.

⚠ **The two halves are bounded by products over the rows, and the product formula then has to
cross a `Finset.prod` with a `finprod`.** At the infinite places that is `Finset.prod_comm`; at
the finite places it is `finprod_prod_comm`, which needs each row's factor to have finite
multiplicative support — and, on the other side, `finprod_le_finprod₀` needs the *product over the
rows* to have finite multiplicative support as well, which is `Function.hasFiniteMulSupport_prod`.

⚠ **Every row of a matrix with a nonzero Plücker point is nonzero**, and that is what lets the
displayed formula for the Arakelov height be used on both sides. The junk value `1` at the zero
tuple is not an obstruction in the other direction either: if the minors all vanish the left-hand
side is `1` and the right-hand side is a product of numbers `≥ 1`.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
2.9.8 and the proof of Corollary 2.9.9, where `H_Ar^row(A) ≤ ∏ₘ H_Ar(A_m)` and
`H_Ar(A_m) ≤ √N H(A)` are the two steps from the row-space bound to the entry bound.
W. M. Schmidt, "On heights of algebraic subspaces and diophantine approximations",
*Annals of Mathematics* **85** (1967), 430–472, §2 Lemma 2. E. Bombieri and J. Vaaler,
"On Siegel's lemma", *Inventiones Mathematicae* **73** (1983), 11–32, Theorem 9.

This is Layer 5.5 (infrastructure) of the `ArithmeticHeights` roadmap.
-/

section

open Finset Matrix Module NumberField Real

namespace Function

/-- A finite product of functions with finite multiplicative support has finite multiplicative
support. -/
theorem hasFiniteMulSupport_prod {α β M : Type*} [CommMonoid M] (s : Finset β) (f : β → α → M)
    (h : ∀ b ∈ s, (f b).HasFiniteMulSupport) :
    (fun a ↦ ∏ b ∈ s, f b a).HasFiniteMulSupport := by
  classical
  induction s using Finset.induction with
  | empty => simp [Function.HasFiniteMulSupport]
  | insert b s hb ih =>
      have h1 := (h b (Finset.mem_insert_self b s)).mul
        (ih fun c hc ↦ h c (Finset.mem_insert_of_mem hc))
      simp only [Finset.prod_insert hb]
      exact h1

end Function

namespace exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}

/-- **The nonarchimedean half.** At a nonarchimedean absolute value the largest maximal minor of a
family of `k` vectors is at most the product of the largest entries of the vectors: the Leibniz
formula writes each minor as a sum of products of one entry from each vector, a sum is no larger
than its largest term, and the permutation is a bijection of the rows. -/
theorem iSup_plucker_le_prod {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (X : Fin k → (ι → K)) :
    (⨆ s : Set.powersetCard ι k, v (plucker k X s)) ≤ ∏ i, ⨆ j, v (X i j) := by
  have hnn : ∀ i, (0 : ℝ) ≤ ⨆ j, v (X i j) := fun i ↦ Real.iSup_nonneg fun j ↦ v.nonneg _
  refine Real.iSup_le (fun s ↦ ?_) (Finset.prod_nonneg fun i _ ↦ hnn i)
  rw [plucker_apply, Matrix.det_apply']
  refine (hv.apply_sum_le_sup Finset.univ_nonempty).trans (Finset.sup'_le _ _ fun σ _ ↦ ?_)
  rw [map_mul]
  have h1 : v ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
  rw [h1, one_mul, map_prod]
  calc ∏ i, v (Matrix.of (fun i j ↦ X i (Set.powersetCard.ofFinEmbEquiv.symm s j)) (σ i) i)
      ≤ ∏ i, ⨆ j, v (X (σ i) j) :=
        Finset.prod_le_prod₀ (fun i _ ↦ v.nonneg _) fun i _ ↦ Finite.le_ciSup_of_le _ le_rfl
    _ = ∏ i, ⨆ j, v (X i j) := Equiv.prod_comp σ fun i ↦ ⨆ j, v (X i j)

end exteriorPower

namespace Matrix

open exteriorPower

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

omit [NumberField K] in
/-- **The archimedean half.** At an infinite place the local factor of the tuple of maximal minors
is the Gram determinant of the rows read through the embedding, and the bound is Hadamard's
inequality in its Hermitian form — which covers a real place as well, the embedding there landing
in `ℝ`. -/
theorem sum_sq_plucker_row_le_prod (v : InfinitePlace K) (A : Matrix (Fin m) ι K) :
    ∑ s : Set.powersetCard ι m, v (plucker m A.row s) ^ 2 ≤ ∏ i, ∑ j, v (A i j) ^ 2 := by
  have h := Matrix.sum_sq_norm_plucker_row_le_prod (A.map v.embedding)
  simpa only [Matrix.plucker_row_map, Matrix.map_apply, InfinitePlace.norm_embedding_eq] using h

omit [NumberField K] in
/-- A matrix with a nonzero Plücker point has no zero row. -/
theorem row_ne_zero_of_plucker_row_ne_zero {A : Matrix (Fin m) ι K}
    (h0 : plucker m A.row ≠ 0) (i : Fin m) : A i ≠ 0 := by
  intro hi
  apply h0
  funext s
  rw [Pi.zero_apply, Matrix.plucker_row_eq_det_submatrix]
  refine Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ ?_
  rw [Matrix.submatrix_apply]
  exact congrFun hi _

/-- **The Arakelov height of the tuple of maximal minors is at most the product of the Arakelov
heights of the rows.** This is Bombieri–Gubler 2.9.8: the two local bounds above, assembled over
all places. No hypothesis is needed — if the minors all vanish the left-hand side is the junk
value `1`, and every factor on the right is at least `1`. -/
theorem arakelovMulHeight_plucker_row_le_prod (A : Matrix (Fin m) ι K) :
    NumberField.arakelovMulHeight (plucker m A.row)
      ≤ ∏ i, NumberField.arakelovMulHeight (A i) := by
  classical
  rcases eq_or_ne (plucker m A.row) 0 with h0 | h0
  · rw [h0, NumberField.arakelovMulHeight_zero]
    exact Finset.one_le_prod₀ fun _ _ ↦ NumberField.one_le_arakelovMulHeight _
  have hrow : ∀ i, A i ≠ 0 := row_ne_zero_of_plucker_row_ne_zero h0
  have hfinp : (fun v : FinitePlace K ↦
      ⨆ s : Set.powersetCard ι m, v (plucker m A.row s)).HasFiniteMulSupport :=
    Height.finiteSupSupport h0
  have hfini : ∀ i, (fun v : FinitePlace K ↦ ⨆ j, v (A i j)).HasFiniteMulSupport :=
    fun i ↦ Height.finiteSupSupport (hrow i)
  have hexp : (∏ i, NumberField.arakelovMulHeight (A i))
      = (∏ i, ∏ v : InfinitePlace K, (∑ j, v (A i j) ^ 2) ^ (v.mult / 2 : ℝ))
        * ∏ i, ∏ᶠ v : FinitePlace K, ⨆ j, v (A i j) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ NumberField.arakelovMulHeight_eq (hrow i)
  rw [NumberField.arakelovMulHeight_eq h0, hexp]
  refine mul_le_mul ?_ ?_ ?_ ?_
  · rw [Finset.prod_comm]
    refine Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ ?_
    rw [Real.finsetProd_rpow _ _ (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity) _]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun s _ ↦ by positivity)
      (sum_sq_plucker_row_le_prod v A) (by positivity)
  · rw [← finprod_prod_comm Finset.univ (fun (v : FinitePlace K) i ↦ ⨆ j, v (A i j))
      fun i _ ↦ hfini i]
    refine finprod_le_finprod₀ hfinp (fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
      (Function.hasFiniteMulSupport_prod _ _ fun i _ ↦ hfini i) fun v ↦ ?_
    exact iSup_plucker_le_prod (NumberField.FinitePlace.add_le v) A.row
  · exact _root_.finprod_nonneg fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
  · positivity

/-- **The Arakelov height of the row space is at most the product of the Arakelov heights of the
rows.** The rows must be independent for the row space to have the minors of `A` as its Plücker
coordinates; that is the only role of the hypothesis. -/
theorem arakelovMulHeight_span_range_row_le_prod {A : Matrix (Fin m) ι K}
    (hA : LinearIndependent K A.row) :
    (Submodule.span K (Set.range A.row)).arakelovMulHeight
      ≤ ∏ i, NumberField.arakelovMulHeight (A i) := by
  rw [Matrix.arakelovMulHeight_span_range_row hA]
  refine le_trans (le_of_eq ?_) (arakelovMulHeight_plucker_row_le_prod A)
  exact congrArg _ (funext fun s ↦ (Matrix.plucker_row_eq_det_submatrix A s).symm)

/-- **2.9.8 with no hypothesis at all.** A dependent family of rows spans the row space of one of
its independent subfamilies, by `Matrix.exists_submatrix_row_linearIndependent`, and the rows it
drops contribute factors at least `1`; so the inequality holds for every matrix. -/
theorem arakelovMulHeight_span_range_row_le_prod' (A : Matrix (Fin m) ι K) :
    (Submodule.span K (Set.range A.row)).arakelovMulHeight
      ≤ ∏ i, NumberField.arakelovMulHeight (A i) := by
  classical
  obtain ⟨R, f, hR, hind, hspan⟩ := Matrix.exists_submatrix_row_linearIndependent A
  have hinj : Function.Injective f := fun a b hab ↦
    hind.injective (funext fun j ↦ by simp [Matrix.submatrix_apply, hab])
  rw [← hspan]
  refine (arakelovMulHeight_span_range_row_le_prod hind).trans ?_
  calc ∏ i : Fin R, NumberField.arakelovMulHeight ((A.submatrix f id) i)
      = ∏ i : Fin R, NumberField.arakelovMulHeight (A (f i)) := rfl
    _ = ∏ i ∈ Finset.univ.image f, NumberField.arakelovMulHeight (A i) :=
        (Finset.prod_image (f := fun i ↦ NumberField.arakelovMulHeight (A i))
          hinj.injOn).symm
    _ ≤ ∏ i, NumberField.arakelovMulHeight (A i) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.image f))]
        exact le_mul_of_one_le_left
          (Finset.prod_nonneg fun i _ ↦ (NumberField.arakelovMulHeight_pos _).le)
          (Finset.one_le_prod₀ fun i _ ↦ NumberField.one_le_arakelovMulHeight _)

omit [Fintype ι] [LinearOrder ι] in
/-- A row of a matrix has height at most the height of the matrix, which is the height of the
tuple of *all* its entries. -/
theorem mulHeight_row_le [Finite ι] (A : Matrix (Fin m) ι K) (i : Fin m) :
    Height.mulHeight (A i) ≤ Matrix.mulHeight A := by
  rw [Matrix.mulHeight]
  exact Height.mulHeight_comp_le (fun j ↦ (i, j)) fun q : Fin m × ι ↦ A q.1 q.2

omit [LinearOrder ι] in
/-- **A row in the Arakelov normalization against the height of the entries.** The constant is
`N ^ (d / 2)` with `N` the number of columns and `d = [K : ℚ]`, which is `√N` in the absolute
normalization — the `√N` that Layer 5.5 puts in place of the `N` of the classical Siegel lemma. -/
theorem arakelovMulHeight_row_le [Nonempty ι] (A : Matrix (Fin m) ι K) (i : Fin m) :
    NumberField.arakelovMulHeight (A i)
      ≤ (Fintype.card ι : ℝ) ^ ((Height.totalWeight K : ℝ) / 2) * Matrix.mulHeight A :=
  (NumberField.arakelovMulHeight_le_mulHeight (A i)).trans
    (mul_le_mul_of_nonneg_left (mulHeight_row_le A i) (by positivity))

/-- **The row-space height against the height of the entries**, the form Layer 5.5 consumes: with
`R = rank A`, `N` columns and `d = [K : ℚ]`, `H_Ar^row(A) ≤ (N ^ (d / 2) · H(A)) ^ R`.

The exponent is the **rank** and not the number of rows: the bound is paid on a maximal
independent family of rows, `Matrix.exists_submatrix_row_linearIndependent`, which spans the same
row space. No hypothesis on `A` is needed. -/
theorem arakelovMulHeight_span_range_row_le_pow [Nonempty ι] (A : Matrix (Fin m) ι K) :
    (Submodule.span K (Set.range A.row)).arakelovMulHeight
      ≤ ((Fintype.card ι : ℝ) ^ ((Height.totalWeight K : ℝ) / 2) * Matrix.mulHeight A) ^ A.rank
    := by
  obtain ⟨R, f, hR, hind, hspan⟩ := Matrix.exists_submatrix_row_linearIndependent A
  rw [← hspan, hR]
  refine (arakelovMulHeight_span_range_row_le_prod hind).trans ?_
  calc ∏ i : Fin R, NumberField.arakelovMulHeight ((A.submatrix f id) i)
      ≤ ∏ _i : Fin R, (Fintype.card ι : ℝ) ^ ((Height.totalWeight K : ℝ) / 2)
          * Matrix.mulHeight A :=
        Finset.prod_le_prod₀ (fun i _ ↦ (NumberField.arakelovMulHeight_pos _).le)
          fun i _ ↦ arakelovMulHeight_row_le A (f i)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Matrix

namespace Submodule

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **2.9.8 for an arbitrary finite family.** The height of the span is at most the product of the
Arakelov heights of the generators, whatever the index type and whatever their dependences. This
is the form Layer 5.6 consumes, its generators being indexed by a product rather than by
`Fin m`. -/
theorem arakelovMulHeight_span_range_le_prod {μ : Type*} [Fintype μ] (v : μ → (ι → K)) :
    (Submodule.span K (Set.range v)).arakelovMulHeight
      ≤ ∏ i, NumberField.arakelovMulHeight (v i) := by
  let e : Fin (Fintype.card μ) ≃ μ := (Fintype.equivFin μ).symm
  have hrange :
      Set.range (Matrix.of fun l ↦ v (e l) : Matrix (Fin (Fintype.card μ)) ι K).row
        = Set.range v := by
    rw [show (Matrix.of fun l ↦ v (e l) : Matrix (Fin (Fintype.card μ)) ι K).row = v ∘ e from rfl,
      Set.range_comp, e.range_eq_univ, Set.image_univ]
  rw [← hrange]
  exact (Matrix.arakelovMulHeight_span_range_row_le_prod' _).trans
    (le_of_eq (Equiv.prod_comp e fun i ↦ NumberField.arakelovMulHeight (v i)))

end Submodule

end

end Upstream38

-- Upstream file ArithmeticHeights/BombieriVaalerEntries.lean
section Upstream39
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# Siegel's lemma in terms of the entries: the corollaries applications quote

Layer 5.4 bounds a basis of the solution space of `A x = 0` by the Arakelov height of the *row
space* of `A`. That is what Bombieri and Vaaler prove, and it is not what an application has in
hand: an application knows the entries of `A`. This file makes the exchange, by Layer 5.5's
inequality `H_Ar^row(A) ≤ ∏ᵢ H_Ar(Aᵢ) ≤ (√N · H(A)) ^ R`, and states the two corollaries the
literature quotes — Bombieri–Gubler Corollary 2.9.9 and its single-solution form.

With `N` columns, `R = N − dim ker A` independent rows, `d = [K : ℚ]` and `D` the discriminant:

`∏ₗ H(xₗ) ≤ |D| ^ ((N − R) / (2 d)) · (√N · H(A)) ^ R`,

and hence a single nonzero integral solution with

`H(x) ≤ |D| ^ (1 / (2 d)) · (√N · H(A)) ^ (R / (N − R))`.

All heights here are absolute, `NumberField.absMulHeight`; `H(A)` is `Matrix.mulHeight` in the
absolute normalization, the sup-norm height of the tuple of *entries*.

## Main results

* `NumberField.exists_basis_ker_prod_absMulHeight_le_entries`: the product bound in terms of the
  entries, Bombieri–Gubler Corollary 2.9.9.
* `NumberField.exists_ne_zero_mem_ker_absMulHeight_le`: the single-solution form, the statement
  transcendence and Diophantine-approximation arguments import, and
  `NumberField.exists_ne_zero_mem_ker_absMulHeight_le_of_linearIndependent_row` for a matrix whose
  rank is read off its rows.
* `Matrix.finrank_ker_mulVecLin`: the rank–nullity bookkeeping that makes `N − R` the dimension of
  the kernel.

## Implementation notes

⚠ **Over `ℚ` this replaces the `N` of the classical Siegel lemma by `√N`, and that is the
acceptance test for the whole of Layer 5.** Layer 5.1's
`Matrix.exists_ne_zero_mulVec_eq_zero_mulHeight_le` produces a solution of height at most
`(N · B) ^ (R / (N − R))` with `B` a bound on the entries; with `discr ℚ = 1` and `[ℚ : ℚ] = 1`
the bound here reads `(√N · H(A)) ^ (R / (N − R))`, and `H(A) ≤ B`. The example at the end of
this file is that specialization. The `√N` is not an artefact of the route: it is
`‖·‖₂ ≤ √N ‖·‖_∞` at each archimedean place, applied once per row, and it is the only place a
cardinality is paid at all.

⚠ **No rank hypothesis is needed, and the exponent is the rank and not the number of rows.**
Bombieri–Gubler's Corollary 2.9.7 obtains the non-maximal-rank case "by restricting to `R`
independent rows", and that restriction is done once, inside
`Matrix.exists_submatrix_row_linearIndependent`, rather than being imposed on the user: a maximal
independent family of rows spans the same row space, so the row-space height is paid `rank A`
times. Layer 5.4 already carries no hypothesis on `A`, its bound being in terms of the row-space
height, which is defined for every matrix; what would need a hypothesis is only the identification
of that height with the tuple of `m × m` minors, and that identification is not used here.
`NumberField.exists_ne_zero_mem_ker_absMulHeight_le_of_linearIndependent_row` is the special case
in which the rank is read off the rows, which is the shape the roadmap states.

⚠ **The single-solution form is extraction from the product, and it needs `H ≥ 1`.** From
`∏ₗ H(xₗ) ≤ C` with `k` factors, the smallest factor satisfies `H(x)ᵏ ≤ ∏ₗ H(xₗ) ≤ C`; this is
where `NumberField.one_le_absMulHeight` is used, and it is why the exponent of the bound is
`R / (N − R)` and not `R`. It also needs `k > 0`, which is `m < N`: with `m = N` and `A`
of full rank the only solution is `0` and the statement is false as stated.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
2.9.8, Corollary 2.9.7 and Corollary 2.9.9. E. Bombieri and J. Vaaler, "On Siegel's lemma",
*Inventiones Mathematicae* **73** (1983), 11–32, Theorem 9 and its corollaries.
M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*, Springer GTM 201 (2000),
Lemma D.4.1, the `K = ℚ` case with the classical constant.

This is Layer 5.5 of the `ArithmeticHeights` roadmap.
-/

section

open Finset Matrix Module NumberField Real

namespace Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {m : ℕ}

/-- **Rank–nullity, in the form Layer 5.5 needs it.** The solution space of `A x = 0` has
dimension `N − rank A`, with `N` the number of columns. `Matrix.rank` is by definition the rank of
`A.mulVecLin`, so nothing but Mathlib's rank–nullity theorem is used. -/
theorem finrank_ker_mulVecLin {μ : Type*} (A : Matrix μ ι K) :
    finrank K (LinearMap.ker A.mulVecLin) = Fintype.card ι - A.rank := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, ← Matrix.rank] at h
  omega

end Matrix

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

/-- The Arakelov height of the row space, in the absolute normalization, against the absolute
sup-norm height of the entries: `H_Ar^row(A) ^ (1/d) ≤ (√N · H(A) ^ (1/d)) ^ m`. This is the one
step of Layer 5.5 that produces the `√N`. -/
theorem arakelovMulHeight_span_range_row_rpow_le [Nonempty ι] (A : Matrix (Fin m) ι K) :
    (Submodule.span K (Set.range A.row)).arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹
      ≤ (Real.sqrt (Fintype.card ι) * A.mulHeight ^ (finrank ℚ K : ℝ)⁻¹) ^ A.rank := by
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hH : (0 : ℝ) < A.mulHeight := Matrix.mulHeight_pos A
  set X : ℝ := (Fintype.card ι : ℝ) ^ ((Height.totalWeight K : ℝ) / 2) * A.mulHeight with hXdef
  have hX0 : 0 < X := by rw [hXdef]; positivity
  have hXrpow : X ^ (finrank ℚ K : ℝ)⁻¹
      = Real.sqrt (Fintype.card ι) * A.mulHeight ^ (finrank ℚ K : ℝ)⁻¹ := by
    rw [hXdef, Real.mul_rpow (by positivity) hH.le, ← Real.rpow_mul hcard.le,
      totalWeight_eq_finrank, Real.sqrt_eq_rpow]
    congr 2
    have : ((finrank ℚ K : ℝ)) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    field_simp
  have hpow : (X ^ A.rank) ^ (finrank ℚ K : ℝ)⁻¹ = (X ^ (finrank ℚ K : ℝ)⁻¹) ^ A.rank := by
    rw [← Real.rpow_natCast X A.rank, ← Real.rpow_natCast (X ^ (finrank ℚ K : ℝ)⁻¹) A.rank,
      ← Real.rpow_mul hX0.le, ← Real.rpow_mul hX0.le, mul_comm]
  calc (Submodule.span K (Set.range A.row)).arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹
      ≤ (X ^ A.rank) ^ (finrank ℚ K : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Submodule.arakelovMulHeight_pos _).le
          (Matrix.arakelovMulHeight_span_range_row_le_pow A) (by positivity)
    _ = _ := by rw [hpow, hXrpow]

open scoped Classical in
/-- **Layer 5.5 — the entry-height corollary** (Bombieri–Gubler, Corollary 2.9.9). A basis of the
solution space of `A x = 0` with coordinates integral over `ℤ` and

`∏ₗ H(xₗ) ≤ |D| ^ (k / (2 d)) · (√N · H(A)) ^ m`,

all heights absolute, `H(A)` the height of the *entries* of `A` and `k = dim ker A = N − m`. -/
theorem exists_basis_ker_prod_absMulHeight_le_entries [Nonempty ι] (A : Matrix (Fin m) ι K)
    {k : ℕ} (hk : finrank K (LinearMap.ker A.mulVecLin) = k) :
    ∃ b : Basis (Fin k) K ↥(LinearMap.ker A.mulVecLin),
      (∀ l j, IsIntegral ℤ ((b l : ι → K) j)) ∧
      (∏ l, absMulHeight fun j ↦ (b l : ι → K) j) ≤
        |(NumberField.discr K : ℝ)| ^ ((k : ℝ) / (2 * finrank ℚ K))
          * (Real.sqrt (Fintype.card ι) * A.mulHeight ^ (finrank ℚ K : ℝ)⁻¹) ^ A.rank := by
  obtain ⟨b, hint, hle⟩ := exists_basis_ker_prod_absMulHeight_le A hk
  refine ⟨b, hint, hle.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (arakelovMulHeight_span_range_row_rpow_le A)
    (Real.rpow_nonneg (abs_nonneg _) _)

open scoped Classical in
/-- **Layer 5.5 — a single small solution** (Bombieri–Gubler, Corollary 2.9.9). With `N` columns,
`m < N` independent rows and `d = [K : ℚ]`, the system `A x = 0` has a nonzero solution with
coordinates integral over `ℤ` and

`H(x) ≤ |D| ^ (1 / (2 d)) · (√N · H(A)) ^ (m / (N − m))`,

absolute heights throughout. Over `ℚ` this is the classical Siegel lemma with `√N` in place of
`N`. -/
theorem exists_ne_zero_mem_ker_absMulHeight_le (A : Matrix (Fin m) ι K)
    (hm : A.rank < Fintype.card ι) :
    ∃ x : ι → K, x ≠ 0 ∧ A.mulVec x = 0 ∧ (∀ j, IsIntegral ℤ (x j)) ∧
      absMulHeight x ≤
        |(NumberField.discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹
          * (Real.sqrt (Fintype.card ι) * A.mulHeight ^ (finrank ℚ K : ℝ)⁻¹) ^
              ((A.rank : ℝ) / (Fintype.card ι - A.rank)) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (Nat.zero_le A.rank |>.trans_lt hm)
  set k : ℕ := Fintype.card ι - A.rank with hkdef
  have hk : finrank K (LinearMap.ker A.mulVecLin) = k := Matrix.finrank_ker_mulVecLin A
  have hk0 : 0 < k := by omega
  have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk0.ne'
  obtain ⟨b, hint, hle⟩ := exists_basis_ker_prod_absMulHeight_le_entries A hk
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.1 hk0
  obtain ⟨l₀, hl₀⟩ := Finite.exists_min fun l : Fin k ↦ absMulHeight fun j ↦ (b l : ι → K) j
  set C : ℝ := Real.sqrt (Fintype.card ι) * A.mulHeight ^ (finrank ℚ K : ℝ)⁻¹ with hCdef
  have hC0 : 0 < C := by
    rw [hCdef]
    have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hH : (0 : ℝ) < A.mulHeight := Matrix.mulHeight_pos A
    positivity
  set H : ℝ := absMulHeight fun j ↦ (b l₀ : ι → K) j with hHdef
  have hH1 : 1 ≤ H := one_le_absMulHeight _
  have hpow : H ^ k ≤ |(NumberField.discr K : ℝ)| ^ ((k : ℝ) / (2 * finrank ℚ K)) * C ^ A.rank
      := by
    refine le_trans ?_ hle
    calc H ^ k = ∏ _l : Fin k, H := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ l, absMulHeight fun j ↦ (b l : ι → K) j :=
          Finset.prod_le_prod₀ (fun l _ ↦ by positivity) fun l _ ↦ hl₀ l
  have hfinal : H ≤ |(NumberField.discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹
      * C ^ ((A.rank : ℝ) / (Fintype.card ι - A.rank)) := by
    have hstep := Real.rpow_le_rpow (by positivity) hpow
      (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by linarith) hk0.ne'] at hstep
    refine hstep.trans (le_of_eq ?_)
    have hD : (|(NumberField.discr K : ℝ)| ^ ((k : ℝ) / (2 * finrank ℚ K))) ^ ((k : ℝ)⁻¹)
        = |(NumberField.discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹ := by
      rw [← Real.rpow_mul (abs_nonneg _)]
      congr 1
      field_simp
    have hCk : (C ^ A.rank) ^ ((k : ℝ)⁻¹)
        = C ^ ((A.rank : ℝ) / (Fintype.card ι - A.rank)) := by
      rw [← Real.rpow_natCast C A.rank, ← Real.rpow_mul hC0.le]
      congr 1
      rw [hkdef, Nat.cast_sub hm.le]
      field_simp
    rw [Real.mul_rpow (by positivity) (by positivity), hD, hCk]
  refine ⟨fun j ↦ (b l₀ : ι → K) j, ?_, ?_, hint l₀, hfinal⟩
  · intro h0
    refine b.ne_zero l₀ ?_
    ext j
    exact congrFun h0 j
  · have hmem := (b l₀).2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem
    exact hmem

open scoped Classical in
/-- **Layer 5.5 with the rank read off the rows**, the shape the roadmap states: `m` independent
rows and `m < N` give a nonzero integral solution of height at most
`|D| ^ (1 / (2 d)) · (√N · H(A)) ^ (m / (N − m))`. -/
theorem exists_ne_zero_mem_ker_absMulHeight_le_of_linearIndependent_row (A : Matrix (Fin m) ι K)
    (hA : LinearIndependent K A.row) (hm : m < Fintype.card ι) :
    ∃ x : ι → K, x ≠ 0 ∧ A.mulVec x = 0 ∧ (∀ j, IsIntegral ℤ (x j)) ∧
      absMulHeight x ≤
        |(NumberField.discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹
          * (Real.sqrt (Fintype.card ι) * A.mulHeight ^ (finrank ℚ K : ℝ)⁻¹) ^
              ((m : ℝ) / (Fintype.card ι - m)) := by
  have hr : A.rank = m := (Matrix.linearIndependent_row_iff_rank_eq A).1 hA
  have h := exists_ne_zero_mem_ker_absMulHeight_le A (by rw [hr]; exact hm)
  rwa [hr] at h

end NumberField

/-!
### Examples

The acceptance test the roadmap states for the whole of Layer 5: over `ℚ` the classical `N` of
Siegel's lemma becomes `√N`.
-/

section Examples

open Matrix Module NumberField Real

/-- **Acceptance test: over `ℚ` the bound is `(√N · H(A)) ^ (m / (N − m))`.** The discriminant is
`1` and the degree is `1`, so both exponents collapse and what is left is the classical shape of
Siegel's lemma with `√N` in place of `N` — which is Bombieri and Vaaler's improvement, and the
whole point of Layers 5.2–5.5. A development in which the two normalizations of Layer 0 have been
interchanged produces `N` here and is refuted. -/
example {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ} (A : Matrix (Fin m) ι ℚ)
    (hA : LinearIndependent ℚ A.row) (hm : m < Fintype.card ι) :
    ∃ x : ι → ℚ, x ≠ 0 ∧ A.mulVec x = 0 ∧ (∀ j, IsIntegral ℤ (x j)) ∧
      NumberField.absMulHeight x ≤
        (Real.sqrt (Fintype.card ι) * A.mulHeight) ^ ((m : ℝ) / (Fintype.card ι - m)) := by
  obtain ⟨x, hx0, hker, hint, hle⟩ :=
    NumberField.exists_ne_zero_mem_ker_absMulHeight_le_of_linearIndependent_row A hA hm
  refine ⟨x, hx0, hker, hint, hle.trans (le_of_eq ?_)⟩
  rw [NumberField.discr_rat, CommSemiring.finrank_self]
  norm_num

/-- **Conformance.** The two statements of the milestone: the product bound over a basis of the
solution space, and the single small solution extracted from it. -/
example {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    {m : ℕ} (A : Matrix (Fin m) ι K) {k : ℕ} (hk : finrank K (LinearMap.ker A.mulVecLin) = k)
    (hm : A.rank < Fintype.card ι) :
    (∃ b : Basis (Fin k) K ↥(LinearMap.ker A.mulVecLin),
        (∀ l j, IsIntegral ℤ ((b l : ι → K) j)) ∧
        (∏ l, NumberField.absMulHeight fun j ↦ (b l : ι → K) j) ≤
          |(NumberField.discr K : ℝ)| ^ ((k : ℝ) / (2 * finrank ℚ K))
            * (Real.sqrt (Fintype.card ι) * A.mulHeight ^ (finrank ℚ K : ℝ)⁻¹) ^ A.rank) ∧
      ∃ x : ι → K, x ≠ 0 ∧ A.mulVec x = 0 ∧ (∀ j, IsIntegral ℤ (x j)) ∧
        NumberField.absMulHeight x ≤
          |(NumberField.discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹
            * (Real.sqrt (Fintype.card ι) * A.mulHeight ^ (finrank ℚ K : ℝ)⁻¹) ^
                ((A.rank : ℝ) / (Fintype.card ι - A.rank)) :=
  ⟨NumberField.exists_basis_ker_prod_absMulHeight_le_entries A hk,
    NumberField.exists_ne_zero_mem_ker_absMulHeight_le A hm⟩

end Examples

end

end Upstream39

-- Upstream file ArithmeticHeights/RestrictScalars.lean
section Upstream40
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/



/-!
# Restriction of scalars for a linear system, and the row space over a subfield

Let `F / K` be a finite extension of number fields of degree `r` and let `A` be an `M × N` matrix
with entries in `F`. A vector `x ∈ K ^ N` solves `A x = 0` exactly when it solves the `r M × N`
system over `K` obtained by writing each entry of `A` in a `K`-basis of `F`. That system is
`Matrix.restrictScalars`, and this file proves the inequality Layer 5.6 needs about the height of
its row space:

`H_Ar^row(restrictScalars e A) ≤ ∏ᵢ H_Ar(Aᵢ) ^ r`,

all heights **absolute**, the left-hand side computed over `K` and the right-hand side over `F`.

The proof is Bombieri and Gubler's. Over a field `L` containing all `r` conjugates of `F` over `K`,
the matrix of conjugates

`Ã = (σ_u (A i j))_{(i,u), j}`

is `Ω · restrictScalars e A` with `Ω` the block-diagonal matrix of the `r × r` matrix
`(σ_u (e t))`, which is invertible because the discriminant of a separable extension does not
vanish. So `Ã` and `restrictScalars e A` have the same row space over `L`, which is the base
change of the row space over `K`; the absolute height of a subspace does not change under base
change; and 2.9.8 over `L` bounds it by `∏_{i,u} H_Ar(σ_u (A i)) = ∏ᵢ H_Ar(Aᵢ) ^ r`, the absolute
Arakelov height being invariant under an embedding.

## Main definitions

* `Matrix.restrictScalars`: the `r M × N` system over `K` equivalent to `A x = 0` on `K ^ N`.
* `Matrix.mulVecRestrict`: the `K`-linear map `x ↦ A x` on `K`-rational vectors, so that the
  solution space is a kernel stated without reference to a basis of `F / K`.
* `Matrix.conjugate`, `Matrix.embMatrix`, `Matrix.blockEmbMatrix`: the matrix of conjugates and
  the two matrices of embeddings that relate it to `Matrix.restrictScalars`.

## Main results

* `Matrix.ker_mulVecLin_restrictScalars`: the two solution spaces agree.
* `Submodule.arakelovMulHeight_span_range_comp_algebraMap_rpow`: the absolute Arakelov height of a
  subspace does not change under base change.
* `Matrix.arakelovMulHeight_span_restrictScalars_rpow_le'`: the displayed inequality, with no
  auxiliary field in the statement.
* `Matrix.finrank_range_mulVecRestrict_le` and `Matrix.le_finrank_ker_mulVecRestrict`: the
  `K`-rank of the descended system is at most `r · rank A`, so its solution space has dimension
  at least `N − r · rank A`. Added for Layer 5.7.

## Implementation notes

⚠ **The auxiliary field is built inside the proof and never appears in a statement.** It is the
compositum of the images of the `r` embeddings `F →ₐ[K] AlgebraicClosure K`, an
`IntermediateField` of the algebraic closure, finite over `K` because a finite supremum of finite
intermediate fields is finite, hence a number field. Taking a normal closure would do as well and
costs more: nothing below uses normality, only that all `r` conjugates are present.

⚠ **The invertibility of the matrix of embeddings is the non-vanishing of the discriminant**, and
that statement lives in Mathlib only over an algebraically closed field
(`Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two`). The determinant is therefore computed in
the algebraic closure and pulled back along the injection of the auxiliary field, which is where
`RingHom.map_det` is used.

⚠ **2.9.8 is needed for a family indexed by a product**, the rows of `restrictScalars e A` being
indexed by `Fin m × Fin r`, and Layer 5.5 states it for `Fin m` and for an independent family.
`Submodule.arakelovMulHeight_span_range_le_prod` of Layer 5.5 is the form used here: any finite
index type, no hypothesis on the family.

⚠ **The rank of the descended system is bounded by the rank of `A`, not by its number of rows.**
Counting rows — `Matrix.rank_le_card_height` on `restrictScalars e A` — gives `r M`, which is what
Layer 5.6 first used and is strictly weaker as soon as the rows of `A` are dependent. The sharp
bound needs no basis of `F / K` at all: the image of `K ^ N` under `A` lies in the `F`-column
space of `A`, of `F`-dimension `rank A`, whose `K`-dimension is `r · rank A`. That is
`Module.finrank_mul_finrank` on `Submodule.restrictScalars`, and it is the whole of
`Matrix.finrank_range_mulVecRestrict_le`.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
the proof of Theorem 2.9.19, where the matrix called `Ω` here is theirs and the identity
`Ã = Ω A'` is their (2.30).

This is Layer 5.6 (infrastructure) of the `ArithmeticHeights` roadmap.
-/

section

open Finset Matrix Module NumberField Real exteriorPower

namespace Matrix

/-!
### Restriction of scalars
-/

section Defs

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {ι : Type*} [Fintype ι] {m r : ℕ}

/-- **Restriction of scalars for a linear system.** Writing each entry of `A` in the `K`-basis `e`
of `F` turns the `M × N` system over `F` into an `r M × N` system over `K` with the same
`K`-rational solutions. The rows are indexed by `Fin m × Fin r`: the row `(i, t)` is the `t`-th
coordinate of the `i`-th row of `A`. -/
def restrictScalars (e : Basis (Fin r) K F) (A : Matrix (Fin m) ι F) :
    Matrix (Fin m × Fin r) ι K :=
  Matrix.of fun p j ↦ e.repr (A p.1 j) p.2

omit [Fintype ι] in
theorem restrictScalars_apply (e : Basis (Fin r) K F) (A : Matrix (Fin m) ι F)
    (p : Fin m × Fin r) (j : ι) :
    restrictScalars e A p j = e.repr (A p.1 j) p.2 := rfl

/-- The `K`-linear map `x ↦ A x` on `K`-rational vectors, for `A` a matrix over `F`. Its kernel is
the object Layer 5.6 is about, and it mentions no basis of `F / K`. -/
noncomputable def mulVecRestrict (A : Matrix (Fin m) ι F) :
    (ι → K) →ₗ[K] (Fin m → F) :=
  (LinearMap.restrictScalars K A.mulVecLin).comp ((Algebra.linearMap K F).compLeft ι)

theorem mulVecRestrict_apply (A : Matrix (Fin m) ι F) (x : ι → K) :
    mulVecRestrict A x = A.mulVec fun j ↦ algebraMap K F (x j) := rfl

/-- The `(i, t)`-th coordinate of the restricted system is the `t`-th coordinate of the `i`-th
coordinate of `A x`. -/
theorem mulVec_restrictScalars (e : Basis (Fin r) K F) (A : Matrix (Fin m) ι F) (x : ι → K) :
    (restrictScalars e A).mulVec x
      = fun p ↦ e.repr (A.mulVec (fun j ↦ algebraMap K F (x j)) p.1) p.2 := by
  funext q
  have h : A.mulVec (fun j ↦ algebraMap K F (x j)) q.1 = ∑ j, x j • A q.1 j := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Algebra.smul_def, mul_comm]
  rw [h, map_sum]
  simp only [map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, restrictScalars_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **The two solution spaces agree.** -/
theorem ker_mulVecLin_restrictScalars (e : Basis (Fin r) K F) (A : Matrix (Fin m) ι F) :
    LinearMap.ker (restrictScalars e A).mulVecLin
      = LinearMap.ker (mulVecRestrict (K := K) A) := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVecRestrict_apply,
    mulVec_restrictScalars e A x]
  constructor
  · intro h
    funext i
    refine (map_eq_zero_iff e.repr e.repr.injective).1 ?_
    ext t
    simpa using congrFun h (i, t)
  · intro h
    funext p
    rw [h]
    simp

end Defs

/-!
### The rank of the restricted system
-/

section Rank

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [FiniteDimensional K F]
variable {ι : Type*} [Fintype ι] {m : ℕ}

/-- **The `K`-rank of the restricted system is at most `r` times the `F`-rank of `A`.** The image
of `K ^ N` under `A` lies in the `F`-column space of `A`, an `F`-space of dimension `rank A`,
which as a `K`-space has dimension `r · rank A`. The crude bound `r M` — one for each row of
`Matrix.restrictScalars` — is what `Matrix.rank_le_card_height` gives and is strictly weaker
whenever `A` is not of full rank. -/
theorem finrank_range_mulVecRestrict_le (A : Matrix (Fin m) ι F) :
    finrank K (LinearMap.range (mulVecRestrict (K := K) A)) ≤ finrank K F * A.rank := by
  have hle : LinearMap.range (mulVecRestrict (K := K) A)
      ≤ (LinearMap.range A.mulVecLin).restrictScalars K := by
    rintro _ ⟨x, rfl⟩
    exact ⟨fun j ↦ algebraMap K F (x j), rfl⟩
  refine (Submodule.finrank_mono hle).trans (le_of_eq ?_)
  exact (Module.finrank_mul_finrank K F ↥(LinearMap.range A.mulVecLin)).symm

/-- **The `K`-rational solution space is at least `N − r · rank A`-dimensional.** This is the
hypothesis Layers 5.6 and 5.7 need in their sharp form: what has to be small is not the number of
rows of `A` but its rank. -/
theorem le_finrank_ker_mulVecRestrict (A : Matrix (Fin m) ι F) :
    Fintype.card ι - finrank K F * A.rank
      ≤ finrank K (LinearMap.ker (mulVecRestrict (K := K) A)) := by
  have h := LinearMap.finrank_range_add_finrank_ker (mulVecRestrict (K := K) A)
  rw [Module.finrank_fintype_fun_eq_card] at h
  have := finrank_range_mulVecRestrict_le (K := K) A
  omega

end Rank

/-!
### The matrix of conjugates
-/

section Conjugate

variable {K F L : Type*} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
variable {ι : Type*} [Fintype ι] {m r : ℕ}

/-- **The matrix of conjugates**: the row `(i, u)` is the `u`-th conjugate of the `i`-th row of
`A`. This is Bombieri–Gubler's `Ã`. -/
def conjugate (σ : Fin r → (F →ₐ[K] L)) (A : Matrix (Fin m) ι F) :
    Matrix (Fin m × Fin r) ι L :=
  Matrix.of fun p j ↦ σ p.2 (A p.1 j)

/-- The matrix of the embeddings on a basis, `(σ_u (e t))`. Its determinant is a square root of
the discriminant of `F / K` in that basis, so it is invertible. -/
noncomputable def embMatrix (e : Basis (Fin r) K F) (σ : Fin r → (F →ₐ[K] L)) :
    Matrix (Fin r) (Fin r) L :=
  Matrix.of fun u t ↦ σ u (e t)

/-- `m` copies of `Matrix.embMatrix` down the diagonal: Bombieri–Gubler's `Ω`. -/
noncomputable def blockEmbMatrix (e : Basis (Fin r) K F) (σ : Fin r → (F →ₐ[K] L))
    (m : ℕ) : Matrix (Fin m × Fin r) (Fin m × Fin r) L :=
  Matrix.of fun p q ↦ if p.1 = q.1 then embMatrix e σ p.2 q.2 else 0

omit [Fintype ι] in
theorem det_blockEmbMatrix (e : Basis (Fin r) K F) (σ : Fin r → (F →ₐ[K] L)) :
    (blockEmbMatrix e σ m).det = (embMatrix e σ).det ^ m := by
  have h : blockEmbMatrix e σ m
      = (Matrix.blockDiagonal fun _ : Fin m ↦ embMatrix e σ).submatrix
          (Equiv.prodComm (Fin m) (Fin r)) (Equiv.prodComm (Fin m) (Fin r)) := by
    ext p q
    simp [blockEmbMatrix, Matrix.blockDiagonal_apply, Equiv.prodComm]
  rw [h, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

omit [Fintype ι] in
/-- **Bombieri–Gubler's (2.30):** the matrix of conjugates is the block matrix of embeddings times
the restriction of scalars. -/
theorem conjugate_eq_blockEmbMatrix_mul (e : Basis (Fin r) K F) (σ : Fin r → (F →ₐ[K] L))
    (A : Matrix (Fin m) ι F) :
    conjugate σ A = blockEmbMatrix e σ m * (restrictScalars e A).map (algebraMap K L) := by
  ext p j
  have hbasis : σ p.2 (A p.1 j)
      = ∑ t, σ p.2 (e t) * algebraMap K L (e.repr (A p.1 j) t) := by
    conv_lhs => rw [← e.sum_repr (A p.1 j)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [map_smul, Algebra.smul_def, mul_comm]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [blockEmbMatrix, Matrix.of_apply, ite_mul, zero_mul, Matrix.map_apply,
    restrictScalars_apply, conjugate, embMatrix]
  rw [Finset.sum_eq_single p.1 (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
  simpa using hbasis

omit [Fintype ι] in
/-- **The conjugates and the restriction of scalars have the same row space over `L`.** -/
theorem span_range_row_conjugate (e : Basis (Fin r) K F) (σ : Fin r → (F →ₐ[K] L))
    (hM : IsUnit (embMatrix e σ).det) (A : Matrix (Fin m) ι F) :
    Submodule.span L (Set.range (conjugate σ A).row)
      = Submodule.span L (Set.range ((restrictScalars e A).map (algebraMap K L)).row) := by
  rw [conjugate_eq_blockEmbMatrix_mul e]
  exact Matrix.span_range_row_mul (by rw [det_blockEmbMatrix]; exact hM.pow m) _

end Conjugate

end Matrix

/-!
### Base change of a subspace
-/

namespace Submodule

section BaseChange

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {ι : Type*}

/-- The image of a `K`-span lies in the `L`-span of the image. -/
theorem comp_algebraMap_mem_span {μ : Type*} {v : μ → (ι → K)} {x : ι → K}
    (hx : x ∈ Submodule.span K (Set.range v)) :
    (algebraMap K L ∘ x) ∈ Submodule.span L (Set.range fun l ↦ algebraMap K L ∘ v l) := by
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨l, rfl⟩ := hy; exact Submodule.subset_span ⟨l, rfl⟩
  | zero =>
      rw [show (algebraMap K L ∘ (0 : ι → K)) = 0 from funext fun j ↦ by simp]
      exact Submodule.zero_mem _
  | add y z _ _ hy hz =>
      rw [show (algebraMap K L ∘ (y + z))
        = (algebraMap K L ∘ y) + (algebraMap K L ∘ z) from funext fun j ↦ by simp]
      exact Submodule.add_mem _ hy hz
  | smul c y _ hy =>
      rw [show (algebraMap K L ∘ (c • y))
        = algebraMap K L c • (algebraMap K L ∘ y) from funext fun j ↦ by simp [Algebra.smul_def]]
      exact Submodule.smul_mem _ _ hy

/-- **Base change of a span.** Two families with the same `K`-span have the same `L`-span after
base change, so the base change of a subspace may be computed from any family that spans it. -/
theorem span_range_comp_algebraMap_eq {μ ν : Type*} {v : μ → (ι → K)} {w : ν → (ι → K)}
    (h : Submodule.span K (Set.range v) = Submodule.span K (Set.range w)) :
    Submodule.span L (Set.range fun l ↦ algebraMap K L ∘ v l)
      = Submodule.span L (Set.range fun l ↦ algebraMap K L ∘ w l) := by
  refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le] <;> rintro _ ⟨l, rfl⟩
  · exact comp_algebraMap_mem_span (h ▸ Submodule.subset_span ⟨l, rfl⟩)
  · exact comp_algebraMap_mem_span (h ▸ Submodule.subset_span ⟨l, rfl⟩)

end BaseChange

section Height

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}

/-- **Base change does not change the absolute Arakelov height of a subspace.** The Plücker point
of the base change is the image of the Plücker point, by `exteriorPower.plucker_comp_ringHom`, and
the absolute height of a tuple is invariant under an embedding. -/
theorem arakelovMulHeight_span_range_comp_algebraMap_rpow {v : Fin k → (ι → K)}
    (hv : LinearIndependent K v) :
    (Submodule.span L (Set.range fun l ↦ algebraMap K L ∘ v l)).arakelovMulHeight
        ^ (finrank ℚ L : ℝ)⁻¹
      = (Submodule.span K (Set.range v)).arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹ := by
  have hp : plucker k (fun l ↦ algebraMap K L ∘ v l) = algebraMap K L ∘ plucker k v :=
    plucker_comp_ringHom _ k v
  have hind : LinearIndependent L (fun l ↦ algebraMap K L ∘ v l) := by
    by_contra hcon
    have h0 := (plucker_eq_zero_iff k _).2 hcon
    rw [hp] at h0
    exact plucker_ne_zero hv (funext fun s ↦ FaithfulSMul.algebraMap_injective K L
      (by simpa using congrFun h0 s))
  rw [Submodule.arakelovMulHeight_span_range hind, Submodule.arakelovMulHeight_span_range hv, hp]
  exact NumberField.arakelovMulHeight_rpow_comp (algebraMap K L) (plucker k v)

end Height

end Submodule

/-!
### The row space of the restricted system against the rows of `A`
-/

namespace Matrix

section Relative

variable {K F L : Type*} [Field K] [Field F] [Field L]
  [NumberField K] [NumberField F] [NumberField L] [Algebra K F] [Algebra K L]
variable {ι : Type*} [Fintype ι] [LinearOrder ι] {m r : ℕ}

/-- **2.9.8 over a finite extension, with the conjugates given.** -/
theorem arakelovMulHeight_span_restrictScalars_rpow_le
    (e : Basis (Fin r) K F) (σ : Fin r → (F →ₐ[K] L)) (hM : IsUnit (embMatrix e σ).det)
    (A : Matrix (Fin m) ι F) :
    (Submodule.span K (Set.range (restrictScalars e A).row)).arakelovMulHeight
        ^ (finrank ℚ K : ℝ)⁻¹
      ≤ ∏ i, (NumberField.arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹) ^ r := by
  set B := restrictScalars e A with hBdef
  set W := Submodule.span K (Set.range B.row) with hWdef
  set b := Module.finBasis K W with hbdef
  set v : Fin (finrank K W) → (ι → K) := fun l ↦ ((b l : ι → K)) with hvdef
  have hvind : LinearIndependent K v := Submodule.linearIndependent_coe_basis b
  have hvspan : Submodule.span K (Set.range v) = W := Submodule.span_range_coe_basis b
  have hbc : Submodule.span L (Set.range fun l ↦ algebraMap K L ∘ v l)
      = Submodule.span L (Set.range (B.map (algebraMap K L)).row) :=
    Submodule.span_range_comp_algebraMap_eq (v := v) (w := B.row) (by rw [hvspan])
  calc W.arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹
      = (Submodule.span L (Set.range fun l ↦ algebraMap K L ∘ v l)).arakelovMulHeight
          ^ (finrank ℚ L : ℝ)⁻¹ := by
        rw [Submodule.arakelovMulHeight_span_range_comp_algebraMap_rpow hvind, hvspan]
    _ = (Submodule.span L (Set.range (conjugate σ A).row)).arakelovMulHeight
          ^ (finrank ℚ L : ℝ)⁻¹ := by rw [hbc, span_range_row_conjugate e σ hM]
    _ ≤ (∏ p, NumberField.arakelovMulHeight (conjugate σ A p)) ^ (finrank ℚ L : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Submodule.arakelovMulHeight_pos _).le
          (Submodule.arakelovMulHeight_span_range_le_prod _) (by positivity)
    _ = ∏ p, NumberField.arakelovMulHeight (conjugate σ A p) ^ (finrank ℚ L : ℝ)⁻¹ :=
        (Real.finsetProd_rpow _ _ (fun p _ ↦ (NumberField.arakelovMulHeight_pos _).le) _).symm
    _ = ∏ i, (NumberField.arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹) ^ r := by
        rw [Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hstep : ∀ t : Fin r,
            NumberField.arakelovMulHeight (conjugate σ A (i, t)) ^ (finrank ℚ L : ℝ)⁻¹
              = NumberField.arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹ := fun t ↦
          NumberField.arakelovMulHeight_rpow_comp (σ t).toRingHom (A i)
        rw [Finset.prod_congr rfl fun t _ ↦ hstep t, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]

end Relative

section Exists

variable {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable {ι : Type*} [Fintype ι] [LinearOrder ι] {m r : ℕ}

open IntermediateField in
/-- **2.9.8 over a finite extension** (Bombieri–Gubler, inside the proof of Theorem 2.9.19): the
absolute Arakelov height of the row space of the restricted system is at most the product of the
`r`-th powers of the absolute Arakelov heights of the rows of `A`. The field carrying the
conjugates is constructed in the proof. -/
theorem arakelovMulHeight_span_restrictScalars_rpow_le'
    (e : Basis (Fin r) K F) (A : Matrix (Fin m) ι F) :
    (Submodule.span K (Set.range (restrictScalars e A).row)).arakelovMulHeight
        ^ (finrank ℚ K : ℝ)⁻¹
      ≤ ∏ i, (NumberField.arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹) ^ r := by
  classical
  have : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Module.Finite K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have hcard : Fintype.card (F →ₐ[K] AlgebraicClosure K) = r := by
    rw [AlgHom.card K F (AlgebraicClosure K), Module.finrank_eq_card_basis e, Fintype.card_fin]
  let τ : Fin r ≃ (F →ₐ[K] AlgebraicClosure K) := (Fintype.equivFinOfCardEq hcard).symm
  have hfr : ∀ i : Fin r, FiniteDimensional K ↥((τ i).fieldRange) := fun i ↦
    (AlgEquiv.ofInjectiveField (τ i)).toLinearEquiv.finiteDimensional
  let L : IntermediateField K (AlgebraicClosure K) := ⨆ i : Fin r, (τ i).fieldRange
  have : FiniteDimensional K ↥L := inferInstance
  have : IsScalarTower ℚ K ↥L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : FiniteDimensional ℚ ↥L := Module.Finite.trans K ↥L
  have : NumberField ↥L := ⟨⟩
  let σ : Fin r → (F →ₐ[K] ↥L) := fun i ↦ (τ i).codRestrict L.toSubalgebra
    (fun x ↦ le_iSup (fun i : Fin r ↦ ((τ i).fieldRange : IntermediateField K _)) i ⟨x, rfl⟩)
  have hσ : ∀ i x, algebraMap ↥L (AlgebraicClosure K) (σ i x) = τ i x := fun i x ↦ rfl
  have hdet : (embMatrix e τ).det ≠ 0 := by
    have h2 := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two K (AlgebraicClosure K) (⇑e) τ
    have hd : Algebra.discr K (⇑e) ≠ 0 := Algebra.discr_not_zero_of_basis K e
    have ht : embMatrix e τ
        = (Algebra.embeddingsMatrixReindex K (AlgebraicClosure K) (⇑e) τ)ᵀ := by
      ext u t
      simp [embMatrix, Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix]
    rw [ht, Matrix.det_transpose]
    intro h0
    rw [h0] at h2
    exact hd ((map_eq_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective).1
      (by simpa using h2))
  have hM : IsUnit (embMatrix e σ).det := by
    have hmap : (embMatrix e σ).map (algebraMap ↥L (AlgebraicClosure K)) = embMatrix e τ := by
      ext u t
      simp [embMatrix, hσ]
    have hval : algebraMap ↥L (AlgebraicClosure K) (embMatrix e σ).det = (embMatrix e τ).det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap]
    refine isUnit_iff_ne_zero.2 fun h0 ↦ hdet ?_
    rw [← hval, h0, map_zero]
  exact arakelovMulHeight_span_restrictScalars_rpow_le e σ hM A

end Exists

end Matrix

end

end Upstream40

-- Upstream file ArithmeticHeights/BombieriVaalerRelative.lean
section Upstream41
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# The relative Siegel lemma

**Bombieri–Gubler, Theorem 2.9.19.** Let `K` be a number field of degree `d` and discriminant `D`,
let `F / K` be a finite extension of degree `r`, and let `A` be an `M × N` matrix with entries in
`F` with `r M < N`. Then there are `N − r M` `K`-linearly independent vectors `x l` with
coordinates integral over `ℤ`, solving `A x = 0`, and

```text
∏_{l} H(x l)  ≤  |D| ^ ((N − r M) / (2 d)) · ∏_{i=1}^{M} H_Ar(A i) ^ r,
```

`H` the absolute multiplicative height on `K ^ N` and `H_Ar(A i)` the absolute Arakelov height of
the `i`-th row of `A`, an element of `F ^ N`. This is the form transcendence and
Diophantine-approximation arguments import, where the auxiliary construction and the field of
definition differ; the `K = ℚ` case is Hindry–Silverman, Lemma D.4.2.

## Main results

* `NumberField.exists_linearIndependent_mem_ker_prod_absMulHeight_le`: the milestone.
* `NumberField.exists_basis_ker_prod_absMulHeight_le_relative`: the product bound over a *basis*
  of the `K`-rational solution space, from which the milestone is extracted. Its exponent on the
  discriminant is the dimension of that solution space rather than `N − r M`.
* `Real.exists_injective_prod_pow_le`: Bombieri and Gubler's "rearrange by increasing height", the
  step that turns the basis bound into the bound for `N − r M` of the vectors.
* `NumberField.exists_ne_zero_mem_ker_absMulHeight_le_relative`: a single small solution, the form
  Bombieri and Gubler's own applications quote.
* `NumberField.exists_linearIndependent_mem_ker_prod_absMulHeight_le_rank` and
  `NumberField.exists_ne_zero_mem_ker_absMulHeight_le_relative_rank`: the same two statements with
  `r · rank A < N` in place of `r M < N`. Added for Layer 5.7.

## Implementation notes

⚠ **The two statements differ in the exponent of the discriminant, and the sorting step is what
separates them.** The basis form gives `k = dim ker` vectors with `∏ H ≤ |D| ^ (k / (2 d)) · P`,
and `k ≥ N − r M` with equality only when the restricted system has full rank `r M`, which it need
not have — a single row over `F` all of whose entries lie in `K` descends to a system of rank `1`,
not `r`. Dropping `k − (N − r M)` factors is free, since every height is at least `1`, but
dropping the discriminant they carry is not, and `|D| ≥ 1`. Bombieri and Gubler's fix is to order
the vectors by increasing height and take the smallest `N − r M`: the geometric mean of the
smallest `k'` of `k` numbers is at most the geometric mean of all `k`, so the bound is raised to
the power `k' / k`, which divides the exponent of `|D|` down to `k' / (2 d)` exactly and costs
nothing on `P ≥ 1`. That is `Real.exists_injective_prod_pow_le`.

⚠ **The solution space is stated as the kernel of `Matrix.mulVecRestrict`,** the `K`-linear map
`x ↦ A x` on `K`-rational vectors, and not as the kernel of any restricted system: a basis of
`F / K` is an artefact of the proof and does not belong in the statement. That the two agree is
`Matrix.ker_mulVecLin_restrictScalars`.

⚠ **The feasibility hypothesis is about the rank, not about the number of rows.** `r M < N` is
what Bombieri and Gubler state and it is what a caller who has not computed a rank can check, but
the descended system has `K`-rank at most `r · rank A`, so `r · rank A < N` is already enough and
produces `N − r · rank A` solutions rather than `N − r M`. Both forms are one lemma apart —
`Matrix.le_finrank_ker_mulVecRestrict` — and both are delivered; Layer 5.7 quotes the rank form,
because a system of vanishing conditions on a polynomial is normally given with repetitions.

⚠ **Layer 5.4 had to lose its `Fin m`.** The restricted system has rows indexed by
`Fin m × Fin r`, and the row index is inert in the whole of 5.4 — the bound is in terms of the row
*space* — so `NumberField.exists_basis_ker_prod_absMulHeight_le` and
`Matrix.finrank_ker_mulVecLin` are now stated for an arbitrary row type. Nothing else changed.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Theorem 2.9.19. M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*, Springer
GTM 201 (2000), Lemma D.4.2, "Siegel's lemma, second form", the case `K = ℚ`.

This is Layer 5.6 of the `ArithmeticHeights` roadmap.
-/

section

open Finset Matrix Module NumberField Real

/-!
### Rearranging by increasing height
-/

namespace Real

private lemma prod_range_pow_le {k : ℕ} (G : ℕ → ℝ) (h1 : ∀ i, 1 ≤ G i)
    (hm : ∀ a b, a ≤ b → b < k → G a ≤ G b) {k' : ℕ} (hk' : k' ≤ k) :
    (∏ i ∈ Finset.range k', G i) ^ k ≤ (∏ i ∈ Finset.range k, G i) ^ k' := by
  rcases eq_or_lt_of_le hk' with rfl | hlt
  · exact le_rfl
  set P₁ := ∏ i ∈ Finset.range k', G i with hP1def
  set P₂ := ∏ i ∈ Finset.Ico k' k, G i with hP2def
  have hP : P₁ * P₂ = ∏ i ∈ Finset.range k, G i := Finset.prod_range_mul_prod_Ico G hk'
  have hP1 : 1 ≤ P₁ := Finset.one_le_prod₀ fun i _ ↦ h1 i
  have hP2 : 1 ≤ P₂ := Finset.one_le_prod₀ fun i _ ↦ h1 i
  set c := G k' with hcdef
  have hc1 : 1 ≤ c := h1 k'
  have hub : P₁ ≤ c ^ k' := by
    calc P₁ ≤ ∏ _i ∈ Finset.range k', c :=
          Finset.prod_le_prod₀ (fun i _ ↦ by linarith [h1 i])
            (fun i hi ↦ hm i k' (le_of_lt (Finset.mem_range.1 hi)) hlt)
      _ = c ^ k' := by rw [Finset.prod_const, Finset.card_range]
  have hlb : c ^ (k - k') ≤ P₂ := by
    calc c ^ (k - k') = ∏ _i ∈ Finset.Ico k' k, c := by
          rw [Finset.prod_const, Nat.card_Ico]
      _ ≤ P₂ := Finset.prod_le_prod₀ (fun i _ ↦ by linarith)
            (fun i hi ↦ hm k' i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2)
  have key : P₁ ^ (k - k') ≤ P₂ ^ k' := by
    calc P₁ ^ (k - k') ≤ (c ^ k') ^ (k - k') := pow_le_pow_left₀ (by linarith) hub _
      _ = (c ^ (k - k')) ^ k' := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ P₂ ^ k' := pow_le_pow_left₀ (by positivity) hlb _
  calc P₁ ^ k = P₁ ^ k' * P₁ ^ (k - k') := by rw [← pow_add]; congr 1; omega
    _ ≤ P₁ ^ k' * P₂ ^ k' := by
        have hnn : (0 : ℝ) ≤ P₁ ^ k' := by positivity
        nlinarith
    _ = (P₁ * P₂) ^ k' := (mul_pow _ _ _).symm
    _ = _ := by rw [hP]

/-- **Rearranging by increasing size** (Bombieri–Gubler, in the proof of Theorem 2.9.19). From `k`
numbers, all at least `1`, one can select `k'` of them whose product `T` satisfies
`T ^ k ≤ (∏ all) ^ k'` — the geometric mean of the `k'` smallest is at most the geometric mean of
all `k`. Selecting is an injection `Fin k' → Fin k`, and the proof is the sorting permutation
`Tuple.sort`. -/
theorem exists_injective_prod_pow_le {k : ℕ} (g : Fin k → ℝ) (hg : ∀ l, 1 ≤ g l) {k' : ℕ}
    (hk' : k' ≤ k) :
    ∃ f : Fin k' → Fin k, Function.Injective f ∧
      (∏ l, g (f l)) ^ k ≤ (∏ l, g l) ^ k' := by
  classical
  set s := Tuple.sort g with hsdef
  set G : ℕ → ℝ := fun n ↦ if h : n < k then g (s ⟨n, h⟩) else 1 with hGdef
  have hG1 : ∀ i, 1 ≤ G i := by
    intro i
    rw [hGdef]
    dsimp only
    split
    · exact hg _
    · exact le_rfl
  have hGm : ∀ a b, a ≤ b → b < k → G a ≤ G b := by
    intro a b hab hb
    have ha : a < k := lt_of_le_of_lt hab hb
    simp only [hGdef, ha, hb, ↓reduceDIte]
    exact Tuple.monotone_sort g (show (⟨a, ha⟩ : Fin k) ≤ ⟨b, hb⟩ from hab)
  have e1 : ∏ l : Fin k', g (s (Fin.castLE hk' l)) = ∏ i ∈ Finset.range k', G i := by
    rw [← Fin.prod_univ_eq_prod_range G k']
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hl : (l : ℕ) < k := lt_of_lt_of_le l.2 hk'
    simp only [hGdef, hl, ↓reduceDIte]
    rfl
  have e2 : ∏ l : Fin k, g l = ∏ i ∈ Finset.range k, G i := by
    rw [← Fin.prod_univ_eq_prod_range G k, ← Equiv.prod_comp s g]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    simp only [hGdef, l.2, ↓reduceDIte]
  refine ⟨fun l ↦ s (Fin.castLE hk' l), fun a b hab ↦ ?_, ?_⟩
  · exact Fin.castLE_injective hk' (s.injective hab)
  · rw [e1, e2]
    exact prod_range_pow_le G hG1 hGm hk'

end Real

/-!
### The relative Siegel lemma
-/

namespace NumberField

variable {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

open scoped Classical in
/-- **Layer 5.6 — the product bound over a basis of the `K`-rational solution space.** With
`k = dim_K {x ∈ K^N | A x = 0}`, `d = [K : ℚ]`, `r = [F : K]` and `D` the discriminant of `K`,
there is a basis of that space with coordinates integral over `ℤ` and

`∏ₗ H(xₗ) ≤ |D| ^ (k / (2 d)) · ∏ᵢ H_Ar(Aᵢ) ^ r`,

`H` absolute and `H_Ar` the absolute Arakelov height over `F`. -/
theorem exists_basis_ker_prod_absMulHeight_le_relative (A : Matrix (Fin m) ι F) {k : ℕ}
    (hk : finrank K (LinearMap.ker (Matrix.mulVecRestrict (K := K) A)) = k) :
    ∃ b : Basis (Fin k) K ↥(LinearMap.ker (Matrix.mulVecRestrict (K := K) A)),
      (∀ l j, IsIntegral ℤ ((b l : ι → K) j)) ∧
      (∏ l, absMulHeight fun j ↦ (b l : ι → K) j) ≤
        |(NumberField.discr K : ℝ)| ^ ((k : ℝ) / (2 * finrank ℚ K))
          * ∏ i, (arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹) ^ finrank K F := by
  have : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Module.Finite K F := Module.Finite.of_restrictScalars_finite ℚ K F
  set e := Module.finBasis K F with hedef
  have hker := Matrix.ker_mulVecLin_restrictScalars e A
  rw [← hker] at hk ⊢
  obtain ⟨b, hint, hle⟩ := exists_basis_ker_prod_absMulHeight_le (Matrix.restrictScalars e A) hk
  exact ⟨b, hint, hle.trans (mul_le_mul_of_nonneg_left
    (Matrix.arakelovMulHeight_span_restrictScalars_rpow_le' e A)
    (Real.rpow_nonneg (abs_nonneg _) _))⟩

open scoped Classical in
/-- **The relative Siegel lemma, in the form both hypotheses specialize.** The number of
independent solutions produced is any `k'` bounded by the dimension of the `K`-rational solution
space; the two public forms below supply that bound from the number of rows and from the rank. -/
private theorem exists_linearIndependent_mem_ker_prod_absMulHeight_le_aux
    (A : Matrix (Fin m) ι F) {k' : ℕ} (hk'0 : 0 < k')
    (hk'k : k' ≤ finrank K (LinearMap.ker (Matrix.mulVecRestrict (K := K) A))) :
    ∃ x : Fin k' → (ι → K),
      LinearIndependent K x ∧
      (∀ l, A.mulVec (fun j ↦ algebraMap K F (x l j)) = 0) ∧
      (∀ l j, IsIntegral ℤ (x l j)) ∧
      (∏ l, absMulHeight (x l)) ≤
        |(NumberField.discr K : ℝ)| ^ ((k' : ℝ) / (2 * finrank ℚ K))
          * ∏ i, (arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹) ^ finrank K F := by
  classical
  set V := LinearMap.ker (Matrix.mulVecRestrict (K := K) A) with hVdef
  set k : ℕ := finrank K V with hkdef
  have hk0 : 0 < k := lt_of_lt_of_le hk'0 hk'k
  obtain ⟨b, hint, hle⟩ := exists_basis_ker_prod_absMulHeight_le_relative A hkdef.symm
  set g : Fin k → ℝ := fun l ↦ absMulHeight fun j ↦ (b l : ι → K) j with hgdef
  have hg : ∀ l, 1 ≤ g l := fun l ↦ one_le_absMulHeight _
  obtain ⟨f, hfinj, hfle⟩ := Real.exists_injective_prod_pow_le g hg hk'k
  set P : ℝ := ∏ i, (arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹) ^ finrank K F with hPdef
  set Dk : ℝ := |(NumberField.discr K : ℝ)| with hDkdef
  have hDk0 : (0 : ℝ) ≤ Dk := abs_nonneg _
  have hP1 : 1 ≤ P :=
    Finset.one_le_prod₀ fun i _ ↦ one_le_pow₀
      (Real.one_le_rpow (one_le_arakelovMulHeight _) (by positivity))
  set Q : ℝ := Dk ^ ((k : ℝ) / (2 * finrank ℚ K)) * P with hQdef
  have hQ0 : (0 : ℝ) ≤ Q := by positivity
  set T : ℝ := ∏ l, g (f l) with hTdef
  have hT0 : (0 : ℝ) ≤ T := Finset.prod_nonneg fun l _ ↦ le_trans zero_le_one (hg _)
  have hstep : T ^ k ≤ Q ^ k' :=
    hfle.trans (pow_le_pow_left₀ (Finset.prod_nonneg fun l _ ↦ le_trans zero_le_one (hg l)) hle k')
  have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk0.ne'
  have hTle : T ≤ Q ^ ((k' : ℝ) / k) := by
    have h := Real.rpow_le_rpow (by positivity) hstep (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast hT0 hk0.ne'] at h
    refine h.trans (le_of_eq ?_)
    rw [← Real.rpow_natCast Q k', ← Real.rpow_mul hQ0, div_eq_mul_inv]
  have hDpow : (Dk ^ ((k : ℝ) / (2 * finrank ℚ K))) ^ ((k' : ℝ) / k)
      = Dk ^ ((k' : ℝ) / (2 * finrank ℚ K)) := by
    rw [← Real.rpow_mul hDk0]
    congr 1
    field_simp
  have hPpow : P ^ ((k' : ℝ) / k) ≤ P := by
    calc P ^ ((k' : ℝ) / k) ≤ P ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hP1
            (by rw [div_le_one (by positivity)]; exact_mod_cast hk'k)
      _ = P := Real.rpow_one P
  have hfinal : Q ^ ((k' : ℝ) / k) ≤ Dk ^ ((k' : ℝ) / (2 * finrank ℚ K)) * P := by
    rw [hQdef, Real.mul_rpow (Real.rpow_nonneg hDk0 _) (by linarith), hDpow]
    exact mul_le_mul_of_nonneg_left hPpow (Real.rpow_nonneg hDk0 _)
  refine ⟨fun l ↦ fun j ↦ (b (f l) : ι → K) j, ?_, ?_, fun l j ↦ hint (f l) j, ?_⟩
  · exact (b.linearIndependent.comp f hfinj).map' V.subtype V.ker_subtype
  · intro l
    have hmem := (b (f l)).2
    rw [LinearMap.mem_ker, Matrix.mulVecRestrict_apply] at hmem
    exact hmem
  · exact hTle.trans hfinal

omit [LinearOrder ι] in
/-- The `K`-rational solution space of `A x = 0` has dimension at least `N − r M`, and at least
`N − r · rank A`. Both bounds come from `Matrix.le_finrank_ker_mulVecRestrict`. -/
private theorem le_finrank_ker_mulVecRestrict_row (A : Matrix (Fin m) ι F) :
    Fintype.card ι - finrank K F * m
      ≤ finrank K (LinearMap.ker (Matrix.mulVecRestrict (K := K) A)) := by
  have : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Module.Finite K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have hrank : A.rank ≤ m := by simpa using A.rank_le_card_height
  have := Matrix.le_finrank_ker_mulVecRestrict (K := K) A
  have hmul : finrank K F * A.rank ≤ finrank K F * m := Nat.mul_le_mul_left _ hrank
  omega

open scoped Classical in
/-- **Layer 5.6 — the relative Siegel lemma** (Bombieri–Gubler, Theorem 2.9.19). Entries in a
finite extension `F / K` of degree `r`, solutions required in `K`: if `r M < N` there are
`N − r M` `K`-linearly independent solutions with coordinates integral over `ℤ` and

`∏ₗ H(xₗ) ≤ |D| ^ ((N − r M) / (2 d)) · ∏ᵢ H_Ar(Aᵢ) ^ r`. -/
theorem exists_linearIndependent_mem_ker_prod_absMulHeight_le (A : Matrix (Fin m) ι F)
    (hmn : finrank K F * m < Fintype.card ι) :
    ∃ x : Fin (Fintype.card ι - finrank K F * m) → (ι → K),
      LinearIndependent K x ∧
      (∀ l, A.mulVec (fun j ↦ algebraMap K F (x l j)) = 0) ∧
      (∀ l j, IsIntegral ℤ (x l j)) ∧
      (∏ l, absMulHeight (x l)) ≤
        |(NumberField.discr K : ℝ)| ^
            ((Fintype.card ι - finrank K F * m : ℝ) / (2 * finrank ℚ K))
          * ∏ i, (arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹) ^ finrank K F := by
  have hcast : ((Fintype.card ι - finrank K F * m : ℝ))
      = ((Fintype.card ι - finrank K F * m : ℕ) : ℝ) := by
    rw [Nat.cast_sub hmn.le]
    push_cast
    ring
  rw [hcast]
  exact exists_linearIndependent_mem_ker_prod_absMulHeight_le_aux A (by omega)
    (le_finrank_ker_mulVecRestrict_row A)

open scoped Classical in
/-- **Layer 5.6 with the rank in place of the number of rows.** The feasibility hypothesis that
the descended system really needs is `r · rank A < N`, not `r M < N`: a system of `M` rows over
`F` whose rank is `R` descends to one of `K`-rank at most `r R`, which is strictly less than
`r M` as soon as the rows of `A` are dependent. This is the form Layer 5.7 quotes. -/
theorem exists_linearIndependent_mem_ker_prod_absMulHeight_le_rank (A : Matrix (Fin m) ι F)
    (hmn : finrank K F * A.rank < Fintype.card ι) :
    ∃ x : Fin (Fintype.card ι - finrank K F * A.rank) → (ι → K),
      LinearIndependent K x ∧
      (∀ l, A.mulVec (fun j ↦ algebraMap K F (x l j)) = 0) ∧
      (∀ l j, IsIntegral ℤ (x l j)) ∧
      (∏ l, absMulHeight (x l)) ≤
        |(NumberField.discr K : ℝ)| ^
            ((Fintype.card ι - finrank K F * A.rank : ℝ) / (2 * finrank ℚ K))
          * ∏ i, (arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹) ^ finrank K F := by
  have : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Module.Finite K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have hcast : ((Fintype.card ι - finrank K F * A.rank : ℝ))
      = ((Fintype.card ι - finrank K F * A.rank : ℕ) : ℝ) := by
    rw [Nat.cast_sub hmn.le]
    push_cast
    ring
  rw [hcast]
  exact exists_linearIndependent_mem_ker_prod_absMulHeight_le_aux A (by omega)
    (Matrix.le_finrank_ker_mulVecRestrict A)

open scoped Classical in
/-- **A single small solution, in the form both hypotheses specialize.** -/
private theorem exists_ne_zero_mem_ker_absMulHeight_le_relative_aux (A : Matrix (Fin m) ι F)
    {k' : ℕ} (hk'0 : 0 < k')
    (hk'k : k' ≤ finrank K (LinearMap.ker (Matrix.mulVecRestrict (K := K) A))) :
    ∃ x : ι → K, x ≠ 0 ∧ A.mulVec (fun j ↦ algebraMap K F (x j)) = 0 ∧
      (∀ j, IsIntegral ℤ (x j)) ∧
      absMulHeight x ≤
        |(NumberField.discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹
          * (∏ i, (arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹) ^ finrank K F)
              ^ ((k' : ℝ))⁻¹ := by
  classical
  obtain ⟨x, hind, hmem, hint, hle⟩ :=
    exists_linearIndependent_mem_ker_prod_absMulHeight_le_aux A hk'0 hk'k
  have : Nonempty (Fin k') := Fin.pos_iff_nonempty.1 hk'0
  obtain ⟨l₀, hl₀⟩ := Finite.exists_min fun l : Fin k' ↦ absMulHeight (x l)
  set P : ℝ := ∏ i, (arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹) ^ finrank K F with hPdef
  set Dk : ℝ := |(NumberField.discr K : ℝ)| with hDkdef
  have hDk0 : (0 : ℝ) ≤ Dk := abs_nonneg _
  have hP1 : 1 ≤ P :=
    Finset.one_le_prod₀ fun i _ ↦ one_le_pow₀
      (Real.one_le_rpow (one_le_arakelovMulHeight _) (by positivity))
  set H : ℝ := absMulHeight (x l₀) with hHdef
  have hH1 : 1 ≤ H := one_le_absMulHeight _
  have hpow : H ^ k' ≤ Dk ^ ((k' : ℝ) / (2 * finrank ℚ K)) * P := by
    refine le_trans ?_ hle
    calc H ^ k' = ∏ _l : Fin k', H := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ l, absMulHeight (x l) :=
          Finset.prod_le_prod₀ (fun l _ ↦ by positivity) fun l _ ↦ hl₀ l
  have hfinal : H ≤ Dk ^ (2 * finrank ℚ K : ℝ)⁻¹ * P ^ ((k' : ℝ))⁻¹ := by
    have hstep := Real.rpow_le_rpow (by positivity) hpow
      (by positivity : (0 : ℝ) ≤ (k' : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by linarith) hk'0.ne'] at hstep
    refine hstep.trans (le_of_eq ?_)
    rw [Real.mul_rpow (Real.rpow_nonneg hDk0 _) (by linarith), ← Real.rpow_mul hDk0]
    congr 2
    have hkne : (k' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk'0.ne'
    field_simp
  exact ⟨x l₀, hind.ne_zero l₀, hmem l₀, fun j ↦ hint l₀ j, hfinal⟩

open scoped Classical in
/-- **Layer 5.6 — a single small solution** (Bombieri–Gubler use exactly this form of 2.9.19 in
their applications). With `r M < N`, the system `A x = 0` has a nonzero `K`-rational solution with
coordinates integral over `ℤ` and

`H(x) ≤ |D| ^ (1 / (2 d)) · (∏ᵢ H_Ar(Aᵢ) ^ r) ^ (1 / (N − r M))`. -/
theorem exists_ne_zero_mem_ker_absMulHeight_le_relative (A : Matrix (Fin m) ι F)
    (hmn : finrank K F * m < Fintype.card ι) :
    ∃ x : ι → K, x ≠ 0 ∧ A.mulVec (fun j ↦ algebraMap K F (x j)) = 0 ∧
      (∀ j, IsIntegral ℤ (x j)) ∧
      absMulHeight x ≤
        |(NumberField.discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹
          * (∏ i, (arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹) ^ finrank K F)
              ^ ((Fintype.card ι - finrank K F * m : ℝ))⁻¹ := by
  have hcast : ((Fintype.card ι - finrank K F * m : ℝ))
      = ((Fintype.card ι - finrank K F * m : ℕ) : ℝ) := by
    rw [Nat.cast_sub hmn.le]
    push_cast
    ring
  rw [hcast]
  exact exists_ne_zero_mem_ker_absMulHeight_le_relative_aux A (by omega)
    (le_finrank_ker_mulVecRestrict_row A)

open scoped Classical in
/-- **Layer 5.6 — a single small solution, with the rank in place of the number of rows.** -/
theorem exists_ne_zero_mem_ker_absMulHeight_le_relative_rank (A : Matrix (Fin m) ι F)
    (hmn : finrank K F * A.rank < Fintype.card ι) :
    ∃ x : ι → K, x ≠ 0 ∧ A.mulVec (fun j ↦ algebraMap K F (x j)) = 0 ∧
      (∀ j, IsIntegral ℤ (x j)) ∧
      absMulHeight x ≤
        |(NumberField.discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹
          * (∏ i, (arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹) ^ finrank K F)
              ^ ((Fintype.card ι - finrank K F * A.rank : ℝ))⁻¹ := by
  have : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Module.Finite K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have hcast : ((Fintype.card ι - finrank K F * A.rank : ℝ))
      = ((Fintype.card ι - finrank K F * A.rank : ℕ) : ℝ) := by
    rw [Nat.cast_sub hmn.le]
    push_cast
    ring
  rw [hcast]
  exact exists_ne_zero_mem_ker_absMulHeight_le_relative_aux A (by omega)
    (Matrix.le_finrank_ker_mulVecRestrict A)

end NumberField

/-!
### Examples

The absolute case is the milestone at `F = K`, and it is Bombieri–Gubler's Corollary 2.9.9 in the
row-space normalization; the conformance example pairs the two statements of the milestone.
-/

section Examples

open Matrix Module NumberField

/-- **Conformance: the absolute case is `F = K`.** At `r = 1` the relative Siegel lemma is the
statement Layer 5.4 produces — `N − M` independent integral solutions of `A x = 0` with
`∏ₗ H(xₗ) ≤ |D| ^ ((N − M) / (2 d)) · ∏ᵢ H_Ar(Aᵢ)`, absolute heights throughout. A development in
which the degree `r` had been miscounted produces a different exponent here. -/
example {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}
    (A : Matrix (Fin m) ι K) (hmn : m < Fintype.card ι) :
    ∃ x : Fin (Fintype.card ι - m) → (ι → K),
      LinearIndependent K x ∧ (∀ l, A.mulVec (x l) = 0) ∧
      (∀ l j, IsIntegral ℤ (x l j)) ∧
      (∏ l, NumberField.absMulHeight (x l)) ≤
        |(NumberField.discr K : ℝ)| ^ ((Fintype.card ι - m : ℝ) / (2 * finrank ℚ K))
          * ∏ i, NumberField.arakelovMulHeight (A i) ^ (finrank ℚ K : ℝ)⁻¹ := by
  have hr : finrank K K = 1 := Module.finrank_self K
  have h := NumberField.exists_linearIndependent_mem_ker_prod_absMulHeight_le
    (K := K) (F := K) A (by rw [hr]; simpa using hmn)
  rw [hr, one_mul] at h
  simpa using h

/-- **Conformance.** The two statements of the milestone: the product bound over `N − r M`
independent solutions, and the single small solution extracted from it. -/
example {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
    {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ} (A : Matrix (Fin m) ι F)
    (hmn : finrank K F * m < Fintype.card ι) :
    (∃ x : Fin (Fintype.card ι - finrank K F * m) → (ι → K),
        LinearIndependent K x ∧ (∀ l, A.mulVec (fun j ↦ algebraMap K F (x l j)) = 0) ∧
        (∀ l j, IsIntegral ℤ (x l j)) ∧
        (∏ l, NumberField.absMulHeight (x l)) ≤
          |(NumberField.discr K : ℝ)| ^
              ((Fintype.card ι - finrank K F * m : ℝ) / (2 * finrank ℚ K))
            * ∏ i, (NumberField.arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹) ^ finrank K F) ∧
      ∃ x : ι → K, x ≠ 0 ∧ A.mulVec (fun j ↦ algebraMap K F (x j)) = 0 ∧
        (∀ j, IsIntegral ℤ (x j)) ∧
        NumberField.absMulHeight x ≤
          |(NumberField.discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹
            * (∏ i, (NumberField.arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹) ^ finrank K F)
                ^ ((Fintype.card ι - finrank K F * m : ℝ))⁻¹ :=
  ⟨NumberField.exists_linearIndependent_mem_ker_prod_absMulHeight_le A hmn,
    NumberField.exists_ne_zero_mem_ker_absMulHeight_le_relative A hmn⟩

end Examples

end

end Upstream41
