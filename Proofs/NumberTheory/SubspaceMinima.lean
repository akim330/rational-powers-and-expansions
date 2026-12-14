import Proofs.NumberTheory.SubspaceRoth
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Ostrowski
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.House
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.RingTheory.AlgebraTower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
Standalone adaptation for Lean 4.36.0 of selected proofs from
rwst/Subspace-Theorems at e345643c2531c6902c38d316c3490f5b55b182cc.
Original authors and licenses are indicated at each source boundary.
Changes include regrouping imports and delimiting module scopes.
-/

-- Upstream file DiophantineApproximation/ApproxProd.lean
section Upstream84
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# The central quantity of the Subspace Theorem, and its local shape in two variables

**Layer 3.4, the global dictionary.** The Subspace Theorem measures a point `x` of `Kⁿ⁺¹` by

```text
approxProd S∞ S₀ w L x = ∏_{v ∈ S} (∏ᵢ ‖L_{v,i} x‖_v / ‖x‖_v) ^ (mult v),
```

a quantity invariant under scaling `x` by `Kˣ`, so a function on the projective space. This file
defines it for an arbitrary finite index type, and proves the two facts Layer 3.4 needs when the
index type has two elements: that the height of `x` is then the height of the single number
`β = x i₁ / x i₀`, and that each local factor of `approxProd` dominates — up to a constant
depending on the forms alone — the smaller of the two local approximation factors of Roth's
theorem at the zeros of the two forms.

## Main results

* `NumberField.approxProd`: the central quantity.
* `NumberField.approxProd_smul`: it is invariant under scaling, hence a function on `ℙ(Kⁿ⁺¹)`.
* `Height.mulHeight_eq_mulHeight₁_div`: for two coordinates, the projective height of `x` is the
  height of the ratio of its coordinates.
* `NumberField.det_ne_zero_of_linearIndependent`: two linearly independent forms in two variables
  have a nonvanishing determinant.
* `NumberField.onePointApprox_min_le_localFactor`: the local step of Layer 3.4.

## Implementation notes

⚠ **The invariance under scaling needs `LiesOver`.** The numerator of a local factor is measured
by `w v`, an absolute value of `F`, and the denominator by `v`, an absolute value of `K`; under
`x ↦ c • x` the first scales by `w v (algebraMap K F c)` and the second by `v c`. These agree
only because `w v` lies over `v`. So `approxProd` is a function on projective space only relative
to the `LiesOver` hypotheses that Layers 3.2 to 3.4 carry anyway — a scaling-invariant quantity
cannot be read off the definition alone.

⚠ **Two coordinates, not `Fin 2`.** Everything here is stated for an arbitrary index type with
two elements `i₀ ≠ i₁`, given as `∀ i, i = i₀ ∨ i = i₁`, and never transported along an
equivalence with `Fin 2`. The transport would have to be carried through `approxProd`, through
`LinearIndependent` and through `Module.Dual`, where it buys nothing; the supremum over the index
type and the height of the tuple are the only places where `Fin 2` appears, and they are handled
by the two lemmas below.

⚠ **The coefficients of the forms are a hypothesis, not a definition.** A linear form on `ι → F`
is given here by `∀ y, L i y = a i * y i₀ + b i * y i₁` rather than by extracting `a` and `b`
from `L`; the extraction is `L i (Pi.single i₀ 1)` and is done once, in
`DiophantineApproximation/RothProjective.lean`, so that no new name for the coefficients of a
linear form enters the library.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Theorem 7.2.2 and Example 7.2.7.

This is part of Layer 3.4 of the `DiophantineApproximation` roadmap.
-/

section

open Height Module

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

/-- The supremum of a real-valued function on a two-element index type is the larger of its two
values. -/
theorem iSup_eq_max_of_forall_eq_or {ι : Type*} [Finite ι] {i₀ i₁ : ι}
    (hall : ∀ i, i = i₀ ∨ i = i₁) (f : ι → ℝ) : ⨆ i, f i = max (f i₀) (f i₁) := by
  have : Nonempty ι := ⟨i₀⟩
  have hbdd : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
  refine le_antisymm (ciSup_le fun i ↦ ?_) (max_le (le_ciSup hbdd i₀) (le_ciSup hbdd i₁))
  rcases hall i with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- A tuple indexed by a two-element type has the height of the pair of its two entries. -/
theorem mulHeight_eq_mulHeight_pair {ι : Type*} [Finite ι] {i₀ i₁ : ι}
    (hall : ∀ i, i = i₀ ∨ i = i₁) (x : ι → K) :
    mulHeight x = mulHeight ![x i₀, x i₁] := by
  have hsup : ∀ v : AbsoluteValue K ℝ,
      (⨆ i, v (x i)) = ⨆ j : Fin 2, v (![x i₀, x i₁] j) := by
    intro v
    rw [iSup_eq_max_of_forall_eq_or hall fun i ↦ v (x i),
      iSup_eq_max_of_forall_eq_or (i₀ := (0 : Fin 2)) (i₁ := 1) (fun j ↦ by omega)
        fun j ↦ v (![x i₀, x i₁] j)]
    simp
  rcases eq_or_ne x 0 with rfl | hx
  · have : ![(0 : K), 0] = 0 := by
      funext j
      fin_cases j <;> rfl
    simp [this]
  · have hx' : ![x i₀, x i₁] ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      rcases hall i with rfl | rfl
      · exact fun h ↦ hi (by simpa using congrFun h 0)
      · exact fun h ↦ hi (by simpa using congrFun h 1)
    rw [mulHeight_eq hx, mulHeight_eq hx']
    simp only [hsup]

/-- **The projective height in two coordinates is the height of the ratio.** -/
theorem mulHeight_eq_mulHeight₁_div {ι : Type*} [Finite ι] {i₀ i₁ : ι}
    (hall : ∀ i, i = i₀ ∨ i = i₁) (x : ι → K) :
    mulHeight x = mulHeight₁ (x i₁ / x i₀) := by
  rw [mulHeight₁_div_eq_mulHeight, mulHeight_eq_mulHeight_pair hall x, mulHeight_swap]

end Height

/-- The index type of a two-element family is exhausted by its two members. -/
theorem Finset.univ_eq_pair_of_forall_eq_or {ι : Type*} [Fintype ι] [DecidableEq ι] {i₀ i₁ : ι}
    (hall : ∀ i, i = i₀ ∨ i = i₁) : (Finset.univ : Finset ι) = {i₀, i₁} :=
  (Finset.eq_univ_of_forall fun i ↦ by
    rcases hall i with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)).symm

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
variable {ι : Type*} [Fintype ι]

/-- **The central quantity of the Subspace Theorem.** For finite sets `Sinf`, `Sfin` of places of
`K`, an absolute value `w v` of `F` over each, and linear forms `L v i` over `F`, this is
`∏_{v ∈ S} ∏ᵢ ‖L_{v,i}(x)‖_v / ‖x‖_v` in Mathlib's normalization, for a point `x` of `Kⁿ⁺¹`. The
forms and the absolute values are indexed by the underlying absolute value of a place, so that one
family serves both finsets. -/
noncomputable def approxProd (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (x : ι → K) : ℝ :=
  (∏ v ∈ Sinf, (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j)) ^ v.mult) *
    ∏ v ∈ Sfin, ∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j)

omit [NumberField F] in
/-- The central quantity is a product of quotients of nonnegative reals. -/
theorem approxProd_nonneg (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (x : ι → K) :
    0 ≤ approxProd Sinf Sfin w L x := by
  have hfac : ∀ (v : AbsoluteValue K ℝ) (W : AbsoluteValue F ℝ),
      (0 : ℝ) ≤ ∏ i, W (L v i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) := by
    intro v W
    exact Finset.prod_nonneg fun i _ ↦
      div_nonneg (W.nonneg _) (Real.iSup_nonneg fun j ↦ v.nonneg _)
  exact mul_nonneg (Finset.prod_nonneg fun v _ ↦ pow_nonneg (hfac v.1 (w v.1)) _)
    (Finset.prod_nonneg fun v _ ↦ hfac v.1 (w v.1))

/-- **The central quantity is invariant under scaling, hence a function on projective space.**
This is what makes the Subspace Theorem a statement about subspaces. -/
theorem approxProd_smul (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (x : ι → K) {c : K} (hc : c ≠ 0) :
    approxProd Sinf Sfin w L (c • x) = approxProd Sinf Sfin w L x := by
  have hfac : ∀ (v : AbsoluteValue K ℝ) (W : AbsoluteValue F ℝ), W.LiesOver v →
      (∏ i, W (L v i fun j ↦ algebraMap K F ((c • x) j)) / ⨆ j, v ((c • x) j))
        = ∏ i, W (L v i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) := by
    intro v W hW
    have : W.LiesOver v := hW
    have hcv : 0 < v c := v.pos hc
    have hnum : ∀ i, W (L v i fun j ↦ algebraMap K F ((c • x) j))
        = v c * W (L v i fun j ↦ algebraMap K F (x j)) := by
      intro i
      have harg : (fun j ↦ algebraMap K F ((c • x) j))
          = algebraMap K F c • fun j ↦ algebraMap K F (x j) := by
        funext j
        simp
      rw [harg, map_smul, smul_eq_mul, map_mul,
        AbsoluteValue.apply_algebraMap_of_liesOver (v := v) W c]
    have hden : (⨆ j, v ((c • x) j)) = v c * ⨆ j, v (x j) := by
      have : ∀ j, v ((c • x) j) = v c * v (x j) := fun j ↦ by
        simp [smul_eq_mul, map_mul]
      simp only [this]
      exact Real.mul_iSup_of_nonneg (v.nonneg c) _ |>.symm
    simp only [hnum, hden]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [mul_div_mul_left _ _ hcv.ne']
  rw [approxProd, approxProd]
  congr 1
  · exact Finset.prod_congr rfl fun v hv ↦
      congrArg (fun t : ℝ ↦ t ^ v.mult) (hfac v.1 (w v.1) (hwInf v hv))
  · exact Finset.prod_congr rfl fun v hv ↦ hfac v.1 (w v.1) (hwFin v hv)

omit [NumberField F] [Fintype ι] in
/-- **Linear independence of two forms in two variables is the nonvanishing of their
determinant.** This is Cramer's criterion, and it is the only place in Layer 3.4 where the
hypothesis `LinearIndependent F (L v)` of the Subspace Theorem is used. -/
theorem det_ne_zero_of_linearIndependent [Finite ι] {i₀ i₁ : ι} (hne : i₀ ≠ i₁)
    (hall : ∀ i, i = i₀ ∨ i = i₁) {L : ι → Dual F (ι → F)} (hL : LinearIndependent F L)
    {a b : ι → F} (hab : ∀ i, ∀ y : ι → F, L i y = a i * y i₀ + b i * y i₁) :
    a i₀ * b i₁ - a i₁ * b i₀ ≠ 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  intro hd
  have key : ∀ c₀ c₁ : F, (∀ y : ι → F, c₀ * L i₀ y + c₁ * L i₁ y = 0) → c₀ = 0 ∧ c₁ = 0 := by
    intro c₀ c₁ hrel
    set g : ι → F := fun i ↦ if i = i₀ then c₀ else c₁ with hg
    have hg₀ : g i₀ = c₀ := by rw [hg]; exact ite_eq_left rfl
    have hg₁ : g i₁ = c₁ := by rw [hg]; exact ite_eq_right (Ne.symm hne)
    have hsum : ∑ i, g i • L i = 0 := by
      refine LinearMap.ext fun y ↦ ?_
      rw [LinearMap.sum_apply, LinearMap.zero_apply,
        Finset.univ_eq_pair_of_forall_eq_or hall, Finset.sum_pair hne]
      simp only [LinearMap.smul_apply, smul_eq_mul, hg₀, hg₁]
      exact hrel y
    have hzero := Fintype.linearIndependent_iff.mp hL g hsum
    exact ⟨hg₀ ▸ hzero i₀, hg₁ ▸ hzero i₁⟩
  by_cases hb : b i₀ = 0 ∧ b i₁ = 0
  · obtain ⟨ha₁, ha₀⟩ := key (a i₁) (-a i₀) fun y ↦ by
      rw [hab i₀ y, hab i₁ y, hb.1, hb.2]
      ring
    have ha₀' : a i₀ = 0 := by
      have := neg_eq_zero.mp ha₀
      exact this
    refine hL.ne_zero i₀ (LinearMap.ext fun y ↦ ?_)
    rw [hab i₀ y, ha₀', hb.1, LinearMap.zero_apply]
    ring
  · obtain ⟨hb₁, hb₀⟩ := key (b i₁) (-b i₀) fun y ↦ by
      rw [hab i₀ y, hab i₁ y]
      have : b i₁ * (a i₀ * y i₀ + b i₀ * y i₁) + -b i₀ * (a i₁ * y i₀ + b i₁ * y i₁)
          = (a i₀ * b i₁ - a i₁ * b i₀) * y i₀ := by ring
      rw [this, hd, zero_mul]
    exact hb ⟨neg_eq_zero.mp hb₀, hb₁⟩

/-- **The local step of Layer 3.4.** At one place, the smaller of the two local approximation
factors of Roth's theorem — at the zeros of the two forms, evaluated at `β = x i₁ / x i₀` — is at
most a constant depending on the forms alone times the local factor of `approxProd`. -/
theorem onePointApprox_min_le_localFactor {u : AbsoluteValue K ℝ} (W : AbsoluteValue F ℝ)
    [W.LiesOver u] {i₀ i₁ : ι} (hne : i₀ ≠ i₁) (hall : ∀ i, i = i₀ ∨ i = i₁)
    {L : ι → Dual F (ι → F)} {a b : ι → F}
    (hab : ∀ i, ∀ y : ι → F, L i y = a i * y i₀ + b i * y i₁)
    (hd : a i₀ * b i₁ - a i₁ * b i₀ ≠ 0) {x : ι → K} (hx : x i₀ ≠ 0) :
    min (W.onePointApprox (OnePoint.formRoot (a i₀) (b i₀)) (algebraMap K F (x i₁ / x i₀)))
        (W.onePointApprox (OnePoint.formRoot (a i₁) (b i₁)) (algebraMap K F (x i₁ / x i₀)))
      ≤ (W.formConst (a i₀) (b i₀) + W.formConst (a i₁) (b i₁))
          * ((W (a i₀) + W (a i₁) + W (b i₀) + W (b i₁)) / W (a i₀ * b i₁ - a i₁ * b i₀))
        * ∏ i, W (L i fun j ↦ algebraMap K F (x j)) / ⨆ j, u (x j) := by
  classical
  set β : F := algebraMap K F (x i₁ / x i₀) with hβ
  have hux : 0 < u (x i₀) := u.pos hx
  have hx' : algebraMap K F (x i₀) ≠ 0 := fun h ↦
    hx ((algebraMap K F).injective (by rw [h, map_zero]))
  have hmap : algebraMap K F (x i₁) = algebraMap K F (x i₀) * β := by
    rw [hβ, map_div₀]
    field_simp
  have hWβ : W β = u (x i₁) / u (x i₀) := by
    rw [hβ, AbsoluteValue.apply_algebraMap_of_liesOver (v := u) W, map_div₀]
  have hden : (⨆ j, u (x j)) = u (x i₀) * max 1 (W β) := by
    rw [Height.iSup_eq_max_of_forall_eq_or hall fun j ↦ u (x j), hWβ,
      mul_max_of_nonneg _ _ hux.le, mul_one, mul_div_cancel₀ _ hux.ne']
  have hfac : ∀ i, W (L i fun j ↦ algebraMap K F (x j)) / ⨆ j, u (x j)
      = W (a i + b i * β) / max 1 (W β) := by
    intro i
    have hval : (L i fun j ↦ algebraMap K F (x j))
        = algebraMap K F (x i₀) * (a i + b i * β) := by
      rw [hab i, hmap]
      ring
    rw [hval, map_mul, AbsoluteValue.apply_algebraMap_of_liesOver (v := u) W, hden,
      mul_div_mul_left _ _ hux.ne']
  rw [Finset.univ_eq_pair_of_forall_eq_or hall, Finset.prod_pair hne, hfac i₀, hfac i₁]
  exact W.onePointApprox_min_le hd β

end NumberField

/-! ### Acceptance criteria -/

/-- **The central quantity is a function on projective space.** Scaling a point by a nonzero
element of `K` multiplies every numerator and every denominator of a local factor by the same
`v c`, once the absolute values of `F` lie over the places of `K`. -/
example {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    {ι : Type*} [Fintype ι] (Sinf : Finset (NumberField.InfinitePlace K))
    (Sfin : Finset (NumberField.FinitePlace K)) (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (x : ι → K) {c : K} (hc : c ≠ 0) :
    NumberField.approxProd Sinf Sfin w L (c • x) = NumberField.approxProd Sinf Sfin w L x :=
  NumberField.approxProd_smul Sinf Sfin w hwInf hwFin L x hc

/-- **The affine chart: the height of `(1, β)` is the height of `β`.** -/
example {K : Type*} [Field K] [AdmissibleAbsValues K] (β : K) :
    mulHeight (![1, β] : Fin 2 → K) = mulHeight₁ β := by
  rw [Height.mulHeight_eq_mulHeight₁_div (i₀ := 0) (i₁ := 1)
    (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1)]
  simp

/-- ⚠ **The point at infinity has height `1`.** The ratio `x 1 / x 0` is Lean's junk `0` there,
and `mulHeight₁ 0 = 1`; the projective height of `[0 : 1]` is also `1`, by the product formula.
So `Height.mulHeight_eq_mulHeight₁_div` needs no hypothesis `x i₀ ≠ 0`, and the reading "the
height of `x` is the height of `β`" is correct even where `β` is not defined. -/
example {K : Type*} [Field K] [AdmissibleAbsValues K] (y : K) :
    mulHeight (![0, y] : Fin 2 → K) = 1 := by
  rw [Height.mulHeight_eq_mulHeight₁_div (i₀ := 0) (i₁ := 1)
    (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1)]
  simp

end
end Upstream84

-- Upstream file DiophantineApproximation/FinitePlaceValues.lean
section Upstream85
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.



/-!
# The values of a finite place

Three facts about a finite place `v` of a number field `K` that Layer 4.1 needs and Mathlib does
not state in this form. The values of `v` on `Kˣ` are exactly the integer powers of `N 𝔭`, the
norm of its prime; so for every real `r` there is a largest value of `v` that is at most `r`,
`NumberField.FinitePlace.floorValue v r`, and it misses `r` by a factor less than `N 𝔭`. An
algebraic integer can be chosen to be a unit at one place and as small as prescribed at finitely
many others. And a determinant whose rows are bounded at `v` is at most the product of the bounds.

## Main definitions

* `NumberField.FinitePlace.floorValue`: the largest value of `v` on `K` that is at most `r`.

## Main results

* `NumberField.FinitePlace.exists_apply_eq_zpow` and `NumberField.FinitePlace.zpow_mem_range`: the
  values of `v` on `Kˣ` are the integer powers of `N 𝔭`, all of them.
* `NumberField.FinitePlace.floorValue_le`, `NumberField.FinitePlace.lt_mul_floorValue`,
  `NumberField.FinitePlace.exists_apply_eq_floorValue` and
  `NumberField.FinitePlace.apply_le_floorValue`: the largest value at most `r` is at most `r`,
  exceeds `r / N 𝔭`, is a value, and bounds every value at most `r`.
* `NumberField.FinitePlace.exists_apply_eq_one_forall_apply_le`: **approximation at finitely many
  places** — an algebraic integer that is a unit at `v₀` and as small as prescribed on a finite
  set `T ∌ v₀`.
* `NumberField.FinitePlace.exists_ne_zero_forall_apply_le`: a nonzero algebraic integer as small
  as prescribed on a finite set.
* `NumberField.FinitePlace.exists_eq_of_forall_apply_le_one`: an element integral at every finite
  place is an algebraic integer.
* `NumberField.FinitePlace.apply_det_le_prod`: the ultrametric Leibniz bound.

## Implementation notes

⚠ **Approximation is prime avoidance and a power, not the Chinese remainder theorem.** An element
of `∏_{v ∈ T} 𝔭_v` outside `𝔭_{v₀}` exists because a prime containing a product of primes contains
one of them, and maximal ideals are not contained in each other; its `m`-th power is a unit at
`v₀` and tends to `0` at every place of `T`. No exponent has to be computed, and no congruence
solved.

⚠ **The largest value at most `r` is a definition in closed form**, `N 𝔭 ^ ⌊log_{N 𝔭} r⌋`, rather
than a supremum over `K`: the four properties above are what every use needs, and each is one
line from the closed form once the value group is known.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
§1.3 and 7.5.6, where the value of the finite-place volume of an approximation domain is taken in
`Q ^ c` rather than in the value group.

This is Layer 4.1 (infrastructure) of the `DiophantineApproximation` roadmap.
-/

section

open Filter IsDedekindDomain

namespace NumberField.FinitePlace

variable {K : Type*} [Field K] [NumberField K]

/-- A finite place is the place of its own prime. -/
theorem apply_eq_mk_maximalIdeal (v : FinitePlace K) (x : K) :
    v x = FinitePlace.mk v.maximalIdeal x := by
  rw [FinitePlace.mk_maximalIdeal]

/-- An element of `K` that is integral at every finite place is an algebraic integer. -/
theorem exists_eq_of_forall_apply_le_one {x : K} (hx : ∀ v : FinitePlace K, v x ≤ 1) :
    ∃ z : 𝓞 K, (z : K) = x := by
  obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x
    fun P ↦ (FinitePlace.mk_le_one_iff P x).1 (hx _)
  exact ⟨z, hz⟩

private theorem exists_pow_le {t : K} {T : Finset (FinitePlace K)} (ht : ∀ v ∈ T, v t < 1)
    {ε : FinitePlace K → ℝ} (hε : ∀ v ∈ T, 0 < ε v) : ∃ m : ℕ, ∀ v ∈ T, v (t ^ m) ≤ ε v := by
  have h : ∀ v ∈ T, ∀ᶠ m : ℕ in atTop, v (t ^ m) ≤ ε v := by
    intro v hv
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (apply_nonneg v t) (ht v hv)
    filter_upwards [this.eventually (ge_mem_nhds (hε v hv))] with m hm
    rwa [map_pow]
  exact ((eventually_all_finset T).2 h).exists

/-- **Prime avoidance at finitely many places**: an algebraic integer lying in the prime of
every place of `T` and outside the prime of `v₀`. -/
theorem exists_apply_eq_one_forall_apply_lt_one (v₀ : FinitePlace K) (T : Finset (FinitePlace K))
    (hv₀ : v₀ ∉ T) : ∃ t : 𝓞 K, v₀ (t : K) = 1 ∧ ∀ v ∈ T, v (t : K) < 1 := by
  have hp : ∀ v : FinitePlace K, ∃ p : 𝓞 K, v ≠ v₀ →
      p ∈ v.maximalIdeal.asIdeal ∧ p ∉ v₀.maximalIdeal.asIdeal := by
    intro v
    by_cases hv : v = v₀
    · exact ⟨0, fun h ↦ (h hv).elim⟩
    have hle : ¬ v.maximalIdeal.asIdeal ≤ v₀.maximalIdeal.asIdeal := by
      intro hle
      have := v.maximalIdeal.isMaximal.eq_of_le v₀.maximalIdeal.isPrime.ne_top hle
      exact hv (FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext this))
    obtain ⟨p, hp, hp'⟩ := IsConcreteLE.not_le_iff_exists.1 hle
    exact ⟨p, fun _ ↦ ⟨hp, hp'⟩⟩
  choose p hp using hp
  have hne : ∀ v ∈ T, v ≠ v₀ := fun v hv h ↦ hv₀ (h ▸ hv)
  refine ⟨∏ v ∈ T, p v, ?_, fun v hv ↦ ?_⟩
  · rw [apply_eq_mk_maximalIdeal, FinitePlace.mk_eq_one_iff_notMem]
    have := v₀.maximalIdeal.isPrime
    rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨v, hv, hmem⟩
    exact (hp v (hne v hv)).2 hmem
  · rw [apply_eq_mk_maximalIdeal, FinitePlace.mk_lt_one_iff_mem]
    have := v.maximalIdeal.isPrime
    exact Ideal.IsPrime.prod_mem_iff.2 ⟨v, hv, (hp v (hne v hv)).1⟩

/-- **Approximation at finitely many places**: an algebraic integer which is a unit at `v₀` and
as small as prescribed at every place of `T`. -/
theorem exists_apply_eq_one_forall_apply_le (v₀ : FinitePlace K) (T : Finset (FinitePlace K))
    (hv₀ : v₀ ∉ T) {ε : FinitePlace K → ℝ} (hε : ∀ v ∈ T, 0 < ε v) :
    ∃ s : 𝓞 K, v₀ (s : K) = 1 ∧ ∀ v ∈ T, v (s : K) ≤ ε v := by
  obtain ⟨t, ht₀, ht⟩ := exists_apply_eq_one_forall_apply_lt_one v₀ T hv₀
  obtain ⟨m, hm⟩ := exists_pow_le ht hε
  exact ⟨t ^ m, by push_cast; rw [map_pow, ht₀, one_pow],
    fun v hv ↦ by push_cast; exact hm v hv⟩

/-- A nonzero algebraic integer as small as prescribed at every place of `T`. -/
theorem exists_ne_zero_forall_apply_le (T : Finset (FinitePlace K)) {ε : FinitePlace K → ℝ}
    (hε : ∀ v ∈ T, 0 < ε v) : ∃ d : 𝓞 K, d ≠ 0 ∧ ∀ v ∈ T, v (d : K) ≤ ε v := by
  have hp : ∀ v : FinitePlace K, ∃ p : 𝓞 K, p ∈ v.maximalIdeal.asIdeal ∧ p ≠ 0 :=
    fun v ↦ Submodule.exists_mem_ne_zero_of_ne_bot v.maximalIdeal.ne_bot
  choose p hp hp0 using hp
  have ht : ∀ v ∈ T, v ((∏ w ∈ T, p w : 𝓞 K) : K) < 1 := by
    intro v hv
    rw [apply_eq_mk_maximalIdeal, FinitePlace.mk_lt_one_iff_mem]
    have := v.maximalIdeal.isPrime
    exact Ideal.IsPrime.prod_mem_iff.2 ⟨v, hv, hp v⟩
  obtain ⟨m, hm⟩ := exists_pow_le ht hε
  refine ⟨(∏ w ∈ T, p w) ^ m, pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun w _ ↦ hp0 w),
    fun v hv ↦ ?_⟩
  have := hm v hv
  push_cast at this ⊢
  exact this


/-- The ultrametric inequality for a finite sum, against a common bound. -/
theorem apply_sum_le_of_forall_le (v : FinitePlace K) {α : Type*} {s : Finset α} {f : α → K} {R : ℝ}
    (hR : 0 ≤ R) (h : ∀ a ∈ s, v (f a) ≤ R) : v (∑ a ∈ s, f a) ≤ R :=
  Finset.sum_induction f (fun y ↦ v y ≤ R) (fun a b ha hb ↦ (v.add_le a b).trans (max_le ha hb))
    (by simpa using hR) h

/-- An element of the ideal generated by `g` is at most the largest value on `g`. -/
theorem apply_le_iSup_of_mem_span (v : FinitePlace K) {m : ℕ} (g : Fin m → 𝓞 K) {t : 𝓞 K}
    (ht : t ∈ Ideal.span (Set.range g)) : v (t : K) ≤ ⨆ k, v (g k : K) := by
  obtain ⟨r, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 ht
  have hbdd : BddAbove (Set.range fun k ↦ v (g k : K)) := Set.finite_range _ |>.bddAbove
  have h0 : 0 ≤ ⨆ k, v (g k : K) := Real.iSup_nonneg fun k ↦ apply_nonneg _ _
  push_cast
  refine apply_sum_le_of_forall_le v h0 fun k _ ↦ ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left (apply_nonneg _ _) (apply_le_one v (r k))).trans
    (le_ciSup hbdd k)

/-- The norm of the prime of a finite place exceeds `1`. -/
theorem one_lt_absNorm (v : FinitePlace K) :
    (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal

/-- The values of a finite place on `Kˣ` are the integer powers of the norm of its prime. -/
theorem exists_apply_eq_zpow (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    ∃ k : ℤ, v x = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ k := by
  rw [apply_eq_mk_maximalIdeal, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def,
    WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).2 hx)]
  exact ⟨_, by push_cast; rfl⟩

/-- Every integer power of the norm of the prime is a value. -/
theorem zpow_mem_range (v : FinitePlace K) (k : ℤ) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ k ∈ Set.range v := by
  obtain ⟨π, hπ⟩ := v.maximalIdeal.valuation_exists_uniformizer K
  have hπ0 : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.zero_ne_coe hπ
  have hv : v π = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-1 : ℤ) := by
    rw [apply_eq_mk_maximalIdeal, FinitePlace.mk_apply, FinitePlace.norm_embedding,
      HeightOneSpectrum.adicAbv_def,
      WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).2 hπ0)]
    rw [hπ, WithZero.log_exp]
    push_cast
    rfl
  refine ⟨π ^ (-k), ?_⟩
  rw [map_zpow₀, hv, ← zpow_mul]
  simp

/-- **The largest value of `v` on `K` that is at most `r`.** -/
noncomputable def floorValue (v : FinitePlace K) (r : ℝ) : ℝ :=
  (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
    ⌊Real.logb (Ideal.absNorm v.maximalIdeal.asIdeal) r⌋

/-- The largest value at most `r` is positive, whatever `r`. -/
theorem floorValue_pos (v : FinitePlace K) (r : ℝ) : 0 < v.floorValue r :=
  zpow_pos (zero_lt_one.trans v.one_lt_absNorm) _

/-- The largest value at most `r` is at most `r`. -/
theorem floorValue_le (v : FinitePlace K) {r : ℝ} (hr : 0 < r) : v.floorValue r ≤ r := by
  have hN := v.one_lt_absNorm
  unfold floorValue
  rw [← Real.rpow_intCast]
  calc _ ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
        Real.logb (Ideal.absNorm v.maximalIdeal.asIdeal) r :=
        Real.rpow_le_rpow_of_exponent_le hN.le (Int.floor_le _)
    _ = r := Real.rpow_logb (by linarith) hN.ne' hr

/-- **The largest value at most `r` misses `r` by less than the norm of the prime.** -/
theorem lt_mul_floorValue (v : FinitePlace K) {r : ℝ} (hr : 0 < r) :
    r < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) * v.floorValue r := by
  have hN := v.one_lt_absNorm
  unfold floorValue
  rw [← zpow_one_add₀ (by linarith), ← Real.rpow_intCast]
  calc r = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
        Real.logb (Ideal.absNorm v.maximalIdeal.asIdeal) r :=
        (Real.rpow_logb (by linarith) hN.ne' hr).symm
    _ < _ := by
        refine Real.rpow_lt_rpow_of_exponent_lt hN ?_
        push_cast
        linarith [Int.lt_floor_add_one (Real.logb (Ideal.absNorm v.maximalIdeal.asIdeal) r)]

/-- The largest value at most `r` is a value. -/
theorem exists_apply_eq_floorValue (v : FinitePlace K) (r : ℝ) :
    ∃ x : K, v x = v.floorValue r :=
  v.zpow_mem_range _

/-- A value at most `r` is at most the largest value at most `r`. -/
theorem apply_le_floorValue (v : FinitePlace K) {r : ℝ} {x : K} (hx : v x ≤ r) :
    v x ≤ v.floorValue r := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [map_zero]; exact (v.floorValue_pos r).le
  have hN := v.one_lt_absNorm
  obtain ⟨k, hk⟩ := v.exists_apply_eq_zpow hx0
  rw [hk] at hx ⊢
  unfold floorValue
  refine zpow_le_zpow_right₀ hN.le (Int.le_floor.2 ?_)
  rw [Real.le_logb_iff_rpow_le hN (lt_of_lt_of_le (zpow_pos (by linarith) k) hx),
    Real.rpow_intCast]
  exact hx

/-- **The ultrametric Leibniz bound**: a determinant whose rows are bounded is at most the
product of the bounds. -/
theorem apply_det_le_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (v : FinitePlace K)
    (N : Matrix ι ι K) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (h : ∀ i k, v (N i k) ≤ r i) :
    v N.det ≤ ∏ i, r i := by
  rw [Matrix.det_apply]
  refine apply_sum_le_of_forall_le v (Finset.prod_nonneg fun i _ ↦ hr i) fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, map_mul]
  have hs : v ((σ.sign : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  rw [hs, one_mul, map_prod, ← Equiv.prod_comp σ r]
  exact Finset.prod_le_prod₀ (fun i _ ↦ apply_nonneg _ _) fun i _ ↦ h (σ i) i

end NumberField.FinitePlace

end
end Upstream85

-- Upstream file DiophantineApproximation/ModuleCovolume.lean
section Upstream86
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.








/-!
# The covolume of an `𝓞 K`-lattice, read at the finite places

For a number field `K` and a finitely generated `𝓞 K`-submodule `Λ` of `Kⁱ` spanning it over `K`,
the image of `Λ` under the mixed embedding is a lattice in `(K ⊗ ℝ)ⁱ = ι → mixedSpace K`, and

```text
covol Λ  =  (∏ᶠ_{v ∤ ∞} B v)⁻¹ · covol (𝓞 K) ^ #ι,
```

where `B v` is the largest value of `v` on the determinants `det (x 1, …, x #ι)` of tuples of
vectors of `Λ`. The factor `(∏ᶠ B v)⁻¹` is the generalized index of `Λ` in `(𝓞 K)ⁱ` —
generalized because `Λ` need not lie in `(𝓞 K)ⁱ` — and the statement computes it one place at a
time without ever forming a quotient.

## Main definitions

* `Submodule.mixedImage`: an `𝓞 K`-submodule of `Kⁱ` read in `ι → mixedSpace K`.

## Main results

* `Submodule.covolume_mixedImage`: the display above.
* `Submodule.discreteTopology_mixedImage` and `Submodule.isZLattice_mixedImage`: the image is a
  lattice.
* `Submodule.exists_integral_pseudoBasis`: `Λ = ⊕ J i • y i` for a `K`-basis `y` and nonzero
  integral ideals `J i`.
* `Submodule.exists_basis_mixedImage_of_pseudoBasis`: the covolume of such a lattice is
  `|N (det y)| ∏ N (J i)` times that of `(𝓞 K)ⁱ`.
* `NumberField.mixedEmbedding.abs_algebraNorm_eq_norm`: the real norm of the mixed space is, up to
  sign, Mathlib's `mixedEmbedding.norm`, the product of the local norms.
* `NumberField.mixedEmbedding.instBorelSpacePi` and
  `NumberField.mixedEmbedding.instIsAddHaarMeasurePi`: the Borel structure and the Haar measure of
  `ι → mixedSpace K`.

## Implementation notes

⚠ **The covolume is read from maximal determinants, and a pseudo-basis enters only the proof.** For
`Λ = ⊕ J i • y i` the covolume is `|N (det y)| ∏ N (J i)` times that of `(𝓞 K)ⁱ` — the ideal
lattices of Mathlib's `fractionalIdealLatticeBasis` in the coordinates, then the `mixedSpace
K`-linear map of `y` — and at each finite place `v (det y) ∏ max_k v (g i k)` is the largest value
of `v` on the determinants of tuples of `Λ`, for generators `g i` of `J i`. The product formula
and `NumberField.FinitePlace.finprod_iSup_eq_inv_absNorm` then turn the two norms into
`(∏ᶠ B v)⁻¹`. So a caller who knows `Λ` only through local conditions — Layer 4.1's approximation
module — never sees a pseudo-basis, a localization or an index.

⚠ **The ambient is `ι → mixedSpace K`, not `ArithmeticHeights`' euclidean `mixedPi K ι`.** Layer
4.1's body is cut out by `normAtPlace`, which lives on `mixedSpace K`, and its volume is a product
of Lebesgue measures there. Mathlib's instance search does not find the Borel structure and the
Haar property of the product measure on `ι → mixedSpace K` — it fails on the `∀ i`-instances of
the factors, which it finds one at a time — so both are declared here, once, from the factors'.

⚠ **The determinant of the change of variables is one algebra norm.** The map `z ↦ yᵀ z` is
`mixedSpace K`-linear, so its real determinant is `Algebra.norm ℝ (det y)` by
`LinearMap.det_restrictScalars`; no place is looked at separately.

## References

E. Steinitz, "Rechteckige Systeme und Moduln in algebraischen Zahlkörpern", *Mathematische
Annalen* **71** (1911), 328–354, for the pseudo-basis. E. Bombieri and W. Gubler, *Heights in
Diophantine Geometry*, Cambridge University Press (2006), Lemma 7.5.7, whose finite-place volumes
this replaces.

This is Layer 4.1 (infrastructure) of the `DiophantineApproximation` roadmap.
-/

section

open Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open scoped nonZeroDivisors

namespace NumberField.mixedEmbedding

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

/-- The real norm on the mixed space, up to sign, is the product of the local norms. -/
theorem abs_algebraNorm_eq_norm (z : mixedSpace K) :
    |Algebra.norm ℝ z| = mixedEmbedding.norm z := by
  classical
  rw [norm_mixedSpace, mixedEmbedding.norm_apply, prod_eq_prod_mul_prod, abs_mul,
    Finset.abs_prod, abs_of_nonneg (Finset.prod_nonneg fun w _ ↦ Complex.normSq_nonneg _)]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [normAtPlace_apply_of_isReal w.2, mult_isReal, pow_one, Real.norm_eq_abs]
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [normAtPlace_apply_of_isComplex w.2, mult_isComplex, Complex.normSq_eq_norm_sq]

/-- The real norm of an element of `K`, read in the mixed space, is its norm over `ℚ`. -/
theorem abs_algebraNorm_mixedEmbedding (x : K) :
    |Algebra.norm ℝ (mixedEmbedding K x)| = |Algebra.norm ℚ x| := by
  rw [abs_algebraNorm_eq_norm, norm_eq_norm]

open scoped Classical in
/-- A fractional ideal has a `ℤ`-basis in the mixed space indexed by `Fin [K : ℚ]`, with the
volume of its fundamental domain `N 𝔞` times that of `𝓞 K`. -/
theorem exists_idealLatticeBasis (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ (a : Fin (finrank ℚ K) → K) (b : Basis (Fin (finrank ℚ K)) ℝ (mixedSpace K)),
      (∀ k, b k = mixedEmbedding K (a k)) ∧
      (∀ x : K, x ∈ Submodule.span ℤ (Set.range a) ↔ x ∈ (I : FractionalIdeal (𝓞 K)⁰ K)) ∧
      MeasureTheory.volume (ZSpan.fundamentalDomain b) =
        ENNReal.ofReal (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K)) *
          MeasureTheory.volume (ZSpan.fundamentalDomain (latticeBasis K)) := by
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ I) = finrank ℚ K := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, fractionalIdeal_rank, RingOfIntegers.rank]
  set e := Fintype.equivFinOfCardEq hcard
  refine ⟨basisOfFractionalIdeal K I ∘ e.symm, (fractionalIdealLatticeBasis K I).reindex e,
    fun k ↦ ?_, fun x ↦ ?_, ?_⟩
  · simp
  · rw [show Set.range (basisOfFractionalIdeal K I ∘ e.symm)
        = Set.range (basisOfFractionalIdeal K I) by
      rw [Set.range_comp, e.symm.range_eq_univ, Set.image_univ]]
    exact mem_span_basisOfFractionalIdeal K
  · rw [ZSpan.fundamentalDomain_reindex, volume_fundamentalDomain_fractionalIdealLatticeBasis]


open MeasureTheory in
open scoped Classical in
/-- The Borel structure of the space of tuples. -/
instance instBorelSpacePi : @BorelSpace (ι → mixedSpace K)
    (UniformSpace.toTopologicalSpace (self := PseudoMetricSpace.toUniformSpace)) _ := by
  have h : BorelSpace (mixedSpace K) := inferInstance
  exact @Pi.borelSpace ι (fun _ ↦ mixedSpace K) _ _ _ _ (fun _ ↦ h)

open MeasureTheory in
open scoped Classical in
/-- The volume of the space of tuples is a Haar measure. -/
instance instIsAddHaarMeasurePi : (volume : Measure (ι → mixedSpace K)).IsAddHaarMeasure := by
  have h : MeasurableAdd (mixedSpace K) := inferInstance
  exact @Measure.pi.isAddHaarMeasure ι (fun _ ↦ mixedSpace K) _ _ (fun _ ↦ volume) _ _ _ _
    (fun _ ↦ h)

open MeasureTheory in
open scoped Classical in
/-- The fundamental domain of a product basis is the product of the fundamental domains. -/
theorem fundamentalDomain_pi_basis {η : Type*} (b : ι → Basis η ℝ (mixedSpace K)) :
    ZSpan.fundamentalDomain (Pi.basis b) =
      Set.univ.pi fun i ↦ ZSpan.fundamentalDomain (b i) := by
  ext z
  simp only [ZSpan.mem_fundamentalDomain, Pi.basis_repr, Set.mem_pi, Set.mem_univ, true_implies,
    Sigma.forall]

end NumberField.mixedEmbedding

namespace Submodule

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

/-- An `𝓞 K`-submodule of `Kⁱ`, read in `(K ⊗ ℝ)ⁱ` through the mixed embedding. -/
noncomputable def mixedImage (Λ : Submodule (𝓞 K) (ι → K)) : Submodule ℤ (ι → mixedSpace K) :=
  (Λ.restrictScalars ℤ).map ((mixedEmbedding K).compLeft ι).toAddMonoidHom.toIntLinearMap

omit [NumberField K] [Fintype ι] in
/-- Membership in the image, read in `Kⁱ`. -/
theorem mem_mixedImage {Λ : Submodule (𝓞 K) (ι → K)} {z : ι → mixedSpace K} :
    z ∈ Λ.mixedImage ↔ ∃ x ∈ Λ, (fun j ↦ mixedEmbedding K (x j)) = z := by
  simp [mixedImage]
  rfl

/-- **A pseudo-basis with integral coefficient ideals**: a finitely generated `𝓞 K`-module
spanning `Kⁱ` is `⊕ J i • y i` for a `K`-basis `y` and nonzero ideals `J i` of `𝓞 K`. -/
theorem exists_integral_pseudoBasis (Λ : Submodule (𝓞 K) (ι → K)) (hΛ : Λ.FG)
    (hspan : Submodule.span K (Λ : Set (ι → K)) = ⊤) :
    ∃ (y : ι → ι → K) (J : ι → Ideal (𝓞 K)), LinearIndependent K y ∧ (∀ i, J i ≠ ⊥) ∧
      ∀ x, x ∈ Λ ↔ ∃ c : ι → 𝓞 K, (∀ i, c i ∈ J i) ∧ x = ∑ i, (c i : K) • y i := by
  have hk : finrank K (Submodule.span K (Λ : Set (ι → K))) = Fintype.card ι := by
    rw [hspan, finrank_top, Module.finrank_fintype_fun_eq_card]
  obtain ⟨y', 𝔞, hy', h𝔞, hchar⟩ := Submodule.exists_pseudoBasis _ Λ hΛ hk
  set e := Fintype.equivFin ι
  choose a aI ha h𝔞eq using fun i ↦ FractionalIdeal.exists_eq_spanSingleton_mul (𝔞 (e i))
  have haK : ∀ i, (algebraMap (𝓞 K) K (a i)) ≠ 0 := fun i ↦ by
    simpa using ha i
  have hmem : ∀ i (t : K), t ∈ 𝔞 (e i) ↔ ∃ c ∈ aI i, t = (algebraMap (𝓞 K) K (a i))⁻¹ * c := by
    intro i t
    rw [h𝔞eq i, FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨c, hc, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
      exact ⟨c, hc, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨_, (FractionalIdeal.mem_coeIdeal _).2 ⟨c, hc, rfl⟩, rfl⟩
  refine ⟨fun i ↦ (algebraMap (𝓞 K) K (a i))⁻¹ • y' (e i), aI, ?_, fun i ↦ ?_, fun x ↦ ?_⟩
  · have := (hy'.comp e (Equiv.injective e)).units_smul
      (fun i ↦ Units.mk0 ((algebraMap (𝓞 K) K (a i))⁻¹) (inv_ne_zero (haK i)))
    exact this
  · intro hbot
    apply h𝔞 (e i)
    rw [h𝔞eq i, hbot]
    simp
  · rw [hchar]
    constructor
    · rintro ⟨c, hc, rfl⟩
      choose c' hc' hcc' using fun i ↦ (hmem i (c (e i))).1 (hc (e i))
      refine ⟨c', hc', ?_⟩
      rw [← Equiv.sum_comp e (fun k ↦ c k • y' k)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcc' i, smul_smul, mul_comm]
    · rintro ⟨c', hc', rfl⟩
      refine ⟨fun k ↦ (algebraMap (𝓞 K) K (a (e.symm k)))⁻¹ * c' (e.symm k), fun k ↦ ?_, ?_⟩
      · have := (hmem (e.symm k) _).2 ⟨c' (e.symm k), hc' _, rfl⟩
        simpa using this
      · rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Equiv.symm_apply_apply, smul_smul]
        congr 1
        ring

open MeasureTheory in
open scoped Classical in
/-- **The covolume of a lattice given by an integral pseudo-basis** `Λ = ⊕ J i • y i`: it has a
`ℤ`-basis, and its covolume is `|N (det y)| ∏ N (J i)` times that of `(𝓞 K)ⁱ`. -/
theorem exists_basis_mixedImage_of_pseudoBasis [DecidableEq ι] (Λ : Submodule (𝓞 K) (ι → K))
    (y : ι → ι → K) (J : ι → Ideal (𝓞 K)) (hy : LinearIndependent K y) (hJ : ∀ i, J i ≠ ⊥)
    (hchar : ∀ x, x ∈ Λ ↔ ∃ c : ι → 𝓞 K, (∀ i, c i ∈ J i) ∧ x = ∑ i, (c i : K) • y i) :
    ∃ b : Basis ((_ : ι) × Fin (finrank ℚ K)) ℝ (ι → mixedSpace K),
      Λ.mixedImage = Submodule.span ℤ (Set.range b) ∧
      ZLattice.covolume (Submodule.span ℤ (Set.range b)) =
        |Algebra.norm ℚ (Matrix.of y).det| * (∏ i, (Ideal.absNorm (J i) : ℝ)) *
          ZLattice.covolume (mixedEmbedding.integerLattice K) ^ Fintype.card ι := by
  have hJ0 : ∀ i, (J i : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := fun i ↦ by
    simpa [FractionalIdeal.coeIdeal_ne_zero] using hJ i
  choose a bI hbI hspan_a hvol using fun i ↦
    mixedEmbedding.exists_idealLatticeBasis (Units.mk0 (J i : FractionalIdeal (𝓞 K)⁰ K) (hJ0 i))
  have ha : ∀ i k, ∃ c : 𝓞 K, c ∈ J i ∧ (c : K) = a i k := fun i k ↦ by
    have := (hspan_a i (a i k)).1 (Submodule.subset_span ⟨k, rfl⟩)
    simpa [FractionalIdeal.mem_coeIdeal] using this
  choose ca hcaJ hca using ha
  -- the product basis and the change of variables
  set b' : Basis ((_ : ι) × Fin (finrank ℚ K)) ℝ (ι → mixedSpace K) := Pi.basis bI with hb'
  set A : Matrix ι ι (mixedSpace K) := (Matrix.of y)ᵀ.map (mixedEmbedding K) with hA
  set T : (ι → mixedSpace K) →ₗ[ℝ] (ι → mixedSpace K) :=
    (Matrix.toLin' A).restrictScalars ℝ with hT
  have hdetA : A.det = mixedEmbedding K (Matrix.of y).det := by
    rw [hA, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.transpose_map, Matrix.det_transpose]
  have hdetT : LinearMap.det T = Algebra.norm ℝ (mixedEmbedding K (Matrix.of y).det) := by
    rw [hT, LinearMap.det_restrictScalars, LinearMap.det_toLin', hdetA]
  have hdetY : (Matrix.of y).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 hy)).ne_zero
  have habs : |LinearMap.det T| = |Algebra.norm ℚ (Matrix.of y).det| := by
    rw [hdetT, mixedEmbedding.abs_algebraNorm_mixedEmbedding]
  have hdet0 : LinearMap.det T ≠ 0 := by
    intro h
    have h' : ((|Algebra.norm ℚ (Matrix.of y).det| : ℚ) : ℝ) = 0 := by
      rw [← habs, h, abs_zero]
    rw [Rat.cast_eq_zero, abs_eq_zero, Algebra.norm_eq_zero_iff] at h'
    exact hdetY h'
  set Te := T.equivOfDetNeZero hdet0 with hTe
  set b := b'.map Te with hb
  have hbq : ∀ i k, b ⟨i, k⟩ = fun j ↦ mixedEmbedding K (a i k * y i j) := by
    intro i k
    funext j
    rw [hb, Basis.map_apply, hb', Pi.basis_apply, hTe]
    change (Matrix.toLin' A) (Pi.single i (bI i k)) j = _
    rw [Matrix.toLin'_apply, Matrix.mulVec_single, hbI, hA]
    simp [mul_comm]
  -- the module is the `ℤ`-span of the products
  have hZ : Λ.restrictScalars ℤ = Submodule.span ℤ
      (Set.range fun q : (_ : ι) × Fin (finrank ℚ K) ↦ a q.1 q.2 • y q.1) := by
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨c, hc, rfl⟩ := (hchar x).1 hx
      have hcj : ∀ i, ∃ n : Fin (finrank ℚ K) → ℤ, ∑ k, n k • a i k = (c i : K) := fun i ↦
        (Submodule.mem_span_range_iff_exists_fun ℤ).1 ((hspan_a i (c i)).2
          ((FractionalIdeal.mem_coeIdeal _).2 ⟨c i, hc i, rfl⟩))
      choose n hn using hcj
      refine (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨fun q ↦ n q.1 q.2, ?_⟩
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hn i, Finset.sum_smul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_assoc]
    · rintro _ ⟨q, rfl⟩
      refine (hchar _).2 ⟨Pi.single q.1 (ca q.1 q.2), fun i ↦ ?_, ?_⟩
      · rcases eq_or_ne i q.1 with rfl | hne
        · simpa using hcaJ _ _
        · simp [Pi.single_eq_of_ne hne]
      · rw [Finset.sum_eq_single q.1]
        · simp [hca]
        · intro i _ hne; simp [Pi.single_eq_of_ne hne]
        · simp
  have hL : Λ.mixedImage = Submodule.span ℤ (Set.range b) := by
    rw [mixedImage, hZ, Submodule.map_span, ← Set.range_comp]
    congr 1
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q, by rw [hbq]; rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q, by rw [hbq]; rfl⟩
  refine ⟨b, hL, ?_⟩
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain b volume)]
  have hfd : ZSpan.fundamentalDomain b = T '' ZSpan.fundamentalDomain b' := by
    rw [hb, ← ZSpan.map_fundamentalDomain]
    rfl
  have hO : volume (ZSpan.fundamentalDomain (latticeBasis K))
      = ENNReal.ofReal (ZLattice.covolume (mixedEmbedding.integerLattice K)) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
      (fundamentalDomain_integerLattice K), measureReal_def, ENNReal.ofReal_toReal]
    exact (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  rw [measureReal_def, hfd, Measure.addHaar_image_linearMap, hb', fundamentalDomain_pi_basis,
    volume_pi_pi]
  simp_rw [hvol, hO]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_prod, habs]
  simp_rw [ENNReal.toReal_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_assoc]
  congr 2
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Units.val_mk0, FractionalIdeal.coeIdeal_absNorm, ENNReal.toReal_ofReal (by positivity)]
    push_cast
    rfl
  · rw [ENNReal.toReal_ofReal (ZLattice.covolume_pos _ volume).le]

omit [Fintype ι] in
/-- The image of a finitely generated `𝓞 K`-module spanning `Kⁱ` is discrete. -/
theorem discreteTopology_mixedImage [Finite ι] (Λ : Submodule (𝓞 K) (ι → K)) (hΛ : Λ.FG)
    (hspan : Submodule.span K (Λ : Set (ι → K)) = ⊤) : DiscreteTopology Λ.mixedImage := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨y, J, hy, hJ, hchar⟩ := Λ.exists_integral_pseudoBasis hΛ hspan
  obtain ⟨b, hL, -⟩ := Λ.exists_basis_mixedImage_of_pseudoBasis y J hy hJ hchar
  rw [hL]
  infer_instance

open scoped Classical in
/-- The image of a finitely generated `𝓞 K`-module spanning `Kⁱ` is a lattice. -/
theorem isZLattice_mixedImage (Λ : Submodule (𝓞 K) (ι → K)) (hΛ : Λ.FG)
    (hspan : Submodule.span K (Λ : Set (ι → K)) = ⊤) [DiscreteTopology Λ.mixedImage] :
    IsZLattice ℝ Λ.mixedImage := by
  classical
  obtain ⟨y, J, hy, hJ, hchar⟩ := Λ.exists_integral_pseudoBasis hΛ hspan
  obtain ⟨b, hL, -⟩ := Λ.exists_basis_mixedImage_of_pseudoBasis y J hy hJ hchar
  constructor
  rw [hL]
  exact ZSpan.span_top b

/-- The determinant bound, and its attainment, for a lattice with an integral pseudo-basis. -/
private theorem det_le_and_exists [DecidableEq ι] (Λ : Submodule (𝓞 K) (ι → K)) (y : ι → ι → K)
    (J : ι → Ideal (𝓞 K))
    (hchar : ∀ x, x ∈ Λ ↔ ∃ c : ι → 𝓞 K, (∀ i, c i ∈ J i) ∧ x = ∑ i, (c i : K) • y i)
    {m : ι → ℕ} (g : ∀ i, Fin (m i) → 𝓞 K) (hg : ∀ i, Ideal.span (Set.range (g i)) = J i)
    (hgne : ∀ i, Nonempty (Fin (m i))) (v : FinitePlace K) :
    (∀ x : ι → ι → K, (∀ k, x k ∈ Λ) →
      v (Matrix.of x).det ≤ v (Matrix.of y).det * ∏ i, ⨆ k, v (g i k : K)) ∧
    ∃ x : ι → ι → K, (∀ k, x k ∈ Λ) ∧
      v (Matrix.of x).det = v (Matrix.of y).det * ∏ i, ⨆ k, v (g i k : K) := by
  classical
  have hbdd : ∀ i, BddAbove (Set.range fun k ↦ v (g i k : K)) := fun i ↦
    (Set.finite_range _).bddAbove
  have hM0 : ∀ i, 0 ≤ ⨆ k, v (g i k : K) := fun i ↦ Real.iSup_nonneg fun k ↦ apply_nonneg _ _
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · choose c hc hcx using fun k ↦ (hchar (x k)).1 (hx k)
    have hmat : Matrix.of x = Matrix.of (fun k i ↦ (c k i : K)) * Matrix.of y := by
      ext k j
      rw [Matrix.mul_apply, Matrix.of_apply, hcx k, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
    rw [hmat, Matrix.det_mul, map_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (apply_nonneg _ _)
    rw [Matrix.det_apply]
    refine FinitePlace.apply_sum_le_of_forall_le v (Finset.prod_nonneg fun i _ ↦ hM0 i) fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul, map_mul]
    have hs : v ((σ.sign : ℤ) : K) = 1 := by
      rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
    rw [hs, one_mul, map_prod]
    refine Finset.prod_le_prod₀ (fun i _ ↦ apply_nonneg _ _) fun i _ ↦ ?_
    rw [Matrix.of_apply]
    exact FinitePlace.apply_le_iSup_of_mem_span v (g i) (by rw [hg i]; exact hc (σ i) i)
  · have hk : ∀ i, ∃ k, v (g i k : K) = ⨆ k, v (g i k : K) := fun i ↦
      exists_eq_ciSup_of_finite
    choose k hk using hk
    refine ⟨fun i ↦ (g i (k i) : K) • y i, fun i ↦ (hchar _).2 ⟨Pi.single i (g i (k i)),
      fun j ↦ ?_, ?_⟩, ?_⟩
    · rcases eq_or_ne j i with rfl | hne
      · rw [Pi.single_eq_same, ← hg j]
        exact Ideal.subset_span ⟨k j, rfl⟩
      · rw [Pi.single_eq_of_ne hne]
        exact (J j).zero_mem
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hne; simp [Pi.single_eq_of_ne hne]
      · simp
    · have hmat : Matrix.of (fun i ↦ (g i (k i) : K) • y i)
          = Matrix.diagonal (fun i ↦ (g i (k i) : K)) * Matrix.of y := by
        ext i j
        simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.diagonal_mul]
      rw [hmat, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_prod, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun i _ ↦ hk i

open scoped Classical in
/-- **The covolume of an `𝓞 K`-lattice, read at the finite places.** If `B v` is the largest value
of the finite place `v` on the determinants of `ι`-tuples of vectors of `Λ`, then the covolume of
`Λ` is `(∏ᶠ v, B v)⁻¹` times the covolume of `(𝓞 K)ⁱ`. The factor is the generalized index of `Λ`
in `(𝓞 K)ⁱ`, computed place by place. -/
theorem covolume_mixedImage [DecidableEq ι] (Λ : Submodule (𝓞 K) (ι → K)) (hΛ : Λ.FG)
    (hspan : Submodule.span K (Λ : Set (ι → K)) = ⊤) {B : FinitePlace K → ℝ}
    (hle : ∀ (v : FinitePlace K) (x : ι → ι → K), (∀ k, x k ∈ Λ) → v (Matrix.of x).det ≤ B v)
    (hex : ∀ v : FinitePlace K, ∃ x : ι → ι → K, (∀ k, x k ∈ Λ) ∧ v (Matrix.of x).det = B v) :
    ZLattice.covolume Λ.mixedImage =
      (∏ᶠ v, B v)⁻¹ * ZLattice.covolume (mixedEmbedding.integerLattice K) ^ Fintype.card ι := by
  obtain ⟨y, J, hy, hJ, hchar⟩ := Λ.exists_integral_pseudoBasis hΛ hspan
  obtain ⟨b, hL, hcov⟩ := Λ.exists_basis_mixedImage_of_pseudoBasis y J hy hJ hchar
  have hgen : ∀ i, ∃ (m : ℕ) (g : Fin m → 𝓞 K), Ideal.span (Set.range g) = J i := fun i ↦
    Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (J i))
  choose m g hg using hgen
  have hgne : ∀ i, g i ≠ 0 := by
    intro i h
    apply hJ i
    rw [← hg i, h]
    simp
  have hgne' : ∀ i, Nonempty (Fin (m i)) := fun i ↦ by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hgne i (funext fun k ↦ (IsEmpty.false k).elim)
  have hdetY : (Matrix.of y).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 hy)).ne_zero
  have hB : ∀ v : FinitePlace K, B v = v (Matrix.of y).det * ∏ i, ⨆ k, v (g i k : K) := by
    intro v
    obtain ⟨hdle, x', hx', hx'v⟩ := det_le_and_exists Λ y J hchar g hg hgne' v
    refine le_antisymm ?_ ?_
    · obtain ⟨x, hx, hxv⟩ := hex v
      rw [← hxv]
      exact hdle x hx
    · rw [← hx'v]
      exact hle v x' hx'
  have hsupp : ∀ i, Function.HasFiniteMulSupport fun v : FinitePlace K ↦ ⨆ k, v (g i k : K) := by
    intro i
    have hne : (fun k ↦ (g i k : K)) ≠ 0 := by
      intro h
      apply hgne i
      funext k
      have := congrFun h k
      simpa using this
    exact FinitePlace.hasFiniteMulSupport_iSup hne
  rw [hL, hcov, finprod_congr hB, finprod_mul_distrib (FinitePlace.hasFiniteMulSupport hdetY)
    (Function.HasFiniteMulSupport.prod hsupp _), FinitePlace.prod_eq_inv_abs_norm hdetY,
    finprod_prod_comm _ _ fun i _ ↦ hsupp i]
  have hN : ∀ i, ∏ᶠ v : FinitePlace K, ⨆ k, v (g i k : K) = ((Ideal.absNorm (J i) : ℝ))⁻¹ := by
    intro i
    have hex' : ∃ k, g i k ≠ 0 := by
      by_contra h
      push Not at h
      exact hgne i (funext h)
    rw [FinitePlace.finprod_iSup_eq_inv_absNorm hex', hg i]
  simp_rw [hN]
  push_cast
  rw [Finset.prod_inv_distrib, ← mul_inv, inv_inv]

end Submodule

end
end Upstream86

-- Upstream file DiophantineApproximation/ApproximationDomain.lean
section Upstream87
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






-- Used only inside proofs.




/-!
# Approximation domains

For a number field `K`, a finite set `Sfin` of finite places, forms `L v i` on `Kⁱ` at every
infinite place and at every place of `Sfin`, exponents `c v i` and a level `Q`, the
**approximation domain** is the set of `x ∈ Kⁱ` with

```text
v (L v i x) ≤ Q ^ c v i     at every infinite place and every place of Sfin,
v (x j) ≤ 1                at every other finite place,
```

and its **weight** is `∑_{v | ∞} mult v ∑ i c v i + ∑_{v ∈ Sfin} ∑ i c v i`, the exponent of `Q`
in the product of all the local bounds. This is Bombieri–Gubler's 7.5.6 in the real formulation of
the geometry of numbers: the finite conditions cut out an `𝓞 K`-submodule `Λ` of `Kⁱ`, the infinite
ones a compact convex symmetric body `B` in `(K ⊗ ℝ)ⁱ` that is balanced over every completion, and
the domain is `Λ ∩ B`. The covolume of `Λ` is computed exactly:

```text
covol Λ = ∏_{v ∈ Sfin} v (det L v) ∏ i (a v i)⁻¹ · covol (𝓞 K) ^ #ι,
```

with `a v i` the largest value of `v` that is at most `Q ^ c v i`. The volume of `B`, and the
comparison of the two with `Q` to the weight, are in `ApproximationVolume.lean`.

## Main definitions

* `NumberField.approxDomain`: the approximation domain, a set of points of `Kⁱ`.
* `NumberField.approxWeight`: its weight.
* `NumberField.approxModule`: its finite part `Λ`, an `𝓞 K`-submodule of `Kⁱ`.
* `NumberField.approxBody`: its infinite part `B`, a set in `ι → mixedSpace K`.
* `NumberField.approxLattice`: `Λ` read in `ι → mixedSpace K`.

## Main results

* `NumberField.approxDomain_eq`: the domain is `Λ ∩ B`.
* `NumberField.convex_approxBody`, `NumberField.neg_mem_approxBody`,
  `NumberField.isClosed_approxBody`, `NumberField.isBounded_approxBody` and
  `NumberField.approxBody_mem_nhds_zero`: `B` is a compact convex symmetric body.
* `NumberField.mul_mem_approxBody`: `B` is balanced over every completion.
* `NumberField.fg_approxModule`, `NumberField.span_approxModule`,
  `NumberField.discreteTopology_approxLattice` and `NumberField.isZLattice_approxLattice`: `Λ` is a
  lattice.
* `NumberField.covolume_approxLattice`: the covolume displayed above.

## Implementation notes

⚠ **The finite-place covolume is exact in the value group, and only approximate in `Q ^ c v i`.**
Bombieri–Gubler's Lemma 7.5.7(b) states the volume of the `v`-adic factor as `|Δ_v|⁻¹ Q ^ (d ∑ c)`
in their normalization; that is an equality only when every `Q ^ c v i` is a value of `v`. In
general the condition `v (L v i x) ≤ Q ^ c v i` is the condition `v (L v i x) ≤ a v i` with
`a v i` the largest value at most `Q ^ c v i`, and the covolume is exact in `a v i`. Since
`Q ^ c v i / N 𝔭 < a v i ≤ Q ^ c v i`, the error in `Q ^ c v i` is a factor at most
`∏_{v ∈ Sfin} N 𝔭_v ^ #ι`, which is a constant; the acceptance test at the `2`-adic place of `ℚ`
shows the equality failing.

⚠ **The index is computed from maximal determinants, never from a quotient.** At a place of
`Sfin` the determinants of `#ι` vectors of `Λ` are at most `v (det L v)⁻¹ ∏ a v i` by the
ultrametric Leibniz bound applied to `L v · x`, and the bound is attained by `M⁻¹ (π k e_k)`, `M`
the matrix of `L v` and `v (π k) = a v k`, moved into `Λ` by one algebraic integer that is a unit
at `v` and small at the other places where it matters. Off `Sfin` the maximum is `1`, attained by
a multiple of the standard basis. `Submodule.covolume_mixedImage` does the rest.

⚠ **Every infinite place carries a condition.** A domain with no condition at some infinite
place is unbounded there, and `NumberField.isBounded_approxBody` needs the forms independent at
every infinite place; Layer 6.2 adds the missing infinite places before it starts.

⚠ **The module is stated with `|Q|`.** `Q ^ c` is Mathlib's real power, which can be negative for
`Q < 0`; with `|Q|` the finite part is an `𝓞 K`-submodule for every real `Q`, and it agrees with
the domain's conditions for `Q ≥ 0`, which is where `NumberField.approxDomain_eq` is stated.

⚠ **No `DecidableEq ι` appears in any statement.** The coefficients of a form are its values at
`Pi.basisFun K ι j` rather than at `Pi.single j 1`, which is the same vector without the
decidability instance.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
7.5.6 and Lemma 7.5.7.

This is Layer 4.1 of the `DiophantineApproximation` roadmap.
-/

section

open Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix Filter
  Topology
open scoped Pointwise

namespace LinearMap

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-- The matrix of a family of forms has the values of the forms at the standard basis for its
rows. -/
theorem toMatrix'_pi_apply [DecidableEq ι] (l : ι → Dual K (ι → K)) (i j : ι) :
    LinearMap.toMatrix' (LinearMap.pi l) i j = l i (Pi.single j 1) := by
  simp [LinearMap.toMatrix'_apply]

omit [Fintype ι] in
/-- A linearly independent family of `#ι` forms on `Kⁱ` has nonzero determinant. -/
theorem det_pi_ne_zero [Finite ι] {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l) :
    LinearMap.det (LinearMap.pi l) ≠ 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  set ψ : Dual K (ι → K) →ₗ[K] (ι → K) :=
    LinearMap.pi fun j ↦ Module.Dual.eval K (ι → K) (Pi.single j 1) with hψ
  have hψinj : LinearMap.ker ψ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro ℓ hℓ
    refine LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring ?_
    have := congrFun hℓ j
    simpa [hψ] using this
  have hrows : LinearIndependent K fun i ↦ (LinearMap.toMatrix' (LinearMap.pi l)) i := by
    have : (fun i ↦ (LinearMap.toMatrix' (LinearMap.pi l)) i) = ψ ∘ l := by
      funext i; funext j; simp [hψ]
    rw [this]
    exact hl.map' ψ hψinj
  rw [← LinearMap.det_toMatrix']
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 hrows)
    |>.ne_zero

end LinearMap

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}


/-- **The approximation domain of level `Q`** (Bombieri–Gubler 7.5.6): a set of points of `Kⁱ`,
with a condition at every infinite place, at every place of `Sfin`, and integrality elsewhere. -/
def approxDomain (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) : Set (ι → K) :=
  {x | (∀ (v : InfinitePlace K) (i : ι), v (L v.1 i x) ≤ Q ^ c v.1 i) ∧
    (∀ v ∈ Sfin, ∀ i : ι, v (L v.1 i x) ≤ Q ^ c v.1 i) ∧
    ∀ v : FinitePlace K, v ∉ Sfin → ∀ j : ι, v (x j) ≤ 1}

/-- **The finite part of an approximation domain**: the conditions at the places of `Sfin` and
integrality at the other finite places, an `𝓞 K`-submodule of `Kⁱ`. It is stated with `|Q|` so
that it is a submodule for every real `Q`; for `Q ≥ 0`, the only levels that occur, the two
agree. -/
def approxModule (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) : Submodule (𝓞 K) (ι → K) where
  carrier := {x | (∀ v ∈ Sfin, ∀ i : ι, v (L v.1 i x) ≤ |Q| ^ c v.1 i) ∧
    ∀ v : FinitePlace K, v ∉ Sfin → ∀ j : ι, v (x j) ≤ 1}
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨fun v hv i ↦ ?_, fun v hv j ↦ ?_⟩
    · rw [map_add]
      exact (v.add_le _ _).trans (max_le (hx v hv i) (hy v hv i))
    · exact (v.add_le _ _).trans (max_le (hx' v hv j) (hy' v hv j))
  zero_mem' := by
    refine ⟨fun v _ i ↦ ?_, fun v _ j ↦ ?_⟩
    · rw [map_zero, map_zero]; exact Real.rpow_nonneg (abs_nonneg Q) _
    · simp
  smul_mem' := by
    rintro a x ⟨hx, hx'⟩
    have ha : ∀ v : FinitePlace K, v (a : K) ≤ 1 := fun v ↦ FinitePlace.apply_le_one v a
    refine ⟨fun v hv i ↦ ?_, fun v hv j ↦ ?_⟩
    · rw [LinearMap.map_smul_of_tower, Algebra.smul_def, map_mul]
      exact (mul_le_of_le_one_left (apply_nonneg _ _) (ha v)).trans (hx v hv i)
    · rw [Pi.smul_apply, Algebra.smul_def, map_mul]
      exact (mul_le_of_le_one_left (apply_nonneg _ _) (ha v)).trans (hx' v hv j)

variable [Fintype ι]

/-- **The infinite part of an approximation domain**: the body in `(K ⊗ ℝ)ⁱ = ι → mixedSpace K`
cut out by the forms at the infinite places. The form `L w i` acts on the mixed space through its
coefficients, its values at the standard basis, and `normAtPlace w` reads only the coordinate at
`w`; so the body is a product over the infinite places. -/
def approxBody (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (c : AbsoluteValue K ℝ → ι → ℝ)
    (Q : ℝ) : Set (ι → mixedSpace K) :=
  {z | ∀ (w : InfinitePlace K) (i : ι),
    normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j) ≤ Q ^ c w.1 i}

/-- **The lattice of an approximation domain**: its finite part, read in `(K ⊗ ℝ)ⁱ`. -/
noncomputable def approxLattice (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) :
    Submodule ℤ (ι → mixedSpace K) :=
  (approxModule Sfin L c Q).mixedImage

/-- The weight of a system of exponents: the exponent of `Q` in the product of all the local
bounds, in Mathlib's normalization. -/
noncomputable def approxWeight (Sfin : Finset (FinitePlace K)) (c : AbsoluteValue K ℝ → ι → ℝ) :
    ℝ :=
  ∑ v : InfinitePlace K, v.mult * ∑ i, c v.1 i + ∑ v ∈ Sfin, ∑ i, c v.1 i

/-- **An approximation domain is the set of points of a lattice in a body**: `x` lies in it
exactly when it lies in the finite part and its mixed embedding lies in the infinite part. -/
theorem approxDomain_eq (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 ≤ Q) :
    approxDomain Sfin L c Q =
      {x | x ∈ approxModule Sfin L c Q ∧ (fun j ↦ mixedEmbedding K (x j)) ∈ approxBody L c Q} := by
  have hform : ∀ (w : InfinitePlace K) (i : ι) (x : ι → K),
      normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * mixedEmbedding K (x j))
        = w (L w.1 i x) := by
    intro w i x
    rw [← normAtPlace_apply w]
    congr 1
    simp_rw [← map_mul, ← map_sum]
    congr 1
    conv_rhs => rw [← (Pi.basisFun K ι).sum_repr x]
    simp [map_sum, mul_comm]
  ext x
  simp only [approxDomain, Set.mem_ofPred_eq, approxBody, approxModule, Submodule.mem_mk,
    AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, hform, abs_of_nonneg hQ]
  tauto


omit [NumberField K] in
private theorem sum_mixedEmbedding_mul_eq [DecidableEq ι] (l : Dual K (ι → K))
    (z : ι → mixedSpace K) (i : ι)
    (L' : ι → Dual K (ι → K)) (hl : L' i = l) :
    ∑ j, mixedEmbedding K (l (Pi.basisFun K ι j)) * z j
      = (((LinearMap.toMatrix' (LinearMap.pi L')).map (mixedEmbedding K)) *ᵥ z) i := by
  simp [Matrix.mulVec, dotProduct, hl, Pi.basisFun_apply]

omit [NumberField K] in
/-- The body of an approximation domain is convex. -/
theorem convex_approxBody (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) : Convex ℝ (approxBody L c Q) := by
  intro x hx y hy a b ha hb hab w i
  have hxy : ∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * (a • x + b • y) j
      = a • ∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * x j
        + b • ∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * y j := by
    simp only [Pi.add_apply, Pi.smul_apply, mul_add, mul_smul_comm, Finset.smul_sum,
      Finset.sum_add_distrib]
  rw [hxy]
  refine (normAtPlace_add_le _ _ _).trans ?_
  rw [normAtPlace_smul, normAtPlace_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h1 : normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * x j) ≤
      Q ^ c w.1 i :=
    hx w i
  have h2 : normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * y j) ≤
      Q ^ c w.1 i :=
    hy w i
  have := mul_le_mul_of_nonneg_left h1 ha
  have := mul_le_mul_of_nonneg_left h2 hb
  have : a * Q ^ c w.1 i + b * Q ^ c w.1 i = Q ^ c w.1 i := by rw [← add_mul, hab, one_mul]
  linarith

omit [NumberField K] in
/-- The body of an approximation domain is symmetric. -/
theorem neg_mem_approxBody {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {c : AbsoluteValue K ℝ → ι → ℝ} {Q : ℝ} {z : ι → mixedSpace K} (hz : z ∈ approxBody L c Q) :
    -z ∈ approxBody L c Q := by
  intro w i
  simpa [Finset.sum_neg_distrib, normAtPlace_neg] using hz w i

omit [NumberField K] in
/-- The body of an approximation domain is closed. -/
theorem isClosed_approxBody (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) : IsClosed (approxBody L c Q) := by
  have : approxBody L c Q = ⋂ (w : InfinitePlace K) (i : ι),
      {z | normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j) ≤
        Q ^ c w.1 i} := by
    ext z; simp [approxBody]
  rw [this]
  refine isClosed_iInter fun w ↦ isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
  exact (continuous_normAtPlace w).comp (continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (continuous_apply j))

/-- The body of an approximation domain of positive level is a neighbourhood of `0`. -/
theorem approxBody_mem_nhds_zero (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ} (hQ : 0 < Q) : approxBody L c Q ∈ nhds 0 := by
  have h : ∀ (w : InfinitePlace K) (i : ι), ∀ᶠ z in nhds (0 : ι → mixedSpace K),
      normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j) < Q ^ c w.1 i := by
    intro w i
    have hcont : Continuous fun z : ι → mixedSpace K ↦
        normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j) :=
      (continuous_normAtPlace w).comp (continuous_finsetSum _ fun j _ ↦
        continuous_const.mul (continuous_apply j))
    refine hcont.continuousAt.eventually (gt_mem_nhds ?_)
    simpa using Real.rpow_pos_of_pos hQ _
  filter_upwards [Filter.eventually_all.2 fun w ↦ Filter.eventually_all.2 (h w)] with z hz
  exact fun w i ↦ (hz w i).le

omit [NumberField K] in
/-- **The body is balanced over every completion at once**: multiplying by an element of the
mixed space whose local norms are at most `1` keeps it. This is what makes `ω • x` lie in the
body for an algebraic integer `ω` of small conjugates. -/
theorem mul_mem_approxBody {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {c : AbsoluteValue K ℝ → ι → ℝ} {Q : ℝ} {z : ι → mixedSpace K} (hz : z ∈ approxBody L c Q)
    {a : mixedSpace K} (ha : ∀ w, normAtPlace w a ≤ 1) :
    (fun j ↦ a * z j) ∈ approxBody L c Q := by
  intro w i
  have : ∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * (a * z j)
      = a * ∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [this, map_mul]
  exact (mul_le_of_le_one_left (normAtPlace_nonneg _ _) (ha w)).trans (hz w i)

omit [NumberField K] in
/-- Membership in a dilate of the body. -/
theorem mem_smul_approxBody_iff {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {c : AbsoluteValue K ℝ → ι → ℝ} {Q t : ℝ} (ht : 0 < t) {z : ι → mixedSpace K} :
    z ∈ t • approxBody L c Q ↔ ∀ (w : InfinitePlace K) (i : ι),
      normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j) ≤
        t * Q ^ c w.1 i := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  refine forall_congr' fun w ↦ forall_congr' fun i ↦ ?_
  have : ∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * (t⁻¹ • z) j
      = t⁻¹ • ∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j := by
    simp only [Pi.smul_apply, mul_smul_comm, Finset.smul_sum]
  rw [this, normAtPlace_smul, abs_of_pos (inv_pos.2 ht), inv_mul_le_iff₀ ht]

omit [NumberField K] in
/-- **The form of the body evaluated on the mixed embedding of a point of `Kⁱ`**: the condition
of the body at an infinite place is a condition on the value of the form there. -/
theorem normAtPlace_sum_mixedEmbedding (l : Dual K (ι → K)) (w : InfinitePlace K) (x : ι → K) :
    normAtPlace w (∑ j, mixedEmbedding K (l (Pi.basisFun K ι j)) * mixedEmbedding K (x j)) =
      w (l x) := by
  rw [← normAtPlace_apply w]
  congr 1
  simp_rw [← map_mul, ← map_sum]
  congr 1
  conv_rhs => rw [← (Pi.basisFun K ι).sum_repr x]
  simp [map_sum, mul_comm]

open scoped Classical in
/-- **The body of an approximation domain is bounded**, when the forms are independent at every
infinite place: a domain with no condition at some infinite place would be unbounded there. -/
theorem isBounded_approxBody {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hL : ∀ w : InfinitePlace K, LinearIndependent K (L w.1)) (c : AbsoluteValue K ℝ → ι → ℝ)
    (Q : ℝ) : Bornology.IsBounded (approxBody L c Q) := by
  set M : InfinitePlace K → Matrix ι ι K :=
    fun w ↦ LinearMap.toMatrix' (LinearMap.pi (L w.1)) with hM
  have hdet : ∀ w, (M w).det ≠ 0 := fun w ↦ by
    rw [hM, LinearMap.det_toMatrix']; exact LinearMap.det_pi_ne_zero (hL w)
  set R : ℝ := ∑ w : InfinitePlace K, ∑ j : ι, ∑ i : ι, w ((M w)⁻¹ j i) * |Q ^ c w.1 i| with hR
  have hloc : ∀ z ∈ approxBody L c Q, ∀ (w : InfinitePlace K) (j : ι),
      normAtPlace w (z j) ≤ ∑ i : ι, w ((M w)⁻¹ j i) * |Q ^ c w.1 i| := by
    intro z hz w j
    have hinv : (M w)⁻¹ * M w = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hdet w))
    have hz' : z = (((M w)⁻¹).map (mixedEmbedding K)) *ᵥ (((M w).map (mixedEmbedding K)) *ᵥ z) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hinv, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.one_mulVec]
    rw [hz']
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    refine (Finset.le_sum_of_subadditive (normAtPlace w) (map_zero _).le (normAtPlace_add_le w)
      _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [map_mul, normAtPlace_apply]
    refine mul_le_mul_of_nonneg_left ?_ (apply_nonneg _ _)
    have := hz w i
    rw [sum_mixedEmbedding_mul_eq _ z i (L w.1) rfl] at this
    exact this.trans (le_abs_self _)
  have hR0 : ∀ (w : InfinitePlace K) (j : ι), 0 ≤ ∑ i : ι, w ((M w)⁻¹ j i) * |Q ^ c w.1 i| :=
    fun w j ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (apply_nonneg _ _) (abs_nonneg _)
  have hle : ∀ (w : InfinitePlace K) (j : ι), ∑ i : ι, w ((M w)⁻¹ j i) * |Q ^ c w.1 i| ≤ R := by
    intro w j
    rw [hR]
    refine (Finset.single_le_sum (f := fun j ↦ ∑ i : ι, w ((M w)⁻¹ j i) * |Q ^ c w.1 i|)
      (fun j _ ↦ hR0 w j) (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun w : InfinitePlace K ↦
      ∑ j, ∑ i : ι, w ((M w)⁻¹ j i) * |Q ^ c w.1 i|)
      (fun w _ ↦ Finset.sum_nonneg fun j _ ↦ hR0 w j) (Finset.mem_univ w)
  have hRnn : 0 ≤ R := Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun j _ ↦ hR0 w j
  refine (Metric.isBounded_closedBall (x := (0 : ι → mixedSpace K)) (r := R)).subset
    fun z hz ↦ ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hRnn]
  intro j
  classical
  rw [norm_eq_sup'_normAtPlace]
  exact Finset.sup'_le _ _ fun w _ ↦ (hloc z hz w j).trans (hle w j)


omit [Fintype ι] in
/-- The finite part of an approximation domain is finitely generated: its coordinates have
bounded denominators at the places of `Sfin`. -/
theorem fg_approxModule [Finite ι] {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (hL : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) : (approxModule Sfin L c Q).FG := by
  have : Fintype ι := Fintype.ofFinite ι
  classical
  set M : FinitePlace K → Matrix ι ι K :=
    fun v ↦ LinearMap.toMatrix' (LinearMap.pi (L v.1)) with hM
  set R : FinitePlace K → ℝ := fun v ↦ ∑ j, ∑ i, v ((M v)⁻¹ j i) * |Q| ^ c v.1 i with hR
  have hR0 : ∀ v : FinitePlace K, ∀ j, 0 ≤ ∑ i, v ((M v)⁻¹ j i) * |Q| ^ c v.1 i := fun v j ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (apply_nonneg _ _) (Real.rpow_nonneg (abs_nonneg Q) _)
  have hbound : ∀ x ∈ approxModule Sfin L c Q, ∀ v ∈ Sfin, ∀ j, v (x j) ≤ R v := by
    intro x hx v hv j
    have hdet : (M v).det ≠ 0 := by
      rw [hM, LinearMap.det_toMatrix']; exact LinearMap.det_pi_ne_zero (hL v hv)
    have hinv : (M v)⁻¹ * M v = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)
    set y := M v *ᵥ x with hy
    have hx' : x = (M v)⁻¹ *ᵥ y := by rw [hy, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    have hyi : ∀ i, y i = L v.1 i x := fun i ↦ by
      rw [hy, hM, LinearMap.toMatrix'_mulVec]; rfl
    have hxj : x j = ∑ i, (M v)⁻¹ j i * y i := by
      conv_lhs => rw [hx']
      rfl
    rw [hxj]
    refine (AbsoluteValue.sum_le _ _ _).trans ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun j ↦ ∑ i, v ((M v)⁻¹ j i) * |Q| ^ c v.1 i)
      (fun j _ ↦ hR0 v j) (Finset.mem_univ j))
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [map_mul, hyi i]
    exact mul_le_mul_of_nonneg_left (hx.1 v hv i) (apply_nonneg _ _)
  have hRnn : ∀ v, 0 ≤ R v := fun v ↦ Finset.sum_nonneg fun j _ ↦ hR0 v j
  obtain ⟨d, hd0, hd⟩ := FinitePlace.exists_ne_zero_forall_apply_le Sfin
    (ε := fun v ↦ (1 + R v)⁻¹) fun v _ ↦ inv_pos.2 (by linarith [hRnn v])
  have hdK : (d : K) ≠ 0 := by exact_mod_cast hd0
  have hle : approxModule Sfin L c Q ≤
      Submodule.span (𝓞 K) (Set.range fun j ↦ (d : K)⁻¹ • Pi.basisFun K ι j) := by
    intro x hx
    have hint : ∀ j, ∃ z : 𝓞 K, (z : K) = d * x j := fun j ↦
      FinitePlace.exists_eq_of_forall_apply_le_one fun v ↦ by
        rw [map_mul]
        by_cases hv : v ∈ Sfin
        · calc v (d : K) * v (x j) ≤ (1 + R v)⁻¹ * R v :=
                mul_le_mul (hd v hv) (hbound x hx v hv j) (apply_nonneg _ _)
                  (inv_nonneg.2 (by linarith [hRnn v]))
            _ ≤ 1 := by
                rw [inv_mul_le_iff₀ (by linarith [hRnn v])]; linarith
        · exact (mul_le_mul (FinitePlace.apply_le_one v d) (hx.2 v hv j) (apply_nonneg _ _)
            zero_le_one).trans_eq (one_mul 1)
    choose z hz using hint
    have hsum : x = ∑ j, z j • ((d : K)⁻¹ • Pi.basisFun K ι j) := by
      funext k
      classical
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · rw [Pi.smul_apply, Pi.smul_apply, Pi.basisFun_apply, Pi.single_eq_same, smul_eq_mul,
          mul_one, Algebra.smul_def]
        change x k = (z k : K) * (d : K)⁻¹
        rw [hz k]
        field_simp
      · intro j _ hj
        rw [Pi.smul_apply, Pi.smul_apply, Pi.basisFun_apply, Pi.single_eq_of_ne (Ne.symm hj),
          smul_zero, smul_zero]
      · simp
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have : IsNoetherian (𝓞 K)
      (Submodule.span (𝓞 K) (Set.range fun j ↦ (d : K)⁻¹ • Pi.basisFun K ι j)) :=
    isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span (Set.finite_range _))
  exact Submodule.FG.of_le_of_isNoetherian hle

omit [Fintype ι] in
/-- The finite part of an approximation domain of nonzero level spans `Kⁱ`. -/
theorem span_approxModule [Finite ι] (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : Q ≠ 0) : Submodule.span K (approxModule Sfin L c Q : Set (ι → K)) = ⊤ := by
  have : Fintype ι := Fintype.ofFinite ι
  set S : FinitePlace K → ℝ :=
    fun v ↦ ∑ i, ∑ j, v (L v.1 i (Pi.basisFun K ι j)) / |Q| ^ c v.1 i with hS
  have hQc : ∀ (v : FinitePlace K) i, 0 < |Q| ^ c v.1 i := fun v i ↦
    Real.rpow_pos_of_pos (abs_pos.2 hQ) _
  have hS0 : ∀ v : FinitePlace K, ∀ i, 0 ≤ ∑ j, v (L v.1 i (Pi.basisFun K ι j)) / |Q| ^ c v.1 i :=
    fun v i ↦ Finset.sum_nonneg fun j _ ↦ div_nonneg (apply_nonneg _ _) (hQc v i).le
  have hSnn : ∀ v, 0 ≤ S v := fun v ↦ Finset.sum_nonneg fun i _ ↦ hS0 v i
  obtain ⟨d, hd0, hd⟩ := FinitePlace.exists_ne_zero_forall_apply_le Sfin
    (ε := fun v ↦ (1 + S v)⁻¹) fun v _ ↦ inv_pos.2 (by linarith [hSnn v])
  have hdK : (d : K) ≠ 0 := by exact_mod_cast hd0
  have hmem : ∀ j, (d : K) • Pi.basisFun K ι j ∈ approxModule Sfin L c Q := by
    intro j
    refine ⟨fun v hv i ↦ ?_, fun v hv k ↦ ?_⟩
    · rw [map_smul, smul_eq_mul, map_mul]
      have h1 : v (L v.1 i (Pi.basisFun K ι j)) / |Q| ^ c v.1 i ≤ S v :=
        (Finset.single_le_sum (f := fun j ↦ v (L v.1 i (Pi.basisFun K ι j)) / |Q| ^ c v.1 i)
          (fun j _ ↦ div_nonneg (apply_nonneg _ _) (hQc v i).le) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i ↦ ∑ j, v (L v.1 i (Pi.basisFun K ι j)) / |Q| ^ c v.1 i)
            (fun i _ ↦ hS0 v i) (Finset.mem_univ i))
      rw [div_le_iff₀ (hQc v i)] at h1
      calc v (d : K) * v (L v.1 i (Pi.basisFun K ι j))
          ≤ (1 + S v)⁻¹ * v (L v.1 i (Pi.basisFun K ι j)) :=
            mul_le_mul_of_nonneg_right (hd v hv) (apply_nonneg _ _)
        _ ≤ |Q| ^ c v.1 i := by
            rw [inv_mul_le_iff₀ (by linarith [hSnn v])]
            nlinarith [hQc v i]
    · rw [Pi.smul_apply, smul_eq_mul, map_mul]
      refine (mul_le_mul (FinitePlace.apply_le_one v d) ?_ (apply_nonneg _ _)
        zero_le_one).trans_eq (one_mul 1)
      classical
      rw [Pi.basisFun_apply, Pi.single_apply]
      split_ifs <;> simp
  rw [eq_top_iff, ← (Pi.basisFun K ι).span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have : Pi.basisFun K ι j = (d : K)⁻¹ • ((d : K) • Pi.basisFun K ι j) := by
    rw [inv_smul_smul₀ hdK]
  rw [SetLike.mem_coe, this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hmem j))

open scoped Classical in
/-- The local factor of the covolume at a finite place. -/
private noncomputable def approxDetBound (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ)
    (v : FinitePlace K) : ℝ :=
  if v ∈ Sfin then (v (LinearMap.det (LinearMap.pi (L v.1))))⁻¹ * ∏ i, v.floorValue (Q ^ c v.1 i)
  else 1

omit [NumberField K] in
private theorem toMatrix'_mul_transpose [DecidableEq ι] (l : ι → Dual K (ι → K))
    (x : ι → ι → K) :
    LinearMap.toMatrix' (LinearMap.pi l) * (Matrix.of x)ᵀ = Matrix.of fun i k ↦ l i (x k) := by
  ext i k
  have := congrFun (LinearMap.toMatrix'_mulVec (LinearMap.pi l) (x k)) i
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this

private theorem apply_det_le_approxDetBound [DecidableEq ι] {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (hL : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ} (hQ : 0 < Q) (v : FinitePlace K)
    (x : ι → ι → K) (hx : ∀ k, x k ∈ approxModule Sfin L c Q) :
    v (Matrix.of x).det ≤ approxDetBound Sfin L c Q v := by
  classical
  unfold approxDetBound
  split_ifs with hv
  · set M := LinearMap.toMatrix' (LinearMap.pi (L v.1)) with hM
    have hdetM : M.det = LinearMap.det (LinearMap.pi (L v.1)) := LinearMap.det_toMatrix' _
    have hne : M.det ≠ 0 := hdetM ▸ LinearMap.det_pi_ne_zero (hL v hv)
    have hbound : v (M * (Matrix.of x)ᵀ).det ≤ ∏ i, v.floorValue (Q ^ c v.1 i) := by
      rw [hM, toMatrix'_mul_transpose]
      refine FinitePlace.apply_det_le_prod v _ (fun i ↦ (v.floorValue_pos _).le) fun i k ↦ ?_
      rw [Matrix.of_apply]
      exact v.apply_le_floorValue (((hx k).1 v hv i).trans_eq (by rw [abs_of_pos hQ]))
    rw [Matrix.det_mul, Matrix.det_transpose, map_mul] at hbound
    have hpos : 0 < v M.det := (FinitePlace.pos_iff).2 hne
    rw [← hdetM, inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
    exact hbound
  · refine (FinitePlace.apply_det_le_prod v _ (fun _ ↦ zero_le_one) fun k j ↦ ?_).trans_eq (by simp)
    exact (hx k).2 v hv j


omit [Fintype ι] in
/-- The scaling step: a family of vectors with a controlled value of `v` on its forms at `v` can
be moved into the module by one algebraic integer that is a unit at `v`. -/
private theorem exists_smul_mem_approxModule [Finite ι] {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) (v : FinitePlace K) (u : ι → ι → K)
    (hv : v ∈ Sfin → ∀ i k, v (L v.1 i (u k)) ≤ Q ^ c v.1 i)
    (hv' : v ∉ Sfin → ∀ k j, v (u k j) ≤ 1) :
    ∃ s : 𝓞 K, v (s : K) = 1 ∧ ∀ k, (s : K) • u k ∈ approxModule Sfin L c Q := by
  have : Fintype ι := Fintype.ofFinite ι
  classical
  have hQc : ∀ (w : FinitePlace K) i, 0 < Q ^ c w.1 i := fun w i ↦ Real.rpow_pos_of_pos hQ _
  set S : FinitePlace K → ℝ := fun w ↦ ∑ i, ∑ k, w (L w.1 i (u k)) / Q ^ c w.1 i +
    ∑ k, ∑ j, w (u k j) with hS
  have hS0 : ∀ w, 0 ≤ S w := fun w ↦ add_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ div_nonneg (apply_nonneg _ _)
      (hQc w i).le)
    (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ apply_nonneg _ _)
  have hSL : ∀ w i k, w (L w.1 i (u k)) ≤ (1 + S w) * Q ^ c w.1 i := by
    intro w i k
    have h1 : w (L w.1 i (u k)) / Q ^ c w.1 i ≤ S w := by
      refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦
        Finset.sum_nonneg fun j _ ↦ apply_nonneg _ _))
      refine (Finset.single_le_sum (f := fun k ↦ w (L w.1 i (u k)) / Q ^ c w.1 i)
        (fun k _ ↦ div_nonneg (apply_nonneg _ _) (hQc w i).le) (Finset.mem_univ k)).trans ?_
      exact Finset.single_le_sum (f := fun i ↦ ∑ k, w (L w.1 i (u k)) / Q ^ c w.1 i)
        (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ div_nonneg (apply_nonneg _ _) (hQc w i).le)
        (Finset.mem_univ i)
    rw [div_le_iff₀ (hQc w i)] at h1
    nlinarith [hQc w i]
  have hSu : ∀ w k j, w (u k j) ≤ 1 + S w := by
    intro w k j
    have : w (u k j) ≤ ∑ k, ∑ j, w (u k j) :=
      (Finset.single_le_sum (f := fun j ↦ w (u k j)) (fun j _ ↦ apply_nonneg _ _)
        (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun k ↦ ∑ j, w (u k j))
          (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ apply_nonneg _ _) (Finset.mem_univ k))
    have : ∑ i, ∑ k, w (L w.1 i (u k)) / Q ^ c w.1 i ≥ 0 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ div_nonneg (apply_nonneg _ _)
        (hQc w i).le
    simp only [hS]
    linarith
  -- the places where some coordinate is not integral
  have hbad : {w : FinitePlace K | ∃ k j, u k j ≠ 0 ∧ w (u k j) ≠ 1}.Finite := by
    refine (Set.finite_iUnion (ι := {p : ι × ι // u p.1 p.2 ≠ 0})
      fun p ↦ FinitePlace.hasFiniteMulSupport p.2).subset ?_
    rintro w ⟨k, j, hkj, hw⟩
    exact Set.mem_iUnion.2 ⟨⟨(k, j), hkj⟩, hw⟩
  set T : Finset (FinitePlace K) := (Sfin ∪ hbad.toFinset).erase v with hT
  obtain ⟨s, hs1, hsT⟩ := FinitePlace.exists_apply_eq_one_forall_apply_le v T
    (Finset.notMem_erase v _) (ε := fun w ↦ (1 + S w)⁻¹)
    fun w _ ↦ inv_pos.2 (by linarith [hS0 w])
  refine ⟨s, hs1, fun k ↦ ⟨fun w hw i ↦ ?_, fun w hw j ↦ ?_⟩⟩
  · rw [abs_of_pos hQ, map_smul, smul_eq_mul, map_mul]
    by_cases hwv : w = v
    · subst hwv
      rw [hs1, one_mul]
      exact hv hw i k
    · have hwT : w ∈ T := by
        rw [hT, Finset.mem_erase]
        exact ⟨hwv, Finset.mem_union_left _ hw⟩
      calc w (s : K) * w (L w.1 i (u k)) ≤ (1 + S w)⁻¹ * ((1 + S w) * Q ^ c w.1 i) :=
            mul_le_mul (hsT w hwT) (hSL w i k) (apply_nonneg _ _)
              (inv_nonneg.2 (by linarith [hS0 w]))
        _ = Q ^ c w.1 i := by
            rw [← mul_assoc, inv_mul_cancel₀ (by linarith [hS0 w]), one_mul]
  · rw [Pi.smul_apply, smul_eq_mul, map_mul]
    by_cases hwv : w = v
    · subst hwv
      rw [hs1, one_mul]
      exact hv' hw k j
    by_cases hwT : w ∈ T
    · calc w (s : K) * w (u k j) ≤ (1 + S w)⁻¹ * (1 + S w) :=
            mul_le_mul (hsT w hwT) (hSu w k j) (apply_nonneg _ _)
              (inv_nonneg.2 (by linarith [hS0 w]))
        _ = 1 := inv_mul_cancel₀ (by linarith [hS0 w])
    · have hgood : w (u k j) ≤ 1 := by
        by_contra hcon
        push Not at hcon
        apply hwT
        rw [hT, Finset.mem_erase]
        refine ⟨hwv, Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 ⟨k, j, ?_, hcon.ne'⟩)⟩
        rintro h
        rw [h, map_zero] at hcon
        linarith
      exact (mul_le_mul (FinitePlace.apply_le_one w s) hgood (apply_nonneg _ _)
        zero_le_one).trans_eq (one_mul 1)


private theorem exists_det_eq_approxDetBound [DecidableEq ι] {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (hL : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ} (hQ : 0 < Q) (v : FinitePlace K) :
    ∃ x : ι → ι → K, (∀ k, x k ∈ approxModule Sfin L c Q) ∧
      v (Matrix.of x).det = approxDetBound Sfin L c Q v := by
  classical
  unfold approxDetBound
  split_ifs with hv
  · set M := LinearMap.toMatrix' (LinearMap.pi (L v.1)) with hM
    have hdetM : M.det = LinearMap.det (LinearMap.pi (L v.1)) := LinearMap.det_toMatrix' _
    have hne : M.det ≠ 0 := hdetM ▸ LinearMap.det_pi_ne_zero (hL v hv)
    choose π hπ using fun i ↦ v.exists_apply_eq_floorValue (Q ^ c v.1 i)
    set u : ι → ι → K := fun k ↦ M⁻¹ *ᵥ Pi.single k (π k) with hu
    have hMu : ∀ k, M *ᵥ u k = Pi.single k (π k) := fun k ↦ by
      rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hne),
        Matrix.one_mulVec]
    have hLu : ∀ i k, L v.1 i (u k) = (Pi.single k (π k) : ι → K) i := fun i k ↦ by
      rw [← hMu k, hM, LinearMap.toMatrix'_mulVec]
      rfl
    have hdiag : M * (Matrix.of u)ᵀ = Matrix.diagonal π := by
      rw [hM, toMatrix'_mul_transpose]
      ext i k
      rw [Matrix.of_apply, hLu, Matrix.diagonal_apply, Pi.single_apply]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    obtain ⟨s, hs1, hsmem⟩ := exists_smul_mem_approxModule (Sfin := Sfin) (L := L) c hQ v u
      (fun _ i k ↦ by
        rw [hLu, Pi.single_apply]
        split_ifs with hik
        · subst hik
          rw [hπ]
          exact v.floorValue_le (Real.rpow_pos_of_pos hQ _)
        · rw [map_zero]
          exact (Real.rpow_pos_of_pos hQ _).le)
      fun h ↦ (h hv).elim
    refine ⟨fun k ↦ (s : K) • u k, hsmem, ?_⟩
    have hsU : Matrix.of (fun k ↦ (s : K) • u k) = (s : K) • Matrix.of u := by
      ext k j
      simp [Algebra.smul_def]
    have hU : M.det * (Matrix.of u).det = ∏ i, π i := by
      rw [← Matrix.det_transpose (Matrix.of u), ← Matrix.det_mul, hdiag, Matrix.det_diagonal]
    have hvU := congrArg v hU
    rw [map_mul, map_prod] at hvU
    simp_rw [hπ] at hvU
    have hpos : 0 < v M.det := (FinitePlace.pos_iff).2 hne
    rw [hsU, Matrix.det_smul, map_mul, map_pow, hs1, one_pow, one_mul, ← hdetM,
      eq_inv_mul_iff_mul_eq₀ hpos.ne']
    exact hvU
  · obtain ⟨s, hs1, hsmem⟩ := exists_smul_mem_approxModule (Sfin := Sfin) (L := L) c hQ v
      (fun k ↦ Pi.single k 1) (fun h ↦ (hv h).elim)
      (fun _ k j ↦ by
        rw [Pi.single_apply]
        split_ifs <;> simp)
    refine ⟨fun k ↦ (s : K) • Pi.single k 1, hsmem, ?_⟩
    have hsU : Matrix.of (fun k ↦ (s : K) • (Pi.single k 1 : ι → K)) = (s : K) • 1 := by
      ext k j
      simp [Matrix.one_apply, Pi.single_apply, eq_comm, Algebra.smul_def]
    rw [hsU, Matrix.det_smul, Matrix.det_one, mul_one, map_pow, hs1, one_pow]

omit [Fintype ι] in
/-- The lattice of an approximation domain of nonzero level is discrete. -/
theorem discreteTopology_approxLattice [Finite ι] {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (hL : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ} (hQ : Q ≠ 0) :
    DiscreteTopology (approxLattice Sfin L c Q) :=
  (approxModule Sfin L c Q).discreteTopology_mixedImage (fg_approxModule hL c Q)
    (span_approxModule Sfin L c hQ)

open scoped Classical in
/-- The lattice of an approximation domain of nonzero level is a lattice. -/
theorem isZLattice_approxLattice {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (hL : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ} (hQ : Q ≠ 0)
    [DiscreteTopology (approxLattice Sfin L c Q)] : IsZLattice ℝ (approxLattice Sfin L c Q) := by
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage :=
    ‹DiscreteTopology (approxLattice Sfin L c Q)›
  exact (approxModule Sfin L c Q).isZLattice_mixedImage (fg_approxModule hL c Q)
    (span_approxModule Sfin L c hQ)

open scoped Classical in
/-- **The covolume of the lattice of an approximation domain** (Bombieri–Gubler, Lemma 7.5.7(a),
(b), in the real formulation). It is the covolume of `(𝓞 K)ⁱ` times the generalized index
`∏ v ∈ Sfin, v (det L v) * ∏ i, (a v i)⁻¹`, with `a v i` the largest value of `v` that is at most
`Q ^ c v i`. -/
theorem covolume_approxLattice {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (hL : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ} (hQ : 0 < Q) :
    ZLattice.covolume (approxLattice Sfin L c Q) =
      (∏ v ∈ Sfin, v (LinearMap.det (LinearMap.pi (L v.1))) *
        ∏ i, (v.floorValue (Q ^ c v.1 i))⁻¹) *
      ZLattice.covolume (mixedEmbedding.integerLattice K) ^ Fintype.card ι := by
  rw [approxLattice, Submodule.covolume_mixedImage _ (fg_approxModule hL c Q)
    (span_approxModule Sfin L c hQ.ne') (B := approxDetBound Sfin L c Q)
    (apply_det_le_approxDetBound hL c hQ) (exists_det_eq_approxDetBound hL c hQ)]
  congr 1
  rw [finprod_eq_prod_of_mulSupport_subset (s := Sfin)]
  · rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    simp only [approxDetBound, hv, ↓reduceIte]
    rw [mul_inv, inv_inv, Finset.prod_inv_distrib]
  · intro v hv
    by_contra hvS
    exact hv (by simp only [approxDetBound, Finset.mem_coe.not.1 hvS, ↓reduceIte])

end NumberField

end
end Upstream87

-- Upstream file DiophantineApproximation/RationalPlaces.lean
section Upstream88
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# The places of `ℚ`, named

Layer 3.2 states Roth's theorem for a number field, with the places of `K` carried as
`NumberField.InfinitePlace K` and `NumberField.FinitePlace K`. The classical forms of Layer 3.3
are statements about `|·|` and `padicNorm p` on `ℚ`. This file is the dictionary between the two:
every finite place of `ℚ` **is** a `p`-adic absolute value on the nose, and conversely.

## Main results

* `Rat.exists_prime_padic_eq` and `Rat.exists_finitePlace_val_eq_padic`: the two halves of the
  dictionary.
* `Rat.finitePlace`: the finite place of `ℚ` at a prime, with `Rat.finitePlace_val`,
  `Rat.finitePlace_apply` and `Rat.finitePlace_injective`.
* `Rat.min_one_padicNorm` and `Rat.max_one_padicNorm_inv`: the two local factors of Roth's
  theorem at a finite place of `ℚ`, read off the numerator and the denominator. These are what
  turn the product of Layer 3.2 into Ridout's `∏ |p|_ℓ ∏ |q|_ℓ`.
* `Rat.infinitePlace_val_ne_padic`: the infinite place is not one of them.

## Implementation notes

⚠ **The exponent is the whole difficulty.** Ostrowski's theorem — Mathlib's
`Rat.AbsoluteValue.equiv_padic_of_bounded` — gives only that a finite place is *equivalent* to
some `padic p`, that is, a positive real power of it. A power `≠ 1` would be fatal downstream: a
product `∏ min 1 (v x) ^ t v` is not `∏ min 1 (v x)`, and Ridout's exponent `2 + ε` would become
`(2 + ε) / max t`. The exponent is pinned to `1` here by the height of `p⁻¹`: the multiplicative
height of `p⁻¹` is `p`, its infinite part is `1`, and — by Ostrowski again, applied to *every*
finite place at once — the only finite place contributing to the finite part is the one over `p`.
So that one contributes exactly `p`, and the exponent is `1`.

⚠ **Both halves are needed, and neither implies the other cheaply.** The forward half above says
a finite place is a `padic p`; the converse says every `padic p` is a finite place, and it goes
through Layer 0.1's `AbsoluteValue.exists_heightOneSpectrum_rpow_eq` — Ostrowski for a number
field — followed by the forward half to pin its prime and its exponent.

⚠ **`Fact p.Prime` for `p : Nat.Primes` is an instance here.** `padicNorm` is defined for every
natural number, but every lemma about it needs the `Fact`; indexing the sets of primes of
Ridout's theorem by `Nat.Primes` is what makes `∏ ℓ ∈ S, padicNorm ℓ x` state without a
side-condition on every term.

This is part of Layer 3.3 of the `DiophantineApproximation` roadmap.
-/

section

open NumberField Height

namespace Rat

/-- Ostrowski at a finite place of `ℚ`. -/
theorem exists_prime_rpow_padic_eq (v : FinitePlace ℚ) :
    ∃ p : ℕ, ∃ _ : Fact p.Prime, ∃ c : ℝ, 0 < c ∧ ∀ x : ℚ, v x ^ c = AbsoluteValue.padic p x := by
  have hbdd : ∀ n : ℕ, v.1 (n : ℚ) ≤ 1 := fun n ↦ by
    rw [← NumberField.FinitePlace.coe_apply]
    simpa using NumberField.FinitePlace.apply_intCast_le_one v (n : ℤ)
  have hnt : v.1.IsNontrivial := by
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.maximalIdeal.ne_bot
    refine ⟨((y : 𝓞 ℚ) : ℚ), ?_, ?_⟩
    · exact_mod_cast fun h ↦ hy0 (by exact_mod_cast h)
    · have h1 : NumberField.FinitePlace.mk v.maximalIdeal ((y : 𝓞 ℚ) : ℚ) < 1 :=
        (NumberField.FinitePlace.mk_lt_one_iff_mem v.maximalIdeal y).mpr hy
      rw [NumberField.FinitePlace.mk_maximalIdeal] at h1
      exact ne_of_lt h1
  obtain ⟨p, ⟨hp, heq⟩, -⟩ := AbsoluteValue.equiv_padic_of_bounded hnt hbdd
  obtain ⟨c, hc, hfun⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp heq
  exact ⟨p, hp, c, hc, fun x ↦ congrFun hfun x⟩

/-- Two finite places of a number field that are small on the same elements are equal: a finite
place is determined by the prime it is less than `1` on. -/
theorem _root_.NumberField.FinitePlace.eq_of_lt_one_iff {F : Type*} [Field F] [NumberField F]
    {v w : FinitePlace F} (h : ∀ y : F, v y < 1 ↔ w y < 1) : v = w := by
  refine NumberField.FinitePlace.maximalIdeal_injective ?_
  refine IsDedekindDomain.HeightOneSpectrum.ext (SetLike.ext fun y ↦ ?_)
  rw [← NumberField.FinitePlace.mk_lt_one_iff_mem, ← NumberField.FinitePlace.mk_lt_one_iff_mem,
    NumberField.FinitePlace.mk_maximalIdeal, NumberField.FinitePlace.mk_maximalIdeal]
  exact h _

/-- The prime of Ostrowski's theorem determines the finite place it came from. -/
theorem finitePlace_eq_of_rpow_padic_eq {v w : FinitePlace ℚ} {p : ℕ} [Fact p.Prime] {c c' : ℝ}
    (hc : 0 < c) (hc' : 0 < c') (hv : ∀ x : ℚ, v x ^ c = AbsoluteValue.padic p x)
    (hw : ∀ x : ℚ, w x ^ c' = AbsoluteValue.padic p x) : v = w := by
  refine NumberField.FinitePlace.eq_of_lt_one_iff fun y ↦ ?_
  have h1 : v y < 1 ↔ AbsoluteValue.padic p y < 1 := by
    rw [← hv y]
    exact (Real.rpow_lt_one_iff' (by positivity) hc).symm
  have h2 : w y < 1 ↔ AbsoluteValue.padic p y < 1 := by
    rw [← hw y]
    exact (Real.rpow_lt_one_iff' (by positivity) hc').symm
  rw [h1, h2]

/-- **Every finite place of `ℚ` is a `p`-adic absolute value, on the nose.** Ostrowski's theorem
gives the equivalence; the exponent is pinned to `1` by the height of `p⁻¹`. -/
theorem exists_prime_padic_eq (v : FinitePlace ℚ) :
    ∃ p : ℕ, ∃ _ : Fact p.Prime, v.1 = AbsoluteValue.padic p := by
  obtain ⟨p, hp, c, hc, hv⟩ := exists_prime_rpow_padic_eq v
  refine ⟨p, hp, ?_⟩
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
  -- the height of `p⁻¹` is `p`, and only `v` contributes to its finite part
  have hother : ∀ w : FinitePlace ℚ, w ≠ v → max (w ((p : ℚ)⁻¹)) 1 = 1 := by
    intro w hwv
    obtain ⟨q, hq, c', hc', hw⟩ := exists_prime_rpow_padic_eq w
    have hqp : q ≠ p := by
      rintro rfl
      exact hwv (finitePlace_eq_of_rpow_padic_eq hc' hc hw hv)
    have hwp : w ((p : ℚ)) = 1 := by
      have h1 : w ((p : ℚ)) ^ c' = 1 := by
        rw [hw]
        have : padicNorm q (p : ℚ) = 1 := by
          rw [show ((p : ℚ)) = ((p : ℕ) : ℚ) by norm_num, padicNorm.nat_eq_one_iff]
          exact fun hdvd ↦ hqp ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp hdvd)
        simp [AbsoluteValue.padic_eq_padicNorm, this]
      have h0 : 0 ≤ w ((p : ℚ)) := by positivity
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd h1 (ne_of_lt (Real.rpow_lt_one h0 hlt hc'))
      · exact absurd h1 (ne_of_gt (Real.one_lt_rpow hgt hc'))
    have hinv : w ((p : ℚ)⁻¹) = 1 := by
      rw [NumberField.FinitePlace.coe_apply, map_inv₀, ← NumberField.FinitePlace.coe_apply, hwp,
        inv_one]
    rw [hinv, max_self]
  have hheight : mulHeight₁ ((p : ℚ)⁻¹) = (p : ℝ) := by
    rw [Height.mulHeight₁_inv, show ((p : ℚ)) = ((p : ℕ) : ℚ) by norm_num,
      Rat.mulHeight₁_natCast]
  rw [NumberField.mulHeight₁_eq] at hheight
  have harch : (∏ u : InfinitePlace ℚ, max (u ((p : ℚ)⁻¹)) 1 ^ u.mult) = 1 := by
    refine Finset.prod_eq_one fun u _ ↦ ?_
    have hone : max (u ((p : ℚ)⁻¹)) 1 = 1 := by
      rw [Rat.infinitePlace_apply, max_eq_right]
      have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.out.one_lt.le
      have hq1 : |((p : ℚ))⁻¹| ≤ 1 := by
        rw [abs_of_nonneg (by positivity)]
        rw [inv_le_one₀ (by linarith)]
        exact hp1
      exact_mod_cast hq1
    rw [hone, one_pow]
  rw [harch, one_mul, finprod_eq_single _ v hother] at hheight
  have hvp : v ((p : ℚ)⁻¹) = (p : ℝ) := by
    rcases max_cases (v ((p : ℚ)⁻¹)) 1 with ⟨h, -⟩ | ⟨h, hlt⟩
    · rw [← h]; exact hheight
    · rw [h] at hheight; linarith
  have hvp' : v ((p : ℚ)) = ((p : ℝ))⁻¹ := by
    have h1 : v ((p : ℚ)) * v ((p : ℚ)⁻¹) = 1 := by
      rw [NumberField.FinitePlace.coe_apply, NumberField.FinitePlace.coe_apply, ← map_mul,
        mul_inv_cancel₀ (show ((p : ℚ)) ≠ 0 by exact_mod_cast hp.out.ne_zero), map_one]
    rw [hvp] at h1
    field_simp at h1 ⊢
    linarith
  have hc1 : c = 1 := by
    have h1 : ((p : ℝ))⁻¹ ^ c = ((p : ℝ))⁻¹ := by
      have := hv ((p : ℚ))
      rw [hvp'] at this
      rw [this, AbsoluteValue.padic_eq_padicNorm,
        show ((p : ℚ)) = ((p : ℕ) : ℚ) by norm_num, padicNorm.padicNorm_p_of_prime]
      push_cast
      ring
    have hne : ((p : ℝ))⁻¹ ≠ 1 := by
      intro h
      rw [inv_eq_one] at h
      linarith
    have h2 : ((p : ℝ))⁻¹ ^ c = ((p : ℝ))⁻¹ ^ (1 : ℝ) := by rw [Real.rpow_one]; exact h1
    exact (Real.rpow_right_inj (by positivity) hne).mp h2
  refine AbsoluteValue.ext fun x ↦ ?_
  have := hv x
  rw [hc1, Real.rpow_one] at this
  rw [← this, NumberField.FinitePlace.coe_apply]

/-- **Every `p`-adic absolute value of `ℚ` is a finite place, on the nose.** The converse of
`Rat.exists_prime_padic_eq`. -/
theorem exists_finitePlace_val_eq_padic (p : ℕ) [Fact p.Prime] :
    ∃ v : FinitePlace ℚ, v.1 = AbsoluteValue.padic p := by
  have hp0 : ((p : ℚ)) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
  have hna : IsNonarchimedean ((AbsoluteValue.padic p : AbsoluteValue ℚ ℝ) : ℚ → ℝ) := by
    intro x y
    simpa [AbsoluteValue.padic_eq_padicNorm] using
      (show ((padicNorm p (x + y) : ℚ) : ℝ) ≤ ((max (padicNorm p x) (padicNorm p y) : ℚ) : ℝ) by
        exact_mod_cast padicNorm.nonarchimedean (p := p))
  have hle : ∀ y : 𝓞 ℚ, AbsoluteValue.padic p ((y : ℚ)) ≤ 1 := fun y ↦ by
    have hy : ((y : ℚ)) = ((Rat.ringOfIntegersEquiv y : ℤ) : ℚ) :=
      (Rat.ringOfIntegersEquiv_apply_coe y).symm
    rw [hy]
    exact AbsoluteValue.padic_le_one p _
  have hnt : ∃ y : 𝓞 ℚ, y ≠ 0 ∧ AbsoluteValue.padic p ((y : ℚ)) < 1 := by
    refine ⟨Rat.ringOfIntegersEquiv.symm (p : ℤ), ?_, ?_⟩
    · simpa using fun h ↦ (Fact.out (p := p.Prime)).ne_zero (by exact_mod_cast h)
    · rw [Rat.ringOfIntegersEquiv_symm_apply_coe]
      simpa [AbsoluteValue.padic_eq_padicNorm] using
        (show ((padicNorm p ((p : ℤ) : ℚ) : ℚ) : ℝ) < 1 by
          rw [show (((p : ℤ) : ℚ)) = ((p : ℕ) : ℚ) by push_cast; ring]
          exact_mod_cast padicNorm.padicNorm_p_lt_one_of_prime (p := p))
  obtain ⟨P, t, ht, hPt⟩ := AbsoluteValue.exists_heightOneSpectrum_rpow_eq hna hle hnt
  obtain ⟨q, hq, hqv⟩ := exists_prime_padic_eq (NumberField.FinitePlace.mk P)
  have hkey : ∀ x : ℚ, AbsoluteValue.padic p x = AbsoluteValue.padic q x ^ t := fun x ↦ by
    rw [hPt x, ← hqv, NumberField.FinitePlace.coe_apply]
  have hqp : q = p := by
    have h1 : AbsoluteValue.padic q ((p : ℚ)) ^ t = ((p : ℝ))⁻¹ := by
      rw [← hkey, AbsoluteValue.padic_eq_padicNorm,
        show ((p : ℚ)) = ((p : ℕ) : ℚ) by norm_num, padicNorm.padicNorm_p_of_prime]
      push_cast
      ring
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).two_le
    have hlt : AbsoluteValue.padic q ((p : ℚ)) < 1 := by
      by_contra hcon
      push Not at hcon
      have : (1 : ℝ) ≤ AbsoluteValue.padic q ((p : ℚ)) ^ t := Real.one_le_rpow hcon ht.le
      rw [h1] at this
      rw [le_inv_comm₀ (by norm_num) (by linarith)] at this
      linarith
    rw [AbsoluteValue.padic_eq_padicNorm, show ((p : ℚ)) = ((p : ℕ) : ℚ) by norm_num] at hlt
    have hdvd : q ∣ p := by
      by_contra hcon
      rw [show ((1 : ℝ)) = ((1 : ℚ) : ℝ) by norm_num, Rat.cast_lt] at hlt
      exact absurd ((padicNorm.nat_eq_one_iff (p := q) p).mpr hcon) (ne_of_lt hlt)
    exact (Nat.prime_dvd_prime_iff_eq hq.out (Fact.out (p := p.Prime))).mp hdvd
  subst hqp
  have ht1 : t = 1 := by
    have hp2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fact.out (p := q.Prime)).two_le
    have h1 : ((q : ℝ))⁻¹ ^ t = ((q : ℝ))⁻¹ ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      have := hkey ((q : ℚ))
      rw [AbsoluteValue.padic_eq_padicNorm, show ((q : ℚ)) = ((q : ℕ) : ℚ) by norm_num,
        padicNorm.padicNorm_p_of_prime] at this
      push_cast at this
      rw [← this]
    have hne : ((q : ℝ))⁻¹ ≠ 1 := by
      intro h
      rw [inv_eq_one] at h
      linarith
    exact (Real.rpow_right_inj (by positivity) hne).mp h1
  subst ht1
  exact ⟨NumberField.FinitePlace.mk P, by simpa using hqv⟩

end Rat

/-- Every prime is prime. -/
instance Nat.Primes.instFactPrime (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

namespace Rat

/-- The finite place of `ℚ` at a prime: the place whose absolute value is `padicNorm p`. -/
noncomputable def finitePlace (p : Nat.Primes) : FinitePlace ℚ :=
  (exists_finitePlace_val_eq_padic (p : ℕ)).choose

@[simp] theorem finitePlace_val (p : Nat.Primes) :
    (finitePlace p).1 = AbsoluteValue.padic (p : ℕ) :=
  (exists_finitePlace_val_eq_padic (p : ℕ)).choose_spec

theorem finitePlace_apply (p : Nat.Primes) (x : ℚ) :
    finitePlace p x = ((padicNorm (p : ℕ) x : ℚ) : ℝ) := by
  rw [NumberField.FinitePlace.coe_apply, finitePlace_val]
  rfl

theorem finitePlace_injective : Function.Injective finitePlace := by
  intro p q hpq
  by_contra hne
  have hpq' : AbsoluteValue.padic (p : ℕ) = AbsoluteValue.padic (q : ℕ) := by
    rw [← finitePlace_val p, ← finitePlace_val q, hpq]
  have h1 : padicNorm (p : ℕ) ((p : ℕ) : ℚ) = padicNorm (q : ℕ) ((p : ℕ) : ℚ) := by
    have h := congrFun (congrArg (fun v : AbsoluteValue ℚ ℝ ↦ (v : ℚ → ℝ)) hpq') ((p : ℕ) : ℚ)
    simp only [AbsoluteValue.padic_eq_padicNorm] at h
    exact_mod_cast h
  rw [padicNorm.padicNorm_p_of_prime,
    (padicNorm.nat_eq_one_iff (p := (q : ℕ)) (p : ℕ)).mpr
      (fun hdvd ↦ hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 p.2).mp hdvd).symm))] at h1
  have hp2 : (2 : ℚ) ≤ ((p : ℕ) : ℚ) := by exact_mod_cast p.2.two_le
  rw [inv_eq_one] at h1
  linarith

/-- The infinite place of `ℚ` is not a `p`-adic one: it is `2` at `2`, where every `p`-adic
absolute value is at most `1`. -/
theorem infinitePlace_val_ne_padic (p : Nat.Primes) :
    Rat.infinitePlace.1 ≠ AbsoluteValue.padic (p : ℕ) := by
  intro hcon
  have h1 : Rat.infinitePlace.1 ((p : ℕ) : ℚ) = ((p : ℕ) : ℝ) := by
    rw [← NumberField.InfinitePlace.coe_apply, Rat.infinitePlace_apply,
      abs_of_nonneg (by positivity)]
    push_cast
    ring
  have h2 : AbsoluteValue.padic (p : ℕ) ((p : ℕ) : ℚ) = (((p : ℕ) : ℝ))⁻¹ := by
    rw [AbsoluteValue.padic_eq_padicNorm, padicNorm.padicNorm_p_of_prime]
    push_cast
    ring
  rw [hcon, h2] at h1
  have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
  have : ((p : ℕ) : ℝ)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by linarith)]
    linarith
  linarith

/-- The `p`-adic size of a rational number, truncated at `1`, is the `p`-adic size of its
numerator: the numerator and the denominator are coprime, so at most one of them meets `p`. -/
theorem min_one_padicNorm (p : Nat.Primes) (β : ℚ) :
    min 1 (padicNorm (p : ℕ) β) = padicNorm (p : ℕ) β.num := by
  have hden0 : ((β.den : ℚ)) ≠ 0 := by exact_mod_cast β.den_nz
  have hβ : β = ((β.num : ℚ)) / ((β.den : ℚ)) := (Rat.num_div_den β).symm
  by_cases hd : (p : ℕ) ∣ β.den
  · have hnum : ¬ ((p : ℕ) : ℤ) ∣ β.num := by
      intro hcon
      have h1 : (p : ℕ) ∣ β.num.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hcon)
      have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h1 β.reduced) hd
      exact p.2.ne_one this
    have h1 : padicNorm (p : ℕ) ((β.num : ℚ)) = 1 := (padicNorm.int_eq_one_iff _).mpr hnum
    have h2 : (0 : ℚ) < padicNorm (p : ℕ) ((β.den : ℚ)) :=
      lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.ne_zero hden0))
    have h3 : padicNorm (p : ℕ) ((β.den : ℚ)) ≤ 1 := padicNorm.of_nat _
    conv_lhs => rw [hβ]
    rw [padicNorm.div, h1]
    refine min_eq_left ?_
    rw [le_div_iff₀ h2]
    linarith
  · have h1 : padicNorm (p : ℕ) ((β.den : ℚ)) = 1 := (padicNorm.nat_eq_one_iff _).mpr hd
    conv_lhs => rw [hβ]
    rw [padicNorm.div, h1, div_one]
    exact min_eq_right (padicNorm.of_int _)

/-- Dually, the truncated inverse is the `p`-adic size of the denominator. -/
theorem max_one_padicNorm_inv (p : Nat.Primes) (β : ℚ) :
    (max 1 (padicNorm (p : ℕ) β))⁻¹ = padicNorm (p : ℕ) β.den := by
  have hden0 : ((β.den : ℚ)) ≠ 0 := by exact_mod_cast β.den_nz
  have hβ : β = ((β.num : ℚ)) / ((β.den : ℚ)) := (Rat.num_div_den β).symm
  by_cases hd : (p : ℕ) ∣ β.den
  · have hnum : ¬ ((p : ℕ) : ℤ) ∣ β.num := by
      intro hcon
      have h1 : (p : ℕ) ∣ β.num.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hcon)
      have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h1 β.reduced) hd
      exact p.2.ne_one this
    have h1 : padicNorm (p : ℕ) ((β.num : ℚ)) = 1 := (padicNorm.int_eq_one_iff _).mpr hnum
    have h2 : (0 : ℚ) < padicNorm (p : ℕ) ((β.den : ℚ)) :=
      lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.ne_zero hden0))
    have h3 : padicNorm (p : ℕ) ((β.den : ℚ)) ≤ 1 := padicNorm.of_nat _
    conv_lhs => rw [hβ]
    rw [padicNorm.div, h1]
    rw [max_eq_right (by rw [le_div_iff₀ h2]; linarith), one_div, inv_inv]
  · have h1 : padicNorm (p : ℕ) ((β.den : ℚ)) = 1 := (padicNorm.nat_eq_one_iff _).mpr hd
    conv_lhs => rw [hβ]
    rw [padicNorm.div, h1, div_one, max_eq_left (padicNorm.of_int _), inv_one]

/-- `Rat.min_one_padicNorm`, read in `ℝ`. -/
theorem min_one_padic_apply (p : Nat.Primes) (β : ℚ) :
    min 1 (AbsoluteValue.padic (p : ℕ) β) = ((padicNorm (p : ℕ) β.num : ℚ) : ℝ) := by
  rw [AbsoluteValue.padic_eq_padicNorm, ← min_one_padicNorm p β]
  push_cast
  ring_nf

/-- `Rat.max_one_padicNorm_inv`, read in `ℝ`. -/
theorem max_one_padic_apply_inv (p : Nat.Primes) (β : ℚ) :
    (max 1 (AbsoluteValue.padic (p : ℕ) β))⁻¹ = ((padicNorm (p : ℕ) β.den : ℚ) : ℝ) := by
  rw [AbsoluteValue.padic_eq_padicNorm, ← max_one_padicNorm_inv p β]
  push_cast
  ring_nf

/-! ### Acceptance criteria -/

private theorem padic_two_half : AbsoluteValue.padic 2 (1 / 2 : ℚ) = 2 := by
  rw [AbsoluteValue.padic_eq_padicNorm, padicNorm.div, padicNorm.one,
    show ((2 : ℚ)) = ((2 : ℕ) : ℚ) by norm_num, padicNorm.padicNorm_p_of_prime]
  norm_num

/-- The finite place at `2` is `2` at `1 / 2`: the normalisation is `padicNorm`'s, not its
reciprocal and not a power of it. -/
example (p : Nat.Primes) (hp : (p : ℕ) = 2) : Rat.finitePlace p (1 / 2 : ℚ) = 2 := by
  rw [Rat.finitePlace_apply, hp]
  have h := padic_two_half
  rw [AbsoluteValue.padic_eq_padicNorm] at h
  rw [h]

/-- **The two local factors, at `1 / 2` and the prime `2`.** The truncated size is the
numerator's `padicNorm` and the truncated reciprocal is the denominator's — the identity that
turns the product of Layer 3.2 into Ridout's two products. Neither factor is the whole
`padicNorm`, which is `2`. -/
example : min 1 (AbsoluteValue.padic 2 (1 / 2 : ℚ)) = 1 ∧
    (max 1 (AbsoluteValue.padic 2 (1 / 2 : ℚ)))⁻¹ = 1 / 2 := by
  rw [padic_two_half]
  norm_num

/-- **Rejection test: the infinite place is not a finite one.** Every `p`-adic absolute value is
at most `1` on the integers, and `|2| = 2`. -/
example : ¬ ∃ p : Nat.Primes, Rat.infinitePlace.1 = AbsoluteValue.padic (p : ℕ) := by
  rintro ⟨p, hp⟩
  exact Rat.infinitePlace_val_ne_padic p hp


end Rat

end

end Upstream88

-- Upstream file DiophantineApproximation/UnitNormalization.lean
section Upstream89
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






-- Used only inside proofs.






/-!
# Unit normalization: the reductions of the Subspace Theorem

Three reductions put every solution of the Subspace inequality over a number field `K` into a
normal form, before the approximation classes of `SubspaceReduction.lean` sort it.

*Projective to affine* (Bombieri–Gubler, Theorem 7.2.6). Every finite set `S₀` of finite places
is contained in a finite `S₀'` such that every nonzero point of `Kⁿ⁺¹` has a scalar multiple whose
local sup norms are `1` at every finite place outside `S₀'` — a **primitive** point — and the
height of a primitive point is the product of its local sup norms over the infinite places and
`S₀'`. This is Layer 0.3 (Proposition 5.3.6 and the primitive multiple over a principal ring of
`S`-integers) read in the language of `NumberField.FinitePlace`.

*Unit normalization* (Lemma 7.5.4). There is a constant `C₀` depending only on `K` and `S₀` such
that every primitive `x` has an `S₀`-unit multiple `u • x` with
`h(x) ≤ h_aff(u • x) ≤ h(x) + C₀`, the affine height being `ArithmeticHeights` 0.5's. The input is
that the `S₀`-logarithmic image of the `S₀`-units is a full lattice in the trace-zero hyperplane
(`ArithmeticHeights` 6.5): every trace-zero vector is within a bounded distance of it.

*Bounded local factors* (Corollary 7.5.5). For any forms `L v i` the unit can be chosen so that
every `h(L v i (u • x))`, at the infinite places and the places of `S₀`, is at most
`h(x) + C₁`; and then, by the fundamental inequality (Layer 0.4), every nonzero value satisfies
`|mult v · log v (L v i (u • x))| ≤ h(x) + C₁` — the book's (7.19).

## Main results

* `NumberField.SUnit.exists_forall_abs_log_sub_le` and
  `NumberField.exists_forall_abs_log_apply_sub_le`: the `S`-unit lattice is cocompact in the
  trace-zero hyperplane.
* `NumberField.mulHeight_eq_prod_of_forall_iSup_eq_one`: the height of a primitive point.
* `NumberField.logHeightAff_le_sum_posLog`: the affine height of an `S₀`-integral point.
* `NumberField.exists_finset_superset_forall_exists_iSup_eq_one`: Theorem 7.2.6's enlargement.
* `NumberField.exists_forall_logHeightAff_smul_le`: Lemma 7.5.4.
* `NumberField.InfinitePlace.abs_mult_mul_log_le_logHeight₁` and
  `NumberField.FinitePlace.abs_log_le_logHeight₁`: the fundamental inequality at one place, the
  book's (7.19).
* `NumberField.exists_forall_logHeight₁_apply_smul_le`: Corollary 7.5.5.

## Implementation notes

⚠ **Primitivity is stated through the places, not through ideals.** A point `x` is primitive for
`Sfin` when `⨆ i, v (x i) = 1` at every finite place `v ∉ Sfin`. Layer 0.3 states it as
"the coordinates are `S`-integers generating the unit ideal", over `HeightOneSpectrum`; only the
consequence at the places is used, and it is the form in which `approxDomain` is written.

⚠ **The unit is balanced, not placed at one coordinate.** The book takes one coordinate
`x 0 ≠ 0` and asks `|u x 0|_v ≥ e^(-C)` at every `v ∈ S`. Here the target of the lattice
approximation is the trace-zero vector `(mult v / D) h(x) - mult v log |x|_v`, with `D` the
number of places of `S` counted with multiplicity: then `mult v log |u x|_v ≤ (mult v / D) h(x) + R`
at every place of `S` at once, and summing the positive parts gives `h_aff(u x) ≤ h(x) + R #S`
with no case distinction and no distinguished place.

⚠ **The constant of Lemma 7.5.4 depends only on `K` and `S₀`**, as the book says, and not on
`n`: the statement quantifies over the index type after the constant.

⚠ **Corollary 7.5.5 needs no independence of the forms.** The book compares
`h_aff(L v (x))` with `h_aff(x)` in both directions, which uses the independence of `L v`. Only
one direction is needed: the height of the single number `L v i x` is at most the affine height
of `x` plus a constant (`ArithmeticHeights` 0.5, `Height.logHeight₁_sum_mul_le`), and the
fundamental inequality bounds `|log v (L v i x)|` by that height from both sides.

⚠ **Three acceptance tests.** Over `ℚ` with `S₀` the `2`-adic place, the one-point tuples `(2 ^ k)`
are primitive, of projective height `1` and affine height `2 ^ k`: without the unit, Lemma 7.5.4
fails for every constant. Over `ℚ` with `S₀ = ∅`, the point `(2, 2)` is not primitive, and its
height `1` is not the product `2` of its sup norms at the infinite place: the height identity
needs primitivity. And at the `2`-adic place of `ℚ`, `|log |2|₂| = log H(2)`: the bound (7.19) is
sharp.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Theorem 7.2.6, Lemma 7.5.4 and Corollary 7.5.5.

This is Layer 5.1 (first half) of the `DiophantineApproximation` roadmap.
-/

section

open Height IsDedekindDomain NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
open scoped Real

namespace NumberField.SUnit

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
/-- **The `S`-unit lattice is cocompact in the trace-zero hyperplane.** There is `R` such that for
every vector `(a, b)` of the infinite places and the places of `S` with coordinate sum `0` there
is an `S`-unit whose weighted logarithms are within `R` of it, coordinate by coordinate. The
coordinates away from the distinguished infinite place are those of the lattice point nearest in
a fundamental domain of `NumberField.SUnit.unitLattice`, the coordinate at it is minus their sum by
the product formula. -/
theorem exists_forall_abs_log_sub_le (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (a : InfinitePlace K → ℝ) (b : S → ℝ), ∑ w, a w + ∑ v, b v = 0 →
      ∃ u : ↥((S : Set (HeightOneSpectrum (𝓞 K))).unit K),
        (∀ w : InfinitePlace K, |(w.mult : ℝ) * Real.log (w ((u : Kˣ) : K)) - a w| ≤ R) ∧
        ∀ v : S, |Real.log (FinitePlace.mk v.1 ((u : Kˣ) : K)) - b v| ≤ R := by
  set Λ := unitLattice S
  let b₀ := Module.Free.chooseBasis ℤ Λ
  let B := b₀.ofZLatticeBasis ℝ Λ
  set R₀ : ℝ := ∑ i, ‖B i‖ with hR₀
  have hR₀0 : 0 ≤ R₀ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  set M : ℕ := Fintype.card ({w : InfinitePlace K // w ≠ w₀} ⊕ ↥S)
  refine ⟨(M + 1) * R₀, by positivity, fun a b hab ↦ ?_⟩
  set t : logSpace S := Sum.elim (fun w ↦ a w.1) b with ht
  have hmem : (ZSpan.floor B t : logSpace S) ∈ Λ := by
    have h := (ZSpan.floor B t).2
    have hs : Submodule.span ℤ (Set.range B) = Λ := b₀.ofZLatticeBasis_span ℝ Λ
    exact hs.le h
  obtain ⟨u, hu⟩ := mem_unitLattice_iff.1 hmem
  set ℓ : logSpace S := (ZSpan.floor B t : logSpace S)
  have hdist : ∀ j, |t j - ℓ j| ≤ R₀ := by
    intro j
    have h1 : ‖t - ℓ‖ ≤ R₀ := by
      have := ZSpan.norm_fract_le B t
      rwa [ZSpan.fract_apply] at this
    have h2 := norm_le_pi_norm (t - ℓ) j
    simp only [Pi.sub_apply, Real.norm_eq_abs] at h2
    linarith
  refine ⟨Additive.toMul u, fun w ↦ ?_, fun v ↦ ?_⟩
  · have hle : R₀ ≤ (M + 1) * R₀ := le_mul_of_one_le_left hR₀0 (by norm_cast; omega)
    by_cases hw : w = w₀
    · subst hw
      have hsum := sum_logEmbedding_eq (S := S) (Additive.toMul u)
      simp only [ofMul_toMul] at hsum
      have hu' : (logEmbedding S u : logSpace S) = ℓ := hu
      rw [hu'] at hsum
      have hsplit : a w₀ = -∑ j, t j := by
        rw [Fintype.sum_sum_type, ht]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at hab
        linarith
      have hsum' : ((w₀ : InfinitePlace K).mult : ℝ) * Real.log (w₀ (((Additive.toMul u :
          ↥((S : Set (HeightOneSpectrum (𝓞 K))).unit K)) : Kˣ) : K)) = -∑ j, ℓ j := by
        rw [hsum]; ring
      rw [hsum', hsplit]
      have : |∑ j, (t j - ℓ j)| ≤ M * R₀ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun j _ ↦ hdist j).trans ?_
        simp [M]
      rw [Finset.sum_sub_distrib] at this
      rw [show -∑ j, ℓ j - -∑ j, t j = ∑ j, t j - ∑ j, ℓ j by ring]
      nlinarith
    · have := hdist (Sum.inl ⟨w, hw⟩)
      rw [← hu] at this
      change |a w - logEmbedding S (Additive.ofMul (Additive.toMul u)) (Sum.inl ⟨w, hw⟩)| ≤ R₀
        at this
      rw [abs_sub_comm, logEmbedding_apply_inl] at this
      linarith
  · have := hdist (Sum.inr v)
    rw [← hu] at this
    change |b v - logEmbedding S (Additive.ofMul (Additive.toMul u)) (Sum.inr v)| ≤ R₀ at this
    rw [abs_sub_comm, logEmbedding_apply_inr] at this
    linarith [this, le_mul_of_one_le_left hR₀0 (by norm_cast; omega : (1:ℝ) ≤ M + 1)]


end NumberField.SUnit

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- **The `S`-unit lattice is cocompact in the trace-zero hyperplane**, for a finite set of finite
places given as `NumberField.FinitePlace`s: an element `u ≠ 0` with `v u = 1` off `Sfin` whose
weighted logarithms are within `R` of any prescribed trace-zero vector. -/
theorem exists_forall_abs_log_apply_sub_le (Sfin : Finset (FinitePlace K)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (a : InfinitePlace K → ℝ) (b : FinitePlace K → ℝ),
      ∑ w, a w + ∑ v ∈ Sfin, b v = 0 →
      ∃ u : K, u ≠ 0 ∧ (∀ v : FinitePlace K, v ∉ Sfin → v u = 1) ∧
        (∀ w : InfinitePlace K, |(w.mult : ℝ) * Real.log (w u) - a w| ≤ R) ∧
        ∀ v ∈ Sfin, |Real.log (v u) - b v| ≤ R := by
  classical
  set S : Finset (HeightOneSpectrum (𝓞 K)) := Sfin.image FinitePlace.maximalIdeal with hS
  have hmemS : ∀ v : FinitePlace K, v.maximalIdeal ∈ S ↔ v ∈ Sfin := by
    intro v
    rw [hS, Finset.mem_image]
    refine ⟨fun ⟨w, hw, hwv⟩ ↦ ?_, fun h ↦ ⟨v, h, rfl⟩⟩
    rwa [← FinitePlace.mk_maximalIdeal v, ← hwv, FinitePlace.mk_maximalIdeal]
  obtain ⟨R, hR0, hR⟩ := SUnit.exists_forall_abs_log_sub_le S
  refine ⟨R, hR0, fun a b hab ↦ ?_⟩
  have hsum : ∑ v : S, b (FinitePlace.mk v.1) = ∑ v ∈ Sfin, b v := by
    rw [Finset.sum_coe_sort S (fun p ↦ b (FinitePlace.mk p)), hS,
      Finset.sum_image fun v _ w _ h ↦ by
        rw [← FinitePlace.mk_maximalIdeal v, h, FinitePlace.mk_maximalIdeal]]
    simp [FinitePlace.mk_maximalIdeal]
  obtain ⟨u, hinf, hfin⟩ := hR a (fun v ↦ b (FinitePlace.mk v.1)) (by rw [hsum]; exact hab)
  refine ⟨((u : Kˣ) : K), Units.ne_zero _, fun v hv ↦ ?_, hinf, fun v hv ↦ ?_⟩
  · have h := (Set.mem_unit_iff_finitePlace _ (u : Kˣ)).1 u.2 v.maximalIdeal
      (by simpa [hmemS] using hv)
    rwa [FinitePlace.mk_maximalIdeal] at h
  · have h := hfin ⟨v.maximalIdeal, (hmemS v).2 hv⟩
    simpa [FinitePlace.mk_maximalIdeal] using h


variable {ι : Type*}

/-!
### Primitive points
-/

/-- **The height of a primitive point is the product of its local sup norms over the infinite
places and `Sfin`.** Bombieri–Gubler, Theorem 7.2.6; the `FinitePlace` form of Layer 0.3's
`NumberField.mulHeight_eq_prod_of_isPrimitive`. -/
theorem mulHeight_eq_prod_of_forall_iSup_eq_one {Sfin : Finset (FinitePlace K)} {x : ι → K}
    (hx : x ≠ 0) (h : ∀ v : FinitePlace K, v ∉ Sfin → ⨆ i, v (x i) = 1) :
    mulHeight x = (∏ w : InfinitePlace K, (⨆ i, w (x i)) ^ w.mult) * ∏ v ∈ Sfin, ⨆ i, v (x i) := by
  rw [NumberField.mulHeight_eq hx]
  congr 1
  exact finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ by
    by_contra hvS
    exact hv (h v hvS)

/-- **The affine height of an `Sfin`-integral point** is at most the sum of the positive parts of
the logarithms of its local sup norms over the infinite places, weighted, and `Sfin`: the
appended coordinate `1` contributes nothing at a place where the sup norm exceeds `1`, and makes
the local factor `1` at the places outside `Sfin`. -/
theorem logHeightAff_le_sum_posLog [Finite ι] {Sfin : Finset (FinitePlace K)} {x : ι → K}
    (h : ∀ v : FinitePlace K, v ∉ Sfin → ∀ i, v (x i) ≤ 1) :
    logHeightAff x ≤ ∑ w : InfinitePlace K, w.mult * log⁺ (⨆ i, w (x i)) +
      ∑ v ∈ Sfin, log⁺ (⨆ i, v (x i)) := by
  set z : Option ι → K := fun o ↦ o.elim 1 x with hz
  have hbdd : ∀ f : Option ι → ℝ, BddAbove (Set.range f) := fun f ↦ Finite.bddAbove_range f
  have hone : ∀ v : AbsoluteValue K ℝ, 1 ≤ ⨆ o, v (z o) := fun v ↦
    le_ciSup_of_le (hbdd _) none (by simp [hz])
  have honeI : ∀ w : InfinitePlace K, 1 ≤ ⨆ o, w (z o) := fun w ↦ hone w.1
  have honeF : ∀ v : FinitePlace K, 1 ≤ ⨆ o, v (z o) := fun v ↦ hone v.1
  have hle : ∀ v : AbsoluteValue K ℝ, (⨆ o, v (z o)) ≤ max 1 (⨆ i, v (x i)) := by
    intro v
    refine ciSup_le fun o ↦ ?_
    cases o with
    | none => simp [hz]
    | some i =>
      exact le_max_of_le_right (le_ciSup_of_le (Finite.bddAbove_range _) i le_rfl)
  have hfin : ∀ v : FinitePlace K, v ∉ Sfin → ⨆ o, v (z o) = 1 := by
    intro v hv
    refine le_antisymm (ciSup_le fun o ↦ ?_) (hone v.1)
    cases o with
    | none => simp [hz]
    | some i => exact h v hv i
  have hlog : ∀ v : AbsoluteValue K ℝ, Real.log (⨆ o, v (z o)) ≤ log⁺ (⨆ i, v (x i)) := by
    intro v
    rw [Real.posLog_eq_log_max_one (Real.iSup_nonneg fun i ↦ v.nonneg _)]
    exact Real.log_le_log (by linarith [hone v]) (hle v)
  rw [logHeightAff_eq_log_mulHeightAff, mulHeightAff,
    mulHeight_eq_prod_of_forall_iSup_eq_one (optionElim_one_ne_zero x) hfin,
    Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ ↦ pow_ne_zero _ (by linarith [honeI w]))
      (Finset.prod_ne_zero_iff.2 fun v _ ↦ by linarith [honeF v]),
    Real.log_prod (fun w _ ↦ pow_ne_zero _ (by linarith [honeI w])),
    Real.log_prod (fun v _ ↦ by linarith [honeF v])]
  simp only [Real.log_pow]
  gcongr with w _ v _
  · exact hlog w.1
  · exact hlog v.1

/-- **Bombieri–Gubler, Theorem 7.2.6, the enlargement.** Every finite set of finite places is
contained in a finite `Sfin'` such that every nonzero point, of any finite dimension, has a
scalar multiple that is primitive for `Sfin'`. The enlargement makes the ring of
`Sfin'`-integers principal (Proposition 5.3.6, Layer 0.3). -/
theorem exists_finset_superset_forall_exists_iSup_eq_one (Sfin : Finset (FinitePlace K)) :
    ∃ Sfin' : Finset (FinitePlace K), Sfin ⊆ Sfin' ∧
      ∀ {ι : Type*} [Finite ι] (x : ι → K), x ≠ 0 →
        ∃ t : K, t ≠ 0 ∧ ∀ v : FinitePlace K, v ∉ Sfin' → ⨆ i, v ((t • x) i) = 1 := by
  classical
  obtain ⟨T, hST, hTfin, hTprin⟩ := exists_finite_superset_isPrincipalIdealRing
    ((Sfin.image FinitePlace.maximalIdeal : Finset _) : Set (HeightOneSpectrum (𝓞 K)))
    (Finset.finite_toSet _)
  refine ⟨hTfin.toFinset.image FinitePlace.mk, fun v hv ↦ ?_, fun {ι} _ x hx ↦ ?_⟩
  · refine Finset.mem_image.2 ⟨v.maximalIdeal, hTfin.mem_toFinset.2 (hST ?_),
      FinitePlace.mk_maximalIdeal v⟩
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hv)
  have : IsPrincipalIdealRing ↥(T.integer K) := hTprin
  obtain ⟨c, hc0, hprim⟩ := exists_isPrimitive_mul T hx
  refine ⟨c, hc0, fun v hv ↦ ?_⟩
  have hvT : v.maximalIdeal ∉ hTfin.toFinset := fun h ↦
    hv (Finset.mem_image.2 ⟨_, h, FinitePlace.mk_maximalIdeal v⟩)
  have h := iSup_mk_eq_one_of_isPrimitive hTfin.toFinset (by rwa [hTfin.coe_toFinset]) hvT
  simpa [FinitePlace.mk_maximalIdeal] using h

/-!
### Lemma 7.5.4
-/

omit [NumberField K] in
private theorem mul_posLog_le {m t B : ℝ} (hB : 0 ≤ B) (h : m * Real.log t ≤ B) :
    m * log⁺ t ≤ B := by
  change m * max 0 (Real.log t) ≤ B
  rcases le_total (Real.log t) 0 with ht | ht
  · rw [max_eq_left ht, mul_zero]; exact hB
  · rwa [max_eq_right ht]

/-- **Bombieri–Gubler, Lemma 7.5.4.** There is a constant `C`, depending only on `K` and `Sfin`,
such that every primitive point `x` has a multiple `u • x` by an `Sfin`-unit `u` whose affine
height exceeds the height of `x` by at most `C`. -/
theorem exists_forall_logHeightAff_smul_le (Sfin : Finset (FinitePlace K)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type*} [Finite ι] (x : ι → K), x ≠ 0 →
      (∀ v : FinitePlace K, v ∉ Sfin → ⨆ i, v (x i) = 1) →
      ∃ u : K, u ≠ 0 ∧ (∀ v : FinitePlace K, v ∉ Sfin → v u = 1) ∧
        logHeight x ≤ logHeightAff (u • x) ∧ logHeightAff (u • x) ≤ logHeight x + C := by
  obtain ⟨R, hR0, hR⟩ := exists_forall_abs_log_apply_sub_le Sfin
  refine ⟨R * (Fintype.card (InfinitePlace K) + Sfin.card), by positivity, ?_⟩
  intro ι _ x hx hprim
  have _i : Fintype ι := Fintype.ofFinite ι
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  have hpos : ∀ v : AbsoluteValue K ℝ, 0 < ⨆ i, v (x i) := fun v ↦
    lt_of_lt_of_le (v.pos hi₀) (le_ciSup_of_le (Finite.bddAbove_range _) i₀ le_rfl)
  set h : ℝ := logHeight x with hh
  have hh0 : 0 ≤ h := logHeight_nonneg x
  have hH : h = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (⨆ i, w (x i)) +
      ∑ v ∈ Sfin, Real.log (⨆ i, v (x i)) := by
    rw [hh, logHeight_eq_log_mulHeight, mulHeight_eq_prod_of_forall_iSup_eq_one hx hprim,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ ↦ pow_ne_zero _ (hpos w.1).ne')
        (Finset.prod_ne_zero_iff.2 fun v _ ↦ (hpos v.1).ne'),
      Real.log_prod (fun w _ ↦ pow_ne_zero _ (hpos w.1).ne'),
      Real.log_prod (fun v _ ↦ (hpos v.1).ne')]
    simp only [Real.log_pow]
  set D : ℝ := ∑ w : InfinitePlace K, (w.mult : ℝ) + Sfin.card with hD
  have hD0 : 0 < D := by
    have : (0 : ℝ) < ∑ w : InfinitePlace K, (w.mult : ℝ) :=
      Finset.sum_pos (fun w _ ↦ by exact_mod_cast w.mult_pos) Finset.univ_nonempty
    positivity
  set a : InfinitePlace K → ℝ := fun w ↦ w.mult / D * h - w.mult * Real.log (⨆ i, w (x i))
  set b : FinitePlace K → ℝ := fun v ↦ h / D - Real.log (⨆ i, v (x i))
  have hab : ∑ w, a w + ∑ v ∈ Sfin, b v = 0 := by
    simp only [a, b, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.sum_mul, ← Finset.sum_div]
    have : (∑ w : InfinitePlace K, (w.mult : ℝ)) / D * h + Sfin.card * (h / D) = h := by
      field_simp
      ring
    linarith
  obtain ⟨u, hu0, huS, hinf, hfin⟩ := hR a b hab
  refine ⟨u, hu0, huS, ?_, ?_⟩
  · rw [hh, ← logHeight_smul_eq_logHeight x hu0]
    exact logHeight_le_logHeightAff _
  have hsup : ∀ v : AbsoluteValue K ℝ, (⨆ i, v ((u • x) i)) = v u * ⨆ i, v (x i) := by
    intro v
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    exact (Real.mul_iSup_of_nonneg (v.nonneg u) _).symm
  have hsupI : ∀ w : InfinitePlace K, (⨆ i, w ((u • x) i)) = w u * ⨆ i, w (x i) :=
    fun w ↦ hsup w.1
  have hsupF : ∀ v : FinitePlace K, (⨆ i, v ((u • x) i)) = v u * ⨆ i, v (x i) :=
    fun v ↦ hsup v.1
  have hposI : ∀ w : InfinitePlace K, 0 < ⨆ i, w (x i) := fun w ↦ hpos w.1
  have hposF : ∀ v : FinitePlace K, 0 < ⨆ i, v (x i) := fun v ↦ hpos v.1
  have hint : ∀ v : FinitePlace K, v ∉ Sfin → ∀ i, v ((u • x) i) ≤ 1 := by
    intro v hv i
    rw [Pi.smul_apply, smul_eq_mul, map_mul, huS v hv, one_mul, ← hprim v hv]
    exact le_ciSup_of_le (Finite.bddAbove_range _) i le_rfl
  refine (logHeightAff_le_sum_posLog hint).trans ?_
  have hI : ∀ w : InfinitePlace K, (w.mult : ℝ) * log⁺ (⨆ i, w ((u • x) i)) ≤
      w.mult / D * h + R := by
    intro w
    refine mul_posLog_le (by positivity) ?_
    rw [hsupI w]
    have hw := hinf w
    rw [abs_le] at hw
    have : Real.log (w u * ⨆ i, w (x i)) = Real.log (w u) + Real.log (⨆ i, w (x i)) :=
      Real.log_mul (w.pos_iff.2 hu0).ne' (hposI w).ne'
    rw [this]
    simp only [a] at hw
    linarith
  have hF : ∀ v ∈ Sfin, log⁺ (⨆ i, v ((u • x) i)) ≤ h / D + R := by
    intro v hv
    have := mul_posLog_le (m := 1) (by positivity) (t := ⨆ i, v ((u • x) i))
      (B := h / D + R) ?_
    · simpa using this
    rw [hsupF v, one_mul]
    have hw := hfin v hv
    rw [abs_le] at hw
    have : Real.log (v u * ⨆ i, v (x i)) = Real.log (v u) + Real.log (⨆ i, v (x i)) :=
      Real.log_mul (FinitePlace.pos_iff.2 hu0).ne' (hposF v).ne'
    rw [this]
    simp only [b] at hw
    linarith
  calc ∑ w : InfinitePlace K, (w.mult : ℝ) * log⁺ (⨆ i, w ((u • x) i)) +
        ∑ v ∈ Sfin, log⁺ (⨆ i, v ((u • x) i))
      ≤ ∑ w : InfinitePlace K, ((w.mult : ℝ) / D * h + R) + ∑ v ∈ Sfin, (h / D + R) :=
        add_le_add (Finset.sum_le_sum fun w _ ↦ hI w) (Finset.sum_le_sum hF)
    _ = h + R * (Fintype.card (InfinitePlace K) + Sfin.card) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        rw [← Finset.sum_mul, ← Finset.sum_div]
        have : (∑ w : InfinitePlace K, (w.mult : ℝ)) / D * h + Sfin.card * (h / D) = h := by
          field_simp
          ring
        linarith

/-!
### Corollary 7.5.5
-/

/-- **The fundamental inequality at one infinite place**, in the form of Bombieri–Gubler's
(7.19): the weighted logarithm of the value of a nonzero number at one place is at most its
height in absolute value. -/
theorem InfinitePlace.abs_mult_mul_log_le_logHeight₁ (w : InfinitePlace K) {α : K} (hα : α ≠ 0) :
    |(w.mult : ℝ) * Real.log (w α)| ≤ logHeight₁ α := by
  have key : ∀ β : K, β ≠ 0 → (w.mult : ℝ) * Real.log (w β) ≤ logHeight₁ β := by
    intro β hβ
    have h := prod_apply_le_mulHeight₁ {w} ∅ hβ
    simp only [Finset.prod_singleton, Finset.prod_empty, mul_one] at h
    rw [logHeight₁_eq_log_mulHeight₁, ← Real.log_pow]
    exact Real.log_le_log (pow_pos (w.pos_iff.2 hβ) _) h
  rw [abs_le]
  refine ⟨?_, key α hα⟩
  have h := key α⁻¹ (inv_ne_zero hα)
  rw [map_inv₀, Real.log_inv, logHeight₁_inv] at h
  linarith

/-- **The fundamental inequality at one finite place**, in the form of Bombieri–Gubler's
(7.19). -/
theorem FinitePlace.abs_log_le_logHeight₁ (v : FinitePlace K) {α : K} (hα : α ≠ 0) :
    |Real.log (v α)| ≤ logHeight₁ α := by
  have key : ∀ β : K, β ≠ 0 → Real.log (v β) ≤ logHeight₁ β := by
    intro β hβ
    have h := prod_apply_le_mulHeight₁ ∅ {v} hβ
    simp only [Finset.prod_singleton, Finset.prod_empty, one_mul] at h
    rw [logHeight₁_eq_log_mulHeight₁]
    exact Real.log_le_log (FinitePlace.pos_iff.2 hβ) h
  rw [abs_le]
  refine ⟨?_, key α hα⟩
  have h := key α⁻¹ (inv_ne_zero hα)
  rw [map_inv₀, Real.log_inv, logHeight₁_inv] at h
  linarith

omit [NumberField K] in
/-- A form on `Kⁱ` is the sum of its coefficients times the coordinates, the coefficients being
its values at `Pi.basisFun K ι j`. -/
theorem _root_.LinearMap.apply_eq_sum_mul_basisFun [Fintype ι] (l : (ι → K) →ₗ[K] K)
    (y : ι → K) : l y = ∑ j, l (Pi.basisFun K ι j) * y j := by
  conv_lhs => rw [← (Pi.basisFun K ι).sum_repr y]
  simp [map_sum, mul_comm]

/-- **Bombieri–Gubler, Corollary 7.5.5.** For any forms `L v i` there is a constant `C` such that
every primitive point `x` has a multiple `u • x` by an `Sfin`-unit whose form values at the
infinite places and the places of `Sfin` have height at most `h(x) + C`. With the fundamental
inequality at one place this is the book's (7.19). -/
theorem exists_forall_logHeight₁_apply_smul_le [Finite ι] (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Module.Dual K (ι → K)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ι → K, x ≠ 0 →
      (∀ v : FinitePlace K, v ∉ Sfin → ⨆ i, v (x i) = 1) →
      ∃ u : K, u ≠ 0 ∧ (∀ v : FinitePlace K, v ∉ Sfin → v u = 1) ∧
        (∀ (w : InfinitePlace K) (i : ι), logHeight₁ (L w.1 i (u • x)) ≤ logHeight x + C) ∧
        ∀ v ∈ Sfin, ∀ i : ι, logHeight₁ (L v.1 i (u • x)) ≤ logHeight x + C := by
  let _i : Fintype ι := Fintype.ofFinite ι
  obtain ⟨C₀, hC₀, h₀⟩ := exists_forall_logHeightAff_smul_le Sfin
  set A : ℝ := ∑ w : InfinitePlace K, ∑ i, logHeightAff (fun j ↦ L w.1 i (Pi.basisFun K ι j)) +
    ∑ v ∈ Sfin, ∑ i, logHeightAff (fun j ↦ L v.1 i (Pi.basisFun K ι j)) with hA
  have hA0 : ∀ l : Module.Dual K (ι → K), 0 ≤ logHeightAff (fun j ↦ l (Pi.basisFun K ι j)) :=
    fun l ↦ logHeightAff_nonneg _
  have hAI : ∀ (w : InfinitePlace K) i, logHeightAff (fun j ↦ L w.1 i (Pi.basisFun K ι j)) ≤ A := by
    intro w i
    refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun v _ ↦
      Finset.sum_nonneg fun i _ ↦ hA0 _))
    refine le_trans ?_ (Finset.single_le_sum (fun w _ ↦ Finset.sum_nonneg fun i _ ↦ hA0 _)
      (Finset.mem_univ w))
    exact Finset.single_le_sum (fun i _ ↦ hA0 _) (Finset.mem_univ i)
  have hAF : ∀ v ∈ Sfin, ∀ i, logHeightAff (fun j ↦ L v.1 i (Pi.basisFun K ι j)) ≤ A := by
    intro v hv i
    refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg fun w _ ↦
      Finset.sum_nonneg fun i _ ↦ hA0 _))
    refine le_trans ?_ (Finset.single_le_sum (fun v _ ↦ Finset.sum_nonneg fun i _ ↦ hA0 _) hv)
    exact Finset.single_le_sum (fun i _ ↦ hA0 _) (Finset.mem_univ i)
  have hA00 : 0 ≤ A := add_nonneg (Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun i _ ↦ hA0 _)
    (Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun i _ ↦ hA0 _)
  set B : ℝ := totalWeight K * Real.log (Fintype.card ι) with hB
  have hB0 : 0 ≤ B := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp [hB]
    · exact mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))
  refine ⟨B + A + C₀, by positivity, fun x hx hprim ↦ ?_⟩
  have hι : Nonempty ι := by
    obtain ⟨i, -⟩ := Function.ne_iff.mp hx
    exact ⟨i⟩
  obtain ⟨u, hu0, huS, -, hle⟩ := h₀ x hx hprim
  have key : ∀ l : Module.Dual K (ι → K), logHeightAff (fun j ↦ l (Pi.basisFun K ι j)) ≤ A →
      logHeight₁ (l (u • x)) ≤ logHeight x + (B + A + C₀) := by
    intro l hl
    rw [LinearMap.apply_eq_sum_mul_basisFun]
    have h := logHeight₁_sum_mul_le (fun j ↦ l (Pi.basisFun K ι j)) (u • x)
    rw [Nat.card_eq_fintype_card] at h
    linarith
  exact ⟨u, hu0, huS, fun w i ↦ key _ (hAI w i), fun v hv i ↦ key _ (hAF v hv i)⟩

end NumberField

section Tests

open NumberField

/-- Away from the `2`-adic place, `2` is a unit of `ℚ`. -/
private theorem Rat.finitePlace_apply_two_of_ne {v : FinitePlace ℚ}
    (hv : v ≠ Rat.finitePlace (⟨2, Nat.prime_two⟩ : Nat.Primes)) : v 2 = 1 := by
  obtain ⟨q, hq, hvq⟩ := Rat.exists_prime_padic_eq v
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact hv (Subtype.ext (hvq.trans (Rat.finitePlace_val ⟨2, Nat.prime_two⟩).symm))
  rw [FinitePlace.coe_apply, hvq, AbsoluteValue.padic_eq_padicNorm]
  have : padicNorm q (2 : ℕ) = 1 := (padicNorm.nat_eq_one_iff 2).2 fun h ↦
    hq2 ((Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).1 h)
  exact_mod_cast this

/-- **Rejection: Lemma 7.5.4 needs the unit.** Over `ℚ` with `S₀` the `2`-adic place, the
one-point tuple `(2 ^ k)` is primitive, of projective height `1` and of affine height `2 ^ k`: no
constant bounds the affine height of a primitive point by its height without the multiple
`u • x`, here `u = 2 ^ (-k)`. -/
example (C : ℝ) : ∃ x : Fin 1 → ℚ, x ≠ 0 ∧
    (∀ v : FinitePlace ℚ,
      v ∉ ({Rat.finitePlace (⟨2, Nat.prime_two⟩ : Nat.Primes)} : Finset (FinitePlace ℚ)) →
      ⨆ i, v (x i) = 1) ∧
    Height.logHeight x + C < Height.logHeightAff x := by
  obtain ⟨k, hk⟩ := exists_nat_gt (C / Real.log 2)
  refine ⟨![((2 ^ k : ℕ) : ℚ)], by simp, fun v hv ↦ ?_, ?_⟩
  · rw [ciSup_unique]
    have h2 := Rat.finitePlace_apply_two_of_ne (Finset.notMem_singleton.1 hv)
    simp [map_pow, h2]
  · rw [Height.logHeight_eq_zero_of_subsingleton, Height.logHeightAff_fin_one,
      Rat.logHeight₁_natCast, Nat.cast_pow, Real.log_pow, zero_add]
    have := (div_lt_iff₀ (Real.log_pos one_lt_two)).1 hk
    push_cast
    linarith

/-- **Rejection: the height identity needs primitivity.** Over `ℚ` with `S₀ = ∅`, the point
`(2, 2)` has height `1`, while the product of its local sup norms over the infinite places and
`S₀` is `2`: the `2`-adic place, where the point is not primitive, is missing. -/
example : Height.mulHeight (![2, 2] : Fin 2 → ℚ) <
    (∏ w : InfinitePlace ℚ, (⨆ i, w ((![2, 2] : Fin 2 → ℚ) i)) ^ w.mult) *
      ∏ v ∈ (∅ : Finset (FinitePlace ℚ)), ⨆ i, v ((![2, 2] : Fin 2 → ℚ) i) := by
  have h1 : (![2, 2] : Fin 2 → ℚ) = (2 : ℚ) • (1 : Fin 2 → ℚ) := by
    ext i; fin_cases i <;> simp
  have h2 : ∀ w : InfinitePlace ℚ, (⨆ i, w ((![2, 2] : Fin 2 → ℚ) i)) = 2 := by
    intro w
    have hw : ∀ i : Fin 2, w ((![2, 2] : Fin 2 → ℚ) i) = 2 := by
      intro i
      rw [Subsingleton.elim w Rat.infinitePlace]
      fin_cases i <;> simp [Rat.infinitePlace_apply]
    simp only [hw, ciSup_const]
  rw [h1, Height.mulHeight_smul_eq_mulHeight _ two_ne_zero, Height.mulHeight_one, ← h1,
    Finset.prod_empty, mul_one]
  simp only [h2]
  rw [Fintype.prod_subsingleton _ Rat.infinitePlace]
  exact one_lt_pow₀ one_lt_two Rat.infinitePlace.mult_ne_zero

/-- **Conformance: (7.19) is sharp.** At the `2`-adic place of `ℚ`, `|log |2|₂| = log H(2)`. -/
example : |Real.log (Rat.finitePlace (⟨2, Nat.prime_two⟩ : Nat.Primes) 2)| =
    Height.logHeight₁ (2 : ℚ) := by
  have hv : Rat.finitePlace (⟨2, Nat.prime_two⟩ : Nat.Primes) (2 : ℚ) =
      ((padicNorm 2 (2 : ℚ) : ℚ) : ℝ) := Rat.finitePlace_apply _ 2
  rw [hv]
  have h1 : padicNorm 2 (2 : ℚ) = 2⁻¹ := by
    have := padicNorm.padicNorm_p_of_prime (p := 2)
    exact_mod_cast this
  have h2 : Height.logHeight₁ (2 : ℚ) = Real.log 2 := by
    have := Rat.logHeight₁_natCast 2
    exact_mod_cast this
  rw [h1, h2]
  push_cast
  rw [Real.log_inv, abs_neg, abs_of_pos (Real.log_pos one_lt_two)]

end Tests

end
end Upstream89

-- Upstream file DiophantineApproximation/SubspaceReduction.lean
section Upstream90
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.


/-!
# The reduction of the Subspace Theorem to approximation domains

For a number field `K`, finite sets `Sinf` of infinite and `Sfin` of finite places, forms
`L v i` on `Kⁱ` with coefficients in `K` and `ε > 0`, every point `x ≠ 0` with

```text
approxProd Sinf Sfin L x ≤ H(x) ^ (-#ι - ε)
```

and large height either lies on the kernel of one of the forms or has a scalar multiple in
`approxDomain Sfin' L' c (H(x))` for one of **finitely many** exponent systems `c`, each of weight
at most `-ε/2` — Bombieri–Gubler's 7.5.6. Here `Sfin' ⊇ Sfin` is the enlargement of Theorem 7.2.6
(`UnitNormalization.lean`) and `L'` agrees with `L` on `Sinf` and `Sfin` and is the coordinate
forms at the added places, infinite and finite, whose local factor is at most `1`, so the
inequality survives. This is Layer 5.1 read as a whole: Layer 6.2 is Layer 6.1 applied to each of
the finitely many `c`, plus the kernels, plus Northcott for the small heights.

The exponents are read off the point: `c v i` is `log v (L v i y) / log H(x)` rounded up to the
grid `ℤ / N`, `y` the normalized multiple of Lemma 7.5.4; by Corollary 7.5.5 they lie in
`[-2, 2]` once `log H(x)` exceeds the constant, so they lie in a finite set, and the weight is at
most `log (approxProd y · H(x) ^ #ι) / log H(x) + #ι D / N ≤ -ε + ε / 2`, with `D` the number of
places counted with multiplicity.

## Main results

* `NumberField.approxProd_le_approxProd_of_subset`: enlarging the places, with forms whose local
  factor is at most `1` at the new ones, can only decrease the central quantity;
  `NumberField.prod_proj_div_iSup_le_one`: the coordinate forms are such forms.
* `NumberField.exists_finset_superset_forall_approxProd_le`: the prologue of the proof — every
  infinite place and enough finite places for primitive multiples, with the coordinate forms.
* `NumberField.log_approxProd_eq`: the central quantity at a primitive point.
* `NumberField.exists_finset_forall_exists_smul_mem_approxDomain`: Bombieri–Gubler 7.5.6.
* `NumberField.exists_forall_approxProd_le_imp`: the three together.

## Implementation notes

⚠ **The classes are cells of a cube, not of the simplex, and Layer 3.1 is not reused.** Roth's
approximation classes (Layer 3.1) index the points of the unit simplex, because in Roth's theorem
every local factor is at most `1`. Here the exponents `log v (L v i y) / log H(x)` have both
signs, and all that bounds them is Corollary 7.5.5; the classes are the cells of edge `1/N` of
the cube `[-2, 2]`, as in the book, and the count is the finiteness of a set of functions with
finite support and values in a finite grid. Nor is the book's pigeonhole needed: the statement is
parametric in `x`, not along an infinite sequence of solutions.

⚠ **The exponents live on `AbsoluteValue K ℝ`, so finitely many of them must vanish off the
places.** An exponent system is a function of an absolute value, and those of the classes are `0`
away from the infinite places and `Sfin`; that is what makes the set of them finite.

⚠ **A level `Q₀` is part of the statement.** The weight bound is `-ε + log C / log Q + #ι D / N`
and the exponents lie in `[-2, 2]` only for `log Q ≥ C`, so small heights are excluded; Layer 6.2
disposes of them by Northcott.

⚠ **The kernels are not avoided.** A point on the kernel of `L' v i` meets that condition of a
domain at every exponent, and could be given a very negative one, but no bound on the remaining
exponents follows from `approxProd = 0`; the book removes those points, and so does this statement.

⚠ **`approxProd` is taken with `F = K` and `w = id`**, and the prologue needs
`AbsoluteValue.liesOver_self`, which Mathlib does not state.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Theorem 7.2.6 and 7.5.6.

This is Layer 5.1 (second half) of the `DiophantineApproximation` roadmap.
-/

section

open Height Module

namespace AbsoluteValue

variable {K : Type*} [Field K]

/-- Every absolute value lies over itself, along the identity of `K`. -/
theorem liesOver_self (v : AbsoluteValue K ℝ) : v.LiesOver v :=
  ⟨AbsoluteValue.ext fun _ ↦ rfl⟩

end AbsoluteValue

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

/-!
### Enlarging the places
-/

/-- An infinite place and a finite place are different absolute values: `|2| = 2` at the first
and `|2| ≤ 1` at the second. -/
private theorem InfinitePlace.coe_ne_coe (w : InfinitePlace K) (v : FinitePlace K) :
    w.1 ≠ v.1 := by
  intro h
  have h2 := FinitePlace.add_le v 1 1
  change v.1 (1 + 1) ≤ max (v.1 1) (v.1 1) at h2
  have h3 : w.1 (1 + 1) = 2 := by
    have := w.map_natCast 2
    rw [Nat.cast_ofNat, Nat.cast_ofNat] at this
    rw [one_add_one_eq_two]
    exact this
  rw [← h, h3, map_one, max_self] at h2
  norm_num at h2

omit [NumberField K] in
/-- The coordinate forms are linearly independent. -/
theorem linearIndependent_proj [Finite ι] :
    LinearIndependent K fun i : ι ↦ (LinearMap.proj i : Dual K (ι → K)) := by
  let _i : Fintype ι := Fintype.ofFinite ι
  classical
  refine linearIndependent_iff'.2 fun s g hg i hi ↦ ?_
  have := congrArg (fun f : Dual K (ι → K) ↦ f (Pi.single i 1)) hg
  simpa [Finset.sum_apply, Pi.single_apply, hi] using this

variable {F : Type*} [Field F] [Algebra K F]

omit [NumberField K] in
/-- **The local factor of the coordinate forms is at most `1`.** -/
theorem prod_proj_div_iSup_le_one [Fintype ι] (W : AbsoluteValue F ℝ)
    (v : AbsoluteValue K ℝ) [W.LiesOver v] (x : ι → K) :
    ∏ i, W ((LinearMap.proj i : Dual F (ι → F)) fun j ↦ algebraMap K F (x j)) /
      ⨆ j, v (x j) ≤ 1 := by
  refine Finset.prod_le_one₀ (fun i _ ↦ div_nonneg (W.nonneg _)
    (Real.iSup_nonneg fun j ↦ v.nonneg _)) fun i _ ↦ ?_
  rw [LinearMap.proj_apply, AbsoluteValue.apply_algebraMap_of_liesOver (v := v) W]
  exact div_le_one_of_le₀ (le_ciSup_of_le (Finite.bddAbove_range _) i le_rfl)
    (Real.iSup_nonneg fun j ↦ v.nonneg _)

/-- **Enlarging the places can only decrease the central quantity**, if the forms at the new
places have local factor at most `1` and those at the old places are unchanged. -/
theorem approxProd_le_approxProd_of_subset [Fintype ι] {Sinf Sinf' : Finset (InfinitePlace K)}
    {Sfin Sfin' : Finset (FinitePlace K)} (hinf : Sinf ⊆ Sinf') (hfin : Sfin ⊆ Sfin')
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ) {L L' : AbsoluteValue K ℝ → ι → Dual F (ι → F)}
    (hLinf : ∀ v ∈ Sinf, L' v.1 = L v.1) (hLfin : ∀ v ∈ Sfin, L' v.1 = L v.1) (x : ι → K)
    (hnewInf : ∀ v ∈ Sinf', v ∉ Sinf →
      ∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) ≤ 1)
    (hnewFin : ∀ v ∈ Sfin', v ∉ Sfin →
      ∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) ≤ 1) :
    approxProd Sinf' Sfin' w L' x ≤ approxProd Sinf Sfin w L x := by
  classical
  have hfac : ∀ (v : AbsoluteValue K ℝ) (M : ι → Dual F (ι → F)),
      (0 : ℝ) ≤ ∏ i, w v (M i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) := fun v M ↦
    Finset.prod_nonneg fun i _ ↦ div_nonneg (AbsoluteValue.nonneg _ _)
      (Real.iSup_nonneg fun j ↦ v.nonneg _)
  have e1 : ∏ v ∈ Sinf, (∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) /
      ⨆ j, v (x j)) ^ v.mult = ∏ v ∈ Sinf, (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) /
      ⨆ j, v (x j)) ^ v.mult := Finset.prod_congr rfl fun v hv ↦ by rw [hLinf v hv]
  have e2 : ∏ v ∈ Sfin, ∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) =
      ∏ v ∈ Sfin, ∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) :=
    Finset.prod_congr rfl fun v hv ↦ by rw [hLfin v hv]
  unfold approxProd
  rw [← Finset.prod_sdiff hinf, ← Finset.prod_sdiff hfin, e1, e2]
  have h1 : ∏ v ∈ Sinf' \ Sinf,
      (∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j)) ^ v.mult ≤ 1 :=
    Finset.prod_le_one₀ (fun v _ ↦ pow_nonneg (hfac _ _) _) fun v hv ↦
      pow_le_one₀ (hfac _ _) (hnewInf v (Finset.mem_sdiff.1 hv).1 (Finset.mem_sdiff.1 hv).2)
  have h2 : ∏ v ∈ Sfin' \ Sfin,
      ∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) ≤ 1 :=
    Finset.prod_le_one₀ (fun v _ ↦ hfac _ _) fun v hv ↦
      hnewFin v (Finset.mem_sdiff.1 hv).1 (Finset.mem_sdiff.1 hv).2
  have h3 : 0 ≤ ∏ v ∈ Sinf, (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) /
      ⨆ j, v (x j)) ^ v.mult := Finset.prod_nonneg fun v _ ↦ pow_nonneg (hfac _ _) _
  have h4 : 0 ≤ ∏ v ∈ Sfin, ∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) /
      ⨆ j, v (x j) := Finset.prod_nonneg fun v _ ↦ hfac _ _
  calc _ ≤ (1 * ∏ v ∈ Sinf, (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) /
        ⨆ j, v (x j)) ^ v.mult) * (1 * ∏ v ∈ Sfin, ∏ i, w v.1 (L v.1 i fun j ↦
          algebraMap K F (x j)) / ⨆ j, v (x j)) := by
        gcongr
        · exact mul_nonneg (Finset.prod_nonneg fun v _ ↦ hfac _ _) h4
    _ = _ := by rw [one_mul, one_mul]

/-- **The prologue of the Subspace Theorem** (Bombieri–Gubler, Theorem 7.2.6 and the opening of
7.5.3): every infinite place and enough finite places that every point has a primitive
multiple, with the coordinate forms at the added places. The forms are independent at every
place of the enlarged sets, agree with the given ones at the given places, and the central
quantity can only decrease. -/
theorem exists_finset_superset_forall_approxProd_le [Fintype ι]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (hLInf : ∀ v ∈ Sinf, LinearIndependent K (L v.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) :
    ∃ Sfin' : Finset (FinitePlace K), Sfin ⊆ Sfin' ∧
      (∀ x : ι → K, x ≠ 0 → ∃ t : K, t ≠ 0 ∧
        ∀ v : FinitePlace K, v ∉ Sfin' → ⨆ i, v ((t • x) i) = 1) ∧
      ∃ L' : AbsoluteValue K ℝ → ι → Dual K (ι → K),
        (∀ v ∈ Sinf, L' v.1 = L v.1) ∧ (∀ v ∈ Sfin, L' v.1 = L v.1) ∧
        (∀ w : InfinitePlace K, LinearIndependent K (L' w.1)) ∧
        (∀ v ∈ Sfin', LinearIndependent K (L' v.1)) ∧
        ∀ x : ι → K,
          approxProd Finset.univ Sfin' (fun v ↦ v) L' x ≤ approxProd Sinf Sfin (fun v ↦ v) L x := by
  classical
  obtain ⟨Sfin', hsub, hprim⟩ := exists_finset_superset_forall_exists_iSup_eq_one Sfin
  set P : Set (AbsoluteValue K ℝ) := (fun w : InfinitePlace K ↦ w.1) '' (Sinf : Set _) ∪
    (fun v : FinitePlace K ↦ v.1) '' (Sfin : Set _) with hP
  set L' : AbsoluteValue K ℝ → ι → Dual K (ι → K) := fun v ↦
    if v ∈ P then L v else fun i ↦ LinearMap.proj i with hL'
  have hPI : ∀ w : InfinitePlace K, w.1 ∈ P ↔ w ∈ Sinf := by
    intro w
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨w, h, rfl⟩⟩
    rcases h with ⟨w', hw', h⟩ | ⟨v, -, h⟩
    · rwa [← Subtype.ext h]
    · exact absurd h.symm (InfinitePlace.coe_ne_coe w v)
  have hPF : ∀ v : FinitePlace K, v.1 ∈ P ↔ v ∈ Sfin := by
    intro v
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨v, h, rfl⟩⟩
    rcases h with ⟨w, -, h⟩ | ⟨v', hv', h⟩
    · exact absurd h (InfinitePlace.coe_ne_coe w v)
    · rwa [← Subtype.ext h]
  have hL'I : ∀ w : InfinitePlace K, L' w.1 = if w ∈ Sinf then L w.1 else
      fun i ↦ LinearMap.proj i := fun w ↦ by simp only [hL', hPI]
  have hL'F : ∀ v : FinitePlace K, L' v.1 = if v ∈ Sfin then L v.1 else
      fun i ↦ LinearMap.proj i := fun v ↦ by simp only [hL', hPF]
  refine ⟨Sfin', hsub, fun x hx ↦ hprim x hx, L', fun v hv ↦ by simp [hL'I, hv],
    fun v hv ↦ by simp [hL'F, hv], fun w ↦ ?_, fun v _ ↦ ?_, fun x ↦ ?_⟩
  · rw [hL'I]
    split_ifs with hw
    · exact hLInf w hw
    · exact linearIndependent_proj
  · rw [hL'F]
    split_ifs with hv
    · exact hLFin v hv
    · exact linearIndependent_proj
  · refine approxProd_le_approxProd_of_subset (Finset.subset_univ _) hsub _
      (fun v hv ↦ by simp [hL'I, hv]) (fun v hv ↦ by simp [hL'F, hv]) x
      (fun v _ hv ↦ ?_) (fun v _ hv ↦ ?_)
    · have := AbsoluteValue.liesOver_self v.1
      simp only [hL'I, hv, ↓reduceIte]
      exact prod_proj_div_iSup_le_one (F := K) _ v.1 x
    · have := AbsoluteValue.liesOver_self v.1
      simp only [hL'F, hv, ↓reduceIte]
      exact prod_proj_div_iSup_le_one (F := K) _ v.1 x

/-!
### The central quantity at a primitive point
-/

omit [NumberField K] in
private theorem log_prod_div_eq {W V κ : Type*} [Fintype W] [Fintype κ] (S : Finset V)
    (m : W → ℕ) (a : W → κ → ℝ) (s : W → ℝ) (b : V → κ → ℝ) (t : V → ℝ)
    (ha : ∀ w i, 0 < a w i) (hs : ∀ w, 0 < s w) (hb : ∀ v ∈ S, ∀ i, 0 < b v i)
    (ht : ∀ v ∈ S, 0 < t v) :
    Real.log ((∏ w, (∏ i, a w i / s w) ^ m w) * ∏ v ∈ S, ∏ i, b v i / t v) =
      (∑ w, (m w : ℝ) * ∑ i, Real.log (a w i) + ∑ v ∈ S, ∑ i, Real.log (b v i)) -
        Fintype.card κ * (∑ w, (m w : ℝ) * Real.log (s w) + ∑ v ∈ S, Real.log (t v)) := by
  have hfa : ∀ w, 0 < ∏ i, a w i / s w := fun w ↦
    Finset.prod_pos fun i _ ↦ div_pos (ha w i) (hs w)
  have hfb : ∀ v ∈ S, 0 < ∏ i, b v i / t v := fun v hv ↦
    Finset.prod_pos fun i _ ↦ div_pos (hb v hv i) (ht v hv)
  rw [Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ ↦ pow_ne_zero _ (hfa w).ne')
      (Finset.prod_ne_zero_iff.2 fun v hv ↦ (hfb v hv).ne'),
    Real.log_prod (fun w _ ↦ pow_ne_zero _ (hfa w).ne'),
    Real.log_prod (fun v hv ↦ (hfb v hv).ne')]
  have e1 : ∀ w, Real.log ((∏ i, a w i / s w) ^ m w) =
      m w * ∑ i, Real.log (a w i) - Fintype.card κ * (m w * Real.log (s w)) := by
    intro w
    rw [Real.log_pow, Real.log_prod fun i _ ↦ (div_pos (ha w i) (hs w)).ne']
    simp only [Real.log_div (ha w _).ne' (hs w).ne', Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  have e2 : ∀ v ∈ S, Real.log (∏ i, b v i / t v) =
      ∑ i, Real.log (b v i) - Fintype.card κ * Real.log (t v) := by
    intro v hv
    rw [Real.log_prod fun i _ ↦ (div_pos (hb v hv i) (ht v hv)).ne']
    simp only [Real.log_div (hb v hv _).ne' (ht v hv).ne', Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun w _ ↦ e1 w, Finset.sum_congr rfl e2, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- The central quantity with coefficients in `K`, written out. -/
theorem approxProd_univ_self_eq [Fintype ι] (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (y : ι → K) :
    approxProd Finset.univ Sfin (fun v ↦ v) L y =
      (∏ w : InfinitePlace K, (∏ i, w (L w.1 i y) / ⨆ j, w (y j)) ^ w.mult) *
        ∏ v ∈ Sfin, ∏ i, v (L v.1 i y) / ⨆ j, v (y j) := by
  simp only [approxProd, Algebra.algebraMap_self, RingHom.id_apply]
  rfl

/-- The central quantity is positive at a nonzero point where no form vanishes. -/
theorem approxProd_univ_self_pos [Fintype ι] {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {y : ι → K} (hy : y ≠ 0)
    (hLI : ∀ (w : InfinitePlace K) i, L w.1 i y ≠ 0) (hLF : ∀ v ∈ Sfin, ∀ i, L v.1 i y ≠ 0) :
    0 < approxProd Finset.univ Sfin (fun v ↦ v) L y := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.mp hy
  have hpos : ∀ v : AbsoluteValue K ℝ, 0 < ⨆ i, v (y i) := fun v ↦
    lt_of_lt_of_le (v.pos hi₀) (le_ciSup_of_le (Finite.bddAbove_range _) i₀ le_rfl)
  rw [approxProd_univ_self_eq]
  refine mul_pos (Finset.prod_pos fun w _ ↦ pow_pos (Finset.prod_pos fun i _ ↦
    div_pos (w.pos_iff.2 (hLI w i)) (hpos w.1)) _) (Finset.prod_pos fun v hv ↦
    Finset.prod_pos fun i _ ↦ div_pos (FinitePlace.pos_iff.2 (hLF v hv i)) (hpos v.1))

/-- **The central quantity at a primitive point**: its logarithm is the weighted sum of the
logarithms of the form values, minus `#ι` times the height, the height being the product of the
local sup norms over the places (`NumberField.mulHeight_eq_prod_of_forall_iSup_eq_one`). -/
theorem log_approxProd_eq [Fintype ι] {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {y : ι → K} (hy : y ≠ 0)
    (hprim : ∀ v : FinitePlace K, v ∉ Sfin → ⨆ i, v (y i) = 1)
    (hLI : ∀ (w : InfinitePlace K) i, L w.1 i y ≠ 0) (hLF : ∀ v ∈ Sfin, ∀ i, L v.1 i y ≠ 0) :
    Real.log (approxProd Finset.univ Sfin (fun v ↦ v) L y) =
      (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L w.1 i y)) +
        ∑ v ∈ Sfin, ∑ i, Real.log (v (L v.1 i y))) - Fintype.card ι * logHeight y := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.mp hy
  have hpos : ∀ v : AbsoluteValue K ℝ, 0 < ⨆ i, v (y i) := fun v ↦
    lt_of_lt_of_le (v.pos hi₀) (le_ciSup_of_le (Finite.bddAbove_range _) i₀ le_rfl)
  have hposI : ∀ w : InfinitePlace K, 0 < ⨆ i, w (y i) := fun w ↦ hpos w.1
  have hposF : ∀ v : FinitePlace K, 0 < ⨆ i, v (y i) := fun v ↦ hpos v.1
  have hH : logHeight y = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (⨆ i, w (y i)) +
      ∑ v ∈ Sfin, Real.log (⨆ i, v (y i)) := by
    rw [logHeight_eq_log_mulHeight, mulHeight_eq_prod_of_forall_iSup_eq_one hy hprim,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ ↦ pow_ne_zero _ (hposI w).ne')
        (Finset.prod_ne_zero_iff.2 fun v _ ↦ (hposF v).ne'),
      Real.log_prod (fun w _ ↦ pow_ne_zero _ (hposI w).ne'),
      Real.log_prod (fun v _ ↦ (hposF v).ne')]
    simp only [Real.log_pow]
  rw [approxProd_univ_self_eq, hH]
  exact log_prod_div_eq (W := InfinitePlace K) (V := FinitePlace K) (κ := ι) Sfin
    (fun w : InfinitePlace K ↦ w.mult) (fun (w : InfinitePlace K) (i : ι) ↦ w (L w.1 i y))
    (fun w : InfinitePlace K ↦ ⨆ j, w (y j)) (fun (v : FinitePlace K) (i : ι) ↦ v (L v.1 i y))
    (fun v : FinitePlace K ↦ ⨆ j, v (y j)) (fun w i ↦ w.pos_iff.2 (hLI w i)) hposI
    (fun v hv i ↦ FinitePlace.pos_iff.2 (hLF v hv i)) (fun v _ ↦ hposF v)

/-!
### The approximation classes
-/

omit [NumberField K] in
private theorem finite_setOf_forall_notMem_eq_zero {α κ : Type*} [Finite κ] {P : Set α}
    (hP : P.Finite) (G : Finset ℝ) :
    {c : α → κ → ℝ | (∀ v ∉ P, ∀ i, c v i = 0) ∧ ∀ v ∈ P, ∀ i, c v i ∈ G}.Finite := by
  have : Finite P := hP.to_subtype
  refine Set.Finite.of_finite_image (f := fun c (v : P) (i : κ) ↦ c v i) ?_ ?_
  · refine (Set.Finite.pi (t := fun _ : P ↦ Set.univ.pi fun _ : κ ↦ (G : Set ℝ))
      fun v ↦ Set.Finite.pi fun i ↦ G.finite_toSet).subset ?_
    rintro _ ⟨c, ⟨-, hc⟩, rfl⟩
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe]
    exact fun v i ↦ hc v v.2 i
  · intro c hc c' hc' h
    funext v i
    by_cases hv : v ∈ P
    · exact congrFun (congrFun h ⟨v, hv⟩) i
    · rw [hc.1 v hv i, hc'.1 v hv i]

omit [NumberField K] in
private theorem rpow_div_log_eq {Q a : ℝ} (hQ : 1 < Q) (ha : 0 < a) :
    Q ^ (Real.log a / Real.log Q) = a := by
  rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ (Real.log_pos hQ).ne',
    Real.exp_log ha]

/-- **Bombieri–Gubler, 7.5.6: the approximation classes.** If every point has a primitive
multiple for `Sfin`, then for `ε > 0` there are finitely many exponent systems `c`, each of weight
at most `-ε / 2`, and a level `Q₀`, such that every `x ≠ 0` of height at least `Q₀` with no
vanishing form and `approxProd ≤ H(x) ^ (-#ι - ε)` has a scalar multiple in the approximation
domain `approxDomain Sfin L c (H(x))` of one of them. No independence of the forms is used. -/
theorem exists_finset_forall_exists_smul_mem_approxDomain [Fintype ι]
    (Sfin : Finset (FinitePlace K))
    (hS : ∀ x : ι → K, x ≠ 0 → ∃ t : K, t ≠ 0 ∧
      ∀ v : FinitePlace K, v ∉ Sfin → ⨆ i, v ((t • x) i) = 1)
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝒞 : Finset (AbsoluteValue K ℝ → ι → ℝ), (∀ c ∈ 𝒞, approxWeight Sfin c ≤ -ε / 2) ∧
      ∃ Q₀ : ℝ, ∀ x : ι → K, x ≠ 0 →
        (∀ (w : InfinitePlace K) (i : ι), L w.1 i x ≠ 0) → (∀ v ∈ Sfin, ∀ i, L v.1 i x ≠ 0) →
        approxProd Finset.univ Sfin (fun v ↦ v) L x ≤
          mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        Q₀ ≤ mulHeight x →
        ∃ c ∈ 𝒞, ∃ t : K, t ≠ 0 ∧ t • x ∈ approxDomain Sfin L c (mulHeight x) := by
  classical
  obtain ⟨C, hC0, hC⟩ := exists_forall_logHeight₁_apply_smul_le Sfin L
  set n : ℕ := Fintype.card ι with hn
  set D : ℝ := ∑ w : InfinitePlace K, (w.mult : ℝ) + Sfin.card with hD
  have hD0 : 0 ≤ D := by positivity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 * n * D / ε < N := exists_nat_gt _
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hnD : n * D / N ≤ ε / 2 := by
    rw [div_le_iff₀ hN0]
    rw [div_lt_iff₀ hε] at hN
    nlinarith
  set G : Finset ℝ := (Finset.Icc (-(2 * N : ℤ)) (2 * N)).image fun k : ℤ ↦ (k : ℝ) / N with hG
  set P : Set (AbsoluteValue K ℝ) := Set.range (fun w : InfinitePlace K ↦ w.1) ∪
    (fun v : FinitePlace K ↦ v.1) '' (Sfin : Set (FinitePlace K)) with hP
  have hPfin : P.Finite := (Set.finite_range _).union (Sfin.finite_toSet.image _)
  set 𝒞' : Set (AbsoluteValue K ℝ → ι → ℝ) := {c | ((∀ v ∉ P, ∀ i, c v i = 0) ∧
    ∀ v ∈ P, ∀ i, c v i ∈ G) ∧ approxWeight Sfin c ≤ -ε / 2} with h𝒞'
  have h𝒞 : 𝒞'.Finite := (finite_setOf_forall_notMem_eq_zero hPfin G).subset fun c hc ↦ hc.1
  refine ⟨h𝒞.toFinset, fun c hc ↦ (h𝒞.mem_toFinset.1 hc).2, max 2 (Real.exp C), ?_⟩
  intro x hx hLI hLF happ hQ
  set Q : ℝ := mulHeight x with hQdef
  have hQ1 : 1 < Q := by linarith [le_trans (le_max_left _ _) hQ]
  have hlogQ : C ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact le_trans (le_max_right _ _) hQ
  have hlogQpos : 0 < Real.log Q := Real.log_pos hQ1
  obtain ⟨t₁, ht₁, hprim₁⟩ := hS x hx
  have hx' : t₁ • x ≠ 0 := smul_ne_zero ht₁ hx
  obtain ⟨u, hu0, huS, hHI, hHF⟩ := hC (t₁ • x) hx' hprim₁
  set s : K := u * t₁ with hsdef
  have hs : s ≠ 0 := mul_ne_zero hu0 ht₁
  have hyx : u • t₁ • x = s • x := smul_smul u t₁ x
  rw [hyx] at hHI hHF
  have hlogx' : logHeight (t₁ • x) = Real.log Q := by
    rw [logHeight_smul_eq_logHeight x ht₁, logHeight_eq_log_mulHeight]
  rw [hlogx'] at hHI hHF
  have hprim : ∀ v : FinitePlace K, v ∉ Sfin → ⨆ i, v ((s • x) i) = 1 := by
    intro v hv
    have : ∀ i, v ((s • x) i) = v ((t₁ • x) i) := fun i ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, hsdef, mul_assoc, map_mul, huS v hv, one_mul]
    simp only [this]
    exact hprim₁ v hv
  have hsx : s • x ≠ 0 := smul_ne_zero hs hx
  have hLIy : ∀ (w : InfinitePlace K) i, L w.1 i (s • x) ≠ 0 := fun w i ↦ by
    rw [map_smul, smul_eq_mul]; exact mul_ne_zero hs (hLI w i)
  have hLFy : ∀ v ∈ Sfin, ∀ i, L v.1 i (s • x) ≠ 0 := fun v hv i ↦ by
    rw [map_smul, smul_eq_mul]; exact mul_ne_zero hs (hLF v hv i)
  have hbI : ∀ (w : InfinitePlace K) i, |Real.log (w (L w.1 i (s • x)))| ≤ Real.log Q + C := by
    intro w i
    refine le_trans ?_ ((w.abs_mult_mul_log_le_logHeight₁ (hLIy w i)).trans (hHI w i))
    rw [abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast w.mult_pos)
  have hbF : ∀ v ∈ Sfin, ∀ i, |Real.log (v (L v.1 i (s • x)))| ≤ Real.log Q + C := fun v hv i ↦
    (v.abs_log_le_logHeight₁ (hLFy v hv i)).trans (hHF v hv i)
  have hratio : ∀ a : ℝ, |Real.log a| ≤ Real.log Q + C → |Real.log a / Real.log Q| ≤ 2 := by
    intro a ha
    rw [abs_div, abs_of_pos hlogQpos, div_le_iff₀ hlogQpos]
    linarith
  have hround : ∀ r : ℝ, r ≤ (⌈N * r⌉ : ℝ) / N ∧ (⌈N * r⌉ : ℝ) / N ≤ r + 1 / N := by
    intro r
    constructor
    · rw [le_div_iff₀ hN0, mul_comm]; exact Int.le_ceil _
    · rw [div_le_iff₀ hN0, add_mul, one_div, inv_mul_cancel₀ hN0.ne', mul_comm]
      exact (Int.ceil_lt_add_one _).le
  have hgrid : ∀ r : ℝ, |r| ≤ 2 → (⌈N * r⌉ : ℝ) / N ∈ G := by
    intro r hr
    rw [abs_le] at hr
    refine Finset.mem_image.2 ⟨⌈N * r⌉, Finset.mem_Icc.2 ⟨?_, ?_⟩, rfl⟩
    · rw [Int.le_ceil_iff]
      push_cast; nlinarith
    · refine Int.ceil_le.2 ?_
      push_cast; nlinarith
  set g : AbsoluteValue K ℝ → ι → ℝ := fun v i ↦
    (⌈N * (Real.log (v (L v i (s • x))) / Real.log Q)⌉ : ℝ) / N with hg
  set c : AbsoluteValue K ℝ → ι → ℝ := fun v i ↦ if v ∈ P then g v i else 0 with hc
  have hcI : ∀ (w : InfinitePlace K) i, c w.1 i = g w.1 i := fun w i ↦
    ite_eq_left_iff.2 fun h ↦ absurd (Or.inl ⟨w, rfl⟩) h
  have hcF : ∀ v ∈ Sfin, ∀ i, c v.1 i = g v.1 i := fun v hv i ↦
    ite_eq_left_iff.2 fun h ↦ absurd (Or.inr ⟨v, hv, rfl⟩) h
  -- the weight
  have hsum : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L w.1 i (s • x))) +
      ∑ v ∈ Sfin, ∑ i, Real.log (v (L v.1 i (s • x))) ≤ -ε * Real.log Q := by
    have h1 := log_approxProd_eq hsx hprim hLIy hLFy
    have h2 : approxProd Finset.univ Sfin (fun v ↦ v) L (s • x) =
        approxProd Finset.univ Sfin (fun v ↦ v) L x :=
      approxProd_smul Finset.univ Sfin (fun v ↦ v) (fun v _ ↦ AbsoluteValue.liesOver_self v.1)
        (fun v _ ↦ AbsoluteValue.liesOver_self v.1) L x hs
    have h3 : Real.log (approxProd Finset.univ Sfin (fun v ↦ v) L (s • x)) ≤
        (-(n : ℝ) - ε) * Real.log Q := by
      rw [← Real.log_rpow (by linarith)]
      exact Real.log_le_log (approxProd_univ_self_pos hsx hLIy hLFy) (h2 ▸ happ)
    rw [h1, logHeight_smul_eq_logHeight x hs, logHeight_eq_log_mulHeight] at h3
    linarith
  have hwt : approxWeight Sfin c ≤ -ε / 2 := by
    have hle : approxWeight Sfin c ≤
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ i, (Real.log (w (L w.1 i (s • x))) / Real.log Q + 1 / N) +
        ∑ v ∈ Sfin, ∑ i, (Real.log (v (L v.1 i (s • x))) / Real.log Q + 1 / N) := by
      unfold approxWeight
      simp only [hcI]
      rw [Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun i _ ↦ hcF v hv i]
      gcongr with w _ i _ v _ i _
      · exact (hround _).2
      · exact (hround _).2
    have heq : ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ i, (Real.log (w (L w.1 i (s • x))) / Real.log Q + 1 / N) +
        ∑ v ∈ Sfin, ∑ i, (Real.log (v (L v.1 i (s • x))) / Real.log Q + 1 / N) =
        (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L w.1 i (s • x))) +
          ∑ v ∈ Sfin, ∑ i, Real.log (v (L v.1 i (s • x)))) / Real.log Q + n * D / N := by
      have e1 : ∀ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ i, (Real.log (w (L w.1 i (s • x))) / Real.log Q + 1 / N) =
          (w.mult * ∑ i, Real.log (w (L w.1 i (s • x)))) / Real.log Q + n / N * w.mult := by
        intro w
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← hn]
        ring
      have e2 : ∀ v : FinitePlace K,
          ∑ i, (Real.log (v (L v.1 i (s • x))) / Real.log Q + 1 / N) =
          (∑ i, Real.log (v (L v.1 i (s • x)))) / Real.log Q + n / N := by
        intro v
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← hn]
        ring
      rw [Finset.sum_congr rfl fun w _ ↦ e1 w, Finset.sum_congr rfl fun v _ ↦ e2 v,
        Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hD]
      ring
    have hdiv : (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L w.1 i (s • x))) +
          ∑ v ∈ Sfin, ∑ i, Real.log (v (L v.1 i (s • x)))) / Real.log Q ≤ -ε := by
      rw [div_le_iff₀ hlogQpos]; linarith
    linarith
  refine ⟨c, h𝒞.mem_toFinset.2 ⟨⟨fun v hv i ↦ ite_eq_right_iff.2 fun h ↦ absurd h hv,
    fun v hv i ↦ ?_⟩, hwt⟩, s, hs,
    fun w i ↦ ?_, fun v hv i ↦ ?_, fun v hv j ↦ ?_⟩
  · simp only [hc, hv, ↓reduceIte]
    rcases hv with ⟨w, rfl⟩ | ⟨v, hv, rfl⟩
    · exact hgrid _ (hratio _ (hbI w i))
    · exact hgrid _ (hratio _ (hbF v hv i))
  · rw [hcI]
    calc w (L w.1 i (s • x)) = Q ^ (Real.log (w (L w.1 i (s • x))) / Real.log Q) :=
          (rpow_div_log_eq hQ1 (w.pos_iff.2 (hLIy w i))).symm
      _ ≤ Q ^ g w.1 i := Real.rpow_le_rpow_of_exponent_le hQ1.le (hround _).1
  · rw [hcF v hv]
    calc v (L v.1 i (s • x)) = Q ^ (Real.log (v (L v.1 i (s • x))) / Real.log Q) :=
          (rpow_div_log_eq hQ1 (FinitePlace.pos_iff.2 (hLFy v hv i))).symm
      _ ≤ Q ^ g v.1 i := Real.rpow_le_rpow_of_exponent_le hQ1.le (hround _).1
  · rw [← hprim v hv]
    exact le_ciSup_of_le (Finite.bddAbove_range _) j le_rfl

/-- **Layer 5.1: the reduction of the Subspace Theorem to approximation domains.** For forms
independent at the places of `Sinf` and `Sfin` and `ε > 0` there are an enlargement `Sfin'` of
`Sfin`, forms `L'` independent at every infinite place and every place of `Sfin'` and agreeing
with `L` at the given places, finitely many exponent systems of weight at most `-ε / 2` and a level
`Q₀` such that every solution `x ≠ 0` of height at least `Q₀` lies on the kernel of one of the
forms `L'` or has a scalar multiple in the approximation domain, at its own height, of one of the
exponent systems. -/
theorem exists_forall_approxProd_le_imp [Fintype ι]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (hLInf : ∀ v ∈ Sinf, LinearIndependent K (L v.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Sfin' : Finset (FinitePlace K), Sfin ⊆ Sfin' ∧
      ∃ L' : AbsoluteValue K ℝ → ι → Dual K (ι → K),
        (∀ v ∈ Sinf, L' v.1 = L v.1) ∧ (∀ v ∈ Sfin, L' v.1 = L v.1) ∧
        (∀ w : InfinitePlace K, LinearIndependent K (L' w.1)) ∧
        (∀ v ∈ Sfin', LinearIndependent K (L' v.1)) ∧
        ∃ 𝒞 : Finset (AbsoluteValue K ℝ → ι → ℝ), (∀ c ∈ 𝒞, approxWeight Sfin' c ≤ -ε / 2) ∧
          ∃ Q₀ : ℝ, ∀ x : ι → K, x ≠ 0 →
            approxProd Sinf Sfin (fun v ↦ v) L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
            Q₀ ≤ mulHeight x →
            (∃ (w : InfinitePlace K) (i : ι), L' w.1 i x = 0) ∨
              (∃ v ∈ Sfin', ∃ i, L' v.1 i x = 0) ∨
              ∃ c ∈ 𝒞, ∃ t : K, t ≠ 0 ∧ t • x ∈ approxDomain Sfin' L' c (mulHeight x) := by
  obtain ⟨Sfin', hsub, hprim, L', hLI, hLF, hIndI, hIndF, hle⟩ :=
    exists_finset_superset_forall_approxProd_le Sinf Sfin L hLInf hLFin
  obtain ⟨𝒞, h𝒞, Q₀, hQ₀⟩ := exists_finset_forall_exists_smul_mem_approxDomain Sfin' hprim L' hε
  refine ⟨Sfin', hsub, L', hLI, hLF, hIndI, hIndF, 𝒞, h𝒞, Q₀, fun x hx happ hQ ↦ ?_⟩
  by_cases hI : ∃ (w : InfinitePlace K) (i : ι), L' w.1 i x = 0
  · exact Or.inl hI
  by_cases hF : ∃ v ∈ Sfin', ∃ i, L' v.1 i x = 0
  · exact Or.inr (Or.inl hF)
  push Not at hI hF
  exact Or.inr (Or.inr (hQ₀ x hx hI hF ((hle x).trans happ) hQ))

end NumberField

end
end Upstream90

-- Upstream file DiophantineApproximation/ApproximationVolume.lean
section Upstream91
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.






/-!
# The volume of an approximation domain

The body `B` of an approximation domain (`ApproximationDomain.lean`) has volume

```text
vol B = 2 ^ (r₁ #ι) π ^ (r₂ #ι) · ∏_{v | ∞} (v (det L v)⁻¹ ∏ i Q ^ c v i) ^ mult v,
```

the volume of the unit body times the local factors, and together with the covolume of the lattice
`Λ` this gives the comparison with `Q` to the weight that the geometry of numbers of Layer 4.2
consumes:

```text
approxConst · (∏_{v ∈ Sfin} N 𝔭_v ^ #ι)⁻¹ · Q ^ weight
    ≤  vol B / covol Λ  ≤  approxConst · Q ^ weight,
```

with a constant `approxConst` that depends on `K`, `Sfin`, `#ι` and the determinants of the forms
and on nothing else — not on `Q` and not on the exponents.

## Main definitions

* `NumberField.approxConst`: the constant of the comparison, `2 ^ (r₁ #ι) π ^ (r₂ #ι)` divided by
  `covol (𝓞 K) ^ #ι ∏_{v | ∞} v (det L v) ^ mult v ∏_{v ∈ Sfin} v (det L v)`.

## Main results

* `NumberField.volume_approxBody`: the volume displayed above.
* `NumberField.volume_div_covolume_le` and `NumberField.le_volume_div_covolume`: the two-sided
  comparison, **Bombieri–Gubler's Corollary 7.5.8** in the real formulation.
* `NumberField.rpow_approxWeight`: `Q` to the weight is the product of the local bounds.

## Implementation notes

⚠ **The volume is one change of variables, not one per place.** The body is the preimage of a
product of closed balls, one per coordinate and place, under the `mixedSpace K`-linear map whose
matrix has at `w` the coefficients of `L w` embedded by `w`. Its real determinant is the algebra
norm of its determinant, `∏_{v | ∞} v (det L v) ^ mult v`, by `LinearMap.det_restrictScalars`; the
place-by-place coordinate changes of the book's proof of 7.5.7 never appear.

⚠ **Only the finite places make the comparison two-sided.** The infinite places contribute an
exact power of `Q`; the finite ones contribute `∏ a v i`, which lies between `Q` to their part of
the weight and that divided by `∏_{v ∈ Sfin} N 𝔭_v ^ #ι`. The upper bound, the one Layer 4.3
uses to force the last minimum up, carries no loss at all.

⚠ **Two acceptance tests.** Over `ℚ` with no finite place, the coordinate forms and `c = 0`, the
body is the cube `[-1, 1]ⁱ` of volume `2 ^ #ι` and the lattice is `ℤⁱ` of covolume `1`. At the
`2`-adic place of `ℚ`, with `L = id`, `c = 1` and `Q = 3/2`, the largest value of `|·|_2` at most
`3/2` is `1`, and the covolume is `1` where `Q ^ c` would predict `2/3`: the finite-place volume
of Bombieri–Gubler's Lemma 7.5.7(b) is not an equality in `Q ^ c`.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Lemma 7.5.7 and Corollary 7.5.8.

This is Layer 4.1 of the `DiophantineApproximation` roadmap.
-/

section

open Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

section Volume

open MeasureTheory

open scoped Classical in
/-- The coordinate of the mixed space at an infinite place, read in `ℂ`. -/
noncomputable def placeHom (w : InfinitePlace K) : mixedSpace K →+* ℂ :=
  if hw : IsReal w then
    Complex.ofRealHom.comp ((Pi.evalRingHom _ (⟨w, hw⟩ : {w // IsReal w})).comp (RingHom.fst _ _))
  else (Pi.evalRingHom _ (⟨w, not_isReal_iff_isComplex.1 hw⟩ : {w // IsComplex w})).comp
    (RingHom.snd _ _)

omit [NumberField K] [Fintype ι] in
/-- The norm at a place is the norm of the coordinate there. -/
theorem normAtPlace_eq_norm_placeHom (w : InfinitePlace K) (x : mixedSpace K) :
    normAtPlace w x = ‖placeHom w x‖ := by
  by_cases hw : IsReal w
  · simp [placeHom, hw, normAtPlace_apply_of_isReal hw]
  · simp [placeHom, hw, normAtPlace_apply_of_isComplex (not_isReal_iff_isComplex.1 hw)]

omit [NumberField K] [Fintype ι] in
/-- The coordinate at `w` of the mixed embedding is the embedding of `w`. -/
theorem placeHom_mixedEmbedding (w : InfinitePlace K) (x : K) :
    placeHom w (mixedEmbedding K x) = w.embedding x := by
  by_cases hw : IsReal w
  · simp [placeHom, hw]
  · simp [placeHom, hw]

/-- The element of the mixed space whose coordinate at `w` is that of `f w`. -/
private noncomputable def assemble (f : InfinitePlace K → K) : mixedSpace K :=
  (fun w ↦ embedding_of_isReal w.2 (f w.1), fun w ↦ w.1.embedding (f w.1))

omit [NumberField K] [Fintype ι] in
private theorem placeHom_assemble (w : InfinitePlace K) (f : InfinitePlace K → K) :
    placeHom w (assemble f) = w.embedding (f w) := by
  by_cases hw : IsReal w
  · simp [placeHom, hw, assemble]
  · simp [placeHom, hw, assemble]

/-- The box of radii `r`: at each infinite place the coordinate has norm at most `r w`. -/
def mixedBox (r : InfinitePlace K → ℝ) : Set (mixedSpace K) :=
  {x | ∀ w, normAtPlace w x ≤ r w}

omit [NumberField K] [Fintype ι] in
/-- The box is a product of closed balls. -/
theorem mixedBox_eq (r : InfinitePlace K → ℝ) :
    mixedBox r = (Set.univ.pi fun w : {w // IsReal w} ↦ Metric.closedBall 0 (r w.1)) ×ˢ
      (Set.univ.pi fun w : {w // IsComplex w} ↦ Metric.closedBall 0 (r w.1)) := by
  ext x
  simp only [mixedBox, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies,
    mem_closedBall_zero_iff]
  refine ⟨fun h ↦ ⟨fun w ↦ ?_, fun w ↦ ?_⟩, fun ⟨h1, h2⟩ w ↦ ?_⟩
  · simpa [normAtPlace_apply_of_isReal w.2] using h w.1
  · simpa [normAtPlace_apply_of_isComplex w.2] using h w.1
  · rcases isReal_or_isComplex w with hw | hw
    · rw [normAtPlace_apply_of_isReal hw]; exact h1 ⟨w, hw⟩
    · rw [normAtPlace_apply_of_isComplex hw]; exact h2 ⟨w, hw⟩

open scoped Classical in
/-- The volume of the box of radii `r`: `2 ^ r₁ π ^ r₂ ∏_w r w ^ mult w`. -/
theorem volume_mixedBox (r : InfinitePlace K → ℝ) (hr : ∀ w, 0 ≤ r w) :
    volume (mixedBox r) = ENNReal.ofReal (2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K *
      ∏ w, r w ^ w.mult) := by
  rw [mixedBox_eq, Measure.volume_eq_prod, Measure.prod_prod, volume_pi, Measure.pi_pi, volume_pi,
    Measure.pi_pi]
  simp_rw [Real.volume_closedBall, Complex.volume_closedBall]
  rw [prod_eq_prod_mul_prod]
  simp_rw [mult_isReal, mult_isComplex, pow_one]
  have hπ : (NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  simp_rw [hπ, ← ENNReal.ofReal_pow (hr _), ← ENNReal.ofReal_mul (pow_nonneg (hr _) 2)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun w _ ↦ mul_nonneg zero_le_two (hr _)),
    ← ENNReal.ofReal_prod_of_nonneg (fun w _ ↦ mul_nonneg (pow_nonneg (hr _) 2) Real.pi_pos.le),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun w _ ↦ mul_nonneg zero_le_two (hr _))]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Finset.card_univ]
  simp only [nrRealPlaces, nrComplexPlaces]
  ring

open scoped Classical in
/-- **The volume of the body of an approximation domain** (Bombieri–Gubler, Lemma 7.5.7(c), (d), in
the real formulation). It is the volume `2 ^ (r₁ #ι) π ^ (r₂ #ι)` of the unit body — the body of
the coordinate forms with `c = 0` — times `∏_{v | ∞} (v (det L v)⁻¹ ∏ i, Q ^ c v i) ^ mult v`. -/
theorem volume_approxBody {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hL : ∀ w : InfinitePlace K, LinearIndependent K (L w.1)) (c : AbsoluteValue K ℝ → ι → ℝ)
    {Q : ℝ} (hQ : 0 < Q) :
    volume (approxBody L c Q) = ENNReal.ofReal (2 ^ (nrRealPlaces K * Fintype.card ι) *
      Real.pi ^ (nrComplexPlaces K * Fintype.card ι) *
      ∏ w : InfinitePlace K,
        ((w (LinearMap.det (LinearMap.pi (L w.1))))⁻¹ * ∏ i, Q ^ c w.1 i) ^ w.mult) := by
  set A : Matrix ι ι (mixedSpace K) :=
    Matrix.of fun i j ↦ assemble fun w ↦ L w.1 i (Pi.basisFun K ι j) with hA
  set T : (ι → mixedSpace K) →ₗ[ℝ] (ι → mixedSpace K) :=
    (Matrix.toLin' A).restrictScalars ℝ with hT
  have hB : approxBody L c Q = T ⁻¹' (Set.univ.pi fun i ↦ mixedBox fun w ↦ Q ^ c w.1 i) := by
    ext z
    have key : ∀ (w : InfinitePlace K) i,
        normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j)
          = normAtPlace w (T z i) := by
      intro w i
      rw [normAtPlace_eq_norm_placeHom, normAtPlace_eq_norm_placeHom, hT,
        LinearMap.restrictScalars_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        map_sum, map_sum]
      simp_rw [map_mul, placeHom_mixedEmbedding, hA, Matrix.of_apply, placeHom_assemble]
    simp only [approxBody, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      true_implies, mixedBox, key]
    exact forall_comm
  set M : InfinitePlace K → Matrix ι ι K :=
    fun w ↦ Matrix.of fun i j ↦ L w.1 i (Pi.basisFun K ι j) with hM
  have hMdet : ∀ w, (M w).det = LinearMap.det (LinearMap.pi (L w.1)) := fun w ↦ by
    rw [← LinearMap.det_toMatrix']
    congr 1
  have hdetA : ∀ w, placeHom w A.det = w.embedding (M w).det := fun w ↦ by
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply, hA, hM, placeHom_assemble]
  have hdetT : LinearMap.det T = Algebra.norm ℝ A.det := by
    rw [hT, LinearMap.det_restrictScalars, LinearMap.det_toLin']
  have habsT : |LinearMap.det T| =
      ∏ w : InfinitePlace K, (w (LinearMap.det (LinearMap.pi (L w.1)))) ^ w.mult := by
    rw [hdetT, mixedEmbedding.abs_algebraNorm_eq_norm, mixedEmbedding.norm_apply]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [normAtPlace_eq_norm_placeHom, hdetA, InfinitePlace.norm_embedding_eq, hMdet]
  have hdet0 : LinearMap.det T ≠ 0 := by
    intro h
    have h0 := habsT
    rw [h, abs_zero, eq_comm, Finset.prod_eq_zero_iff] at h0
    obtain ⟨w, -, hw⟩ := h0
    have hw' := pow_eq_zero_iff (n := w.mult) mult_pos.ne' |>.1 hw
    exact LinearMap.det_pi_ne_zero (hL w) ((w.pos_iff.not_left).1 (by rw [hw']; simp))
  rw [hB, Measure.addHaar_preimage_linearMap _ hdet0, volume_pi_pi]
  simp_rw [volume_mixedBox _ (fun w ↦ (Real.rpow_pos_of_pos hQ _).le)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by positivity),
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [abs_inv, habsT]
  have h1 : ∏ i : ι, 2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K *
      ∏ w : InfinitePlace K, (Q ^ c w.1 i) ^ w.mult
      = 2 ^ (nrRealPlaces K * Fintype.card ι) * Real.pi ^ (nrComplexPlaces K * Fintype.card ι) *
        ∏ w : InfinitePlace K, (∏ i, Q ^ c w.1 i) ^ w.mult := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, ← pow_mul, ← pow_mul, Finset.prod_comm]
    simp_rw [Finset.prod_pow]
  have h2 : ∏ w : InfinitePlace K,
      ((w (LinearMap.det (LinearMap.pi (L w.1))))⁻¹ * ∏ i, Q ^ c w.1 i) ^ w.mult
      = (∏ w : InfinitePlace K, (w (LinearMap.det (LinearMap.pi (L w.1)))) ^ w.mult)⁻¹ *
        ∏ w : InfinitePlace K, (∏ i, Q ^ c w.1 i) ^ w.mult := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, inv_pow, Finset.prod_inv_distrib]
  rw [h1, h2]
  ring

end Volume

section Ratio

open MeasureTheory


/-- `Q` to the weight is the product of all the local bounds. -/
theorem rpow_approxWeight (Sfin : Finset (FinitePlace K)) (c : AbsoluteValue K ℝ → ι → ℝ)
    {Q : ℝ} (hQ : 0 < Q) :
    Q ^ approxWeight Sfin c = (∏ w : InfinitePlace K, (∏ i, Q ^ c w.1 i) ^ w.mult) *
      ∏ v ∈ Sfin, ∏ i, Q ^ c v.1 i := by
  rw [approxWeight, Real.rpow_add hQ, Real.rpow_sum_of_pos hQ, Real.rpow_sum_of_pos hQ]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [mul_comm, Real.rpow_mul_natCast hQ.le, Real.rpow_sum_of_pos hQ]
  · exact Finset.prod_congr rfl fun v _ ↦ Real.rpow_sum_of_pos hQ _ _

open scoped Classical in
/-- The constant of the comparison between the volume of the body and the covolume of the
lattice of an approximation domain: it depends on `K`, `Sfin`, `#ι` and the determinants of the
forms, and on nothing else. -/
noncomputable def approxConst (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) : ℝ :=
  2 ^ (nrRealPlaces K * Fintype.card ι) * Real.pi ^ (nrComplexPlaces K * Fintype.card ι) /
    (ZLattice.covolume (mixedEmbedding.integerLattice K) ^ Fintype.card ι *
      (∏ w : InfinitePlace K, w (LinearMap.det (LinearMap.pi (L w.1))) ^ w.mult) *
      ∏ v ∈ Sfin, v (LinearMap.det (LinearMap.pi (L v.1))))

open scoped Classical in
/-- The ratio of volume to covolume, exactly. -/
private theorem volume_div_covolume_eq {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    (volume (approxBody L c Q)).toReal / ZLattice.covolume (approxLattice Sfin L c Q) =
      approxConst Sfin L * (∏ w : InfinitePlace K, (∏ i, Q ^ c w.1 i) ^ w.mult) *
        ∏ v ∈ Sfin, ∏ i, v.floorValue (Q ^ c v.1 i) := by
  have hdInf : ∀ w : InfinitePlace K, 0 < w (LinearMap.det (LinearMap.pi (L w.1))) := fun w ↦
    w.pos_iff.2 (LinearMap.det_pi_ne_zero (hLInf w))
  have hdFin : ∀ v ∈ Sfin, 0 < v (LinearMap.det (LinearMap.pi (L v.1))) := fun v hv ↦
    FinitePlace.pos_iff.2 (LinearMap.det_pi_ne_zero (hLFin v hv))
  have ha : ∀ (v : FinitePlace K) i, 0 < v.floorValue (Q ^ c v.1 i) := fun v i ↦
    v.floorValue_pos _
  have hO : 0 < ZLattice.covolume (mixedEmbedding.integerLattice K) :=
    ZLattice.covolume_pos _ _
  rw [volume_approxBody hLInf c hQ, ENNReal.toReal_ofReal (by
      refine mul_nonneg (by positivity) (Finset.prod_nonneg fun w _ ↦ pow_nonneg (mul_nonneg
        (inv_nonneg.2 (hdInf w).le) (Finset.prod_nonneg fun i _ ↦
          (Real.rpow_pos_of_pos hQ _).le)) _)),
    covolume_approxLattice hLFin c hQ, approxConst]
  simp_rw [mul_pow, Finset.prod_mul_distrib, inv_pow, Finset.prod_inv_distrib]
  have h1 : ∏ w : InfinitePlace K, w (LinearMap.det (LinearMap.pi (L w.1))) ^ w.mult ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun w _ ↦ (pow_pos (hdInf w) _).ne'
  have h2 : ∏ v ∈ Sfin, v (LinearMap.det (LinearMap.pi (L v.1))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun v hv ↦ (hdFin v hv).ne'
  have h3 : ∏ v ∈ Sfin, ∏ i, v.floorValue (Q ^ c v.1 i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun v _ ↦ Finset.prod_ne_zero_iff.2 fun i _ ↦ (ha v i).ne'
  field_simp

open scoped Classical in
/-- The constant of the comparison is positive. -/
theorem approxConst_pos {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) : 0 < approxConst Sfin L := by
  have hdInf : ∀ w : InfinitePlace K, 0 < w (LinearMap.det (LinearMap.pi (L w.1))) := fun w ↦
    w.pos_iff.2 (LinearMap.det_pi_ne_zero (hLInf w))
  have hdFin : ∀ v ∈ Sfin, 0 < v (LinearMap.det (LinearMap.pi (L v.1))) := fun v hv ↦
    FinitePlace.pos_iff.2 (LinearMap.det_pi_ne_zero (hLFin v hv))
  have hO : 0 < ZLattice.covolume (mixedEmbedding.integerLattice K) :=
    ZLattice.covolume_pos _ _
  unfold approxConst
  refine div_pos (by positivity) (mul_pos (mul_pos (pow_pos hO _)
    (Finset.prod_pos fun w _ ↦ pow_pos (hdInf w) _)) (Finset.prod_pos hdFin))

open scoped Classical in
/-- **The volume–covolume ratio, upper bound**: at most `approxConst` times `Q` to the weight. -/
theorem volume_div_covolume_le {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    (volume (approxBody L c Q)).toReal / ZLattice.covolume (approxLattice Sfin L c Q) ≤
      approxConst Sfin L * Q ^ approxWeight Sfin c := by
  rw [volume_div_covolume_eq hLInf hLFin c hQ, rpow_approxWeight _ _ hQ, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun v _ ↦ Finset.prod_nonneg fun i _ ↦
    (v.floorValue_pos _).le) fun v _ ↦ Finset.prod_le_prod₀ (fun i _ ↦ (v.floorValue_pos _).le)
      fun i _ ↦ v.floorValue_le (Real.rpow_pos_of_pos hQ _)) ?_
  exact mul_nonneg (approxConst_pos hLInf hLFin).le (Finset.prod_nonneg fun w _ ↦ pow_nonneg
    (Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos hQ _).le) _)

open scoped Classical in
/-- **The volume–covolume ratio, lower bound**: at least `approxConst` times `Q` to the weight,
up to the norms of the primes of `Sfin`. -/
theorem le_volume_div_covolume {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    approxConst Sfin L *
        (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι)⁻¹ *
        Q ^ approxWeight Sfin c ≤
      (volume (approxBody L c Q)).toReal / ZLattice.covolume (approxLattice Sfin L c Q) := by
  rw [volume_div_covolume_eq hLInf hLFin c hQ, rpow_approxWeight _ _ hQ]
  have hN : ∀ v : FinitePlace K, 0 < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := fun v ↦
    zero_lt_one.trans v.one_lt_absNorm
  have hle : (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι)⁻¹ *
      ∏ v ∈ Sfin, ∏ i, Q ^ c v.1 i ≤ ∏ v ∈ Sfin, ∏ i, v.floorValue (Q ^ c v.1 i) := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun v _ ↦ mul_nonneg (inv_nonneg.2 (pow_pos (hN v) _).le)
      (Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos hQ _).le)) fun v _ ↦ ?_
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_inv_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (inv_nonneg.2 (hN v).le)
      (Real.rpow_pos_of_pos hQ _).le) fun i _ ↦ ?_
    rw [inv_mul_le_iff₀ (hN v)]
    exact (v.lt_mul_floorValue (Real.rpow_pos_of_pos hQ _)).le
  calc approxConst Sfin L *
        (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι)⁻¹ *
        ((∏ w : InfinitePlace K, (∏ i, Q ^ c w.1 i) ^ w.mult) * ∏ v ∈ Sfin, ∏ i, Q ^ c v.1 i)
      = approxConst Sfin L * (∏ w : InfinitePlace K, (∏ i, Q ^ c w.1 i) ^ w.mult) *
          ((∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι)⁻¹ *
            ∏ v ∈ Sfin, ∏ i, Q ^ c v.1 i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (mul_nonneg (approxConst_pos hLInf hLFin).le
        (Finset.prod_nonneg fun w _ ↦ pow_nonneg
          (Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos hQ _).le) _))

end Ratio

/-! ### Acceptance criteria -/

open MeasureTheory

/-- The coordinate forms have determinant `1`. -/
private theorem det_pi_dualBasis {ι : Type*} [Finite ι] [DecidableEq ι] :
    LinearMap.det (LinearMap.pi ⇑(Pi.basisFun ℚ ι).dualBasis) = 1 := by
  have : LinearMap.pi ⇑(Pi.basisFun ℚ ι).dualBasis = LinearMap.id := by
    ext x i
    simp
  rw [this, LinearMap.det_id]

open scoped Classical in
/-- The ring of integers of `ℚ` has covolume `1`. -/
private theorem covolume_integerLattice_rat :
    ZLattice.covolume (mixedEmbedding.integerLattice ℚ) = 1 := by
  classical
  rw [covolume_integerLattice, nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ),
    Rat.numberField_discr]
  simp

open scoped Classical in
/-- **Conformance: the unit cube.** Over `ℚ`, with no finite place, the coordinate forms and
`c = 0`, the body is the cube `[-1, 1]ⁱ`, of volume `2 ^ #ι`, and the lattice is `ℤⁱ`, of
covolume `1`. -/
example {ι : Type*} [Fintype ι] {Q : ℝ} (hQ : 0 < Q) :
    volume (approxBody (fun _ ↦ ⇑(Pi.basisFun ℚ ι).dualBasis) 0 Q) = 2 ^ Fintype.card ι ∧
      ZLattice.covolume (approxLattice ∅ (fun _ ↦ ⇑(Pi.basisFun ℚ ι).dualBasis) 0 Q) = 1 := by
  refine ⟨?_, ?_⟩
  · have h := volume_approxBody (K := ℚ) (L := fun _ ↦ ⇑(Pi.basisFun ℚ ι).dualBasis)
      (fun _ ↦ (Pi.basisFun ℚ ι).dualBasis.linearIndependent) 0 hQ
    rw [h, nrRealPlaces_eq_one_of_finrank_eq_one (Module.finrank_self ℚ),
      nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ), det_pi_dualBasis]
    simp only [map_one, inv_one, Pi.zero_apply, Real.rpow_zero, Finset.prod_const_one, one_mul,
      one_pow, zero_mul, pow_zero, mul_one]
    rw [ENNReal.ofReal_pow zero_le_two]
    simp
  · rw [covolume_approxLattice (by simp) 0 hQ, covolume_integerLattice_rat]
    simp

open scoped Classical in
/-- **The finite-place covolume is not a power of `Q`.** At the `2`-adic place of `ℚ`, in one
variable, with `L = id`, `c = 1` and `Q = 3/2`, the largest value of `|·|_2` at most `3/2` is `1`,
and the lattice has covolume `1`, where `Q ^ (-c)` would give `2/3`. -/
example : ZLattice.covolume (approxLattice {Rat.finitePlace (⟨2, Nat.prime_two⟩ : Nat.Primes)}
      (fun _ ↦ ⇑(Pi.basisFun ℚ (Fin 1)).dualBasis) 1 (3 / 2)) = 1 ∧
    (3 / 2 : ℝ) ^ (-(1 : ℝ)) ≠ 1 := by
  set v := Rat.finitePlace (⟨2, Nat.prime_two⟩ : Nat.Primes) with hvdef
  have hv : ∀ x : ℚ, v x = ((padicNorm 2 x : ℚ) : ℝ) := fun x ↦ Rat.finitePlace_apply _ x
  have hfv : v.floorValue (3 / 2) = 1 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨x, hx⟩ := v.exists_apply_eq_floorValue (3 / 2)
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [map_zero] at hx
        exact (v.floorValue_pos (3 / 2)).ne hx
      have hle := v.floorValue_le (r := 3 / 2) (by norm_num)
      rw [← hx] at hle ⊢
      rw [hv, padicNorm.eq_zpow_of_ne_zero hx0] at hle ⊢
      push_cast at hle ⊢
      by_contra hcon
      push Not at hcon
      have hk : 0 < -padicValRat 2 x := (one_lt_zpow_iff_right₀ one_lt_two).1 hcon
      have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ (-padicValRat 2 x) :=
        zpow_le_zpow_right₀ one_le_two hk
      rw [zpow_one] at this
      linarith
    · have := v.apply_le_floorValue (r := 3 / 2) (x := 1) (by rw [map_one]; norm_num)
      rwa [map_one] at this
  refine ⟨?_, by norm_num⟩
  have h := covolume_approxLattice (K := ℚ) (Sfin := {v})
    (L := fun _ ↦ ⇑(Pi.basisFun ℚ (Fin 1)).dualBasis)
    (fun _ _ ↦ (Pi.basisFun ℚ (Fin 1)).dualBasis.linearIndependent)
    (1 : AbsoluteValue ℚ ℝ → Fin 1 → ℝ) (Q := 3 / 2) (by norm_num)
  rw [h, covolume_integerLattice_rat, Finset.prod_singleton, det_pi_dualBasis]
  simp [hfv]

end NumberField

end
end Upstream91

-- Upstream file ArithmeticHeights/MinimaBasis.lean
section Upstream92
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# A lattice basis from the successive minima

The vectors realizing the successive minima of a lattice `L` in a symmetric convex body `B` are
`ℝ`-linearly independent, but they need not be a `ℤ`-basis of `L`. This file produces a basis that
is almost as short: its `i`-th member lies in `max 1 ((i + 1) / 2) · λ i` times the body, where
`λ i` is the `i`-th minimum and the indices start at `0`.

## Main results

* `ZLattice.exists_basis_gauge_le`: the general form, and the one the proof gives. For *any*
  `ℝ`-independent family `a 0, …, a (n - 1)` of lattice vectors there is a `ℤ`-basis `b` of `L`
  with `gauge B (b j) ≤ max (gauge B (a j)) ((∑_{i ≤ j} gauge B (a i)) / 2)`.
* `ZLattice.exists_basis_mem_smul_successiveMinimum`: the minima form, Cassels' Chapter V,
  Lemma 8, as Bugeaud–Győry cite it. Against Minkowski's second theorem this loses exactly
  `∏_{i < n} max 1 ((i + 1) / 2) = n! / 2 ^ (n - 1)`.
* `gauge_smul_of_symmetric`: the gauge of a symmetric body is absolutely homogeneous.

## Implementation notes

The induction is along the flag `ZLattice.flagPart L a j` of `ArithmeticHeights/AdaptedBasis.lean`,
one coordinate at a time, and the only thing added to the construction there is *which* vector is
appended at each step. Across the step `flagPart L a j ≤ flagPart L a (j + 1)` the appended vector
`y` is determined modulo `flagPart L a j` — that is `ZLattice.extending_congr` — and `a j` itself
is `c • y` plus something of `flagPart L a j`, for a nonzero integer `c`.

⚠ **The two cases of the step are not "short" and "long"; they are `|c| = 1` and `|c| ≥ 2`, and
the bound is a maximum because of it.** If `|c| = 1` then `c • a j` is itself an admissible
choice, and it costs `gauge B (a j)` exactly. If `|c| ≥ 2` then `y` has `a j`-coordinate `c⁻¹`, of
absolute value at most `1/2`, and rounding its remaining coordinates into `[-1/2, 1/2]` — which
changes `y` by an element of `flagPart L a j` and so is admissible — costs at most
`(∑_{i ≤ j} gauge B (a i)) / 2`. Neither bound implies the other, and the first case is the one
that makes `max 1 (·)` rather than `(·)` appear in the minima form: at `j = 0` the sum bound is
`λ 0 / 2`, which is *better* than `λ 0`, but it is unavailable when `|c| = 1`.

⚠ **No measure, no closedness, and no boundedness enter the general form.** The body is used only
through its gauge, which is subadditive and absolutely homogeneous for any symmetric convex set
with `0` in its interior. Closedness is bought back in the minima form, and only there, because
turning `gauge B x ≤ t` into `x ∈ t • B` is exactly what it pays for
(`gauge_le_iff_mem_smul`); boundedness likewise, because it is what makes the minima positive.

## References

J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Springer (1959), Chapter V,
Lemma 8, p. 135.

Y. Bugeaud and K. Győry, *Bounds for the solutions of unit equations*, Acta Arith. 74 (1996),
where this is the lemma that turns Minkowski's second theorem into a bound on a fundamental system
of units, at the cost of `n! / 2 ^ (n - 1)`.

This is Layer 4.6 of the `ArithmeticHeights` roadmap.
-/

section

open Metric Module Set Submodule

open scoped Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Set E}

/-! ### The gauge of a symmetric body -/

/-- The gauge of a symmetric body is *absolutely* homogeneous, not merely positively homogeneous.
Mathlib's `gauge_smul` asks for a balanced body over an `RCLike` field; over `ℝ` symmetry is all
that is needed, and symmetry is the hypothesis the geometry of numbers carries anyway. -/
theorem gauge_smul_of_symmetric (hB₁ : ∀ x ∈ B, -x ∈ B) (r : ℝ) (x : E) :
    gauge B (r • x) = |r| * gauge B x := by
  rcases le_or_gt 0 r with hr | hr
  · rw [gauge_smul_of_nonneg hr, abs_of_nonneg hr, smul_eq_mul]
  · rw [← gauge_neg hB₁ (r • x), ← neg_smul, gauge_smul_of_nonneg (neg_nonneg.2 hr.le),
      abs_of_neg hr, smul_eq_mul]

namespace ZLattice

/-! ### A basis from an independent family -/

/-- **A basis from any independent family.** For `ℝ`-linearly independent lattice vectors
`a 0, …, a (n - 1)` spanning `E` there is a `ℤ`-basis `b` of `L` with
`gauge B (b j) ≤ max (gauge B (a j)) ((∑_{i ≤ j} gauge B (a i)) / 2)` for every `j`.

This is the form the proof gives, and `ZLattice.exists_basis_mem_smul_successiveMinimum` is its
corollary for the family realizing the successive minima. No measure, no closedness and no
boundedness of the body enter; see the implementation notes of this file. -/
theorem exists_basis_gauge_le [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty)
    {n : ℕ} (hn : n = finrank ℝ E) {a : Fin n → E} (haL : ∀ i, a i ∈ L)
    (ha : LinearIndependent ℝ a) :
    ∃ b : Basis (Fin n) ℤ L, ∀ j : Fin n,
      gauge B ((b j : L) : E) ≤
        max (gauge B (a j)) ((∑ i ∈ Finset.Iic j, gauge B (a i)) / 2) := by
  classical
  have h₀ : B ∈ 𝓝 (0 : E) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  have habs : Absorbent ℝ B := absorbent_nhds_zero h₀
  set A : ℕ → E := fun m ↦ if h : m < n then a ⟨m, h⟩ else 0 with hAdef
  have hA : ∀ (m : ℕ) (h : m < n), A m = a ⟨m, h⟩ := fun m h ↦ by simp [hAdef, h]
  set S : ℕ → ℝ := fun m ↦ ∑ i ∈ Finset.range m, gauge B (A i) with hSdef
  have hS : ∀ m : ℕ, S m = ∑ i ∈ Finset.range m, gauge B (A i) := fun _ ↦ rfl
  have hAmem : ∀ {m k : ℕ}, m < k → k ≤ n → A m ∈ flagPart L a k := by
    intro m k hmk hkn
    have hmn : m < n := lt_of_lt_of_le hmk hkn
    rw [hA m hmn]
    exact mem_flagPart_of_lt L a haL (i := ⟨m, hmn⟩) hmk
  have key : ∀ j, j ≤ n → ∃ b : Basis (Fin j) ℤ (flagPart L a j), ∀ k : Fin j,
      gauge B ((b k : flagPart L a j) : E) ≤
        max (gauge B (A (k : ℕ))) (S ((k : ℕ) + 1) / 2) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : flagPart L a 0 = ⊥ := flagPart_zero L a
      have : Subsingleton (flagPart L a 0) := by rw [h0]; infer_instance
      exact ⟨Basis.empty _, fun k ↦ k.elim0⟩
    | succ j ih =>
      intro hj
      have hjn : j < n := hj
      have hj' : j ≤ n := le_of_lt hjn
      obtain ⟨b, hb⟩ := ih hj'
      have hdisc : DiscreteTopology (flagPart L a (j + 1)) :=
        discreteTopology_of_le (flagPart_le L a (j + 1))
      have hmono : flagPart L a j ≤ flagPart L a (j + 1) := flagPart_mono L a (Nat.le_succ j)
      obtain ⟨y, hyN, hli, hsp⟩ := exists_extending hmono
        (fun c hc z hz hcz ↦ flagPart_saturated L a hc (flagPart_le L a (j + 1) hz) hcz)
        (by rw [finrank_flagPart L a ha haL hj, finrank_flagPart L a ha haL hj'])
      obtain ⟨c, hc⟩ :=
        hsp (a ⟨j, hjn⟩) (mem_flagPart_of_lt L a haL (i := ⟨j, hjn⟩) (Nat.lt_succ_self j))
      have hnotmem : a ⟨j, hjn⟩ ∉ span ℝ (a '' {i : Fin n | (i : ℕ) < j}) :=
        ha.notMem_span_image (by simp)
      have hc₀ne : -c ≠ 0 := by
        intro h
        have hc0 : c = 0 := by omega
        refine hnotmem ?_
        have hmem := ((mem_flagPart L a j).1 hc).2
        rwa [hc0, zero_smul, add_zero] at hmem
      have hnew : ∃ y₂ : E, y₂ - y ∈ flagPart L a j ∧
          gauge B y₂ ≤ max (gauge B (A j)) (S (j + 1) / 2) := by
        by_cases hunit : -c = 1 ∨ -c = -1
        · have hcval : c = -1 ∨ c = 1 := by omega
          refine ⟨(-c) • a ⟨j, hjn⟩, ?_, ?_⟩
          · have hcc : (-c) * c = -1 := by rcases hcval with h | h <;> rw [h] <;> ring
            have hstep : (-c) • a ⟨j, hjn⟩ - y = (-c) • (a ⟨j, hjn⟩ + c • y) := by
              rw [smul_add, smul_smul, hcc, neg_one_zsmul]
              abel
            rw [hstep]
            exact Submodule.smul_mem _ _ hc
          · have habs1 : |((-c : ℤ) : ℝ)| = 1 := by
              rcases hunit with h | h <;> rw [h] <;> norm_num
            have hg : gauge B ((-c) • a ⟨j, hjn⟩) = gauge B (a ⟨j, hjn⟩) := by
              rw [← Int.cast_smul_eq_zsmul ℝ, gauge_smul_of_symmetric hB₁, habs1, one_mul]
            rw [hg, hA j hjn]
            exact le_max_left _ _
        · push Not at hunit
          have h2 : (2 : ℤ) ≤ |(-c)| := by
            rcases abs_cases (-c) with ⟨he, hs⟩ | ⟨he, hs⟩ <;> rw [he] <;> omega
          have hcR : ((-c : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hc₀ne
          have hfun : (fun i : Fin j ↦ A (i : ℕ)) = a ∘ Fin.castLE hj' := by
            funext i
            rw [hA (i : ℕ) (lt_of_lt_of_le i.isLt hj')]
            rfl
          have hrange : a '' {i : Fin n | (i : ℕ) < j}
              = Set.range (fun i : Fin j ↦ A (i : ℕ)) := by
            rw [hfun, Set.range_comp, Fin.range_castLE hj']
          have hwspan : a ⟨j, hjn⟩ + c • y ∈ span ℝ (Set.range (fun i : Fin j ↦ A (i : ℕ))) := by
            rw [← hrange]
            exact ((mem_flagPart L a j).1 hc).2
          obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hwspan
          set t : Fin j → ℝ := fun i ↦ -(((-c : ℤ) : ℝ)⁻¹ * s i) with htdef
          have ht : ∀ i, t i = -(((-c : ℤ) : ℝ)⁻¹ * s i) := fun _ ↦ rfl
          have hyexp : y = ((-c : ℤ) : ℝ)⁻¹ • a ⟨j, hjn⟩ + ∑ i : Fin j, t i • A (i : ℕ) := by
            have h1 : ((-c : ℤ) : ℝ) • y = a ⟨j, hjn⟩ - ∑ i : Fin j, s i • A (i : ℕ) := by
              rw [hs, Int.cast_smul_eq_zsmul, neg_smul]
              abel
            have hy2 : y = ((-c : ℤ) : ℝ)⁻¹ • (((-c : ℤ) : ℝ) • y) := by
              rw [smul_smul, inv_mul_cancel₀ hcR, one_smul]
            have hsum : ∑ i : Fin j, t i • A (i : ℕ)
                = -∑ i : Fin j, ((-c : ℤ) : ℝ)⁻¹ • (s i • A (i : ℕ)) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [ht i, smul_smul, neg_smul]
            rw [hsum]
            conv_lhs => rw [hy2, h1]
            rw [smul_sub, Finset.smul_sum]
            abel
          refine ⟨y - ∑ i : Fin j, (round (t i) : ℤ) • A (i : ℕ), ?_, ?_⟩
          · have hsub : y - ∑ i : Fin j, (round (t i) : ℤ) • A (i : ℕ) - y
                = -∑ i : Fin j, (round (t i) : ℤ) • A (i : ℕ) := by abel
            rw [hsub]
            exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ ↦
              Submodule.smul_mem _ _ (hAmem i.isLt hj'))
          · have hsplit : ∑ i : Fin j, (t i - (round (t i) : ℝ)) • A (i : ℕ)
                = (∑ i : Fin j, t i • A (i : ℕ))
                  - ∑ i : Fin j, (round (t i) : ℤ) • A (i : ℕ) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [sub_smul, Int.cast_smul_eq_zsmul]
            have hy₂exp : y - ∑ i : Fin j, (round (t i) : ℤ) • A (i : ℕ)
                = ((-c : ℤ) : ℝ)⁻¹ • a ⟨j, hjn⟩
                  + ∑ i : Fin j, (t i - (round (t i) : ℝ)) • A (i : ℕ) := by
              rw [hsplit]
              conv_lhs => rw [hyexp]
              abel
            have habs2 : (2 : ℝ) ≤ |((-c : ℤ) : ℝ)| := by
              rw [← Int.cast_abs]
              exact_mod_cast h2
            have hκ : |(((-c : ℤ) : ℝ))⁻¹| ≤ 1 / 2 := by
              rw [abs_inv, one_div]
              exact inv_anti₀ (by norm_num) habs2
            have hfirst : gauge B (((-c : ℤ) : ℝ)⁻¹ • a ⟨j, hjn⟩) ≤ 1 / 2 * gauge B (A j) := by
              rw [gauge_smul_of_symmetric hB₁, hA j hjn]
              exact mul_le_mul_of_nonneg_right hκ (gauge_nonneg _)
            have hSj : S j = ∑ i : Fin j, gauge B (A (i : ℕ)) := by
              rw [hS]
              exact (Fin.sum_univ_eq_sum_range (fun m ↦ gauge B (A m)) j).symm
            have hsumbound : ∑ i : Fin j, gauge B ((t i - (round (t i) : ℝ)) • A (i : ℕ))
                ≤ 1 / 2 * S j := by
              rw [hSj, Finset.mul_sum]
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [gauge_smul_of_symmetric hB₁]
              exact mul_le_mul_of_nonneg_right (abs_sub_round (t i)) (gauge_nonneg _)
            have hSsucc : S (j + 1) = S j + gauge B (A j) := by
              rw [hS, hS, Finset.sum_range_succ]
            rw [hy₂exp]
            refine le_trans (gauge_add_le hB₀ habs _ _) ?_
            refine le_trans (add_le_add hfirst
              (le_trans (gauge_sum_le hB₀ habs _ _) hsumbound)) ?_
            rw [hSsucc]
            have hmax := le_max_right (gauge B (A j)) ((S j + gauge B (A j)) / 2)
            linarith
      obtain ⟨y₂, hy₂sub, hy₂gauge⟩ := hnew
      have hy₂mem : y₂ ∈ flagPart L a (j + 1) := by
        have heq : y₂ = y + (y₂ - y) := by abel
        rw [heq]
        exact Submodule.add_mem _ hyN (hmono hy₂sub)
      obtain ⟨hli₂, hsp₂⟩ := extending_congr hy₂sub hli hsp
      refine ⟨Basis.mkFinSnocOfLE b hmono y₂ hy₂mem hli₂ hsp₂, fun k ↦ ?_⟩
      refine Fin.lastCases ?_ (fun k' ↦ ?_) k
      · have hlast : ((Basis.mkFinSnocOfLE b hmono y₂ hy₂mem hli₂ hsp₂ (Fin.last j) :
            flagPart L a (j + 1)) : E) = y₂ := by simp
        rw [hlast]
        simpa using hy₂gauge
      · have hcast : ((Basis.mkFinSnocOfLE b hmono y₂ hy₂mem hli₂ hsp₂ (Fin.castSucc k') :
            flagPart L a (j + 1)) : E) = ((b k' : flagPart L a j) : E) := by simp
        rw [hcast]
        simpa using hb k'
  obtain ⟨b, hb⟩ := key n le_rfl
  have hLn : flagPart L a n = L := flagPart_eq_self L a hn ha
  refine ⟨b.map (LinearEquiv.ofEq _ _ hLn), fun j ↦ ?_⟩
  have hcoe : (((b.map (LinearEquiv.ofEq _ _ hLn)) j : L) : E)
      = ((b j : flagPart L a n) : E) := by simp
  rw [hcoe]
  refine (hb j).trans ?_
  have h1 : A (j : ℕ) = a j := by rw [hA (j : ℕ) j.isLt]
  have h2 : S ((j : ℕ) + 1) = ∑ i ∈ Finset.Iic j, gauge B (a i) := by
    rw [hS, Nat.range_succ_eq_Iic, ← Fin.map_valEmbedding_Iic, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.valEmbedding_apply, hA (i : ℕ) i.isLt]
  rw [h1, h2]

/-! ### A basis from the minima -/

/-- **A basis from the successive minima** (Cassels, Chapter V, Lemma 8, p. 135). The independent
vectors realizing the minima need not be a `ℤ`-basis of `L`, and Layer 4.4 does not make them one;
but some basis has its `i`-th member (indices from `0`) in `max 1 ((i + 1) / 2) · λ i` times the
body. Against Minkowski's second theorem this loses exactly
`∏_{i < n} max 1 ((i + 1) / 2) = n! / 2 ^ (n - 1)`.

`IsClosed B` is what turns the gauge bound of `ZLattice.exists_basis_gauge_le` into membership in
a dilation, and `Bornology.IsBounded B` is what makes the minima positive; neither is used in the
general form. -/
theorem exists_basis_mem_smul_successiveMinimum [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) (hB₄ : IsClosed B) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, ∀ i : Fin (finrank ℝ E),
      ((b i : L) : E) ∈ (max 1 ((((i : ℕ) : ℝ) + 1) / 2) * successiveMinimum L B i) • B := by
  obtain ⟨v, hvL, hvind, hvg⟩ :=
    exists_linearIndependent_gauge_eq_successiveMinimum L hB₀ hB₁ hB₂ hB₃
  obtain ⟨b, hb⟩ := exists_basis_gauge_le L hB₀ hB₁ hB₂ rfl (fun i ↦ hvL i) hvind
  refine ⟨b, fun i ↦ ?_⟩
  have hpos : 0 < successiveMinimum L B i := successiveMinimum_pos L hB₀ hB₁ hB₂ hB₃ i.isLt
  have hone : (1 : ℝ) ≤ max 1 ((((i : ℕ) : ℝ) + 1) / 2) := le_max_left _ _
  rw [← gauge_le_iff_mem_smul hB₀ hB₄ (hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂) (by positivity)]
  refine (hb i).trans ?_
  have hsum : ∑ k ∈ Finset.Iic i, gauge B (v k)
      ≤ (((i : ℕ) : ℝ) + 1) * successiveMinimum L B i := by
    calc ∑ k ∈ Finset.Iic i, gauge B (v k)
        = ∑ k ∈ Finset.Iic i, successiveMinimum L B (k : ℕ) :=
          Finset.sum_congr rfl fun k _ ↦ hvg k
      _ ≤ ∑ _k ∈ Finset.Iic i, successiveMinimum L B (i : ℕ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hki : k ≤ i := Finset.mem_Iic.1 hk
          exact successiveMinimum_le_of_le (Fin.val_fin_le.2 hki) i.isLt hB₀ hB₁ hB₂
      _ = (((i : ℕ) : ℝ) + 1) * successiveMinimum L B i := by
          rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul]
          push_cast
          ring
  refine max_le ?_ ?_
  · rw [hvg i]
    nlinarith [hpos.le]
  · have hhalf : (((i : ℕ) : ℝ) + 1) / 2 ≤ max 1 ((((i : ℕ) : ℝ) + 1) / 2) := le_max_right _ _
    nlinarith [hpos.le]

end ZLattice

end
end Upstream92

-- Upstream file DiophantineApproximation/ReducedIntegralBasis.lean
section Upstream93
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






/-!
# A reduced integral basis

Every number field `K` of degree `d` has a `ℤ`-basis of its ring of integers whose members all have
house at most `d · 2 ^ d · √|D_K|` (`NumberField.exists_basis_house_le`). The proof reads `𝓞 K`
as a lattice in the mixed space and takes the basis Cassels builds from its successive minima with
respect to the unit ball (`ZLattice.exists_basis_mem_smul_successiveMinimum`). The first minimum is
at least `1`, because a nonzero algebraic integer has house at least `1`. Minkowski's second
theorem (`ZLattice.prod_successiveMinimum_mul_measure_le`) then bounds the last minimum by
`2 ^ d covol(𝓞 K) / vol(ball)`, where `covol(𝓞 K) = 2 ^ (-r₂) √|D_K|` and the ball holds the
product of discs of volume `2 ^ r₁ π ^ r₂ ≥ 1`.

This replaces the arbitrary integral basis of Mathlib in the constant `c_K` of Layer 4.1, so that
`c_K` is bounded in terms of the discriminant.

## Main results

* `NumberField.norm_mixedEmbedding_eq_house`: the norm of the mixed embedding is the house.
* `NumberField.exists_basis_house_le`: **a reduced integral basis**.

## References

J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Springer (1959), Chapter V,
Lemma 8 and Chapter VIII, Theorem V.

This is part of Q0.2e of the `QuantitativeSubspace` roadmap.
-/

section

open Module NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory

open scoped Pointwise

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- **The bound for the reduced integral basis**, `d · 2 ^ d · √|D_K|`. -/
noncomputable def reducedBasisBound : ℝ :=
  finrank ℚ K * 2 ^ finrank ℚ K * √|(discr K : ℝ)|

variable {K}

open scoped Classical in
/-- **The norm of the mixed embedding is the house**: both are the largest absolute value of a
conjugate. -/
theorem norm_mixedEmbedding_eq_house (x : K) : ‖mixedEmbedding K x‖ = house x := by
  classical
  rw [norm_eq_sup'_normAtPlace]
  refine le_antisymm (Finset.sup'_le _ _ fun w _ ↦ ?_) ?_
  · rw [normAtPlace_apply, ← w.norm_embedding_eq]
    exact norm_embedding_le_house x _
  · rw [house, canonicalEmbedding.norm_le_iff]
    intro φ
    rw [← InfinitePlace.apply, ← normAtPlace_apply]
    exact Finset.le_sup' (fun w ↦ normAtPlace w (mixedEmbedding K x)) (Finset.mem_univ _)

variable (K) in
open scoped Classical in
/-- **A reduced integral basis**: `𝓞 K` has a `ℤ`-basis whose members all have house at most
`d · 2 ^ d · √|D_K|`. -/
theorem exists_basis_house_le :
    ∃ b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K), ∀ r, house (b r : K) ≤ reducedBasisBound K := by
  classical
  set f : 𝓞 K →ₗ[ℤ] mixedSpace K :=
    ((mixedEmbedding K).comp (algebraMap (𝓞 K) K)).toIntAlgHom.toLinearMap with hf
  set L := mixedEmbedding.integerLattice K with hL
  set B : Set (mixedSpace K) := Metric.closedBall 0 1 with hBdef
  set d := finrank ℚ K with hd
  have hE : finrank ℝ (mixedSpace K) = d := mixedEmbedding.finrank K
  have hd0 : 0 < d := finrank_pos
  have hB₀ : Convex ℝ B := convex_closedBall 0 1
  have hB₁ : ∀ x ∈ B, -x ∈ B := fun x hx ↦ by
    rw [hBdef, mem_closedBall_zero_iff, norm_neg] at *
    exact hx
  have hB₂ : (interior B).Nonempty :=
    ⟨0, by rw [hBdef, interior_closedBall _ one_ne_zero]; exact Metric.mem_ball_self one_pos⟩
  have hB₃ : Bornology.IsBounded B := Metric.isBounded_closedBall
  have hB₄ : IsClosed B := Metric.isClosed_closedBall
  have hmem : ∀ {t : ℝ}, 0 < t → ∀ x : K, mixedEmbedding K x ∈ t • B → house x ≤ t := by
    intro t ht x hx
    rw [hBdef, smul_closedBall _ _ zero_le_one, smul_zero, mem_closedBall_zero_iff,
      Real.norm_of_nonneg ht.le, mul_one, norm_mixedEmbedding_eq_house] at hx
    exact hx
  set lam : ℕ → ℝ := ZLattice.successiveMinimum L B with hlam
  -- the first minimum is at least `1`
  have hlam0 : 1 ≤ lam 0 := by
    refine ZLattice.le_successiveMinimum (by rw [hE]; exact hd0) hB₀ hB₁ hB₂
      fun t ht v hv hind ↦ ?_
    obtain ⟨hvB, α, hα⟩ := hv 0
    have hα' : mixedEmbedding K (α : K) = v 0 := hα
    have hα0 : (α : K) ≠ 0 := by
      intro h
      rw [h, map_zero] at hα'
      exact hind.ne_zero 0 hα'.symm
    refine (one_le_house_of_isIntegral α.isIntegral_coe hα0).trans (hmem ht _ ?_)
    rw [hα']
    exact hvB
  have hlam1 : ∀ i < d, 1 ≤ lam i := fun i hi ↦ hlam0.trans
    (ZLattice.successiveMinimum_le_of_le (Nat.zero_le i) (by rw [hE]; exact hi) hB₀ hB₁ hB₂)
  -- Minkowski's second theorem
  have hmink := ZLattice.prod_successiveMinimum_mul_measure_le L volume hB₀ hB₁ hB₂ hB₃
  rw [hE] at hmink
  have hvol : 1 ≤ (volume B).toReal := by
    have hsub : convexBodyLT K (fun _ ↦ 1) ⊆ B := by
      rintro ⟨x₁, x₂⟩ ⟨h₁, h₂⟩
      simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_ball, dist_zero_right,
        NNReal.coe_one] at h₁ h₂
      rw [hBdef, mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
      exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun w ↦ (h₁ w).le,
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun w ↦ (h₂ w).le⟩
    have h1 : (1 : ENNReal) ≤ volume B := by
      refine le_trans ?_ (measure_mono hsub)
      rw [convexBodyLT_volume]
      simp only [one_pow, Finset.prod_const_one]
      rw [ENNReal.coe_one, mul_one]
      exact_mod_cast one_le_convexBodyLTFactor K
    have hfin : volume B ≠ ⊤ := hB₃.measure_lt_top.ne
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hfin h1
  have hcov : ZLattice.covolume L volume ≤ √|(discr K : ℝ)| := by
    rw [hL, covolume_integerLattice]
    refine mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
  have hprod1 : 0 ≤ ∏ i ∈ Finset.range d, lam i :=
    Finset.prod_nonneg fun i hi ↦ zero_le_one.trans (hlam1 i (Finset.mem_range.1 hi))
  have hlast : lam (d - 1) ≤ 2 ^ d * √|(discr K : ℝ)| := by
    have hle : lam (d - 1) ≤ ∏ i ∈ Finset.range d, lam i := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.2 (Nat.sub_lt hd0 one_pos))]
      refine le_mul_of_one_le_right (zero_le_one.trans (hlam1 _ (Nat.sub_lt hd0 one_pos))) ?_
      exact Finset.one_le_prod₀ fun i hi ↦
        hlam1 i (Finset.mem_range.1 (Finset.mem_of_mem_erase hi))
    calc lam (d - 1) ≤ ∏ i ∈ Finset.range d, lam i := hle
      _ ≤ (∏ i ∈ Finset.range d, lam i) * (volume B).toReal := le_mul_of_one_le_right hprod1 hvol
      _ ≤ 2 ^ d * ZLattice.covolume L volume := hmink
      _ ≤ 2 ^ d * √|(discr K : ℝ)| := mul_le_mul_of_nonneg_left hcov (by positivity)
  -- the basis
  obtain ⟨b, hb⟩ := ZLattice.exists_basis_mem_smul_successiveMinimum L hB₀ hB₁ hB₂ hB₃ hB₄
  have hinj : Function.Injective f := fun x y hxy ↦
    RingOfIntegers.coe_injective (mixedEmbedding_injective K hxy)
  set e : 𝓞 K ≃ₗ[ℤ] L := LinearEquiv.ofInjective f hinj with he
  refine ⟨(b.map e.symm).reindex (finCongr hE), fun r ↦ ?_⟩
  set i : Fin (finrank ℝ (mixedSpace K)) := (finCongr hE).symm r with hi
  have hr : ((b.map e.symm).reindex (finCongr hE)) r = e.symm (b i) := by
    rw [Basis.reindex_apply, Basis.map_apply]
  have hfe : mixedEmbedding K (((b.map e.symm).reindex (finCongr hE)) r : K) = (b i : _) := by
    rw [hr]
    exact congrArg Subtype.val (e.apply_symm_apply (b i))
  have hpos : 0 < lam i :=
    ZLattice.successiveMinimum_pos L hB₀ hB₁ hB₂ hB₃ i.isLt
  have hiN : (i : ℕ) < d := by rw [← hE]; exact i.isLt
  have hfac : max 1 ((((i : ℕ) : ℝ) + 1) / 2) ≤ d := by
    have : ((i : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast hiN
    refine max_le (by exact_mod_cast hd0) (by linarith)
  have hlami : lam i ≤ lam (d - 1) :=
    ZLattice.successiveMinimum_le_of_le (by omega) (by rw [hE]; omega) hB₀ hB₁ hB₂
  refine (hmem (by positivity) _ (hfe ▸ hb i)).trans ?_
  calc max 1 ((((i : ℕ) : ℝ) + 1) / 2) * lam i ≤ d * lam (d - 1) :=
        mul_le_mul hfac hlami hpos.le (by positivity)
    _ ≤ d * (2 ^ d * √|(discr K : ℝ)|) := mul_le_mul_of_nonneg_left hlast (by positivity)
    _ = reducedBasisBound K := by rw [reducedBasisBound]; ring

end NumberField

end
end Upstream93

-- Upstream file DiophantineApproximation/FieldMinima.lean
section Upstream94
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






-- Used only inside proofs.




/-!
# Successive minima over a number field

For a number field `K` of degree `d`, an `𝓞 K`-submodule `Λ` of `Kⁱ` whose mixed embedding is a
lattice in `(K ⊗ ℝ)ⁱ = ι → mixedSpace K`, and a symmetric convex body `B` there, the `i`-th
**successive minimum over `K`** is the least dilation `t` for which `Λ ∩ t B` contains `i + 1`
vectors linearly independent **over `K`**. The real successive minima `λ` of `ArithmeticHeights`
count vectors independent over `ℝ`, and the lattice has rank `d #ι`; this file compares the two:

```text
λ i  ≤  μ i  ≤  λ (d i),        λ (d (i + 1) - 1)  ≤  c_K μ i,
```

with `c_K` the largest house of a member of a reduced integral basis of `𝓞 K`, which is at most
`d · 2 ^ d · √|D_K|`. The first inequality is that `K`-independent vectors stay independent over
`ℝ`; the second is the extraction lemma of
`ArithmeticHeights` applied to vectors realizing the real minima; the third multiplies vectors
realizing `μ i` by the integral basis, which the body absorbs because it is balanced over every
completion. Minkowski's second theorem over `K` follows in `FieldMinkowski.lean`.

## Main definitions

* `NumberField.successiveMinimum`: the `i`-th successive minimum over `K`, indexed from `0`.
* `NumberField.reducedIntegralBasis`: an integral basis whose members have house at most
  `d · 2 ^ d · √|D_K|`.
* `NumberField.integralBasisHouse`: the constant `c_K`, the largest house of a member of it, so
  that `c_K ≤ d · 2 ^ d · √|D_K|` (`NumberField.integralBasisHouse_le`).

## Main results

* `NumberField.successiveMinimum_mixedImage_le`: `λ i ≤ μ i`.
* `NumberField.successiveMinimum_le_successiveMinimum_mixedImage`: `μ i ≤ λ (d i)`.
* `NumberField.successiveMinimum_mixedImage_le_mul`: `λ (d (i + 1) - 1) ≤ c_K μ i`.
* `NumberField.exists_linearIndependent_mem_smul_successiveMinimum`: the minima are attained, by one
  family of `#ι` vectors of `Λ` independent over `K`.
* `NumberField.successiveMinimum_pos`, `NumberField.successiveMinimum_le_of_le` and
  `NumberField.successiveMinimum_eq_zero_of_le`: positive and monotone below `#ι`, zero above it.
* `NumberField.finite_setOf_mem_of_isBounded`: a bounded set holds finitely many points of `Λ`.
* `NumberField.mixedEmbedding.linearIndependent_pi`: tuples independent over `ℚ` stay independent
  over `ℝ` under the mixed embedding.

## Implementation notes

⚠ **The minima are indexed from `0`**, as `ZLattice.successiveMinimum` is: the roadmap's `μ l`,
`l = 1, …, n + 1`, is `successiveMinimum Λ B (l - 1)`, and its `λ l ≤ μ l ≤ λ (d (l − 1) + 1)` and
`λ (d l) ≤ c_K μ l` are the three inequalities displayed above.

⚠ **The lattice alone makes the minima finite.** Below `#ι` the set of admissible dilations is
nonempty because the extraction lemma turns the `d #ι` independent vectors realizing the real
minima into `#ι` vectors of `Λ` independent over `K`. So `Λ` enters only through
`[DiscreteTopology Λ.mixedImage]` and `[IsZLattice ℝ Λ.mixedImage]`, with no separate hypothesis
that it spans `Kⁱ`, and `μ i ≤ λ (d i)` is the same argument read quantitatively.

⚠ **Attainment needs no greedy minimality.** Cassels' Lemma 1 over `ℝ` builds the realizing
family greedily and carries a minimality clause through the induction. Over `K` each minimum is
attained by finiteness alone — a dilate of a bounded body holds finitely many points of `Λ`, and
the body is closed — and one family realizing all of them is assembled afterwards by the selection
step of the extraction lemma: `i + 1` independent vectors realizing `μ i` contain one outside the
span of the `i` already chosen.

⚠ **Independence over `ℚ` meets `ℝ` by base change, not through the lattice.** In the coordinates
of `NumberField.mixedEmbedding.latticeBasis`, the mixed embedding of `x` has the coordinates of `x`
in `NumberField.integralBasis K` (`latticeBasis_repr_apply`), and Mathlib's
`linearIndependent_algebraMap_comp_iff` says rational vectors independent over `ℚ` are independent
over `ℝ`. Nothing about discreteness is used.

⚠ **Only the comparison with `c_K` uses that the body is balanced over every completion.** The
hypothesis is stated as `mul_mem_approxBody` states it for approximation domains: multiplying by an
element of the mixed space of local norms at most `1` keeps the body.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Definition C.2.9 and Theorem C.2.11. J. W. S. Cassels, *An Introduction to the Geometry of
Numbers*, Springer (1959), Chapter VIII.

This is Layer 4.2 of the `DiophantineApproximation` roadmap.
-/

section

open Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace

open scoped Pointwise Topology

namespace NumberField.mixedEmbedding

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

/-- **Tuples independent over `ℚ` stay independent over `ℝ` under the mixed embedding.** In the
coordinates of `latticeBasis K` a tuple has the coordinates of its preimage in `integralBasis K`,
and rational vectors independent over `ℚ` are independent over `ℝ`. -/
theorem linearIndependent_pi [Finite ι] {κ : Type*} {x : κ → ι → K}
    (hx : LinearIndependent ℚ x) : LinearIndependent ℝ (fun k j ↦ mixedEmbedding K (x k j)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  set P := Pi.basis fun _ : ι ↦ latticeBasis K
  set Q := Pi.basis fun _ : ι ↦ integralBasis K
  have hc : LinearIndependent ℚ (fun k ↦ Q.equivFun (x k)) :=
    hx.map' Q.equivFun.toLinearMap Q.equivFun.ker
  have hR := (linearIndependent_algebraMap_comp_iff (S := ℝ)).2 hc
  refine LinearIndependent.of_comp P.equivFun.toLinearMap ?_
  convert hR using 1
  ext k ⟨j, r⟩
  simp [P, Q, latticeBasis_repr_apply]

/-- The dimension of the space of tuples: `(K ⊗ ℝ)ⁱ` has real dimension `d #ι`. -/
theorem finrank_pi [Fintype ι] : finrank ℝ (ι → mixedSpace K) = finrank ℚ K * Fintype.card ι := by
  rw [Module.finrank_pi_fintype, mixedEmbedding.finrank, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm]

end NumberField.mixedEmbedding

namespace NumberField

variable {K : Type*} [Field K] {ι : Type*}

/-- The `i`-th **successive minimum over `K`** of an `𝓞 K`-submodule `Λ` of `Kⁱ` with respect to
a set `B` of `(K ⊗ ℝ)ⁱ`: the least dilation `t` for which `Λ ∩ t B` contains `i + 1` vectors
linearly independent over `K`. It is indexed from `0`, as `ZLattice.successiveMinimum` is, and for
`i ≥ #ι` there is no such family and the value is `sInf ∅ = 0`. -/
noncomputable def successiveMinimum (Λ : Submodule (𝓞 K) (ι → K))
    (B : Set (ι → mixedSpace K)) (i : ℕ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ ∃ x : Fin (i + 1) → ι → K,
    (∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B) ∧ LinearIndependent K x}

variable {Λ : Submodule (𝓞 K) (ι → K)} {B : Set (ι → mixedSpace K)} {i : ℕ}

/-- An admissible dilation bounds the minimum from above. -/
theorem successiveMinimum_le {t : ℝ} (ht : 0 < t) {x : Fin (i + 1) → ι → K}
    (hx : ∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B)
    (hind : LinearIndependent K x) : successiveMinimum Λ B i ≤ t :=
  csInf_le ⟨0, fun _ hs ↦ hs.1.le⟩ ⟨ht, x, hx, hind⟩

/-- The minima are nonnegative. -/
theorem successiveMinimum_nonneg (Λ : Submodule (𝓞 K) (ι → K)) (B : Set (ι → mixedSpace K))
    (i : ℕ) : 0 ≤ successiveMinimum Λ B i :=
  Real.sInf_nonneg fun _ ht ↦ ht.1.le

/-- Above the rank the minima vanish: `Kⁱ` holds no `i + 1` independent vectors, so the set of
admissible dilations is empty. -/
theorem successiveMinimum_eq_zero_of_le [Fintype ι] (Λ : Submodule (𝓞 K) (ι → K))
    (B : Set (ι → mixedSpace K)) (hi : Fintype.card ι ≤ i) : successiveMinimum Λ B i = 0 := by
  have hempty : {t : ℝ | 0 < t ∧ ∃ x : Fin (i + 1) → ι → K,
      (∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B) ∧
        LinearIndependent K x} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro - ⟨x, -, hind⟩
    have := hind.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at this
    omega
  rw [successiveMinimum, hempty, Real.sInf_empty]

variable [NumberField K]

variable (K) in
/-- **A reduced integral basis** of `𝓞 K`, one whose members all have house at most
`d · 2 ^ d · √|D_K|` (`NumberField.exists_basis_house_le`). -/
noncomputable def reducedIntegralBasis : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K) :=
  (exists_basis_house_le K).choose

variable (K) in
/-- The constant `c_K` of the comparison between the two kinds of minima: the largest house of a
member of the reduced integral basis `NumberField.reducedIntegralBasis K`, so that every conjugate
of every member has absolute value at most `c_K`. -/
noncomputable def integralBasisHouse : ℝ :=
  ⨆ r, house (reducedIntegralBasis K r : K)

/-- Every member of the reduced integral basis has house at most `c_K`. -/
theorem house_integralBasis_le (r : Fin (finrank ℚ K)) :
    house (reducedIntegralBasis K r : K) ≤ integralBasisHouse K :=
  le_ciSup (f := fun r ↦ house (reducedIntegralBasis K r : K)) (Set.finite_range _).bddAbove r

/-- Every member of the reduced integral basis has absolute value at most `c_K` at every infinite
place. -/
theorem apply_integralBasis_le (w : InfinitePlace K) (r : Fin (finrank ℚ K)) :
    w (reducedIntegralBasis K r : K) ≤ integralBasisHouse K := by
  rw [← w.norm_embedding_eq]
  exact (norm_embedding_le_house _ _).trans (house_integralBasis_le r)

variable (K) in
/-- `c_K ≥ 1`: a nonzero algebraic integer has a conjugate of absolute value at least `1`. -/
theorem one_le_integralBasisHouse : 1 ≤ integralBasisHouse K := by
  have r : Fin (finrank ℚ K) := ⟨0, finrank_pos⟩
  refine le_trans ?_ (house_integralBasis_le r)
  refine one_le_house_of_isIntegral (reducedIntegralBasis K r).isIntegral_coe ?_
  exact_mod_cast (reducedIntegralBasis K).ne_zero r

variable (K) in
/-- **`c_K` is bounded by the discriminant**: `c_K ≤ d · 2 ^ d · √|D_K|`. -/
theorem integralBasisHouse_le : integralBasisHouse K ≤ reducedBasisBound K := by
  have : Nonempty (Fin (finrank ℚ K)) := ⟨⟨0, finrank_pos⟩⟩
  exact ciSup_le (exists_basis_house_le K).choose_spec

/-- The mixed embedding of tuples, as a `ℚ`-linear map: the `f` of the extraction lemma. -/
private noncomputable def embedQ : (ι → K) →ₗ[ℚ] (ι → mixedSpace K) :=
  LinearMap.pi fun j ↦ (mixedEmbedding K).toRatAlgHom.toLinearMap ∘ₗ LinearMap.proj j

private theorem embedQ_apply (x : ι → K) :
    (embedQ x : ι → mixedSpace K) = fun j ↦ mixedEmbedding K (x j) := rfl

/-- The extraction lemma of `ArithmeticHeights`, for the mixed embedding: from `d m` vectors of
`Kⁱ` with independent mixed embeddings, `m` of them independent over `K`, the `j`-th among the
first `d j + 1`. -/
private theorem exists_linearIndependent_comp {m : ℕ} {u : Fin (finrank ℚ K * m) → ι → K}
    (h : LinearIndependent ℝ (fun k j ↦ mixedEmbedding K (u k j))) :
    ∃ s : Fin m → Fin (finrank ℚ K * m), LinearIndependent K (u ∘ s) ∧
      ∀ j, (s j).val ≤ finrank ℚ K * j.val := by
  have h' : LinearIndependent ℝ (embedQ ∘ u) := by
    have : (embedQ ∘ u : Fin _ → ι → mixedSpace K) = fun k j ↦ mixedEmbedding K (u k j) :=
      funext fun k ↦ embedQ_apply (u k)
    rw [this]
    exact h
  exact LinearIndependent.exists_linearIndependent_comp_finrank_mul (F := ℚ) (E := ℝ) (K := K)
    (V := ι → K) (W := ι → mixedSpace K) embedQ h'

section Lattice

variable [Fintype ι]

open scoped Classical in
/-- **Extraction from the real minima**: `#ι` vectors of `Λ`, independent over `K`, the `k`-th of
gauge at most the `d k`-th real minimum. -/
private theorem exists_extraction (Λ : Submodule (𝓞 K) (ι → K)) [DiscreteTopology Λ.mixedImage]
    [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) :
    ∃ y : Fin (Fintype.card ι) → ι → K, LinearIndependent K y ∧ ∀ k, y k ∈ Λ ∧
      gauge B (fun j ↦ mixedEmbedding K (y k j)) ≤
        ZLattice.successiveMinimum Λ.mixedImage B (finrank ℚ K * k) := by
  obtain ⟨v, hvL, hvind, hvg⟩ :=
    ZLattice.exists_linearIndependent_gauge_eq_successiveMinimum Λ.mixedImage hB₀ hB₁ hB₂ hB₃
  have hdim : finrank ℝ (ι → mixedSpace K) = finrank ℚ K * Fintype.card ι :=
    mixedEmbedding.finrank_pi
  choose u huΛ hu using fun j ↦ Submodule.mem_mixedImage.1 (hvL j)
  set u' : Fin (finrank ℚ K * Fintype.card ι) → ι → K := fun j ↦ u (Fin.cast hdim.symm j)
  have hu' : LinearIndependent ℝ (fun k j ↦ mixedEmbedding K (u' k j)) := by
    have : (fun k j ↦ mixedEmbedding K (u' k j)) = v ∘ Fin.cast hdim.symm := by
      ext j : 1
      simp only [Function.comp_apply, u', hu]
    rw [this]
    exact hvind.comp _ (Fin.cast_injective _)
  obtain ⟨s, hsind, hsle⟩ := exists_linearIndependent_comp hu'
  refine ⟨u' ∘ s, hsind, fun k ↦ ⟨huΛ _, ?_⟩⟩
  have hk : finrank ℚ K * k < finrank ℝ (ι → mixedSpace K) := by
    rw [hdim]
    exact Nat.mul_lt_mul_of_pos_left k.isLt Module.finrank_pos
  calc gauge B (fun j ↦ mixedEmbedding K ((u' ∘ s) k j))
      = ZLattice.successiveMinimum Λ.mixedImage B (Fin.cast hdim.symm (s k)) := by
        rw [← hvg, ← hu]; rfl
    _ ≤ ZLattice.successiveMinimum Λ.mixedImage B (finrank ℚ K * k) :=
        ZLattice.successiveMinimum_le_of_le (by simpa using hsle k) hk hB₀ hB₁ hB₂

open scoped Classical in
/-- Below the rank there is an admissible dilation: the extraction supplies the independent
vectors, and the body absorbs them. -/
private theorem exists_mem_admissible (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hi : i < Fintype.card ι) :
    ∃ t : ℝ, 0 < t ∧ ∃ x : Fin (i + 1) → ι → K,
      (∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B) ∧ LinearIndependent K x := by
  have h₀ : B ∈ 𝓝 (0 : ι → mixedSpace K) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  obtain ⟨y, hyind, hy⟩ := exists_extraction Λ hB₀ hB₁ hB₂ hB₃
  set x : Fin (i + 1) → ι → K := fun k ↦ y (Fin.castLE hi k)
  set t : ℝ := 1 + ∑ k, gauge B (fun j ↦ mixedEmbedding K (x k j))
  have hlt : ∀ k, gauge B (fun j ↦ mixedEmbedding K (x k j)) < t := fun k ↦ by
    have : gauge B (fun j ↦ mixedEmbedding K (x k j)) ≤
        ∑ k, gauge B (fun j ↦ mixedEmbedding K (x k j)) :=
      Finset.single_le_sum (f := fun k ↦ gauge B (fun j ↦ mixedEmbedding K (x k j)))
        (fun k _ ↦ gauge_nonneg _) (Finset.mem_univ k)
    linarith
  refine ⟨t, ?_, x, fun k ↦ ⟨(hy _).1, mem_smul_of_gauge_lt hB₀ h₀ (hlt k)⟩, ?_⟩
  · have : (0 : ℝ) ≤ ∑ k, gauge B (fun j ↦ mixedEmbedding K (x k j)) :=
      Finset.sum_nonneg fun k _ ↦ gauge_nonneg _
    linarith
  · exact hyind.comp _ (Fin.castLE_injective hi)

open scoped Classical in
/-- Below the rank, a lower bound for every admissible dilation is a lower bound for the
minimum. -/
theorem le_successiveMinimum (Λ : Submodule (𝓞 K) (ι → K)) [DiscreteTopology Λ.mixedImage]
    [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) (hi : i < Fintype.card ι)
    {c : ℝ} (H : ∀ t : ℝ, 0 < t → ∀ x : Fin (i + 1) → ι → K,
      (∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B) → LinearIndependent K x →
        c ≤ t) :
    c ≤ successiveMinimum Λ B i :=
  le_csInf (exists_mem_admissible Λ hB₀ hB₁ hB₂ hB₃ hi) fun _ ht ↦
    H _ ht.1 _ ht.2.choose_spec.1 ht.2.choose_spec.2

open scoped Classical in
/-- The minima are monotone below the rank. The hypothesis `j < #ι` is not removable, since the
minima vanish above it. -/
theorem successiveMinimum_le_of_le (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    {j : ℕ} (hij : i ≤ j) (hj : j < Fintype.card ι) :
    successiveMinimum Λ B i ≤ successiveMinimum Λ B j := by
  refine le_successiveMinimum Λ hB₀ hB₁ hB₂ hB₃ hj fun t ht x hx hind ↦ ?_
  have hle : i + 1 ≤ j + 1 := by omega
  exact successiveMinimum_le ht (x := fun k ↦ x (k.castLE hle)) (fun k ↦ hx _)
    (hind.comp _ (Fin.castLE_injective hle))

open scoped Classical in
/-- **`λ i ≤ μ i`**: vectors of `Λ` independent over `K` have mixed embeddings independent over
`ℝ`, so every dilation admissible for the minimum over `K` is admissible for the real one. -/
theorem successiveMinimum_mixedImage_le (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hi : i < Fintype.card ι) :
    ZLattice.successiveMinimum Λ.mixedImage B i ≤ successiveMinimum Λ B i := by
  refine le_successiveMinimum Λ hB₀ hB₁ hB₂ hB₃ hi fun t ht x hx hind ↦ ?_
  exact ZLattice.successiveMinimum_le ht (v := fun k j ↦ mixedEmbedding K (x k j))
    (fun k ↦ ⟨(hx k).2, Submodule.mem_mixedImage.2 ⟨x k, (hx k).1, rfl⟩⟩)
    (mixedEmbedding.linearIndependent_pi (hind.restrict_scalars' ℚ))

open scoped Classical in
/-- The minima are positive below the rank, because the real ones are. -/
theorem successiveMinimum_pos (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hi : i < Fintype.card ι) : 0 < successiveMinimum Λ B i := by
  have hi' : i < finrank ℝ (ι → mixedSpace K) := by
    rw [mixedEmbedding.finrank_pi]
    nlinarith [Module.finrank_pos (R := ℚ) (M := K)]
  exact (ZLattice.successiveMinimum_pos Λ.mixedImage hB₀ hB₁ hB₂ hB₃ hi').trans_le
    (successiveMinimum_mixedImage_le Λ hB₀ hB₁ hB₂ hB₃ hi)

open scoped Classical in
/-- **`μ i ≤ λ (d i)`, the extraction lemma**: among the `d #ι` independent vectors realizing the
real minima there are `#ι` independent over `K`, the `k`-th among the first `d k + 1`, hence of
gauge at most `λ (d k)`. -/
theorem successiveMinimum_le_successiveMinimum_mixedImage (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hi : i < Fintype.card ι) :
    successiveMinimum Λ B i ≤ ZLattice.successiveMinimum Λ.mixedImage B (finrank ℚ K * i) := by
  have h₀ : B ∈ 𝓝 (0 : ι → mixedSpace K) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  obtain ⟨y, hyind, hy⟩ := exists_extraction Λ hB₀ hB₁ hB₂ hB₃
  have hdi : finrank ℚ K * i < finrank ℝ (ι → mixedSpace K) := by
    rw [mixedEmbedding.finrank_pi]
    exact Nat.mul_lt_mul_of_pos_left hi Module.finrank_pos
  refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
  have htpos : 0 < t := (ZLattice.successiveMinimum_pos Λ.mixedImage hB₀ hB₁ hB₂ hB₃ hdi).trans ht
  refine successiveMinimum_le htpos (x := fun k ↦ y (Fin.castLE hi k)) (fun k ↦ ⟨(hy _).1, ?_⟩)
    (hyind.comp _ (Fin.castLE_injective hi))
  refine mem_smul_of_gauge_lt hB₀ h₀ (lt_of_le_of_lt ((hy _).2.trans ?_) ht)
  refine ZLattice.successiveMinimum_le_of_le ?_ hdi hB₀ hB₁ hB₂
  have : (Fin.castLE hi k : ℕ) ≤ i := by simpa using Nat.lt_succ_iff.1 k.isLt
  exact Nat.mul_le_mul_left _ this

open scoped Classical in
/-- **`λ (d (i + 1) - 1) ≤ c_K μ i`**: for `i + 1` vectors `x k` of `Λ` independent over `K` in
`t B`, the `d (i + 1)` vectors `ω r • x k`, `ω` the integral basis, lie in `Λ` because it is an
`𝓞 K`-module, are independent over `ℚ` and hence over `ℝ`, and lie in `c_K t B` because the body is
balanced over every completion. -/
theorem successiveMinimum_mixedImage_le_mul (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hBbal : ∀ z ∈ B, ∀ a : mixedSpace K, (∀ w, normAtPlace w a ≤ 1) →
      (fun j ↦ a * z j) ∈ B) (hi : i < Fintype.card ι) :
    ZLattice.successiveMinimum Λ.mixedImage B (finrank ℚ K * (i + 1) - 1) ≤
      integralBasisHouse K * successiveMinimum Λ B i := by
  set c := integralBasisHouse K with hc
  have hc0 : 0 < c := zero_lt_one.trans_le (one_le_integralBasisHouse K)
  rw [← div_le_iff₀' hc0]
  refine le_successiveMinimum Λ hB₀ hB₁ hB₂ hB₃ hi fun t ht x hx hind ↦ ?_
  rw [div_le_iff₀' hc0]
  set ω := (reducedIntegralBasis K).localizationLocalization ℚ (nonZeroDivisors ℤ) K
  set y : Fin (finrank ℚ K) × Fin (i + 1) → ι → K := fun p ↦ ω p.1 • x p.2
  have hyind : LinearIndependent ℚ y := linearIndependent_smul ω.linearIndependent hind
  have hcard : Fintype.card (Fin (finrank ℚ K * (i + 1) - 1 + 1)) =
      Fintype.card (Fin (finrank ℚ K) × Fin (i + 1)) := by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have : 1 ≤ finrank ℚ K * (i + 1) := Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero Module.finrank_pos.ne' (Nat.succ_ne_zero i))
    omega
  set e := Fintype.equivOfCardEq hcard
  refine ZLattice.successiveMinimum_le (mul_pos hc0 ht)
    (v := fun m j ↦ mixedEmbedding K (y (e m) j)) (fun m ↦ ⟨?_, ?_⟩)
    ((mixedEmbedding.linearIndependent_pi hyind).comp _ e.injective)
  · obtain ⟨z, hz, hzx⟩ := (hx (e m).2).2
    set a : mixedSpace K := c⁻¹ • mixedEmbedding K (ω (e m).1)
    have ha : ∀ w, normAtPlace w a ≤ 1 := fun w ↦ by
      rw [normAtPlace_smul, normAtPlace_apply, abs_of_pos (inv_pos.2 hc0), inv_mul_le_one₀ hc0]
      rw [Basis.localizationLocalization_apply]
      exact apply_integralBasis_le w _
    have heq : (fun j ↦ mixedEmbedding K (y (e m) j)) = (c * t) • fun j ↦ a * z j := by
      ext1 j
      have hzj := congrFun hzx j
      simp only [Pi.smul_apply] at hzj
      simp only [y, a, Pi.smul_apply, smul_eq_mul, map_mul, ← hzj, smul_mul_assoc, mul_smul_comm,
        smul_smul]
      rw [mul_comm c t, mul_assoc, mul_inv_cancel₀ hc0.ne', mul_one]
    rw [heq]
    exact Set.smul_mem_smul_set (hBbal z hz a ha)
  · refine Submodule.mem_mixedImage.2 ⟨y (e m), ?_, rfl⟩
    have : y (e m) = (reducedIntegralBasis K (e m).1) • x (e m).2 := by
      simp only [y, ω, Basis.localizationLocalization_apply, algebraMap_smul]
    rw [this]
    exact Λ.smul_mem _ (hx _).1

omit [Fintype ι] in
open scoped Classical in
/-- **A bounded set holds finitely many points of `Λ`**: their mixed embeddings lie in a bounded
part of a discrete closed subgroup, and the mixed embedding is injective. -/
theorem finite_setOf_mem_of_isBounded [Finite ι] (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] (hB₃ : Bornology.IsBounded B) :
    {x : ι → K | x ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x j)) ∈ B}.Finite := by
  have : Fintype ι := Fintype.ofFinite ι
  have hfin : (B ∩ (Λ.mixedImage : Set (ι → mixedSpace K))).Finite := by
    refine Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hB₃ ?_
    have : DiscreteTopology Λ.mixedImage.toAddSubgroup :=
      inferInstanceAs (DiscreteTopology Λ.mixedImage)
    rw [← Submodule.coe_toAddSubgroup]
    exact AddSubgroup.isClosed_of_discreteTopology
  refine (hfin.preimage ?_).subset fun x hx ↦ ⟨hx.2, Submodule.mem_mixedImage.2 ⟨x, hx.1, rfl⟩⟩
  intro x _ y _ hxy
  funext j
  exact mixedEmbedding_injective K (congrFun hxy j)

open scoped Classical in
/-- **Each minimum is attained**, by finiteness alone: among the finitely many independent families
in `(μ i + 1) B` take one of least largest gauge; every admissible dilation below `μ i + 1` bounds
that gauge, so it is at most `μ i`, and the body is closed. -/
private theorem exists_mem_smul_successiveMinimum (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hB₄ : IsClosed B) (hi : i < Fintype.card ι) :
    ∃ x : Fin (i + 1) → ι → K, LinearIndependent K x ∧ ∀ k, x k ∈ Λ ∧
      (fun j ↦ mixedEmbedding K (x k j)) ∈ successiveMinimum Λ B i • B := by
  set m := successiveMinimum Λ B i with hmdef
  have hm : 0 < m := successiveMinimum_pos Λ hB₀ hB₁ hB₂ hB₃ hi
  have h₀ : B ∈ 𝓝 (0 : ι → mixedSpace K) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  have hbal : Balanced ℝ B := (balanced_iff_neg_mem hB₀).2 fun x hx ↦ hB₁ x hx
  -- Give the infimum lemma the actual set of admissible dilations.
  have hne : {t : ℝ | 0 < t ∧ ∃ x : Fin (i + 1) → ι → K,
      (∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B) ∧
        LinearIndependent K x}.Nonempty := exists_mem_admissible Λ hB₀ hB₁ hB₂ hB₃ hi
  set T := m + 1
  have hmono : ∀ {t : ℝ}, 0 < t → t ≤ T → t • B ⊆ T • B := fun ht htT ↦
    hbal.smul_mono (by rw [Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (by linarith)]; exact htT)
  set F := {x : ι → K | x ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x j)) ∈ T • B}
  set S : Set (Fin (i + 1) → ι → K) := {x | (∀ k, x k ∈ F) ∧ LinearIndependent K x}
  have hSfin : S.Finite :=
    (Set.Finite.pi fun _ ↦ finite_setOf_mem_of_isBounded Λ (hB₃.smul₀ T)).subset fun x hx ↦
      Set.mem_univ_pi.2 hx.1
  set g : (Fin (i + 1) → ι → K) → ℝ := fun x ↦
    Finset.univ.sup' Finset.univ_nonempty fun k ↦ gauge B (fun j ↦ mixedEmbedding K (x k j))
  have hSne : S.Nonempty := by
    obtain ⟨t₀, ⟨ht₀, y, hy, hyind⟩, ht₀T⟩ := exists_lt_of_csInf_lt hne (lt_add_one m)
    exact ⟨y, fun k ↦ ⟨(hy k).1, hmono ht₀ ht₀T.le (hy k).2⟩, hyind⟩
  obtain ⟨x, hxS, hxmin⟩ := Set.exists_min_image S g hSfin hSne
  have hgx : g x ≤ m := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t, ⟨ht, y, hy, hyind⟩, htlt⟩ :=
      exists_lt_of_csInf_lt hne (lt_min hcon (lt_add_one m))
    have hyS : y ∈ S :=
      ⟨fun k ↦ ⟨(hy k).1, hmono ht (htlt.le.trans (min_le_right _ _)) (hy k).2⟩, hyind⟩
    have hgy : g y ≤ t := Finset.sup'_le _ _ fun k _ ↦ gauge_le_of_mem ht.le (hy k).2
    linarith [hxmin y hyS, min_le_left (g x) T]
  refine ⟨x, hxS.2, fun k ↦ ⟨(hxS.1 k).1, ?_⟩⟩
  rw [← gauge_le_iff_mem_smul hB₀ hB₄ h₀ hm]
  exact (Finset.le_sup' (fun k ↦ gauge B (fun j ↦ mixedEmbedding K (x k j)))
    (Finset.mem_univ k)).trans hgx

open scoped Classical in
/-- **The minima over `K` are attained by one family**: there are `#ι` vectors of `Λ`, independent
over `K`, the `k`-th in `μ k B`. Each minimum is attained separately, and the family is assembled
one vector at a time: `k + 1` independent vectors realizing `μ k` contain one outside the span of
the `k` already chosen. -/
theorem exists_linearIndependent_mem_smul_successiveMinimum (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hB₄ : IsClosed B) :
    ∃ x : Fin (Fintype.card ι) → ι → K, LinearIndependent K x ∧ ∀ k, x k ∈ Λ ∧
      (fun j ↦ mixedEmbedding K (x k j)) ∈ successiveMinimum Λ B k • B := by
  suffices H : ∀ m ≤ Fintype.card ι, ∃ x : Fin m → ι → K, LinearIndependent K x ∧
      ∀ k : Fin m, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ successiveMinimum Λ B k • B from
    H _ le_rfl
  intro m
  induction m with
  | zero => exact fun _ ↦ ⟨Fin.elim0, linearIndependent_empty_type, fun k ↦ k.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨x, hxind, hx⟩ := ih (by omega)
    obtain ⟨y, hyind, hy⟩ :=
      exists_mem_smul_successiveMinimum (i := m) Λ hB₀ hB₁ hB₂ hB₃ hB₄ (by omega)
    have hex : ∃ j, y j ∉ Submodule.span K (Set.range x) := by
      by_contra hcon
      push Not at hcon
      have hle : Submodule.span K (Set.range y) ≤ Submodule.span K (Set.range x) :=
        Submodule.span_le.2 (Set.range_subset_iff.2 hcon)
      have h1 := Submodule.finrank_mono hle
      rw [finrank_span_eq_card hyind, Fintype.card_fin] at h1
      have h2 : finrank K (Submodule.span K (Set.range x)) ≤ Fintype.card (Fin m) :=
        finrank_range_le_card (R := K) x
      rw [Fintype.card_fin] at h2
      omega
    obtain ⟨j, hj⟩ := hex
    refine ⟨Fin.snoc x (y j), linearIndependent_finSnoc.2 ⟨hxind, hj⟩, Fin.lastCases ?_ fun k ↦ ?_⟩
    · simpa using hy j
    · simpa using hx k

end Lattice

end NumberField

end
end Upstream94

-- Upstream file DiophantineApproximation/FieldMinkowski.lean
section Upstream95
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.


/-!
# Minkowski's second theorem over a number field

For a number field `K` of degree `d`, an `𝓞 K`-submodule `Λ` of `Kⁱ` whose mixed embedding is a
lattice, and a symmetric convex body `B` in `(K ⊗ ℝ)ⁱ` balanced over every completion, the
successive minima `μ` over `K` of `FieldMinima.lean` satisfy

```text
2 ^ (d #ι) / (d #ι)! · covol Λ  ≤  c_K ^ (d #ι) · (μ 0 ⋯ μ (#ι - 1)) ^ d · vol B,
(μ 0 ⋯ μ (#ι - 1)) ^ d · vol B  ≤  2 ^ (d #ι) · covol Λ,
```

with `c_K` the largest house of a member of the integral basis. This is the content of the adelic
theorem of Bombieri–Vaaler and McFeat (Bombieri–Gubler, Theorem C.2.11) in the only generality the
Subspace Theorem uses, and it is proved from the real one, `ArithmeticHeights` 4.2, by the
comparisons of `FieldMinima.lean` and the monotonicity of the real minima. For an approximation
domain the ratio `vol B / covol Λ` is `Q` to the weight up to constants (Layer 4.1), and the
product of the minima is `Q` to minus the weight up to constants.

## Main results

* `NumberField.prod_successiveMinimum_pow_mul_measure_le`: the upper bound.
* `NumberField.covolume_le_prod_successiveMinimum_pow_mul_measure`: the lower bound.
* `NumberField.prod_successiveMinimum_approx_le` and `NumberField.le_prod_successiveMinimum_approx`:
  for an approximation domain, `(μ 0 ⋯ μ (#ι - 1)) ^ d` against `Q ^ (-weight)`, on both sides — the
  form Layer 4.3 consumes.

## Implementation notes

⚠ **The two bounds regroup the real minima in opposite directions.** The upper bound needs
`μ i ^ d ≤ λ (d i) ^ d ≤ λ (d i) ⋯ λ (d i + d - 1)`, the regrouping `Finset.prod_pow_le_prod_range`
of `ArithmeticHeights`; the lower bound needs `λ (d i + r) ≤ λ (d (i + 1) - 1) ≤ c_K μ i` for
`r < d`, which is the same regrouping the other way round, `prod_range_mul_le_prod_pow` below.
Both rest on the real minima being monotone below `d #ι`, and only the lower one on the body being
balanced over every completion.

⚠ **The bounds are stated multiplicatively**, as `ArithmeticHeights` states the real theorem, and
for any Haar measure; dividing by `vol B > 0` gives the roadmap's form. For an approximation domain
the measure is `volume`, and the lower bound on the product of the minima uses the comparison of
Layer 4.1 that carries no loss.

⚠ **Three acceptance tests.** Over `ℚ` the minima over the field are the real minima. In one
variable over `ℚ`, where `c_ℚ = 1` because the integral basis is `± 1`, both bounds are equalities,
`μ 0 · vol B = 2 · covol Λ`: the classical `|β| / a` for the interval `[-a, a]` and the lattice
`ℤ β`. And the minima vanish above `#ι`, so they are not monotone on all of `ℕ`, and every
statement is restricted to `i < #ι`.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Theorem C.2.11. J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Springer (1959),
Chapter VIII, Theorem V.

This is Layer 4.2 of the `DiophantineApproximation` roadmap.
-/

section

open Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace MeasureTheory

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
  {B : Set (ι → mixedSpace K)}

section Minkowski

/-- Regrouping a product of `d k` terms into `k` blocks of `d`, each bounded by one term. -/
private theorem prod_range_mul_le_prod_pow {f g : ℕ → ℝ} (hf0 : ∀ i, 0 ≤ f i)
    (hg0 : ∀ j, 0 ≤ g j) (d : ℕ) :
    ∀ k, (∀ j r, j < k → r < d → f (d * j + r) ≤ g j) →
      ∏ i ∈ Finset.range (d * k), f i ≤ ∏ j ∈ Finset.range k, g j ^ d := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro h
    rw [Nat.mul_succ, Finset.prod_range_add, Finset.prod_range_succ]
    refine mul_le_mul (ih fun j r hj hr ↦ h j r (by omega) hr) ?_
      (Finset.prod_nonneg fun i _ ↦ hf0 _) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hg0 j) d)
    calc ∏ r ∈ Finset.range d, f (d * k + r) ≤ ∏ _r ∈ Finset.range d, g k :=
          Finset.prod_le_prod₀ (fun r _ ↦ hf0 _) fun r hr ↦
            h k r (by omega) (Finset.mem_range.1 hr)
      _ = g k ^ d := by rw [Finset.prod_const, Finset.card_range]

open scoped Classical in
/-- The real minima are nonnegative: positive below the dimension, zero above it. -/
private theorem zlattice_successiveMinimum_nonneg (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (i : ℕ) : 0 ≤ ZLattice.successiveMinimum Λ.mixedImage B i := by
  rcases lt_or_ge i (finrank ℝ (ι → mixedSpace K)) with h | h
  · exact (ZLattice.successiveMinimum_pos Λ.mixedImage hB₀ hB₁ hB₂ hB₃ h).le
  · exact (ZLattice.successiveMinimum_eq_zero_of_le Λ.mixedImage B h).ge

open scoped Classical in
/-- **Minkowski's second theorem over `K`, the upper bound**: `(μ 0 ⋯ μ (#ι - 1)) ^ d · vol B` is
at most `2 ^ (d #ι)` times the covolume. From `μ i ≤ λ (d i)`, the regrouping
`λ (d i) ^ d ≤ λ (d i) ⋯ λ (d i + d - 1)` and the real theorem. -/
theorem prod_successiveMinimum_pow_mul_measure_le (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage]
    (μ : Measure (ι → mixedSpace K)) [μ.IsAddHaarMeasure] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) :
    (∏ i ∈ Finset.range (Fintype.card ι), successiveMinimum Λ B i) ^ finrank ℚ K *
        (μ B).toReal ≤
      2 ^ (finrank ℚ K * Fintype.card ι) * ZLattice.covolume Λ.mixedImage μ := by
  have hdim : finrank ℝ (ι → mixedSpace K) = finrank ℚ K * Fintype.card ι :=
    mixedEmbedding.finrank_pi
  have hAH := ZLattice.prod_successiveMinimum_mul_measure_le Λ.mixedImage μ hB₀ hB₁ hB₂ hB₃
  rw [hdim] at hAH
  refine le_trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg) hAH
  rw [← Finset.prod_pow]
  refine le_trans ?_ (Finset.prod_pow_le_prod_range
    (f := ZLattice.successiveMinimum Λ.mixedImage B) (N := finrank ℚ K * Fintype.card ι)
    (zlattice_successiveMinimum_nonneg Λ hB₀ hB₁ hB₂ hB₃)
    (fun i j hij hj ↦ ZLattice.successiveMinimum_le_of_le hij (hdim ▸ hj) hB₀ hB₁ hB₂)
    (finrank ℚ K) (Fintype.card ι) le_rfl)
  exact Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (successiveMinimum_nonneg _ _ _) _)
    fun i hi ↦ pow_le_pow_left₀ (successiveMinimum_nonneg _ _ _)
      (successiveMinimum_le_successiveMinimum_mixedImage Λ hB₀ hB₁ hB₂ hB₃
        (Finset.mem_range.1 hi)) _

open scoped Classical in
/-- **Minkowski's second theorem over `K`, the lower bound**: `2 ^ (d #ι) / (d #ι)!` times the
covolume is at most `c_K ^ (d #ι) (μ 0 ⋯ μ (#ι - 1)) ^ d · vol B`. From the real theorem and
`λ (d i + r) ≤ λ (d (i + 1) - 1) ≤ c_K μ i` for `r < d`, which is where the body is balanced over
every completion. -/
theorem covolume_le_prod_successiveMinimum_pow_mul_measure (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage]
    (μ : Measure (ι → mixedSpace K)) [μ.IsAddHaarMeasure] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hBbal : ∀ z ∈ B, ∀ a : mixedSpace K, (∀ w, normAtPlace w a ≤ 1) →
      (fun j ↦ a * z j) ∈ B) :
    2 ^ (finrank ℚ K * Fintype.card ι) / (finrank ℚ K * Fintype.card ι).factorial *
        ZLattice.covolume Λ.mixedImage μ ≤
      integralBasisHouse K ^ (finrank ℚ K * Fintype.card ι) *
        (∏ i ∈ Finset.range (Fintype.card ι), successiveMinimum Λ B i) ^ finrank ℚ K *
          (μ B).toReal := by
  have hdim : finrank ℝ (ι → mixedSpace K) = finrank ℚ K * Fintype.card ι :=
    mixedEmbedding.finrank_pi
  set c := integralBasisHouse K
  have hc0 : 0 ≤ c := zero_le_one.trans (one_le_integralBasisHouse K)
  have hAH := ZLattice.covolume_le_prod_successiveMinimum_mul_measure Λ.mixedImage μ hB₀ hB₁ hB₂
    hB₃
  rw [hdim] at hAH
  refine hAH.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
  calc ∏ i ∈ Finset.range (finrank ℚ K * Fintype.card ι),
        ZLattice.successiveMinimum Λ.mixedImage B i
      ≤ ∏ j ∈ Finset.range (Fintype.card ι), (c * successiveMinimum Λ B j) ^ finrank ℚ K := by
        refine prod_range_mul_le_prod_pow (zlattice_successiveMinimum_nonneg Λ hB₀ hB₁ hB₂ hB₃)
          (fun j ↦ mul_nonneg hc0 (successiveMinimum_nonneg _ _ _)) _ _ fun j r hj hr ↦ ?_
        refine le_trans ?_ (successiveMinimum_mixedImage_le_mul Λ hB₀ hB₁ hB₂ hB₃ hBbal hj)
        refine ZLattice.successiveMinimum_le_of_le ?_ ?_ hB₀ hB₁ hB₂
        · rw [Nat.mul_succ]; omega
        · rw [hdim]
          exact lt_of_lt_of_le (Nat.sub_lt (Nat.mul_pos Module.finrank_pos j.succ_pos) one_pos)
            (Nat.mul_le_mul_left _ hj)
    _ = c ^ (finrank ℚ K * Fintype.card ι) *
          (∏ i ∈ Finset.range (Fintype.card ι), successiveMinimum Λ B i) ^ finrank ℚ K := by
        rw [Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
          mul_pow, ← pow_mul, mul_comm (Fintype.card ι)]

end Minkowski

section Approximation

open scoped Classical in
/-- **The product of the minima of an approximation domain, upper bound**:
`(μ 0 ⋯ μ (#ι - 1)) ^ d` is at most a constant times `Q ^ (-weight)`, the constant depending on
`K`, `Sfin`, `#ι` and the determinants of the forms only. -/
theorem prod_successiveMinimum_approx_le {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    (∏ i ∈ Finset.range (Fintype.card ι),
        successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) i) ^ finrank ℚ K ≤
      2 ^ (finrank ℚ K * Fintype.card ι) *
        (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι) /
          approxConst Sfin L * Q ^ (-approxWeight Sfin c) := by
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  have hup := prod_successiveMinimum_pow_mul_measure_le (approxModule Sfin L c Q) volume
    (convex_approxBody L c Q) (fun x hx ↦ neg_mem_approxBody hx)
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ)⟩
    (isBounded_approxBody hLInf c Q)
  have hratio := le_volume_div_covolume hLInf hLFin c hQ
  set V := (volume (approxBody L c Q)).toReal
  set C := ZLattice.covolume (approxLattice Sfin L c Q)
  set P := ∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι
  have hC : 0 < C := ZLattice.covolume_pos _ _
  have hP : 0 < P := Finset.prod_pos fun v _ ↦ pow_pos (zero_lt_one.trans v.one_lt_absNorm) _
  have hA := approxConst_pos hLInf hLFin
  have hQw : 0 < Q ^ approxWeight Sfin c := Real.rpow_pos_of_pos hQ _
  have hV : 0 < V := by
    have : 0 < approxConst Sfin L * P⁻¹ * Q ^ approxWeight Sfin c := by positivity
    exact (div_pos_iff_of_pos_right hC).1 (this.trans_le hratio)
  rw [Real.rpow_neg hQ.le]
  have h1 : (∏ i ∈ Finset.range (Fintype.card ι),
      successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) i) ^ finrank ℚ K ≤
        2 ^ (finrank ℚ K * Fintype.card ι) * C / V := (le_div_iff₀ hV).2 hup
  refine h1.trans ?_
  have h2 : C / V ≤ (approxConst Sfin L * P⁻¹ * Q ^ approxWeight Sfin c)⁻¹ := by
    rw [← inv_div]
    exact inv_anti₀ (by positivity) hratio
  calc 2 ^ (finrank ℚ K * Fintype.card ι) * C / V
      = 2 ^ (finrank ℚ K * Fintype.card ι) * (C / V) := by ring
    _ ≤ 2 ^ (finrank ℚ K * Fintype.card ι) *
        (approxConst Sfin L * P⁻¹ * Q ^ approxWeight Sfin c)⁻¹ :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by field_simp

open scoped Classical in
/-- **The product of the minima of an approximation domain, lower bound**:
`(μ 0 ⋯ μ (#ι - 1)) ^ d` is at least a constant times `Q ^ (-weight)`. This is the form Layer 4.3
consumes: for weight negative it forces the last minimum up. It uses the upper comparison of
Layer 4.1, which carries no loss. -/
theorem le_prod_successiveMinimum_approx {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    2 ^ (finrank ℚ K * Fintype.card ι) / ((finrank ℚ K * Fintype.card ι).factorial *
        integralBasisHouse K ^ (finrank ℚ K * Fintype.card ι) * approxConst Sfin L) *
        Q ^ (-approxWeight Sfin c) ≤
      (∏ i ∈ Finset.range (Fintype.card ι),
        successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) i) ^ finrank ℚ K := by
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  have hlow := covolume_le_prod_successiveMinimum_pow_mul_measure (approxModule Sfin L c Q) volume
    (convex_approxBody L c Q) (fun x hx ↦ neg_mem_approxBody hx)
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ)⟩
    (isBounded_approxBody hLInf c Q) fun z hz a ha ↦ mul_mem_approxBody hz ha
  have hratio := volume_div_covolume_le hLInf hLFin c hQ
  set V := (volume (approxBody L c Q)).toReal
  set C := ZLattice.covolume (approxLattice Sfin L c Q)
  set D := finrank ℚ K * Fintype.card ι
  set h := integralBasisHouse K
  set M := (∏ i ∈ Finset.range (Fintype.card ι),
    successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) i) ^ finrank ℚ K
  have hC : 0 < C := ZLattice.covolume_pos _ _
  have hA := approxConst_pos hLInf hLFin
  have hQw : 0 < Q ^ approxWeight Sfin c := Real.rpow_pos_of_pos hQ _
  have hh : 0 < h := zero_lt_one.trans_le (one_le_integralBasisHouse K)
  have hDf : (0 : ℝ) < D.factorial := by exact_mod_cast D.factorial_pos
  have hM : 0 ≤ M := pow_nonneg (Finset.prod_nonneg fun i _ ↦ successiveMinimum_nonneg _ _ _) _
  rw [Real.rpow_neg hQ.le]
  have hV' : V ≤ approxConst Sfin L * Q ^ approxWeight Sfin c * C := (div_le_iff₀ hC).1 hratio
  have key : 2 ^ D / D.factorial * C ≤
      h ^ D * M * (approxConst Sfin L * Q ^ approxWeight Sfin c * C) :=
    hlow.trans (mul_le_mul_of_nonneg_left hV' (by positivity))
  rw [div_mul_eq_mul_div, div_le_iff₀ hDf] at key
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hkey : 2 ^ D * C ≤
      (h ^ D * M * (approxConst Sfin L * Q ^ approxWeight Sfin c) * D.factorial) * C := by
    nlinarith
  have hkey' := le_of_mul_le_mul_right hkey hC
  calc 2 ^ D * (Q ^ approxWeight Sfin c)⁻¹
      ≤ (h ^ D * M * (approxConst Sfin L * Q ^ approxWeight Sfin c) * D.factorial) *
          (Q ^ approxWeight Sfin c)⁻¹ :=
        mul_le_mul_of_nonneg_right hkey' (by positivity)
    _ = M * (D.factorial * h ^ D * approxConst Sfin L) := by field_simp

end Approximation

/-! ### Acceptance criteria -/

section Tests

/-- Every integral basis of `ℚ` is `± 1`, so `c_ℚ = 1`. -/
private theorem integralBasisHouse_rat : integralBasisHouse ℚ = 1 := by
  set b := reducedIntegralBasis ℚ
  have hcard : Fintype.card (Fin (finrank ℚ ℚ)) = 1 := by
    rw [Fintype.card_fin, Module.finrank_self]
  obtain ⟨r₀, hr₀⟩ := Fintype.card_eq_one_iff.1 hcard
  have key : ∀ r, house (b r : ℚ) = 1 := by
    intro r
    have hsum := b.sum_repr 1
    rw [Fintype.sum_eq_single r fun r' hr' ↦ absurd ((hr₀ r').trans (hr₀ r).symm) hr'] at hsum
    have hunit : IsUnit (Rat.ringOfIntegersEquiv (b r)) := by
      refine IsUnit.of_mul_eq_one (b.repr 1 r) ?_
      have := congrArg Rat.ringOfIntegersEquiv hsum
      rwa [zsmul_eq_mul, map_mul, map_intCast, map_one Rat.ringOfIntegersEquiv, Int.cast_id,
        mul_comm] at this
    rw [show ((b r : 𝓞 ℚ) : ℚ) = algebraMap (𝓞 ℚ) ℚ (b r) from rfl,
      ← Rat.ringOfIntegersEquiv_apply_coe, house_intCast]
    rcases Int.isUnit_iff.1 hunit with h | h <;> rw [h] <;> simp
  have : Nonempty (Fin (finrank ℚ ℚ)) := ⟨r₀⟩
  rw [integralBasisHouse, show (fun r ↦ house ((reducedIntegralBasis ℚ r : 𝓞 ℚ) : ℚ)) = fun _ ↦ 1
    from funext key, ciSup_const]

open scoped Classical in
/-- **Conformance: over `ℚ` the minima over the field are the real minima**, since `d = 1` makes
`λ i ≤ μ i ≤ λ (d i)` an equality. -/
example {ι : Type*} [Fintype ι] (Λ : Submodule (𝓞 ℚ) (ι → ℚ)) [DiscreteTopology Λ.mixedImage]
    [IsZLattice ℝ Λ.mixedImage] {B : Set (ι → mixedSpace ℚ)} (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) {i : ℕ}
    (hi : i < Fintype.card ι) :
    successiveMinimum Λ B i = ZLattice.successiveMinimum Λ.mixedImage B i := by
  refine le_antisymm ?_ (successiveMinimum_mixedImage_le Λ hB₀ hB₁ hB₂ hB₃ hi)
  simpa [Module.finrank_self] using
    successiveMinimum_le_successiveMinimum_mixedImage Λ hB₀ hB₁ hB₂ hB₃ hi

open scoped Classical in
/-- **Conformance: in one variable over `ℚ` both bounds are sharp**, `μ 0 · vol B = 2 · covol Λ`.
This pins the normalization `2 ^ (d #ι)` of the upper bound and the constant `c_ℚ = 1` of the
lower one. -/
example (Λ : Submodule (𝓞 ℚ) (Fin 1 → ℚ)) [DiscreteTopology Λ.mixedImage]
    [IsZLattice ℝ Λ.mixedImage] (μ : Measure (Fin 1 → mixedSpace ℚ)) [μ.IsAddHaarMeasure]
    {B : Set (Fin 1 → mixedSpace ℚ)} (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hBbal : ∀ z ∈ B, ∀ a : mixedSpace ℚ, (∀ w, normAtPlace w a ≤ 1) →
      (fun j ↦ a * z j) ∈ B) :
    successiveMinimum Λ B 0 * (μ B).toReal = 2 * ZLattice.covolume Λ.mixedImage μ := by
  have hup := prod_successiveMinimum_pow_mul_measure_le Λ μ hB₀ hB₁ hB₂ hB₃
  have hlow := covolume_le_prod_successiveMinimum_pow_mul_measure Λ μ hB₀ hB₁ hB₂ hB₃ hBbal
  simp only [Module.finrank_self, Fintype.card_fin, Finset.range_one, Finset.prod_singleton,
    pow_one, one_mul, integralBasisHouse_rat, Nat.factorial_one, Nat.cast_one, div_one] at hup hlow
  linarith

open scoped Classical in
/-- **Rejection: the minima are not monotone on all of `ℕ`.** They are positive below `#ι` and
vanish above it, so every statement about them carries `i < #ι`. -/
example [Nonempty ι] (Λ : Submodule (𝓞 K) (ι → K)) [DiscreteTopology Λ.mixedImage]
    [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) :
    ¬ Monotone (successiveMinimum Λ B) := by
  intro hmono
  have h0 := successiveMinimum_pos Λ hB₀ hB₁ hB₂ hB₃ Fintype.card_pos
  have hn := successiveMinimum_eq_zero_of_le Λ B (le_refl (Fintype.card ι))
  have := hmono (Nat.zero_le (Fintype.card ι))
  linarith

end Tests

end NumberField

end
end Upstream95

-- Upstream file DiophantineApproximation/ApproximationRank.lean
section Upstream96
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/



-- Used only inside proofs.



/-!
# The rank of an approximation domain

For a number field `K`, the span `V(Q) ⊆ Kⁱ` of the approximation domain of level `Q`
(`ApproximationDomain.lean`) is `NumberField.approxSpan`, and its dimension is the **rank** of the
domain (Bombieri–Gubler, Definition 7.5.11). The rank is the number of successive minima over `K`
of the domain that are at most `1`, and `V(Q)` is spanned by the vectors realizing them; this holds
for the points of any lattice `Λ` in any closed bounded symmetric convex body `B`, and is stated so
first. For exponents of negative weight, the lower bound of Minkowski's second theorem over `K`
(`FieldMinkowski.lean`), with every minimum replaced by the last, makes the last minimum at least a
positive power of `Q`, so the rank is at most `#ι - 1` at every large enough level — Lemma 7.5.12 in
parametric form. And a bounded range of levels contributes finitely many points, hence finitely
many subspaces `V(Q)`.

## Main results

* `NumberField.approxSpan`: `V(Q)`, the span of the approximation domain.
* `NumberField.successiveMinimum_le_one_iff` and `NumberField.finrank_span_setOf_mem`: `μ i ≤ 1`
  exactly when `i` is less than the dimension of the span of `Λ ∩ B`, which is therefore the number
  of minima at most `1`; `NumberField.finrank_approxSpan` for approximation domains.
* `NumberField.span_setOf_mem_eq_span_image` and `NumberField.approxSpan_eq_span_image`: the span
  is spanned by the vectors realizing the minima at most `1`.
* `NumberField.le_successiveMinimum_approx_pow`: the last minimum to the power `d #ι` is at least a
  constant times `Q ^ (-weight)`.
* `NumberField.eventually_finrank_approxSpan_lt` and `NumberField.eventually_approxSpan_ne_top`:
  for negative weight, the rank is less than `#ι` for all large `Q` (Bombieri–Gubler,
  Lemma 7.5.12).
* `NumberField.finite_approxDomain`, `NumberField.finite_biUnion_approxDomain` and
  `NumberField.finite_image_approxSpan`: a domain of positive level is finite, and the levels in
  `[Q₁, Q₂]` with `Q₁ > 0` contribute finitely many points and finitely many subspaces `V(Q)`.

## Implementation notes

⚠ **The lemma is stated along the levels, not along a sequence of solutions.** Bombieri–Gubler
state 7.5.12 for the heights `Q = H(x)` of a hypothetical infinite set of solutions, as
`1 ≤ rank ≤ n` for all but finitely many of them: the lower bound because `x` lies in its own
domain, and "for all but finitely many" by Northcott's theorem, which makes the heights large.
Neither is a statement about domains; what their proof shows about domains is that the rank is at
most `n` for every large enough level, and that is what is stated here. The rank can be `0`: over
`ℚ` with `c = -1` it is, past the level `1`.

⚠ **The rank is read from the minima through attainment.** `μ i ≤ 1` gives `i + 1` independent
points in `Λ ∩ B` only because the minima are attained, by one family, and `μ k B ⊆ B` for
`μ k ≤ 1`: the body is balanced. The converse needs nothing — the dilation `1` is admissible.
Counting the minima at most `1` and taking the largest index with `μ i ≤ 1`, the book's form, agree
because the minima are monotone below `#ι`.

⚠ **A bounded range of levels lies in one domain.** For `Q` in `[Q₁, Q₂]` every bound
`Q ^ c v i` is at most `max Q₂ Q₁⁻¹ ^ |c v i|`, so the domains all lie in the domain of the
exponents `|c|` at one level, which is the set of points of a lattice in a bounded body. `Q₁ > 0`
is needed: as `Q → 0` the bounds with `c v i < 0` blow up.

⚠ **Three acceptance tests.** Over `ℚ`, in one variable, with no finite place, the coordinate form
and `c = -1`, the rank is `1` exactly when `Q ≤ 1`: the domain is the set of integers of absolute
value at most `Q⁻¹`. So the conclusion is eventual and fails at `Q = 1`, where the weight is already
negative. With `c = 0` instead the domain is `ℤ ∩ [-1, 1]`, of rank `1`, and its minimum is exactly
`1`: the minima are counted at most `1`, not below it. And for the coordinate forms with `c = 0`,
of weight `0`, every domain contains the standard basis and the rank is `#ι` at every level: the
weight has to be negative, not merely nonpositive.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Definition 7.5.11 and Lemma 7.5.12.

This is Layer 4.3 of the `DiophantineApproximation` roadmap.
-/

section

open Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Filter

open scoped Pointwise

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

/-- **The span of an approximation domain**, `V(Q)` (Bombieri–Gubler, Definition 7.5.11): the
subspace of `Kⁱ` spanned by the domain of level `Q`. Its dimension is the **rank** of the domain. -/
def approxSpan (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) : Submodule K (ι → K) :=
  Submodule.span K (approxDomain Sfin L c Q)

variable [Fintype ι]

section Minima

variable {B : Set (ι → mixedSpace K)} {i : ℕ}

open scoped Classical in
/-- **A minimum is at most `1` exactly when the points of `Λ` in `B` span more than its index**:
`i + 1` independent points of `Λ` in `B` make the dilation `1` admissible, and conversely the first
`i + 1` vectors of a family realizing the minima lie in `μ k B ⊆ B`. -/
theorem successiveMinimum_le_one_iff (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hB₄ : IsClosed B) (hi : i < Fintype.card ι) :
    successiveMinimum Λ B i ≤ 1 ↔
      i < finrank K (Submodule.span K {x | x ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x j)) ∈ B}) := by
  set S := {x : ι → K | x ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x j)) ∈ B}
  have hbal : Balanced ℝ B := (balanced_iff_neg_mem hB₀).2 fun x hx ↦ hB₁ x hx
  constructor
  · intro h
    obtain ⟨x, hxind, hx⟩ :=
      exists_linearIndependent_mem_smul_successiveMinimum Λ hB₀ hB₁ hB₂ hB₃ hB₄
    have hle : i + 1 ≤ Fintype.card ι := hi
    have hyS : ∀ k : Fin (i + 1), x (Fin.castLE hle k) ∈ S := by
      intro k
      refine ⟨(hx _).1, ?_⟩
      have hk : ((Fin.castLE hle k : Fin (Fintype.card ι)) : ℕ) ≤ i := by
        simp only [Fin.val_castLE]; omega
      have hmk := successiveMinimum_le_of_le Λ hB₀ hB₁ hB₂ hB₃ hk hi
      have hpos := successiveMinimum_pos Λ hB₀ hB₁ hB₂ hB₃ (Fin.castLE hle k).isLt
      obtain ⟨b, hb, hbz⟩ := Set.mem_smul_set.1 (hx (Fin.castLE hle k)).2
      rw [← hbz]
      exact hbal.smul_mem (by rw [Real.norm_of_nonneg hpos.le]; exact hmk.trans h) hb
    have h1 := Submodule.finrank_mono
      (Submodule.span_mono (Set.range_subset_iff.2 hyS) :
        Submodule.span K (Set.range (x ∘ Fin.castLE hle)) ≤
          Submodule.span K S)
    rw [finrank_span_eq_card (hxind.comp _ (Fin.castLE_injective hle)), Fintype.card_fin] at h1
    omega
  · intro h
    obtain ⟨f, hfS, -, hfind⟩ := Submodule.exists_fun_fin_finrank_span_eq K S
    have hle : i + 1 ≤ finrank K (Submodule.span K S) := h
    refine successiveMinimum_le one_pos (x := fun k ↦ f (Fin.castLE hle k)) (fun k ↦ ?_)
      (hfind.comp _ (Fin.castLE_injective hle))
    exact ⟨(hfS _).1, by rw [one_smul]; exact (hfS _).2⟩

open scoped Classical in
/-- **The rank is the number of minima at most `1`**: the dimension of the span of the points of
`Λ` in `B` is the number of `i < #ι` with `μ i ≤ 1`. -/
theorem finrank_span_setOf_mem (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hB₄ : IsClosed B) :
    finrank K (Submodule.span K {x | x ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x j)) ∈ B}) =
      {i ∈ Finset.range (Fintype.card ι) | successiveMinimum Λ B i ≤ 1}.card := by
  set r := finrank K (Submodule.span K {x | x ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x j)) ∈ B})
  have hr : r ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans (finrank_fintype_fun_eq_card K).le
  have : {i ∈ Finset.range (Fintype.card ι) | successiveMinimum Λ B i ≤ 1} = Finset.range r := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, h⟩
      exact (successiveMinimum_le_one_iff Λ hB₀ hB₁ hB₂ hB₃ hB₄ hi).1 h
    · intro hi
      exact ⟨hi.trans_le hr,
        (successiveMinimum_le_one_iff Λ hB₀ hB₁ hB₂ hB₃ hB₄ (hi.trans_le hr)).2 hi⟩
  rw [this, Finset.card_range]

open scoped Classical in
/-- **The span is spanned by the vectors realizing the minima at most `1`**, for any family
realizing the minima (Bombieri–Gubler, proof of Lemma 7.5.12). -/
theorem span_setOf_mem_eq_span_image (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hB₄ : IsClosed B) {x : Fin (Fintype.card ι) → ι → K} (hxind : LinearIndependent K x)
    (hx : ∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ successiveMinimum Λ B k • B) :
    Submodule.span K {y | y ∈ Λ ∧ (fun j ↦ mixedEmbedding K (y j)) ∈ B} =
      Submodule.span K (x '' {k | successiveMinimum Λ B k ≤ 1}) := by
  set S := {y : ι → K | y ∈ Λ ∧ (fun j ↦ mixedEmbedding K (y j)) ∈ B}
  have hbal : Balanced ℝ B := (balanced_iff_neg_mem hB₀).2 fun x hx ↦ hB₁ x hx
  have hsub : x '' {k | successiveMinimum Λ B k ≤ 1} ⊆ S := by
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨(hx k).1, ?_⟩
    have hpos := successiveMinimum_pos Λ hB₀ hB₁ hB₂ hB₃ k.isLt
    obtain ⟨b, hb, hbz⟩ := Set.mem_smul_set.1 (hx k).2
    rw [← hbz]
    exact hbal.smul_mem (by rw [Real.norm_of_nonneg hpos.le]; exact hk) hb
  refine le_antisymm ?_ (Submodule.span_mono hsub)
  set r := finrank K (Submodule.span K S)
  have hr : r ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans (finrank_fintype_fun_eq_card K).le
  set y : Fin r → ι → K := x ∘ Fin.castLE hr
  have hy : ∀ k, y k ∈ x '' {k | successiveMinimum Λ B k ≤ 1} := fun k ↦
    ⟨Fin.castLE hr k, (successiveMinimum_le_one_iff Λ hB₀ hB₁ hB₂ hB₃ hB₄
      (Fin.castLE hr k).isLt).2 (by rw [Fin.val_castLE]; exact k.isLt), rfl⟩
  have hyS : Submodule.span K (Set.range y) ≤ Submodule.span K S :=
    Submodule.span_mono ((Set.range_subset_iff.2 hy).trans hsub)
  have heq : Submodule.span K (Set.range y) = Submodule.span K S :=
    Submodule.eq_of_le_of_finrank_eq hyS (by
      rw [finrank_span_eq_card (hxind.comp _ (Fin.castLE_injective hr)), Fintype.card_fin])
  rw [← heq]
  exact Submodule.span_mono (Set.range_subset_iff.2 hy)

end Minima

section Approximation

variable {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}

open scoped Classical in
/-- **A minimum of an approximation domain is at most `1` exactly when the rank exceeds its
index.** -/
theorem successiveMinimum_approx_le_one_iff
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) {i : ℕ} (hi : i < Fintype.card ι) :
    successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) i ≤ 1 ↔
      i < finrank K (approxSpan Sfin L c Q) := by
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  rw [approxSpan, approxDomain_eq Sfin L c hQ.le]
  exact successiveMinimum_le_one_iff _ (convex_approxBody L c Q)
    (fun x hx ↦ neg_mem_approxBody hx)
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ)⟩
    (isBounded_approxBody hLInf c Q) (isClosed_approxBody L c Q) hi

open scoped Classical in
/-- **The rank of an approximation domain is the number of its minima at most `1`**
(Bombieri–Gubler, proof of Lemma 7.5.12). -/
theorem finrank_approxSpan (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    finrank K (approxSpan Sfin L c Q) = {i ∈ Finset.range (Fintype.card ι) |
      successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) i ≤ 1}.card := by
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  rw [approxSpan, approxDomain_eq Sfin L c hQ.le]
  exact finrank_span_setOf_mem _ (convex_approxBody L c Q) (fun x hx ↦ neg_mem_approxBody hx)
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ)⟩
    (isBounded_approxBody hLInf c Q) (isClosed_approxBody L c Q)

open scoped Classical in
/-- **`V(Q)` is spanned by the vectors realizing the minima at most `1`**, for any family realizing
the minima of the domain (Bombieri–Gubler, proof of Lemma 7.5.12). -/
theorem approxSpan_eq_span_image (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) {x : Fin (Fintype.card ι) → ι → K} (hxind : LinearIndependent K x)
    (hx : ∀ k, x k ∈ approxModule Sfin L c Q ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈
      successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k • approxBody L c Q) :
    approxSpan Sfin L c Q = Submodule.span K
      (x '' {k | successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k ≤ 1}) := by
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  rw [approxSpan, approxDomain_eq Sfin L c hQ.le]
  exact span_setOf_mem_eq_span_image _ (convex_approxBody L c Q)
    (fun x hx ↦ neg_mem_approxBody hx)
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ)⟩
    (isBounded_approxBody hLInf c Q) (isClosed_approxBody L c Q) hxind hx

open scoped Classical in
/-- **The last minimum of an approximation domain is at least a constant times `Q` to minus the
weight**, all to the power `d #ι`: the lower bound of Minkowski's second theorem over `K` with every
minimum replaced by the last. For a negative weight it is a positive power of `Q`. -/
theorem le_successiveMinimum_approx_pow [Nonempty ι]
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    2 ^ (finrank ℚ K * Fintype.card ι) / ((finrank ℚ K * Fintype.card ι).factorial *
        integralBasisHouse K ^ (finrank ℚ K * Fintype.card ι) * approxConst Sfin L) *
        Q ^ (-approxWeight Sfin c) ≤
      successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (Fintype.card ι - 1) ^
        (finrank ℚ K * Fintype.card ι) := by
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  refine (le_prod_successiveMinimum_approx hLInf hLFin c hQ).trans ?_
  rw [mul_comm, pow_mul]
  refine pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦ successiveMinimum_nonneg _ _ _) ?_ _
  have hn : Fintype.card ι - 1 < Fintype.card ι := Nat.sub_lt Fintype.card_pos one_pos
  calc ∏ i ∈ Finset.range (Fintype.card ι),
        successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) i
      ≤ ∏ _i ∈ Finset.range (Fintype.card ι),
          successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (Fintype.card ι - 1) :=
        Finset.prod_le_prod₀ (fun i _ ↦ successiveMinimum_nonneg _ _ _) fun i hi ↦
          successiveMinimum_le_of_le _ (convex_approxBody L c Q)
            (fun x hx ↦ neg_mem_approxBody hx)
            ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ)⟩
            (isBounded_approxBody hLInf c Q) (by rw [Finset.mem_range] at hi; omega) hn
    _ = _ := by rw [Finset.prod_const, Finset.card_range]

variable (Sfin L) in
open scoped Classical in
/-- **The rank threshold** for exponents of weight at most `-η`: `2 max 1 (X ^ (1 / η))` with
`X = D! c_K ^ D approxConst / 2 ^ D` and `D = d #ι`. -/
noncomputable def rankThreshold (η : ℝ) : ℝ :=
  2 * max 1 (((finrank ℚ K * Fintype.card ι).factorial *
    integralBasisHouse K ^ (finrank ℚ K * Fintype.card ι) * approxConst Sfin L /
      2 ^ (finrank ℚ K * Fintype.card ι)) ^ η⁻¹)

open scoped Classical in
/-- **Bombieri–Gubler, Lemma 7.5.12, with an explicit level**: for exponents of weight at most
`-η < 0`, the rank of the approximation domain is less than `#ι` at every level
`Q ≥ rankThreshold Sfin L η` — the last minimum exceeds `1`. -/
theorem finrank_approxSpan_lt_of_rankThreshold_le
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {c : AbsoluteValue K ℝ → ι → ℝ} {η : ℝ}
    (hη : 0 < η) (hc : approxWeight Sfin c ≤ -η) {Q : ℝ} (hQ : rankThreshold Sfin L η ≤ Q) :
    finrank K (approxSpan Sfin L c Q) < Fintype.card ι := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [approxWeight] at hc
    linarith
  set D := finrank ℚ K * Fintype.card ι
  set X : ℝ := D.factorial * integralBasisHouse K ^ D * approxConst Sfin L / 2 ^ D with hX
  have hX0 : 0 < X := by
    have := approxConst_pos hLInf hLFin
    have := zero_lt_one.trans_le (one_le_integralBasisHouse K)
    positivity
  have hmax : X ^ η⁻¹ < Q := by
    have h1 : X ^ η⁻¹ ≤ max 1 (X ^ η⁻¹) := le_max_right _ _
    have h2 : 0 < max 1 (X ^ η⁻¹) := lt_max_of_lt_left one_pos
    rw [rankThreshold] at hQ
    linarith
  have hQ1 : 1 < Q := by
    rw [rankThreshold] at hQ
    linarith [le_max_left 1 (X ^ η⁻¹)]
  have hQ0 : 0 < Q := one_pos.trans hQ1
  have hkey : 1 < 2 ^ D / (D.factorial * integralBasisHouse K ^ D * approxConst Sfin L) *
      Q ^ (-approxWeight Sfin c) := by
    have h1 : X < Q ^ η := by
      have := Real.rpow_lt_rpow (Real.rpow_nonneg hX0.le _) hmax hη
      rwa [← Real.rpow_mul hX0.le, inv_mul_cancel₀ hη.ne', Real.rpow_one] at this
    have h2 : Q ^ η ≤ Q ^ (-approxWeight Sfin c) :=
      Real.rpow_le_rpow_of_exponent_le hQ1.le (by linarith)
    have hA : 2 ^ D / (D.factorial * integralBasisHouse K ^ D * approxConst Sfin L) = X⁻¹ := by
      rw [hX, inv_div]
    rw [hA, ← div_eq_inv_mul, one_lt_div hX0]
    linarith
  have hn : Fintype.card ι - 1 < Fintype.card ι := Nat.sub_lt Fintype.card_pos one_pos
  by_contra hcon
  push Not at hcon
  have hle := (successiveMinimum_approx_le_one_iff hLInf hLFin c hQ0 hn).2 (by omega)
  have hpow := pow_le_one₀ (n := D) (successiveMinimum_nonneg _ _ _) hle
  linarith [le_successiveMinimum_approx_pow hLInf hLFin c hQ0]

open scoped Classical in
/-- **Bombieri–Gubler, Lemma 7.5.12, in parametric form**: for exponents of negative weight, the
rank of the approximation domain is at most `n` at every large enough level — the last minimum
exceeds `1`. -/
theorem eventually_finrank_approxSpan_lt
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {c : AbsoluteValue K ℝ → ι → ℝ}
    (hc : approxWeight Sfin c < 0) :
    ∀ᶠ Q in atTop, finrank K (approxSpan Sfin L c Q) < Fintype.card ι := by
  filter_upwards [eventually_ge_atTop (rankThreshold Sfin L (-approxWeight Sfin c))] with Q hQ
  exact finrank_approxSpan_lt_of_rankThreshold_le hLInf hLFin (neg_pos.2 hc) (neg_neg _).ge hQ

open scoped Classical in
/-- **For exponents of negative weight, `V(Q)` is a proper subspace at every large enough
level.** This is the form Layer 6.1 consumes. -/
theorem eventually_approxSpan_ne_top
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {c : AbsoluteValue K ℝ → ι → ℝ}
    (hc : approxWeight Sfin c < 0) : ∀ᶠ Q in atTop, approxSpan Sfin L c Q ≠ ⊤ := by
  filter_upwards [eventually_finrank_approxSpan_lt hLInf hLFin hc] with Q hQ htop
  rw [htop, finrank_top, finrank_fintype_fun_eq_card] at hQ
  exact lt_irrefl _ hQ

/-- On a range `[Q₁, Q₂]` with `Q₁ > 0`, every bound `Q ^ e` is at most `max Q₂ Q₁⁻¹ ^ |e|`. -/
private theorem rpow_le_max_rpow_abs {Q₁ Q₂ Q : ℝ} (hQ₁ : 0 < Q₁) (h₁ : Q₁ ≤ Q) (h₂ : Q ≤ Q₂)
    (e : ℝ) : Q ^ e ≤ max Q₂ Q₁⁻¹ ^ |e| := by
  have hQ : 0 < Q := hQ₁.trans_le h₁
  rcases le_or_gt 0 e with he | he
  · rw [abs_of_nonneg he]
    exact (Real.rpow_le_rpow hQ.le h₂ he).trans
      (Real.rpow_le_rpow (hQ.le.trans h₂) (le_max_left _ _) he)
  · rw [abs_of_neg he]
    have : Q⁻¹ ^ (-e) = Q ^ e := by rw [Real.inv_rpow hQ.le, Real.rpow_neg hQ.le, inv_inv]
    rw [← this]
    exact (Real.rpow_le_rpow (inv_nonneg.2 hQ.le) ((inv_le_inv₀ hQ hQ₁).2 h₁)
      (neg_nonneg.2 he.le)).trans
      (Real.rpow_le_rpow (inv_nonneg.2 hQ₁.le) (le_max_right _ _) (neg_nonneg.2 he.le))

omit [Fintype ι] in
/-- Raising every bound enlarges the domain. -/
private theorem approxDomain_subset_of_le {c c' : AbsoluteValue K ℝ → ι → ℝ} {Q Q' : ℝ}
    (h : ∀ v i, Q ^ c v i ≤ Q' ^ c' v i) :
    approxDomain Sfin L c Q ⊆ approxDomain Sfin L c' Q' := fun _ hx ↦
  ⟨fun v i ↦ (hx.1 v i).trans (h _ _), fun v hv i ↦ (hx.2.1 v hv i).trans (h _ _), hx.2.2⟩

omit [Fintype ι] in
open scoped Classical in
/-- **An approximation domain of positive level is finite**: the points of a lattice in a bounded
body. -/
theorem finite_approxDomain [Finite ι]
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) : (approxDomain Sfin L c Q).Finite := by
  have : Fintype ι := Fintype.ofFinite ι
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  rw [approxDomain_eq Sfin L c hQ.le]
  exact finite_setOf_mem_of_isBounded _ (isBounded_approxBody hLInf c Q)

omit [Fintype ι] in
/-- **A bounded range of levels contributes finitely many points**: for `0 < Q₁`, the domains of
level in `[Q₁, Q₂]` all lie in the domain of the exponents `|c|` at the level `max Q₂ Q₁⁻¹`. -/
theorem finite_biUnion_approxDomain [Finite ι]
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ)
    {Q₁ Q₂ : ℝ} (hQ₁ : 0 < Q₁) :
    (⋃ Q ∈ Set.Icc Q₁ Q₂, approxDomain Sfin L c Q).Finite :=
  (finite_approxDomain hLInf hLFin (fun v i ↦ |c v i|)
    (lt_max_of_lt_right (inv_pos.2 hQ₁) : 0 < max Q₂ Q₁⁻¹)).subset
    (Set.iUnion₂_subset fun _ hQ ↦
      approxDomain_subset_of_le fun v i ↦ rpow_le_max_rpow_abs hQ₁ hQ.1 hQ.2 (c v i))

omit [Fintype ι] in
/-- **A bounded range of levels contributes finitely many subspaces `V(Q)`**: they are spans of
subsets of one finite set. This is how the levels below a threshold are disposed of in Layers 5.6
and 6.1. -/
theorem finite_image_approxSpan [Finite ι]
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ)
    {Q₁ Q₂ : ℝ} (hQ₁ : 0 < Q₁) : (approxSpan Sfin L c '' Set.Icc Q₁ Q₂).Finite := by
  refine (((finite_biUnion_approxDomain hLInf hLFin c (Q₂ := Q₂) hQ₁).finite_subsets).image
    (Submodule.span K)).subset ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact ⟨approxDomain Sfin L c Q,
    Set.subset_biUnion_of_mem (u := fun Q ↦ approxDomain Sfin L c Q) hQ, rfl⟩

end Approximation

/-! ### Acceptance criteria -/

section Tests

omit [NumberField K] [Fintype ι] in
/-- The coordinate forms take the value `0` or `1` at a standard basis vector. -/
private theorem apply_dualBasis_basisFun_le_one [Finite ι] [DecidableEq ι] (v : AbsoluteValue K ℝ)
    (i j : ι) : v ((Pi.basisFun K ι).dualBasis i (Pi.basisFun K ι j)) ≤ 1 := by
  rw [Basis.dualBasis_apply_self]
  split_ifs <;> simp

omit [Fintype ι] in
/-- At a level where every bound is at least `1`, the domain of the coordinate forms contains the
standard basis, so its rank is `#ι`. -/
private theorem approxSpan_dualBasis_eq_top [Finite ι] [DecidableEq ι]
    {Sfin : Finset (FinitePlace K)} {c : AbsoluteValue K ℝ → ι → ℝ} {Q : ℝ}
    (h : ∀ v i, 1 ≤ Q ^ c v i) :
    approxSpan Sfin (fun _ ↦ ⇑(Pi.basisFun K ι).dualBasis) c Q = ⊤ := by
  have hmem : ∀ j, Pi.basisFun K ι j ∈
      approxDomain Sfin (fun _ ↦ ⇑(Pi.basisFun K ι).dualBasis) c Q := by
    intro j
    refine ⟨fun v i ↦ (apply_dualBasis_basisFun_le_one v.1 i j).trans (h _ _),
      fun v _ i ↦ (apply_dualBasis_basisFun_le_one v.1 i j).trans (h _ _), fun v _ i ↦ ?_⟩
    rw [Pi.basisFun_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [eq_top_iff, ← (Pi.basisFun K ι).span_eq, approxSpan]
  exact Submodule.span_mono (Set.range_subset_iff.2 hmem)

/-- **Conformance: over `ℚ`, in one variable, the rank drops exactly past the level `1`.** With no
finite place, the coordinate form and `c = -1`, of weight `-1`, the domain of level `Q` is the set
of integers of absolute value at most `Q⁻¹`: it contains `1` for `Q ≤ 1` and is `{0}` for `Q > 1`.
So the conclusion of Lemma 7.5.12 holds from `Q > 1` on and fails at `Q = 1`: it is eventual, and
not uniform in the level. -/
example {Q : ℝ} (hQ : 0 < Q) :
    approxWeight (∅ : Finset (FinitePlace ℚ))
        (fun _ _ ↦ -1 : AbsoluteValue ℚ ℝ → Fin 1 → ℝ) = -1 ∧
      (finrank ℚ (approxSpan ∅ (fun _ ↦ ⇑(Pi.basisFun ℚ (Fin 1)).dualBasis) (fun _ _ ↦ -1) Q) = 1
        ↔ Q ≤ 1) := by
  refine ⟨?_, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have := InfinitePlace.sum_mult_eq (K := ℚ)
    rw [Module.finrank_self] at this
    simp only [approxWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
      Finset.card_empty, zero_smul, add_zero, mul_neg, mul_one, Finset.sum_neg_distrib, neg_inj]
    exact_mod_cast this
  · by_contra hcon
    push Not at hcon
    have hbot : approxSpan ∅ (fun _ ↦ ⇑(Pi.basisFun ℚ (Fin 1)).dualBasis)
        (fun _ _ ↦ (-1 : ℝ)) Q = ⊥ := by
      refine Submodule.span_eq_bot.2 fun x hx ↦ ?_
      obtain ⟨z, hz⟩ := FinitePlace.exists_eq_of_forall_apply_le_one fun v ↦
        hx.2.2 v (Finset.notMem_empty v) 0
      have hinf := hx.1 Rat.infinitePlace 0
      simp only [Rat.infinitePlace_apply, Basis.dualBasis_apply, Pi.basisFun_repr] at hinf
      have hlt : Q ^ (-1 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hcon (by norm_num)
      have hn : ((Rat.ringOfIntegersEquiv z : ℤ) : ℚ) = x 0 := by
        rw [Rat.ringOfIntegersEquiv_apply_coe, ← hz]
      rw [← hn] at hinf
      have h1 : |((Rat.ringOfIntegersEquiv z : ℤ) : ℝ)| < 1 := by
        have := hinf.trans_lt hlt
        exact_mod_cast this
      have h0 : (Rat.ringOfIntegersEquiv z : ℤ) = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
      funext i
      rw [Subsingleton.elim i 0, ← hn, h0]
      simp
    rw [hbot, finrank_bot] at h
    exact zero_ne_one h
  · rw [approxSpan_dualBasis_eq_top fun _ _ ↦
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hQ h (by norm_num), finrank_top,
      finrank_fintype_fun_eq_card, Fintype.card_fin]

open scoped Classical in
/-- **Rejection: the weight must be negative, not merely nonpositive.** For the coordinate forms and
`c = 0`, of weight `0`, every domain contains the standard basis, so the rank is `#ι` at every
level and never drops. -/
example (Sfin : Finset (FinitePlace K)) :
    approxWeight Sfin (0 : AbsoluteValue K ℝ → ι → ℝ) = 0 ∧
      ¬ ∀ᶠ Q in atTop, finrank K (approxSpan Sfin (fun _ ↦ ⇑(Pi.basisFun K ι).dualBasis) 0 Q) <
        Fintype.card ι := by
  refine ⟨by simp [approxWeight], fun hev ↦ ?_⟩
  obtain ⟨Q, hQ⟩ := hev.exists
  rw [approxSpan_dualBasis_eq_top fun _ _ ↦ by simp, finrank_top,
    finrank_fintype_fun_eq_card] at hQ
  exact lt_irrefl _ hQ

open scoped Classical in
/-- **Rejection: the minima are counted at most `1`, not below `1`.** Over `ℚ`, in one variable,
with no finite place, the coordinate form and `c = 0`, the domain is `ℤ ∩ [-1, 1]`: its rank is `1`
and its only minimum is exactly `1`, so counting the minima below `1` would give `0`. -/
example {Q : ℝ} (hQ : 0 < Q) :
    finrank ℚ (approxSpan ∅ (fun _ ↦ ⇑(Pi.basisFun ℚ (Fin 1)).dualBasis) 0 Q) = 1 ∧
      successiveMinimum (approxModule ∅ (fun _ ↦ ⇑(Pi.basisFun ℚ (Fin 1)).dualBasis) 0 Q)
        (approxBody (fun _ ↦ ⇑(Pi.basisFun ℚ (Fin 1)).dualBasis) 0 Q) 0 = 1 := by
  set L : AbsoluteValue ℚ ℝ → Fin 1 → Dual ℚ (Fin 1 → ℚ) :=
    fun _ ↦ ⇑(Pi.basisFun ℚ (Fin 1)).dualBasis
  have hLInf : ∀ w : InfinitePlace ℚ, LinearIndependent ℚ (L w.1) :=
    fun _ ↦ (Pi.basisFun ℚ (Fin 1)).dualBasis.linearIndependent
  have hLFin : ∀ v ∈ (∅ : Finset (FinitePlace ℚ)), LinearIndependent ℚ (L v.1) := by simp
  have hrank : finrank ℚ (approxSpan ∅ L 0 Q) = 1 := by
    rw [approxSpan_dualBasis_eq_top fun _ _ ↦ by simp, finrank_top, finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  refine ⟨hrank, le_antisymm ((successiveMinimum_approx_le_one_iff hLInf hLFin 0 hQ
    (by simp)).2 (by rw [hrank]; exact one_pos)) ?_⟩
  have hD : DiscreteTopology (approxLattice ∅ L 0 Q) :=
    discreteTopology_approxLattice hLFin 0 hQ.ne'
  have : DiscreteTopology (approxModule ∅ L 0 Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice ∅ L 0 Q) := isZLattice_approxLattice hLFin 0 hQ.ne'
  have : IsZLattice ℝ (approxModule ∅ L 0 Q).mixedImage := hZ
  refine le_successiveMinimum _ (convex_approxBody L 0 Q) (fun x hx ↦ neg_mem_approxBody hx)
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L 0 hQ)⟩
    (isBounded_approxBody hLInf 0 Q) (by simp) fun t ht x hx hind ↦ ?_
  obtain ⟨z, hz⟩ := FinitePlace.exists_eq_of_forall_apply_le_one fun v ↦
    (hx 0).1.2 v (Finset.notMem_empty v) 0
  have hn : ((Rat.ringOfIntegersEquiv z : ℤ) : ℚ) = x 0 0 := by
    rw [Rat.ringOfIntegersEquiv_apply_coe, ← hz]
  have hne : (Rat.ringOfIntegersEquiv z : ℤ) ≠ 0 := by
    intro h0
    refine hind.ne_zero 0 (funext fun i ↦ ?_)
    rw [Subsingleton.elim i 0, ← hn, h0]
    simp
  have hinf := (mem_smul_approxBody_iff ht).1 (hx 0).2 Rat.infinitePlace 0
  simp only [L, Fin.sum_univ_one, Basis.dualBasis_apply_self, ↓reduceIte, map_one, one_mul,
    normAtPlace_apply, Rat.infinitePlace_apply, Pi.zero_apply, Real.rpow_zero, mul_one] at hinf
  rw [← hn] at hinf
  have h1 : (1 : ℝ) ≤ |((Rat.ringOfIntegersEquiv z : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne
  have : |((Rat.ringOfIntegersEquiv z : ℤ) : ℝ)| ≤ t := by exact_mod_cast hinf
  linarith

end Tests

end NumberField

end
end Upstream96

-- Upstream file DiophantineApproximation/WedgeForm.lean
section Upstream97
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






-- Used only inside proofs.








/-!
# Exterior powers of a system of forms

For `p` linear forms `l 0, …, l (p - 1)` on `Kⁱ`, the wedge `l 0 ∧ ⋯ ∧ l (p - 1)` is a linear form
on `⋀^p Kⁱ`. It is read here in the Plücker coordinates of `ArithmeticHeights` 3.1, as a form on
`Set.powersetCard ι p → K` whose coefficients are the Plücker coordinates of the rows of
coefficients of the `l a`; on the wedge of `p` vectors it is the determinant of the matrix of
values, **Laplace's identity** (Bombieri–Gubler (7.16)), which is the Cauchy–Binet identity of
`ArithmeticHeights` 3.4. For a system of forms indexed by `ι` the wedges are indexed by the
`p`-subsets of `ι`, and they are independent when the forms are (Bombieri–Gubler 7.5.30); the
wedges `x J` of the members of a basis are independent too. And for a basis `x` of `Kⁱ`, the span
of the wedges `x J` of the `p`-subsets `J` that meet the first `k` indices, `k + p = #ι`, depends
only on the span of `x 0, …, x (k - 1)` and determines it (Lemma 7.5.33): it is the kernel of the
wedge of the last `p` coordinate forms of the basis. Finally, the two bounds for a determinant
that turn Laplace's identity into estimates at a place: `p!` times a bound on its terms, and the
bound itself at a nonarchimedean place.

## Main results

* `exteriorPower.wedgeForm` and `exteriorPower.wedgeForm_plucker`: the wedge of `p` forms, and
  Laplace's identity `(l 0 ∧ ⋯ ∧ l (p-1)) (y 0 ∧ ⋯ ∧ y (p-1)) = det (l a (y b))`.
* `exteriorPower.wedgeForms`: the wedges of a family of forms, indexed by the `p`-subsets.
* `exteriorPower.linearIndependent_wedgeForms` and `exteriorPower.linearIndependent_plucker_comp`:
  the wedges of independent forms, and of the members of a basis, are independent.
* `exteriorPower.wedgeSpan`, `exteriorPower.mem_span_iff_forall_plucker_mem_wedgeSpan` and
  `exteriorPower.wedgeSpan_eq_wedgeSpan_iff`: Lemma 7.5.33 — the span of the wedges meeting the
  first `k` indices determines, and is determined by, the span of the first `k` vectors.
* `exteriorPower.wedgeSpan_eq_ker`, `exteriorPower.plucker_topBlock_notMem_wedgeSpan` and
  `exteriorPower.finrank_wedgeSpan_add_one`: it is the kernel of the wedge of the last `p`
  coordinate forms, a hyperplane missing the wedge of the top block `exteriorPower.topBlock`.
* `Set.powersetCard.prod_prod_mem` and `Set.powersetCard.sum_sum_mem`: each member of `ι` lies in
  `(#ι - 1).choose (p - 1)` of the `p`-subsets.
* `AbsoluteValue.apply_det_le` and `AbsoluteValue.apply_det_le_of_isNonarchimedean`: the two bounds
  for a determinant.

## Implementation notes

⚠ **The exterior power is read in coordinates.** The approximation domains of Layer 4.1 live on
`κ → K` for a finite type `κ`, with forms in `Dual K (κ → K)`, and Layer 6.1 applies Layers 4.2,
4.3 and 5.6 to domains in `⋀^p Kⁱ`. So the exterior power is `Set.powersetCard ι p → K`, the
coordinates of `Module.Basis.exteriorPower` that `ArithmeticHeights` 3.1 uses, and the wedge of
forms is a form there; Mathlib's pairing of `⋀^p M` with `⋀^p (Dual R M)` enters only through the
Cauchy–Binet identity. `[LinearOrder ι]`, standing in `ArithmeticHeights` 3.1, names the wedge of
basis vectors a subset stands for; a different order changes each coordinate by a sign.

⚠ **Independence comes from a biorthogonal family, and the determinant is not needed.** The book
records that the wedges of independent forms are independent. Here that follows from vectors
`y j` with `l i (y j) = δ i j`: by Laplace's identity the wedges of the forms and of the `y j` are
biorthogonal too. The determinant of the system of wedges is a power of the determinant of the
system — the Sylvester–Franke theorem — but nothing downstream uses its value: the constants of
Layers 4.1–4.3 may depend on the forms, and they see the wedges only through their independence.

⚠ **Lemma 7.5.33 needs no pairing between `⋀^p` and `⋀^k`.** The book's proof identifies the span
of the wedges meeting the first `k` indices with the annihilator of `x 0 ∧ ⋯ ∧ x (k - 1)` under the
perfect pairing `⋀^p × ⋀^k → ⋀^{#ι}`. The dual route is shorter: with `f` the coordinate forms of
the basis, the span is the kernel of the single form `f k ∧ ⋯ ∧ f (#ι - 1)`, since the wedges `x J`
form a basis biorthogonal to the wedges of the `f`; and a vector `u` lies in the span of the first
`k` vectors exactly when every wedge through `u` lies in that kernel — if `f j₀ u ≠ 0` for some
`j₀ ≥ k`, replacing `x j₀` by `u` in the top block gives a wedge on which the form is `f j₀ u`, by
Cramer's rule. So the span determines `W` directly, and `W` determines it because every generator
has a factor in `W`, on which the last coordinate forms of any other basis of the same `W` vanish.

⚠ **Two acceptance tests.** In two variables the wedge of two forms on the wedge of two vectors is
the `2 × 2` determinant with the forms along the rows: that pins the orientation of Laplace's
identity. And in `ℚ³` with `k = 1` the wedge `e₀ ∧ (e₁ + e₂)` lies in the span of the wedges
meeting the first index while the top wedge `e₁ ∧ e₂` does not: the span is of the wedges that
*meet* the first `k` indices, which would be `0` here if it were those contained in them.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
7.5.2, (7.16), 7.5.30 and Lemma 7.5.33.

This is Layer 4.5 (infrastructure) of the `DiophantineApproximation` roadmap.
-/

section

open Module

namespace AbsoluteValue

variable {K : Type*} [Field K]

/-- The sign of a permutation does not change an absolute value. -/
private theorem apply_sign_smul (v : AbsoluteValue K ℝ) {p : ℕ} (σ : Equiv.Perm (Fin p)) (a : K) :
    v (Equiv.Perm.sign σ • a) = v a := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- **The determinant is at most `p!` times a bound on its terms.** -/
theorem apply_det_le (v : AbsoluteValue K ℝ) {p : ℕ} (M : Matrix (Fin p) (Fin p) K) {b : ℝ}
    (h : ∀ σ : Equiv.Perm (Fin p), ∏ i, v (M (σ i) i) ≤ b) : v M.det ≤ p.factorial * b := by
  rw [Matrix.det_apply]
  calc v (∑ σ : Equiv.Perm (Fin p), Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin p), v (Equiv.Perm.sign σ • ∏ i, M (σ i) i) := v.sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin p), b := Finset.sum_le_sum fun σ _ ↦ by
        rw [apply_sign_smul, map_prod]; exact h σ
    _ = p.factorial * b := by simp [Fintype.card_perm]

/-- **A nonarchimedean determinant is at most a common bound on its terms.** -/
theorem apply_det_le_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {p : ℕ} (M : Matrix (Fin p) (Fin p) K) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ σ : Equiv.Perm (Fin p), ∏ i, v (M (σ i) i) ≤ b) : v M.det ≤ b := by
  rw [Matrix.det_apply]
  refine Finset.sum_induction _ (fun y ↦ v y ≤ b) (fun a c ha hc ↦ (hv a c).trans (max_le ha hc))
    (by simpa using hb) fun σ _ ↦ ?_
  rw [apply_sign_smul, map_prod]
  exact h σ

end AbsoluteValue

namespace Set.powersetCard

/-- A product over the members of a subset, as a product over its enumeration in order. -/
@[to_additive /-- A sum over the members of a subset, as a sum over its enumeration in order. -/]
theorem prod_comp_ofFinEmbEquiv_symm {ι : Type*} [LinearOrder ι] {M : Type*} [CommMonoid M]
    {p : ℕ} (T : Set.powersetCard ι p) (g : ι → M) :
    ∏ a, g (Set.powersetCard.ofFinEmbEquiv.symm T a) = ∏ t ∈ (T : Finset ι), g t := by
  refine (Fintype.prod_equiv ((T : Finset ι).orderIsoOfFin T.prop).toEquiv _
    (fun t : (T : Finset ι) ↦ g t) fun a ↦ ?_).trans (Finset.prod_coe_sort _ _)
  exact congrArg g (Finset.coe_orderIsoOfFin_apply _ _ a).symm

variable {ι : Type*} [Fintype ι]

/-- **Double counting**: each member of `ι` lies in `(#ι - 1).choose (p - 1)` of the `p`-subsets. -/
@[to_additive /-- **Double counting**: each member of `ι` lies in `(#ι - 1).choose (p - 1)` of
the `p`-subsets. -/]
theorem prod_prod_mem {M : Type*} [CommMonoid M] (g : ι → M) {p : ℕ} (hp : 0 < p) :
    ∏ T : Set.powersetCard ι p, ∏ t ∈ (T : Finset ι), g t =
      (∏ t, g t) ^ (Fintype.card ι - 1).choose (p - 1) := by
  classical
  rw [← Finset.prod_subtype (Finset.powersetCard p Finset.univ)
    (p := (· ∈ Set.powersetCard ι p)) (fun s ↦ by simp [Set.powersetCard.mem_iff])
    (f := fun s ↦ ∏ t ∈ s, g t)]
  rw [Finset.prod_comm' (t' := Finset.univ)
    (s' := fun t ↦ (Finset.powersetCard p Finset.univ).filter ({t} ⊆ ·))
    (fun s t ↦ by simp)]
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [Finset.prod_const, Finset.card_filter_powersetCard_subset _ _ _ (by simp)
    (by rw [Finset.card_singleton]; exact hp)]
  simp

end Set.powersetCard

namespace exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The wedge of `p` forms**, `l 0 ∧ ⋯ ∧ l (p - 1)`, as a form on the Plücker coordinates: its
coefficient at a `p`-subset `s` is the Plücker coordinate at `s` of the rows of coefficients of the
`l a`. -/
noncomputable def wedgeForm (p : ℕ) (l : Fin p → Dual K (ι → K)) :
    Dual K (Set.powersetCard ι p → K) :=
  ∑ s, plucker p (fun a j ↦ l a (Pi.basisFun K ι j)) s • LinearMap.proj s

/-- The wedge of forms evaluated on a coordinate vector. -/
theorem wedgeForm_apply (p : ℕ) (l : Fin p → Dual K (ι → K)) (z : Set.powersetCard ι p → K) :
    wedgeForm p l z = ∑ s, plucker p (fun a j ↦ l a (Pi.basisFun K ι j)) s * z s := by
  simp [wedgeForm]

/-- **Laplace's identity** (Bombieri–Gubler (7.16)): the wedge of `p` forms on the wedge of `p`
vectors is the determinant of the matrix of values. It is the Cauchy–Binet identity of
`ArithmeticHeights` 3.4. -/
theorem wedgeForm_plucker (p : ℕ) (l : Fin p → Dual K (ι → K)) (y : Fin p → ι → K) :
    wedgeForm p l (plucker p y) = (Matrix.of fun a b ↦ l a (y b)).det := by
  rw [wedgeForm_apply, sum_plucker_mul_plucker]
  congr 1
  ext a b
  simp only [Matrix.of_apply, dotProduct]
  conv_rhs => rw [← (Pi.basisFun K ι).sum_repr (y b)]
  simp [map_sum, mul_comm]

/-- **The wedges of a family of forms**: for each `p`-subset `T` of the indices, the wedge of the
forms indexed by `T`, in increasing order. -/
noncomputable def wedgeForms {κ : Type*} [LinearOrder κ] (l : κ → Dual K (ι → K)) (p : ℕ) :
    Set.powersetCard κ p → Dual K (Set.powersetCard ι p → K) :=
  fun T ↦ wedgeForm p (l ∘ Set.powersetCard.ofFinEmbEquiv.symm T)

/-- Laplace's identity for the wedges of a family of forms. -/
theorem wedgeForms_plucker {κ : Type*} [LinearOrder κ] (l : κ → Dual K (ι → K)) (p : ℕ)
    (T : Set.powersetCard κ p) (y : Fin p → ι → K) :
    wedgeForms l p T (plucker p y) =
      (Matrix.of fun a b ↦ l (Set.powersetCard.ofFinEmbEquiv.symm T a) (y b)).det :=
  wedgeForm_plucker p _ y

/-- **Biorthogonality is inherited by the wedges**: if `l i (y j) = δ i j`, the wedge of the forms
indexed by `T` on the wedge of the vectors indexed by `T'` is `δ T T'`. -/
theorem wedgeForms_plucker_eq_ite {κ : Type*} [LinearOrder κ] {l : κ → Dual K (ι → K)}
    {y : κ → ι → K} (h : ∀ i j, l i (y j) = if i = j then 1 else 0) (p : ℕ)
    (T T' : Set.powersetCard κ p) :
    wedgeForms l p T (plucker p (y ∘ Set.powersetCard.ofFinEmbEquiv.symm T')) =
      if T = T' then 1 else 0 := by
  rw [wedgeForms_plucker]
  split_ifs with hT
  · subst hT
    convert Matrix.det_one (R := K) (n := Fin p)
    ext a b
    simp only [Matrix.of_apply, Function.comp_apply, h, Matrix.one_apply,
      (Set.powersetCard.ofFinEmbEquiv.symm T).injective.eq_iff]
  · obtain ⟨t, htT, htT'⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne T T').1 hT
    obtain ⟨a, ha⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T t).2 htT
    refine Matrix.det_eq_zero_of_row_eq_zero a fun b ↦ ?_
    simp only [Matrix.of_apply, Function.comp_apply, h, ha]
    rw [ite_eq_right_iff]
    rintro rfl
    exact (htT' ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T' _).1 ⟨b, rfl⟩)).elim


/-- A family of forms with a biorthogonal family of vectors is linearly independent. -/
private theorem linearIndependent_of_apply_eq_ite {V κ : Type*} [AddCommGroup V] [Module K V]
    [Finite κ] [DecidableEq κ] {l : κ → Dual K V} {y : κ → V}
    (h : ∀ i j, l i (y j) = if i = j then 1 else 0) : LinearIndependent K l := by
  have := Fintype.ofFinite κ
  refine Fintype.linearIndependent_iff.2 fun g hg i ↦ ?_
  have := congrArg (fun φ : Dual K V ↦ φ (y i)) hg
  simpa [Finset.sum_apply, h] using this

/-- A family of vectors with a biorthogonal family of forms is linearly independent. -/
private theorem linearIndependent_of_apply_eq_ite' {V κ : Type*} [AddCommGroup V] [Module K V]
    [Finite κ] [DecidableEq κ] {l : κ → Dual K V} {y : κ → V}
    (h : ∀ i j, l i (y j) = if i = j then 1 else 0) : LinearIndependent K y := by
  have := Fintype.ofFinite κ
  refine Fintype.linearIndependent_iff.2 fun g hg j ↦ ?_
  have := congrArg (l j) hg
  simpa [map_sum, h, eq_comm] using this

/-- Independent forms have a biorthogonal family of vectors. -/
private theorem exists_apply_eq_ite_of_linearIndependent {ι : Type*} [Finite ι] [DecidableEq ι]
    {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l) :
    ∃ y : ι → ι → K, ∀ i j, l i (y j) = if i = j then 1 else 0 := by
  have := Fintype.ofFinite ι
  let b : Basis ι K (Dual K (ι → K)) :=
    Basis.mk hl (hl.span_eq_top_of_card_eq_finrank' (by simp)).ge
  refine ⟨fun j ↦ (Module.evalEquiv K (ι → K)).symm (b.dualBasis j), fun i j ↦ ?_⟩
  have hb : l i = b i := by simp [b]
  rw [hb, Module.apply_evalEquiv_symm_apply, Basis.dualBasis_apply_self]

omit [LinearOrder ι] in
/-- The coordinate forms of a basis are biorthogonal to it. -/
private theorem exists_apply_eq_ite_of_linearIndependent' {x : Fin (Fintype.card ι) → ι → K}
    (hx : LinearIndependent K x) :
    ∃ f : Fin (Fintype.card ι) → Dual K (ι → K), ∀ i j, f i (x j) = if i = j then 1 else 0 := by
  let b : Basis (Fin (Fintype.card ι)) K (ι → K) :=
    Basis.mk hx (hx.span_eq_top_of_card_eq_finrank' (by simp)).ge
  refine ⟨b.coord, fun i j ↦ ?_⟩
  have hb : x j = b j := by simp [b]
  rw [hb, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl


/-- **The wedges of independent forms are independent** (Bombieri–Gubler 7.5.30). -/
theorem linearIndependent_wedgeForms {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l)
    (p : ℕ) : LinearIndependent K (wedgeForms l p) := by
  classical
  obtain ⟨y, hy⟩ := exists_apply_eq_ite_of_linearIndependent hl
  exact linearIndependent_of_apply_eq_ite (wedgeForms_plucker_eq_ite hy p)

/-- **The wedges of the members of a basis are independent**: for a basis `x` of `ι → K`, the
Plücker vectors `x J` of the `p`-subsets `J` of the indices. -/
theorem linearIndependent_plucker_comp {x : Fin (Fintype.card ι) → ι → K}
    (hx : LinearIndependent K x) (p : ℕ) :
    LinearIndependent K fun J : Set.powersetCard (Fin (Fintype.card ι)) p ↦
      plucker p (x ∘ Set.powersetCard.ofFinEmbEquiv.symm J) := by
  classical
  obtain ⟨f, hf⟩ := exists_apply_eq_ite_of_linearIndependent' hx
  exact linearIndependent_of_apply_eq_ite' (wedgeForms_plucker_eq_ite hf p)

/-- **The wedge of integral vectors is integral** at a nonarchimedean place: each Plücker
coordinate is a determinant of coordinates. -/
theorem apply_plucker_le_one {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) {p : ℕ}
    {y : Fin p → ι → K} (hy : ∀ b i, v (y b i) ≤ 1) (s : Set.powersetCard ι p) :
    v (plucker p y s) ≤ 1 := by
  rw [plucker_apply]
  exact AbsoluteValue.apply_det_le_of_isNonarchimedean hv _ zero_le_one fun σ ↦
    Finset.prod_le_one₀ (fun _ _ ↦ v.nonneg _) fun _ _ ↦ hy _ _

/-! ### The wedges of a basis away from the top block -/

section Subspace

variable {N : ℕ}

/-- **The span of the wedges that meet the first `k` indices** (Bombieri–Gubler, Lemma 7.5.33): for
a family `x` of `N` vectors, the span in the Plücker coordinates of the wedges `x J` of the
`p`-subsets `J` of the indices that contain an index below `k`. -/
noncomputable def wedgeSpan (k p : ℕ) (x : Fin N → ι → K) :
    Submodule K (Set.powersetCard ι p → K) :=
  Submodule.span K ((fun J ↦ plucker p (x ∘ Set.powersetCard.ofFinEmbEquiv.symm J)) ''
    {J : Set.powersetCard (Fin N) p | ∃ j ∈ J, (j : ℕ) < k})

omit [Fintype ι] [LinearOrder ι] in
/-- The last `p` of `k + p = N` indices, in order. -/
def topBlockEmb {k p : ℕ} (h : k + p = N) : Fin p ↪o Fin N :=
  OrderEmbedding.ofStrictMono (fun a ↦ ⟨k + a, by omega⟩) fun _ _ hab ↦
    Fin.mk_lt_mk.2 (Nat.add_lt_add_left (Fin.lt_def.1 hab) k)

omit [Fintype ι] [LinearOrder ι] in
/-- The `a`-th index of the top block is `k + a`. -/
theorem topBlockEmb_apply {k p : ℕ} (h : k + p = N) (a : Fin p) :
    (topBlockEmb h a : ℕ) = k + a := rfl

omit [Fintype ι] [LinearOrder ι] in
/-- **The top block** `{k, …, N - 1}` of `k + p = N` indices, as a `p`-subset. -/
def topBlock {k p : ℕ} (h : k + p = N) : Set.powersetCard (Fin N) p :=
  Set.powersetCard.ofFinEmbEquiv (topBlockEmb h)

omit [Fintype ι] [LinearOrder ι] in
private theorem ofFinEmbEquiv_symm_top {k p : ℕ} (h : k + p = N) :
    Set.powersetCard.ofFinEmbEquiv.symm (topBlock h) = topBlockEmb h :=
  Equiv.symm_apply_apply _ _

omit [Fintype ι] [LinearOrder ι] in
/-- An index lies in the top block exactly when it is at least `k`. -/
theorem mem_topBlock {k p : ℕ} (h : k + p = N) {j : Fin N} : j ∈ topBlock h ↔ k ≤ (j : ℕ) := by
  rw [topBlock, Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
  refine ⟨?_, fun hj ↦ ⟨⟨j - k, by omega⟩, Fin.ext (by simp [topBlockEmb_apply]; omega)⟩⟩
  rintro ⟨a, rfl⟩
  simp [topBlockEmb_apply]

omit [Fintype ι] [LinearOrder ι] in
/-- **A `p`-subset other than the top block meets the first `k` indices.** -/
theorem exists_lt_of_ne_topBlock {k p : ℕ} (h : k + p = N) {J : Set.powersetCard (Fin N) p}
    (hJ : J ≠ topBlock h) : ∃ j ∈ J, (j : ℕ) < k := by
  by_contra! hc
  exact hJ (Set.powersetCard.eq_iff_subset.2 fun j hj ↦ (mem_topBlock h).2 (hc j hj))

omit [LinearOrder ι] in
private theorem card_powersetCard_fin (p : ℕ) :
    Fintype.card (Set.powersetCard (Fin (Fintype.card ι)) p) =
      Fintype.card (Set.powersetCard ι p) := by
  rw [Fintype.card_eq_nat_card (α := Set.powersetCard (Fin _) p),
    Fintype.card_eq_nat_card (α := Set.powersetCard ι p), Set.powersetCard.card,
    Set.powersetCard.card, Nat.card_fin, Nat.card_eq_fintype_card]

variable {x : Fin (Fintype.card ι) → ι → K} {f : Fin (Fintype.card ι) → Dual K (ι → K)}

/-- **A vector lies in the span of the first `k` members of a basis exactly when every wedge
through it is killed by the wedge of the last `p` coordinate forms.** -/
private theorem mem_span_iff_forall_wedgeForms_eq_zero (hx : LinearIndependent K x)
    (hf : ∀ i j, f i (x j) = if i = j then 1 else 0) {k p : ℕ} (h : k + p = Fintype.card ι)
    (u : ι → K) :
    u ∈ Submodule.span K (x '' {j | (j : ℕ) < k}) ↔
      ∀ (ω : Fin p → ι → K) (b : Fin p), ω b = u →
        wedgeForms f p (topBlock h) (plucker p ω) = 0 := by
  have hform : ∀ ω : Fin p → ι → K, wedgeForms f p (topBlock h) (plucker p ω) =
      (Matrix.of fun a b ↦ f (topBlockEmb h a) (ω b)).det := fun ω ↦ by
    rw [wedgeForms_plucker, ofFinEmbEquiv_symm_top]
  -- the last `p` coordinate forms vanish on the span of the first `k` vectors
  have hvan : ∀ a : Fin p, Submodule.span K (x '' {j | (j : ℕ) < k}) ≤ LinearMap.ker
      (f (topBlockEmb h a)) := fun a ↦ by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, hf, ite_eq_right_iff]
    intro hja
    have := topBlockEmb_apply h a
    rw [hja] at this
    simp only [Set.mem_ofPred_eq] at hj
    omega
  refine ⟨fun hu ω b hb ↦ ?_, fun H ↦ ?_⟩
  · rw [hform]
    refine Matrix.det_eq_zero_of_column_eq_zero b fun a ↦ ?_
    rw [Matrix.of_apply, hb]
    exact hvan a hu
  · by_contra hu
    -- some coordinate of `u` beyond the first `k` is nonzero
    have hsum : u = ∑ j, f j u • x j := by
      have hsp := hx.span_eq_top_of_card_eq_finrank' (by simp)
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1
        (hsp ▸ Submodule.mem_top : u ∈ Submodule.span K (Set.range x))
      have hcf : ∀ i, f i u = c i := fun i ↦ by
        rw [← hc, map_sum]
        simp [hf]
      simp_rw [hcf]
      exact hc.symm
    obtain ⟨j₀, hj₀k, hj₀⟩ : ∃ j₀ : Fin (Fintype.card ι), k ≤ (j₀ : ℕ) ∧ f j₀ u ≠ 0 := by
      by_contra! hc
      refine hu ?_
      rw [hsum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hj : (j : ℕ) < k
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
      · rw [hc j (by omega), zero_smul]
        exact Submodule.zero_mem _
    set a₀ : Fin p := ⟨j₀ - k, by omega⟩ with ha₀
    have htop : topBlockEmb h a₀ = j₀ := Fin.ext (by simp [topBlockEmb_apply, ha₀]; omega)
    have H₀ := H (Function.update (x ∘ topBlockEmb h) a₀ u) a₀ (Function.update_self _ _ _)
    rw [hform] at H₀
    have hmat : (Matrix.of fun a b ↦
          f (topBlockEmb h a) (Function.update (x ∘ topBlockEmb h) a₀ u b)) =
        (1 : Matrix (Fin p) (Fin p) K).updateCol a₀ fun a ↦ f (topBlockEmb h a) u := by
      ext a b
      by_cases hb : b = a₀
      · subst hb
        simp
      · simp [Function.update_of_ne hb, Matrix.updateCol_ne hb, hf, Matrix.one_apply,
          (topBlockEmb h).injective.eq_iff]
    rw [hmat, ← Matrix.cramer_apply, Matrix.cramer_one] at H₀
    exact hj₀ (htop ▸ H₀)

/-- **The span of the wedges meeting the first `k` indices is a hyperplane**: the kernel of the
wedge of the last `p` coordinate forms of the basis (the book's annihilator of
`x 0 ∧ ⋯ ∧ x (k - 1)`, read on the dual side). -/
theorem wedgeSpan_eq_ker (hx : LinearIndependent K x)
    (hf : ∀ i j, f i (x j) = if i = j then 1 else 0) {k p : ℕ} (h : k + p = Fintype.card ι) :
    wedgeSpan k p x = LinearMap.ker (wedgeForms f p (topBlock h)) := by
  classical
  refine le_antisymm (Submodule.span_le.2 ?_) fun z hz ↦ ?_
  · rintro _ ⟨J, ⟨j, hjJ, hjk⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, wedgeForms_plucker_eq_ite hf, ite_eq_right_iff]
    rintro rfl
    exact absurd ((mem_topBlock h).1 hjJ) (by omega)
  · have hind := linearIndependent_plucker_comp hx p
    have hsp := hind.span_eq_top_of_card_eq_finrank'
      (by rw [card_powersetCard_fin, Module.finrank_fintype_fun_eq_card])
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1
      (hsp ▸ Submodule.mem_top : z ∈ Submodule.span K (Set.range _))
    have hc₀ : c (topBlock h) = 0 := by
      rw [LinearMap.mem_ker, ← hc, map_sum] at hz
      simpa [wedgeForms_plucker_eq_ite hf] using hz
    rw [← hc]
    refine Submodule.sum_mem _ fun J _ ↦ ?_
    by_cases hJ : J = topBlock h
    · rw [hJ, hc₀, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨J, exists_lt_of_ne_topBlock h hJ, rfl⟩)

/-- **The wedges meeting the first `k` indices determine the span of the first `k` vectors**
(Bombieri–Gubler, Lemma 7.5.33, second half): for a basis `x` and `k + p = #ι`, a vector lies in
the span of `x 0, …, x (k - 1)` exactly when every wedge of `p` vectors through it lies in
`wedgeSpan k p x`. -/
theorem mem_span_iff_forall_plucker_mem_wedgeSpan (hx : LinearIndependent K x) {k p : ℕ}
    (h : k + p = Fintype.card ι) (u : ι → K) :
    u ∈ Submodule.span K (x '' {j | (j : ℕ) < k}) ↔
      ∀ (ω : Fin p → ι → K) (b : Fin p), ω b = u → plucker p ω ∈ wedgeSpan k p x := by
  obtain ⟨f, hf⟩ := exists_apply_eq_ite_of_linearIndependent' hx
  rw [wedgeSpan_eq_ker hx hf h]
  exact mem_span_iff_forall_wedgeForms_eq_zero hx hf h u

/-- **The span of the wedges meeting the first `k` indices depends only on the span of the first
`k` vectors, and determines it** (Bombieri–Gubler, Lemma 7.5.33). -/
theorem wedgeSpan_eq_wedgeSpan_iff {x' : Fin (Fintype.card ι) → ι → K}
    (hx : LinearIndependent K x) (hx' : LinearIndependent K x') {k p : ℕ}
    (h : k + p = Fintype.card ι) :
    wedgeSpan k p x = wedgeSpan k p x' ↔
      Submodule.span K (x '' {j | (j : ℕ) < k}) = Submodule.span K (x' '' {j | (j : ℕ) < k}) := by
  refine ⟨fun hW ↦ ?_, fun hW ↦ ?_⟩
  · ext u
    rw [mem_span_iff_forall_plucker_mem_wedgeSpan hx h, hW,
      mem_span_iff_forall_plucker_mem_wedgeSpan hx' h]
  · -- each generator of one span has a vector in the common span, so lies in the other
    have key : ∀ {y y' : Fin (Fintype.card ι) → ι → K}, LinearIndependent K y' →
        Submodule.span K (y '' {j | (j : ℕ) < k}) = Submodule.span K (y' '' {j | (j : ℕ) < k}) →
        wedgeSpan k p y ≤ wedgeSpan k p y' := fun {y y'} hy' hyy' ↦ by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨J, ⟨j, hjJ, hjk⟩, rfl⟩
      obtain ⟨b, hb⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J j).2 hjJ
      refine (mem_span_iff_forall_plucker_mem_wedgeSpan hy' h (y j)).1 ?_ _ b
        (by rw [Function.comp_apply, hb])
      rw [← hyy']
      exact Submodule.subset_span ⟨j, hjk, rfl⟩
    exact le_antisymm (key hx' hW) (key hx hW.symm)

/-- **The wedge of the top block is not in the span of the others**: the span of the wedges
meeting the first `k` indices is proper. -/
theorem plucker_topBlock_notMem_wedgeSpan (hx : LinearIndependent K x) {k p : ℕ}
    (h : k + p = Fintype.card ι) :
    plucker p (x ∘ Set.powersetCard.ofFinEmbEquiv.symm (topBlock h)) ∉ wedgeSpan k p x := by
  classical
  obtain ⟨f, hf⟩ := exists_apply_eq_ite_of_linearIndependent' hx
  rw [wedgeSpan_eq_ker hx hf h, LinearMap.mem_ker, wedgeForms_plucker_eq_ite hf]
  simp

/-- **The span of the wedges meeting the first `k` indices has codimension one.** -/
theorem finrank_wedgeSpan_add_one (hx : LinearIndependent K x) {k p : ℕ}
    (h : k + p = Fintype.card ι) :
    Module.finrank K (wedgeSpan k p x) + 1 = Fintype.card (Set.powersetCard ι p) := by
  classical
  obtain ⟨f, hf⟩ := exists_apply_eq_ite_of_linearIndependent' hx
  rw [wedgeSpan_eq_ker hx hf h]
  have hrange : LinearMap.range (wedgeForms f p (topBlock h)) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun a ↦ ⟨a • plucker p (x ∘ Set.powersetCard.ofFinEmbEquiv.symm
      (topBlock h)), ?_⟩
    simp [wedgeForms_plucker_eq_ite hf]
  have := LinearMap.finrank_range_add_finrank_ker (wedgeForms f p (topBlock h))
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at this
  omega

end Subspace

end exteriorPower

open exteriorPower

section Tests

/-- **Laplace's identity pins the orientation**: in two variables the wedge of two forms on the
wedge of two vectors is the `2 × 2` determinant with the forms along the rows. -/
example {K ι : Type*} [Field K] [Fintype ι] [LinearOrder ι] (l : Fin 2 → Dual K (ι → K))
    (y : Fin 2 → ι → K) :
    wedgeForm 2 l (plucker 2 y) = l 0 (y 0) * l 1 (y 1) - l 0 (y 1) * l 1 (y 0) := by
  rw [wedgeForm_plucker, Matrix.det_fin_two]
  rfl

/-- The standard basis of `ℚ³`, indexed as the vectors of Lemma 7.5.33 are. -/
private noncomputable def basis3 (j : Fin (Fintype.card (Fin 3))) : Fin 3 → ℚ :=
  Pi.basisFun ℚ (Fin 3) (Fin.cast (Fintype.card_fin 3) j)

private theorem linearIndependent_basis3 : LinearIndependent ℚ basis3 :=
  (Pi.basisFun ℚ (Fin 3)).linearIndependent.comp _ (Fin.cast_injective _)

/-- **Lemma 7.5.33 in `ℚ³` with `k = 1`**: the wedge `e₀ ∧ (e₁ + e₂)` has a factor in the span of
`e₀`, so it lies in the span of the wedges meeting the first index, and the top wedge `e₁ ∧ e₂`
does not. A span of the wedges *contained in* the first `k` indices would be `0` here. -/
example : plucker 2 ![basis3 0, basis3 1 + basis3 2] ∈ wedgeSpan 1 2 basis3 ∧
    plucker 2 ![basis3 1, basis3 2] ∉ wedgeSpan 1 2 basis3 := by
  have h : 1 + 2 = Fintype.card (Fin 3) := by simp
  refine ⟨(mem_span_iff_forall_plucker_mem_wedgeSpan linearIndependent_basis3 h (basis3 0)).1
    (Submodule.subset_span ⟨0, by simp, rfl⟩) _ 0 rfl, ?_⟩
  have htop :
      basis3 ∘ Set.powersetCard.ofFinEmbEquiv.symm (topBlock h) = ![basis3 1, basis3 2] := by
    rw [topBlock, Equiv.symm_apply_apply]
    funext a
    fin_cases a <;> rfl
  rw [← htop]
  exact plucker_topBlock_notMem_wedgeSpan linearIndependent_basis3 h

end Tests

end
end Upstream97
