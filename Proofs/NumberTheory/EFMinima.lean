import Proofs.NumberTheory.EFTwists
import Proofs.NumberTheory.SubspaceTheorem
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
Adapted for Lean 4.36 from rwst/Subspace-Theorems at commit
30cdebcd87e4d990b3f08e1b3828b3bda7883c06. See Subspace-LICENSE.txt.
The original copyright and authorship are recorded at each source
boundary. The port reuses the local qualitative development, groups
imports and encloses the source files in individual Lean sections.
-/

-- Upstream file QuantitativeSubspace/TwistedCalculus.lean
section IntervalSource5
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.



/-!
# The global calculus of twisted heights

D. Roy and J. L. Thunder, *An absolute Siegel's lemma*, J. reine angew. Math. **476** (1996),
1–26, §1 and §4. Three pieces of bookkeeping that the absolute Minkowski theorem (RT96 Thm 6.3)
uses on every page:

* **Base change.** A twist of `Kⁿ` is a twist of `Eⁿ` for every finite extension `E` of `K`, and
  the two give the same absolute height on `Ωⁿ`. RT96 §1 says this in one sentence (`K_𝔸 ⊆ E_𝔸`);
  their §6 uses it whenever a construction needs a larger field of definition.
* **Lines.** The height of the line `Ω x` is the height of the point `x` (RT96 §1), which is how
  the minima, defined through points, meet the duality theorem, stated for subspaces.
* **The lower bound** (RT96 Lemma 4.7): `H_A(V) ≤ H_A(x₁) ⋯ H_A(x_m)` for any basis of `V`, from
  Hadamard's inequality at each place.

## Main definitions

* `NumberField.Twist.baseChange A E`: the twist `A` read over a finite extension `E` of `K`.

## Main results

* `NumberField.Twist.absMulHeight_algHom`: the absolute twisted height of a point is computed in
  any number field it is defined over, through any `K`-embedding into `Ω`.
* `NumberField.Twist.absMulHeight_baseChange`, `NumberField.Twist.absSubspaceHeight_baseChange`,
  `NumberField.Twist.absDet_baseChange`: base change changes no absolute quantity.
* `NumberField.Twist.absSubspaceHeight_span_singleton`: `H_A(Ω x) = H_A(x)`.
* `NumberField.Twist.absSubspaceHeight_span_range_le_prod`: RT96 Lemma 4.7.

This is milestone Q2.2a of `QuantitativeSubspace/README.md` (its first part).
-/



open Finset Function Module Matrix exteriorPower IntermediateField

namespace NumberField.Twist

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two twists with the same components are equal. -/
theorem ext {A B : Twist K ι} (harch : ∀ φ, A.arch φ = B.arch φ)
    (hfin : ∀ v, A.fin v = B.fin v) : A = B := by
  obtain ⟨a, _, _, f, _, _⟩ := A
  obtain ⟨b, _, _, g, _, _⟩ := B
  obtain rfl : a = b := funext harch
  obtain rfl : f = g := funext hfin
  rfl

/-! ### Base change -/

section BaseChange

variable (A : Twist K ι) (E : Type*) [Field E] [NumberField E] [Algebra K E]

/-- **The base change of a twist** to a finite extension `E` of `K`: at a complex embedding of `E`
the component at the embedding of `K` below it, at a finite place of `E` the component at the
place of `K` below it, read in `E`. -/
noncomputable def baseChange : Twist E ι where
  arch ψ := A.arch (ψ.comp (algebraMap K E))
  arch_det_ne_zero ψ := A.arch_det_ne_zero _
  arch_conjugate ψ := by
    rw [ComplexEmbedding.conjugate_comp, A.arch_conjugate]
  fin w := (A.fin (w.under K)).map (algebraMap K E)
  fin_det_ne_zero w := fun h ↦ A.fin_det_ne_zero (w.under K)
    ((map_eq_zero_iff _ (algebraMap K E).injective).mp ((RingHom.map_det _ _).trans h))
  finite_setOf_fin_ne_one :=
    (A.finite_setOf_fin_ne_one.biUnion fun v _ ↦ FinitePlace.finite_placesOver E v).subset
      fun w hw ↦ Set.mem_biUnion (x := w.under K) (fun h ↦ hw (by simp [h]))
        (FinitePlace.mem_placesOver.mpr (FinitePlace.liesOver_under w))

@[simp] theorem baseChange_arch (ψ : E →+* ℂ) :
    (A.baseChange E).arch ψ = A.arch (ψ.comp (algebraMap K E)) := rfl

@[simp] theorem baseChange_fin (w : FinitePlace E) :
    (A.baseChange E).fin w = (A.fin (w.under K)).map (algebraMap K E) := rfl

variable {E} {F : Type*} [Field F] [NumberField F] [Algebra K F] [Algebra E F] [IsScalarTower K E F]

/-- **Base change does not change the twisted height** relative to a field containing `E`. -/
theorem mulHeight_baseChange (x : ι → F) : (A.baseChange E).mulHeight x = A.mulHeight x := by
  rw [mulHeight, mulHeight]
  congr 1
  · refine prod_congr rfl fun φ _ ↦ ?_
    rw [archFactor, archFactor, baseChange_arch, RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq]
  · refine finprod_congr fun w ↦ ?_
    rw [finFactor, finFactor, baseChange_fin, FinitePlace.under_under, Matrix.map_map,
      ← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]

end BaseChange

/-! ### Computing the absolute height in a field of definition -/

section Absolute

variable (A : Twist K ι) {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- **The absolute twisted height in any field of definition**: for a point `f ∘ y` with `y` over
a number field `F` and `f` a `K`-embedding of `F` into `Ω`, it is `H_{A,F}(y) ^ {1/[F:ℚ]}`. -/
theorem absMulHeight_algHom {F : Type*} [Field F] [NumberField F] [Algebra K F] (f : F →ₐ[K] Ω)
    (y : ι → F) : A.absMulHeight (f ∘ y) = A.mulHeight y ^ ((finrank ℚ F : ℝ))⁻¹ := by
  set G := f.fieldRange
  let e : F ≃ₐ[K] G := f.equivFieldRange
  have : FiniteDimensional K G := e.toLinearEquiv.finiteDimensional
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : NumberField G := { to_finiteDimensional := Module.Finite.trans K _ }
  let : Algebra F G := e.toRingEquiv.toRingHom.toAlgebra
  have : IsScalarTower K F G := IsScalarTower.of_algebraMap_eq fun r ↦ (e.commutes r).symm
  have hx : ∀ i, (f ∘ y) i ∈ G := fun i ↦ ⟨y i, rfl⟩
  have hcomp : (fun i ↦ (⟨(f ∘ y) i, hx i⟩ : G)) = algebraMap F G ∘ y := rfl
  have hKF := Module.finrank_mul_finrank ℚ K F
  have hKG := Module.finrank_mul_finrank ℚ K G
  have hFG : finrank K F = finrank K G := e.toLinearEquiv.finrank_eq
  have h1 : finrank F G = 1 := by
    have hFG' := Module.finrank_mul_finrank K F G
    have hpos : 0 < finrank K F := finrank_pos
    rw [← hFG] at hFG'
    nlinarith
  rw [A.absMulHeight_eq_of_mem hx, hcomp, mulHeight_algebraMap, h1, pow_one, ← hKF, ← hKG, hFG]

variable (E : Type*) [Field E] [NumberField E] [Algebra K E] [Algebra E Ω] [IsScalarTower K E Ω]
  [Algebra.IsAlgebraic E Ω]

/-- **Base change does not change the absolute twisted height.** -/
theorem absMulHeight_baseChange (x : ι → Ω) :
    (A.baseChange E).absMulHeight x = A.absMulHeight x := by
  have := numberField_adjoin_range (K := E) x
  have : IsScalarTower K (adjoin E (Set.range x)) Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  set y : ι → adjoin E (Set.range x) := fun i ↦ ⟨x i, subset_adjoin E _ ⟨i, rfl⟩⟩
  have hxy : x = IsScalarTower.toAlgHom K (adjoin E (Set.range x)) Ω ∘ y := rfl
  rw [absMulHeight, mulHeight_baseChange]
  conv_rhs => rw [hxy, absMulHeight_algHom]

end Absolute

/-! ### Exterior powers -/

section Exterior

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (A : Twist K ι)

theorem exteriorPower_baseChange (E : Type*) [Field E] [NumberField E] [Algebra K E] (k : ℕ) :
    (A.baseChange E).exteriorPower k = (A.exteriorPower k).baseChange E :=
  ext (fun _ ↦ by rfl) fun w ↦ by
    rw [exteriorPower_fin, baseChange_fin, baseChange_fin, exteriorPower_fin, compound_map]

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- **Base change does not change the absolute height of a subspace.** -/
theorem absSubspaceHeight_baseChange (E : Type*) [Field E] [NumberField E] [Algebra K E]
    [Algebra E Ω] [IsScalarTower K E Ω] [Algebra.IsAlgebraic E Ω] (V : Submodule Ω (ι → Ω)) :
    (A.baseChange E).absSubspaceHeight V = A.absSubspaceHeight V := by
  rw [absSubspaceHeight, absSubspaceHeight, exteriorPower_baseChange, absMulHeight_baseChange]

/-- **Base change does not change `|det A|_𝔸`.** -/
theorem absDet_baseChange (E : Type*) [Field E] [NumberField E] [Algebra K E] :
    (A.baseChange E).absDet = A.absDet := by
  have : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.of_finite K E
  rw [← absSubspaceHeight_top (Ω := E), ← absSubspaceHeight_top (Ω := E),
    absSubspaceHeight_baseChange]

/-! ### Lines -/

theorem plucker_one_eq_comp {R : Type*} [CommRing R] (x : ι → R) :
    plucker 1 ![x] = x ∘ Set.powersetCard.ofSingleton.symm := by
  funext s
  rw [Function.comp_apply, ← plucker_one_ofSingleton x, Equiv.apply_symm_apply]

variable {E : Type*} [Field E] [NumberField E] [Algebra K E]

omit [NumberField E] in
theorem archFactor_exteriorPower_one (φ : E →+* ℂ) (x : ι → E) :
    (A.exteriorPower 1).archFactor φ (plucker 1 ![x]) = A.archFactor φ x := by
  have h1 : (φ ∘ plucker 1 ![x]) = plucker 1 ![φ ∘ x] := by
    rw [plucker_one_eq_comp, plucker_one_eq_comp]
    rfl
  rw [archFactor, archFactor, exteriorPower_arch, h1, compound_mulVec_plucker]
  have h2 : (plucker 1 fun i ↦ A.arch (φ.comp (algebraMap K E)) *ᵥ ![φ ∘ x] i) =
      plucker 1 ![A.arch (φ.comp (algebraMap K E)) *ᵥ (φ ∘ x)] := by
    congr 1
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [h2, plucker_one_eq_comp, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Equiv.sum_comp Set.powersetCard.ofSingleton.symm
    fun i ↦ ‖(A.arch (φ.comp (algebraMap K E)) *ᵥ (φ ∘ x)) i‖ ^ 2

theorem finFactor_exteriorPower_one (w : FinitePlace E) (x : ι → E) :
    (A.exteriorPower 1).finFactor w (plucker 1 ![x]) = A.finFactor w x := by
  rw [finFactor, finFactor, exteriorPower_fin, ← compound_map, compound_mulVec_plucker]
  have h2 : (plucker 1 fun i ↦ (A.fin (w.under K)).map (algebraMap K E) *ᵥ ![x] i) =
      plucker 1 ![(A.fin (w.under K)).map (algebraMap K E) *ᵥ x] := by
    congr 1
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [h2, plucker_one_eq_comp]
  exact Equiv.iSup_comp (g := fun i ↦ w (((A.fin (w.under K)).map (algebraMap K E) *ᵥ x) i))
    Set.powersetCard.ofSingleton.symm

theorem mulHeight_exteriorPower_one (x : ι → E) :
    (A.exteriorPower 1).mulHeight (plucker 1 ![x]) = A.mulHeight x := by
  simp only [mulHeight, archFactor_exteriorPower_one, finFactor_exteriorPower_one]

/-- **The height of a line is the height of a point spanning it** (RT96 §1). -/
theorem absSubspaceHeight_span_singleton {x : ι → Ω} (hx : x ≠ 0) :
    A.absSubspaceHeight (Submodule.span Ω {x}) = A.absMulHeight x := by
  have hli : LinearIndependent Ω ![x] := linearIndependent_unique_iff.mpr (by simpa using hx)
  have hspan : Submodule.span Ω (Set.range ![x]) = Submodule.span Ω {x} := by
    rw [Matrix.range_cons, Matrix.range_empty, Set.union_empty]
  have := numberField_adjoin_range (K := K) x
  set y : ι → adjoin K (Set.range x) := fun i ↦ ⟨x i, subset_adjoin K _ ⟨i, rfl⟩⟩
  have hxy : x = (adjoin K (Set.range x)).val ∘ y := rfl
  have hpl : plucker 1 ![x] = (adjoin K (Set.range x)).val ∘ plucker 1 ![y] := by
    rw [plucker_one_eq_comp, plucker_one_eq_comp]
    rfl
  rw [← hspan, absSubspaceHeight_span_range _ hli, hpl, absMulHeight_algHom,
    mulHeight_exteriorPower_one]
  exact (A.absMulHeight_algHom (adjoin K (Set.range x)).val y).symm

/-! ### The lower bound -/

omit [NumberField E] in
/-- **Hadamard's inequality at a complex embedding**, for the twisted local factors. -/
theorem archFactor_exteriorPower_le {k : ℕ} (φ : E →+* ℂ) (y : Fin k → ι → E) :
    (A.exteriorPower k).archFactor φ (plucker k y) ≤ ∏ i, A.archFactor φ (y i) := by
  set M := A.arch (φ.comp (algebraMap K E))
  set B : Matrix (Fin k) ι ℂ := Matrix.of fun i ↦ M *ᵥ (φ ∘ y i)
  have hB : (A.exteriorPower k).archFactor φ (plucker k y) =
      ‖(WithLp.toLp 2 (plucker k B.row) : EuclideanSpace ℂ _)‖ := by
    rw [archFactor, exteriorPower_arch, ← plucker_comp_ringHom, compound_mulVec_plucker]
    rfl
  rw [hB]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _)
    (prod_nonneg fun i _ ↦ A.archFactor_nonneg φ (y i)) two_ne_zero).mp ?_
  rw [EuclideanSpace.norm_sq_eq, ← prod_pow]
  refine (Matrix.sum_sq_norm_plucker_row_le_prod B).trans_eq (prod_congr rfl fun i _ ↦ ?_)
  rw [archFactor, EuclideanSpace.norm_sq_eq]
  rfl

/-- **Hadamard's inequality at a finite place**, for the twisted local factors. -/
theorem finFactor_exteriorPower_le {k : ℕ} (w : FinitePlace E) (y : Fin k → ι → E) :
    (A.exteriorPower k).finFactor w (plucker k y) ≤ ∏ i, A.finFactor w (y i) := by
  rw [finFactor, exteriorPower_fin, ← compound_map, compound_mulVec_plucker]
  exact iSup_plucker_le_prod (v := w.1) (fun a b ↦ FinitePlace.add_le w a b) _

/-- RT96 Lemma 4.7 relative to a number field: the twisted height of the Plücker coordinates of
`k` points is at most the product of their twisted heights. -/
theorem mulHeight_plucker_le_prod {k : ℕ} {y : Fin k → ι → E} (hy : ∀ i, y i ≠ 0) :
    (A.exteriorPower k).mulHeight (plucker k y) ≤ ∏ i, A.mulHeight (y i) := by
  rcases eq_or_ne (plucker k y) 0 with h0 | h0
  · rw [h0, mulHeight_zero]
    exact prod_nonneg fun i _ ↦ A.mulHeight_nonneg _
  have hfin := fun i ↦ A.hasFiniteMulSupport_finFactor (hy i)
  simp only [mulHeight]
  rw [prod_mul_distrib, prod_comm, prod_finprod_comm _ _ fun i _ ↦ hfin i]
  refine mul_le_mul (prod_le_prod₀ (fun φ _ ↦ archFactor_nonneg _ φ _)
    fun φ _ ↦ A.archFactor_exteriorPower_le φ y) ?_
    (finprod_nonneg fun w ↦ finFactor_nonneg _ w _)
    (prod_nonneg fun φ _ ↦ prod_nonneg fun i _ ↦ A.archFactor_nonneg φ _)
  exact finprod_le_finprod_of_nonneg ((A.exteriorPower k).hasFiniteMulSupport_finFactor h0)
    ((univ.finite_toSet.biUnion fun i _ ↦ hfin i).subset
      (univ.mulSupport_prod fun i w ↦ A.finFactor w (y i))) (fun w ↦ finFactor_nonneg _ w _)
    fun w ↦ A.finFactor_exteriorPower_le w y

/-- **The lower bound** (RT96 Lemma 4.7): the absolute twisted height of the span of `k` linearly
independent points is at most the product of their absolute twisted heights. -/
theorem absSubspaceHeight_span_range_le_prod {k : ℕ} {x : Fin k → ι → Ω}
    (hx : LinearIndependent Ω x) :
    A.absSubspaceHeight (Submodule.span Ω (Set.range x)) ≤ ∏ i, A.absMulHeight (x i) := by
  have := numberField_adjoin_range (K := K) (fun p : Fin k × ι ↦ x p.1 p.2)
  set L := adjoin K (Set.range fun p : Fin k × ι ↦ x p.1 p.2)
  set y : Fin k → ι → L := fun i j ↦ ⟨x i j, subset_adjoin K _ ⟨(i, j), rfl⟩⟩
  have hxy : ∀ i, x i = L.val ∘ y i := fun i ↦ rfl
  have hpl : plucker k x = L.val ∘ plucker k y := plucker_comp_ringHom (L.val : L →+* Ω) k y
  have hy : ∀ i, y i ≠ 0 := fun i h ↦ hx.ne_zero i (by rw [hxy i, h]; rfl)
  rw [absSubspaceHeight_span_range _ hx, hpl, absMulHeight_algHom]
  simp_rw [hxy, absMulHeight_algHom]
  rw [Real.finsetProd_rpow _ _ fun i _ ↦ A.mulHeight_nonneg _]
  exact Real.rpow_le_rpow (mulHeight_nonneg _ _) (A.mulHeight_plucker_le_prod hy)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

end Exterior

end NumberField.Twist

end
end IntervalSource5

-- Upstream file QuantitativeSubspace/TwistedDuality.lean
section IntervalSource6
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.


/-!
# Twisted duality

D. Roy and J. L. Thunder, *An absolute Siegel's lemma*, J. reine angew. Math. **476** (1996),
1–26, Theorem 1.1 (quoted there from Thunder 1993): for a twist `A` and its dual twist
`A* = (Aᵀ)⁻¹`, every subspace `V` of `Ωⁿ` satisfies

```text
H_{A*}(V^⊥) = |det A|_𝔸⁻¹ · H_A(V),
```

`V^⊥` the orthogonal complement for the standard bilinear form. The proof is the one of
`ArithmeticHeights/Duality.lean` with a twist at each place: take dual bases, the rows of `C` and
`D` with `C Dᵀ = 1`, the first block of `C` spanning `V` and the second block of `D` spanning
`V^⊥`. At each place, the rows of `C Mᵀ` and `D M⁻¹` are again dual, so the complementary-minor
identity relates the Plücker coordinates of `M V` and `M⁻ᵀ V^⊥` with the factor
`det C · det M` up to sign at each coordinate. The norms then differ by `|det C| · |det M|`, and
the product formula removes `det C`.

## Main definitions

* `NumberField.Twist.dual A`: the dual twist `A*`, with components `(A_v⁻¹)ᵀ`.

## Main results

* `NumberField.Twist.absSubspaceHeight_eq_absDet_mul`: `H_A(V) = |det A|_𝔸 · H_{A*}(V^⊥)`.
* `NumberField.Twist.absSubspaceHeight_dual`: RT96 Theorem 1.1 in their form.
* `NumberField.Twist.absDet_dual`, `NumberField.Twist.dual_dual`: `|det A*|_𝔸 = |det A|_𝔸⁻¹` and
  `A** = A`.

This is milestone Q2.2a of `QuantitativeSubspace/README.md` (its second part).
-/



open Finset Function Module Matrix exteriorPower IntermediateField

namespace Matrix

variable {L L' : Type*} [Field L] [Field L'] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_inv_transpose (M : Matrix ι ι L) : (M⁻¹ᵀ).det = M.det⁻¹ := by
  rw [det_transpose, det_nonsing_inv, Ring.inverse_eq_inv']

/-- The inverse of an invertible matrix commutes with a ring homomorphism. -/
theorem inv_map_of_det_ne_zero (f : L →+* L') {M : Matrix ι ι L} (hM : M.det ≠ 0) :
    (M.map f)⁻¹ = M⁻¹.map f :=
  inv_eq_left_inv <| by
    rw [← Matrix.map_mul, nonsing_inv_mul _ hM.isUnit, Matrix.map_one _ (map_zero f) (map_one f)]

end Matrix

namespace Matrix

variable {L : Type*} [Field L] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The complementary-minor identity, twisted.** If the rows of `C` and of `D` are dual, so are
the rows of `C Mᵀ` and `D M⁻¹`: the Plücker coordinates of the images of the first block of `C`
under `M` and of the second block of `D` under `M⁻ᵀ` agree at complementary indices, up to sign,
with the factor `det C · det M`. -/
theorem plucker_mulVec_inl_eq_or_eq_neg {k l : ℕ}
    (C D : Matrix (Fin k ⊕ Fin l) ι L) (hCD : C * Dᵀ = 1) (hlk : l + k = Fintype.card ι)
    (e : Fin k ⊕ Fin l ≃ ι) {M : Matrix ι ι L} (hM : M.det ≠ 0) (s : Set.powersetCard ι k) :
    plucker k (fun i ↦ M *ᵥ (C.submatrix Sum.inl id).row i) s = (C.submatrix id e).det * M.det *
        plucker l (fun j ↦ M⁻¹ᵀ *ᵥ (D.submatrix Sum.inr id).row j)
          (Set.powersetCard.compl hlk s) ∨
      plucker k (fun i ↦ M *ᵥ (C.submatrix Sum.inl id).row i) s =
        -((C.submatrix id e).det * M.det * plucker l
          (fun j ↦ M⁻¹ᵀ *ᵥ (D.submatrix Sum.inr id).row j) (Set.powersetCard.compl hlk s)) := by
  have hCD' : (C * Mᵀ) * (D * M⁻¹)ᵀ = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, ← transpose_mul,
      nonsing_inv_mul _ hM.isUnit, transpose_one, Matrix.one_mul, hCD]
  have hC : (fun i ↦ M *ᵥ (C.submatrix Sum.inl id).row i) =
      ((C * Mᵀ).submatrix Sum.inl id).row := by
    funext i j
    simp only [mulVec, dotProduct, row, submatrix_apply, id_eq]
    exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hD : (fun j ↦ M⁻¹ᵀ *ᵥ (D.submatrix Sum.inr id).row j) =
      ((D * M⁻¹).submatrix Sum.inr id).row := by
    funext i j
    simp only [mulVec, dotProduct, row, submatrix_apply, id_eq, transpose_apply]
    exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hdet : ((C * Mᵀ).submatrix id e).det = (C.submatrix id e).det * M.det := by
    rw [← Matrix.submatrix_mul_equiv C Mᵀ id e e, det_mul, det_submatrix_equiv_self,
      det_transpose]
  rw [hC, hD, ← hdet]
  exact Matrix.plucker_inl_eq_or_eq_neg _ _ hCD' hlk e s

end Matrix

namespace NumberField.Twist

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (A : Twist K ι)

/-! ### The dual twist -/

/-- **The dual twist** `A*` (RT96 §1): the inverse transpose of every component. -/
noncomputable def dual : Twist K ι where
  arch φ := (A.arch φ)⁻¹ᵀ
  arch_det_ne_zero φ := by
    rw [det_transpose]
    exact (isUnit_nonsing_inv_det _ (A.arch_det_ne_zero φ).isUnit).ne_zero
  arch_conjugate φ := by
    rw [A.arch_conjugate, inv_map_of_det_ne_zero _ (A.arch_det_ne_zero φ), transpose_map]
  fin v := (A.fin v)⁻¹ᵀ
  fin_det_ne_zero v := by
    rw [det_transpose]
    exact (isUnit_nonsing_inv_det _ (A.fin_det_ne_zero v).isUnit).ne_zero
  finite_setOf_fin_ne_one := A.finite_setOf_fin_ne_one.subset fun v hv h ↦ hv (by simp [h])

@[simp] theorem dual_arch (φ : K →+* ℂ) : A.dual.arch φ = (A.arch φ)⁻¹ᵀ := rfl

@[simp] theorem dual_fin (v : FinitePlace K) : A.dual.fin v = (A.fin v)⁻¹ᵀ := rfl

private theorem inv_transpose_inv_transpose {R : Type*} [Field R] {M : Matrix ι ι R}
    (hM : M.det ≠ 0) : (M⁻¹ᵀ)⁻¹ᵀ = M := by
  rw [transpose_nonsing_inv, transpose_transpose, nonsing_inv_nonsing_inv _ hM.isUnit]

/-- **The dual of the dual is the twist itself.** -/
theorem dual_dual : A.dual.dual = A :=
  ext (fun φ ↦ inv_transpose_inv_transpose (A.arch_det_ne_zero φ))
    fun v ↦ inv_transpose_inv_transpose (A.fin_det_ne_zero v)

theorem dual_baseChange (E : Type*) [Field E] [NumberField E] [Algebra K E] :
    (A.baseChange E).dual = A.dual.baseChange E :=
  ext (fun _ ↦ rfl) fun w ↦ by
    rw [dual_fin, baseChange_fin, baseChange_fin, dual_fin,
      inv_map_of_det_ne_zero _ (A.fin_det_ne_zero _), transpose_map]

/-! ### The local identities -/

section Local

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (A : Twist K ι)

/-- **`|det A*|_𝔸 = |det A|_𝔸⁻¹`.** -/
theorem absDet_dual : A.dual.absDet = A.absDet⁻¹ := by
  have hf : (fun v : FinitePlace K ↦ v (A.fin v).det).HasFiniteMulSupport :=
    A.finite_setOf_fin_ne_one.subset fun v hv h ↦ hv (by simp [h])
  simp only [absDet, dual_arch, dual_fin, det_inv_transpose, norm_inv, map_inv₀]
  rw [prod_inv_distrib, finprod_inv_distrib, ← mul_inv, Real.inv_rpow]
  exact mul_nonneg (prod_nonneg fun _ _ ↦ norm_nonneg _) (finprod_nonneg fun _ ↦ apply_nonneg _ _)

variable {E : Type*} [Field E] [NumberField E] [Algebra K E] {k l : ℕ}
  (C D : Matrix (Fin k ⊕ Fin l) ι E) (hCD : C * Dᵀ = 1) (hlk : l + k = Fintype.card ι)
  (e : Fin k ⊕ Fin l ≃ ι)
include hCD hlk e

omit [NumberField E] in
/-- **Twisted duality at a complex embedding.** -/
theorem archFactor_plucker_inl (φ : E →+* ℂ) :
    (A.exteriorPower k).archFactor φ (plucker k (C.submatrix Sum.inl id).row) =
      ‖(A.arch (φ.comp (algebraMap K E))).det‖ * (A.dual.exteriorPower l).archFactor φ
        ((C.submatrix id e).det • plucker l (D.submatrix Sum.inr id).row) := by
  set M := A.arch (φ.comp (algebraMap K E))
  have hM : M.det ≠ 0 := A.arch_det_ne_zero _
  have hCDφ : C.map φ * (D.map φ)ᵀ = 1 := by
    rw [← transpose_map, ← Matrix.map_mul, hCD, Matrix.map_one _ (map_zero φ) (map_one φ)]
  set P := plucker k (fun i ↦ M *ᵥ ((C.map φ).submatrix Sum.inl id).row i) with hPdef
  set Q := plucker l (fun j ↦ M⁻¹ᵀ *ᵥ ((D.map φ).submatrix Sum.inr id).row j) with hQdef
  have hP : (A.exteriorPower k).archFactor φ (plucker k (C.submatrix Sum.inl id).row) =
      ‖(WithLp.toLp 2 P : EuclideanSpace ℂ _)‖ := by
    rw [archFactor, exteriorPower_arch, ← plucker_comp_ringHom, compound_mulVec_plucker]
    rfl
  have hQ : (A.dual.exteriorPower l).archFactor φ (plucker l (D.submatrix Sum.inr id).row) =
      ‖(WithLp.toLp 2 Q : EuclideanSpace ℂ _)‖ := by
    rw [archFactor, exteriorPower_arch, ← plucker_comp_ringHom, compound_mulVec_plucker]
    rfl
  have hc : (C.map φ).submatrix id e = ((C.submatrix id e).map φ) := rfl
  have hrel (s : Set.powersetCard ι k) :
      ‖P s‖ = ‖φ (C.submatrix id e).det‖ * ‖M.det‖ * ‖Q (Set.powersetCard.compl hlk s)‖ := by
    rcases Matrix.plucker_mulVec_inl_eq_or_eq_neg _ _ hCDφ hlk e hM s with h | h <;>
      rw [hPdef, hQdef, h, hc, ← RingHom.mapMatrix_apply, ← RingHom.map_det] <;> simp
  rw [archFactor_smul, hP, hQ]
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, mul_sum, mul_sum]
  simp_rw [hrel]
  conv_rhs => rw [← Equiv.sum_comp (Set.powersetCard.compl hlk)]
  exact sum_congr rfl fun t _ ↦ by ring

/-- **Twisted duality at a finite place.** -/
theorem finFactor_plucker_inl (w : FinitePlace E) :
    (A.exteriorPower k).finFactor w (plucker k (C.submatrix Sum.inl id).row) =
      w ((A.fin (w.under K)).map (algebraMap K E)).det * (A.dual.exteriorPower l).finFactor w
        ((C.submatrix id e).det • plucker l (D.submatrix Sum.inr id).row) := by
  set M := (A.fin (w.under K)).map (algebraMap K E)
  have hM : M.det ≠ 0 := (A.baseChange E).fin_det_ne_zero w
  have hdual : (A.dual.fin (w.under K)).map (algebraMap K E) = M⁻¹ᵀ := by
    rw [dual_fin, transpose_map, ← inv_map_of_det_ne_zero _ (A.fin_det_ne_zero _)]
  have hrel (s : Set.powersetCard ι k) :
      w (plucker k (fun i ↦ M *ᵥ (C.submatrix Sum.inl id).row i) s) =
        w (C.submatrix id e).det * w M.det * w (plucker l
          (fun j ↦ M⁻¹ᵀ *ᵥ (D.submatrix Sum.inr id).row j) (Set.powersetCard.compl hlk s)) := by
    have hneg : ∀ x : E, w (-x) = w x := fun x ↦ w.1.map_neg x
    rcases Matrix.plucker_mulVec_inl_eq_or_eq_neg _ _ hCD hlk e hM s with h | h <;>
      rw [h] <;> simp only [hneg, map_mul]
  rw [finFactor_smul, finFactor, finFactor, exteriorPower_fin, exteriorPower_fin, ← compound_map,
    ← compound_map, hdual, compound_mulVec_plucker, compound_mulVec_plucker]
  refine (iSup_congr hrel).trans ?_
  rw [← Real.mul_iSup_of_nonneg (by positivity),
    ← (Set.powersetCard.compl hlk).iSup_comp (g := fun t ↦
      w (plucker l (fun j ↦ M⁻¹ᵀ *ᵥ (D.submatrix Sum.inr id).row j) t))]
  ring_nf

/-- **Twisted duality relative to a number field**: the twisted height of `V` is the twisted
height of `V^⊥` for the dual twist, times the local determinants of `A`. -/
theorem mulHeight_plucker_inl :
    (A.exteriorPower k).mulHeight (plucker k (C.submatrix Sum.inl id).row) =
      ((∏ φ : E →+* ℂ, ‖(A.arch (φ.comp (algebraMap K E))).det‖) *
        ∏ᶠ w : FinitePlace E, w ((A.fin (w.under K)).map (algebraMap K E)).det) *
      (A.dual.exteriorPower l).mulHeight (plucker l (D.submatrix Sum.inr id).row) := by
  have hc : (C.submatrix id e).det ≠ 0 :=
    (Matrix.isUnit_det_submatrix_of_mul_transpose_eq_one hCD e).ne_zero
  have hDC : D * Cᵀ = 1 := by
    have h := congrArg Matrix.transpose hCD
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h
  have hq : plucker l (D.submatrix Sum.inr id).row ≠ 0 :=
    plucker_ne_zero ((Matrix.linearIndependent_row_of_mul_transpose_eq_one hDC).comp _
      Sum.inr_injective)
  have hcq : (C.submatrix id e).det • plucker l (D.submatrix Sum.inr id).row ≠ 0 :=
    smul_ne_zero hc hq
  have hdet : (fun w : FinitePlace E ↦
      w ((A.fin (w.under K)).map (algebraMap K E)).det).HasFiniteMulSupport :=
    (A.baseChange E).finite_setOf_fin_ne_one.subset fun w hw h ↦ hw (by
      simp only [baseChange_fin] at h
      simp [h])
  rw [← (A.dual.exteriorPower l).mulHeight_smul _ hc, mulHeight, mulHeight]
  simp_rw [A.archFactor_plucker_inl C D hCD hlk e, A.finFactor_plucker_inl C D hCD hlk e]
  rw [prod_mul_distrib,
    finprod_mul_distrib hdet ((A.dual.exteriorPower l).hasFiniteMulSupport_finFactor hcq)]
  ring

end Local

/-! ### The duality theorem -/

section Absolute

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (A : Twist K ι)
  {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- **Twisted duality** (RT96 Theorem 1.1, in product form): the height of a subspace is
`|det A|_𝔸` times the height of its orthogonal complement for the dual twist. -/
theorem absSubspaceHeight_eq_absDet_mul (V : Submodule Ω (ι → Ω)) :
    A.absSubspaceHeight V = A.absDet *
      A.dual.absSubspaceHeight (V.dualAnnihilator.comap (Module.piEquiv ι Ω Ω).toLinearMap) := by
  obtain ⟨k, hk⟩ : ∃ k, finrank Ω V = k := ⟨_, rfl⟩
  have hle : k ≤ Fintype.card ι := by
    have h := V.finrank_le
    rwa [Module.finrank_pi, hk] at h
  obtain ⟨l, hlk⟩ : ∃ l, l + k = Fintype.card ι := ⟨Fintype.card ι - k, by omega⟩
  obtain ⟨C, D, hCD, hV⟩ := Submodule.exists_dual_matrices V hk hlk
  have hW := Submodule.span_range_inr_row_eq hCD hlk hV
  have hcard : Fintype.card (Fin k ⊕ Fin l) = Fintype.card ι := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Fintype.truncEquivOfCardEq hcard
  have hDC : D * Cᵀ = 1 := by
    have h := congrArg Matrix.transpose hCD
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h
  have hCli : LinearIndependent Ω (C.submatrix Sum.inl id).row :=
    (Matrix.linearIndependent_row_of_mul_transpose_eq_one hCD).comp _ Sum.inl_injective
  have hDli : LinearIndependent Ω (D.submatrix Sum.inr id).row :=
    (Matrix.linearIndependent_row_of_mul_transpose_eq_one hDC).comp _ Sum.inr_injective
  -- A number field containing all the entries.
  set g : ((Fin k ⊕ Fin l) × ι) ⊕ ((Fin k ⊕ Fin l) × ι) → Ω :=
    Sum.elim (fun p ↦ C p.1 p.2) (fun p ↦ D p.1 p.2)
  have := numberField_adjoin_range (K := K) g
  set F := adjoin K (Set.range g)
  set CF : Matrix (Fin k ⊕ Fin l) ι F := Matrix.of fun r i ↦
    ⟨C r i, subset_adjoin K _ ⟨Sum.inl (r, i), rfl⟩⟩
  set DF : Matrix (Fin k ⊕ Fin l) ι F := Matrix.of fun r i ↦
    ⟨D r i, subset_adjoin K _ ⟨Sum.inr (r, i), rfl⟩⟩
  have hCDF : CF * DFᵀ = 1 := by
    refine Matrix.map_injective (f := ((F.val : F →+* Ω) : F → Ω)) Subtype.val_injective ?_
    beta_reduce
    rw [Matrix.map_mul, transpose_map, Matrix.map_one _ (map_zero _) (map_one _)]
    exact hCD
  have hCp : plucker k (C.submatrix Sum.inl id).row =
      F.val ∘ plucker k (CF.submatrix Sum.inl id).row :=
    plucker_comp_ringHom (F.val : F →+* Ω) k (CF.submatrix Sum.inl id).row
  have hDp : plucker l (D.submatrix Sum.inr id).row =
      F.val ∘ plucker l (DF.submatrix Sum.inr id).row :=
    plucker_comp_ringHom (F.val : F →+* Ω) l (DF.submatrix Sum.inr id).row
  have h1 : A.absSubspaceHeight V = (A.exteriorPower k).mulHeight
      (plucker k (CF.submatrix Sum.inl id).row) ^ ((finrank ℚ F : ℝ))⁻¹ := by
    rw [← hV, absSubspaceHeight_span_range _ hCli, hCp, absMulHeight_algHom]
  have h2 : A.dual.absSubspaceHeight
      (V.dualAnnihilator.comap (Module.piEquiv ι Ω Ω).toLinearMap) =
      (A.dual.exteriorPower l).mulHeight
        (plucker l (DF.submatrix Sum.inr id).row) ^ ((finrank ℚ F : ℝ))⁻¹ := by
    rw [← hW, absSubspaceHeight_span_range _ hDli, hDp, absMulHeight_algHom]
  have h3 : A.absDet = ((∏ φ : F →+* ℂ, ‖(A.arch (φ.comp (algebraMap K F))).det‖) *
      ∏ᶠ w : FinitePlace F, w ((A.fin (w.under K)).map (algebraMap K F)).det) ^
        ((finrank ℚ F : ℝ))⁻¹ := by
    rw [← A.absDet_baseChange F]
    rfl
  rw [h1, h2, h3, A.mulHeight_plucker_inl CF DF hCDF hlk e, Real.mul_rpow (mul_nonneg
    (prod_nonneg fun _ _ ↦ norm_nonneg _) (finprod_nonneg fun _ ↦ apply_nonneg _ _))
    ((A.dual.exteriorPower l).mulHeight_nonneg _)]

/-- **The duality theorem for twisted heights** (RT96 Theorem 1.1):
`H_{A*}(V^⊥) = |det A|_𝔸⁻¹ · H_A(V)`. -/
theorem absSubspaceHeight_dual (V : Submodule Ω (ι → Ω)) :
    A.dual.absSubspaceHeight (V.dualAnnihilator.comap (Module.piEquiv ι Ω Ω).toLinearMap) =
      A.absDet⁻¹ * A.absSubspaceHeight V := by
  rw [A.absSubspaceHeight_eq_absDet_mul V, inv_mul_cancel_left₀ A.absDet_pos.ne']

end Absolute

end NumberField.Twist

end
end IntervalSource6

-- Upstream file QuantitativeSubspace/TwistedMinkowski.lean
section IntervalSource7
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/









-- Used only inside proofs.



/-!
# Minkowski's theorem for a twisted height over a number field

D. Roy and J. L. Thunder, *An absolute Siegel's lemma*, J. reine angew. Math. **476** (1996),
1–26, Lemma 5.2: for a twist `A` of `Kⁿ` there is a basis `x₁, …, xₙ` of `Kⁿ` with

```text
∏ᵢ H_A(xᵢ)  ≤  c(K, n) · |det A|_𝔸,
```

heights relative to `K`. RT deduce it from Bombieri–Vaaler's adelic Minkowski theorem; here it is
`NumberField.prod_successiveMinimum_pow_mul_measure_le` of `DiophantineApproximation`, applied to

* the **lattice** of the points `x` with `A_v x ∈ 𝒪_vⁿ` at every finite place `v`, which is the
  approximation module of `DiophantineApproximation/ApproximationDomain.lean` for the rows of the
  finite components, at level `1` with exponents `0`, so that its covolume is
  `∏_v |det A_v|_v · covol(𝒪_K)ⁿ` (`NumberField.covolume_approxLattice`);
* the **body** `{z : ‖A_w z_w‖_∞ ≤ 1 at every infinite place w}`, the preimage of the unit box of
  `ApproximationVolume.lean` under the `mixedSpace K`-linear map of the archimedean components, of
  volume `(2^{r₁} π^{r₂})ⁿ / ∏_φ |det A_φ|`.

A point of the lattice in `μ` times the body has twisted height at most `(√n μ)^d`: its finite
factors are at most `1`, and the ℓ² norm of `A_φ x` is at most `√n` times its largest coordinate.
With `covol(𝒪_K) = 2^{-r₂} √|D_K|` the constant is `((2/π)^{r₂} √|D_K| · √n^d)ⁿ`, stated as the
cleaner `(√|D_K| · √n^d)ⁿ`.

## Main results

* `NumberField.Twist.exists_linearIndependent_prod_mulHeight_le`: RT96 Lemma 5.2, relative to `K`.
* `NumberField.Twist.exists_linearIndependent_prod_absMulHeight_le`: the same for the absolute
  heights, against `|det A|_𝔸`.

## Implementation notes

⚠ **The constant is `c(K)ⁿ · n^{dn/2}`, not `c(K)ⁿ`.** The factor `n^{dn/2}` is the price of the
box inside the ℓ² ball, as in RT's own volume estimate (their `(r + 1)^{d/r}` in Thm 5.1). It is
harmless where the lemma is used, RT96 Prop. 5.3: there `n = r + 1` and the bound is taken to the
power `2 / (r (r + 1))`, which sends `n^{dn/2}` to `1` as `r → ∞`.

⚠ **The infinite components are not `K`-rational**, so the body is not an approximation body:
its matrix over the mixed space has the real parts of the components at the real places (where
`arch_conjugate` makes them real) and the components themselves at the complex places, through
the chosen embedding `w.embedding`. A complex embedding `φ` of `K` reads the coordinate of its
place `w = mk φ` directly when `φ = w.embedding`, and conjugated otherwise, with the same norm.

This is milestone Q2.2b of `QuantitativeSubspace/README.md`.
-/



open Finset Function Module Matrix NumberField.mixedEmbedding NumberField.InfinitePlace
  MeasureTheory

namespace NumberField.Twist

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (A : Twist K ι)

open scoped Pointwise

/-! ### The lattice: the finite components -/

open scoped Classical in
/-- The rows of the finite components as linear forms, indexed by absolute values as the forms
of an approximation domain are; the coordinate forms at an absolute value that is not a finite
place. -/
noncomputable def finForms (a : AbsoluteValue K ℝ) (i : ι) : Dual K (ι → K) :=
  if h : IsFinitePlace a then (LinearMap.proj i).comp (Matrix.toLin' (A.fin ⟨a, h⟩))
  else LinearMap.proj i

theorem finForms_apply (v : FinitePlace K) (i : ι) (x : ι → K) :
    A.finForms v.1 i x = (A.fin v *ᵥ x) i := by
  unfold finForms
  split_ifs with h
  · rfl
  · exact absurd v.2 h

theorem linearIndependent_finForms (v : FinitePlace K) :
    LinearIndependent K (A.finForms v.1) := by
  set ψ : Dual K (ι → K) →ₗ[K] (ι → K) :=
    LinearMap.pi fun j ↦ Module.Dual.eval K (ι → K) (Pi.single j 1)
  have hrows : LinearIndependent K fun i ↦ A.fin v i :=
    Matrix.linearIndependent_row_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (A.fin_det_ne_zero v)))
  refine LinearIndependent.of_comp ψ ?_
  convert hrows using 1
  funext i j
  simp [ψ, finForms_apply]

/-- The finite places at which the twist is not the identity. -/
noncomputable def badFinset : Finset (FinitePlace K) :=
  A.finite_setOf_fin_ne_one.toFinset

theorem fin_eq_one_of_notMem {v : FinitePlace K} (hv : v ∉ A.badFinset) : A.fin v = 1 := by
  by_contra h
  exact hv ((Set.Finite.mem_toFinset _).2 h)

/-- **The lattice of a twist**: the points `x` of `Kⁿ` with `A_v x` integral at every finite place
`v`, as the approximation module of the rows of the finite components, at level `1`. -/
noncomputable def lattice : Submodule (𝓞 K) (ι → K) :=
  approxModule A.badFinset A.finForms 0 1

theorem apply_le_one_of_mem_lattice {x : ι → K} (hx : x ∈ A.lattice) (v : FinitePlace K)
    (i : ι) : v ((A.fin v *ᵥ x) i) ≤ 1 := by
  by_cases hv : v ∈ A.badFinset
  · have := hx.1 v hv i
    rwa [finForms_apply, Pi.zero_apply, Pi.zero_apply, Real.rpow_zero] at this
  · rw [A.fin_eq_one_of_notMem hv, Matrix.one_mulVec]
    exact hx.2 v hv i

private theorem hL : ∀ v ∈ A.badFinset, LinearIndependent K (A.finForms v.1) :=
  fun v _ ↦ A.linearIndependent_finForms v

open scoped Classical in
instance discreteTopology_lattice : DiscreteTopology A.lattice.mixedImage :=
  discreteTopology_approxLattice (hL A) 0 one_ne_zero

open scoped Classical in
instance isZLattice_lattice : IsZLattice ℝ A.lattice.mixedImage :=
  have : DiscreteTopology (approxLattice A.badFinset A.finForms 0 1) := A.discreteTopology_lattice
  isZLattice_approxLattice (hL A) 0 one_ne_zero

private theorem floorValue_one (v : FinitePlace K) : v.floorValue 1 = 1 := by
  simp [FinitePlace.floorValue]

theorem hasFiniteMulSupport_apply_det_fin :
    (fun v : FinitePlace K ↦ v (A.fin v).det).HasFiniteMulSupport :=
  A.finite_setOf_fin_ne_one.subset fun v hv h ↦ hv (by simp [h])

open scoped Classical in
/-- **The covolume of the lattice of a twist**: `∏_v |det A_v|_v` times that of `(𝓞 K)ⁿ`. -/
theorem covolume_lattice :
    ZLattice.covolume A.lattice.mixedImage =
      (∏ᶠ v : FinitePlace K, v (A.fin v).det) *
        ZLattice.covolume (mixedEmbedding.integerLattice K) ^ Fintype.card ι := by
  have := covolume_approxLattice (hL A) 0 one_pos
  rw [approxLattice] at this
  rw [lattice, this]
  congr 1
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := A.badFinset) fun v hv ↦ by
    by_contra h
    exact hv (by simp [A.fin_eq_one_of_notMem h])]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have hpi : LinearMap.pi (A.finForms v.1) = Matrix.toLin' (A.fin v) := by
    ext x i
    simp [finForms_apply]
  simp [hpi, LinearMap.det_toLin', floorValue_one]

/-! ### The body: the infinite components -/

/-- At a real embedding the component of a twist is real. -/
theorem ofReal_re_arch {φ : K →+* ℂ} (hφ : ComplexEmbedding.IsReal φ) (i j : ι) :
    (((A.arch φ i j).re : ℝ) : ℂ) = A.arch φ i j := by
  have h := congrFun (congrFun (A.arch_conjugate φ) i) j
  rw [ComplexEmbedding.isReal_iff.mp hφ] at h
  exact Complex.conj_eq_iff_re.mp h.symm

/-- The infinite components assembled into a matrix over the mixed space: real parts at the real
places, the components at `w.embedding` at the complex places. -/
noncomputable def mixedMatrix : Matrix ι ι (mixedSpace K) :=
  Matrix.of fun i j ↦ ((fun w ↦ (A.arch w.1.embedding i j).re), fun w ↦ A.arch w.1.embedding i j)

theorem placeHom_mixedMatrix (w : InfinitePlace K) (i j : ι) :
    placeHom w (A.mixedMatrix i j) = A.arch w.embedding i j := by
  by_cases hw : IsReal w
  · simpa [placeHom, hw, mixedMatrix] using A.ofReal_re_arch (isReal_iff.mp hw) i j
  · simp [placeHom, hw, mixedMatrix]

/-- The `ℝ`-linear map of the infinite components on `(K ⊗ ℝ)ⁿ`. -/
noncomputable def mixedMap : (ι → mixedSpace K) →ₗ[ℝ] (ι → mixedSpace K) :=
  (Matrix.toLin' A.mixedMatrix).restrictScalars ℝ

theorem placeHom_mixedMap (w : InfinitePlace K) (x : ι → K) (i : ι) :
    placeHom w (A.mixedMap (fun j ↦ mixedEmbedding K (x j)) i) =
      (A.arch w.embedding *ᵥ (w.embedding ∘ x)) i := by
  simp [mixedMap, Matrix.mulVec, dotProduct, map_sum, placeHom_mixedMatrix,
    placeHom_mixedEmbedding]

/-- A complex embedding reads the coordinate of its place, conjugated or not. -/
theorem norm_arch_mulVec (φ : K →+* ℂ) (x : ι → K) (i : ι) :
    ‖(A.arch φ *ᵥ (φ ∘ x)) i‖ =
      normAtPlace (InfinitePlace.mk φ) (A.mixedMap (fun j ↦ mixedEmbedding K (x j)) i) := by
  rw [normAtPlace_eq_norm_placeHom, placeHom_mixedMap]
  rcases InfinitePlace.embedding_mk_eq φ with h | h
  · rw [h]
  · rw [h, A.arch_conjugate]
    have : (ComplexEmbedding.conjugate φ ∘ x) = starRingEnd ℂ ∘ (φ ∘ x) := rfl
    rw [this, ← RingHom.map_mulVec, Complex.norm_conj]

/-- The absolute determinant of the map of the infinite components is the archimedean part of
`|det A|_𝔸`. -/
theorem abs_det_mixedMap :
    |LinearMap.det A.mixedMap| = ∏ φ : K →+* ℂ, ‖(A.arch φ).det‖ := by
  have hdet : ∀ w : InfinitePlace K, placeHom w A.mixedMatrix.det = (A.arch w.embedding).det :=
    fun w ↦ by
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp [RingHom.mapMatrix_apply, placeHom_mixedMatrix]
  have hφ : ∀ φ : K →+* ℂ, ‖(A.arch (InfinitePlace.mk φ).embedding).det‖ = ‖(A.arch φ).det‖ := by
    intro φ
    rcases InfinitePlace.embedding_mk_eq φ with h | h
    · rw [h]
    · rw [h, A.arch_conjugate, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Complex.norm_conj]
  rw [mixedMap, LinearMap.det_restrictScalars, LinearMap.det_toLin',
    abs_algebraNorm_eq_norm, mixedEmbedding.norm_apply]
  simp_rw [normAtPlace_eq_norm_placeHom, hdet]
  rw [← prod_embeddings_eq (fun w : InfinitePlace K ↦ ‖(A.arch w.embedding).det‖)]
  exact Finset.prod_congr rfl fun φ _ ↦ hφ φ

theorem det_mixedMap_ne_zero : LinearMap.det A.mixedMap ≠ 0 := by
  rw [← abs_pos, abs_det_mixedMap]
  exact Finset.prod_pos fun φ _ ↦ norm_pos_iff.mpr (A.arch_det_ne_zero φ)

open scoped Classical in
/-- **The body of a twist**: the points of `(K ⊗ ℝ)ⁿ` that the infinite components send into the
unit ball of the sup norm. -/
noncomputable def body : Set (ι → mixedSpace K) :=
  A.mixedMap ⁻¹' Metric.closedBall 0 1

open scoped Classical in
omit [DecidableEq ι] in
/-- The unit ball of the sup norm on `(K ⊗ ℝ)ⁿ` is a product of unit boxes. -/
theorem pi_mixedBox_one :
    (Set.univ.pi fun _ : ι ↦ mixedBox (K := K) fun _ ↦ 1) =
      Metric.closedBall (0 : ι → mixedSpace K) 1 := by
  ext z
  simp only [Set.mem_pi, Set.mem_univ, true_implies, mixedBox, Set.mem_ofPred_eq,
    mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, norm_eq_sup'_normAtPlace,
    Finset.sup'_le_iff, Finset.mem_univ, true_implies]

open scoped Classical in
theorem convex_body : Convex ℝ A.body :=
  (convex_closedBall 0 1).linear_preimage A.mixedMap

open scoped Classical in
theorem neg_mem_body {z : ι → mixedSpace K} (hz : z ∈ A.body) : -z ∈ A.body := by
  simpa [body] using hz

open scoped Classical in
theorem isClosed_body : IsClosed A.body :=
  Metric.isClosed_closedBall.preimage (LinearMap.continuous_of_finiteDimensional _)

open scoped Classical in
theorem body_mem_nhds_zero : A.body ∈ nhds 0 := by
  refine (LinearMap.continuous_of_finiteDimensional A.mixedMap).continuousAt.preimage_mem_nhds ?_
  rw [map_zero]
  exact Metric.closedBall_mem_nhds 0 one_pos

open scoped Classical in
theorem isBounded_body : Bornology.IsBounded A.body := by
  set e := LinearMap.equivOfDetNeZero A.mixedMap A.det_mixedMap_ne_zero
  have : A.body = e.symm '' Metric.closedBall 0 1 := by
    rw [body, LinearEquiv.image_symm_eq_preimage]
    rfl
  rw [this]
  exact (LinearMap.toContinuousLinearMap e.symm.toLinearMap).lipschitzWith.isBounded_image
    Metric.isBounded_closedBall

open scoped Classical in
/-- **The volume of the body**: `(2^{r₁} π^{r₂})ⁿ / ∏_φ |det A_φ|`. -/
theorem volume_body :
    (volume A.body).toReal =
      (2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K) ^ Fintype.card ι /
        ∏ φ : K →+* ℂ, ‖(A.arch φ).det‖ := by
  rw [body, ← pi_mixedBox_one, Measure.addHaar_preimage_linearMap _ A.det_mixedMap_ne_zero,
    volume_pi_pi]
  simp_rw [volume_mixedBox _ fun _ ↦ zero_le_one, one_pow, Finset.prod_const_one, mul_one]
  rw [Finset.prod_const, Finset.card_univ, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal (by positivity), abs_inv,
    abs_det_mixedMap, inv_mul_eq_div]

/-! ### Heights of the points of the lattice in a dilate of the body -/

open scoped Classical in
/-- A point of `μ` times the body has archimedean factors at most `√n μ`. -/
theorem archFactor_le_of_mem_smul_body {x : ι → K} {μ : ℝ} (hμ : 0 ≤ μ)
    (hx : (fun j ↦ mixedEmbedding K (x j)) ∈ μ • A.body) (φ : K →+* ℂ) :
    A.archFactor φ x ≤ √(Fintype.card ι) * μ := by
  obtain ⟨b, hb, hbx⟩ := Set.mem_smul_set.mp hx
  have hb' : A.mixedMap b ∈ Set.univ.pi fun _ : ι ↦ mixedBox (K := K) fun _ ↦ 1 := by
    rw [pi_mixedBox_one]; exact hb
  have hcoord : ∀ i, ‖(A.arch φ *ᵥ (φ ∘ x)) i‖ ≤ μ := by
    intro i
    rw [norm_arch_mulVec, ← hbx, map_smul, Pi.smul_apply, normAtPlace_smul, abs_of_nonneg hμ]
    exact mul_le_of_le_one_right hμ (hb' i (Set.mem_univ i) _)
  have hφ : φ.comp (algebraMap K K) = φ := by rw [Algebra.algebraMap_self, RingHom.comp_id]
  rw [archFactor, hφ, EuclideanSpace.norm_eq, ← Real.sqrt_sq hμ,
    ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖(WithLp.toLp 2 (A.arch φ *ᵥ (φ ∘ x)) : EuclideanSpace ℂ ι) i‖ ^ 2
      ≤ ∑ _i : ι, μ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A point of the lattice has finite factors at most `1`. -/
theorem finFactor_le_one_of_mem_lattice {x : ι → K} (hx : x ∈ A.lattice) (v : FinitePlace K) :
    A.finFactor v x ≤ 1 := by
  rw [finFactor, FinitePlace.under_self, Algebra.algebraMap_self]
  refine Real.iSup_le (fun i ↦ ?_) zero_le_one
  simpa using A.apply_le_one_of_mem_lattice hx v i

open scoped Classical in
/-- **A point of the lattice in `μ` times the body has twisted height at most `(√n μ)^d`.** -/
theorem mulHeight_le_of_mem_lattice {x : ι → K} (hx0 : x ≠ 0) (hx : x ∈ A.lattice) {μ : ℝ}
    (hμ : 0 ≤ μ) (hxB : (fun j ↦ mixedEmbedding K (x j)) ∈ μ • A.body) :
    A.mulHeight x ≤ (√(Fintype.card ι) * μ) ^ finrank ℚ K := by
  have hf := A.hasFiniteMulSupport_finFactor (E := K) hx0
  have hfin : ∏ᶠ v : FinitePlace K, A.finFactor v x ≤ 1 := by
    rw [finprod_eq_prod_of_mulSupport_subset _ (Set.Finite.coe_toFinset hf).symm.subset]
    exact Finset.prod_le_one₀ (fun v _ ↦ A.finFactor_nonneg v x)
      fun v _ ↦ A.finFactor_le_one_of_mem_lattice hx v
  rw [mulHeight]
  calc (∏ φ : K →+* ℂ, A.archFactor φ x) * ∏ᶠ v : FinitePlace K, A.finFactor v x
      ≤ (∏ _φ : K →+* ℂ, √(Fintype.card ι) * μ) * 1 :=
        mul_le_mul (Finset.prod_le_prod₀ (fun φ _ ↦ A.archFactor_nonneg φ x)
          fun φ _ ↦ A.archFactor_le_of_mem_smul_body hμ hxB φ) hfin
          (finprod_nonneg fun v ↦ A.finFactor_nonneg v x)
          (Finset.prod_nonneg fun _ _ ↦ by positivity)
    _ = _ := by rw [mul_one, Finset.prod_const, Finset.card_univ, Embeddings.card]

/-! ### RT96 Lemma 5.2 -/

private theorem two_pow_mul_le (K : Type*) [Field K] [NumberField K] :
    (2 : ℝ) ^ finrank ℚ K * (2⁻¹) ^ nrComplexPlaces K ≤
      2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K := by
  rw [← card_add_two_mul_card_eq_rank, pow_add, pow_mul, mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ?_ _) (by positivity)
  linarith [Real.two_le_pi]

/-- **Minkowski's theorem for a twisted height over `K`** (RT96 Lemma 5.2): `Kⁿ` has a basis
`x₁, …, xₙ` with `∏ H_A(xᵢ) ≤ (√|D_K| · √n^d)ⁿ · |det A|_𝔸`, heights and `|det A|_𝔸` relative
to `K`. -/
theorem exists_linearIndependent_prod_mulHeight_le :
    ∃ x : Fin (Fintype.card ι) → ι → K, LinearIndependent K x ∧
      ∏ k, A.mulHeight (x k) ≤
        (√|(discr K : ℝ)| * √(Fintype.card ι) ^ finrank ℚ K) ^ Fintype.card ι *
          ((∏ φ : K →+* ℂ, ‖(A.arch φ).det‖) * ∏ᶠ v : FinitePlace K, v (A.fin v).det) := by
  classical
  have hB₂ : (interior A.body).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.2 A.body_mem_nhds_zero⟩
  obtain ⟨x, hxind, hx⟩ := exists_linearIndependent_mem_smul_successiveMinimum A.lattice
    A.convex_body (fun _ ↦ A.neg_mem_body) hB₂ A.isBounded_body A.isClosed_body
  have hup := prod_successiveMinimum_pow_mul_measure_le A.lattice volume A.convex_body
    (fun _ ↦ A.neg_mem_body) hB₂ A.isBounded_body
  rw [A.volume_body, covolume_lattice, covolume_integerLattice] at hup
  refine ⟨x, hxind, ?_⟩
  have hμ : ∀ k, 0 ≤ successiveMinimum A.lattice A.body k := successiveMinimum_nonneg _ _
  have hH : ∏ k, A.mulHeight (x k) ≤ (√(Fintype.card ι) ^ finrank ℚ K) ^ Fintype.card ι *
      (∏ i ∈ Finset.range (Fintype.card ι), successiveMinimum A.lattice A.body i) ^
        finrank ℚ K := by
    calc ∏ k, A.mulHeight (x k)
        ≤ ∏ k : Fin (Fintype.card ι),
            (√(Fintype.card ι) * successiveMinimum A.lattice A.body k) ^ finrank ℚ K :=
          Finset.prod_le_prod₀ (fun k _ ↦ A.mulHeight_nonneg _) fun k _ ↦
            A.mulHeight_le_of_mem_lattice (hxind.ne_zero k) (hx k).1 (hμ k) (hx k).2
      _ = _ := by
          rw [Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, mul_pow, ← pow_mul, ← pow_mul, mul_comm (Fintype.card ι),
            Fin.prod_univ_eq_prod_range (fun i ↦ successiveMinimum A.lattice A.body i)]
  have hk := two_pow_mul_le K
  have hD : 0 < ∏ φ : K →+* ℂ, ‖(A.arch φ).det‖ :=
    Finset.prod_pos fun φ _ ↦ norm_pos_iff.mpr (A.arch_det_ne_zero φ)
  have hP : 0 ≤ ∏ᶠ v : FinitePlace K, v (A.fin v).det := finprod_nonneg fun v ↦ apply_nonneg _ _
  have hc : (0 : ℝ) < 2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K := by positivity
  rw [pow_mul] at hup
  generalize ∏ φ : K →+* ℂ, ‖(A.arch φ).det‖ = D at hD hup ⊢
  generalize ∏ᶠ v : FinitePlace K, v (A.fin v).det = P at hP hup ⊢
  generalize (2 : ℝ) ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K = c at hc hup hk
  generalize (∏ i ∈ Finset.range (Fintype.card ι), successiveMinimum A.lattice A.body i) ^
    finrank ℚ K = m at hup hH
  generalize ∏ k, A.mulHeight (x k) = H at hH ⊢
  generalize Fintype.card ι = n at hup hH ⊢
  have hs : 0 ≤ √(n : ℝ) ^ finrank ℚ K := by positivity
  have h1 : m * c ^ n ≤ (2 ^ finrank ℚ K) ^ n * (P * (2⁻¹ ^ nrComplexPlaces K *
      √|(discr K : ℝ)|) ^ n) * D := by
    calc m * c ^ n = m * (c ^ n / D) * D := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hup hD.le
  have h2 : (2 ^ finrank ℚ K * 2⁻¹ ^ nrComplexPlaces K / c) ^ n ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one hc).2 hk)
  calc H ≤ (√(n : ℝ) ^ finrank ℚ K) ^ n * m := hH
    _ ≤ (√|(discr K : ℝ)| * √(n : ℝ) ^ finrank ℚ K) ^ n * (D * P) *
          (2 ^ finrank ℚ K * 2⁻¹ ^ nrComplexPlaces K / c) ^ n := by
        rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hc n), mul_assoc]
        calc (√(n : ℝ) ^ finrank ℚ K) ^ n * (m * c ^ n)
            ≤ (√(n : ℝ) ^ finrank ℚ K) ^ n * ((2 ^ finrank ℚ K) ^ n * (P * (2⁻¹ ^
                nrComplexPlaces K * √|(discr K : ℝ)|) ^ n) * D) :=
              mul_le_mul_of_nonneg_left h1 (pow_nonneg hs n)
          _ = _ := by ring
    _ ≤ (√|(discr K : ℝ)| * √(n : ℝ) ^ finrank ℚ K) ^ n * (D * P) * 1 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := mul_one _

section Absolute

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (A : Twist K ι)
  (Ω : Type*) [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- **Minkowski's theorem for a twisted height, absolutely** (RT96 Lemma 5.2): `Kⁿ` has a basis
`x₁, …, xₙ` whose absolute twisted heights satisfy
`∏ H_A(xᵢ) ≤ (|D_K|^{1/(2d)} · √n)ⁿ · |det A|_𝔸`. -/
theorem exists_linearIndependent_prod_absMulHeight_le :
    ∃ x : Fin (Fintype.card ι) → ι → K, LinearIndependent K x ∧
      ∏ k, A.absMulHeight (algebraMap K Ω ∘ x k) ≤
        (√|(discr K : ℝ)| ^ ((finrank ℚ K : ℝ))⁻¹ * √(Fintype.card ι)) ^ Fintype.card ι *
          A.absDet := by
  obtain ⟨x, hx, h⟩ := A.exists_linearIndependent_prod_mulHeight_le
  refine ⟨x, hx, ?_⟩
  have hd : finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have hR : 0 ≤ (∏ φ : K →+* ℂ, ‖(A.arch φ).det‖) * ∏ᶠ v : FinitePlace K, v (A.fin v).det :=
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (finprod_nonneg fun v ↦ apply_nonneg _ _)
  have hC : 0 ≤ √|(discr K : ℝ)| * √(Fintype.card ι) ^ finrank ℚ K := by positivity
  simp_rw [absMulHeight_algebraMap]
  rw [Real.finsetProd_rpow _ _ fun k _ ↦ A.mulHeight_nonneg _, absDet]
  calc (∏ k, A.mulHeight (x k)) ^ ((finrank ℚ K : ℝ))⁻¹
      ≤ ((√|(discr K : ℝ)| * √(Fintype.card ι) ^ finrank ℚ K) ^ Fintype.card ι *
          ((∏ φ : K →+* ℂ, ‖(A.arch φ).det‖) * ∏ᶠ v : FinitePlace K, v (A.fin v).det)) ^
          ((finrank ℚ K : ℝ))⁻¹ :=
        Real.rpow_le_rpow (Finset.prod_nonneg fun k _ ↦ A.mulHeight_nonneg _) h (by positivity)
    _ = _ := by
        have hpow : ((√|(discr K : ℝ)| * √(Fintype.card ι) ^ finrank ℚ K) ^ Fintype.card ι) ^
            ((finrank ℚ K : ℝ))⁻¹ =
            (√|(discr K : ℝ)| ^ ((finrank ℚ K : ℝ))⁻¹ * √(Fintype.card ι)) ^ Fintype.card ι := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hC, mul_comm (Fintype.card ι : ℝ),
            Real.rpow_mul hC, Real.rpow_natCast,
            Real.mul_rpow (Real.sqrt_nonneg _) (by positivity),
            Real.pow_rpow_inv_natCast (Real.sqrt_nonneg _) hd]
        rw [Real.mul_rpow (pow_nonneg hC _) hR, hpow]

end Absolute

end NumberField.Twist

end
end IntervalSource7

-- Upstream file QuantitativeSubspace/TwistedSymmetric.lean
section IntervalSource8
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






-- Used only inside proofs.



/-!
# Symmetric powers of a twist of the plane

D. Roy and J. L. Thunder, *An absolute Siegel's lemma*, J. reine angew. Math. **476** (1996),
1–26, §1 and §4. The case `n = 2` of the absolute Minkowski theorem (RT96 Prop. 5.3) runs through
the symmetric powers `S^r A` of a twist `A` of the plane, acting on the binary forms of degree `r`.
This file supplies them and the two facts Prop. 5.3 takes from §4:

* **Lemma 4.5** for `m = 2`: `det S^r M = (det M)^{r(r+1)/2}`, hence
  `|det S^r A|_𝔸 = |det A|_𝔸^{r(r+1)/2}`;
* **Lemma 4.8**, the half Prop. 5.3 uses: `H_A(x₁) ⋯ H_A(x_r) ≤ √2^r · H_{S^r A}(x₁ ⋯ x_r)`.

Binary forms are dehomogenized: `x₀ X + x₁ Y` is the polynomial `x₀ + x₁ T` (`binLinear`), a form
of degree `r` is a polynomial of degree at most `r` read on its first `r + 1` coefficients
(`coeffVec`), and `S^r M` is the matrix whose column `l` holds the coefficients of
`(M e₀)^{r-l} (M e₁)^l` (`Matrix.symPow`). That it acts on products of linear forms by
`S^r M (x₁ ⋯ x_r) = (M x₁) ⋯ (M x_r)` is the homogenization identity `homEval_prod_binLinear`;
functoriality, `S^r 1 = 1` and the action of ring homomorphisms follow, and Lemma 4.5 is proved by
`Matrix.diagonal_transvection_induction`, where `S^r` of a transvection is triangular with unit
diagonal and `S^r` of a diagonal matrix is diagonal.

**The norm on `S^r`.** RT96 give `S^r(Lⁿ)` the ℓ² norm in the monomial basis, and their addendum
corrects a claim that `S^r` of a unitary matrix preserves it. Nothing here needs that claim: the
archimedean components of `S^r A` are just `S^r A_φ`, and Lemma 4.8 at a complex place is proved
directly from the Mahler measure: `‖z‖ ≤ √2 · M(ℓ_z)` for a linear form, `M` is multiplicative,
and Landau's inequality `M(p) ≤ ‖p‖₂` (Mathlib's `mahlerMeasure_le_sqrt_sum_sq_norm_coeff`). At a
finite place it is an equality, Gauss's lemma (`Polynomial.iSup_coeff_mul`).

## Main definitions

* `Polynomial.binLinear`, `Polynomial.coeffVec`: linear forms and binary forms of degree `r`.
* `Matrix.symPow r M`: the `r`-th symmetric power of a `2 × 2` matrix.
* `NumberField.Twist.symPow A r`: the `r`-th symmetric power of a twist of the plane.

## Main results

* `Matrix.symPow_mulVec_coeffVec_prod`, `Matrix.symPow_mul`, `Matrix.symPow_one`,
  `Matrix.symPow_map`: the action on products, functoriality, ring homomorphisms.
* `Matrix.det_symPow`: RT96 Lemma 4.5 for `m = 2`.
* `NumberField.Twist.absDet_symPow`: `|det S^r A|_𝔸 = |det A|_𝔸^{r(r+1)/2}`.
* `NumberField.Twist.prod_absMulHeight_le`: RT96 Lemma 4.8 (lower half).

This is milestone Q2.2c of `QuantitativeSubspace/README.md` (its first part).
-/



open Finset Polynomial

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- The binary linear form `x₀ X + x₁ Y` of `x : Fin 2 → R`, dehomogenized at `X = 1`:
`x₀ + x₁ T`. -/
noncomputable def binLinear (x : Fin 2 → R) : R[X] := C (x 0) + C (x 1) * X

/-- The first `r + 1` coefficients of a polynomial: a binary form of degree `r`, dehomogenized,
read in the monomial basis `X^{r-k} Y^k`. -/
def coeffVec (r : ℕ) (p : R[X]) : Fin (r + 1) → R := fun k ↦ p.coeff k

/-- The homogenization in degree `r` of `p`, evaluated at the pair `(u, w)`:
`∑_{l ≤ r} p_l u^{r-l} w^l`. -/
noncomputable def homEval (r : ℕ) (u w p : R[X]) : R[X] :=
  ∑ l ∈ range (r + 1), C (p.coeff l) * u ^ (r - l) * w ^ l

theorem natDegree_binLinear_le (x : Fin 2 → R) : (binLinear x).natDegree ≤ 1 := by
  rw [binLinear, add_comm]
  exact natDegree_linear_le

theorem natDegree_prod_binLinear_le {r : ℕ} (x : Fin r → Fin 2 → R) :
    (∏ j, binLinear (x j)).natDegree ≤ r :=
  (natDegree_prod_le _ _).trans <| (sum_le_sum fun j _ ↦ natDegree_binLinear_le (x j)).trans
    (by simp)

theorem homEval_add (r : ℕ) (u w p q : R[X]) :
    homEval r u w (p + q) = homEval r u w p + homEval r u w q := by
  simp only [homEval, coeff_add, C_add, add_mul, sum_add_distrib]

theorem homEval_C_mul (r : ℕ) (u w : R[X]) (a : R) (p : R[X]) :
    homEval r u w (C a * p) = C a * homEval r u w p := by
  simp only [homEval, coeff_C_mul, C_mul, mul_sum, mul_assoc]

theorem homEval_succ {r : ℕ} (u w : R[X]) {p : R[X]} (hp : p.natDegree ≤ r) :
    homEval (r + 1) u w p = u * homEval r u w p := by
  rw [homEval, sum_range_succ, coeff_eq_zero_of_natDegree_lt (by omega), C_0, zero_mul,
    zero_mul, add_zero, homEval, mul_sum]
  refine sum_congr rfl fun l hl ↦ ?_
  rw [mem_range] at hl
  rw [show r + 1 - l = (r - l) + 1 by omega, pow_succ]
  ring

theorem homEval_mul_X (r : ℕ) (u w p : R[X]) :
    homEval (r + 1) u w (p * X) = w * homEval r u w p := by
  rw [homEval, sum_range_succ', coeff_mul_X_zero, C_0, zero_mul, zero_mul, add_zero, homEval,
    mul_sum]
  refine sum_congr rfl fun l hl ↦ ?_
  rw [coeff_mul_X, show r + 1 - (l + 1) = r - l by omega, pow_succ]
  ring

theorem homEval_mul_binLinear {r : ℕ} (u w : R[X]) {p : R[X]} (hp : p.natDegree ≤ r)
    (x : Fin 2 → R) :
    homEval (r + 1) u w (p * binLinear x) = homEval r u w p * (C (x 0) * u + C (x 1) * w) := by
  have : p * binLinear x = C (x 0) * p + C (x 1) * (p * X) := by rw [binLinear]; ring
  rw [this, homEval_add, homEval_C_mul, homEval_C_mul, homEval_succ u w hp, homEval_mul_X]
  ring

/-- **Homogenization is multiplicative on products of linear forms.** -/
theorem homEval_prod_binLinear (u w : R[X]) {r : ℕ} (x : Fin r → Fin 2 → R) :
    homEval r u w (∏ j, binLinear (x j)) = ∏ j, (C (x j 0) * u + C (x j 1) * w) := by
  induction r with
  | zero => simp [homEval]
  | succ r ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
      homEval_mul_binLinear u w (natDegree_prod_binLinear_le _), ih]

theorem binLinear_map {S : Type*} [CommRing S] (f : R →+* S) (x : Fin 2 → R) :
    binLinear (f ∘ x) = (binLinear x).map f := by
  simp [binLinear, Polynomial.map_add, Polynomial.map_mul]

theorem coeffVec_map {S : Type*} [CommRing S] (f : R →+* S) (r : ℕ) (p : R[X]) :
    coeffVec r (p.map f) = f ∘ coeffVec r p := by
  ext k
  simp [coeffVec]

/-- The standard point of the `j`-th factor of `X^{r-l} Y^l`: `e₁` for the first `l` factors and
`e₀` after them. -/
def unitPt (l j : ℕ) : Fin 2 → R := if j < l then ![0, 1] else ![1, 0]

theorem prod_binLinear_unitPt (l r : ℕ) :
    ∏ j : Fin r, binLinear (unitPt (R := R) l j) = X ^ min l r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, ih, Fin.val_last]
    by_cases h : r < l
    · rw [show min l (r + 1) = min l r + 1 by omega, pow_succ, unitPt, ite_eq_left h]
      simp [binLinear]
    · rw [show min l (r + 1) = min l r by omega, unitPt, ite_eq_right h]
      simp [binLinear]

theorem coeffVec_X_pow (r : ℕ) (l : Fin (r + 1)) :
    coeffVec r (X ^ (l : ℕ) : R[X]) = Pi.single l 1 := by
  ext k
  simp only [coeffVec, coeff_X_pow, Pi.single_apply, Fin.val_inj]

end Polynomial

namespace Matrix

variable {R : Type*} [CommRing R]

/-- **The `r`-th symmetric power of a `2 × 2` matrix**, in the monomial basis `X^{r-l} Y^l` of
binary forms of degree `r`: its column `l` holds the coefficients of `(M e₀)^{r-l} (M e₁)^l`. -/
noncomputable def symPow (r : ℕ) (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  of fun k l ↦ (binLinear (Mᵀ 0) ^ (r - l) * binLinear (Mᵀ 1) ^ (l : ℕ)).coeff k

theorem symPow_mulVec_coeffVec (r : ℕ) (M : Matrix (Fin 2) (Fin 2) R) (p : R[X]) :
    symPow r M *ᵥ coeffVec r p =
      coeffVec r (homEval r (binLinear (Mᵀ 0)) (binLinear (Mᵀ 1)) p) := by
  ext k
  simp only [mulVec, dotProduct, symPow, of_apply, coeffVec, homEval, finsetSum_coeff,
    mul_assoc, coeff_C_mul]
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ (binLinear (Mᵀ 0) ^ (r - l) *
    binLinear (Mᵀ 1) ^ l).coeff k * p.coeff l)]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem binLinear_mulVec (M : Matrix (Fin 2) (Fin 2) R) (x : Fin 2 → R) :
    binLinear (M *ᵥ x) = C (x 0) * binLinear (Mᵀ 0) + C (x 1) * binLinear (Mᵀ 1) := by
  simp only [binLinear, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply, C_add, C_mul]
  ring

/-- **The symmetric power on products**: `S^r M (x₁ ⋯ x_r) = (M x₁) ⋯ (M x_r)`. -/
theorem symPow_mulVec_coeffVec_prod (r : ℕ) (M : Matrix (Fin 2) (Fin 2) R)
    (x : Fin r → Fin 2 → R) :
    symPow r M *ᵥ coeffVec r (∏ j, binLinear (x j)) =
      coeffVec r (∏ j, binLinear (M *ᵥ x j)) := by
  rw [symPow_mulVec_coeffVec, homEval_prod_binLinear]
  simp only [binLinear_mulVec]

theorem symPow_mulVec_single (r : ℕ) (M : Matrix (Fin 2) (Fin 2) R) (l : Fin (r + 1)) :
    symPow r M *ᵥ Pi.single l 1 = coeffVec r (∏ j : Fin r, binLinear (M *ᵥ unitPt l j)) := by
  have hl : (X ^ (l : ℕ) : R[X]) = ∏ j : Fin r, binLinear (unitPt l j) := by
    rw [prod_binLinear_unitPt, min_eq_left (by omega)]
  rw [← coeffVec_X_pow, hl, symPow_mulVec_coeffVec_prod]

/-- **Functoriality of the symmetric power.** -/
theorem symPow_mul (r : ℕ) (M N : Matrix (Fin 2) (Fin 2) R) :
    symPow r (M * N) = symPow r M * symPow r N := by
  refine ext_of_mulVec_single fun l ↦ ?_
  rw [← mulVec_mulVec, symPow_mulVec_single, symPow_mulVec_single, symPow_mulVec_coeffVec_prod]
  simp only [mulVec_mulVec]

@[simp] theorem symPow_one (r : ℕ) : symPow r (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  refine ext_of_mulVec_single fun l ↦ ?_
  rw [symPow_mulVec_single, one_mulVec]
  simp only [one_mulVec]
  rw [prod_binLinear_unitPt, show min (l : ℕ) r = l by omega, coeffVec_X_pow]

theorem symPow_map {S : Type*} [CommRing S] (f : R →+* S) (r : ℕ) (M : Matrix (Fin 2) (Fin 2) R) :
    (symPow r M).map f = symPow r (M.map f) := by
  ext k l
  simp only [map_apply, symPow, of_apply, ← coeff_map, Polynomial.map_mul, Polynomial.map_pow,
    ← binLinear_map]
  rfl

theorem symPow_diagonal (r : ℕ) (D : Fin 2 → R) :
    symPow r (diagonal D) = diagonal fun l : Fin (r + 1) ↦ D 0 ^ (r - l) * D 1 ^ (l : ℕ) := by
  ext k l
  have h0 : binLinear ((diagonal D)ᵀ 0) = C (D 0) := by simp [binLinear]
  have h1 : binLinear ((diagonal D)ᵀ 1) = C (D 1) * X := by simp [binLinear]
  rw [symPow, of_apply, h0, h1, mul_pow, ← mul_assoc, ← C_pow, ← C_pow, ← C_mul,
    coeff_C_mul_X_pow, diagonal_apply]
  simp only [Fin.val_inj]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- `∑_{l ≤ r} l = r (r + 1) / 2`. -/
private theorem sum_val_fin (r : ℕ) : ∑ l : Fin (r + 1), (l : ℕ) = r * (r + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ l), Finset.sum_range_id, Nat.add_sub_cancel,
    Nat.mul_comm]

private theorem sum_sub_val_fin (r : ℕ) : ∑ l : Fin (r + 1), (r - l) = r * (r + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ r - l), ← sum_val_fin,
    Fin.sum_univ_eq_sum_range (fun l ↦ l)]
  have := Finset.sum_range_reflect (fun l ↦ l) (r + 1)
  simpa using this

variable {𝕜 : Type*} [Field 𝕜]

private theorem det_symPow_transvection (r : ℕ) (t : TransvectionStruct (Fin 2) 𝕜) :
    (symPow r t.toMatrix).det = 1 := by
  obtain ⟨i, j, hij, c⟩ := t
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · -- upper triangular: column `l` is `(c + X)^l`
    have h0 : binLinear ((transvection (0 : Fin 2) 1 c)ᵀ 0) = 1 := by
      simp [binLinear, transvection]
    have h1 : binLinear ((transvection (0 : Fin 2) 1 c)ᵀ 1) = X + C c := by
      simp [binLinear, transvection]; ring
    have hM : symPow r (transvection (0 : Fin 2) 1 c) = of fun k l : Fin (r + 1) ↦
        ((X + C c) ^ (l : ℕ)).coeff k := by
      ext k l
      rw [symPow, of_apply, of_apply, h0, h1, one_pow, one_mul]
    simp only [TransvectionStruct.toMatrix, Fin.zero_eta, Fin.isValue, Fin.mk_one]
    rw [hM, det_of_isUpperTriangular]
    · refine prod_eq_one fun l _ ↦ ?_
      rw [of_apply]
      have hd : ((X + C c) ^ (l : ℕ)).natDegree = (l : ℕ) := by
        rw [natDegree_pow, natDegree_X_add_C, mul_one]
      have h := ((monic_X_add_C c).pow (l : ℕ)).coeff_natDegree
      rwa [hd] at h
    · intro k l hlk
      rw [of_apply]
      refine coeff_eq_zero_of_natDegree_lt ?_
      rw [natDegree_pow, natDegree_X_add_C, mul_one]
      exact hlk
  · -- lower triangular: column `l` is `(1 + c X)^{r-l} X^l`
    have h0 : binLinear ((transvection (1 : Fin 2) 0 c)ᵀ 0) = 1 + C c * X := by
      simp [binLinear, transvection]
    have h1 : binLinear ((transvection (1 : Fin 2) 0 c)ᵀ 1) = X := by
      simp [binLinear, transvection]
    have hM : symPow r (transvection (1 : Fin 2) 0 c) = of fun k l : Fin (r + 1) ↦
        ((1 + C c * X) ^ (r - l) * X ^ (l : ℕ)).coeff k := by
      ext k l
      rw [symPow, of_apply, of_apply, h0, h1]
    simp only [TransvectionStruct.toMatrix, Fin.zero_eta, Fin.isValue, Fin.mk_one]
    rw [hM, det_of_isLowerTriangular]
    · refine prod_eq_one fun l _ ↦ ?_
      rw [of_apply, coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
      simp
    · intro k l hkl
      have hkl' : (k : ℕ) < l := Fin.lt_def.mp (OrderDual.toDual_lt_toDual.mp hkl)
      rw [of_apply, coeff_mul_X_pow']
      exact ite_eq_right (not_le.mpr hkl')
  · exact absurd rfl hij

/-- **The determinant of a symmetric power** (RT96 Lemma 4.5 for `m = 2`):
`det S^r M = (det M)^{r(r+1)/2}`. -/
theorem det_symPow (r : ℕ) (M : Matrix (Fin 2) (Fin 2) 𝕜) :
    (symPow r M).det = M.det ^ (r * (r + 1) / 2) := by
  refine diagonal_transvection_induction (fun M ↦ (symPow r M).det = M.det ^ (r * (r + 1) / 2))
    M (fun D _ ↦ ?_) (fun t ↦ ?_) fun A B hA hB ↦ ?_
  · rw [symPow_diagonal, det_diagonal, det_diagonal, prod_mul_distrib, prod_pow_eq_pow_sum,
      prod_pow_eq_pow_sum, sum_sub_val_fin, sum_val_fin, Fin.prod_univ_two, mul_pow]
  · rw [det_symPow_transvection, TransvectionStruct.det, one_pow]
  · rw [symPow_mul, det_mul, det_mul, hA, hB, mul_pow]

theorem det_symPow_ne_zero (r : ℕ) {M : Matrix (Fin 2) (Fin 2) 𝕜} (hM : M.det ≠ 0) :
    (symPow r M).det ≠ 0 := by
  rw [det_symPow]
  exact pow_ne_zero _ hM

end Matrix

namespace Polynomial

/-! ### Local estimates for products of linear forms -/

/-- The local factor of a polynomial of degree at most `r` only sees its first `r + 1`
coefficients. -/
theorem iSup_coeff_eq_iSup_coeffVec {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {r : ℕ}
    {p : K[X]} (hp : p.natDegree ≤ r) :
    (⨆ n : ℕ, v (p.coeff n)) = ⨆ k : Fin (r + 1), v (coeffVec r p k) := by
  refine le_antisymm (Real.iSup_le (fun n ↦ ?_) (Real.iSup_nonneg fun _ ↦ v.nonneg _))
    (Real.iSup_le (fun k ↦ le_ciSup (Finsupp.bddAbove_range_apply p.coeff v) (k : ℕ))
      (Real.iSup_nonneg fun _ ↦ v.nonneg _))
  rcases le_or_gt n r with h | h
  · exact Finite.le_ciSup_of_le (⟨n, Nat.lt_succ_of_le h⟩ : Fin (r + 1)) le_rfl
  · rw [p.coeff_eq_zero_of_natDegree_lt (hp.trans_lt h), map_zero]
    exact Real.iSup_nonneg fun _ ↦ v.nonneg _

theorem iSup_coeff_binLinear {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x : Fin 2 → K) :
    (⨆ n : ℕ, v ((binLinear x).coeff n)) = ⨆ i, v (x i) := by
  rw [iSup_coeff_eq_iSup_coeffVec v (natDegree_binLinear_le x)]
  refine iSup_congr fun i ↦ ?_
  fin_cases i <;> simp [coeffVec, binLinear]

/-- **Gauss's lemma for a product of linear forms.** -/
theorem iSup_coeff_prod_binLinear {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) {r : ℕ} (x : Fin r → Fin 2 → K) :
    (⨆ n : ℕ, v ((∏ j, binLinear (x j)).coeff n)) = ∏ j, ⨆ i, v (x j i) := by
  induction r with
  | zero =>
    rw [Fin.prod_univ_zero, Fin.prod_univ_zero,
      iSup_coeff_eq_iSup_coeffVec v (natDegree_one.le : _ ≤ 0)]
    simp [coeffVec]
  | succ r ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, iSup_coeff_mul hv, ih,
      iSup_coeff_binLinear]

theorem mahlerMeasure_binLinear (z : Fin 2 → ℂ) :
    (binLinear z).mahlerMeasure = max ‖z 0‖ ‖z 1‖ := by
  rcases eq_or_ne (z 1) 0 with h | h
  · simp [binLinear, h, mahlerMeasure_const]
  · rw [binLinear, add_comm, mahlerMeasure_C_mul_X_add_C, max_comm]

theorem norm_le_sqrt_two_mul_mahlerMeasure (z : Fin 2 → ℂ) :
    ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (Fin 2))‖ ≤ √2 * (binLinear z).mahlerMeasure := by
  rw [mahlerMeasure_binLinear, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    ← Real.sqrt_sq (le_max_of_le_left (norm_nonneg _) : 0 ≤ max ‖z 0‖ ‖z 1‖),
    ← Real.sqrt_mul zero_le_two]
  refine Real.sqrt_le_sqrt ?_
  have h0 : ‖z 0‖ ^ 2 ≤ max ‖z 0‖ ‖z 1‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
  have h1 : ‖z 1‖ ^ 2 ≤ max ‖z 0‖ ‖z 1‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
  linarith

/-- Landau's inequality, read on the first `r + 1` coefficients. -/
theorem mahlerMeasure_le_norm_coeffVec {r : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ r) :
    p.mahlerMeasure ≤ ‖(WithLp.toLp 2 (coeffVec r p) : EuclideanSpace ℂ (Fin (r + 1)))‖ := by
  refine (mahlerMeasure_le_sqrt_sum_sq_norm_coeff p).trans ?_
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [coeffVec]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ‖p.coeff k‖ ^ 2)]
  exact sum_le_sum_of_subset_of_nonneg (supp_subset_range (Nat.lt_succ_of_le hp))
    fun _ _ _ ↦ sq_nonneg _

theorem mahlerMeasure_prod {r : ℕ} (f : Fin r → ℂ[X]) :
    (∏ j, f j).mahlerMeasure = ∏ j, (f j).mahlerMeasure := by
  induction r with
  | zero => simp
  | succ r ih => rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, mahlerMeasure_mul, ih]

/-- **Lemma 4.8 at a complex place**: `∏ ‖z_j‖ ≤ √2^r ‖z₁ ⋯ z_r‖`, the product read on the
coefficients of the product of the linear forms. -/
theorem prod_norm_le_sqrt_two_pow_mul {r : ℕ} (z : Fin r → Fin 2 → ℂ) :
    ∏ j, ‖(WithLp.toLp 2 (z j) : EuclideanSpace ℂ (Fin 2))‖ ≤
      √2 ^ r * ‖(WithLp.toLp 2 (coeffVec r (∏ j, binLinear (z j))) :
        EuclideanSpace ℂ (Fin (r + 1)))‖ := by
  calc ∏ j, ‖(WithLp.toLp 2 (z j) : EuclideanSpace ℂ (Fin 2))‖
      ≤ ∏ j, (√2 * (binLinear (z j)).mahlerMeasure) :=
        prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          fun j _ ↦ norm_le_sqrt_two_mul_mahlerMeasure (z j)
    _ = √2 ^ r * (∏ j, binLinear (z j)).mahlerMeasure := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mahlerMeasure_prod]
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (mahlerMeasure_le_norm_coeffVec (natDegree_prod_binLinear_le z)) (by positivity)

end Polynomial

namespace NumberField.Twist

open Module IntermediateField Matrix

variable {K : Type*} [Field K] [NumberField K] (A : Twist K (Fin 2)) (r : ℕ)

/-- **The `r`-th symmetric power of a twist of the plane** (RT96 §1): `S^r A_v` at every place,
a twist of the space `S^r(K²) ≅ K^{r+1}` of binary forms of degree `r`. -/
noncomputable def symPow : Twist K (Fin (r + 1)) where
  arch φ := (A.arch φ).symPow r
  arch_det_ne_zero φ := det_symPow_ne_zero r (A.arch_det_ne_zero φ)
  arch_conjugate φ := by rw [A.arch_conjugate, symPow_map]
  fin v := (A.fin v).symPow r
  fin_det_ne_zero v := det_symPow_ne_zero r (A.fin_det_ne_zero v)
  finite_setOf_fin_ne_one := A.finite_setOf_fin_ne_one.subset fun v hv h ↦ hv (by
    simp only [h, symPow_one])

@[simp] theorem symPow_arch (φ : K →+* ℂ) : (A.symPow r).arch φ = (A.arch φ).symPow r := rfl

@[simp] theorem symPow_fin (v : FinitePlace K) : (A.symPow r).fin v = (A.fin v).symPow r := rfl

/-- **`|det S^r A|_𝔸 = |det A|_𝔸 ^ {r(r+1)/2}`** (RT96 Lemma 4.5). -/
theorem absDet_symPow : (A.symPow r).absDet = A.absDet ^ (r * (r + 1) / 2) := by
  have hf : (fun v : FinitePlace K ↦ v (A.fin v).det).HasFiniteMulSupport :=
    A.finite_setOf_fin_ne_one.subset fun v hv h ↦ hv (by simp [h])
  have h0 : 0 ≤ (∏ φ : K →+* ℂ, ‖(A.arch φ).det‖) * ∏ᶠ v : FinitePlace K, v (A.fin v).det :=
    mul_nonneg (prod_nonneg fun _ _ ↦ norm_nonneg _) (finprod_nonneg fun v ↦ apply_nonneg _ _)
  simp only [absDet, symPow_arch, symPow_fin, det_symPow, norm_pow, map_pow]
  rw [prod_pow, ← finprod_pow hf, ← mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul h0, ← Real.rpow_mul h0, mul_comm ((r * (r + 1) / 2 : ℕ) : ℝ)]

variable {E : Type*} [Field E] [NumberField E] [Algebra K E]

omit [NumberField E] in
/-- **Lemma 4.8 at a complex embedding.** -/
theorem prod_archFactor_le (φ : E →+* ℂ) {r : ℕ} (y : Fin r → Fin 2 → E) :
    ∏ j, A.archFactor φ (y j) ≤
      √2 ^ r * (A.symPow r).archFactor φ (coeffVec r (∏ j, binLinear (y j))) := by
  set M := A.arch (φ.comp (algebraMap K E))
  have hφ : φ ∘ coeffVec r (∏ j, binLinear (y j)) =
      coeffVec r (∏ j, binLinear (φ ∘ y j)) := by
    rw [← coeffVec_map, Polynomial.map_prod]
    simp only [binLinear_map]
  have h : (A.symPow r).archFactor φ (coeffVec r (∏ j, binLinear (y j))) =
      ‖(WithLp.toLp 2 (coeffVec r (∏ j, binLinear (M *ᵥ (φ ∘ y j)))) :
        EuclideanSpace ℂ (Fin (r + 1)))‖ := by
    rw [archFactor, symPow_arch, hφ, symPow_mulVec_coeffVec_prod]
  rw [h]
  exact prod_norm_le_sqrt_two_pow_mul fun j ↦ M *ᵥ (φ ∘ y j)

/-- **Lemma 4.8 at a finite place**, with equality: Gauss's lemma. -/
theorem finFactor_symPow (w : FinitePlace E) {r : ℕ} (y : Fin r → Fin 2 → E) :
    (A.symPow r).finFactor w (coeffVec r (∏ j, binLinear (y j))) =
      ∏ j, A.finFactor w (y j) := by
  set N := (A.fin (w.under K)).map (algebraMap K E)
  have hw : IsNonarchimedean w.1 := fun a b ↦ FinitePlace.add_le w a b
  rw [finFactor, symPow_fin, symPow_map, symPow_mulVec_coeffVec_prod]
  have h := iSup_coeff_prod_binLinear hw (fun j ↦ N *ᵥ y j)
  rw [iSup_coeff_eq_iSup_coeffVec _ (natDegree_prod_binLinear_le _)] at h
  exact h

/-- **RT96 Lemma 4.8, relative to a number field**: for nonzero `y₁, …, y_r`,
`∏ H_A(y_j) ≤ (√2^r)^{[E:ℚ]} · H_{S^r A}(y₁ ⋯ y_r)`. -/
theorem prod_mulHeight_le {r : ℕ} {y : Fin r → Fin 2 → E} (hy : ∀ j, y j ≠ 0) :
    ∏ j, A.mulHeight (y j) ≤ (√2 ^ r) ^ finrank ℚ E *
      (A.symPow r).mulHeight (coeffVec r (∏ j, binLinear (y j))) := by
  have hfin := fun j ↦ A.hasFiniteMulSupport_finFactor (hy j)
  simp only [mulHeight]
  rw [prod_mul_distrib, prod_comm, prod_finprod_comm _ _ fun j _ ↦ hfin j]
  simp_rw [← A.finFactor_symPow]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (finprod_nonneg fun w ↦ finFactor_nonneg _ w _)
  calc ∏ φ : E →+* ℂ, ∏ j, A.archFactor φ (y j)
      ≤ ∏ φ : E →+* ℂ, (√2 ^ r *
          (A.symPow r).archFactor φ (coeffVec r (∏ j, binLinear (y j)))) :=
        prod_le_prod₀ (fun φ _ ↦ prod_nonneg fun j _ ↦ A.archFactor_nonneg φ _)
          fun φ _ ↦ A.prod_archFactor_le φ y
    _ = _ := by
        rw [prod_mul_distrib, prod_const, card_univ, NumberField.Embeddings.card]

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- **RT96 Lemma 4.8** (the half used by Prop. 5.3): for nonzero `x₁, …, x_r ∈ Ω²`,
`∏ H_A(x_j) ≤ √2^r · H_{S^r A}(x₁ ⋯ x_r)`, the product read as the binary form
`∏ (x_{j0} X + x_{j1} Y)`. -/
theorem prod_absMulHeight_le {r : ℕ} {x : Fin r → Fin 2 → Ω} (hx : ∀ j, x j ≠ 0) :
    ∏ j, A.absMulHeight (x j) ≤
      √2 ^ r * (A.symPow r).absMulHeight (coeffVec r (∏ j, binLinear (x j))) := by
  have := numberField_adjoin_range (K := K) (fun p : Fin r × Fin 2 ↦ x p.1 p.2)
  set L := adjoin K (Set.range fun p : Fin r × Fin 2 ↦ x p.1 p.2)
  set y : Fin r → Fin 2 → L := fun j i ↦ ⟨x j i, subset_adjoin K _ ⟨(j, i), rfl⟩⟩
  have hxy : ∀ j, x j = L.val ∘ y j := fun j ↦ rfl
  have hy : ∀ j, y j ≠ 0 := fun j h ↦ hx j (by rw [hxy j, h]; ext; simp)
  have hP : coeffVec r (∏ j, binLinear (x j)) =
      L.val ∘ coeffVec r (∏ j, binLinear (y j)) := by
    rw [show (L.val : L → Ω) = (L.val : L →+* Ω) from rfl, ← coeffVec_map, Polynomial.map_prod]
    simp only [← binLinear_map]
    rfl
  rw [hP, absMulHeight_algHom]
  simp_rw [hxy, absMulHeight_algHom]
  rw [Real.finsetProd_rpow _ _ fun j _ ↦ A.mulHeight_nonneg _]
  calc (∏ j, A.mulHeight (y j)) ^ ((finrank ℚ L : ℝ))⁻¹
      ≤ ((√2 ^ r) ^ finrank ℚ L *
          (A.symPow r).mulHeight (coeffVec r (∏ j, binLinear (y j)))) ^
          ((finrank ℚ L : ℝ))⁻¹ :=
        Real.rpow_le_rpow (prod_nonneg fun j _ ↦ A.mulHeight_nonneg _)
          (A.prod_mulHeight_le hy) (by positivity)
    _ = _ := by
        rw [Real.mul_rpow (by positivity) (mulHeight_nonneg _ _),
          Real.pow_rpow_inv_natCast (by positivity) Module.finrank_pos.ne']

end NumberField.Twist

end
end IntervalSource8

-- Upstream file QuantitativeSubspace/TwistedPlane.lean
section IntervalSource9
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






-- Used only inside proofs.


/-!
# The absolute Minkowski theorem in the plane

D. Roy and J. L. Thunder, *An absolute Siegel's lemma*, J. reine angew. Math. **476** (1996),
1–26, Prop. 5.3: for a twist `A` of the plane over a number field `K`,

```text
μ₁(A) μ₂(A) ≤ 2 |det A|_𝔸,
```

the absolute minima taken over an algebraically closed field. The constant does not depend on `K`.
The proof, for each `r ≥ 1`:

1. Minkowski over `K` (Lemma 5.2, `TwistedMinkowski.lean`) applied to `S^r A` gives a basis
   `α₁, …, α_{r+1}` of the binary forms of degree `r` over `K` with
   `∏ H_{S^r A}(α_i) ≤ (|D_K|^{1/(2d)} √(r+1))^{r+1} |det A|_𝔸^{r(r+1)/2}`.
2. Over `Ω` each `α_i` splits into `r` linear forms `x_{i1}, …, x_{ir}`
   (`exists_eq_C_mul_prod_binLinear`, a factor `(1, 0)` for each root at infinity), and Lemma 4.8
   (`TwistedSymmetric.lean`) bounds `∏_j H_A(x_{ij}) ≤ √2^r H_{S^r A}(α_i)`.
3. **The counting argument** (`exists_linearIndependent_pair`): with `y₁` the `x_{ij}` of least
   height, `y₁` is proportional to at most `r(r+1)/2` of them, because independent forms divisible
   by `ℓ_{y₁}^s` number at most `r + 1 - s` (`card_filter_lt_card_le`); with `y₂` the least among
   the others, `(H(y₁) H(y₂))^{r(r+1)/2} ≤ ∏ H(x_{ij})`.

Taking the `r(r+1)/2`-th root gives `μ₁ μ₂ ≤ c_r |det A|_𝔸` with
`c_r = 2 (|D_K|^{1/d} (r+1))^{1/r}` (`planeConst`, `absMinimum_one_mul_absMinimum_two_le`), and
`c_r → 2` (`tendsto_planeConst`). RT also bound the degrees of `y₁, y₂` by `r`; the absolute minima
do not need it.

## Main definitions

* `NumberField.Twist.planeConst r`: the constant for a given `r` (over the implicit `K`).

## Main results

* `Polynomial.exists_eq_C_mul_prod_binLinear`: binary forms split over an algebraically closed
  field.
* `Polynomial.exists_linearIndependent_pair`: the counting argument.
* `NumberField.Twist.absMinimum_one_mul_absMinimum_two_le`: RT96 Prop. 5.3 for a given `r`.
* `NumberField.Twist.absMinimum_one_mul_absMinimum_two_le_two_mul`: RT96 Prop. 5.3,
  `μ₁ μ₂ ≤ 2 |det A|_𝔸`.

This is milestone Q2.2c of `QuantitativeSubspace/README.md` (its second part).
-/



open Finset Polynomial

namespace Polynomial

variable {Ω : Type*} [Field Ω]

theorem coeffVec_C_mul (r : ℕ) (c : Ω) (p : Polynomial Ω) :
    coeffVec r (C c * p) = c • coeffVec r p := by
  ext k
  simp [coeffVec, coeff_C_mul]

theorem binLinear_smul (a : Ω) (y : Fin 2 → Ω) : binLinear (a • y) = C a * binLinear y := by
  simp only [binLinear, Pi.smul_apply, smul_eq_mul, C_mul]
  ring

/-- **A binary form of degree `r` splits into `r` linear forms** over an algebraically closed
field: a nonzero polynomial of degree at most `r` is `c ∏_{j < r} (x_{j0} + x_{j1} T)` with every
`x_j ≠ 0` (a factor `x_j = (1, 0)` for each missing degree, the root at infinity). -/
theorem exists_eq_C_mul_prod_binLinear [IsAlgClosed Ω] {r : ℕ} {p : Polynomial Ω} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ r) :
    ∃ c ≠ 0, ∃ x : Fin r → Fin 2 → Ω, (∀ j, x j ≠ 0) ∧ p = C c * ∏ j, binLinear (x j) := by
  induction r generalizing p with
  | zero =>
    refine ⟨p.coeff 0, fun h ↦ hp0 ?_, finZeroElim, finZeroElim, ?_⟩
    · rw [eq_C_of_natDegree_le_zero hp, h, C_0]
    · rw [Fin.prod_univ_zero, mul_one]
      exact eq_C_of_natDegree_le_zero hp
  | succ r ih =>
    by_cases hd : p.natDegree = 0
    · refine ⟨p.coeff 0, fun h ↦ hp0 ?_, fun _ ↦ ![1, 0], fun _ h ↦ ?_, ?_⟩
      · rw [eq_C_of_natDegree_eq_zero hd, h, C_0]
      · simpa using congrFun h 0
      · simp only [binLinear, Matrix.cons_val_zero, Matrix.cons_val_one, C_1, C_0, zero_mul,
          add_zero, prod_const_one, mul_one]
        exact eq_C_of_natDegree_eq_zero hd
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root p fun h ↦ hd (natDegree_eq_of_degree_eq_some h)
    have hq := mul_divByMonic_eq_iff_isRoot.mpr hρ
    set q := p /ₘ (X - C ρ)
    have hq0 : q ≠ 0 := fun h ↦ hp0 (by rw [← hq, h, mul_zero])
    have hqd : q.natDegree ≤ r := by
      have := congrArg natDegree hq
      rw [natDegree_mul (X_sub_C_ne_zero ρ) hq0, natDegree_X_sub_C] at this
      omega
    obtain ⟨c, hc, x, hx, hqx⟩ := ih hq0 hqd
    refine ⟨c, hc, Fin.cons ![-ρ, 1] x, fun j ↦ ?_, ?_⟩
    · refine Fin.cases (fun h ↦ ?_) (fun j ↦ ?_) j
      · simpa using congrFun h 1
      · simpa using hx j
    · rw [Fin.prod_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [← hq, hqx]
      simp only [binLinear, Matrix.cons_val_zero, Matrix.cons_val_one, C_neg, C_1]
      ring

open scoped Classical in
/-- Splitting off the factors proportional to `y`: `∏ ℓ_{x_j} = b ℓ_y^m ∏_{j ∉ J} ℓ_{x_j}`, where
`J` is the set of `j` with `x_j ∈ Ω y` and `m = #J`. -/
theorem exists_prod_binLinear_eq {r : ℕ} (x : Fin r → Fin 2 → Ω) (y : Fin 2 → Ω) :
    ∃ b : Ω, ∏ j, binLinear (x j) = C b * binLinear y ^ #{j | ∃ a : Ω, x j = a • y} *
      ∏ j ∈ {j | ¬ ∃ a : Ω, x j = a • y}, binLinear (x j) := by
  let a : Fin r → Ω := fun j ↦ if h : ∃ a : Ω, x j = a • y then h.choose else 0
  have ha : ∀ j ∈ ({j | ∃ a : Ω, x j = a • y} : Finset (Fin r)),
      binLinear (x j) = C (a j) * binLinear y := fun j hj ↦ by
    have h : ∃ a : Ω, x j = a • y := (mem_filter.mp hj).2
    simp only [a, dite_eq_left h]
    rw [← binLinear_smul, ← h.choose_spec]
  refine ⟨∏ j ∈ {j | ∃ a : Ω, x j = a • y}, a j, ?_⟩
  rw [← prod_filter_mul_prod_filter_not univ (fun j ↦ ∃ a : Ω, x j = a • y),
    prod_congr rfl ha, prod_mul_distrib, prod_const, map_prod]

open Module in
open scoped Classical in
/-- **The forms divisible by `ℓ^{t+1}`.** Independent binary forms of degree `r`, each divisible
by `ℓ_y^{t+1}` in the homogeneous sense, number at most `r - t`: the forms `ℓ_y^{t+1} Q` with `Q`
of degree `r - t - 1` make up a space of dimension `r - t`. -/
theorem card_filter_lt_card_le {κ : Type*} [Fintype κ] {r : ℕ} {P : κ → Polynomial Ω}
    (hP : LinearIndependent Ω fun i ↦ coeffVec r (P i)) (c : κ → Ω) (x : κ → Fin r → Fin 2 → Ω)
    (hPx : ∀ i, P i = C (c i) * ∏ j, binLinear (x i j)) (y : Fin 2 → Ω) {t : ℕ} (ht : t < r) :
    #{i | t < #{j | ∃ a : Ω, x i j = a • y}} ≤ r - t := by
  set ℓ := binLinear y
  let Φ : (Fin (r - t) → Ω) →ₗ[Ω] (Fin (r + 1) → Ω) :=
    (LinearMap.pi fun k : Fin (r + 1) ↦ lcoeff Ω (k : ℕ)) ∘ₗ LinearMap.mulLeft Ω (ℓ ^ (t + 1)) ∘ₗ
      (degreeLT Ω (r - t)).subtype ∘ₗ (degreeLTEquiv Ω (r - t)).symm.toLinearMap
  set I : Finset κ := {i | t < #{j | ∃ a : Ω, x i j = a • y}}
  have hmem : ∀ i ∈ I, coeffVec r (P i) ∈ LinearMap.range Φ := by
    intro i hi
    have hm : t < #{j | ∃ a : Ω, x i j = a • y} := (mem_filter.mp hi).2
    obtain ⟨b, hb⟩ := exists_prod_binLinear_eq (x i) y
    set m := #{j | ∃ a : Ω, x i j = a • y}
    set R := ∏ j ∈ {j | ¬ ∃ a : Ω, x i j = a • y}, binLinear (x i j)
    set Q := C (c i * b) * ℓ ^ (m - (t + 1)) * R
    have hpow : ℓ ^ m = ℓ ^ (t + 1) * ℓ ^ (m - (t + 1)) := by
      rw [← pow_add, Nat.add_sub_cancel' hm]
    have hPQ : P i = ℓ ^ (t + 1) * Q := by
      rw [hPx, hb, hpow]
      simp only [Q, C_mul]
      ring
    have hcard : m + #{j | ¬ ∃ a : Ω, x i j = a • y} = r := by
      rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
    have hR : R.natDegree ≤ #{j | ¬ ∃ a : Ω, x i j = a • y} :=
      (natDegree_prod_le _ _).trans ((sum_le_sum fun j _ ↦ natDegree_binLinear_le _).trans
        (by simp))
    have hQ : Q.natDegree < r - t := by
      have h1 := natDegree_mul_le (p := C (c i * b) * ℓ ^ (m - (t + 1))) (q := R)
      have h2 := natDegree_C_mul_le (c i * b) (ℓ ^ (m - (t + 1)))
      have h3 : (ℓ ^ (m - (t + 1))).natDegree ≤ m - (t + 1) := by
        simpa using natDegree_pow_le_of_le (m - (t + 1)) (natDegree_binLinear_le y)
      change (C (c i * b) * ℓ ^ (m - (t + 1)) * R).natDegree < r - t
      omega
    refine ⟨degreeLTEquiv Ω (r - t) ⟨Q, mem_degreeLT.mpr
      (degree_le_natDegree.trans_lt (by exact_mod_cast hQ))⟩, ?_⟩
    ext k
    simp [Φ, coeffVec, hPQ]
  have hli : LinearIndependent Ω fun i : I ↦
      (⟨coeffVec r (P i), hmem i i.2⟩ : LinearMap.range Φ) :=
    LinearIndependent.of_comp (LinearMap.range Φ).subtype (hP.comp _ Subtype.val_injective)
  calc #I = Fintype.card I := (Fintype.card_coe I).symm
    _ ≤ finrank Ω (LinearMap.range Φ) := hli.fintype_card_le_finrank
    _ ≤ finrank Ω (Fin (r - t) → Ω) := LinearMap.finrank_range_le Φ
    _ = r - t := Module.finrank_fin_fun Ω

/-- `2 ∑_{t < r} (r - t) = r (r + 1)`. -/
private theorem two_mul_sum_range_sub (r : ℕ) : 2 * ∑ t ∈ range r, (r - t) = r * (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h : ∑ t ∈ range r, (r + 1 - t) = ∑ t ∈ range r, (r - t) + r := by
      calc ∑ t ∈ range r, (r + 1 - t) = ∑ t ∈ range r, ((r - t) + 1) :=
            sum_congr rfl fun t ht ↦ by have := mem_range.mp ht; omega
        _ = _ := by rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
    rw [sum_range_succ, h, Nat.add_sub_cancel_left]
    nlinarith [ih]

/-- `(ab)^s ≤ a^k b^l` for `0 ≤ a ≤ b`, `k ≤ s` and `k + l = 2s`. -/
private theorem mul_pow_le_pow_mul_pow {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {s k l : ℕ}
    (hk : k ≤ s) (hkl : k + l = 2 * s) : (a * b) ^ s ≤ a ^ k * b ^ l := by
  obtain ⟨d, rfl⟩ : ∃ d, s = k + d := ⟨s - k, by omega⟩
  have hb : 0 ≤ b := ha.trans hab
  calc (a * b) ^ (k + d) = a ^ k * (a ^ d * b ^ (k + d)) := by ring
    _ ≤ a ^ k * (b ^ d * b ^ (k + d)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ ha hab d) (pow_nonneg hb _)) (pow_nonneg ha _)
    _ = a ^ k * b ^ l := by rw [show l = d + (k + d) by omega]; ring

open scoped Classical in
/-- **The counting argument of RT96 Prop. 5.3.** Let `P₁, …, P_{r+1}` be independent binary forms
of degree `r`, each a product of `r` linear forms `ℓ_{x_{ij}}`, and let `h ≥ 0` be any function
on points. Then there are two independent points `y₁, y₂` among the `x_{ij}` with
`h(y₁) ≤ h(y₂)` and `(h(y₁) h(y₂))^{r(r+1)/2} ≤ ∏ h(x_{ij})`: `y₁` of least `h`, which divides at
most `r(r+1)/2` of the factors, and `y₂` of least `h` among the factors not proportional to it. -/
theorem exists_linearIndependent_pair {κ : Type*} [Fintype κ] {r : ℕ} (hr : 0 < r)
    (hκ : Fintype.card κ = r + 1) {P : κ → Polynomial Ω}
    (hP : LinearIndependent Ω fun i ↦ coeffVec r (P i)) (c : κ → Ω) (x : κ → Fin r → Fin 2 → Ω)
    (hx : ∀ i j, x i j ≠ 0) (hPx : ∀ i, P i = C (c i) * ∏ j, binLinear (x i j))
    (h : (Fin 2 → Ω) → ℝ) (h0 : ∀ y, 0 ≤ h y) :
    ∃ y₁ y₂ : Fin 2 → Ω, LinearIndependent Ω ![y₁, y₂] ∧ h y₁ ≤ h y₂ ∧
      (h y₁ * h y₂) ^ (r * (r + 1) / 2) ≤ ∏ i, ∏ j, h (x i j) := by
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨p₁, -, hp₁⟩ := exists_min_image univ (fun p : κ × Fin r ↦ h (x p.1 p.2)) univ_nonempty
  set y₁ := x p₁.1 p₁.2
  set S : Finset (κ × Fin r) := {p | ∃ a : Ω, x p.1 p.2 = a • y₁}
  set m : κ → ℕ := fun i ↦ #{j | ∃ a : Ω, x i j = a • y₁}
  have hm : ∀ i, m i ≤ r := fun i ↦ (card_le_univ _).trans (by simp)
  have hS : #S = ∑ i, m i := by
    simp only [S, m, card_filter, Fintype.sum_prod_type]
  have hmt : ∀ i, m i = ∑ t ∈ range r, if t < m i then 1 else 0 := fun i ↦ by
    rw [sum_boole, Nat.cast_id]
    have : (range r).filter (· < m i) = range (m i) := by
      ext t
      simp only [mem_filter, mem_range]
      have := hm i
      omega
    rw [this, card_range]
  have h2S : 2 * #S ≤ r * (r + 1) := by
    rw [← two_mul_sum_range_sub r, hS]
    refine Nat.mul_le_mul_left 2 ?_
    calc ∑ i, m i = ∑ i, ∑ t ∈ range r, if t < m i then 1 else 0 := sum_congr rfl fun i _ ↦ hmt i
      _ = ∑ t ∈ range r, #{i | t < m i} := by
        rw [sum_comm]
        exact sum_congr rfl fun t _ ↦ by rw [card_filter]
      _ ≤ _ := sum_le_sum fun t ht ↦
        card_filter_lt_card_le hP c x hPx y₁ (mem_range.mp ht)
  have hcardS : #S + #Sᶜ = (r + 1) * r := by
    rw [card_add_card_compl, Fintype.card_prod, hκ, Fintype.card_fin]
  have hSc : Sᶜ.Nonempty := by
    rw [← card_pos]
    nlinarith
  obtain ⟨p₂, hp₂S, hp₂⟩ := exists_min_image _ (fun p : κ × Fin r ↦ h (x p.1 p.2)) hSc
  set y₂ := x p₂.1 p₂.2
  have hp₂S' : ¬ ∃ a : Ω, y₂ = a • y₁ := by
    have := mem_compl.mp hp₂S
    simpa [S] using this
  refine ⟨y₁, y₂, LinearIndependent.pair_iff.mpr fun s t hst ↦ ?_, hp₁ p₂ (mem_univ _), ?_⟩
  · by_cases ht : t = 0
    · subst ht
      rw [zero_smul, add_zero, smul_eq_zero] at hst
      exact ⟨hst.resolve_right (hx _ _), rfl⟩
    · refine absurd ⟨-(t⁻¹ * s), ?_⟩ hp₂S'
      have h' : t • y₂ = -(s • y₁) := eq_neg_of_add_eq_zero_right hst
      calc y₂ = t⁻¹ • (t • y₂) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
        _ = -(t⁻¹ * s) • y₁ := by rw [h', smul_neg, smul_smul, neg_smul]
  · have hle : ∀ p : κ × Fin r, (if p ∈ S then h y₁ else h y₂) ≤ h (x p.1 p.2) := fun p ↦ by
      split_ifs with hp
      · exact hp₁ p (mem_univ _)
      · exact hp₂ p (mem_compl.mpr hp)
    have hs2 : 2 * (r * (r + 1) / 2) = r * (r + 1) :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self r)
    calc (h y₁ * h y₂) ^ (r * (r + 1) / 2)
        ≤ h y₁ ^ #S * h y₂ ^ #Sᶜ :=
          mul_pow_le_pow_mul_pow (h0 _) (hp₁ p₂ (mem_univ _)) (by omega)
            (by rw [hcardS, hs2, Nat.mul_comm])
      _ = ∏ p : κ × Fin r, if p ∈ S then h y₁ else h y₂ := by
          rw [prod_ite, prod_const, prod_const]
          congr 3 <;> ext p <;> simp
      _ ≤ ∏ p : κ × Fin r, h (x p.1 p.2) :=
          prod_le_prod₀ (fun p _ ↦ by split_ifs <;> exact h0 _) fun p _ ↦ hle p
      _ = ∏ i, ∏ j, h (x i j) := Fintype.prod_prod_type _

end Polynomial

namespace NumberField.Twist

open Module

variable {K : Type*} [Field K] [NumberField K] (A : Twist K (Fin 2))
  (Ω : Type*) [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]

/-- The constant of RT96 Prop. 5.3 for a given `r`:
`((√2^r · |D_K|^{1/(2d)} · √(r+1))^{r+1})^{2/(r(r+1))}`, which tends to `2` as `r → ∞`. -/
noncomputable def planeConst (r : ℕ) : ℝ :=
  ((√2 ^ r * (√|(discr K : ℝ)| ^ ((finrank ℚ K : ℝ))⁻¹ * √((r : ℝ) + 1))) ^ (r + 1)) ^
    (((r * (r + 1) / 2 : ℕ) : ℝ))⁻¹

/-- **RT96 Prop. 5.3 for a given `r`**: `μ₁(A) μ₂(A) ≤ c_r · |det A|_𝔸` with
`c_r = planeConst K r`. -/
theorem absMinimum_one_mul_absMinimum_two_le {r : ℕ} (hr : 0 < r) :
    A.absMinimum Ω 1 * A.absMinimum Ω 2 ≤ planeConst (K := K) r * A.absDet := by
  set s := r * (r + 1) / 2 with hs_def
  have hs : 0 < s := Nat.div_pos (by nlinarith) two_pos
  obtain ⟨α, hα, hαH⟩ := (A.symPow r).exists_linearIndependent_prod_absMulHeight_le Ω
  simp only [Fintype.card_fin, absDet_symPow] at hαH
  set P : Fin (Fintype.card (Fin (r + 1))) → Polynomial Ω :=
    fun i ↦ ∑ k : Fin (r + 1), C (algebraMap K Ω (α i k)) * X ^ (k : ℕ)
  have hcoeff : ∀ i, coeffVec r (P i) = algebraMap K Ω ∘ α i := fun i ↦ by
    ext k
    simp only [P, coeffVec, finsetSum_coeff, coeff_C_mul_X_pow, Function.comp_apply,
      Fin.val_inj]
    rw [sum_ite_eq]
    simp
  have hP : LinearIndependent Ω fun i ↦ coeffVec r (P i) := by
    simp_rw [hcoeff]
    exact linearIndependent_algebraMap_comp_iff.mpr hα
  have hP0 : ∀ i, P i ≠ 0 := fun i h ↦ hP.ne_zero i (by
    rw [h]
    rfl)
  have hPd : ∀ i, (P i).natDegree ≤ r := fun i ↦
    natDegree_sum_le_of_forall_le _ _ fun k _ ↦ (natDegree_C_mul_X_pow_le _ _).trans
      (Nat.lt_succ_iff.mp k.2)
  choose c hc x hx hPx using fun i ↦ exists_eq_C_mul_prod_binLinear (hP0 i) (hPd i)
  have hH : ∀ i, (A.symPow r).absMulHeight (algebraMap K Ω ∘ α i) =
      (A.symPow r).absMulHeight (coeffVec r (∏ j, binLinear (x i j))) := fun i ↦ by
    rw [← hcoeff, hPx, coeffVec_C_mul, absMulHeight_smul _ _ (hc i)]
  obtain ⟨y₁, y₂, hy, h12, hprod⟩ := exists_linearIndependent_pair hr (by simp) hP c x hx hPx
    A.absMulHeight A.absMulHeight_nonneg
  set B := √2 ^ r * (√|(discr K : ℝ)| ^ ((finrank ℚ K : ℝ))⁻¹ * √((r : ℝ) + 1))
  have hB : 0 ≤ B := by positivity
  -- the product of all the heights
  have hall : (A.absMulHeight y₁ * A.absMulHeight y₂) ^ s ≤ B ^ (r + 1) * A.absDet ^ s := by
    refine hprod.trans ?_
    calc ∏ i, ∏ j, A.absMulHeight (x i j)
        ≤ ∏ i, (√2 ^ r * (A.symPow r).absMulHeight (algebraMap K Ω ∘ α i)) :=
          prod_le_prod₀ (fun i _ ↦ prod_nonneg fun j _ ↦ A.absMulHeight_nonneg _)
            fun i _ ↦ (hH i).symm ▸ A.prod_absMulHeight_le (hx i)
      _ = (√2 ^ r) ^ (r + 1) * ∏ i, (A.symPow r).absMulHeight (algebraMap K Ω ∘ α i) := by
          rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
          congr 2
          exact Fintype.card_fin _
      _ ≤ (√2 ^ r) ^ (r + 1) * ((√|(discr K : ℝ)| ^ ((finrank ℚ K : ℝ))⁻¹ *
            √((r + 1 : ℕ) : ℝ)) ^ (r + 1) * A.absDet ^ s) :=
          mul_le_mul_of_nonneg_left hαH (by positivity)
      _ = B ^ (r + 1) * A.absDet ^ s := by
          simp only [B, mul_pow, Nat.cast_add, Nat.cast_one]
          ring
  -- the two minima
  have hy₁ : y₁ ≠ 0 := by simpa using hy.ne_zero 0
  have hμ₁ : A.absMinimum Ω 1 ≤ A.absMulHeight y₁ := A.absMinimum_one_le hy₁
  have hμ₂ : A.absMinimum Ω 2 ≤ A.absMulHeight y₂ := A.absMinimum_le two_pos hy fun j ↦ by
    fin_cases j
    · exact h12
    · exact le_rfl
  have hμ₁0 : 0 ≤ A.absMinimum Ω 1 := (A.absMinimum_pos one_pos (by simp)).le
  have hH0 : 0 ≤ A.absMulHeight y₁ * A.absMulHeight y₂ :=
    mul_nonneg (A.absMulHeight_nonneg _) (A.absMulHeight_nonneg _)
  have hs' : s ≠ 0 := hs.ne'
  calc A.absMinimum Ω 1 * A.absMinimum Ω 2 ≤ A.absMulHeight y₁ * A.absMulHeight y₂ :=
        mul_le_mul hμ₁ hμ₂ (A.absMinimum_pos two_pos (by simp)).le (A.absMulHeight_nonneg _)
    _ = ((A.absMulHeight y₁ * A.absMulHeight y₂) ^ s) ^ ((s : ℝ))⁻¹ :=
        (Real.pow_rpow_inv_natCast hH0 hs').symm
    _ ≤ (B ^ (r + 1) * A.absDet ^ s) ^ ((s : ℝ))⁻¹ :=
        Real.rpow_le_rpow (pow_nonneg hH0 _) hall (by positivity)
    _ = planeConst (K := K) r * A.absDet := by
        rw [Real.mul_rpow (by positivity) (pow_nonneg A.absDet_pos.le _),
          Real.pow_rpow_inv_natCast A.absDet_pos.le hs']
        rfl

private theorem log_planeConst {r : ℕ} (hr : 0 < r) :
    planeConst (K := K) r = Real.exp (Real.log 2 +
      (2 * Real.log (√|(discr K : ℝ)| ^ ((finrank ℚ K : ℝ))⁻¹) + Real.log ((r : ℝ) + 1)) / r) := by
  set a := √|(discr K : ℝ)| ^ ((finrank ℚ K : ℝ))⁻¹
  have ha : 0 < a := Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (abs_pos.mpr (by
    exact_mod_cast discr_ne_zero K))) _
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hB : 0 < √2 ^ r * (a * √((r : ℝ) + 1)) := by positivity
  have hs : (((r * (r + 1) / 2 : ℕ) : ℝ)) = r * (r + 1) / 2 := by
    rw [Nat.cast_div (Nat.even_mul_succ_self r).two_dvd two_ne_zero]
    push_cast
    ring
  rw [planeConst, ← Real.exp_log (Real.rpow_pos_of_pos (pow_pos hB _) _), Real.log_rpow
    (pow_pos hB _), Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul ha.ne' (by positivity), Real.log_sqrt zero_le_two,
    Real.log_sqrt (by positivity), hs]
  congr 1
  field_simp
  push_cast
  ring

/-- **The constant of RT96 Prop. 5.3 tends to `2`.** -/
theorem tendsto_planeConst : Filter.Tendsto (planeConst (K := K)) Filter.atTop (nhds 2) := by
  set a := √|(discr K : ℝ)| ^ ((finrank ℚ K : ℝ))⁻¹
  have hinv : Filter.Tendsto (fun r : ℕ ↦ ((r : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlog : Filter.Tendsto (fun r : ℕ ↦ Real.log ((r : ℝ) + 1) / r) Filter.atTop (nhds 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    refine this.congr fun r ↦ ?_
    simp
  have hlim : Filter.Tendsto (fun r : ℕ ↦ Real.exp (Real.log 2 +
      (2 * Real.log a + Real.log ((r : ℝ) + 1)) / r)) Filter.atTop (nhds 2) := by
    have h := (Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds (x := Real.log 2)).add
      ((hinv.const_mul (2 * Real.log a)).add hlog))
    rw [mul_zero, add_zero, add_zero, Real.exp_log two_pos] at h
    refine h.congr fun r ↦ ?_
    simp only [Function.comp_apply, div_eq_mul_inv]
    ring_nf
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with r hr
  exact (log_planeConst hr).symm

/-- **The absolute Minkowski theorem in the plane** (RT96 Prop. 5.3, with RT's constant):
`μ₁(A) μ₂(A) ≤ 2 |det A|_𝔸` for every twist `A` of the plane over a number field `K`, the
absolute minima taken over an algebraically closed `Ω`. The constant is absolute: the
discriminant of `K`, which enters each `planeConst K r`, disappears as `r → ∞`. -/
theorem absMinimum_one_mul_absMinimum_two_le_two_mul :
    A.absMinimum Ω 1 * A.absMinimum Ω 2 ≤ 2 * A.absDet := by
  refine ge_of_tendsto ((tendsto_planeConst (K := K)).mul_const A.absDet) ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with r hr
  exact A.absMinimum_one_mul_absMinimum_two_le Ω hr

end NumberField.Twist

end
end IntervalSource9

-- Upstream file QuantitativeSubspace/TwistedPullback.lean
section IntervalSource10
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.



/-!
# Pulling a twisted height back along an injective map

D. Roy and J. L. Thunder, *An absolute Siegel's lemma*, J. reine angew. Math. **476** (1996),
1–26, Lemma 3.2 and Proposition 4.2 with the determinant identity of Corollary 4.3: for a twist
`A` of `Kⁿ` and an injective `K`-linear map `P : Kᵐ → Kⁿ` there is a twist `B` of `Kᵐ` with

```text
H_A(P y) = H_B(y)   for every y ∈ Ωᵐ,      |det B|_𝔸 = H_A(P Ωᵐ).
```

RT build `B` from Lemma 3.2(i), a norm-preserving reparametrization of `A_v P` at each place.
In the carrier of Q2.0 a finite component must be `K`-rational, so we do not orthonormalize there
but read the max norm off a **maximal minor**: if the `m × m` minor `N` of `M = A_v P` on the rows
`s` has the largest absolute value, Cramer's rule writes every row of `M` as a combination of the
rows of `N` with coefficients of absolute value at most `1`, so `‖M y‖ = ‖N y‖` for every `y`,
over every extension. At an infinite place `B_φ` is the positive square root of the Gram matrix
`(A_φ P)ᴴ (A_φ P)`; its uniqueness makes the conjugation condition automatic.

## Main definitions

* `NumberField.Twist.pullback A P hP`: the twist `B`, for `P : Matrix ι (Fin m) K` with linearly
  independent columns.

## Main results

* `Matrix.iSup_mulVec_eq_of_isMaxMinor`: the maximal-minor identity at a nonarchimedean
  absolute value.
* `NumberField.Twist.absMulHeight_pullback`: `H_B(y) = H_A(P y)` (RT96 (4.1)).
* `NumberField.Twist.absDet_pullback`: `|det B|_𝔸 = H_A(P Ωᵐ)` (RT96 Cor. 4.3).

This is milestone Q2.2a of `QuantitativeSubspace/README.md` (its third part).
-/



open Finset Function Module Matrix exteriorPower IntermediateField

namespace Matrix

/-! ### Ultrametric linear algebra -/

section Nonarch

variable {L : Type*} [Field L] {v : AbsoluteValue L ℝ}

private theorem apply_sum_le (hv : IsNonarchimedean v) {α : Type*} (s : Finset α) (f : α → L)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ a ∈ s, v (f a) ≤ c) : v (∑ a ∈ s, f a) ≤ c := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using hc
  · exact (hv.apply_sum_le_sup hne).trans (Finset.sup'_le _ _ h)

/-- The ultrametric bound for a matrix acting on a vector. -/
theorem apply_mulVec_le (hv : IsNonarchimedean v) {ι κ : Type*} [Fintype κ] (M : Matrix ι κ L)
    (y : κ → L) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hM : ∀ i j, v (M i j) ≤ a)
    (hy : ∀ j, v (y j) ≤ c) (i : ι) : v ((M *ᵥ y) i) ≤ a * c :=
  apply_sum_le hv _ _ (mul_nonneg ha hc) fun j _ ↦ by
    rw [map_mul]
    exact mul_le_mul (hM i j) (hy j) (v.nonneg _) ha

/-- An integral square matrix has an integral determinant. -/
theorem apply_det_le_one (hv : IsNonarchimedean v) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (N : Matrix κ κ L) (hN : ∀ i j, v (N i j) ≤ 1) : v N.det ≤ 1 := by
  rw [det_apply']
  refine apply_sum_le hv _ _ zero_le_one fun σ _ ↦ ?_
  have h1 : v ((Equiv.Perm.sign σ : ℤ) : L) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
  rw [map_mul, h1, one_mul, map_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ v.nonneg _) fun i _ ↦ hN _ _

private theorem iSup_nonneg' {κ : Type*} (f : κ → L) : 0 ≤ ⨆ j, v (f j) :=
  Real.iSup_nonneg fun _ ↦ v.nonneg _

private theorem le_iSup' {κ : Type*} [Finite κ] (f : κ → L) (j : κ) : v (f j) ≤ ⨆ j, v (f j) :=
  Finite.le_ciSup_of_le j le_rfl

/-- **An integral matrix with a unit determinant preserves the max norm.** -/
theorem iSup_mulVec_eq_of_det (hv : IsNonarchimedean v) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (N : Matrix κ κ L) (hN : ∀ i j, v (N i j) ≤ 1) (hdet : v N.det = 1) (y : κ → L) :
    ⨆ i, v ((N *ᵥ y) i) = ⨆ j, v (y j) := by
  have hdet0 : N.det ≠ 0 := fun h ↦ by simp [h] at hdet
  refine le_antisymm (Real.iSup_le (fun i ↦ ?_) (iSup_nonneg' y)) (Real.iSup_le (fun j ↦ ?_)
    (iSup_nonneg' _))
  · simpa using apply_mulVec_le hv N y zero_le_one (iSup_nonneg' y) hN (le_iSup' y) i
  · have hinv : ∀ i j, v (N⁻¹ i j) ≤ 1 := fun i j ↦ by
      rw [inv_def, Matrix.smul_apply, smul_eq_mul, map_mul, Ring.inverse_eq_inv', map_inv₀, hdet,
        inv_one, one_mul, adjugate_apply]
      refine apply_det_le_one hv _ fun a b ↦ ?_
      rcases eq_or_ne a j with rfl | ha
      · rw [updateRow_self]
        rcases eq_or_ne b i with rfl | hb <;> simp [*]
      · rw [updateRow_ne ha]
        exact hN a b
    have hy : N⁻¹ *ᵥ (N *ᵥ y) = y := by
      rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet0), one_mulVec]
    conv_lhs => rw [← hy]
    simpa using apply_mulVec_le hv N⁻¹ (N *ᵥ y) zero_le_one (iSup_nonneg' _) hinv
      (le_iSup' _) j

/-- **The maximal-minor identity.** If the minor of `M` on the rows `s` is nonzero and has the
largest absolute value among all `m × m` minors, then `M` and that minor give the same max norm
to every vector: by Cramer's rule each row of `M` is a combination of the rows `s` with
coefficients of absolute value at most `1`. -/
theorem iSup_mulVec_eq_of_isMaxMinor (hv : IsNonarchimedean v) {ι κ : Type*} [Finite ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix ι κ L) (s : κ → ι) (hs : (M.submatrix s id).det ≠ 0)
    (hmax : ∀ s' : κ → ι, v (M.submatrix s' id).det ≤ v (M.submatrix s id).det) (y : κ → L) :
    ⨆ i, v ((M *ᵥ y) i) = ⨆ j, v ((M.submatrix s id *ᵥ y) j) := by
  set N := M.submatrix s id
  refine le_antisymm (Real.iSup_le (fun i ↦ ?_) (iSup_nonneg' _))
    (Real.iSup_le (fun j ↦ le_iSup' (M *ᵥ y) (s j)) (iSup_nonneg' _))
  set c := M i ᵥ* N⁻¹
  have hMy : (M *ᵥ y) i = c ⬝ᵥ (N *ᵥ y) := by
    rw [dotProduct_mulVec, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hs),
      vecMul_one]
    rfl
  have hc : ∀ j, v (c j) ≤ 1 := fun j ↦ by
    have hcj : c j = N.det⁻¹ * (M.submatrix (Function.update s j i) id).det := by
      have hrow : N.updateRow j (M i) = M.submatrix (Function.update s j i) id := by
        ext a b
        rcases eq_or_ne a j with rfl | ha
        · simp [N]
        · simp [N, updateRow_ne ha, Function.update_of_ne ha]
      rw [← hrow, show c j = (M i ᵥ* N⁻¹) j from rfl, inv_def, vecMul_smul, Pi.smul_apply,
        smul_eq_mul, Ring.inverse_eq_inv', ← mulVec_transpose, adjugate_transpose,
        ← cramer_eq_adjugate_mulVec, cramer_apply, updateCol_transpose, det_transpose]
    rw [hcj, map_mul, map_inv₀, inv_mul_le_iff₀ ((v.pos_iff).mpr hs), mul_one]
    exact hmax _
  rw [hMy]
  refine apply_sum_le hv _ _ (iSup_nonneg' _) fun j _ ↦ ?_
  rw [map_mul]
  calc v (c j) * v ((N *ᵥ y) j) ≤ 1 * ⨆ j, v ((N *ᵥ y) j) :=
        mul_le_mul (hc j) (le_iSup' _ j) (v.nonneg _) zero_le_one
    _ = _ := one_mul _

end Nonarch

/-! ### Maximal minors and Plücker coordinates -/

section Minors

variable {L : Type*} [Field L] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

/-- The Plücker coordinates of the columns of `P` are its maximal minors on increasing rows. -/
theorem plucker_col_eq_det (P : Matrix ι (Fin m) L) (t : Set.powersetCard ι m) :
    plucker m P.col t =
      (P.submatrix ((t : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq t)) id).det := by
  rw [show P.col = Pᵀ.row from rfl, plucker_row_eq_det_submatrix, ← transpose_submatrix,
    det_transpose]

omit [Fintype ι] in
/-- **A matrix with linearly independent columns has a nonzero maximal minor.** -/
theorem exists_det_submatrix_ne_zero [Finite ι] {P : Matrix ι (Fin m) L}
    (hP : LinearIndependent L P.col) :
    ∃ s : Fin m → ι, (P.submatrix s id).det ≠ 0 := by
  have := Fintype.ofFinite ι
  obtain ⟨t, ht⟩ := Function.ne_iff.mp (plucker_ne_zero hP)
  exact ⟨_, by rwa [← plucker_col_eq_det]⟩

/-- **Every maximal minor is a Plücker coordinate up to sign**, or zero: on rows `s` that repeat
an index it vanishes, and otherwise sorting `s` permutes the rows. -/
theorem det_submatrix_eq_zero_or (P : Matrix ι (Fin m) L) (s : Fin m → ι) :
    (P.submatrix s id).det = 0 ∨ ∃ t : Set.powersetCard ι m,
      (P.submatrix s id).det = plucker m P.col t ∨
        (P.submatrix s id).det = -plucker m P.col t := by
  by_cases hs : Function.Injective s
  · right
    set σ := Tuple.sort s
    have hmono : StrictMono (s ∘ σ) :=
      (Tuple.monotone_sort s).strictMono_of_injective (hs.comp σ.injective)
    have hcard : (univ.image s).card = m := by
      rw [card_image_of_injective _ hs, card_univ, Fintype.card_fin]
    set t : Set.powersetCard ι m := ⟨univ.image s, hcard⟩
    have hemb : s ∘ σ = (univ.image s).orderEmbOfFin hcard :=
      Finset.orderEmbOfFin_unique hcard (fun x ↦ mem_image_of_mem s (mem_univ _)) hmono
    have hdet : plucker m P.col t = Equiv.Perm.sign σ * (P.submatrix s id).det := by
      rw [plucker_col_eq_det, ← det_permute, submatrix_submatrix, comp_id]
      exact congrArg (fun f ↦ (P.submatrix f id).det) hemb.symm
    refine ⟨t, ?_⟩
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] at hdet
    · left
      simpa using hdet.symm
    · right
      rw [hdet]
      simp
  · left
    obtain ⟨a, b, hab, hne⟩ : ∃ a b, s a = s b ∧ a ≠ b := by
      simpa [Function.Injective, not_forall] using hs
    exact det_zero_of_row_eq hne (by ext j; simp [hab])

variable {v : AbsoluteValue L ℝ}

/-- Every maximal minor is bounded by the largest Plücker coordinate. -/
theorem apply_det_submatrix_le_iSup (P : Matrix ι (Fin m) L) (s : Fin m → ι) :
    v (P.submatrix s id).det ≤ ⨆ t, v (plucker m P.col t) := by
  rcases det_submatrix_eq_zero_or P s with h | ⟨t, h | h⟩
  · rw [h, map_zero]
    exact Real.iSup_nonneg fun _ ↦ v.nonneg _
  · rw [h]
    exact Finite.le_ciSup_of_le t le_rfl
  · rw [h, map_neg_eq_map]
    exact Finite.le_ciSup_of_le t le_rfl

/-- At a maximal minor the largest Plücker coordinate is attained. -/
theorem iSup_plucker_col_eq (P : Matrix ι (Fin m) L) (s : Fin m → ι)
    (hmax : ∀ s' : Fin m → ι, v (P.submatrix s' id).det ≤ v (P.submatrix s id).det) :
    ⨆ t, v (plucker m P.col t) = v (P.submatrix s id).det :=
  le_antisymm (Real.iSup_le (fun t ↦ by rw [plucker_col_eq_det]; exact hmax _) (v.nonneg _))
    (apply_det_submatrix_le_iSup P s)

end Minors

/-! ### Gram matrices -/

section Gram

open scoped MatrixOrder ComplexOrder

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The square of the ℓ² norm of `M z` is read off the Gram matrix `Mᴴ M`. -/
theorem norm_toLp_mulVec_sq (M : Matrix ι κ ℂ) (z : κ → ℂ) :
    ‖(WithLp.toLp 2 (M *ᵥ z) : EuclideanSpace ℂ ι)‖ ^ 2 = (star z ⬝ᵥ ((Mᴴ * M) *ᵥ z)).re := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, EuclideanSpace.norm_sq_eq, dotProduct,
    Complex.re_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  norm_cast

/-- Two matrices with the same Gram matrix give the same ℓ² norms. -/
theorem norm_toLp_mulVec_eq_of_gram {M : Matrix ι κ ℂ} {B : Matrix κ κ ℂ} (h : Bᴴ * B = Mᴴ * M)
    (z : κ → ℂ) : ‖(WithLp.toLp 2 (B *ᵥ z) : EuclideanSpace ℂ κ)‖ =
      ‖(WithLp.toLp 2 (M *ᵥ z) : EuclideanSpace ℂ ι)‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_toLp_mulVec_sq, norm_toLp_mulVec_sq, h]

omit [Fintype κ] in
private theorem map_star_eq_transpose {X : Matrix κ κ ℂ} (hX : X.IsHermitian) :
    X.map (starRingEnd ℂ) = Xᵀ := by
  ext i j
  simpa using hX.apply j i

variable [DecidableEq κ]

/-- **The positive square root of the Gram matrix** of `M`: a square matrix with the same Gram
matrix, so the same ℓ² norms (RT96 Lemma 3.2(i) at an infinite place). -/
noncomputable def gramSqrt (M : Matrix ι κ ℂ) : Matrix κ κ ℂ := CFC.sqrt (Mᴴ * M)

theorem gramSqrt_conjTranspose_mul_self (M : Matrix ι κ ℂ) :
    (gramSqrt M)ᴴ * gramSqrt M = Mᴴ * M := by
  have hG : 0 ≤ Mᴴ * M := (posSemidef_conjTranspose_mul_self M).nonneg
  rw [gramSqrt, (CFC.sqrt_nonneg (Mᴴ * M)).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self _ hG]

theorem norm_toLp_gramSqrt_mulVec (M : Matrix ι κ ℂ) (z : κ → ℂ) :
    ‖(WithLp.toLp 2 (gramSqrt M *ᵥ z) : EuclideanSpace ℂ κ)‖ =
      ‖(WithLp.toLp 2 (M *ᵥ z) : EuclideanSpace ℂ ι)‖ :=
  norm_toLp_mulVec_eq_of_gram (gramSqrt_conjTranspose_mul_self M) z

theorem det_gramSqrt_ne_zero {M : Matrix ι κ ℂ} (hM : ∀ z, M *ᵥ z = 0 → z = 0) :
    (gramSqrt M).det ≠ 0 := by
  intro h0
  obtain ⟨z, hz, hBz⟩ := (exists_mulVec_eq_zero_iff (M := gramSqrt M)).mpr h0
  refine hz (hM z ?_)
  have h := norm_toLp_gramSqrt_mulVec M z
  rw [hBz, WithLp.toLp_zero, norm_zero, eq_comm, norm_eq_zero] at h
  exact (WithLp.toLp_eq_zero 2).mp h

/-- **The square root of the Gram matrix commutes with complex conjugation.** -/
theorem gramSqrt_map_conj (M : Matrix ι κ ℂ) :
    gramSqrt (M.map (starRingEnd ℂ)) = (gramSqrt M).map (starRingEnd ℂ) := by
  have hG := posSemidef_conjTranspose_mul_self M
  have hB := (CFC.sqrt_nonneg (Mᴴ * M)).posSemidef
  have hGc : (M.map (starRingEnd ℂ))ᴴ * M.map (starRingEnd ℂ) = (Mᴴ * M).map (starRingEnd ℂ) := by
    rw [Matrix.map_mul, conjTranspose_map (starRingEnd ℂ) (fun _ ↦ rfl)]
  have h1 : 0 ≤ (Mᴴ * M).map (starRingEnd ℂ) := by
    rw [map_star_eq_transpose hG.isHermitian]
    exact hG.transpose.nonneg
  have h2 : 0 ≤ (CFC.sqrt (Mᴴ * M)).map (starRingEnd ℂ) := by
    rw [map_star_eq_transpose hB.isHermitian]
    exact hB.transpose.nonneg
  simp only [gramSqrt]
  rw [hGc, CFC.sqrt_eq_iff _ _ h1 h2, ← Matrix.map_mul, CFC.sqrt_mul_sqrt_self _ hG.nonneg]

end Gram

end Matrix

namespace Matrix

variable {L : Type*} [Field L] {ι κ : Type*} [Fintype κ]

/-- A matrix with linearly independent columns is injective. -/
theorem eq_zero_of_mulVec_eq_zero_of_linearIndependent {Q : Matrix ι κ L}
    (hQ : LinearIndependent L Q.col) {z : κ → L} (h : Q *ᵥ z = 0) : z = 0 :=
  funext <| Fintype.linearIndependent_iff.mp hQ z <| funext fun i ↦ by
    simpa [mulVec, dotProduct, mul_comm] using congrFun h i

variable [Fintype ι] [DecidableEq ι]

omit [Fintype κ] in
/-- An invertible matrix keeps columns linearly independent. -/
theorem linearIndependent_col_mul {M : Matrix ι ι L} (hM : M.det ≠ 0) {Q : Matrix ι κ L}
    (hQ : LinearIndependent L Q.col) : LinearIndependent L (M * Q).col := by
  have hinj : Function.Injective M.mulVecLin :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det M).mpr hM.isUnit)
  have h : (M * Q).col = M.mulVecLin ∘ Q.col := by
    funext j i
    simp [Matrix.mul_apply, mulVec, dotProduct, col_apply]
  rw [h]
  exact hQ.map' M.mulVecLin (LinearMap.ker_eq_bot.mpr hinj)

end Matrix

namespace NumberField.Twist

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]
  (A : Twist K ι) {m : ℕ} (P : Matrix ι (Fin m) K) (hP : LinearIndependent K P.col)

/-! ### The finite components -/

/-- The rows of a fixed nonzero maximal minor of `P`. -/
noncomputable def baseRows : Fin m → ι := (exists_det_submatrix_ne_zero hP).choose

omit [NumberField K] in
theorem det_baseRows_ne_zero : (P.submatrix (baseRows P hP) id).det ≠ 0 :=
  (exists_det_submatrix_ne_zero hP).choose_spec

/-- The rows of a maximal minor of `A_v P` at the finite place `v`. -/
noncomputable def maxRows (v : FinitePlace K) : Fin m → ι :=
  haveI : Nonempty (Fin m → ι) := ⟨baseRows P hP⟩
  (Finite.exists_max fun s : Fin m → ι ↦ v ((A.fin v * P).submatrix s id).det).choose

theorem le_maxRows (v : FinitePlace K) (s : Fin m → ι) :
    v ((A.fin v * P).submatrix s id).det ≤
      v ((A.fin v * P).submatrix (A.maxRows P hP v) id).det :=
  haveI : Nonempty (Fin m → ι) := ⟨baseRows P hP⟩
  (Finite.exists_max fun s : Fin m → ι ↦ v ((A.fin v * P).submatrix s id).det).choose_spec s

theorem det_maxRows_ne_zero (v : FinitePlace K) :
    ((A.fin v * P).submatrix (A.maxRows P hP v) id).det ≠ 0 := by
  obtain ⟨s, hs⟩ :=
    exists_det_submatrix_ne_zero (linearIndependent_col_mul (A.fin_det_ne_zero v) hP)
  refine (FinitePlace.pos_iff (w := v)).mp ?_
  exact (FinitePlace.pos_iff.mpr hs).trans_le (A.le_maxRows P hP v s)

/-- The finite places where the pullback is not trivially the identity: where `A` is not, where
`P` is not integral, or where the fixed maximal minor of `P` is not a unit. -/
def badPlaces : Set (FinitePlace K) :=
  {v | A.fin v ≠ 1} ∪ {v | ∃ i j, 1 < v (P i j)} ∪
    {v | v (P.submatrix (baseRows P hP) id).det ≠ 1}

private theorem finite_setOf_one_lt (x : K) : {v : FinitePlace K | 1 < v x}.Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · convert Set.finite_empty using 1
    ext v
    simp
  · exact (FinitePlace.hasFiniteMulSupport hx).subset fun v hv ↦
      (show 1 < v x from hv).ne'

theorem finite_badPlaces : (A.badPlaces P hP).Finite :=
  (A.finite_setOf_fin_ne_one.union (Set.Finite.subset (Set.finite_iUnion fun i ↦
    Set.finite_iUnion fun j ↦ finite_setOf_one_lt (P i j)) fun v hv ↦ by
      obtain ⟨i, j, h⟩ := hv
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, h⟩⟩)).union
    ((FinitePlace.hasFiniteMulSupport (det_baseRows_ne_zero P hP)).subset fun _ hv ↦ hv)

/-! ### The pullback -/

/-- **The pullback of a twist along an injective map** (RT96 Prop. 4.2): at a complex embedding
the positive square root of the Gram matrix of `A_φ P`; at a finite place a maximal minor of
`A_v P`, or the identity where nothing needs correcting. -/
noncomputable def pullback : Twist K (Fin m) where
  arch φ := gramSqrt (A.arch φ * P.map φ)
  arch_det_ne_zero φ := by
    refine det_gramSqrt_ne_zero fun z hz ↦ ?_
    have hφ : LinearIndependent ℂ (P.map φ).col := by
      rw [← not_not (a := LinearIndependent ℂ _), ← plucker_eq_zero_iff]
      intro h0
      rw [show (P.map φ).col = fun j ↦ φ ∘ P.col j from rfl, plucker_comp_ringHom] at h0
      exact plucker_ne_zero hP (funext fun t ↦ φ.injective (by simpa using congrFun h0 t))
    rw [← mulVec_mulVec] at hz
    exact eq_zero_of_mulVec_eq_zero_of_linearIndependent hφ
      (eq_zero_of_mulVec_eq_zero (A.arch_det_ne_zero φ) hz)
  arch_conjugate φ := by
    have h : A.arch (ComplexEmbedding.conjugate φ) * P.map (ComplexEmbedding.conjugate φ) =
        (A.arch φ * P.map φ).map (starRingEnd ℂ) := by
      rw [Matrix.map_mul, A.arch_conjugate, Matrix.map_map]
      rfl
    rw [h, gramSqrt_map_conj]
  fin v := by
    classical
    exact if v ∈ A.badPlaces P hP then (A.fin v * P).submatrix (A.maxRows P hP v) id else 1
  fin_det_ne_zero v := by
    classical
    split_ifs
    · exact A.det_maxRows_ne_zero P hP v
    · simp
  finite_setOf_fin_ne_one := (A.finite_badPlaces P hP).subset fun v hv ↦ by
    classical
    by_contra h
    simp [h] at hv

@[simp] theorem pullback_arch (φ : K →+* ℂ) :
    (A.pullback P hP).arch φ = gramSqrt (A.arch φ * P.map φ) := rfl

theorem pullback_fin_of_mem {v : FinitePlace K} (hv : v ∈ A.badPlaces P hP) :
    (A.pullback P hP).fin v = (A.fin v * P).submatrix (A.maxRows P hP v) id := by
  simp [pullback, hv]

theorem pullback_fin_of_notMem {v : FinitePlace K} (hv : v ∉ A.badPlaces P hP) :
    (A.pullback P hP).fin v = 1 := by
  simp [pullback, hv]

private theorem fin_eq_one_of_good_pullback {v : FinitePlace K} (hv : v ∉ A.badPlaces P hP) :
    A.fin v = 1 := by
  by_contra h
  exact hv (Or.inl (Or.inl h))

private theorem integral_of_notMem {v : FinitePlace K} (hv : v ∉ A.badPlaces P hP) (i : ι)
    (j : Fin m) : v (P i j) ≤ 1 := by
  by_contra h
  exact hv (Or.inl (Or.inr ⟨i, j, lt_of_not_ge h⟩))

private theorem det_baseRows_of_notMem {v : FinitePlace K} (hv : v ∉ A.badPlaces P hP) :
    v (P.submatrix (baseRows P hP) id).det = 1 := by
  by_contra h
  exact hv (Or.inr h)

/-- Away from the bad places every maximal minor of `P` is integral, so the fixed one, a unit, is
maximal. -/
private theorem le_det_baseRows_of_notMem {v : FinitePlace K} (hv : v ∉ A.badPlaces P hP)
    (s : Fin m → ι) : v (P.submatrix s id).det ≤ v (P.submatrix (baseRows P hP) id).det := by
  rw [A.det_baseRows_of_notMem P hP hv]
  exact apply_det_le_one (v := v.1) (fun a b ↦ FinitePlace.add_le v a b) _
    fun a b ↦ A.integral_of_notMem P hP hv _ _

/-! ### The local identities -/

variable {E : Type*} [Field E] [NumberField E] [Algebra K E]

omit [NumberField E] in
/-- At a complex embedding the pullback is a reparametrization with the same Gram matrix. -/
theorem archFactor_pullback (φ : E →+* ℂ) (y : Fin m → E) :
    (A.pullback P hP).archFactor φ y = A.archFactor φ (P.map (algebraMap K E) *ᵥ y) := by
  have h : φ ∘ (P.map (algebraMap K E) *ᵥ y) = P.map (φ.comp (algebraMap K E)) *ᵥ (φ ∘ y) := by
    funext i
    rw [Function.comp_apply, RingHom.map_mulVec, Matrix.map_map]
    rfl
  rw [archFactor, archFactor, h, mulVec_mulVec, pullback_arch]
  exact norm_toLp_gramSqrt_mulVec _ _

/-- At a finite place the pullback is a maximal minor, which gives the same max norm. -/
theorem finFactor_pullback (w : FinitePlace E) (y : Fin m → E) :
    (A.pullback P hP).finFactor w y = A.finFactor w (P.map (algebraMap K E) *ᵥ y) := by
  set u := w.under K
  have hw : IsNonarchimedean w.1 := fun a b ↦ FinitePlace.add_le w a b
  have hpow (x : K) : w (algebraMap K E x) = u x ^ w.localDegree K :=
    FinitePlace.apply_algebraMap w u x
  have hdet (X : Matrix (Fin m) (Fin m) K) :
      w (X.map (algebraMap K E)).det = u X.det ^ w.localDegree K := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hpow]
  rw [finFactor, finFactor, mulVec_mulVec, ← Matrix.map_mul]
  by_cases hv : u ∈ A.badPlaces P hP
  · set M := (A.fin u * P).map (algebraMap K E)
    set s := A.maxRows P hP u
    have hs : (M.submatrix s id).det ≠ 0 := by
      rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (map_ne_zero_iff _ (algebraMap K E).injective).mpr (A.det_maxRows_ne_zero P hP u)
    have hmax (s' : Fin m → ι) : w (M.submatrix s' id).det ≤ w (M.submatrix s id).det := by
      rw [submatrix_map, submatrix_map, hdet, hdet]
      exact pow_le_pow_left₀ (apply_nonneg _ _) (A.le_maxRows P hP u s') _
    rw [A.pullback_fin_of_mem P hP hv, ← submatrix_map]
    exact (iSup_mulVec_eq_of_isMaxMinor hw M s hs hmax y).symm
  · rw [A.pullback_fin_of_notMem P hP hv, A.fin_eq_one_of_good_pullback P hP hv, Matrix.one_mul,
      Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
    set M := P.map (algebraMap K E)
    set s := baseRows P hP
    have hs : (M.submatrix s id).det ≠ 0 := by
      rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (map_ne_zero_iff _ (algebraMap K E).injective).mpr (det_baseRows_ne_zero P hP)
    have hmax (s' : Fin m → ι) : w (M.submatrix s' id).det ≤ w (M.submatrix s id).det := by
      rw [submatrix_map, submatrix_map, hdet, hdet]
      exact pow_le_pow_left₀ (apply_nonneg _ _) (A.le_det_baseRows_of_notMem P hP hv s') _
    have hint (a b : Fin m) : w (M.submatrix s id a b) ≤ 1 := by
      rw [show M.submatrix s id a b = algebraMap K E (P (s a) b) from rfl, hpow]
      exact pow_le_one₀ (apply_nonneg _ _) (A.integral_of_notMem P hP hv _ _)
    have hunit : w (M.submatrix s id).det = 1 := by
      rw [submatrix_map, hdet, A.det_baseRows_of_notMem P hP hv, one_pow]
    exact ((iSup_mulVec_eq_of_det hw _ hint hunit y).symm.trans
      (iSup_mulVec_eq_of_isMaxMinor hw M s hs hmax y).symm)

/-- **Pulling back the twisted height** (RT96 (4.1)) relative to a number field. -/
theorem mulHeight_pullback (y : Fin m → E) :
    (A.pullback P hP).mulHeight y = A.mulHeight (P.map (algebraMap K E) *ᵥ y) := by
  simp only [mulHeight, archFactor_pullback, finFactor_pullback]

/-! ### The determinant identity -/

omit [NumberField K] [LinearOrder ι] in
private theorem map_algebraMap_self {κ : Type*} (X : Matrix κ κ K) :
    X.map (algebraMap K K) = X := by
  ext
  simp

omit [NumberField K] [Fintype ι] [LinearOrder ι] in
private theorem comp_algebraMap_self (φ : K →+* ℂ) : φ.comp (algebraMap K K) = φ := by
  rw [Algebra.algebraMap_self, RingHom.comp_id]

/-- At a complex embedding the norm of the Plücker coordinates of `A_φ P` is `|det B_φ|`: both
squares are the Gram determinant, by Cauchy–Binet. -/
theorem archFactor_exteriorPower_pullback (φ : K →+* ℂ) :
    (A.exteriorPower m).archFactor φ (plucker m P.col) = ‖((A.pullback P hP).arch φ).det‖ := by
  set M := A.arch φ * P.map φ
  have hcol : (fun j ↦ A.arch φ *ᵥ (φ ∘ P.col j)) = M.col := by
    funext j i
    simp [M, Matrix.mul_apply, mulVec, dotProduct, col_apply]
  have hp : (A.exteriorPower m).archFactor φ (plucker m P.col) =
      ‖(WithLp.toLp 2 (plucker m M.col) : EuclideanSpace ℂ _)‖ := by
    rw [archFactor, comp_algebraMap_self, exteriorPower_arch, ← plucker_comp_ringHom,
      compound_mulVec_plucker, hcol]
  have hcb : (Mᴴ * M).det = ∑ t, star (plucker m M.col t) * plucker m M.col t := by
    rw [det_mul_eq_sum_plucker]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [show Mᴴ.row = fun j ↦ starRingEnd ℂ ∘ M.col j from rfl, plucker_comp_ringHom]
    rfl
  have hsum : ∑ t, star (plucker m M.col t) * plucker m M.col t =
      ((∑ t, ‖plucker m M.col t‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact sum_congr rfl fun t _ ↦ by rw [Complex.star_def, Complex.conj_mul']
  have hB : ‖(gramSqrt M).det‖ ^ 2 = ‖(Mᴴ * M).det‖ := by
    rw [← gramSqrt_conjTranspose_mul_self, det_mul, det_conjTranspose, norm_mul, norm_star, sq]
  rw [hp, pullback_arch]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [hB, hcb, hsum, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    EuclideanSpace.norm_sq_eq]

/-- At a finite place the largest Plücker coordinate of `A_v P` is `|det B_v|_v`. -/
theorem finFactor_exteriorPower_pullback (v : FinitePlace K) :
    (A.exteriorPower m).finFactor v (plucker m P.col) = v ((A.pullback P hP).fin v).det := by
  have hcol : (fun j ↦ A.fin v *ᵥ P.col j) = (A.fin v * P).col := by
    funext j i
    simp [Matrix.mul_apply, mulVec, dotProduct, col_apply]
  rw [finFactor, FinitePlace.under_self, exteriorPower_fin, map_algebraMap_self,
    compound_mulVec_plucker, hcol]
  by_cases hv : v ∈ A.badPlaces P hP
  · rw [A.pullback_fin_of_mem P hP hv]
    exact iSup_plucker_col_eq (v := v.1) _ _ (A.le_maxRows P hP v)
  · rw [A.pullback_fin_of_notMem P hP hv, A.fin_eq_one_of_good_pullback P hP hv, Matrix.one_mul,
      det_one, map_one, ← A.det_baseRows_of_notMem P hP hv]
    exact iSup_plucker_col_eq (v := v.1) _ _ (A.le_det_baseRows_of_notMem P hP hv)

theorem mulHeight_exteriorPower_pullback :
    (A.exteriorPower m).mulHeight (plucker m P.col) =
      (∏ φ : K →+* ℂ, ‖((A.pullback P hP).arch φ).det‖) *
        ∏ᶠ v : FinitePlace K, v ((A.pullback P hP).fin v).det := by
  rw [mulHeight]
  congr 1
  · exact prod_congr rfl fun φ _ ↦ A.archFactor_exteriorPower_pullback P hP φ
  · exact finprod_congr fun v ↦ A.finFactor_exteriorPower_pullback P hP v

/-! ### The absolute statements -/

section Absolute

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- **Pulling back the absolute twisted height** (RT96 Prop. 4.2, (4.1)):
`H_B(x) = H_A(P x)` for every `x ∈ Ωᵐ`. -/
theorem absMulHeight_pullback (x : Fin m → Ω) :
    (A.pullback P hP).absMulHeight x = A.absMulHeight (P.map (algebraMap K Ω) *ᵥ x) := by
  have := numberField_adjoin_range (K := K) x
  set F := adjoin K (Set.range x)
  set y : Fin m → F := fun i ↦ ⟨x i, subset_adjoin K _ ⟨i, rfl⟩⟩
  have hmap : (P.map (algebraMap K F)).map (F.val : F →+* Ω) = P.map (algebraMap K Ω) := by
    ext
    rfl
  have hy : (F.val : F →+* Ω) ∘ y = x := rfl
  have hPy : P.map (algebraMap K Ω) *ᵥ x = F.val ∘ (P.map (algebraMap K F) *ᵥ y) := by
    funext i
    have h := RingHom.map_mulVec (F.val : F →+* Ω) (P.map (algebraMap K F)) y i
    rw [hmap, hy] at h
    exact h.symm
  rw [hPy, absMulHeight_algHom, ← mulHeight_pullback]
  exact (A.pullback P hP).absMulHeight_algHom F.val y

/-- **The determinant of the pullback** (RT96 Cor. 4.3): `|det B|_𝔸` is the twisted height of
the image of `P`. -/
theorem absDet_pullback :
    (A.pullback P hP).absDet =
      A.absSubspaceHeight (Submodule.span Ω (Set.range fun j ↦ algebraMap K Ω ∘ P.col j)) := by
  have hli : LinearIndependent Ω (fun j ↦ algebraMap K Ω ∘ P.col j) := by
    rw [← not_not (a := LinearIndependent Ω _), ← plucker_eq_zero_iff, plucker_comp_ringHom]
    intro h0
    exact plucker_ne_zero hP
      (funext fun t ↦ (algebraMap K Ω).injective (by simpa using congrFun h0 t))
  rw [absSubspaceHeight_span_range _ hli, plucker_comp_ringHom, absMulHeight_algebraMap,
    mulHeight_exteriorPower_pullback]
  rfl

end Absolute

end NumberField.Twist

end
end IntervalSource10

-- Upstream file QuantitativeSubspace/TwistedFirstMinimum.lean
section IntervalSource11
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






-- Used only inside proofs.


/-!
# The first absolute minimum of a twist

D. Roy and J. L. Thunder, *An absolute Siegel's lemma*, J. reine angew. Math. **476** (1996),
1–26, Prop. 6.2: for a twist `A` of `Kⁿ`, `n ≥ 2`, over a number field `K`, with the absolute
minima taken over an algebraically closed field,

```text
(i)  μ₁(A*)^{n-1} ≤ 2^{(n-1)(n-2)/2} |det A|_𝔸⁻¹ μ₁(A),
(ii) μ₁(A)^n ≤ 2^{n(n-1)/2} |det A|_𝔸.
```

The proof is by induction on `n`. For (i), take a point `x` of height close to `μ₁(A)` and a
basis `P` of `(Ω x)^⊥` over the field `F` generated by `x`; the pullback `B` of `A*` along `P`
(`TwistedPullback.lean`) is a twist of `F^{n-1}` with `μ₁(A*) ≤ μ₁(B)` and
`|det B|_𝔸 = H_{A*}((Ω x)^⊥) = |det A|_𝔸⁻¹ H_A(x)` (twisted duality, `TwistedDuality.lean`), and
(ii) in dimension `n - 1` applies to `B`. Then (ii) in dimension `n ≥ 3` follows from (i) for
`A` and for `A*`. In dimension `2`, (ii) is RT Prop. 5.3 (`TwistedPlane.lean`).

The induction changes the base field, from `K` to `F`, which lives in the universe of `Ω`; so the
induction runs over number fields in that universe (`absMinimum_one_pow_le_aux`), and the
statement for an arbitrary `K` uses it in dimension `n - 1` only.

## Main results

* `NumberField.Twist.absDet_mul_dual_absMinimum_one_pow_le`: RT96 Prop. 6.2 (i),
  `|det A|_𝔸 μ₁(A*)^{n-1} ≤ √2^{(n-1)(n-2)} μ₁(A)`.
* `NumberField.Twist.absMinimum_one_pow_le`: RT96 Prop. 6.2 (ii),
  `μ₁(A)^n ≤ √2^{n(n-1)} |det A|_𝔸`, for every `n ≥ 1`; `absMinimum_one_le_rpow` is RT's form
  `μ₁(A) ≤ √2^{n-1} |det A|_𝔸^{1/n}`.
* `NumberField.Twist.exists_col_span_eq_dual`: the orthogonal complement of a nonzero point has a
  basis over the field generated by the point.

This is milestone Q2.2d of `QuantitativeSubspace/README.md`.
-/



open Finset Module Matrix IntermediateField

universe u v

namespace NumberField.Twist

variable {K : Type u} [Field K] [NumberField K] {Ω : Type v} [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω]

/-- In dimension `1` the first minimum is at most `|det A|_𝔸`, the height of `1`. -/
theorem absMinimum_one_le_absDet (A : Twist K (Fin 1)) : A.absMinimum Ω 1 ≤ A.absDet := by
  set x : Fin 1 → Ω := fun _ ↦ 1
  have hx : x ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hspan : Submodule.span Ω {x} = ⊤ := by
    refine eq_top_iff.mpr fun w _ ↦ Submodule.mem_span_singleton.mpr ⟨w 0, ?_⟩
    ext i
    simp [x, Subsingleton.elim i 0]
  calc A.absMinimum Ω 1 ≤ A.absMulHeight x := A.absMinimum_one_le hx
    _ = A.absDet := by
      rw [← A.absSubspaceHeight_span_singleton hx, hspan, absSubspaceHeight_top]

omit [NumberField K] [Algebra.IsAlgebraic K Ω] in
/-- The orthogonal complement of a nonzero point: a basis over the field of definition, as the
columns of a matrix. -/
theorem exists_col_span_eq_dual {F : IntermediateField K Ω} {m : ℕ} {y : Fin (m + 1) → F}
    (hy : y ≠ 0) : ∃ P : Matrix (Fin (m + 1)) (Fin m) F, LinearIndependent F P.col ∧
      Submodule.span Ω (Set.range fun j ↦ algebraMap F Ω ∘ P.col j) =
        (Submodule.span Ω {algebraMap F Ω ∘ y}).dualAnnihilator.comap
          (Module.piEquiv (Fin (m + 1)) Ω Ω).toLinearMap := by
  set f := Module.piEquiv (Fin (m + 1)) F F y
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  have hrange : LinearMap.range f = ⊤ := by
    refine eq_top_iff.mpr fun c _ ↦ ⟨Pi.single i (c / y i), ?_⟩
    simp [f, Module.piEquiv_apply_apply, Pi.single_apply, hi]
  have hker : finrank F (LinearMap.ker f) = m := by
    have h := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
    omega
  set b := Module.finBasisOfFinrankEq F (LinearMap.ker f) hker
  set P : Matrix (Fin (m + 1)) (Fin m) F := Matrix.of fun i j ↦ (b j : Fin (m + 1) → F) i
  have hP : LinearIndependent F P.col :=
    b.linearIndependent.map' (LinearMap.ker f).subtype (Submodule.ker_subtype _)
  have hli : LinearIndependent Ω fun j ↦ algebraMap F Ω ∘ P.col j :=
    linearIndependent_algebraMap_comp_iff.mpr hP
  refine ⟨P, hP, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_dualAnnihilator]
    intro w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hb : f (b j) = 0 := (b j).2
    simp only [f, Module.piEquiv_apply_apply, smul_eq_mul] at hb
    simp only [LinearEquiv.coe_coe, map_smul, Module.piEquiv_apply_apply, smul_eq_mul,
      Function.comp_apply, mul_eq_zero]
    right
    have h := congrArg (algebraMap F Ω) hb
    rw [map_sum, map_zero] at h
    simp only [map_mul, mul_comm] at h ⊢
    exact h
  · rw [finrank_span_eq_card hli, Fintype.card_fin, Submodule.comap_equiv_eq_map_symm,
      LinearEquiv.finrank_map_eq]
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq
      (Submodule.span Ω {algebraMap F Ω ∘ y})
    have hx : algebraMap F Ω ∘ y ≠ 0 := fun h0 ↦
      hi ((algebraMap F Ω).injective (by simpa using congrFun h0 i))
    rw [finrank_span_singleton hx, Module.finrank_fin_fun] at h
    exact (Nat.add_left_cancel (h.trans (add_comm m 1))).symm

/-- **RT96 Prop. 6.2 (i), from (ii) in dimension `m`.** If every twist of `L^m` over a number
field `L` in the universe of `Ω` satisfies `μ₁^m ≤ √2^{m(m-1)} |det|_𝔸`, then every twist `A` of
`K^{m+1}` satisfies `|det A|_𝔸 μ₁(A*)^m ≤ √2^{m(m-1)} μ₁(A)`. -/
theorem absDet_mul_dual_absMinimum_one_pow_le_of_forall {m : ℕ} (hm : 0 < m)
    (hB : ∀ (L : Type v) [Field L] [NumberField L] [Algebra L Ω] [Algebra.IsAlgebraic L Ω]
      (B : Twist L (Fin m)), B.absMinimum Ω 1 ^ m ≤ √2 ^ (m * (m - 1)) * B.absDet)
    (A : Twist K (Fin (m + 1))) :
    A.absDet * A.dual.absMinimum Ω 1 ^ m ≤ √2 ^ (m * (m - 1)) * A.absMinimum Ω 1 := by
  have hD := A.absDet_pos
  have hc : 0 ≤ √2 ^ (m * (m - 1)) := by positivity
  -- It suffices to bound by `H_A(x)` for every nonzero `x`.
  suffices h : ∀ x : Fin (m + 1) → Ω, x ≠ 0 →
      A.absDet * A.dual.absMinimum Ω 1 ^ m ≤ √2 ^ (m * (m - 1)) * A.absMulHeight x by
    by_contra! hlt
    have hc' : 0 < √2 ^ (m * (m - 1)) := by positivity
    obtain ⟨z, hz, hzμ⟩ := A.exists_linearIndependent_absMulHeight_lt (Ω := Ω) (i := 1)
      (by simp) (μ := A.absDet * A.dual.absMinimum Ω 1 ^ m / √2 ^ (m * (m - 1)))
      (by rwa [lt_div_iff₀' hc'])
    have h1 := h (z 0) (hz.ne_zero 0)
    have h2 := hzμ 0
    rw [lt_div_iff₀' hc'] at h2
    linarith
  intro x hx
  have := numberField_adjoin_range (K := K) x
  set F := adjoin K (Set.range x)
  have : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.tower_top (K := K) F
  set y : Fin (m + 1) → F := fun i ↦ ⟨x i, subset_adjoin K _ ⟨i, rfl⟩⟩
  have hxy : algebraMap F Ω ∘ y = x := rfl
  have hy : y ≠ 0 := fun h ↦ hx (by rw [← hxy, h]; ext; simp)
  obtain ⟨P, hP, hW⟩ := exists_col_span_eq_dual hy
  rw [hxy] at hW
  set B := (A.dual.baseChange F).pullback P hP
  have hdet : B.absDet = A.absDet⁻¹ * A.absMulHeight x := by
    rw [absDet_pullback (Ω := Ω), absSubspaceHeight_baseChange, hW, absSubspaceHeight_dual,
      A.absSubspaceHeight_span_singleton hx]
  have hli : LinearIndependent Ω fun j ↦ algebraMap F Ω ∘ P.col j :=
    linearIndependent_algebraMap_comp_iff.mpr hP
  have hmin : A.dual.absMinimum Ω 1 ≤ B.absMinimum Ω 1 := by
    refine le_csInf (B.absMinimumSet_nonempty (by simp; omega)) fun μ hμ ↦ ?_
    obtain ⟨z, hz, hμ⟩ := B.mem_absMinimumSet.mp hμ
    have hz0 : z 0 ≠ 0 := hz.ne_zero 0
    have hPz : P.map (algebraMap F Ω) *ᵥ z 0 = ∑ j, z 0 j • (algebraMap F Ω ∘ P.col j) := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have hPz0 : P.map (algebraMap F Ω) *ᵥ z 0 ≠ 0 := by
      rw [hPz]
      intro h0
      obtain ⟨j, hj⟩ : ∃ j, z 0 j ≠ 0 := by
        by_contra! h
        exact hz0 (funext h)
      exact hj (Fintype.linearIndependent_iff.mp hli _ h0 j)
    calc A.dual.absMinimum Ω 1 ≤ A.dual.absMulHeight (P.map (algebraMap F Ω) *ᵥ z 0) :=
          A.dual.absMinimum_one_le hPz0
      _ = B.absMulHeight (z 0) := by
          rw [absMulHeight_pullback, absMulHeight_baseChange]
      _ ≤ μ := hμ 0
  calc A.absDet * A.dual.absMinimum Ω 1 ^ m ≤ A.absDet * B.absMinimum Ω 1 ^ m := by
        have := A.dual.absMinimum_pos (Ω := Ω) one_pos (by simp)
        gcongr
    _ ≤ A.absDet * (√2 ^ (m * (m - 1)) * B.absDet) := by gcongr; exact hB F B
    _ = √2 ^ (m * (m - 1)) * A.absMulHeight x := by
        rw [hdet]
        field_simp

/-- The algebra of RT96 Prop. 6.2: (i) for `A` and for `A*` give (ii), in dimension `m + 1 ≥ 3`. -/
private theorem pow_le_of_dual {a b D : ℝ} {k : ℕ} (ha : 0 < a) (hD : 0 < D)
    (h1 : D * b ^ (k + 2) ≤ √2 ^ ((k + 2) * (k + 1)) * a)
    (h2 : D⁻¹ * a ^ (k + 2) ≤ √2 ^ ((k + 2) * (k + 1)) * b) :
    a ^ (k + 2 + 1) ≤ √2 ^ ((k + 2 + 1) * (k + 2)) * D := by
  set c := √2 ^ ((k + 2) * (k + 1))
  set s := √2 ^ ((k + 2 + 1) * (k + 2))
  have hc : 0 ≤ c := by positivity
  have hs : s ^ (k + 1) = c ^ (k + 2 + 1) := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  have h2' : a ^ (k + 2) ≤ D * (c * b) := (inv_mul_le_iff₀ hD).mp h2
  have key : a * (a ^ (k + 2 + 1)) ^ (k + 1) ≤ a * (s * D) ^ (k + 1) :=
    calc a * (a ^ (k + 2 + 1)) ^ (k + 1) = (a ^ (k + 2)) ^ (k + 2) := by ring
      _ ≤ (D * (c * b)) ^ (k + 2) := pow_le_pow_left₀ (by positivity) h2' _
      _ = c ^ (k + 2) * D ^ (k + 1) * (D * b ^ (k + 2)) := by ring
      _ ≤ c ^ (k + 2) * D ^ (k + 1) * (c * a) := by gcongr
      _ = a * (c ^ (k + 2 + 1) * D ^ (k + 1)) := by ring
      _ = a * (s * D) ^ (k + 1) := by rw [mul_pow, hs]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega)).mp
    (le_of_mul_le_mul_left key ha)

variable [IsAlgClosed Ω]

/-- **RT96 Prop. 6.2 (ii), from (ii) in dimension `m`**: `μ₁(A)^{m+1} ≤ √2^{(m+1)m} |det A|_𝔸`
for a twist `A` of `K^{m+1}`. For `m = 1` this is RT96 Prop. 5.3 (`TwistedPlane.lean`); for
`m ≥ 2` it combines (i) for `A` and for `A*`. -/
theorem absMinimum_one_pow_le_of_forall {m : ℕ} (hm : 0 < m)
    (hB : ∀ (L : Type v) [Field L] [NumberField L] [Algebra L Ω] [Algebra.IsAlgebraic L Ω]
      (B : Twist L (Fin m)), B.absMinimum Ω 1 ^ m ≤ √2 ^ (m * (m - 1)) * B.absDet)
    (A : Twist K (Fin (m + 1))) :
    A.absMinimum Ω 1 ^ (m + 1) ≤ √2 ^ ((m + 1) * m) * A.absDet := by
  have ha := A.absMinimum_pos (Ω := Ω) one_pos (by simp)
  obtain rfl | hm2 := eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hm.ne')
  · have h12 := A.absMinimum_one_mul_absMinimum_two_le_two_mul Ω
    have hle := A.absMinimum_le_absMinimum (Ω := Ω) one_pos one_le_two (by simp)
    have h2 : √2 ^ ((1 + 1) * 1) = 2 := by norm_num
    rw [h2, pow_two]
    nlinarith [mul_le_mul_of_nonneg_left hle ha.le]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have h1 := absDet_mul_dual_absMinimum_one_pow_le_of_forall hm hB A
  have h2 := absDet_mul_dual_absMinimum_one_pow_le_of_forall hm hB A.dual
  rw [dual_dual, absDet_dual] at h2
  have hk : k + 2 - 1 = k + 1 := rfl
  rw [hk] at h1 h2
  exact pow_le_of_dual ha A.absDet_pos h1 h2

/-- RT96 Prop. 6.2 (ii) over the number fields in the universe of `Ω`, by induction on `n`. -/
theorem absMinimum_one_pow_le_aux (n : ℕ) (hn : 0 < n) (L : Type v) [Field L] [NumberField L]
    [Algebra L Ω] [Algebra.IsAlgebraic L Ω] (B : Twist L (Fin n)) :
    B.absMinimum Ω 1 ^ n ≤ √2 ^ (n * (n - 1)) * B.absDet := by
  induction n, Nat.one_le_iff_ne_zero.mpr hn.ne' using Nat.le_induction generalizing L with
  | base => simpa using B.absMinimum_one_le_absDet
  | succ m hm ih =>
    simpa using absMinimum_one_pow_le_of_forall hm (fun L _ _ _ _ B ↦ ih hm L B) B

/-- **The first absolute minimum** (RT96 Prop. 6.2 (ii)): for a twist `A` of `Kⁿ`, `n ≥ 1`,
`μ₁(A)^n ≤ √2^{n(n-1)} |det A|_𝔸`, the minimum taken over an algebraically closed field. -/
theorem absMinimum_one_pow_le {n : ℕ} (hn : 0 < n) (A : Twist K (Fin n)) :
    A.absMinimum Ω 1 ^ n ≤ √2 ^ (n * (n - 1)) * A.absDet := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · simpa using A.absMinimum_one_le_absDet
  simpa using absMinimum_one_pow_le_of_forall hm (absMinimum_one_pow_le_aux m hm) A

/-- **The first absolute minimum** (RT96 Prop. 6.2 (ii)), in RT's form:
`μ₁(A) ≤ √2^{n-1} |det A|_𝔸^{1/n}`. -/
theorem absMinimum_one_le_rpow {n : ℕ} (hn : 0 < n) (A : Twist K (Fin n)) :
    A.absMinimum Ω 1 ≤ √2 ^ (n - 1) * A.absDet ^ ((n : ℝ)⁻¹) := by
  have hD := A.absDet_pos
  refine (pow_le_pow_iff_left₀ (A.absMinimum_pos (Ω := Ω) one_pos (by simp; omega)).le
    (by positivity) hn.ne').mp ?_
  rw [mul_pow, ← pow_mul, mul_comm (n - 1), Real.rpow_inv_natCast_pow hD.le hn.ne']
  exact A.absMinimum_one_pow_le (Ω := Ω) hn

/-- **The first minimum of the dual twist** (RT96 Prop. 6.2 (i)): for a twist `A` of `K^{m+1}`,
`m ≥ 1`, `|det A|_𝔸 μ₁(A*)^m ≤ √2^{m(m-1)} μ₁(A)`. -/
theorem absDet_mul_dual_absMinimum_one_pow_le {m : ℕ} (hm : 0 < m) (A : Twist K (Fin (m + 1))) :
    A.absDet * A.dual.absMinimum Ω 1 ^ m ≤ √2 ^ (m * (m - 1)) * A.absMinimum Ω 1 :=
  absDet_mul_dual_absMinimum_one_pow_le_of_forall hm (absMinimum_one_pow_le_aux m hm) A

end NumberField.Twist

end
end IntervalSource11

-- Upstream file QuantitativeSubspace/TwistedSuccessiveMinima.lean
section IntervalSource12
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.



/-!
# The absolute Minkowski theorem

D. Roy and J. L. Thunder, *An absolute Siegel's lemma*, J. reine angew. Math. **476** (1996),
1–26, Theorem 6.3: for a twist `A` of `Kⁿ` over a number field `K`, with the absolute minima taken
over an algebraically closed field,

```text
|det A|_𝔸 ≤ μ₁(A) ⋯ μₙ(A) ≤ 2^{n(n-1)/2} |det A|_𝔸.
```

The lower bound is Lemma 4.7 (`absSubspaceHeight_span_range_le_prod`) applied to a basis of
points of almost minimal height. The upper bound is RT's Lemma 3.3 argument with the auxiliary
place `u₀` **complex** (`QuantitativeSubspace/README.md`, Q2.2e):

1. Choose `ε > 0` below every jump of the minima (`exists_absMinimum_gap`) and a basis `x₁, …, xₙ`
   with `H_A(x_i) < μ_i + ε` (`exists_linearIndependent_absMulHeight_lt_absMinimum_add`). Then
   every point outside `span(x₁, …, x_{i-1})` has height at least `μ_i`
   (`absMinimum_le_absMulHeight_of_notMem_span`).
2. Let `E` be the field generated by the `x_i` and `√-1`, `φ₀` a complex embedding of `E` (never
   real, because of `√-1`), `X` the matrix of the `x_i` and `G = A_{φ₀} φ₀(X)`. Gram–Schmidt gives
   an upper triangular `R` with `Rᴴ R = Gᴴ G` (`Matrix.exists_isUpperTriangular_gram_eq`).
3. The twist `B` is `A` except at `φ₀`, where it is `M = diag(a) R φ₀(X)⁻¹` with
   `a_i = μ_i^{-[E:ℚ]/2}`, and at the conjugate of `φ₀`, where it is `conj M` (`Twist.modify`).
   A point with last nonzero coordinate `i` in the basis `x` has `‖M ψ(x)‖ ≥ a_i ‖A_{φ₀} ψ(x)‖`
   at every embedding `ψ` above `φ₀`, so `H_B(x) ≥ a_i^{2/[E:ℚ]} H_A(x) = μ_i⁻¹ H_A(x) ≥ 1`:
   `μ₁(B) ≥ 1`. And `|det B|_𝔸 = |det A|_𝔸 / ∏ μ_i` (`absDet_modify`).
4. RT96 Prop. 6.2 (`TwistedFirstMinimum.lean`) for `B` gives `1 ≤ μ₁(B)ⁿ ≤ √2^{n(n-1)} |det B|_𝔸`.

The weights `a_i` are real numbers, exactly `μ_i^{-[E:ℚ]/2}`: there are no `N`-th roots and no
approximation, and `ε` disappears from the bound. RT's own route, through a finite place, is
`TwistedSuccessiveMinimaFinite.lean`.

## Main definitions

* `NumberField.Twist.modify A hφ₀ M hM`: the twist `A` with its components at a non-real embedding
  `φ₀` and its conjugate replaced by `M` and `conj M`.

## Main results

* `Matrix.exists_isUpperTriangular_gram_eq`: an upper triangular `R` with `Rᴴ R = Gᴴ G`.
* `NumberField.Twist.le_absMulHeight_modify`, `NumberField.Twist.absDet_modify`.
* `NumberField.Twist.absDet_le_prod_absMinimum`: the lower bound `|det A|_𝔸 ≤ ∏ μ_i`.
* `NumberField.Twist.prod_absMinimum_le`: the upper bound `∏ μ_i ≤ √2^{n(n-1)} |det A|_𝔸`.

This is milestone Q2.2e of `QuantitativeSubspace/README.md` (the complex auxiliary place).
-/



open Finset Module Matrix IntermediateField NumberField.ComplexEmbedding

namespace Matrix

variable {n : Type*} [Fintype n] [LinearOrder n] [WellFoundedLT n] [LocallyFiniteOrderBot n]

/-- **The QR decomposition, `R` half**: every complex square matrix `G` has the Gram matrix of an
upper triangular matrix, `Rᴴ R = Gᴴ G` (`R` is the matrix of the columns of `G` in the
Gram–Schmidt basis built from them). -/
theorem exists_isUpperTriangular_gram_eq (G : Matrix n n ℂ) :
    ∃ R : Matrix n n ℂ, R.IsUpperTriangular ∧ Rᴴ * R = Gᴴ * G := by
  set g : n → EuclideanSpace ℂ n := fun l ↦ WithLp.toLp 2 fun i ↦ G i l
  set b := InnerProductSpace.gramSchmidtOrthonormalBasis (𝕜 := ℂ) (by simp) g
  refine ⟨Matrix.of fun k l ↦ inner ℂ (b k) (g l), fun k l hlk ↦ ?_, ?_⟩
  · exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular _ g hlk
  · ext l m
    have h := b.sum_inner_mul_inner (g l) (g m)
    simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, RCLike.star_def, inner_conj_symm]
    rw [h, EuclideanSpace.inner_eq_star_dotProduct]
    simp [g, dotProduct, mul_comm]

end Matrix

namespace NumberField.Twist

section Modify

variable {E : Type*} [Field E] [NumberField E] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (A : Twist E ι) {φ₀ : E →+* ℂ} (hφ₀ : conjugate φ₀ ≠ φ₀) (M : Matrix ι ι ℂ) (hM : M.det ≠ 0)

open scoped Classical in
/-- **Modifying a twist at a complex place**: the components at the non-real embedding `φ₀` and
at its conjugate become `M` and `conj M`; everything else is `A`. -/
noncomputable def modify : Twist E ι where
  arch φ := if φ = φ₀ then M else if φ = conjugate φ₀ then M.map (starRingEnd ℂ) else A.arch φ
  arch_det_ne_zero φ := by
    split_ifs
    · exact hM
    · rw [show M.map (starRingEnd ℂ) = (starRingEnd ℂ).mapMatrix M from rfl, ← RingHom.map_det]
      exact (map_ne_zero _).mpr hM
    · exact A.arch_det_ne_zero φ
  arch_conjugate φ := by
    have hinv := involutive_conjugate (K := E)
    by_cases h0 : φ = φ₀
    · subst h0
      simp [hφ₀]
    by_cases h1 : φ = conjugate φ₀
    · subst h1
      rw [hinv φ₀]
      simp only [hφ₀, ite_true, ite_false]
      ext
      simp
    have h0' : conjugate φ ≠ φ₀ := fun h ↦ h1 (by rw [← h, hinv])
    have h1' : conjugate φ ≠ conjugate φ₀ := fun h ↦ h0 (hinv.injective h)
    simp only [h0, h1, h0', h1', ite_false, A.arch_conjugate]
  fin := A.fin
  fin_det_ne_zero := A.fin_det_ne_zero
  finite_setOf_fin_ne_one := A.finite_setOf_fin_ne_one

open scoped Classical in
theorem modify_arch (φ : E →+* ℂ) : (A.modify hφ₀ M hM).arch φ =
    if φ = φ₀ then M else if φ = conjugate φ₀ then M.map (starRingEnd ℂ) else A.arch φ :=
  rfl

@[simp] theorem modify_fin : (A.modify hφ₀ M hM).fin = A.fin := rfl

include hφ₀ in
/-- A product over the complex embeddings of a factor that is `c` at `φ₀` and at its conjugate and
`1` elsewhere is `c²`. -/
theorem prod_eq_sq_of_conjugate {w : (E →+* ℂ) → ℝ} {c : ℝ} (h0 : w φ₀ = c)
    (h1 : w (conjugate φ₀) = c) (h : ∀ φ, φ ≠ φ₀ → φ ≠ conjugate φ₀ → w φ = 1) :
    ∏ φ, w φ = c ^ 2 := by
  classical
  rw [← Finset.prod_subset (subset_univ {φ₀, conjugate φ₀}) fun φ _ hφ ↦ h φ
    (fun h' ↦ hφ (by simp [h'])) (fun h' ↦ hφ (by simp [h'])), prod_pair hφ₀.symm, h0, h1, sq]

omit [DecidableEq ι] in
/-- The complex conjugate of `N v` has the same ℓ² norm. -/
theorem norm_toLp_map_conj_mulVec (N : Matrix ι ι ℂ) (v : ι → ℂ) :
    ‖(WithLp.toLp 2 (N.map (starRingEnd ℂ) *ᵥ (starRingEnd ℂ ∘ v)) : EuclideanSpace ℂ ι)‖ =
      ‖(WithLp.toLp 2 (N *ᵥ v) : EuclideanSpace ℂ ι)‖ := by
  have h : N.map (starRingEnd ℂ) *ᵥ (starRingEnd ℂ ∘ v) = starRingEnd ℂ ∘ (N *ᵥ v) :=
    funext fun i ↦ (RingHom.map_mulVec _ _ _ i).symm
  rw [h, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp

theorem norm_det_map_conj (N : Matrix ι ι ℂ) : ‖(N.map (starRingEnd ℂ)).det‖ = ‖N.det‖ := by
  rw [show N.map (starRingEnd ℂ) = (starRingEnd ℂ).mapMatrix N from rfl, ← RingHom.map_det,
    Complex.norm_conj]

end Modify

section ModifyDet

variable {E : Type*} [Field E] [NumberField E] {ι : Type*} [Fintype ι] [LinearOrder ι]
  (A : Twist E ι) {φ₀ : E →+* ℂ} (hφ₀ : conjugate φ₀ ≠ φ₀) (M : Matrix ι ι ℂ) (hM : M.det ≠ 0)

/-- **The determinant of the modified twist**:
`|det B|_𝔸 = (‖det M‖ / ‖det A_{φ₀}‖)^{2/[E:ℚ]} |det A|_𝔸`. -/
theorem absDet_modify : (A.modify hφ₀ M hM).absDet =
    (‖M.det‖ / ‖(A.arch φ₀).det‖) ^ ((2 : ℝ) / finrank ℚ E) * A.absDet := by
  classical
  set r := ‖M.det‖ / ‖(A.arch φ₀).det‖
  have hA0 : ‖(A.arch φ₀).det‖ ≠ 0 := norm_ne_zero_iff.mpr (A.arch_det_ne_zero φ₀)
  have hr : 0 ≤ r := by positivity
  set w : (E →+* ℂ) → ℝ := fun φ ↦ if φ = φ₀ ∨ φ = conjugate φ₀ then r else 1
  have hloc : ∀ φ, ‖((A.modify hφ₀ M hM).arch φ).det‖ = w φ * ‖(A.arch φ).det‖ := by
    intro φ
    rw [modify_arch]
    by_cases h0 : φ = φ₀
    · simp only [h0, ite_true, true_or, w, r, div_mul_cancel₀ _ hA0]
    by_cases h1 : φ = conjugate φ₀
    · simp only [h1, hφ₀, ite_true, ite_false, or_true, w, r, A.arch_conjugate, norm_det_map_conj,
        div_mul_cancel₀ _ hA0]
    · simp [h0, h1, w]
  have hw : ∏ φ, w φ = r ^ 2 := prod_eq_sq_of_conjugate hφ₀ (by simp [w]) (by simp [w])
    fun φ h0 h1 ↦ by simp [w, h0, h1]
  rw [absDet, absDet, modify_fin]
  simp_rw [hloc]
  rw [prod_mul_distrib, hw, mul_assoc, Real.mul_rpow (by positivity) (mul_nonneg
    (prod_nonneg fun _ _ ↦ norm_nonneg _) (finprod_nonneg fun _ ↦ apply_nonneg _ _)),
    ← Real.rpow_natCast r 2, ← Real.rpow_mul hr, div_eq_mul_inv]
  norm_num

end ModifyDet

/-- Every complex embedding of a field extends to an algebraic extension of it. -/
theorem _root_.RingHom.exists_comp_algebraMap_eq {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    [Algebra.IsAlgebraic F Ω] (ψ : F →+* ℂ) : ∃ ψ' : Ω →+* ℂ, ψ'.comp (algebraMap F Ω) = ψ := by
  let := ψ.toAlgebra
  exact ⟨(IsAlgClosed.lift : Ω →ₐ[F] ℂ).toRingHom, (IsAlgClosed.lift : Ω →ₐ[F] ℂ).comp_algebraMap⟩

section ModifyHeight

variable {E : Type*} [Field E] [NumberField E] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (A : Twist E ι) {φ₀ : E →+* ℂ} (hφ₀ : conjugate φ₀ ≠ φ₀) (M : Matrix ι ι ℂ) (hM : M.det ≠ 0)
  {Ω : Type*} [Field Ω] [Algebra E Ω] [Algebra.IsAlgebraic E Ω]

/-- **The height for the modified twist**: if `‖M ψ(x)‖ ≥ c ‖A_{φ₀} ψ(x)‖` at every embedding
`ψ` of `Ω` above `φ₀`, then `H_B(x) ≥ c^{2/[E:ℚ]} H_A(x)`. -/
theorem le_absMulHeight_modify {c : ℝ} (hc : 0 ≤ c) (x : ι → Ω)
    (h : ∀ ψ : Ω →+* ℂ, ψ.comp (algebraMap E Ω) = φ₀ →
      c * ‖(WithLp.toLp 2 (A.arch φ₀ *ᵥ (ψ ∘ x)) : EuclideanSpace ℂ ι)‖ ≤
        ‖(WithLp.toLp 2 (M *ᵥ (ψ ∘ x)) : EuclideanSpace ℂ ι)‖) :
    c ^ ((2 : ℝ) / finrank ℚ E) * A.absMulHeight x ≤ (A.modify hφ₀ M hM).absMulHeight x := by
  classical
  have := numberField_adjoin_range (K := E) x
  set F := adjoin E (Set.range x)
  have : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.tower_top (K := E) F
  set y : ι → F := fun i ↦ ⟨x i, subset_adjoin E _ ⟨i, rfl⟩⟩
  have hinv := involutive_conjugate (K := E)
  -- At an embedding `ψ` of `F` above `φ₀` the hypothesis applies to an extension of `ψ`.
  have hext : ∀ ψ : F →+* ℂ, ψ.comp (algebraMap E F) = φ₀ →
      c * ‖(WithLp.toLp 2 (A.arch φ₀ *ᵥ (ψ ∘ y)) : EuclideanSpace ℂ ι)‖ ≤
        ‖(WithLp.toLp 2 (M *ᵥ (ψ ∘ y)) : EuclideanSpace ℂ ι)‖ := by
    intro ψ hψ
    obtain ⟨ψ', hψ'⟩ := ψ.exists_comp_algebraMap_eq (Ω := Ω)
    have hx : ψ' ∘ x = ψ ∘ y := by rw [← hψ']; rfl
    have hE : ψ'.comp (algebraMap E Ω) = φ₀ := by
      rw [IsScalarTower.algebraMap_eq E F Ω, ← RingHom.comp_assoc, hψ', hψ]
    simpa only [hx] using h ψ' hE
  set w : (E →+* ℂ) → ℝ := fun φ ↦ if φ = φ₀ ∨ φ = conjugate φ₀ then c else 1
  have hloc : ∀ ψ : F →+* ℂ, w (ψ.comp (algebraMap E F)) * A.archFactor ψ y ≤
      (A.modify hφ₀ M hM).archFactor ψ y := by
    intro ψ
    rw [archFactor, archFactor, modify_arch]
    by_cases h0 : ψ.comp (algebraMap E F) = φ₀
    · simp only [h0, ite_true, true_or, w]
      exact hext ψ h0
    by_cases h1 : ψ.comp (algebraMap E F) = conjugate φ₀
    · simp only [h1, hφ₀, ite_true, ite_false, or_true, w, A.arch_conjugate]
      have hc' : (conjugate ψ).comp (algebraMap E F) = φ₀ := by
        rw [conjugate_comp, h1, hinv]
      have hψ : ψ ∘ y = starRingEnd ℂ ∘ (conjugate ψ ∘ y) := by
        funext i
        simp
      rw [hψ, norm_toLp_map_conj_mulVec, norm_toLp_map_conj_mulVec]
      exact hext _ hc'
    · simp [h0, h1, w]
  have hw : ∏ φ, w φ = c ^ 2 := prod_eq_sq_of_conjugate hφ₀ (by simp [w]) (by simp [w])
    fun φ h0 h1 ↦ by simp [w, h0, h1]
  have hw0 : ∀ φ, 0 ≤ w φ := fun φ ↦ by
    simp only [w]
    split_ifs
    exacts [hc, zero_le_one]
  have hrel : c ^ (2 * finrank E F) * A.mulHeight y ≤ (A.modify hφ₀ M hM).mulHeight y := by
    rw [mulHeight, mulHeight, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (finprod_nonneg fun _ ↦ A.finFactor_nonneg _ _)
    calc c ^ (2 * finrank E F) * ∏ ψ : F →+* ℂ, A.archFactor ψ y
        = ∏ ψ : F →+* ℂ, (w (ψ.comp (algebraMap E F)) * A.archFactor ψ y) := by
          rw [prod_mul_distrib, prod_comp_eq_prod_pow, hw, pow_mul]
      _ ≤ _ := Finset.prod_le_prod₀ (fun ψ _ ↦ mul_nonneg (hw0 _) (A.archFactor_nonneg _ _))
          fun ψ _ ↦ hloc ψ
  have hd := Module.finrank_mul_finrank ℚ E F
  have hE : (finrank ℚ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have hFE : (finrank E F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  rw [absMulHeight, absMulHeight]
  calc c ^ ((2 : ℝ) / finrank ℚ E) * A.mulHeight y ^ ((finrank ℚ F : ℝ))⁻¹
      = (c ^ (2 * finrank E F) * A.mulHeight y) ^ ((finrank ℚ F : ℝ))⁻¹ := by
        rw [Real.mul_rpow (pow_nonneg hc _) (A.mulHeight_nonneg _), ← Real.rpow_natCast,
          ← Real.rpow_mul hc, ← hd]
        congr 2
        push_cast
        field_simp
    _ ≤ _ := Real.rpow_le_rpow (mul_nonneg (pow_nonneg hc _) (A.mulHeight_nonneg _)) hrel
        (by positivity)

end ModifyHeight

/-! ### A basis adapted to the minima -/

section Flag

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (A : Twist K ι) {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- The junk value `μ₀ = 0`: every real number bounds `0` points. -/
theorem absMinimum_zero : A.absMinimum Ω 0 = 0 := by
  have h : A.absMinimumSet Ω 0 = Set.univ :=
    Set.eq_univ_of_forall fun μ ↦ ⟨Fin.elim0, linearIndependent_empty_type, fun k ↦ k.elim0⟩
  rw [absMinimum, h, Real.sInf_of_not_bddBelow not_bddBelow_univ]

theorem absMinimum_nonneg (i : ℕ) : 0 ≤ A.absMinimum Ω i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [absMinimum_zero]
  by_cases hi : i ≤ Fintype.card ι
  · exact (A.absMinimum_pos hi0 hi).le
  · have h : A.absMinimumSet Ω i = ∅ := Set.eq_empty_of_forall_notMem fun μ ⟨x, hx, _⟩ ↦
      hi (by simpa using hx.fintype_card_le_finrank)
    rw [absMinimum, h, Real.sInf_empty]

/-- `μ_i ≤ μ_j` for `i ≤ j ≤ n`, including the junk `μ₀ = 0`. -/
theorem absMinimum_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ Fintype.card ι) :
    A.absMinimum Ω i ≤ A.absMinimum Ω j := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [absMinimum_zero]
    exact A.absMinimum_nonneg j
  exact A.absMinimum_le_absMinimum hi0 hij hj

/-- **A basis of almost minimal heights**: `n` independent points with `H_A(x_k) < μ_{k+1} + ε`
(built greedily from `exists_linearIndependent_absMulHeight_lt`). -/
theorem exists_linearIndependent_absMulHeight_lt_absMinimum_add {n : ℕ}
    (hn : Fintype.card ι = n) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Fin n → ι → Ω, LinearIndependent Ω x ∧
      ∀ k, A.absMulHeight (x k) < A.absMinimum Ω (k + 1) + ε := by
  subst hn
  suffices h : ∀ m ≤ Fintype.card ι, ∃ x : Fin m → ι → Ω, LinearIndependent Ω x ∧
      ∀ k : Fin m, A.absMulHeight (x k) < A.absMinimum Ω (k + 1) + ε from h _ le_rfl
  intro m
  induction m with
  | zero => exact fun _ ↦ ⟨Fin.elim0, linearIndependent_empty_type, fun k ↦ k.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨x, hx, hxε⟩ := ih (by omega)
    obtain ⟨y, hy, hyε⟩ := A.exists_linearIndependent_absMulHeight_lt (Ω := Ω) hm
      (lt_add_of_pos_right (A.absMinimum Ω (m + 1)) hε)
    obtain ⟨j, hj⟩ : ∃ j, y j ∉ Submodule.span Ω (Set.range x) := by
      by_contra! h
      have hle : Submodule.span Ω (Set.range y) ≤ Submodule.span Ω (Set.range x) :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr h)
      have := Submodule.finrank_mono hle
      rw [finrank_span_eq_card hy, finrank_span_eq_card hx, Fintype.card_fin,
        Fintype.card_fin] at this
      omega
    refine ⟨Fin.snoc x (y j), linearIndependent_finSnoc.mpr ⟨hx, hj⟩, fun k ↦ ?_⟩
    induction k using Fin.lastCases with
    | last => simpa using hyε j
    | cast k => simpa using hxε k

/-- **A gap below every jump of the minima**: some `ε > 0` with `μ_k + ε < μ_{k+1}` whenever
`μ_k < μ_{k+1}`. -/
theorem exists_absMinimum_gap {n : ℕ} (hn : Fintype.card ι = n) : ∃ ε > 0, ∀ k < n,
    A.absMinimum Ω k < A.absMinimum Ω (k + 1) →
      A.absMinimum Ω k + ε < A.absMinimum Ω (k + 1) := by
  subst hn
  have h : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ k ∈ range (Fintype.card ι),
      A.absMinimum Ω k < A.absMinimum Ω (k + 1) →
        A.absMinimum Ω k + ε < A.absMinimum Ω (k + 1) := by
    refine (Filter.eventually_all_finset _).mpr fun k _ ↦ ?_
    by_cases hk : A.absMinimum Ω k < A.absMinimum Ω (k + 1)
    · filter_upwards [(eventually_lt_nhds (sub_pos.mpr hk)).filter_mono nhdsWithin_le_nhds]
        with ε hε _
      linarith
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hk
  obtain ⟨ε, hε, hε0⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨ε, hε0, fun k hk ↦ hε k (mem_range.mpr hk)⟩

/-- **Points outside the flag are high** (RT96, proof of Thm 6.3): if `ε` is below every jump of
the minima and `H_A(x_k) < μ_{k+1} + ε`, then every point outside `span(x_k : k < i)` has height
at least `μ_{i+1}`. -/
theorem absMinimum_le_absMulHeight_of_notMem_span {n : ℕ} (hn : Fintype.card ι = n) {ε : ℝ}
    (hgap : ∀ k < n, A.absMinimum Ω k < A.absMinimum Ω (k + 1) →
      A.absMinimum Ω k + ε < A.absMinimum Ω (k + 1))
    {x : Fin n → ι → Ω} (hx : LinearIndependent Ω x)
    (hxε : ∀ k, A.absMulHeight (x k) < A.absMinimum Ω (k + 1) + ε) {i : Fin n}
    {z : ι → Ω} (hz : z ∉ Submodule.span Ω (x '' {k | k < i})) :
    A.absMinimum Ω (i + 1) ≤ A.absMulHeight z := by
  classical
  subst hn
  have hex : ∃ j, A.absMinimum Ω (j + 1) = A.absMinimum Ω (i + 1) := ⟨i, rfl⟩
  set j := Nat.find hex
  have hj : A.absMinimum Ω (j + 1) = A.absMinimum Ω (i + 1) := Nat.find_spec hex
  have hji : j ≤ i := Nat.find_min' hex rfl
  have hin : (i : ℕ) < Fintype.card ι := i.2
  have hlt : A.absMinimum Ω j < A.absMinimum Ω (j + 1) := by
    rcases Nat.eq_zero_or_pos j with h0 | hj0
    · rw [h0, absMinimum_zero]
      exact A.absMinimum_pos one_pos (by omega)
    obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hne : A.absMinimum Ω (j' + 1) ≠ A.absMinimum Ω (i + 1) :=
      Nat.find_min hex (by omega)
    rw [hj'] at hj ⊢
    exact lt_of_le_of_ne (A.absMinimum_mono (by omega) (by omega)) (hj ▸ hne)
  have hgap' := hgap j (by omega) hlt
  rw [← hj]
  by_contra! hzlt
  set v : Fin j → ι → Ω := fun k ↦ x ⟨k, by omega⟩
  have hv : LinearIndependent Ω v :=
    hx.comp _ fun k l h ↦ Fin.ext (by simpa using congrArg Fin.val h)
  have hzv : z ∉ Submodule.span Ω (Set.range v) := fun h ↦ hz <| Submodule.span_mono
    (by rintro _ ⟨k, rfl⟩; exact ⟨_, show (k : ℕ) < i by omega, rfl⟩) h
  have hle := A.absMinimum_le (Ω := Ω) (Nat.succ_pos j)
    (linearIndependent_finSnoc.mpr ⟨hv, hzv⟩)
    (μ := max (A.absMulHeight z) (A.absMinimum Ω j + ε)) fun k ↦ by
      induction k using Fin.lastCases with
      | last => simp
      | cast k =>
        simp only [Fin.snoc_castSucc, v]
        refine le_max_of_le_right ((hxε _).le.trans ?_)
        have := A.absMinimum_mono (Ω := Ω) (i := k + 1) (j := j) (by omega) (by omega)
        simpa using this
  exact absurd hle (not_le.mpr (max_lt hzlt hgap'))

end Flag

/-! ### The theorem -/

section Lower

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]
  (A : Twist K ι) {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- **The lower bound of the absolute Minkowski theorem** (RT96 Thm 6.3):
`|det A|_𝔸 ≤ μ₁(A) ⋯ μₙ(A)`, from Lemma 4.7 for bases of almost minimal height. -/
theorem absDet_le_prod_absMinimum {n : ℕ} (hn : Fintype.card ι = n) :
    A.absDet ≤ ∏ i : Fin n, A.absMinimum Ω (i + 1) := by
  have hle : ∀ ε > 0, A.absDet ≤ ∏ i : Fin n, (A.absMinimum Ω (i + 1) + ε) := fun ε hε ↦ by
    obtain ⟨x, hx, hxε⟩ := A.exists_linearIndependent_absMulHeight_lt_absMinimum_add (Ω := Ω) hn hε
    have hspan : Submodule.span Ω (Set.range x) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_eq_card hx, Fintype.card_fin, Module.finrank_pi, hn]
    calc A.absDet = A.absSubspaceHeight (⊤ : Submodule Ω (ι → Ω)) :=
          (A.absSubspaceHeight_top (Ω := Ω)).symm
      _ ≤ ∏ i, A.absMulHeight (x i) := hspan ▸ A.absSubspaceHeight_span_range_le_prod hx
      _ ≤ _ := Finset.prod_le_prod₀ (fun i _ ↦ A.absMulHeight_nonneg _)
          fun i _ ↦ (hxε i).le
  have hc : Continuous fun ε : ℝ ↦ ∏ i : Fin n, (A.absMinimum Ω (i + 1) + ε) := by fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [add_zero] at ht
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall hle)

end Lower

/-- `a_i ‖v‖ ≤ ‖diag(a) v‖` when `v` vanishes beyond `i` and the weights decrease up to `i`. -/
theorem mul_norm_le_norm_diagonal_mulVec {n : ℕ} {a : Fin n → ℝ} {i : Fin n} (ha : 0 ≤ a i)
    (hai : ∀ k ≤ i, a i ≤ a k) {v : Fin n → ℂ} (hv : ∀ k, i < k → v k = 0) :
    a i * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))‖ ≤
      ‖(WithLp.toLp 2 (diagonal (fun k ↦ (a k : ℂ)) *ᵥ v) : EuclideanSpace ℂ (Fin n))‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq ha,
    ← Real.sqrt_mul (sq_nonneg _), mul_sum]
  refine Real.sqrt_le_sqrt (sum_le_sum fun k _ ↦ ?_)
  simp only [mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rcases le_or_gt k i with hk | hk
  · gcongr
    exact hai k hk
  · simp [hv k hk]

section Upper

variable {K : Type*} [Field K] [NumberField K] {Ω : Type*} [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]

/-- **The absolute Minkowski theorem**, upper bound (RT96 Thm 6.3), through a complex auxiliary
place: `μ₁(A) ⋯ μₙ(A) ≤ √2^{n(n-1)} |det A|_𝔸 = 2^{n(n-1)/2} |det A|_𝔸`. -/
theorem prod_absMinimum_le {n : ℕ} (hn : 0 < n) (A : Twist K (Fin n)) :
    ∏ i : Fin n, A.absMinimum Ω (i + 1) ≤ √2 ^ (n * (n - 1)) * A.absDet := by
  classical
  have hcard := Fintype.card_fin n
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set μ : Fin n → ℝ := fun i ↦ A.absMinimum Ω (i + 1)
  have hpos : ∀ i, 0 < μ i := fun i ↦ A.absMinimum_pos (by omega) (by simp)
  obtain ⟨ε, hε, hgap⟩ := A.exists_absMinimum_gap (Ω := Ω) hcard
  obtain ⟨x, hx, hxε⟩ := A.exists_linearIndependent_absMulHeight_lt_absMinimum_add (Ω := Ω) hcard
    hε
  -- The field `E` of the basis and of `√-1`, and the matrix `X` of the basis over it.
  obtain ⟨I, hI⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Ω) two_pos
  set g : Option (Fin n × Fin n) → Ω := fun o ↦ o.elim I fun p ↦ x p.2 p.1
  have := numberField_adjoin_range (K := K) g
  set E := adjoin K (Set.range g)
  have : Algebra.IsAlgebraic E Ω := Algebra.IsAlgebraic.tower_top (K := K) E
  set X : Matrix (Fin n) (Fin n) E :=
    Matrix.of fun i k ↦ ⟨x k i, subset_adjoin K _ ⟨some (i, k), rfl⟩⟩
  have hXx : (fun k ↦ algebraMap E Ω ∘ X.col k) = x := rfl
  have hXdet : X.det ≠ 0 := by
    have hXli : LinearIndependent E X.col :=
      linearIndependent_algebraMap_comp_iff.mp (hXx ▸ hx)
    exact ((Matrix.isUnit_iff_isUnit_det X).mp (linearIndependent_col_iff_isUnit.mp hXli)).ne_zero
  -- A complex embedding of `E`, not real because of `√-1`.
  obtain ⟨φ₀, -⟩ := (algebraMap ℚ ℂ).exists_comp_algebraMap_eq (Ω := E)
  set iE : E := ⟨I, subset_adjoin K _ ⟨none, rfl⟩⟩
  have hφ₀ : conjugate φ₀ ≠ φ₀ := by
    intro h
    have hsq : φ₀ iE ^ 2 = -1 := by
      rw [← map_pow, show iE ^ 2 = -1 from Subtype.ext (by simpa using hI), map_neg, map_one]
    have hre : (starRingEnd ℂ) (φ₀ iE) = φ₀ iE := by rw [← conjugate_coe_eq, h]
    have him := Complex.conj_eq_iff_im.mp hre
    have := congrArg Complex.re hsq
    simp only [sq, Complex.mul_re, him, mul_zero, sub_zero, Complex.neg_re, Complex.one_re] at this
    nlinarith [mul_self_nonneg (φ₀ iE).re]
  -- The matrices at `φ₀`: `G = A_{φ₀} φ₀(X) `, and `R` upper triangular with `Rᴴ R = Gᴴ G`.
  set A₀ := A.arch (φ₀.comp (algebraMap K E))
  set X₀ := X.map φ₀
  have hX₀ : X₀.det ≠ 0 := by
    rw [show X₀ = φ₀.mapMatrix X from rfl, ← RingHom.map_det]
    exact (map_ne_zero _).mpr hXdet
  have hA₀ : A₀.det ≠ 0 := A.arch_det_ne_zero _
  obtain ⟨R, hRup, hRG⟩ := (A₀ * X₀).exists_isUpperTriangular_gram_eq
  have hRdet : ‖R.det‖ = ‖A₀.det‖ * ‖X₀.det‖ := by
    have h := congrArg (fun N : Matrix (Fin n) (Fin n) ℂ ↦ ‖N.det‖) hRG
    simp only [det_mul, det_conjTranspose, norm_mul, norm_star] at h
    nlinarith [norm_nonneg R.det, norm_nonneg A₀.det, norm_nonneg X₀.det,
      mul_nonneg (norm_nonneg A₀.det) (norm_nonneg X₀.det)]
  -- The weights `a_k = μ_k^{-[E:ℚ]/2}` and the new component `M = diag(a) R φ₀(X)⁻¹`.
  set d := finrank ℚ E
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  set a : Fin n → ℝ := fun k ↦ μ k ^ (-(d : ℝ) / 2)
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦ (Real.rpow_pos_of_pos (hpos k) _).le
  have hanti : ∀ k l, k ≤ l → a l ≤ a k := fun k l hkl ↦
    Real.rpow_le_rpow_of_nonpos (hpos k) (A.absMinimum_mono (by simpa using hkl) (by simp))
      (by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith)
  have hai : ∀ k, a k ^ ((2 : ℝ) / d) = (μ k)⁻¹ := fun k ↦ by
    rw [← Real.rpow_mul (hpos k).le, show -(d : ℝ) / 2 * (2 / d) = -1 by field_simp,
      Real.rpow_neg_one]
  set M := diagonal (fun k ↦ (a k : ℂ)) * R * X₀⁻¹
  have hMX : M * X₀ = diagonal (fun k ↦ (a k : ℂ)) * R := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX₀), Matrix.mul_one]
  have hMnorm : ‖M.det‖ = (∏ k, a k) * ‖A₀.det‖ := by
    have h := congrArg (fun N : Matrix (Fin n) (Fin n) ℂ ↦ ‖N.det‖) hMX
    simp only [det_mul, det_diagonal, norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs,
      hRdet] at h
    simp_rw [abs_of_nonneg (ha0 _)] at h
    rw [← mul_assoc] at h
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hX₀) h
  have hM : M.det ≠ 0 := by
    intro h0
    have := hMnorm
    rw [h0, norm_zero] at this
    have hprod : 0 < ∏ k, a k := prod_pos fun k _ ↦ Real.rpow_pos_of_pos (hpos k) _
    have : 0 < (∏ k, a k) * ‖A₀.det‖ := mul_pos hprod (norm_pos_iff.mpr hA₀)
    linarith
  -- The twist `B`: `A` over `E`, modified at `φ₀`.
  set B := (A.baseChange E).modify hφ₀ M hM
  -- Every nonzero point has `H_B ≥ 1`.
  have hB : ∀ z : Fin n → Ω, z ≠ 0 → 1 ≤ B.absMulHeight z := by
    intro z hz
    set bs := basisOfLinearIndependentOfCardEqFinrank hx (by simp)
    have hbs : ⇑bs = x := coe_basisOfLinearIndependentOfCardEqFinrank _ _
    set y := bs.equivFun z
    have hzy : z = ∑ k, y k • x k := by
      rw [← hbs]
      exact (bs.sum_equivFun z).symm
    have hy : y ≠ 0 := fun h ↦ hz (by rw [hzy, h]; simp)
    have hne : (univ.filter fun k ↦ y k ≠ 0).Nonempty := by
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hy
      exact ⟨k, by simpa using hk⟩
    set i := (univ.filter fun k ↦ y k ≠ 0).max' hne
    have hi : y i ≠ 0 := (mem_filter.mp (max'_mem _ hne)).2
    have hgt : ∀ k, i < k → y k = 0 := fun k hk ↦ by
      by_contra h
      exact absurd (le_max' _ k (by simpa using h)) (not_le.mpr hk)
    have hzspan : z ∉ Submodule.span Ω (x '' {k | k < i}) := by
      rw [← hbs, Basis.mem_span_image]
      intro h
      have hmem : i ∈ (bs.repr z).support := by
        rw [Finsupp.mem_support_iff, ← Basis.equivFun_apply]
        exact hi
      exact lt_irrefl i (by simpa using h hmem)
    have hHA : μ i ≤ A.absMulHeight z :=
      A.absMinimum_le_absMulHeight_of_notMem_span hcard hgap hx hxε hzspan
    have hloc : ∀ ψ : Ω →+* ℂ, ψ.comp (algebraMap E Ω) = φ₀ →
        a i * ‖(WithLp.toLp 2 ((A.baseChange E).arch φ₀ *ᵥ (ψ ∘ z)) : EuclideanSpace ℂ (Fin n))‖ ≤
          ‖(WithLp.toLp 2 (M *ᵥ (ψ ∘ z)) : EuclideanSpace ℂ (Fin n))‖ := by
      intro ψ hψ
      set w : Fin n → ℂ := ψ ∘ y
      have hψE : ∀ e : E, ψ (algebraMap E Ω e) = φ₀ e := fun e ↦ by rw [← hψ]; rfl
      have hψz : ψ ∘ z = X₀ *ᵥ w := by
        funext j
        rw [hzy]
        simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum,
          map_mul, mulVec, dotProduct, X₀, w, Matrix.map_apply]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [mul_comm, ← hψE]
        rfl
      have h1 : (A.baseChange E).arch φ₀ *ᵥ (ψ ∘ z) = (A₀ * X₀) *ᵥ w := by
        rw [hψz, mulVec_mulVec]
        rfl
      have h2 : M *ᵥ (ψ ∘ z) = diagonal (fun k ↦ (a k : ℂ)) *ᵥ (R *ᵥ w) := by
        rw [hψz, mulVec_mulVec, hMX, mulVec_mulVec]
      rw [h1, h2, ← norm_toLp_mulVec_eq_of_gram hRG]
      refine mul_norm_le_norm_diagonal_mulVec (ha0 i) (fun k hk ↦ hanti k i hk) fun k hk ↦ ?_
      simp only [mulVec, dotProduct]
      refine sum_eq_zero fun l _ ↦ ?_
      rcases lt_or_ge l k with hlk | hkl
      · rw [hRup hlk, zero_mul]
      · rw [show w l = 0 by simp [w, hgt l (lt_of_lt_of_le hk hkl)], mul_zero]
    have hmod := (A.baseChange E).le_absMulHeight_modify hφ₀ M hM (ha0 i) z hloc
    rw [absMulHeight_baseChange, hai] at hmod
    calc (1 : ℝ) = (μ i)⁻¹ * μ i := (inv_mul_cancel₀ (hpos i).ne').symm
      _ ≤ (μ i)⁻¹ * A.absMulHeight z :=
        mul_le_mul_of_nonneg_left hHA (inv_pos.mpr (hpos i)).le
      _ ≤ B.absMulHeight z := hmod
  have hμB : 1 ≤ B.absMinimum Ω 1 :=
    le_csInf (B.absMinimumSet_nonempty (by simp; omega)) fun ν ⟨z, hz, hzν⟩ ↦
      (hB _ (hz.ne_zero 0)).trans (hzν 0)
  have hdetB : B.absDet = (∏ k, μ k)⁻¹ * A.absDet := by
    rw [absDet_modify, absDet_baseChange, baseChange_arch, hMnorm,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hA₀),
      ← Real.finsetProd_rpow _ _ fun k _ ↦ ha0 k]
    have h : ∏ k, a k ^ ((2 : ℝ) / finrank ℚ E) = ∏ k, (μ k)⁻¹ := prod_congr rfl fun k _ ↦ hai k
    rw [h, prod_inv_distrib]
  -- RT96 Prop. 6.2 for `B`.
  have h62 := B.absMinimum_one_pow_le (Ω := Ω) hn
  rw [hdetB] at h62
  have key := (one_le_pow₀ hμB).trans h62
  have hP : 0 < ∏ k, μ k := prod_pos fun k _ ↦ hpos k
  calc ∏ k, μ k = (∏ k, μ k) * 1 := (mul_one _).symm
    _ ≤ (∏ k, μ k) * (√2 ^ (n * (n - 1)) * ((∏ k, μ k)⁻¹ * A.absDet)) := by gcongr
    _ = √2 ^ (n * (n - 1)) * A.absDet := by field_simp

end Upper

end NumberField.Twist

end
end IntervalSource12

-- Upstream file QuantitativeSubspace/TwistedSuccessiveMinimaFinite.lean
section IntervalSource13
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.


/-!
# The absolute Minkowski theorem through a finite place

D. Roy and J. L. Thunder, *An absolute Siegel's lemma*, J. reine angew. Math. **476** (1996),
1–26, Theorem 6.3, upper bound, by RT's own route: the auxiliary place `u₀` is **finite**.
`TwistedSuccessiveMinima.lean` proves the same bound through a complex place; this file keeps RT's
route, the one that also works over function fields, which have no infinite place.

1. As in the complex route: a gap `ε₀` below the jumps of the minima, a basis `x₁, …, xₙ` with
   `H_A(x_i) < μ_i + ε₀`, and every point outside `span(x₁, …, x_{i-1})` has height `≥ μ_i`.
2. A finite place `u₀` of `K` and `b₀ ∈ K` with `|b₀|_{u₀} > 1` (`FinitePlace.exists_one_lt`, from
   the product formula at `2`), an `N`-th root `b` of `b₀`, the field `E` generated by `b` and the
   `x_i`, and a place `w'` of `E` above `u₀`. The absolute size `β = |b|_{w'}^{1/[E:ℚ]}` lies in
   `(1, 1 + ε]` once `N` is large: `log β ≤ log |b₀|_{u₀} / (N [K:ℚ])` because the local degree
   of `w'` is at most `[E:K]`. No ramification theory is needed.
3. **The Iwasawa decomposition at `w'`** (`Matrix.exists_integral_mul_isUpperTriangular`): mutually
   inverse `w'`-integral `V`, `W` with `V A_{w'} X` upper triangular, by Gaussian elimination with
   the largest pivot (`X` the matrix of the `x_i`). Mutually inverse integral matrices preserve the
   max norm at every place above `w'` (`Matrix.iSup_mulVec_eq_of_mul_eq_one`).
4. The twist `B` is `A` except at `w'`, where it is `diag(a) V A_{w'}` with `a_i = b^{m_i}`,
   `m_i = ⌈-log μ_i / log β⌉`, so `α_i = β^{m_i} ∈ [μ_i⁻¹, (1 + ε) μ_i⁻¹]` (`Twist.modifyFin`).
   Then `H_B ≥ α_i H_A ≥ 1` outside the `(i-1)`-st flag space, so `μ₁(B) ≥ 1`, and
   `|det B|_𝔸 = ∏ α_i |det A|_𝔸` (`absDet_modifyFin`).
5. RT96 Prop. 6.2 for `B` gives `∏ μ_i ≤ (1 + ε)ⁿ √2^{n(n-1)} |det A|_𝔸`, and `ε → 0`.

## Main definitions

* `NumberField.Twist.modifyFin A w₀ N hN`: the twist `A` with its component at the finite place
  `w₀` replaced by `N`.

## Main results

* `Matrix.exists_integral_mul_isUpperTriangular`: the Iwasawa decomposition at a nonarchimedean
  absolute value.
* `NumberField.Twist.mulHeight_modifyFin_ge`, `NumberField.Twist.le_absMulHeight_modifyFin`,
  `NumberField.Twist.absDet_modifyFin`.
* `NumberField.Twist.prod_absMinimum_le_one_add_pow_mul`: the bound for a given `ε`.
* `NumberField.Twist.prod_absMinimum_le_of_finitePlace`: RT96 Thm 6.3, upper bound,
  `∏ μ_i ≤ √2^{n(n-1)} |det A|_𝔸`.

This is milestone Q2.2e of `QuantitativeSubspace/README.md` (the finite auxiliary place).
-/



open Finset Module Matrix IntermediateField

namespace Matrix

variable {L : Type*} [Field L] {v : AbsoluteValue L ℝ}

/-- A product of integral matrices is integral, for a nonarchimedean absolute value. -/
theorem apply_mul_le_one (hv : IsNonarchimedean v) {ι κ μ : Type*} [Fintype κ]
    {M : Matrix ι κ L} {N : Matrix κ μ L} (hM : ∀ i j, v (M i j) ≤ 1)
    (hN : ∀ i j, v (N i j) ≤ 1) (i : ι) (j : μ) : v ((M * N) i j) ≤ 1 := by
  have h := apply_mulVec_le hv M (fun k ↦ N k j) zero_le_one zero_le_one hM (fun k ↦ hN k j) i
  rwa [one_mul] at h

/-- **The Iwasawa decomposition at a nonarchimedean place**, in the form RT96 Lemma 3.3 uses:
for every square matrix `G` there are mutually inverse integral matrices `V`, `W` with `V G`
upper triangular. The proof is Gaussian elimination with the pivot of largest absolute value in
each column, so that every multiplier is integral. -/
theorem exists_integral_mul_isUpperTriangular (hv : IsNonarchimedean v) {n : ℕ}
    (G : Matrix (Fin n) (Fin n) L) :
    ∃ V W : Matrix (Fin n) (Fin n) L, V * W = 1 ∧ (∀ i j, v (V i j) ≤ 1) ∧
      (∀ i j, v (W i j) ≤ 1) ∧ (V * G).IsUpperTriangular := by
  classical
  have hint1 : ∀ i j : Fin n, v ((1 : Matrix (Fin n) (Fin n) L) i j) ≤ 1 := fun i j ↦ by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have hadd : ∀ a b : L, v a ≤ 1 → v b ≤ 1 → v (a + b) ≤ 1 := fun a b ha hb ↦
    (hv a b).trans (max_le ha hb)
  suffices h : ∀ k ≤ n, ∃ V W : Matrix (Fin n) (Fin n) L, V * W = 1 ∧ (∀ i j, v (V i j) ≤ 1) ∧
      (∀ i j, v (W i j) ≤ 1) ∧ ∀ i j : Fin n, (j : ℕ) < k → j < i → (V * G) i j = 0 by
    obtain ⟨V, W, hVW, hV, hW, hG⟩ := h n le_rfl
    exact ⟨V, W, hVW, hV, hW, fun i j hji ↦ hG i j j.2 hji⟩
  intro k
  induction k with
  | zero => exact fun _ ↦ ⟨1, 1, Matrix.one_mul 1, hint1, hint1, fun _ _ h ↦ absurd h (by omega)⟩
  | succ k ih =>
    intro hk
    obtain ⟨V, W, hVW, hV, hW, hG⟩ := ih (by omega)
    set kk : Fin n := ⟨k, by omega⟩
    set G' := V * G
    by_cases hz : ∀ i, kk < i → G' i kk = 0
    · refine ⟨V, W, hVW, hV, hW, fun i j hj hji ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
      · exact hG i j hj hji
      · obtain rfl : j = kk := Fin.ext hj
        exact hz i hji
    push Not at hz
    obtain ⟨i₀, hi₀, hG'i₀⟩ := hz
    -- The pivot: an entry of largest absolute value in column `k`, at or below the diagonal.
    obtain ⟨r, hr, hrmax⟩ := (univ.filter fun i ↦ kk ≤ i).exists_max_image (fun i ↦ v (G' i kk))
      ⟨kk, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hr hrmax
    set p := G' r kk
    have hp : p ≠ 0 := by
      intro h0
      have := hrmax i₀ hi₀.le
      rw [show v p = 0 by simp [h0]] at this
      exact hG'i₀ (v.eq_zero.mp (le_antisymm this (v.nonneg _)))
    -- Swap rows `k` and `r`.
    set σ := Equiv.swap kk r
    set S : Matrix (Fin n) (Fin n) L := Matrix.of fun i j ↦ if σ i = j then 1 else 0
    have hS : ∀ (M : Matrix (Fin n) (Fin n) L) i j, (S * M) i j = M (σ i) j := fun M i j ↦ by
      simp [S, Matrix.mul_apply]
    have hSS : S * S = 1 := by
      ext i j
      rw [hS]
      simp [S, Matrix.one_apply, σ, Equiv.swap_apply_self]
    have hSint : ∀ i j, v (S i j) ≤ 1 := fun i j ↦ by
      simp only [S, of_apply]
      split_ifs <;> simp
    set G'' := S * G'
    have hG'' : ∀ i j, G'' i j = G' (σ i) j := hS G'
    have hσ : ∀ i, kk ≤ i → kk ≤ σ i := fun i hi ↦ by
      simp only [σ, Equiv.swap_apply_def]
      split_ifs
      exacts [hr, le_rfl, hi]
    -- Eliminate below the pivot.
    set c : Fin n → L := fun i ↦ if kk < i then G'' i kk / p else 0
    set Ne : Matrix (Fin n) (Fin n) L := Matrix.of fun i j ↦ if j = kk then c i else 0
    have hNe : ∀ (M : Matrix (Fin n) (Fin n) L) i j, (Ne * M) i j = c i * M kk j := fun M i j ↦ by
      simp [Ne, Matrix.mul_apply]
    have hNeNe : Ne * Ne = 0 := by
      ext i j
      rw [hNe]
      simp [Ne, c]
    have hcint : ∀ i, v (c i) ≤ 1 := fun i ↦ by
      simp only [c]
      split_ifs with h
      · rw [map_div₀, div_le_one (v.pos hp), hG'']
        exact hrmax _ (hσ i h.le)
      · simp
    have hNeint : ∀ i j, v (Ne i j) ≤ 1 := fun i j ↦ by
      simp only [Ne, of_apply]
      split_ifs
      exacts [hcint i, by simp]
    have hneg : ∀ (M : Matrix (Fin n) (Fin n) L), (∀ i j, v (M i j) ≤ 1) →
        ∀ i j, v ((-M) i j) ≤ 1 := fun M hM i j ↦ by
      rw [Matrix.neg_apply, map_neg_eq_map]
      exact hM i j
    refine ⟨(1 - Ne) * S * V, W * S * (1 + Ne), ?_, ?_, ?_, ?_⟩
    · calc (1 - Ne) * S * V * (W * S * (1 + Ne)) = (1 - Ne) * S * (V * W) * S * (1 + Ne) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [hVW, Matrix.mul_one, Matrix.mul_assoc (1 - Ne), hSS, Matrix.mul_one, sub_mul,
              Matrix.one_mul, mul_add, Matrix.mul_one, hNeNe]
            abel
    · refine apply_mul_le_one hv (apply_mul_le_one hv ?_ hSint) hV
      intro i j
      rw [sub_eq_add_neg, Matrix.add_apply]
      exact hadd _ _ (hint1 i j) (hneg Ne hNeint i j)
    · refine apply_mul_le_one hv (apply_mul_le_one hv hW hSint) ?_
      intro i j
      rw [Matrix.add_apply]
      exact hadd _ _ (hint1 i j) (hNeint i j)
    · intro i j hj hji
      have hE : ((1 - Ne) * S * V * G) i j = G'' i j - c i * G'' kk j := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, sub_mul, Matrix.one_mul, Matrix.sub_apply, hNe]
      rw [hE]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
      · -- An earlier column: both entries vanish already.
        have hj' : j < kk := hj
        have h1 : G'' i j = 0 := by
          rw [hG'']
          refine hG _ _ hj ?_
          simp only [σ, Equiv.swap_apply_def]
          split_ifs
          exacts [lt_of_lt_of_le hj' hr, hj', hji]
        have h2 : G'' kk j = 0 := by
          rw [hG'', show σ kk = r from Equiv.swap_apply_left _ _]
          exact hG _ _ hj (lt_of_lt_of_le hj' hr)
        rw [h1, h2, mul_zero, sub_zero]
      · -- Column `k`: the elimination.
        obtain rfl : j = kk := Fin.ext hj
        have hpiv : G'' kk kk = p := by
          rw [hG'', show σ kk = r from Equiv.swap_apply_left _ _]
        simp only [c, hji, ite_true, hpiv, div_mul_cancel₀ _ hp, sub_self]

/-- **Mutually inverse integral matrices preserve the max norm**, over any field `F` with a
nonarchimedean absolute value. -/
theorem iSup_mulVec_eq_of_mul_eq_one {F : Type*} [Field F] {w : AbsoluteValue F ℝ}
    (hw : IsNonarchimedean w) {κ : Type*} [Fintype κ] [DecidableEq κ] {V W : Matrix κ κ F}
    (hWV : W * V = 1) (hV : ∀ i j, w (V i j) ≤ 1) (hW : ∀ i j, w (W i j) ≤ 1) (y : κ → F) :
    ⨆ i, w ((V *ᵥ y) i) = ⨆ i, w (y i) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  have hle : ∀ (M : Matrix κ κ F) (u : κ → F), (∀ i j, w (M i j) ≤ 1) →
      ⨆ i, w ((M *ᵥ u) i) ≤ ⨆ i, w (u i) := fun M u hM ↦
    ciSup_le fun i ↦ by
      simpa using apply_mulVec_le hw M u zero_le_one (Real.iSup_nonneg fun _ ↦ w.nonneg _) hM
        (fun j ↦ Finite.le_ciSup_of_le j le_rfl) i
  refine le_antisymm (hle V y hV) ?_
  calc ⨆ i, w (y i) = ⨆ i, w ((W *ᵥ (V *ᵥ y)) i) := by rw [mulVec_mulVec, hWV, one_mulVec]
    _ ≤ _ := hle W _ hW

/-- **Mutually inverse integral matrices have unit determinants.** -/
theorem apply_det_eq_one_of_mul_eq_one (hv : IsNonarchimedean v) {κ : Type*} [Fintype κ]
    [DecidableEq κ] {V W : Matrix κ κ L} (hVW : V * W = 1) (hV : ∀ i j, v (V i j) ≤ 1)
    (hW : ∀ i j, v (W i j) ≤ 1) : v V.det = 1 := by
  have h := congrArg (fun M ↦ v M.det) hVW
  simp only [det_mul, map_mul, det_one, map_one] at h
  have h1 := apply_det_le_one hv V hV
  have h2 := apply_det_le_one hv W hW
  nlinarith [v.nonneg V.det, v.nonneg W.det]

/-- `|a_i| ⨆ |u_j| ≤ ⨆ |a_j u_j|` when `u` vanishes beyond `i` and `|a_j| ≥ |a_i|` up to `i`. -/
theorem mul_iSup_le_iSup_diagonal_mulVec {F : Type*} [Field F] {w : AbsoluteValue F ℝ} {n : ℕ}
    {a : Fin n → F} {i : Fin n} (ha : ∀ j ≤ i, w (a i) ≤ w (a j)) {u : Fin n → F}
    (hu : ∀ j, i < j → u j = 0) :
    w (a i) * ⨆ j, w (u j) ≤ ⨆ j, w ((diagonal a *ᵥ u) j) := by
  rw [Real.mul_iSup_of_nonneg (w.nonneg _)]
  refine ciSup_mono (Finite.bddAbove_range _) fun j ↦ ?_
  rw [mulVec_diagonal, map_mul]
  rcases le_or_gt j i with hj | hj
  · exact mul_le_mul_of_nonneg_right (ha j hj) (w.nonneg _)
  · simp [hu j hj]

end Matrix

namespace NumberField.Twist

section ModifyFin

variable {E : Type*} [Field E] [NumberField E] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (A : Twist E ι) (w₀ : FinitePlace E) (N : Matrix ι ι E) (hN : N.det ≠ 0)

open scoped Classical in
/-- **Modifying a twist at a finite place**: the component at `w₀` becomes `N`; everything else
is `A`. -/
noncomputable def modifyFin : Twist E ι where
  arch := A.arch
  arch_det_ne_zero := A.arch_det_ne_zero
  arch_conjugate := A.arch_conjugate
  fin w := if w = w₀ then N else A.fin w
  fin_det_ne_zero w := by
    split_ifs
    exacts [hN, A.fin_det_ne_zero w]
  finite_setOf_fin_ne_one := (A.finite_setOf_fin_ne_one.insert w₀).subset fun w hw ↦ by
    by_cases h : w = w₀
    · exact Or.inl h
    · exact Or.inr (by simpa [h] using hw)

@[simp] theorem modifyFin_arch : (A.modifyFin w₀ N hN).arch = A.arch := rfl

open scoped Classical in
theorem modifyFin_fin (w : FinitePlace E) :
    (A.modifyFin w₀ N hN).fin w = if w = w₀ then N else A.fin w :=
  rfl

/-- **The height for a twist modified at a finite place**, relative to a field `F ⊇ E`: if
`‖N y‖_w ≥ c^{n_w} ‖A_{w₀} y‖_w` at every place `w` of `F` above `w₀` (`n_w` the local degree), then
`H_B(y) ≥ c^{[F:E]} H_A(y)`. -/
theorem mulHeight_modifyFin_ge {F : Type*} [Field F] [NumberField F] [Algebra E F] {y : ι → F}
    (hy : y ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ w : FinitePlace F, w.under E = w₀ →
      c ^ w.localDegree E * A.finFactor w y ≤ (A.modifyFin w₀ N hN).finFactor w y) :
    c ^ finrank E F * A.mulHeight y ≤ (A.modifyFin w₀ N hN).mulHeight y := by
  classical
  set g : FinitePlace E → ℝ := fun v ↦ if v = w₀ then c else 1
  have hg : g.HasFiniteMulSupport := (Set.finite_singleton w₀).subset fun v hv ↦ by
    by_contra h'
    exact hv (by simp [g, show v ≠ w₀ from h'])
  have hloc : ∀ w : FinitePlace F, g (w.under E) ^ w.localDegree E * A.finFactor w y ≤
      (A.modifyFin w₀ N hN).finFactor w y := by
    intro w
    by_cases hw : w.under E = w₀
    · simpa [g, hw] using h w hw
    · simp only [g, hw, ite_false, one_pow, one_mul, finFactor, modifyFin_fin]
      exact le_rfl
  have hg0 : ∀ v, 0 ≤ g v := fun v ↦ by
    simp only [g]
    split_ifs
    exacts [hc, zero_le_one]
  have hprod : ∏ᶠ v, g v = c := by
    rw [finprod_eq_single g w₀ fun v hv ↦ by simp [g, hv]]
    simp [g]
  have hsupp := FinitePlace.hasFiniteMulSupport_comp_under (F := F) hg (fun w ↦ w.localDegree E)
  rw [mulHeight, mulHeight, ← mul_assoc, mul_comm (c ^ _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ ↦ A.archFactor_nonneg _ _)
  calc c ^ finrank E F * ∏ᶠ w : FinitePlace F, A.finFactor w y
      = ∏ᶠ w : FinitePlace F, (g (w.under E) ^ w.localDegree E * A.finFactor w y) := by
        rw [finprod_mul_distrib hsupp (A.hasFiniteMulSupport_finFactor hy),
          FinitePlace.finprod_under_pow_localDegree g hg, hprod]
    _ ≤ _ := finprod_le_finprod_of_nonneg
        (Set.Finite.subset (hsupp.union (A.hasFiniteMulSupport_finFactor hy))
          (Function.mulSupport_mul _ _))
        ((A.modifyFin w₀ N hN).hasFiniteMulSupport_finFactor hy)
        (fun w ↦ mul_nonneg (pow_nonneg (hg0 _) _) (A.finFactor_nonneg _ _)) hloc

variable {Ω : Type*} [Field Ω] [Algebra E Ω] [Algebra.IsAlgebraic E Ω]

/-- **The height for a twist modified at a finite place**, absolute form: under the local
hypothesis of `mulHeight_modifyFin_ge` in every field of definition of `x`,
`H_B(x) ≥ c^{1/[E:ℚ]} H_A(x)`. -/
theorem le_absMulHeight_modifyFin {x : ι → Ω} (hx : x ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (F : IntermediateField E Ω) [NumberField F] (y : ι → F), (∀ i, (y i : Ω) = x i) →
      ∀ w : FinitePlace F, w.under E = w₀ →
        c ^ w.localDegree E * A.finFactor w y ≤ (A.modifyFin w₀ N hN).finFactor w y) :
    c ^ ((finrank ℚ E : ℝ))⁻¹ * A.absMulHeight x ≤ (A.modifyFin w₀ N hN).absMulHeight x := by
  have := numberField_adjoin_range (K := E) x
  set F := adjoin E (Set.range x)
  set y : ι → F := fun i ↦ ⟨x i, subset_adjoin E _ ⟨i, rfl⟩⟩
  have hy : y ≠ 0 := fun h0 ↦ hx (funext fun i ↦ congrArg Subtype.val (congrFun h0 i))
  have hrel := A.mulHeight_modifyFin_ge w₀ N hN hy hc (h F y fun _ ↦ rfl)
  have hd := Module.finrank_mul_finrank ℚ E F
  have hE : (finrank ℚ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have hFE : (finrank E F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  rw [absMulHeight, absMulHeight]
  calc c ^ ((finrank ℚ E : ℝ))⁻¹ * A.mulHeight y ^ ((finrank ℚ F : ℝ))⁻¹
      = (c ^ finrank E F * A.mulHeight y) ^ ((finrank ℚ F : ℝ))⁻¹ := by
        rw [Real.mul_rpow (pow_nonneg hc _) (A.mulHeight_nonneg _), ← Real.rpow_natCast,
          ← Real.rpow_mul hc, ← hd]
        congr 2
        push_cast
        field_simp
    _ ≤ _ := Real.rpow_le_rpow (mul_nonneg (pow_nonneg hc _) (A.mulHeight_nonneg _)) hrel
        (by positivity)

end ModifyFin

section ModifyFinDet

variable {E : Type*} [Field E] [NumberField E] {ι : Type*} [Fintype ι] [LinearOrder ι]
  (A : Twist E ι) (w₀ : FinitePlace E) (N : Matrix ι ι E) (hN : N.det ≠ 0)

/-- **The determinant of a twist modified at a finite place**:
`|det B|_𝔸 = (|det N|_{w₀} / |det A_{w₀}|_{w₀})^{1/[E:ℚ]} |det A|_𝔸`. -/
theorem absDet_modifyFin : (A.modifyFin w₀ N hN).absDet =
    (w₀ N.det / w₀ (A.fin w₀).det) ^ ((finrank ℚ E : ℝ))⁻¹ * A.absDet := by
  classical
  set r := w₀ N.det / w₀ (A.fin w₀).det
  have hA0 : w₀ (A.fin w₀).det ≠ 0 := (map_ne_zero _).mpr (A.fin_det_ne_zero w₀)
  have hr : 0 ≤ r := by positivity
  set f : FinitePlace E → ℝ := fun v ↦ v (A.fin v).det
  have hf : f.HasFiniteMulSupport := A.finite_setOf_fin_ne_one.subset fun v hv ↦ by
    by_contra h'
    exact hv (by simp [f, show A.fin v = 1 by simpa using h'])
  set g : FinitePlace E → ℝ := fun v ↦ if v = w₀ then r else 1
  have hg : g.HasFiniteMulSupport := (Set.finite_singleton w₀).subset fun v hv ↦ by
    by_contra h'
    exact hv (by simp [g, show v ≠ w₀ from h'])
  have hloc : ∀ v, v ((A.modifyFin w₀ N hN).fin v).det = g v * f v := fun v ↦ by
    rw [modifyFin_fin]
    by_cases hv : v = w₀
    · subst hv
      simp [g, f, r, div_mul_cancel₀ _ hA0]
    · simp [g, f, hv]
  have hprod : ∏ᶠ v, g v = r := by
    rw [finprod_eq_single g w₀ fun v hv ↦ by simp [g, hv]]
    simp [g]
  rw [absDet, absDet, modifyFin_arch]
  simp_rw [hloc]
  rw [finprod_mul_distrib hg hf, hprod, mul_left_comm, Real.mul_rpow hr (mul_nonneg
    (prod_nonneg fun _ _ ↦ norm_nonneg _) (finprod_nonneg fun _ ↦ apply_nonneg _ _))]

end ModifyFinDet

end NumberField.Twist

namespace NumberField.FinitePlace

/-- Some finite place is larger than `1` somewhere: by the product formula `∏_v |2|_v = 2^{-d}`,
some finite place has `|2|_v < 1`, and `|1/2|_v > 1`. -/
theorem exists_one_lt (K : Type*) [Field K] [NumberField K] :
    ∃ (u : FinitePlace K) (b : K), 1 < u b := by
  by_contra! hall
  have h2 : ∀ u : FinitePlace K, u 2 = 1 := fun u ↦ by
    have h1 := hall u 2
    have h2 := hall u 2⁻¹
    rw [map_inv₀] at h2
    have hpos : 0 < u 2 :=
      lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm ((map_ne_zero _).mpr two_ne_zero))
    exact le_antisymm h1 (by rwa [inv_le_one₀ hpos] at h2)
  have hprod := FinitePlace.prod_eq_inv_abs_norm (K := K) (two_ne_zero (α := K))
  rw [finprod_eq_one_of_forall_eq_one h2, show (2 : K) = algebraMap ℚ K 2 by simp,
    Algebra.norm_algebraMap] at hprod
  have hd : 0 < finrank ℚ K := finrank_pos
  have : (1 : ℝ) < |((2 : ℚ) ^ finrank ℚ K : ℚ)| := by
    push_cast
    rw [abs_of_pos (by positivity)]
    exact one_lt_pow₀ one_lt_two hd.ne'
  rw [Rat.cast_inv, eq_comm, inv_eq_one] at hprod
  linarith

end NumberField.FinitePlace

namespace NumberField.Twist

section UpperFinite

variable {K : Type*} [Field K] [NumberField K] {Ω : Type*} [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]

/-- **The absolute Minkowski theorem through a finite auxiliary place**, for a given `ε > 0`
(RT96, proof of Thm 6.3): `μ₁(A) ⋯ μₙ(A) ≤ (1 + ε)ⁿ √2^{n(n-1)} |det A|_𝔸`. -/
theorem prod_absMinimum_le_one_add_pow_mul {n : ℕ} (hn : 0 < n) (A : Twist K (Fin n)) {ε : ℝ}
    (hε : 0 < ε) :
    ∏ i : Fin n, A.absMinimum Ω (i + 1) ≤ (1 + ε) ^ n * (√2 ^ (n * (n - 1)) * A.absDet) := by
  classical
  have hcard := Fintype.card_fin n
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set μ : Fin n → ℝ := fun i ↦ A.absMinimum Ω (i + 1)
  have hpos : ∀ i, 0 < μ i := fun i ↦ A.absMinimum_pos (by omega) (by simp)
  obtain ⟨ε₀, hε₀, hgap⟩ := A.exists_absMinimum_gap (Ω := Ω) hcard
  obtain ⟨x, hx, hxε⟩ := A.exists_linearIndependent_absMulHeight_lt_absMinimum_add (Ω := Ω) hcard
    hε₀
  -- The place `u₀` of `K`, an element `b₀` with `|b₀|_{u₀} > 1`, and an `N`-th root `b` of `b₀`
  -- with `N` so large that `|b|` is close to `1`.
  obtain ⟨u₀, b₀, hb₀⟩ := FinitePlace.exists_one_lt K
  set dK := finrank ℚ K
  have hdK : (0 : ℝ) < dK := Nat.cast_pos.mpr finrank_pos
  set ℓ := Real.log (u₀ b₀)
  have hℓ : 0 < ℓ := Real.log_pos hb₀
  have hlε : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (ℓ / (dK * Real.log (1 + ε)))
  have hN0 : 0 < N := by
    have : 0 < ℓ / (dK * Real.log (1 + ε)) := by positivity
    exact_mod_cast this.trans hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
  have hNℓ : ℓ / (N * dK) < Real.log (1 + ε) := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hN
    linarith
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω b₀) hN0
  -- The field `E` of the basis and of `b`, the matrix `X` of the basis over it.
  set g : Option (Fin n × Fin n) → Ω := fun o ↦ o.elim b fun p ↦ x p.2 p.1
  have := numberField_adjoin_range (K := K) g
  set E := adjoin K (Set.range g)
  have : Algebra.IsAlgebraic E Ω := Algebra.IsAlgebraic.tower_top (K := K) E
  set X : Matrix (Fin n) (Fin n) E :=
    Matrix.of fun i k ↦ ⟨x k i, subset_adjoin K _ ⟨some (i, k), rfl⟩⟩
  have hXx : (fun k ↦ algebraMap E Ω ∘ X.col k) = x := rfl
  have hXdet : X.det ≠ 0 := by
    have hXli : LinearIndependent E X.col :=
      linearIndependent_algebraMap_comp_iff.mp (hXx ▸ hx)
    exact ((Matrix.isUnit_iff_isUnit_det X).mp (linearIndependent_cols_iff_isUnit.mp hXli)).ne_zero
  set bE : E := ⟨b, subset_adjoin K _ ⟨none, rfl⟩⟩
  have hbE : bE ^ N = algebraMap K E b₀ := Subtype.ext (by simpa [bE] using hb)
  -- A place `w'` of `E` above `u₀`, and the absolute size `β` of `b` there.
  obtain ⟨w', hw'⟩ := FinitePlace.nonempty_placesOver E u₀
  have : w'.LiesOver u₀ := FinitePlace.mem_placesOver.mp hw'
  set deg := w'.localDegree K
  have hdeg : deg ≤ finrank K E := by
    rw [← FinitePlace.sum_localDegree (F := E) u₀]
    exact Finset.single_le_sum (f := fun w : FinitePlace E ↦ w.localDegree K)
      (fun _ _ ↦ Nat.zero_le _) (FinitePlace.mem_placesOverFinset.mpr this)
  have hdeg0 : 0 < deg := FinitePlace.localDegree_pos w'
  have hwb : w' bE ^ N = u₀ b₀ ^ deg := by
    rw [← map_pow, hbE, FinitePlace.apply_algebraMap w' u₀]
  set dE := finrank ℚ E
  have hdE : dE = finrank K E * dK := (Module.finrank_mul_finrank ℚ K E).symm.trans (mul_comm _ _)
  have hwb1 : 1 < w' bE := by
    by_contra! h
    have h1 : w' bE ^ N ≤ 1 := pow_le_one₀ (apply_nonneg _ _) h
    rw [hwb] at h1
    exact absurd h1 (not_le.mpr (one_lt_pow₀ hb₀ hdeg0.ne'))
  have hdE0 : (0 : ℝ) < dE := Nat.cast_pos.mpr finrank_pos
  set β := w' bE ^ ((dE : ℝ))⁻¹
  have hβ1 : 1 < β := Real.one_lt_rpow hwb1 (inv_pos.mpr hdE0)
  have hβε : β ≤ 1 + ε := by
    have hlog : Real.log β = deg * ℓ / (N * dE) := by
      rw [Real.log_rpow (by linarith), show Real.log (w' bE) = deg * ℓ / N by
        rw [eq_div_iff hNpos.ne', mul_comm, ← Real.log_pow, hwb, Real.log_pow]]
      field_simp
    have h : Real.log β ≤ ℓ / (N * dK) := by
      rw [hlog, div_le_div_iff₀ (mul_pos hNpos hdE0) (mul_pos hNpos hdK), hdE]
      push_cast
      have : (deg : ℝ) ≤ finrank K E := by exact_mod_cast hdeg
      have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ ℓ * (N * dK))
      nlinarith
    rw [← Real.exp_log (by linarith : 0 < β), ← Real.exp_log (by linarith : 0 < 1 + ε)]
    exact Real.exp_le_exp.mpr (h.trans hNℓ.le)
  -- The weights `a_k = b^{m_k}`, with absolute size `α_k = β^{m_k} ∈ [μ_k⁻¹, (1 + ε) μ_k⁻¹]`.
  have hβ0 : 0 < β := by linarith
  have hlβ : 0 < Real.log β := Real.log_pos hβ1
  set m : Fin n → ℤ := fun k ↦ ⌈-Real.log (μ k) / Real.log β⌉
  set a : Fin n → E := fun k ↦ bE ^ m k
  have hbE0 : bE ≠ 0 := fun h ↦ by
    rw [h, map_zero] at hwb1
    linarith
  have ha0 : ∀ k, a k ≠ 0 := fun k ↦ zpow_ne_zero _ hbE0
  set α : Fin n → ℝ := fun k ↦ β ^ (m k : ℝ)
  have hα : ∀ k, w' (a k) ^ ((dE : ℝ))⁻¹ = α k := fun k ↦ by
    rw [map_zpow₀, ← Real.rpow_intCast, ← Real.rpow_mul (apply_nonneg _ _), mul_comm,
      Real.rpow_mul (apply_nonneg _ _)]
  have hαlow : ∀ k, (μ k)⁻¹ ≤ α k := fun k ↦ by
    have h := Int.le_ceil (-Real.log (μ k) / Real.log β)
    rw [div_le_iff₀ hlβ] at h
    simp only [α]
    rw [Real.rpow_def_of_pos hβ0, ← Real.exp_log (inv_pos.mpr (hpos k)), Real.log_inv]
    exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact h)
  have hαup : ∀ k, α k ≤ (1 + ε) * (μ k)⁻¹ := fun k ↦ by
    have h := Int.ceil_lt_add_one (-Real.log (μ k) / Real.log β)
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ hlβ] at h
    calc α k = Real.exp (Real.log β * m k) := Real.rpow_def_of_pos hβ0 _
      _ ≤ Real.exp (Real.log β + -Real.log (μ k)) := Real.exp_le_exp.mpr (by
          rw [sub_mul, one_mul] at h
          linarith)
      _ = β * (μ k)⁻¹ := by rw [Real.exp_add, Real.exp_log hβ0, ← Real.log_inv, Real.exp_log
          (inv_pos.mpr (hpos k))]
      _ ≤ (1 + ε) * (μ k)⁻¹ := mul_le_mul_of_nonneg_right hβε (inv_pos.mpr (hpos k)).le
  have hmono : ∀ k l, k ≤ l → w' (a l) ≤ w' (a k) := fun k l hkl ↦ by
    simp only [a, map_zpow₀]
    refine zpow_le_zpow_right₀ hwb1.le (Int.ceil_mono ?_)
    have hμ : μ k ≤ μ l := A.absMinimum_mono (by simpa using hkl) (by simp)
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (hpos k) hμ)) hlβ.le
  -- The Iwasawa decomposition of `G = A_{w'} X` at `w'`, and the new component
  -- `N = diag(a) V A_{w'}`.
  set AE := A.baseChange E
  set Aw := AE.fin w'
  have hv : IsNonarchimedean w'.1 := fun a b ↦ FinitePlace.add_le w' a b
  obtain ⟨V, W, hVW, hV, hW, hT⟩ := (Aw * X).exists_integral_mul_isUpperTriangular hv
  have hVdet : w' V.det = 1 := apply_det_eq_one_of_mul_eq_one hv hVW hV hW
  set Nm := diagonal a * V * Aw
  have hNm : Nm.det ≠ 0 := by
    have hV0 : V.det ≠ 0 := fun h ↦ by simp [h] at hVdet
    simp only [Nm, det_mul, det_diagonal]
    exact mul_ne_zero (mul_ne_zero (prod_ne_zero_iff.mpr fun k _ ↦ ha0 k) hV0)
      (AE.fin_det_ne_zero w')
  set B := AE.modifyFin w' Nm hNm
  have hdetB : B.absDet = (∏ k, α k) * A.absDet := by
    have hAw0 : w' Aw.det ≠ 0 := (map_ne_zero _).mpr (AE.fin_det_ne_zero w')
    rw [absDet_modifyFin, absDet_baseChange]
    congr 1
    simp only [Nm, det_mul, det_diagonal, map_mul, map_prod, hVdet, mul_one]
    rw [show (AE.fin w').det = Aw.det from rfl, mul_div_cancel_right₀ _ hAw0,
      ← Real.finsetProd_rpow _ _ fun k _ ↦ apply_nonneg _ _]
    exact prod_congr rfl fun k _ ↦ hα k
  -- Every nonzero point has `H_B ≥ 1`.
  have hXΩ : (X.map (algebraMap E Ω)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero _).mpr hXdet
  have hB : ∀ z : Fin n → Ω, z ≠ 0 → 1 ≤ B.absMulHeight z := by
    intro z hz
    set bs := basisOfLinearIndependentOfCardEqFinrank hx (by simp)
    have hbs : ⇑bs = x := coe_basisOfLinearIndependentOfCardEqFinrank _ _
    set y := bs.equivFun z
    have hzy : z = ∑ k, y k • x k := by
      rw [← hbs]
      exact (bs.sum_equivFun z).symm
    have hzX : X.map (algebraMap E Ω) *ᵥ y = z := by
      rw [hzy]
      funext j
      simp only [mulVec, dotProduct, Matrix.map_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      exact sum_congr rfl fun k _ ↦ mul_comm _ _
    have hy : y ≠ 0 := fun h ↦ hz (by rw [hzy, h]; simp)
    have hne : (univ.filter fun k ↦ y k ≠ 0).Nonempty := by
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hy
      exact ⟨k, by simpa using hk⟩
    set i := (univ.filter fun k ↦ y k ≠ 0).max' hne
    have hi : y i ≠ 0 := (mem_filter.mp (max'_mem _ hne)).2
    have hgt : ∀ k, i < k → y k = 0 := fun k hk ↦ by
      by_contra h
      exact absurd (le_max' _ k (by simpa using h)) (not_le.mpr hk)
    have hzspan : z ∉ Submodule.span Ω (x '' {k | k < i}) := by
      rw [← hbs, Basis.mem_span_image]
      intro h
      have hmem : i ∈ (bs.repr z).support := by
        rw [Finsupp.mem_support_iff, ← Basis.equivFun_apply]
        exact hi
      exact lt_irrefl i (by simpa using h hmem)
    have hHA : μ i ≤ A.absMulHeight z :=
      A.absMinimum_le_absMulHeight_of_notMem_span hcard hgap hx hxε hzspan
    have hmod := AE.le_absMulHeight_modifyFin w' Nm hNm hz (apply_nonneg w' (a i)) ?_
    · rw [absMulHeight_baseChange, hα i] at hmod
      calc (1 : ℝ) = (μ i)⁻¹ * μ i := (inv_mul_cancel₀ (hpos i).ne').symm
        _ ≤ α i * A.absMulHeight z :=
          mul_le_mul (hαlow i) hHA (hpos i).le (Real.rpow_nonneg hβ0.le _)
        _ ≤ B.absMulHeight z := hmod
    -- The local estimate at a place `w` above `w'`, in a field of definition `F` of `z`.
    intro F _ yF hyF w hw
    have : w.LiesOver w' := FinitePlace.liesOver_iff_eq_under.mpr hw.symm
    set e := algebraMap E F
    have hwe : ∀ t : E, w (e t) = w' t ^ w.localDegree E := fun t ↦
      FinitePlace.apply_algebraMap w w' t
    have hwn : IsNonarchimedean w.1 := fun a b ↦ FinitePlace.add_le w a b
    set XF := X.map e
    have hXF : XF.det ≠ 0 := by
      rw [show XF = e.mapMatrix X from rfl, ← RingHom.map_det]
      exact (map_ne_zero _).mpr hXdet
    set cF := XF⁻¹ *ᵥ yF
    have hyc : XF *ᵥ cF = yF := by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hXF), one_mulVec]
    have hc0 : ∀ j, i < j → cF j = 0 := by
      have hmap : X.map (algebraMap E Ω) *ᵥ (algebraMap F Ω ∘ cF) = z := by
        have h : algebraMap F Ω ∘ (XF *ᵥ cF) = algebraMap F Ω ∘ yF := by rw [hyc]
        rw [show algebraMap F Ω ∘ yF = z from funext hyF] at h
        rw [← h]
        funext j
        rw [Function.comp_apply, RingHom.map_mulVec, Matrix.map_map]
        rfl
      have hinj : algebraMap F Ω ∘ cF = y := by
        rw [← hzX] at hmap
        have := congrArg ((X.map (algebraMap E Ω))⁻¹ *ᵥ ·) hmap
        simpa [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hXΩ)] using this
      intro j hj
      have h := congrFun hinj j
      rw [Function.comp_apply, hgt j hj] at h
      exact (map_eq_zero_iff _ (algebraMap F Ω).injective).mp h
    -- `N y = diag(a) V (A_{w'} y)` and `V (A_{w'} y) = T c` vanishes beyond `i`.
    have hBfin : (AE.modifyFin w' Nm hNm).fin (w.under E) = Nm := by
      rw [modifyFin_fin]
      simp [hw]
    have hAfin : AE.fin (w.under E) = Aw := by rw [hw]
    rw [finFactor, finFactor, hBfin, hAfin]
    set u := V.map e *ᵥ (Aw.map e *ᵥ yF)
    have hNu : Nm.map e *ᵥ yF = diagonal (e ∘ a) *ᵥ u := by
      simp only [u, Nm, Matrix.map_mul, mulVec_mulVec, diagonal_map (map_zero e)]
      rw [Matrix.mul_assoc]
      rfl
    have hu : ∀ j, i < j → u j = 0 := by
      intro j hj
      have hT' : u = (V * (Aw * X)).map e *ᵥ cF := by
        simp only [u, Matrix.map_mul, mulVec_mulVec, ← hyc, XF, Matrix.mul_assoc]
      rw [hT']
      simp only [mulVec, dotProduct]
      refine sum_eq_zero fun l _ ↦ ?_
      rcases lt_or_ge l j with hlj | hjl
      · rw [Matrix.map_apply, hT hlj, map_zero, zero_mul]
      · rw [hc0 l (lt_of_lt_of_le hj hjl), mul_zero]
    have hVint : ∀ p q, w (V.map e p q) ≤ 1 := fun p q ↦ by
      rw [Matrix.map_apply, hwe]
      exact pow_le_one₀ (apply_nonneg _ _) (hV p q)
    have hWint : ∀ p q, w (W.map e p q) ≤ 1 := fun p q ↦ by
      rw [Matrix.map_apply, hwe]
      exact pow_le_one₀ (apply_nonneg _ _) (hW p q)
    have hWV : W.map e * V.map e = 1 := by
      rw [← Matrix.map_mul, mul_eq_one_comm.mp hVW, Matrix.map_one _ (map_zero e) (map_one e)]
    have hiso : ⨆ j, w ((V.map e *ᵥ (Aw.map e *ᵥ yF)) j) = ⨆ j, w ((Aw.map e *ᵥ yF) j) :=
      iSup_mulVec_eq_of_mul_eq_one hwn hWV hVint hWint (Aw.map e *ᵥ yF)
    rw [hNu, ← hwe, ← hiso]
    refine mul_iSup_le_iSup_diagonal_mulVec (w := w.1) (a := e ∘ a) (u := u) (fun j hj ↦ ?_) hu
    change w (e (a i)) ≤ w (e (a j))
    rw [hwe, hwe]
    exact pow_le_pow_left₀ (apply_nonneg _ _) (hmono j i hj) _
  have hμB : 1 ≤ B.absMinimum Ω 1 :=
    le_csInf (B.absMinimumSet_nonempty (by simp; omega)) fun ν ⟨z, hz, hzν⟩ ↦
      (hB _ (hz.ne_zero 0)).trans (hzν 0)
  -- RT96 Prop. 6.2 for `B`.
  have h62 := B.absMinimum_one_pow_le (Ω := Ω) hn
  rw [hdetB] at h62
  have key := (one_le_pow₀ hμB).trans h62
  have hP : 0 < ∏ k, μ k := prod_pos fun k _ ↦ hpos k
  have hα_le : ∏ k, α k ≤ (1 + ε) ^ n * (∏ k, μ k)⁻¹ := by
    calc ∏ k, α k ≤ ∏ k : Fin n, ((1 + ε) * (μ k)⁻¹) :=
          Finset.prod_le_prod₀ (fun k _ ↦ Real.rpow_nonneg hβ0.le _) fun k _ ↦ hαup k
      _ = (1 + ε) ^ n * (∏ k, μ k)⁻¹ := by
          rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_inv_distrib]
  have key' : 1 ≤ √2 ^ (n * (n - 1)) * ((1 + ε) ^ n * (∏ k, μ k)⁻¹ * A.absDet) :=
    key.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hα_le A.absDet_pos.le)
      (by positivity))
  calc ∏ k, μ k = (∏ k, μ k) * 1 := (mul_one _).symm
    _ ≤ (∏ k, μ k) * (√2 ^ (n * (n - 1)) * ((1 + ε) ^ n * (∏ k, μ k)⁻¹ * A.absDet)) := by
        gcongr
    _ = (1 + ε) ^ n * (√2 ^ (n * (n - 1)) * A.absDet) := by field_simp

/-- **The absolute Minkowski theorem**, upper bound (RT96 Thm 6.3), through RT's finite auxiliary
place: `μ₁(A) ⋯ μₙ(A) ≤ √2^{n(n-1)} |det A|_𝔸`. The same statement as `prod_absMinimum_le`
(complex auxiliary place); here `ε → 0` in `prod_absMinimum_le_one_add_pow_mul`. -/
theorem prod_absMinimum_le_of_finitePlace {n : ℕ} (hn : 0 < n) (A : Twist K (Fin n)) :
    ∏ i : Fin n, A.absMinimum Ω (i + 1) ≤ √2 ^ (n * (n - 1)) * A.absDet := by
  have hc : Continuous fun ε : ℝ ↦ (1 + ε) ^ n * (√2 ^ (n * (n - 1)) * A.absDet) := by fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [add_zero, one_pow, one_mul] at ht
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε ↦
    prod_absMinimum_le_one_add_pow_mul hn A hε)

end UpperFinite

end NumberField.Twist

end
end IntervalSource13
