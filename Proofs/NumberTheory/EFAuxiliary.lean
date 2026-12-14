import Proofs.NumberTheory.EFTwists
import Proofs.NumberTheory.EFMinima
import Proofs.NumberTheory.SubspaceTheorem
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Sym.Card
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.UniformOn

/-!
Adapted for Lean 4.36 from rwst/Subspace-Theorems at commit
30cdebcd87e4d990b3f08e1b3828b3bda7883c06. See Subspace-LICENSE.txt.
The original copyright and authorship are recorded at each source
boundary. The port reuses the local qualitative development, groups
imports and encloses the source files in individual Lean sections.
-/

-- Upstream file QuantitativeSubspace/FormMinkowski.lean
section IntervalSource14
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.



/-!
# Absolute Minkowski for twisted heights from systems of forms

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, Prop. 9.2, which is J.-H. Evertse and H. P. Schlickewei,
*A quantitative version of the Absolute Subspace Theorem*, J. reine angew. Math. **548** (2002),
21–127, Prop. 7.1 and Cor. 7.2: for a system `L` of forms in `n` variables over `K` and weights
`A_iv`, the successive infima of `H_{L,A}` on `Ωⁿ` (`Ω` algebraically closed) satisfy

```text
n^{-n/2} Δ_L / ∏_v ∏_i A_iv ≤ λ₁ ⋯ λₙ ≤ 2^{n(n-1)/2} Δ_L / ∏_v ∏_i A_iv,
```

and for EF13's weights `Q ^ c_iv` the product of the weights is `Q ^ α`, `α = Σ_v Σ_i c_iv`.

## Proof

ES02's. When every finite weight is a value `A_iv = ‖α_iv‖_v` (ES02 (7.4)), the system is a
`NumberField.Twist` (`FormSystem.toTwist`): `diag(1/A_iv) L^{(v)}` through each complex embedding,
`diag(1/α_iv) L^{(v)}` at the finitely many finite places where something is not integral or a
weight is not `1`, and the identity elsewhere. Its height is between `H_{L,A}` and
`n^{1/2} H_{L,A}` (max norm against ℓ² norm, ES02 (7.8)), its determinant is `Δ_L / ∏ A_iv`, and
RT96 Thm 6.3 (`Twist.absDet_le_prod_absMinimum`, `Twist.prod_absMinimum_le`, milestone Q2.2e)
gives Prop. 7.1. For real weights (Cor. 7.2), fix `β_v` with `|β_v|_v > 1` at the finitely many
places where `a ≠ 1`, round `log A_iv / log |β_v|_v` to `k_iv / N`, and pass to `E = K(β_v^{1/N})`
with the weights `|β_v^{k_iv / N}|`: by `FormSystem.baseChange`, the monotonicity of the height in
the weights and EF13 Lemma 7.2, heights and weight products change by at most
`(1 + ε) ^ {s / [K:ℚ]}`. Then `ε → 0`.

## Main definitions

* `NumberField.FormWeight.absProd`: `∏_v ∏_i A_iv`.
* `NumberField.FormSystem.baseChange`, `NumberField.FormWeight.baseChange`: the system and weights
  over an extension, with the same height (`absMulHeight_baseChange`) and `Δ_L`
  (`absDet_baseChange`).
* `NumberField.FormWeight.scale`: weights rescaled place by place at the finite places.
* `NumberField.FormSystem.toTwist`: the twist of a system with weights `‖α_iv‖_v`.

## Main results

* `NumberField.FormSystem.prod_successiveInf_le`, `NumberField.FormSystem.le_prod_successiveInf`:
  ES02 Cor. 7.2.
* `NumberField.FormSystem.prod_successiveInf_weight_le`,
  `NumberField.FormSystem.le_prod_successiveInf_weight`: EF13 Prop. 9.2.
* `NumberField.FormSystem.prod_successiveInf_le_of_eq_apply`,
  `NumberField.FormSystem.le_prod_successiveInf_of_eq_apply`: ES02 Prop. 7.1.
* `NumberField.FormSystem.exists_eq_apply_weight`: the approximation of ES02 (7.11)–(7.17).
* `NumberField.FormWeight.absProd_weight`: `∏_v ∏_i Q ^ c_iv = Q ^ α`.

This is milestone Q2.4c of `QuantitativeSubspace/README.md`.
-/



open Finset Function Module Matrix IsDedekindDomain

namespace NumberField

/-- A finite product of nonnegative reals is monotone in the factors. -/
private theorem finprod_le_finprod_of_nonneg {α : Type*} {f g : α → ℝ}
    (hf : f.HasFiniteMulSupport) (hg : g.HasFiniteMulSupport) (h0 : ∀ v, 0 ≤ f v)
    (hle : ∀ v, f v ≤ g v) : ∏ᶠ v, f v ≤ ∏ᶠ v, g v := by
  classical
  have hS := Set.Finite.union hf hg
  rw [finprod_eq_prod_of_mulSupport_subset f (s := hS.toFinset)
      (by rw [Set.Finite.coe_toFinset]; exact Set.subset_union_left),
    finprod_eq_prod_of_mulSupport_subset g (s := hS.toFinset)
      (by rw [Set.Finite.coe_toFinset]; exact Set.subset_union_right)]
  exact Finset.prod_le_prod₀ (fun v _ ↦ h0 v) fun v _ ↦ hle v

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι]

/-! ### The product of the weights -/

namespace FormWeight

variable (a : FormWeight K ι)

theorem hasFiniteMulSupport_prod_fin : (fun v ↦ ∏ i, a.fin v i).HasFiniteMulSupport :=
  a.finite_setOf_fin_ne_one.subset fun v hv h ↦ hv <| by
    change ∏ i, a.fin v i = 1
    rw [h]
    simp

/-- The product of all weights, relative to `K`: `∏_v ∏_i a_iv` in the relative
normalization. -/
noncomputable def mulProd : ℝ :=
  (∏ v : InfinitePlace K, (∏ i, a.arch v i) ^ v.mult) * ∏ᶠ v : FinitePlace K, ∏ i, a.fin v i

/-- **The product of all weights**, `∏_v ∏_i A_iv`; for EF13's weights `Q ^ c_iv` it is
`Q ^ {Σ_v Σ_i c_iv}` (`FormExponent.absProd_weight`). -/
noncomputable def absProd : ℝ :=
  a.mulProd ^ ((finrank ℚ K : ℝ))⁻¹

theorem mulProd_pos : 0 < a.mulProd := by
  refine mul_pos (Finset.prod_pos fun v _ ↦ pow_pos (Finset.prod_pos fun i _ ↦
    a.arch_pos v i) _) ?_
  rw [finprod_eq_prod _ a.hasFiniteMulSupport_prod_fin]
  exact Finset.prod_pos fun v _ ↦ Finset.prod_pos fun i _ ↦ a.fin_pos v i

theorem absProd_pos : 0 < a.absProd :=
  Real.rpow_pos_of_pos a.mulProd_pos _

/-- The product of the weights is monotone in the weights. -/
theorem mulProd_le_of_le {b : FormWeight K ι} (harch : ∀ v i, a.arch v i ≤ b.arch v i)
    (hfin : ∀ v i, a.fin v i ≤ b.fin v i) : a.mulProd ≤ b.mulProd := by
  refine mul_le_mul (Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (Finset.prod_nonneg fun i _ ↦
    (a.arch_pos v i).le) _) fun v _ ↦ pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦
    (a.arch_pos v i).le) (Finset.prod_le_prod₀ (fun i _ ↦ (a.arch_pos v i).le)
    fun i _ ↦ harch v i) _) (finprod_le_finprod_of_nonneg a.hasFiniteMulSupport_prod_fin
    b.hasFiniteMulSupport_prod_fin (fun v ↦ Finset.prod_nonneg fun i _ ↦ (a.fin_pos v i).le)
    fun v ↦ Finset.prod_le_prod₀ (fun i _ ↦ (a.fin_pos v i).le) fun i _ ↦ hfin v i) ?_ ?_
  · rw [finprod_eq_prod _ a.hasFiniteMulSupport_prod_fin]
    exact Finset.prod_nonneg fun v _ ↦ Finset.prod_nonneg fun i _ ↦ (a.fin_pos v i).le
  · exact Finset.prod_nonneg fun v _ ↦ pow_nonneg (Finset.prod_nonneg fun i _ ↦
      (b.arch_pos v i).le) _

theorem absProd_le_of_le {b : FormWeight K ι} (harch : ∀ v i, a.arch v i ≤ b.arch v i)
    (hfin : ∀ v i, a.fin v i ≤ b.fin v i) : a.absProd ≤ b.absProd :=
  Real.rpow_le_rpow a.mulProd_pos.le (a.mulProd_le_of_le harch hfin) (by positivity)

/-- **Rescaling the finite weights place by place** multiplies the product of the weights by the
`n`-th power of the product of the factors. -/
theorem mulProd_of_scale {b : FormWeight K ι} {r : FinitePlace K → ℝ}
    (hrf : r.HasFiniteMulSupport) (harch : ∀ v i, b.arch v i = a.arch v i)
    (hfin : ∀ v i, b.fin v i = a.fin v i * r v) :
    b.mulProd = a.mulProd * (∏ᶠ v, r v) ^ Fintype.card ι := by
  classical
  have hS := Set.Finite.union a.hasFiniteMulSupport_prod_fin hrf
  have hb : (fun v ↦ ∏ i, b.fin v i).mulSupport ⊆ hS.toFinset := fun v hv ↦ by
    rw [Set.Finite.coe_toFinset]
    by_contra hcon
    simp only [Set.mem_union, mem_mulSupport, not_or, not_not] at hcon
    exact hv (by simp_rw [hfin, Finset.prod_mul_distrib, hcon.2, hcon.1]; simp)
  rw [mulProd, mulProd, finprod_eq_prod_of_mulSupport_subset _ hb,
    finprod_eq_prod_of_mulSupport_subset _ (s := hS.toFinset)
      (by rw [Set.Finite.coe_toFinset]; exact Set.subset_union_left),
    finprod_eq_prod_of_mulSupport_subset _ (s := hS.toFinset)
      (by rw [Set.Finite.coe_toFinset]; exact Set.subset_union_right)]
  simp_rw [harch, hfin, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Finset.prod_pow]
  ring

end FormWeight

namespace FormExponent

variable (c : FormExponent K ι)

/-- EF13's `α = Σ_v Σ_i c_iv` (Prop. 9.2). -/
noncomputable def sum : ℝ :=
  ∑ v, ∑ i, c.arch v i + ∑ᶠ v, ∑ i, c.fin v i

/-- **The product of EF13's weights**: `∏_v ∏_i Q ^ c_iv = Q ^ α`. -/
theorem absProd_weight {Q : ℝ} (hQ : 0 < Q) : (c.weight hQ).absProd = Q ^ c.sum := by
  have hdK : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have hsupp : (fun v ↦ ∑ i, c.fin v i).support ⊆ c.finite_setOf_fin_ne_zero.toFinset := by
    intro v hv
    rw [Set.Finite.coe_toFinset]
    exact fun h ↦ hv (by simp [h])
  have hv : ∀ v : InfinitePlace K, (∏ i, (c.weight hQ).arch v i) ^ v.mult =
      Q ^ ((∑ i, c.arch v i) * finrank ℚ K) := fun v ↦ by
    have hm : (v.mult : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr v.mult_ne_zero
    simp only [weight]
    rw [← Real.rpow_sum_of_pos hQ, ← Real.rpow_mul_natCast hQ.le, ← Finset.sum_div,
      ← Finset.sum_mul, div_mul_cancel₀ _ hm]
  have hA : ∏ v : InfinitePlace K, (∏ i, (c.weight hQ).arch v i) ^ v.mult =
      Q ^ ((∑ v, ∑ i, c.arch v i) * finrank ℚ K) := by
    rw [Finset.prod_congr rfl fun v _ ↦ hv v, ← Real.rpow_sum_of_pos hQ, Finset.sum_mul]
  have hB : ∏ᶠ v : FinitePlace K, ∏ i, (c.weight hQ).fin v i =
      Q ^ ((∑ᶠ v, ∑ i, c.fin v i) * finrank ℚ K) := by
    simp only [weight]
    simp_rw [← Real.rpow_sum_of_pos hQ, ← Finset.sum_mul]
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := c.finite_setOf_fin_ne_zero.toFinset)
        (fun v hv ↦ hsupp fun h ↦ hv (by simp [h])),
      finsum_eq_sum_of_support_subset _ hsupp, ← Real.rpow_sum_of_pos hQ, Finset.sum_mul]
  rw [FormWeight.absProd, FormWeight.mulProd, hA, hB, ← Real.rpow_add hQ, ← Real.rpow_mul hQ.le,
    ← add_mul, mul_inv_cancel_right₀ hdK]
  rfl

end FormExponent

/-! ### Base change to an extension -/

section BaseChange

variable (E : Type*) [Field E] [NumberField E] [Algebra K E]

omit [Fintype ι] in
theorem _root_.Matrix.det_map_algebraMap [Fintype ι] [DecidableEq ι] {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (M : Matrix ι ι R) :
    (M.map (algebraMap R S)).det = algebraMap R S M.det :=
  (RingHom.map_det _ _).symm

/-- **The system of forms over an extension** `E`: at a place of `E`, the forms at the place of
`K` below it. -/
noncomputable def FormSystem.baseChange [DecidableEq ι] (L : FormSystem K ι) : FormSystem E ι where
  arch w := (L.arch (w.comap (algebraMap K E))).map (algebraMap K E)
  arch_det_ne_zero w := by
    rw [det_map_algebraMap]
    exact (map_ne_zero _).mpr (L.arch_det_ne_zero _)
  fin w := (L.fin (w.under K)).map (algebraMap K E)
  fin_det_ne_zero w := by
    rw [det_map_algebraMap]
    exact (map_ne_zero _).mpr (L.fin_det_ne_zero _)
  finite_range_fin := (L.finite_range_fin.image fun M ↦ M.map (algebraMap K E)).subset <| by
    rintro _ ⟨w, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, rfl⟩

/-- **The weights over an extension** `E`: `a_iv` at an infinite place of `E` above `v`, and
`a_iv ^ (local degree)` at a finite one, so that the height does not change
(`FormSystem.absMulHeight_baseChange`). -/
noncomputable def FormWeight.baseChange (a : FormWeight K ι) : FormWeight E ι where
  arch w i := a.arch (w.comap (algebraMap K E)) i
  arch_pos _ _ := a.arch_pos _ _
  fin w i := a.fin (w.under K) i ^ w.localDegree K
  fin_pos _ _ := pow_pos (a.fin_pos _ _) _
  finite_setOf_fin_ne_one := by
    refine (a.finite_setOf_fin_ne_one.biUnion fun v _ ↦ FinitePlace.finite_placesOver E v).subset
      fun w hw ↦ Set.mem_biUnion (x := w.under K) (fun h ↦ hw ?_)
        (FinitePlace.mem_placesOver.mpr (FinitePlace.liesOver_under (K := K) w))
    funext i
    simp [h]

namespace FormSystem

variable [DecidableEq ι] {E} (L : FormSystem K ι) (a : FormWeight K ι)
variable {F : Type*} [Field F] [NumberField F] [Algebra K F] [Algebra E F] [IsScalarTower K E F]

/-- **Base change does not change the relative height.** -/
theorem mulHeight_baseChange (x : ι → F) :
    (L.baseChange E).mulHeight (a.baseChange E) x = L.mulHeight a x := by
  rw [mulHeight, mulHeight]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    have hc : (w.comap (algebraMap E F)).comap (algebraMap K E) = w.comap (algebraMap K F) := by
      rw [← InfinitePlace.comap_comp, ← IsScalarTower.algebraMap_eq]
    simp only [archFactor, baseChange, FormWeight.baseChange, hc, Matrix.map_map,
      ← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
  · refine finprod_congr fun w ↦ ?_
    simp only [finFactor, baseChange, FormWeight.baseChange, FinitePlace.under_under,
      Matrix.map_map, ← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq, ← pow_mul,
      Nat.mul_comm _ (w.localDegree E), ← FinitePlace.localDegree_tower]

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra E Ω] [IsScalarTower K E Ω]
  [Algebra.IsAlgebraic K Ω] [Algebra.IsAlgebraic E Ω]

/-- **Base change does not change the absolute height.** -/
theorem absMulHeight_baseChange (x : ι → Ω) :
    (L.baseChange E).absMulHeight (a.baseChange E) x = L.absMulHeight a x := by
  have := Twist.numberField_adjoin_range (K := E) x
  set G := IntermediateField.adjoin E (Set.range x)
  have : IsScalarTower K G Ω := IsScalarTower.of_algebraMap_eq (congrFun rfl)
  let y : ι → G := fun i ↦ ⟨x i, IntermediateField.subset_adjoin E _ ⟨i, rfl⟩⟩
  have h := L.absMulHeight_algHom a (IsScalarTower.toAlgHom K G Ω) y
  rw [show (⇑(IsScalarTower.toAlgHom K G Ω) ∘ y) = x from rfl] at h
  rw [h, absMulHeight, mulHeight_baseChange]

/-- Base change raises the relative determinant to the `[E : K]`-th power. -/
theorem mulDet_baseChange : (L.baseChange E).mulDet = L.mulDet ^ finrank K E := by
  rw [mulDet, mulDet, mul_pow]
  congr 1
  · refine prod_infinitePlace_pow_mult_eq _ _ fun φ ↦ ?_
    simp only [baseChange, InfinitePlace.comap_mk, det_map_algebraMap]
    rfl
  · simp only [baseChange, det_map_algebraMap]
    rw [finprod_congr fun w : FinitePlace E ↦ FinitePlace.apply_algebraMap w (w.under K) _]
    exact FinitePlace.finprod_under_pow_localDegree _ L.hasFiniteMulSupport_det_fin

/-- **Base change does not change `Δ_L`.** -/
theorem absDet_baseChange : (L.baseChange E).absDet = L.absDet := by
  rw [absDet, absDet, mulDet_baseChange, rpow_finrank_inv L.mulDet_pos]

end FormSystem

namespace FormWeight

variable {E} (a : FormWeight K ι)

theorem mulProd_baseChange : (a.baseChange E).mulProd = a.mulProd ^ finrank K E := by
  rw [mulProd, mulProd, mul_pow]
  congr 1
  · refine prod_infinitePlace_pow_mult_eq _ _ fun φ ↦ ?_
    simp only [baseChange, InfinitePlace.comap_mk]
  · simp only [baseChange, Finset.prod_pow]
    exact FinitePlace.finprod_under_pow_localDegree _ a.hasFiniteMulSupport_prod_fin

theorem absProd_baseChange : (a.baseChange E).absProd = a.absProd := by
  rw [absProd, absProd, mulProd_baseChange, FormSystem.rpow_finrank_inv a.mulProd_pos]

end FormWeight

end BaseChange

/-! ### Monotonicity in the weights -/

namespace FormSystem

variable [DecidableEq ι] (L : FormSystem K ι) {a b : FormWeight K ι}
variable {E : Type*} [Field E] [NumberField E] [Algebra K E]

/-- **Larger weights give a smaller height.** -/
theorem mulHeight_le_of_le (harch : ∀ v i, a.arch v i ≤ b.arch v i)
    (hfin : ∀ v i, a.fin v i ≤ b.fin v i) (x : ι → E) : L.mulHeight b x ≤ L.mulHeight a x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have harch' : ∀ w, L.archFactor b w x ≤ L.archFactor a w x := fun w ↦
    ciSup_mono (Finite.bddAbove_range _) fun i ↦
      div_le_div_of_nonneg_left (apply_nonneg _ _) (a.arch_pos _ i) (harch _ i)
  have hfin' : ∀ w, L.finFactor b w x ≤ L.finFactor a w x := fun w ↦
    ciSup_mono (Finite.bddAbove_range _) fun i ↦
      div_le_div_of_nonneg_left (apply_nonneg _ _) (pow_pos (a.fin_pos _ i) _)
        (pow_le_pow_left₀ (a.fin_pos _ i).le (hfin _ i) _)
  refine mul_le_mul (Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (L.archFactor_nonneg b w x) _)
    fun w _ ↦ pow_le_pow_left₀ (L.archFactor_nonneg b w x) (harch' w) _)
    (finprod_le_finprod_of_nonneg (L.hasFiniteMulSupport_finFactor b hx)
      (L.hasFiniteMulSupport_finFactor a hx) (fun w ↦ L.finFactor_nonneg b w x) hfin') ?_ ?_
  · rw [finprod_eq_prod _ (L.hasFiniteMulSupport_finFactor b hx)]
    exact Finset.prod_nonneg fun w _ ↦ L.finFactor_nonneg b w x
  · exact Finset.prod_nonneg fun w _ ↦ pow_nonneg (L.archFactor_nonneg a w x) _

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

theorem absMulHeight_le_of_le (harch : ∀ v i, a.arch v i ≤ b.arch v i)
    (hfin : ∀ v i, a.fin v i ≤ b.fin v i) (x : ι → Ω) :
    L.absMulHeight b x ≤ L.absMulHeight a x := by
  have := Twist.numberField_adjoin_range (K := K) x
  exact Real.rpow_le_rpow (L.mulHeight_nonneg b _) (L.mulHeight_le_of_le harch hfin _)
    (by positivity)

end FormSystem

/-! ### The max norm against the ℓ² norm -/

theorem iSup_norm_le_norm_toLp {κ : Type*} [Fintype κ] (u : κ → ℂ) :
    ⨆ i, ‖u i‖ ≤ ‖(WithLp.toLp 2 u : EuclideanSpace ℂ κ)‖ := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  exact ciSup_le fun i ↦ PiLp.norm_apply_le (WithLp.toLp 2 u : EuclideanSpace ℂ κ) i

theorem norm_toLp_le_sqrt_card_mul_iSup {κ : Type*} [Fintype κ] (u : κ → ℂ) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℂ κ)‖ ≤ √(Fintype.card κ) * ⨆ i, ‖u i‖ := by
  have hM : 0 ≤ ⨆ i, ‖u i‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hM, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖(WithLp.toLp 2 u : EuclideanSpace ℂ κ) i‖ ^ 2 ≤ ∑ _i : κ, (⨆ i, ‖u i‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
          (Finite.le_ciSup_of_le (f := fun i ↦ ‖u i‖) i le_rfl) 2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### Rational weights: a twist (ES02 Prop. 7.1) -/

omit [Fintype ι] in
theorem FormWeight.ne_zero_of_eq_apply {a : FormWeight K ι} {α : FinitePlace K → ι → K}
    (hα : ∀ v i, a.fin v i = v (α v i)) (v : FinitePlace K) (i : ι) : α v i ≠ 0 := fun h ↦
  (a.fin_pos v i).ne' (by rw [hα, h, map_zero])

namespace FormSystem

variable [DecidableEq ι] (L : FormSystem K ι) (a : FormWeight K ι)

/-- The finite places where the weights are not `1` or some form at that place is not integral
with integral inverse. Off them, the factor of the height is the plain max norm. -/
def badPlaces : Set (FinitePlace K) :=
  {v | a.fin v ≠ 1} ∪ {v | ∃ i j, 1 < v (L.fin v i j) ∨ 1 < v ((L.fin v)⁻¹ i j)}

private theorem finite_setOf_one_lt (z : K) : {v : FinitePlace K | 1 < v z}.Finite := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact Set.finite_empty.subset fun v (hv : 1 < v 0) ↦ by rw [map_zero] at hv; linarith
  · exact (FinitePlace.hasFiniteMulSupport hz).subset fun v hv ↦ ne_of_gt hv

theorem finite_badPlaces : (L.badPlaces a).Finite := by
  refine a.finite_setOf_fin_ne_one.union ?_
  have : Finite (Set.range L.fin) := L.finite_range_fin
  refine (Set.finite_iUnion fun M : Set.range L.fin ↦ Set.finite_iUnion fun i ↦
    Set.finite_iUnion fun j ↦ (finite_setOf_one_lt (M.1 i j)).union
      (finite_setOf_one_lt (M.1⁻¹ i j))).subset fun v ⟨i, j, hv⟩ ↦ ?_
  exact Set.mem_iUnion.mpr ⟨⟨_, v, rfl⟩, Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hv⟩⟩⟩

variable {α : FinitePlace K → ι → K} (hα : ∀ v i, a.fin v i = v (α v i))
include hα

open scoped Classical in
/-- **The twist of a system with weights `a_iv = v(α_iv)`** (ES02 (7.4)): `diag(1/a_iv) L^{(v)}`
read through each complex embedding, `diag(1/α_iv) L^{(v)}` at the finitely many bad finite
places, and the identity elsewhere. -/
noncomputable def toTwist : Twist K ι where
  arch φ := diagonal (fun i ↦ (((a.arch (InfinitePlace.mk φ) i)⁻¹ : ℝ) : ℂ)) *
    (L.arch (InfinitePlace.mk φ)).map φ
  arch_det_ne_zero φ := by
    rw [det_mul, det_diagonal, show (L.arch (InfinitePlace.mk φ)).map φ =
      φ.mapMatrix (L.arch (InfinitePlace.mk φ)) from rfl, ← RingHom.map_det]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
      ((map_ne_zero _).mpr (L.arch_det_ne_zero _))
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (a.arch_pos _ i).ne')
  arch_conjugate φ := by
    rw [InfinitePlace.mk_conjugate_eq]
    ext i j
    simp [diagonal_mul, ComplexEmbedding.conjugate_coe_eq]
  fin v := if v ∈ L.badPlaces a then diagonal (fun i ↦ (α v i)⁻¹) * L.fin v else 1
  fin_det_ne_zero v := by
    split_ifs
    · rw [det_mul, det_diagonal]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦
        inv_ne_zero (FormWeight.ne_zero_of_eq_apply hα v i)) (L.fin_det_ne_zero v)
    · simp
  finite_setOf_fin_ne_one := (L.finite_badPlaces a).subset fun v hv ↦ by
    by_contra h
    exact hv (by simp [h])

end FormSystem

namespace FormSystem

variable [DecidableEq ι] (L : FormSystem K ι) (a : FormWeight K ι)
  {α : FinitePlace K → ι → K} (hα : ∀ v i, a.fin v i = v (α v i))
include hα

theorem toTwist_arch (φ : K →+* ℂ) : (L.toTwist a hα).arch φ =
    diagonal (fun i ↦ (((a.arch (InfinitePlace.mk φ) i)⁻¹ : ℝ) : ℂ)) *
      (L.arch (InfinitePlace.mk φ)).map φ :=
  rfl

theorem toTwist_fin_of_mem {v : FinitePlace K} (hv : v ∈ L.badPlaces a) :
    (L.toTwist a hα).fin v = diagonal (fun i ↦ (α v i)⁻¹) * L.fin v := by
  simp [toTwist, hv]

theorem toTwist_fin_of_notMem {v : FinitePlace K} (hv : v ∉ L.badPlaces a) :
    (L.toTwist a hα).fin v = 1 := by
  simp [toTwist, hv]

omit hα in
theorem fin_eq_one_of_notMem {v : FinitePlace K} (hv : v ∉ L.badPlaces a) : a.fin v = 1 := by
  by_contra h
  exact hv (Or.inl h)

omit hα in
theorem apply_le_one_of_notMem {v : FinitePlace K} (hv : v ∉ L.badPlaces a) (i j : ι) :
    v (L.fin v i j) ≤ 1 ∧ v ((L.fin v)⁻¹ i j) ≤ 1 := by
  by_contra h
  rw [not_and_or, not_le, not_le] at h
  exact hv (Or.inr ⟨i, j, h⟩)

variable {F : Type*} [Field F] [NumberField F] [Algebra K F]

/-- At a finite place the twist and the system have the same factor. -/
theorem finFactor_toTwist (w : FinitePlace F) (x : ι → F) :
    (L.toTwist a hα).finFactor w x = L.finFactor a w x := by
  rw [Twist.finFactor, finFactor]
  by_cases hv : w.under K ∈ L.badPlaces a
  · rw [L.toTwist_fin_of_mem a hα hv]
    refine iSup_congr fun i ↦ ?_
    rw [Matrix.map_mul, diagonal_map (map_zero _), ← mulVec_mulVec, mulVec_diagonal, map_mul,
      map_inv₀, map_inv₀, FinitePlace.apply_algebraMap w (w.under K), ← hα, inv_mul_eq_div]
  · rw [L.toTwist_fin_of_notMem a hα hv, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
    simp only [L.fin_eq_one_of_notMem a hv, Pi.one_apply, one_pow, div_one]
    have hw : IsNonarchimedean w.1 := fun a b ↦ FinitePlace.add_le w a b
    have hint : ∀ z : K, (w.under K) z ≤ 1 → w.1 (algebraMap K F z) ≤ 1 := fun z hz ↦ by
      change w (algebraMap K F z) ≤ 1
      rw [FinitePlace.apply_algebraMap w (w.under K)]
      exact pow_le_one₀ (apply_nonneg _ _) hz
    refine (Matrix.iSup_mulVec_eq_of_mul_eq_one hw
      (V := (L.fin (w.under K)).map (algebraMap K F))
      (W := ((L.fin (w.under K))⁻¹).map (algebraMap K F)) ?_
      (fun i j ↦ hint _ (L.apply_le_one_of_notMem a hv i j).1)
      (fun i j ↦ hint _ (L.apply_le_one_of_notMem a hv i j).2) x).symm
    rw [← Matrix.map_mul, nonsing_inv_mul _ (Ne.isUnit (L.fin_det_ne_zero _)),
      Matrix.map_one _ (map_zero _) (map_one _)]

/-- The twisted point at a complex embedding `ψ` of `F`: the coordinates of
`diag(1/a) L^{(v)} x` read through `ψ`. -/
noncomputable def twistPoint (ψ : F →+* ℂ) (x : ι → F) : ι → ℂ := fun i ↦
  (((a.arch (InfinitePlace.mk (ψ.comp (algebraMap K F))) i)⁻¹ : ℝ) : ℂ) *
    ψ (((L.arch (InfinitePlace.mk (ψ.comp (algebraMap K F)))).map (algebraMap K F) *ᵥ x) i)

omit hα [NumberField F] in
theorem archFactor_mk_eq (ψ : F →+* ℂ) (x : ι → F) :
    L.archFactor a (InfinitePlace.mk ψ) x = ⨆ i, ‖L.twistPoint a ψ x i‖ := by
  rw [archFactor, InfinitePlace.comap_mk]
  refine iSup_congr fun i ↦ ?_
  rw [twistPoint, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr
    (a.arch_pos _ i).le), InfinitePlace.apply, inv_mul_eq_div]

omit [NumberField F] in
theorem toTwist_archFactor_eq (ψ : F →+* ℂ) (x : ι → F) :
    (L.toTwist a hα).archFactor ψ x =
      ‖(WithLp.toLp 2 (L.twistPoint a ψ x) : EuclideanSpace ℂ ι)‖ := by
  rw [Twist.archFactor]
  congr 2
  ext i
  rw [toTwist_arch, ← mulVec_mulVec, mulVec_diagonal, twistPoint, RingHom.map_mulVec,
    Matrix.map_map]
  rfl

omit [NumberField F] in
theorem archFactor_le_toTwist (ψ : F →+* ℂ) (x : ι → F) :
    L.archFactor a (InfinitePlace.mk ψ) x ≤ (L.toTwist a hα).archFactor ψ x := by
  rw [L.archFactor_mk_eq a, L.toTwist_archFactor_eq a hα]
  exact iSup_norm_le_norm_toLp _

omit [NumberField F] in
theorem toTwist_archFactor_le (ψ : F →+* ℂ) (x : ι → F) :
    (L.toTwist a hα).archFactor ψ x ≤
      √(Fintype.card ι) * L.archFactor a (InfinitePlace.mk ψ) x := by
  rw [L.archFactor_mk_eq a, L.toTwist_archFactor_eq a hα]
  exact norm_toLp_le_sqrt_card_mul_iSup _

theorem mulHeight_le_toTwist (x : ι → F) : L.mulHeight a x ≤ (L.toTwist a hα).mulHeight x := by
  rw [mulHeight, Twist.mulHeight,
    ← prod_embeddings_eq (fun w : InfinitePlace F ↦ L.archFactor a w x),
    finprod_congr (L.finFactor_toTwist a hα · x)]
  exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀
    (fun ψ _ ↦ L.archFactor_nonneg a _ x) fun ψ _ ↦ L.archFactor_le_toTwist a hα ψ x)
    (finprod_nonneg fun w ↦ L.finFactor_nonneg a w x)

theorem toTwist_mulHeight_le (x : ι → F) :
    (L.toTwist a hα).mulHeight x ≤ √(Fintype.card ι) ^ finrank ℚ F * L.mulHeight a x := by
  rw [mulHeight, Twist.mulHeight,
    ← prod_embeddings_eq (fun w : InfinitePlace F ↦ L.archFactor a w x),
    finprod_congr (L.finFactor_toTwist a hα · x), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (finprod_nonneg fun w ↦ L.finFactor_nonneg a w x)
  calc ∏ ψ : F →+* ℂ, (L.toTwist a hα).archFactor ψ x
      ≤ ∏ ψ : F →+* ℂ, √(Fintype.card ι) * L.archFactor a (InfinitePlace.mk ψ) x :=
        Finset.prod_le_prod₀ (fun ψ _ ↦ Twist.archFactor_nonneg _ ψ x)
          fun ψ _ ↦ L.toTwist_archFactor_le a hα ψ x
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Embeddings.card]

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- **The twist bounds the height from above**: `H_{L,A} ≤ H_T`. -/
theorem absMulHeight_le_toTwist (x : ι → Ω) :
    L.absMulHeight a x ≤ (L.toTwist a hα).absMulHeight x := by
  have := Twist.numberField_adjoin_range (K := K) x
  rw [absMulHeight, Twist.absMulHeight]
  exact Real.rpow_le_rpow (L.mulHeight_nonneg a _) (L.mulHeight_le_toTwist a hα _)
    (by positivity)

/-- **ES02 (7.8)**: `H_T ≤ n^{1/2} H_{L,A}`. -/
theorem toTwist_absMulHeight_le (x : ι → Ω) :
    (L.toTwist a hα).absMulHeight x ≤ √(Fintype.card ι) * L.absMulHeight a x := by
  have := Twist.numberField_adjoin_range (K := K) x
  rw [absMulHeight, Twist.absMulHeight]
  refine (Real.rpow_le_rpow (Twist.mulHeight_nonneg _ _) (L.toTwist_mulHeight_le a hα _)
    (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (pow_nonneg (Real.sqrt_nonneg _) _) (L.mulHeight_nonneg a _),
    Real.pow_rpow_inv_natCast (Real.sqrt_nonneg _) finrank_pos.ne']

end FormSystem

section Det

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (L : FormSystem K ι) (a : FormWeight K ι)
  {α : FinitePlace K → ι → K} (hα : ∀ v i, a.fin v i = v (α v i))

namespace FormSystem

/-- **The determinant of the twist**: `|det T|_𝔸 = Δ_L / ∏_v ∏_i A_iv`. -/
theorem absDet_toTwist : (L.toTwist a hα).absDet = L.absDet / a.absProd := by
  have harch : ∀ φ : K →+* ℂ, ‖((L.toTwist a hα).arch φ).det‖ =
      (fun v : InfinitePlace K ↦ v (L.arch v).det / ∏ i, a.arch v i) (InfinitePlace.mk φ) := by
    intro φ
    rw [toTwist_arch, det_mul, det_diagonal, show (L.arch (InfinitePlace.mk φ)).map φ =
      φ.mapMatrix (L.arch (InfinitePlace.mk φ)) from rfl, ← RingHom.map_det, norm_mul,
      norm_prod]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_inv, InfinitePlace.apply]
    rw [Finset.prod_inv_distrib, inv_mul_eq_div]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ abs_of_pos (a.arch_pos _ i)
  have hfin : ∀ v : FinitePlace K, v ((L.toTwist a hα).fin v).det =
      v (L.fin v).det / ∏ i, a.fin v i := by
    intro v
    by_cases hv : v ∈ L.badPlaces a
    · rw [L.toTwist_fin_of_mem a hα hv, det_mul, det_diagonal, map_mul, map_prod]
      simp_rw [map_inv₀, ← hα]
      rw [Finset.prod_inv_distrib, inv_mul_eq_div]
    · have hnv : IsNonarchimedean v.1 := fun a b ↦ FinitePlace.add_le v a b
      have hdet : v (L.fin v).det = 1 := Matrix.apply_det_eq_one_of_mul_eq_one hnv
        (mul_nonsing_inv _ (Ne.isUnit (L.fin_det_ne_zero v)))
        (fun i j ↦ (L.apply_le_one_of_notMem a hv i j).1)
        (fun i j ↦ (L.apply_le_one_of_notMem a hv i j).2)
      rw [L.toTwist_fin_of_notMem a hα hv, det_one, map_one, hdet,
        L.fin_eq_one_of_notMem a hv]
      simp
  have hmul : (∏ φ : K →+* ℂ, ‖((L.toTwist a hα).arch φ).det‖) *
      ∏ᶠ v : FinitePlace K, v ((L.toTwist a hα).fin v).det = L.mulDet / a.mulProd := by
    rw [Finset.prod_congr rfl fun φ _ ↦ harch φ,
      prod_embeddings_eq (fun v : InfinitePlace K ↦ v (L.arch v).det / ∏ i, a.arch v i),
      finprod_congr hfin,
      finprod_div_distrib L.hasFiniteMulSupport_det_fin a.hasFiniteMulSupport_prod_fin,
      mulDet, FormWeight.mulProd]
    simp_rw [div_pow]
    rw [Finset.prod_div_distrib, mul_div_mul_comm]
  rw [Twist.absDet, hmul, Real.div_rpow L.mulDet_pos.le a.mulProd_pos.le, absDet,
    FormWeight.absProd]

end FormSystem

end Det

/-! ### Successive infima against the minima of a twist -/

namespace Twist

variable [DecidableEq ι] (A : Twist K ι) {Ω : Type*} [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] {h : (ι → Ω) → ℝ}

/-- A height below the twisted height has smaller successive infima. -/
theorem heightInf_le_absMinimum (hle : ∀ x, h x ≤ A.absMulHeight x) {i : ℕ} (hi0 : 0 < i)
    (hi : i ≤ Fintype.card ι) : heightInf Ω h i ≤ A.absMinimum Ω i := by
  refine le_csInf (A.absMinimumSet_nonempty hi) fun μ ⟨x, hx, hxμ⟩ ↦ ?_
  exact heightInf_le_of_linearIndependent hx
    ((A.absMulHeight_nonneg _).trans (hxμ ⟨0, hi0⟩)) fun j ↦ (hle _).trans (hxμ j)

/-- A twisted height below `c h` has minima below `c` times the successive infima of `h`. -/
theorem absMinimum_le_mul_heightInf {c : ℝ} (hc : 0 < c) (hle : ∀ x, A.absMulHeight x ≤ c * h x)
    {i : ℕ} (hi0 : 0 < i) (hi : i ≤ Fintype.card ι) :
    A.absMinimum Ω i ≤ c * heightInf Ω h i := by
  rw [← div_le_iff₀' hc]
  refine le_of_forall_gt_imp_ge_of_dense fun μ hμ ↦ ?_
  obtain ⟨x, hx, hxμ⟩ := exists_linearIndependent_of_heightInf_lt hi hμ
  rw [div_le_iff₀' hc]
  exact A.absMinimum_le hi0 hx fun j ↦ (hle _).trans (mul_le_mul_of_nonneg_left (hxμ j) hc.le)

end Twist

/-! ### ES02 Prop. 7.1: rational weights -/

namespace FormSystem

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]
  {n : ℕ} (L : FormSystem K (Fin n)) (a : FormWeight K (Fin n))
  {α : FinitePlace K → Fin n → K} (hα : ∀ v i, a.fin v i = v (α v i))
include hα

/-- **ES02 Prop. 7.1, upper bound**, for weights `A_iv = ‖α_iv‖_v`:
`λ₁ ⋯ λₙ ≤ 2^{n(n-1)/2} Δ_L / ∏_v ∏_i A_iv`. -/
theorem prod_successiveInf_le_of_eq_apply (hn : 0 < n) :
    ∏ i : Fin n, L.successiveInf a Ω (i + 1) ≤ √2 ^ (n * (n - 1)) * (L.absDet / a.absProd) := by
  calc ∏ i : Fin n, L.successiveInf a Ω (i + 1)
      ≤ ∏ i : Fin n, (L.toTwist a hα).absMinimum Ω (i + 1) :=
        Finset.prod_le_prod₀ (fun i _ ↦ heightInf_nonneg _) fun i _ ↦
          (L.toTwist a hα).heightInf_le_absMinimum (L.absMulHeight_le_toTwist a hα)
            (Nat.succ_pos _) (by simp [Nat.succ_le_of_lt i.2])
    _ ≤ √2 ^ (n * (n - 1)) * (L.toTwist a hα).absDet := Twist.prod_absMinimum_le hn _
    _ = _ := by rw [absDet_toTwist]

omit [IsAlgClosed Ω] in
/-- **ES02 Prop. 7.1, lower bound**, for weights `A_iv = ‖α_iv‖_v`:
`Δ_L / ∏_v ∏_i A_iv ≤ n^{n/2} λ₁ ⋯ λₙ`. -/
theorem le_prod_successiveInf_of_eq_apply :
    L.absDet / a.absProd ≤ √n ^ n * ∏ i : Fin n, L.successiveInf a Ω (i + 1) := by
  rw [← L.absDet_toTwist a hα]
  calc (L.toTwist a hα).absDet ≤ ∏ i : Fin n, (L.toTwist a hα).absMinimum Ω (i + 1) :=
        (L.toTwist a hα).absDet_le_prod_absMinimum (Fintype.card_fin n)
    _ ≤ ∏ i : Fin n, (√n * L.successiveInf a Ω (i + 1)) :=
        Finset.prod_le_prod₀ (fun i _ ↦ Twist.absMinimum_nonneg _ _) fun i _ ↦
          (L.toTwist a hα).absMinimum_le_mul_heightInf
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.2)))
            (fun x ↦ by simpa using L.toTwist_absMulHeight_le a hα x)
            (Nat.succ_pos _) (by simp [Nat.succ_le_of_lt i.2])
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]

end FormSystem

/-! ### Rescaled weights -/

namespace FormWeight

/-- **The weights rescaled at each finite place `v` by `r v > 0`**, `r = 1` almost everywhere. -/
noncomputable def scale (a : FormWeight K ι) (r : FinitePlace K → ℝ) (hr : ∀ v, 0 < r v)
    (hrf : r.HasFiniteMulSupport) : FormWeight K ι where
  arch := a.arch
  arch_pos := a.arch_pos
  fin v i := a.fin v i * r v
  fin_pos v i := mul_pos (a.fin_pos v i) (hr v)
  finite_setOf_fin_ne_one := (a.finite_setOf_fin_ne_one.union hrf).subset fun v hv ↦ by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, mem_mulSupport, not_or, not_not] at h
    exact hv (funext fun i ↦ by simp [h.1, h.2])

variable (a : FormWeight K ι) {r : FinitePlace K → ℝ} (hr : ∀ v, 0 < r v)
  (hrf : r.HasFiniteMulSupport)

omit [Fintype ι] in
private theorem finprod_pos {r : FinitePlace K → ℝ} (hr : ∀ v, 0 < r v)
    (hrf : r.HasFiniteMulSupport) : 0 < ∏ᶠ v, r v := by
  rw [finprod_eq_prod _ hrf]
  exact Finset.prod_pos fun v _ ↦ hr v

theorem absProd_scale : (a.scale r hr hrf).absProd =
    a.absProd * ((∏ᶠ v, r v) ^ ((finrank ℚ K : ℝ))⁻¹) ^ Fintype.card ι := by
  have hP := finprod_pos hr hrf
  rw [absProd, absProd, a.mulProd_of_scale (b := a.scale r hr hrf) hrf (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl),
    Real.mul_rpow a.mulProd_pos.le (pow_nonneg hP.le _), ← Real.rpow_natCast,
    ← Real.rpow_natCast, ← Real.rpow_mul hP.le, ← Real.rpow_mul hP.le,
    mul_comm (Fintype.card ι : ℝ)]

end FormWeight

namespace FormSystem

variable [DecidableEq ι] (L : FormSystem K ι) (a : FormWeight K ι) {r : FinitePlace K → ℝ}
  (hr : ∀ v, 0 < r v) (hrf : r.HasFiniteMulSupport)
  {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

theorem absMulHeight_scale (x : ι → Ω) : L.absMulHeight (a.scale r hr hrf) x =
    L.absMulHeight a x / (∏ᶠ v, r v) ^ ((finrank ℚ K : ℝ))⁻¹ := by
  rw [L.absMulHeight_of_scale (a := a) (b := a.scale r hr hrf) (s := fun _ ↦ 1)
    (fun _ ↦ one_pos) hr hrf
    (fun _ _ ↦ (mul_one _).symm) (fun _ _ ↦ rfl)]
  simp

end FormSystem

/-! ### Real weights: approximation over an extension (ES02 Cor. 7.2) -/

private theorem le_mul_pow_of_abs_log_sub_le {x y ε : ℝ} (hx : 0 < x) (hy : 0 < y) (hε : 0 < ε)
    {m : ℕ} (h : |Real.log x - Real.log y| ≤ m * Real.log (1 + ε)) : x ≤ y * (1 + ε) ^ m := by
  rw [← Real.log_le_log_iff hx (by positivity), Real.log_mul hy.ne' (by positivity),
    Real.log_pow]
  linarith [le_abs_self (Real.log x - Real.log y)]

private theorem abs_round_mul_sub_le {t y δ : ℝ} (ht : 0 < t) {N : ℕ} (hN : 0 < N)
    (htN : t ≤ N * δ) : |(round (y * N / t) : ℝ) * t / N - y| ≤ δ := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h := abs_sub_round (y * N / t)
  have heq : (round (y * N / t) : ℝ) * t / N - y = -(t / N) * (y * N / t - round (y * N / t)) := by
    field_simp
    ring
  have htN' : t / N ≤ δ := (div_le_iff₀ hN').mpr (by linarith)
  rw [heq, abs_mul, abs_neg, abs_of_pos (div_pos ht hN')]
  nlinarith [div_pos ht hN', abs_nonneg (y * N / t - round (y * N / t))]

namespace FormSystem

variable [DecidableEq ι] (L : FormSystem K ι) (a : FormWeight K ι)
  {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]

/-- **ES02 Cor. 7.2, the approximation.** For `ε > 0` there are an extension `E ⊆ Ω` of `K` and
weights `b` over `E` of the form `‖α_iq‖_q` (ES02 (7.11)–(7.12)) whose height and weight product
are within the factor `R = (1 + ε) ^ {s / [K:ℚ]}` of those of `a`, `s` the number of finite places
where `a` is not `1`. -/
theorem exists_eq_apply_weight {ε : ℝ} (hε : 0 < ε) :
    ∃ (E : IntermediateField K Ω) (_ : NumberField E) (b : FormWeight E ι)
      (α : FinitePlace E → ι → E), (∀ q i, b.fin q i = q (α q i)) ∧
      (∀ x : ι → Ω, (L.baseChange E).absMulHeight b x ≤
        ((1 + ε) ^ a.finite_setOf_fin_ne_one.toFinset.card) ^ ((finrank ℚ K : ℝ))⁻¹ *
          L.absMulHeight a x) ∧
      (∀ x : ι → Ω, L.absMulHeight a x ≤
        ((1 + ε) ^ a.finite_setOf_fin_ne_one.toFinset.card) ^ ((finrank ℚ K : ℝ))⁻¹ *
          (L.baseChange E).absMulHeight b x) ∧
      b.absProd ≤ (((1 + ε) ^ a.finite_setOf_fin_ne_one.toFinset.card) ^
        ((finrank ℚ K : ℝ))⁻¹) ^ Fintype.card ι * a.absProd ∧
      a.absProd ≤ (((1 + ε) ^ a.finite_setOf_fin_ne_one.toFinset.card) ^
        ((finrank ℚ K : ℝ))⁻¹) ^ Fintype.card ι * b.absProd := by
  classical
  set S := a.finite_setOf_fin_ne_one.toFinset with hS
  have hmemS : ∀ v, v ∈ S ↔ a.fin v ≠ 1 := fun v ↦ by simp [S]
  set R := ((1 + ε) ^ S.card) ^ ((finrank ℚ K : ℝ))⁻¹ with hR
  have hR0 : 0 < R := by positivity
  -- An element `β_v` with `|β_v|_v > 1` at every finite place.
  have hβ : ∀ v : FinitePlace K, ∃ β : K, 1 < v β := fun v ↦ by
    obtain ⟨β, hβ⟩ := FinitePlace.zpow_mem_range v 1
    refine ⟨β, ?_⟩
    rw [hβ, zpow_one]
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  choose β hβ using hβ
  set t : FinitePlace K → ℝ := fun v ↦ Real.log (v (β v))
  have ht : ∀ v, 0 < t v := fun v ↦ Real.log_pos (hβ v)
  set δ := Real.log (1 + ε)
  have hδ : 0 < δ := Real.log_pos (by linarith)
  set N := ⌈(∑ v ∈ S, t v) / δ⌉₊ + 1
  have hN : 0 < N := Nat.succ_pos _
  have htN : ∀ v ∈ S, t v ≤ N * δ := fun v hv ↦ by
    have h1 : t v ≤ ∑ v ∈ S, t v := Finset.single_le_sum (fun v _ ↦ (ht v).le) hv
    have h2 : (∑ v ∈ S, t v) / δ ≤ N := (Nat.le_ceil _).trans (by simp [N])
    rw [div_le_iff₀ hδ] at h2
    linarith
  set k : FinitePlace K → ι → ℤ := fun v i ↦ round (Real.log (a.fin v i) * N / t v)
  have hk : ∀ v ∈ S, ∀ i, |(k v i : ℝ) * t v / N - Real.log (a.fin v i)| ≤ δ := fun v hv i ↦
    abs_round_mul_sub_le (ht v) hN (htN v hv)
  -- `N`-th roots `γ_v` of the `β_v`, and the field `E = K(γ_v : v ∈ S)`.
  have hγ : ∀ v : FinitePlace K, ∃ γ : Ω, γ ^ N = algebraMap K Ω (β v) := fun v ↦
    IsAlgClosed.exists_pow_nat_eq _ hN
  choose γ hγ using hγ
  set E := IntermediateField.adjoin K (γ '' S)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : Finite (γ '' S) := (S.finite_toSet.image γ).to_subtype
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin fun y _ ↦
    (Algebra.IsAlgebraic.isAlgebraic (R := K) y).isIntegral
  have : NumberField E := { to_finiteDimensional := Module.Finite.trans K _ }
  have hγE : ∀ v ∈ S, γ v ∈ E := fun v hv ↦ IntermediateField.subset_adjoin K _ ⟨v, hv, rfl⟩
  have hβ0 : ∀ v, β v ≠ 0 := fun v h ↦ by
    have := hβ v
    rw [h, map_zero] at this
    linarith
  have hγ0 : ∀ v, γ v ≠ 0 := fun v h ↦ hβ0 v (by
    have := hγ v
    rw [h, zero_pow hN.ne'] at this
    exact (map_eq_zero _).mp this.symm)
  set αE : FinitePlace E → ι → E := fun q i ↦
    if h : q.under K ∈ S then (⟨γ (q.under K), hγE _ h⟩ : E) ^ k (q.under K) i else 1
  have hαE0 : ∀ q i, αE q i ≠ 0 := fun q i ↦ by
    simp only [αE]
    split_ifs with h
    · exact zpow_ne_zero _ fun h' ↦ hγ0 _ (congrArg Subtype.val h')
    · exact one_ne_zero
  have hαE1 : ∀ q i, q.under K ∉ S → αE q i = 1 := fun q i h ↦ by simp [αE, h]
  let b : FormWeight E ι :=
    { arch := (a.baseChange E).arch
      arch_pos := (a.baseChange E).arch_pos
      fin := fun q i ↦ q (αE q i)
      fin_pos := fun q i ↦ FinitePlace.pos_iff.mpr (hαE0 q i)
      finite_setOf_fin_ne_one := by
        refine (S.finite_toSet.biUnion fun v _ ↦ FinitePlace.finite_placesOver E v).subset
          fun q hq ↦ Set.mem_biUnion (x := q.under K) ?_
            (FinitePlace.mem_placesOver.mpr (FinitePlace.liesOver_under (K := K) q))
        by_contra h
        exact hq (funext fun i ↦ by simp [hαE1 q i h]) }
  -- The rescaling factors `ρ_q = (1 + ε) ^ {d(q|v)}` above `S`.
  set f : FinitePlace K → ℝ := fun v ↦ if v ∈ S then 1 + ε else 1
  have hf : f.HasFiniteMulSupport := S.finite_toSet.subset fun v hv ↦ by
    by_contra h
    have h' : v ∉ S := by simpa using h
    exact hv (by simp [f, h'])
  set ρ : FinitePlace E → ℝ := fun q ↦ f (q.under K) ^ q.localDegree K
  have hρ : ∀ q, 0 < ρ q := fun q ↦ pow_pos (by simp only [f]; split_ifs <;> linarith) _
  have hρf : ρ.HasFiniteMulSupport := FinitePlace.hasFiniteMulSupport_comp_under hf _
  have hprodf : ∏ᶠ v, f v = (1 + ε) ^ S.card := by
    rw [finprod_eq_prod_of_mulSupport_subset f (s := S) fun v hv ↦ by
      by_contra h
      have h' : v ∉ S := by simpa using h
      exact hv (by simp [f, h'])]
    simp [f]
  have hprodρ : (∏ᶠ q, ρ q) ^ ((finrank ℚ E : ℝ))⁻¹ = R := by
    rw [FinitePlace.finprod_under_pow_localDegree f hf, hprodf,
      rpow_finrank_inv (by positivity)]
  -- The key estimate at each finite place of `E`.
  have hkey : ∀ q i, b.fin q i ≤ (a.baseChange E).fin q i * ρ q ∧
      (a.baseChange E).fin q i ≤ b.fin q i * ρ q := by
    intro q i
    change q (αE q i) ≤ a.fin (q.under K) i ^ q.localDegree K * ρ q ∧
      a.fin (q.under K) i ^ q.localDegree K ≤ q (αE q i) * ρ q
    by_cases hv : q.under K ∈ S
    · set v := q.under K
      set γq : E := ⟨γ v, hγE v hv⟩
      have hαq : αE q i = γq ^ k v i := by simp [αE, hv, γq, v]
      have hγq : q γq ^ N = v (β v) ^ q.localDegree K := by
        rw [← map_pow, ← FinitePlace.apply_algebraMap q v]
        congr 1
        exact Subtype.ext (hγ v)
      have hγq0 : 0 < q γq := FinitePlace.pos_iff.mpr fun h ↦ hγ0 v (congrArg Subtype.val h)
      have hlogγ : Real.log (q γq) = q.localDegree K * t v / N := by
        have := congrArg Real.log hγq
        rw [Real.log_pow, Real.log_pow] at this
        field_simp
        linarith
      have hρq : ρ q = (1 + ε) ^ q.localDegree K := by simp [ρ, f, hv, v]
      have hpos : 0 < a.fin v i := a.fin_pos v i
      have habs : |Real.log (q (αE q i)) - Real.log (a.fin v i ^ q.localDegree K)| ≤
          q.localDegree K * δ := by
        rw [hαq, map_zpow₀, Real.log_zpow, hlogγ, Real.log_pow]
        have : (k v i : ℝ) * (q.localDegree K * t v / N) - q.localDegree K * Real.log (a.fin v i)
            = q.localDegree K * ((k v i : ℝ) * t v / N - Real.log (a.fin v i)) := by ring
        rw [this, abs_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left (hk v hv i) (Nat.cast_nonneg _)
      have hb0 : 0 < q (αE q i) := FinitePlace.pos_iff.mpr (hαE0 q i)
      rw [hρq]
      exact ⟨le_mul_pow_of_abs_log_sub_le hb0 (pow_pos hpos _) hε habs,
        le_mul_pow_of_abs_log_sub_le (pow_pos hpos _) hb0 hε (by rwa [abs_sub_comm])⟩
    · have ha1 : a.fin (q.under K) = 1 := by
        by_contra h
        exact hv ((hmemS _).mpr h)
      have hρq : ρ q = 1 := by simp [ρ, f, hv]
      simp [hαE1 q i hv, ha1, hρq]
  -- Heights and products.
  have hscale := fun (c : FormWeight E ι) ↦ (L.baseChange E).absMulHeight_scale c hρ hρf (Ω := Ω)
  refine ⟨E, inferInstance, b, αE, fun _ _ ↦ rfl, fun x ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
  · have h := (L.baseChange E).absMulHeight_le_of_le (a := a.baseChange E) (b := b.scale ρ hρ hρf)
      (fun _ _ ↦ le_rfl) (fun q i ↦ (hkey q i).2) x
    rw [hscale, hprodρ, L.absMulHeight_baseChange, div_le_iff₀ hR0] at h
    linarith
  · have h := (L.baseChange E).absMulHeight_le_of_le (a := b) (b := (a.baseChange E).scale ρ hρ hρf)
      (fun _ _ ↦ le_rfl) (fun q i ↦ (hkey q i).1) x
    rw [hscale, hprodρ, L.absMulHeight_baseChange, div_le_iff₀ hR0] at h
    linarith
  · have h := b.absProd_le_of_le (b := (a.baseChange E).scale ρ hρ hρf) (fun _ _ ↦ le_rfl)
      fun q i ↦ (hkey q i).1
    rwa [FormWeight.absProd_scale, hprodρ, FormWeight.absProd_baseChange, mul_comm] at h
  · have h := (a.baseChange E).absProd_le_of_le (b := b.scale ρ hρ hρf) (fun _ _ ↦ le_rfl)
      fun q i ↦ (hkey q i).2
    rwa [FormWeight.absProd_scale, hprodρ, FormWeight.absProd_baseChange, mul_comm] at h

end FormSystem

/-! ### EF13 Prop. 9.2 -/

private theorem le_of_forall_le_one_add_pow_mul {X Y : ℝ} {m : ℕ}
    (h : ∀ ε > 0, X ≤ (1 + ε) ^ m * Y) : X ≤ Y := by
  have hc : Continuous fun ε : ℝ ↦ (1 + ε) ^ m * Y := by fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [add_zero, one_pow, one_mul] at ht
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall h)

private theorem rpow_inv_finrank_le {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ((1 + ε) ^ m) ^ ((finrank ℚ K : ℝ))⁻¹ ≤ (1 + ε) ^ m := by
  calc ((1 + ε) ^ m) ^ ((finrank ℚ K : ℝ))⁻¹ ≤ ((1 + ε) ^ m) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by linarith))
          (inv_le_one_of_one_le₀ (by exact_mod_cast finrank_pos))
    _ = _ := Real.rpow_one _

namespace FormSystem

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]
  {n : ℕ} (L : FormSystem K (Fin n)) (a : FormWeight K (Fin n))

/-- **The absolute Minkowski theorem for twisted heights, upper bound** (ES02 Cor. 7.2, EF13
Prop. 9.2): `λ₁ ⋯ λₙ ≤ 2^{n(n-1)/2} Δ_L / ∏_v ∏_i A_iv`, for any real weights. -/
theorem prod_successiveInf_le (hn : 0 < n) :
    ∏ i : Fin n, L.successiveInf a Ω (i + 1) ≤ √2 ^ (n * (n - 1)) * (L.absDet / a.absProd) := by
  set c := a.finite_setOf_fin_ne_one.toFinset.card
  refine le_of_forall_le_one_add_pow_mul (m := 2 * (c * n)) fun ε hε ↦ ?_
  obtain ⟨E, _, b, α, hα, -, h2, -, h4⟩ := L.exists_eq_apply_weight a (Ω := Ω) hε
  simp only [Fintype.card_fin] at h4
  set R := ((1 + ε) ^ c) ^ ((finrank ℚ K : ℝ))⁻¹
  have hR0 : 0 < R := by positivity
  have hRn : R ^ n ≤ (1 + ε) ^ (c * n) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ hR0.le (rpow_inv_finrank_le (K := K) hε c) n
  have hE := (L.baseChange E).prod_successiveInf_le_of_eq_apply b hα (Ω := Ω) hn
  rw [absDet_baseChange] at hE
  have hY : 0 ≤ L.absDet / a.absProd := (div_pos L.absDet_pos a.absProd_pos).le
  have hb : L.absDet / b.absProd ≤ R ^ n * (L.absDet / a.absProd) := by
    rw [div_le_iff₀ b.absProd_pos]
    calc L.absDet = L.absDet / a.absProd * a.absProd :=
          (div_mul_cancel₀ _ a.absProd_pos.ne').symm
      _ ≤ L.absDet / a.absProd * (R ^ n * b.absProd) := mul_le_mul_of_nonneg_left h4 hY
      _ = _ := by ring
  calc ∏ i : Fin n, L.successiveInf a Ω (i + 1)
      ≤ ∏ i : Fin n, (R * (L.baseChange E).successiveInf b Ω (i + 1)) :=
        Finset.prod_le_prod₀ (fun i _ ↦ heightInf_nonneg _) fun i _ ↦
          heightInf_le_mul hR0 h2 (by simp [Nat.succ_le_of_lt i.2])
    _ = R ^ n * ∏ i : Fin n, (L.baseChange E).successiveInf b Ω (i + 1) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ R ^ n * (√2 ^ (n * (n - 1)) * (R ^ n * (L.absDet / a.absProd))) := by
        gcongr
        exact hE.trans (mul_le_mul_of_nonneg_left hb (by positivity))
    _ ≤ (1 + ε) ^ (c * n) * (√2 ^ (n * (n - 1)) * ((1 + ε) ^ (c * n) * (L.absDet / a.absProd))) :=
        by gcongr
    _ = _ := by ring

/-- **The absolute Minkowski theorem for twisted heights, lower bound** (ES02 Cor. 7.2, EF13
Prop. 9.2): `Δ_L / ∏_v ∏_i A_iv ≤ n^{n/2} λ₁ ⋯ λₙ`, for any real weights. -/
theorem le_prod_successiveInf :
    L.absDet / a.absProd ≤ √n ^ n * ∏ i : Fin n, L.successiveInf a Ω (i + 1) := by
  set c := a.finite_setOf_fin_ne_one.toFinset.card
  refine le_of_forall_le_one_add_pow_mul (m := 2 * (c * n)) fun ε hε ↦ ?_
  obtain ⟨E, _, b, α, hα, h1, -, h3, -⟩ := L.exists_eq_apply_weight a (Ω := Ω) hε
  simp only [Fintype.card_fin] at h3
  set R := ((1 + ε) ^ c) ^ ((finrank ℚ K : ℝ))⁻¹
  have hR0 : 0 < R := by positivity
  have hRn : R ^ n ≤ (1 + ε) ^ (c * n) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ hR0.le (rpow_inv_finrank_le (K := K) hε c) n
  have hE := (L.baseChange E).le_prod_successiveInf_of_eq_apply b hα (Ω := Ω)
  rw [absDet_baseChange] at hE
  have hb : L.absDet / a.absProd ≤ R ^ n * (L.absDet / b.absProd) := by
    rw [div_le_iff₀ a.absProd_pos]
    calc L.absDet = L.absDet / b.absProd * b.absProd :=
          (div_mul_cancel₀ _ b.absProd_pos.ne').symm
      _ ≤ L.absDet / b.absProd * (R ^ n * a.absProd) :=
          mul_le_mul_of_nonneg_left h3 (div_pos L.absDet_pos b.absProd_pos).le
      _ = _ := by ring
  have hP : 0 ≤ ∏ i : Fin n, L.successiveInf a Ω (i + 1) :=
    Finset.prod_nonneg fun i _ ↦ heightInf_nonneg _
  calc L.absDet / a.absProd ≤ R ^ n * (L.absDet / b.absProd) := hb
    _ ≤ R ^ n * (√n ^ n * ∏ i : Fin n, (L.baseChange E).successiveInf b Ω (i + 1)) := by
        gcongr
    _ ≤ R ^ n * (√n ^ n * ∏ i : Fin n, (R * L.successiveInf a Ω (i + 1))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (by positivity)
        exact Finset.prod_le_prod₀ (fun i _ ↦ heightInf_nonneg _) fun i _ ↦
          heightInf_le_mul hR0 h1 (by simp [Nat.succ_le_of_lt i.2])
    _ = R ^ n * R ^ n * (√n ^ n * ∏ i : Fin n, L.successiveInf a Ω (i + 1)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring
    _ ≤ (1 + ε) ^ (c * n) * (1 + ε) ^ (c * n) *
          (√n ^ n * ∏ i : Fin n, L.successiveInf a Ω (i + 1)) := by gcongr
    _ = _ := by ring

/-- **EF13 Prop. 9.2, upper bound**: `λ₁(Q) ⋯ λₙ(Q) ≤ 2^{n(n-1)/2} Δ_L Q^{-α}`,
`α = Σ_v Σ_i c_iv`. -/
theorem prod_successiveInf_weight_le (hn : 0 < n) (c : FormExponent K (Fin n)) {Q : ℝ}
    (hQ : 0 < Q) : ∏ i : Fin n, L.successiveInf (c.weight hQ) Ω (i + 1) ≤
      √2 ^ (n * (n - 1)) * (L.absDet * Q ^ (-c.sum)) := by
  rw [Real.rpow_neg hQ.le, ← div_eq_mul_inv, ← c.absProd_weight hQ]
  exact L.prod_successiveInf_le _ hn

/-- **EF13 Prop. 9.2, lower bound**: `n^{-n/2} Δ_L Q^{-α} ≤ λ₁(Q) ⋯ λₙ(Q)`,
`α = Σ_v Σ_i c_iv`. -/
theorem le_prod_successiveInf_weight (hn : 0 < n) (c : FormExponent K (Fin n)) {Q : ℝ}
    (hQ : 0 < Q) : (√n ^ n)⁻¹ * (L.absDet * Q ^ (-c.sum)) ≤
      ∏ i : Fin n, L.successiveInf (c.weight hQ) Ω (i + 1) := by
  rw [Real.rpow_neg hQ.le, ← div_eq_mul_inv, ← c.absProd_weight hQ,
    inv_mul_le_iff₀ (pow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) n)]
  exact L.le_prod_successiveInf _

end FormSystem

end NumberField

end
end IntervalSource14

-- Upstream file QuantitativeSubspace/FormParallelepiped.lean
section IntervalSource15
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/







/-!
# Scaling into a parallelepiped

A point of height below a product of local budgets has a nonzero multiple, over a finite
extension, that satisfies the budgets place by place. This is ES02 Lemma 6.2 / 7.3 and EF13
Lemma 11.2, and it rests on ES02 Lemma 6.3 = EF13 Lemma 11.1: positive reals `A_u`, `1` almost
everywhere, with product `> 1`, are local bounds for some `α` in an extension.

ES02 prove Lemma 6.3 with the `S`-unit theorem: an `S`-unit `g` whose logarithmic embedding is
within a constant of `k (log A_u - (1/t) log A)`, and `α = g^{1/k}`. Here Minkowski's theorem for
one scalar replaces the `S`-units (`exists_ne_zero_le_of_mul_le`, Layer 4.1's approximation domain
for the coordinate form on `K¹` with finite places): `g ∈ K` with `|g|_u ≤ A_u ^ k` exists as soon
as `(∏ A_u) ^ k` beats `2 ^ [K:ℚ] √|D_K|` times the norms of the finite places where `A_u ≠ 1`,
which pay for rounding `A_u ^ k` to a value of `u`. The `k`-th root then lands in `E = K(g^{1/k})`
with `|α|_w ≤ A_u ^ {d(w|u)}` (`le_of_pow_eq_algebraMap`).

For points the budgets are divided by the local factors of `x` over `F = K(x)`; the product of
the quotients is the budget product over the height, `> 1`, and Lemma 6.3 over `F` gives the
scalar. Normalizations are Mathlib's relative ones (`FormHeight.lean`): at an infinite place `w`
of `E` above `v` the local factor `max_i |L_i(y)|_w / a_iv` is compared with `ρa_v`, at a finite
place `w` above `v` the factor `max_i |L_i(y)|_w / a_iv ^ {e f}` with `ρf_v ^ {e f}`, `e f` the
local degree; EF13's `‖·‖_w ≤ ‖ρ‖_v ^ {d(w|v)}` in the absolute normalization.

## Main results

* `NumberField.exists_ne_zero_le_of_mul_le`: Minkowski's first theorem for one scalar with finite
  places.
* `NumberField.exists_pow_le_of_one_lt`, `NumberField.exists_le_of_one_lt`: ES02 Lemma 6.3 =
  EF13 Lemma 11.1 (`g ∈ K` with `k`-th power bounds; `α` in an extension `E ⊆ Ω`).
* `NumberField.FormSystem.LocallyLe`: local bounds for a point over a finite extension;
  `mulHeight_le_of_locallyLe`, `absMulHeight_le_of_locallyLe`: they bound the height.
* `NumberField.FormSystem.exists_locallyLe_smul`: ES02 Lemma 6.2 / 7.3, general budgets, for
  finitely many points at once in one extension.
* `NumberField.FormSystem.exists_smul_le_of_lt`: EF13 Lemma 11.2, (11.3) and (11.4), with
  `n^{-1}` at the infinite places and `(n μ_j) ^ {d(w|v₀)}` above `v₀`.
* `NumberField.FormSystem.paraSet`, `paraSpace`, `paraInf`: ES02's `μ ∗ Π(A)` (scaled at a finite
  place `v₀`), `U_A(μ)` and the successive minima of `Π`; `exists_smul_mem_paraSet` (ES02
  Lemma 7.3) and `paraInf_eq_successiveInf` (ES02 Cor. 7.4).

## References

J.-H. Evertse and H. P. Schlickewei, "A quantitative version of the absolute subspace theorem",
*J. reine angew. Math.* **548** (2002), 21–127, Lemmas 6.2, 6.3, 7.3 and Cor. 7.4.

J.-H. Evertse and R. G. Ferretti, "A further improvement of the Quantitative Subspace Theorem",
*Ann. of Math.* **177** (2013), 513–590, Lemmas 11.1 and 11.2.

This is milestone Q2.4d of `QuantitativeSubspace/README.md`.
-/



open Finset Function Module

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-! ### Minkowski's theorem for one scalar, with finite places -/

/-- **Minkowski's first theorem for one scalar, with finite places.** If the product of positive
bounds `B w` at the infinite places and `C v` at the places of `Sfin` is at least
`unitConst K · ∏_{v ∈ Sfin} N(𝔭_v)`, some nonzero `β ∈ K` has `|β|_w ^ mult w ≤ B w` at every
infinite place, `|β|_v ≤ C v` on `Sfin` and `|β|_v ≤ 1` at the other finite places. The norms
pay for rounding the `C v` to values of `v`. -/
theorem exists_ne_zero_le_of_mul_le (Sfin : Finset (FinitePlace K)) {B : InfinitePlace K → ℝ}
    {C : FinitePlace K → ℝ} (hB : ∀ w, 0 < B w) (hC : ∀ v, 0 < C v)
    (h : unitConst K * ∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
      (∏ w, B w) * ∏ v ∈ Sfin, C v) :
    ∃ β : K, β ≠ 0 ∧ (∀ v ∈ Sfin, v β ≤ C v) ∧ (∀ v ∉ Sfin, v β ≤ 1) ∧
      ∀ w : InfinitePlace K, w β ^ w.mult ≤ B w := by
  classical
  set L₀ : AbsoluteValue K ℝ → Unit → Dual K (Unit → K) := fun _ _ ↦ LinearMap.proj ()
    with hL₀
  have hdisj : ∀ v : FinitePlace K, ¬∃ w : InfinitePlace K, w.1 = v.1 := fun v ⟨w, hw⟩ ↦
    InfinitePlace.val_ne_finitePlace_val w v hw
  have hinjInf : Injective fun w : InfinitePlace K ↦ w.1 := fun _ _ h ↦ Subtype.ext h
  have hinjFin : Injective fun v : FinitePlace K ↦ v.1 := fun _ _ h ↦ Subtype.ext h
  set c : AbsoluteValue K ℝ → Unit → ℝ := fun a _ ↦
    extend (fun w : InfinitePlace K ↦ w.1) (fun w ↦ Real.log (B w) / w.mult)
      (extend (fun v : FinitePlace K ↦ v.1) (fun v ↦ Real.log (C v)) 0) a with hc
  have hcInf : ∀ (w : InfinitePlace K) i, c w.1 i = Real.log (B w) / w.mult := fun w _ ↦
    hinjInf.extend_apply _ _ _
  have hcFin : ∀ (v : FinitePlace K) i, c v.1 i = Real.log (C v) := fun v _ ↦ by
    simp only [hc]
    rw [extend_apply' _ _ _ (hdisj v)]
    exact hinjFin.extend_apply _ _ _
  set Q := Real.exp 1 with hQ
  have hQ0 : 0 < Q := Real.exp_pos 1
  have hLI : ∀ a, LinearIndependent K (L₀ a) := fun a ↦ linearIndependent_unique_iff.2 fun h0 ↦ by
    have := LinearMap.congr_fun h0 fun _ ↦ 1
    simp [hL₀] at this
  have hw : approxWeight Sfin c = ∑ w, Real.log (B w) + ∑ v ∈ Sfin, Real.log (C v) := by
    rw [approxWeight]
    congr 1
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, hcInf w ()]
      field_simp [w.mult_pos.ne']
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [hcFin v ()]
  have hpow : ∀ (w : InfinitePlace K) (a : ℝ), 0 ≤ a → a ≤ Q ^ c w.1 () →
      a ^ w.mult ≤ B w := fun w a ha hle ↦ by
    have hm : (0 : ℝ) < w.mult := by exact_mod_cast w.mult_pos
    rw [hcInf w (), hQ, Real.exp_one_rpow] at hle
    calc a ^ w.mult ≤ Real.exp (Real.log (B w) / w.mult) ^ w.mult := pow_le_pow_left₀ ha hle _
      _ = B w := by
          rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hm.ne', Real.exp_log (hB w)]
  have hprod := prod_successiveMinimum_approx_le (Sfin := Sfin) (L := L₀) (fun w ↦ hLI w.1)
    (fun v _ ↦ hLI v.1) c hQ0
  simp only [Fintype.card_unit, Finset.range_one, Finset.prod_singleton, mul_one, pow_one] at hprod
  rw [approxConst_proj, hw] at hprod
  set P := ∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hP : 0 < P := Finset.prod_pos fun v _ ↦ zero_lt_one.trans v.one_lt_absNorm
  set M := (∏ w, B w) * ∏ v ∈ Sfin, C v
  have hQB : Q ^ (-(∑ w, Real.log (B w) + ∑ v ∈ Sfin, Real.log (C v))) = M⁻¹ := by
    rw [hQ, Real.exp_one_rpow, Real.exp_neg, Real.exp_add, Real.exp_sum, Real.exp_sum]
    simp only [Real.exp_log (hB _), Real.exp_log (hC _), M]
  rw [hQB] at hprod
  have hMpos : 0 < M := mul_pos (Finset.prod_pos fun w _ ↦ hB w) (Finset.prod_pos fun v _ ↦ hC v)
  have hcov : ZLattice.covolume (mixedEmbedding.integerLattice K) ≤ √|(discr K : ℝ)| := by
    rw [mixedEmbedding.covolume_integerLattice]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
  have hcov0 := ZLattice.covolume_pos (mixedEmbedding.integerLattice K)
  have hpi : (1 : ℝ) ≤
      2 ^ InfinitePlace.nrRealPlaces K * Real.pi ^ InfinitePlace.nrComplexPlaces K :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
      (one_le_pow₀ (by linarith [Real.pi_gt_three]))
  have hRHS : 2 ^ finrank ℚ K * P /
      (2 ^ InfinitePlace.nrRealPlaces K * Real.pi ^ InfinitePlace.nrComplexPlaces K /
        ZLattice.covolume (mixedEmbedding.integerLattice K)) * M⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hMpos, div_div_eq_mul_div]
    refine (div_le_of_le_mul₀ (by positivity)
      (mul_nonneg (zero_le_one.trans one_le_unitConst) hP.le) ?_).trans h
    rw [unitConst]
    calc 2 ^ finrank ℚ K * P * ZLattice.covolume (mixedEmbedding.integerLattice K)
        ≤ 2 ^ finrank ℚ K * P * √|(discr K : ℝ)| := mul_le_mul_of_nonneg_left hcov (by positivity)
      _ = 2 ^ finrank ℚ K * √|(discr K : ℝ)| * P * 1 := by ring
      _ ≤ 2 ^ finrank ℚ K * √|(discr K : ℝ)| * P *
          (2 ^ InfinitePlace.nrRealPlaces K * Real.pi ^ InfinitePlace.nrComplexPlaces K) :=
        mul_le_mul_of_nonneg_left hpi (by positivity)
  have hμ0 := successiveMinimum_nonneg (approxModule Sfin L₀ c Q) (approxBody L₀ c Q) 0
  have hμ : successiveMinimum (approxModule Sfin L₀ c Q) (approxBody L₀ c Q) 0 ≤ 1 :=
    (pow_le_one_iff_of_nonneg hμ0 (finrank_pos (R := ℚ) (M := K)).ne').1 (hprod.trans hRHS)
  rw [successiveMinimum_approx_le_one_iff (fun w ↦ hLI w.1) (fun v _ ↦ hLI v.1) c hQ0
    (by simp)] at hμ
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ approxDomain Sfin L₀ c Q, y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : approxSpan Sfin L₀ c Q = ⊥ := Submodule.span_eq_bot.2 hcon
    rw [h0, finrank_bot] at hμ
    exact lt_irrefl _ hμ
  refine ⟨y (), fun h0 ↦ hy0 (funext fun _ ↦ h0), fun v hv ↦ ?_, fun v hv ↦ hy.2.2 v hv (),
    fun w ↦ hpow w _ (apply_nonneg _ _) (hy.1 w ())⟩
  have := hy.2.1 v hv ()
  rwa [hcFin v (), hQ, Real.exp_one_rpow, Real.exp_log (hC v)] at this

/-! ### ES02 Lemma 6.3 = EF13 Lemma 11.1 -/

/-- **ES02 Lemma 6.3 over `K`**: for positive `A` on the infinite places and `C` on the finite
places, `1` almost everywhere, with `∏_w A_w ^ mult w · ∏_v C_v > 1`, some nonzero `g ∈ K` has
`|g|_w ≤ A_w ^ k` and `|g|_v ≤ C_v ^ k` everywhere, for some `k > 0`. ES02 take an `S`-unit;
Minkowski's theorem for one scalar (`exists_ne_zero_le_of_mul_le`) does it once `k` is large. -/
theorem exists_pow_le_of_one_lt {A : InfinitePlace K → ℝ} {C : FinitePlace K → ℝ}
    (hA : ∀ w, 0 < A w) (hC : ∀ v, 0 < C v) (hCf : C.HasFiniteMulSupport)
    (h : 1 < (∏ w, A w ^ w.mult) * ∏ᶠ v, C v) :
    ∃ k : ℕ, 0 < k ∧ ∃ g : K, g ≠ 0 ∧ (∀ w : InfinitePlace K, w g ≤ A w ^ k) ∧
      ∀ v : FinitePlace K, v g ≤ C v ^ k := by
  classical
  set S := hCf.toFinset
  have hmemS : ∀ v, v ∉ S → C v = 1 := fun v hv ↦ by
    by_contra h'
    exact hv ((Set.Finite.mem_toFinset hCf).2 h')
  rw [finprod_eq_prod_of_mulSupport_subset C (Set.Finite.coe_toFinset hCf).symm.subset] at h
  set N := ∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hN : 1 ≤ N := by
    calc (1 : ℝ) = ∏ v ∈ S, (1 : ℝ) := Finset.prod_const_one.symm
      _ ≤ N := Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun v _ ↦ v.one_lt_absNorm.le
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (unitConst K * N) h
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [pow_zero] at hk
      linarith [one_le_mul_of_one_le_of_one_le (one_le_unitConst (K := K)) hN]
    · exact hk0
  obtain ⟨g, hg0, hgS, hgS', hgw⟩ := exists_ne_zero_le_of_mul_le S
    (B := fun w ↦ (A w ^ k) ^ w.mult) (C := fun v ↦ C v ^ k) (fun w ↦ by have := hA w; positivity)
    (fun v ↦ pow_pos (hC v) k) <| by
      refine hk.le.trans (le_of_eq ?_)
      rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
      congr 1
      exact Finset.prod_congr rfl fun w _ ↦ by rw [← pow_mul, ← pow_mul, mul_comm]
  refine ⟨k, hk0, g, hg0, fun w ↦ ?_, fun v ↦ ?_⟩
  · exact (pow_le_pow_iff_left₀ (apply_nonneg _ _) (pow_nonneg (hA w).le _)
      w.mult_pos.ne').1 (hgw w)
  · by_cases hv : v ∈ S
    · exact hgS v hv
    · rw [hmemS v hv, one_pow]
      exact hgS' v hv

/-- **Taking a `k`-th root.** If `|g|_w ≤ A_w ^ k` and `|g|_v ≤ C_v ^ k` at the places of `F`,
a `k`-th root `γ` of `g` in an extension `E` has `|γ|_w ≤ A_{w|F}` at the infinite places and
`|γ|_q ≤ C_{q|F} ^ {e f}` at the finite ones, `e f` the local degree: in absolute values,
`‖γ‖_q ≤ ‖C‖^{d(q|v)}` (ES02 (6.27)). -/
theorem le_of_pow_eq_algebraMap {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {A : InfinitePlace F → ℝ} {C : FinitePlace F → ℝ} (hA : ∀ w, 0 ≤ A w)
    (hC : ∀ v, 0 ≤ C v) {k : ℕ} (hk : 0 < k) {g : F} (hgA : ∀ w, w g ≤ A w ^ k)
    (hgC : ∀ v, v g ≤ C v ^ k) {γ : E} (hγ : γ ^ k = algebraMap F E g) :
    (∀ w : InfinitePlace E, w γ ≤ A (w.comap (algebraMap F E))) ∧
      ∀ q : FinitePlace E, q γ ≤ C (q.under F) ^ q.localDegree F := by
  refine ⟨fun w ↦ ?_, fun q ↦ ?_⟩
  · refine (pow_le_pow_iff_left₀ (apply_nonneg _ _) (hA _) hk.ne').1 ?_
    rw [← map_pow, hγ, ← InfinitePlace.comap_apply]
    exact hgA _
  · refine (pow_le_pow_iff_left₀ (apply_nonneg _ _) (pow_nonneg (hC _) _) hk.ne').1 ?_
    rw [← map_pow, hγ, FinitePlace.apply_algebraMap q (q.under F), ← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (apply_nonneg _ _) (hgC _) _

/-- **EF13 Lemma 11.1 = ES02 Lemma 6.3**, in the relative normalization: for positive `A` on the
infinite places and `C` on the finite places of `K`, `1` almost everywhere, with
`∏_w A_w ^ mult w · ∏_v C_v > 1`, some nonzero `α` in a finite extension `E ⊆ Ω` has
`|α|_w ≤ A_{w|K}` at the infinite places and `|α|_q ≤ C_{q|K} ^ {e f}` at the finite ones (EF13's
`‖α‖_w ≤ A_u ^ {d(w|u)}`). -/
theorem exists_le_of_one_lt (Ω : Type*) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {A : InfinitePlace K → ℝ} {C : FinitePlace K → ℝ} (hA : ∀ w, 0 < A w) (hC : ∀ v, 0 < C v)
    (hCf : C.HasFiniteMulSupport) (h : 1 < (∏ w, A w ^ w.mult) * ∏ᶠ v, C v) :
    ∃ (E : IntermediateField K Ω) (_ : NumberField E) (α : E), α ≠ 0 ∧
      (∀ w : InfinitePlace E, w α ≤ A (w.comap (algebraMap K E))) ∧
      ∀ q : FinitePlace E, q α ≤ C (q.under K) ^ q.localDegree K := by
  obtain ⟨k, hk, g, hg0, hgA, hgC⟩ := exists_pow_le_of_one_lt hA hC hCf h
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω g) hk
  have hint : IsIntegral K γ :=
    IsIntegral.of_pow hk (hγ ▸ isIntegral_algebraMap)
  set E := IntermediateField.adjoin K {γ}
  have : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hint
  have : NumberField E := { to_finiteDimensional := Module.Finite.trans K _ }
  have hγE : γ ∈ E := IntermediateField.mem_adjoin_simple_self K γ
  have hγ' : (⟨γ, hγE⟩ : E) ^ k = algebraMap K E g := Subtype.ext hγ
  obtain ⟨h1, h2⟩ := le_of_pow_eq_algebraMap (fun w ↦ (hA w).le) (fun v ↦ (hC v).le) hk hgA hgC hγ'
  refine ⟨E, inferInstance, ⟨γ, hγE⟩, fun h0 ↦ hg0 ?_, h1, h2⟩
  have : γ = 0 := congrArg Subtype.val h0
  rw [this, zero_pow hk.ne', eq_comm, map_eq_zero] at hγ
  exact hγ

/-! ### Scaling a point into local bounds -/

namespace FormSystem

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (L : FormSystem K ι) (a : FormWeight K ι)

/-- **Local bounds** for `y ∈ Eⁿ`: the local factor of `y` is at most `ρa_{w|K}` at each infinite
place `w` of `E` and at most `ρf_{w|K} ^ {e f}` at each finite place, `e f` the local degree. In
EF13's absolute normalization: `max_i ‖L_i^{(w)}(y)‖_w / ‖c_iw‖ ≤ ‖ρ‖_u ^ {d(w|u)}`. -/
def LocallyLe {E : Type*} [Field E] [NumberField E] [Algebra K E] (ρa : InfinitePlace K → ℝ)
    (ρf : FinitePlace K → ℝ) (y : ι → E) : Prop :=
  (∀ w : InfinitePlace E, L.archFactor a w y ≤ ρa (w.comap (algebraMap K E))) ∧
    ∀ w : FinitePlace E, L.finFactor a w y ≤ ρf (w.under K) ^ w.localDegree K

variable {L a}

/-- **Local bounds bound the height**: `H_E(y) ≤ (∏_v ρa_v ^ mult v · ∏_v ρf_v) ^ [E : K]`. -/
theorem mulHeight_le_of_locallyLe {E : Type*} [Field E] [NumberField E] [Algebra K E]
    {ρa : InfinitePlace K → ℝ} {ρf : FinitePlace K → ℝ} (hρa : ∀ v, 0 ≤ ρa v)
    (hρf : ∀ v, 0 ≤ ρf v) (hρff : ρf.HasFiniteMulSupport) {y : ι → E}
    (hy : L.LocallyLe a ρa ρf y) :
    L.mulHeight a y ≤ ((∏ v, ρa v ^ v.mult) * ∏ᶠ v, ρf v) ^ finrank K E := by
  have hfin0 : 0 ≤ ∏ᶠ v, ρf v := finprod_nonneg hρf
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [mulHeight_zero]
    exact pow_nonneg (mul_nonneg (Finset.prod_nonneg fun v _ ↦ pow_nonneg (hρa v) _) hfin0) _
  rw [mulHeight, mul_pow]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun w ↦ L.finFactor_nonneg a w y)
    (pow_nonneg (Finset.prod_nonneg fun v _ ↦ pow_nonneg (hρa v) _) _)
  · rw [← prod_infinitePlace_pow_mult_eq ρa (fun w ↦ ρa (w.comap (algebraMap K E)))
      fun φ ↦ by rw [InfinitePlace.comap_mk]]
    exact Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (L.archFactor_nonneg a w y) _)
      fun w _ ↦ pow_le_pow_left₀ (L.archFactor_nonneg a w y) (hy.1 w) _
  · rw [← FinitePlace.finprod_under_pow_localDegree ρf hρff]
    exact Twist.finprod_le_finprod_of_nonneg (L.hasFiniteMulSupport_finFactor a hy0)
      (FinitePlace.hasFiniteMulSupport_comp_under hρff _) (fun w ↦ L.finFactor_nonneg a w y) hy.2

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- `(t ^ [E:K]) ^ {1/[E:ℚ]} = t ^ {1/[K:ℚ]}`, also for `t = 0`. -/
private theorem rpow_finrank_inv' {E : Type*} [Field E] [NumberField E] [Algebra K E] {t : ℝ}
    (ht : 0 ≤ t) : (t ^ finrank K E) ^ ((finrank ℚ E : ℝ))⁻¹ = t ^ ((finrank ℚ K : ℝ))⁻¹ := by
  rcases ht.eq_or_lt with rfl | ht
  · have : Module.Finite K E := Module.Finite.of_restrictScalars_finite ℚ K E
    rw [zero_pow finrank_pos.ne', Real.zero_rpow (inv_ne_zero (by exact_mod_cast finrank_pos.ne')),
      Real.zero_rpow (inv_ne_zero (by exact_mod_cast finrank_pos.ne'))]
  · exact rpow_finrank_inv ht

/-- **Local bounds bound the absolute height**: if `x ∈ Ωⁿ` has coordinates in `E` and satisfies
the local bounds there, `H(x) ≤ (∏_v ρa_v ^ mult v · ∏_v ρf_v) ^ {1/[K:ℚ]}`. -/
theorem absMulHeight_le_of_locallyLe {E : IntermediateField K Ω} [NumberField E]
    {ρa : InfinitePlace K → ℝ} {ρf : FinitePlace K → ℝ} (hρa : ∀ v, 0 ≤ ρa v)
    (hρf : ∀ v, 0 ≤ ρf v) (hρff : ρf.HasFiniteMulSupport) {y : ι → E}
    (hy : L.LocallyLe a ρa ρf y) :
    L.absMulHeight a (fun i ↦ (y i : Ω)) ≤
      ((∏ v, ρa v ^ v.mult) * ∏ᶠ v, ρf v) ^ ((finrank ℚ K : ℝ))⁻¹ := by
  have ht : 0 ≤ (∏ v, ρa v ^ v.mult) * ∏ᶠ v, ρf v :=
    mul_nonneg (Finset.prod_nonneg fun v _ ↦ pow_nonneg (hρa v) _) (finprod_nonneg hρf)
  rw [L.absMulHeight_eq_of_mem a (fun i ↦ (y i).2), ← rpow_finrank_inv' (E := E) ht]
  exact Real.rpow_le_rpow (L.mulHeight_nonneg a _) (mulHeight_le_of_locallyLe hρa hρf hρff hy)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

variable [IsAlgClosed Ω]

variable (L a) in
/-- **ES02 Lemma 6.2 / 7.3, EF13 Lemma 11.2, general form.** Points `x_j ≠ 0` of `Ωⁿ` (finitely
many) whose heights are below the products of positive local budgets `ρa_j`, `ρf_j` (`ρf_j` equal
to `1` almost everywhere) have nonzero multiples `β_j x_j`, all in one finite extension `E ⊆ Ω`,
satisfying the local bounds. The proof applies ES02 Lemma 6.3 (`exists_pow_le_of_one_lt`) over
`F = K(x)` to the budgets divided by the local factors of `x_j`, whose product exceeds `1`, and
takes `β_j` a `k`-th root in `Ω`. -/
theorem exists_locallyLe_smul {κ : Type*} [Finite κ] {x : κ → ι → Ω} (hx : ∀ j, x j ≠ 0)
    {ρa : κ → InfinitePlace K → ℝ} {ρf : κ → FinitePlace K → ℝ} (hρa : ∀ j v, 0 < ρa j v)
    (hρf : ∀ j v, 0 < ρf j v) (hρff : ∀ j, (ρf j).HasFiniteMulSupport)
    (h : ∀ j, L.absMulHeight a (x j) <
      ((∏ v, ρa j v ^ v.mult) * ∏ᶠ v, ρf j v) ^ ((finrank ℚ K : ℝ))⁻¹) :
    ∃ (E : IntermediateField K Ω) (_ : NumberField E) (y : κ → ι → E),
      (∀ j, ∃ β : Ω, β ≠ 0 ∧ ∀ i, (y j i : Ω) = β * x j i) ∧
      ∀ j, L.LocallyLe a (ρa j) (ρf j) (y j) := by
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  -- The field `F = K(x)` and the points over it.
  set z : κ × ι → Ω := fun p ↦ x p.1 p.2
  set F := IntermediateField.adjoin K (Set.range z)
  have : NumberField F := Twist.numberField_adjoin_range (K := K) z
  have : Module.Finite K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have hxF : ∀ j i, x j i ∈ F := fun j i ↦ IntermediateField.subset_adjoin K _ ⟨(j, i), rfl⟩
  set yF : κ → ι → F := fun j i ↦ ⟨x j i, hxF j i⟩
  have hyF0 : ∀ j, yF j ≠ 0 := fun j h0 ↦
    hx j (funext fun i ↦ congrArg Subtype.val (congrFun h0 i))
  set P : κ → ℝ := fun j ↦ (∏ v, ρa j v ^ v.mult) * ∏ᶠ v, ρf j v
  have hP : ∀ j, 0 < P j := fun j ↦ mul_pos (Finset.prod_pos fun v _ ↦ pow_pos (hρa j v) _)
    (by rw [finprod_eq_prod _ (hρff j)]; exact Finset.prod_pos fun v _ ↦ hρf j v)
  -- The budgets over `F`, divided by the local factors.
  set A : κ → InfinitePlace F → ℝ := fun j w ↦
    ρa j (w.comap (algebraMap K F)) / L.archFactor a w (yF j)
  set C : κ → FinitePlace F → ℝ := fun j q ↦
    ρf j (q.under K) ^ q.localDegree K / L.finFactor a q (yF j)
  have hA : ∀ j w, 0 < A j w := fun j w ↦ div_pos (hρa _ _) (L.archFactor_pos a (hyF0 j) w)
  have hC : ∀ j q, 0 < C j q := fun j q ↦
    div_pos (pow_pos (hρf _ _) _) (L.finFactor_pos a (hyF0 j) q)
  have hCf : ∀ j, (C j).HasFiniteMulSupport := fun j ↦
    Function.HasFiniteMulSupport.fun_div (FinitePlace.hasFiniteMulSupport_comp_under (hρff j) _)
      (L.hasFiniteMulSupport_finFactor a (hyF0 j))
  have hprod : ∀ j, 1 < (∏ w, A j w ^ w.mult) * ∏ᶠ q, C j q := fun j ↦ by
    have hH : L.mulHeight a (yF j) < P j ^ finrank K F := by
      have h1 := h j
      rw [L.absMulHeight_eq_of_mem a (hxF j), ← rpow_finrank_inv (E := F) (hP j)] at h1
      exact (Real.rpow_lt_rpow_iff (L.mulHeight_nonneg a _) (pow_nonneg (hP j).le _)
        (inv_pos.mpr (by exact_mod_cast finrank_pos))).1 h1
    have hinf : ∏ w : InfinitePlace F, ρa j (w.comap (algebraMap K F)) ^ w.mult =
        (∏ v, ρa j v ^ v.mult) ^ finrank K F :=
      prod_infinitePlace_pow_mult_eq _ _ fun φ ↦ by rw [InfinitePlace.comap_mk]
    have hfin : ∏ᶠ q : FinitePlace F, ρf j (q.under K) ^ q.localDegree K =
        (∏ᶠ v, ρf j v) ^ finrank K F :=
      FinitePlace.finprod_under_pow_localDegree _ (hρff j)
    have hmh : L.mulHeight a (yF j) = (∏ w, L.archFactor a w (yF j) ^ w.mult) *
        ∏ᶠ q, L.finFactor a q (yF j) := rfl
    simp only [A, C, div_pow, Finset.prod_div_distrib]
    rw [finprod_div_distrib (FinitePlace.hasFiniteMulSupport_comp_under (hρff j) _)
      (L.hasFiniteMulSupport_finFactor a (hyF0 j)), hinf, hfin, div_mul_div_comm, ← mul_pow,
      ← hmh]
    exact (one_lt_div (L.mulHeight_pos a (hyF0 j))).2 hH
  -- ES02 Lemma 6.3 over `F`, and `k`-th roots in `Ω`.
  choose k hk g hg0 hgA hgC using fun j ↦ exists_pow_le_of_one_lt (hA j) (hC j) (hCf j) (hprod j)
  choose γ hγ using fun j ↦ IsAlgClosed.exists_pow_nat_eq ((g j : F) : Ω) (hk j)
  set E := IntermediateField.adjoin K (Set.range z ∪ Set.range γ)
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin fun y _ ↦
    (Algebra.IsAlgebraic.isAlgebraic (R := K) y).isIntegral
  have : NumberField E := { to_finiteDimensional := Module.Finite.trans K _ }
  have hFE : F ≤ E := IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  let : Algebra F E := (IntermediateField.inclusion hFE).toAlgebra
  have : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hγE : ∀ j, γ j ∈ E := fun j ↦ IntermediateField.subset_adjoin K _ (Or.inr ⟨j, rfl⟩)
  set γE : κ → E := fun j ↦ ⟨γ j, hγE j⟩
  have hγE' : ∀ j, γE j ^ k j = algebraMap F E (g j) := fun j ↦ Subtype.ext (hγ j)
  refine ⟨E, inferInstance, fun j ↦ γE j • (algebraMap F E ∘ yF j), fun j ↦ ⟨γ j, ?_, fun i ↦ rfl⟩,
    fun j ↦ ?_⟩
  · intro h0
    have := hγ j
    rw [h0, zero_pow (hk j).ne', eq_comm] at this
    exact hg0 j (Subtype.ext this)
  obtain ⟨hrA, hrC⟩ := le_of_pow_eq_algebraMap (fun w ↦ (hA j w).le) (fun q ↦ (hC j q).le) (hk j)
    (hgA j) (hgC j) (hγE' j)
  refine ⟨fun w ↦ ?_, fun q ↦ ?_⟩
  · rw [archFactor_smul, archFactor_algebraMap]
    have hc : (w.comap (algebraMap F E)).comap (algebraMap K F) = w.comap (algebraMap K E) := by
      rw [← InfinitePlace.comap_comp, ← IsScalarTower.algebraMap_eq]
    calc w (γE j) * L.archFactor a (w.comap (algebraMap F E)) (yF j)
        ≤ A j (w.comap (algebraMap F E)) * L.archFactor a (w.comap (algebraMap F E)) (yF j) :=
          mul_le_mul_of_nonneg_right (hrA w) (L.archFactor_nonneg a _ _)
      _ = ρa j (w.comap (algebraMap K E)) := by
          simp only [A]
          rw [div_mul_cancel₀ _ (L.archFactor_pos a (hyF0 j) _).ne', hc]
  · rw [finFactor_smul, finFactor_algebraMap]
    calc q (γE j) * L.finFactor a (q.under F) (yF j) ^ q.localDegree F
        ≤ C j (q.under F) ^ q.localDegree F * L.finFactor a (q.under F) (yF j) ^ q.localDegree F :=
          mul_le_mul_of_nonneg_right (hrC q) (pow_nonneg (L.finFactor_nonneg a _ _) _)
      _ = ρf j (q.under K) ^ q.localDegree K := by
          simp only [C]
          rw [← mul_pow, div_mul_cancel₀ _ (L.finFactor_pos a (hyF0 j) _).ne', ← pow_mul,
            FinitePlace.under_under (K := K) (E := F) q,
            FinitePlace.localDegree_tower (K := K) (E := F) q, mul_comm]

/-- **EF13 Lemma 11.2**: points `x_j ≠ 0` with `H(x_j) < μ_j` have nonzero multiples `y_j = β_j x_j`
in one finite extension `E ⊆ Ω` with local factors at most `1/n` at the infinite places, at most
`1` at the finite places not above `v₀`, and at most `((n μ_j) ^ [K:ℚ]) ^ {e f}` at those above
`v₀`, `n = #ι`. In EF13's absolute normalization these are (11.3) (`n^{-s(w)}`) and (11.4)
(`(n μ_j) ^ {d(w|v₀)}`), with `μ_j = (1 + ε) λ_j`. -/
theorem exists_smul_le_of_lt [Nonempty ι] {κ : Type*} [Finite κ] {x : κ → ι → Ω}
    (hx : ∀ j, x j ≠ 0) (v₀ : FinitePlace K) {μ : κ → ℝ} (hμ : ∀ j, L.absMulHeight a (x j) < μ j) :
    ∃ (E : IntermediateField K Ω) (_ : NumberField E) (y : κ → ι → E),
      (∀ j, ∃ β : Ω, β ≠ 0 ∧ ∀ i, (y j i : Ω) = β * x j i) ∧
      (∀ j (w : InfinitePlace E), L.archFactor a w (y j) ≤ (Fintype.card ι : ℝ)⁻¹) ∧
      (∀ j (w : FinitePlace E), w.under K ≠ v₀ → L.finFactor a w (y j) ≤ 1) ∧
      ∀ j (w : FinitePlace E), w.under K = v₀ →
        L.finFactor a w (y j) ≤ ((Fintype.card ι * μ j) ^ finrank ℚ K) ^ w.localDegree K := by
  classical
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hμ0 : ∀ j, 0 < μ j := fun j ↦ (L.absMulHeight_pos a (hx j)).trans (hμ j)
  set ρf : κ → FinitePlace K → ℝ := fun j v ↦
    if v = v₀ then (Fintype.card ι * μ j) ^ finrank ℚ K else 1
  have hρf : ∀ j v, 0 < ρf j v := fun j v ↦ by
    simp only [ρf]
    split_ifs
    · exact pow_pos (mul_pos hn (hμ0 j)) _
    · exact one_pos
  have hρff : ∀ j, (ρf j).HasFiniteMulSupport := fun j ↦
    (Set.finite_singleton v₀).subset fun v hv ↦ by
      by_contra h
      have h' : v ≠ v₀ := h
      exact hv (by simp [ρf, h'])
  obtain ⟨E, hE, y, hy, hloc⟩ := L.exists_locallyLe_smul a hx (ρa := fun _ _ ↦ (Fintype.card ι)⁻¹)
    (fun _ _ ↦ inv_pos.mpr hn) hρf hρff fun j ↦ by
      have hfin : ∏ᶠ v, ρf j v = (Fintype.card ι * μ j) ^ finrank ℚ K :=
        (finprod_eq_single (ρf j) v₀ fun v hv ↦ by simp [ρf, hv]).trans (by simp [ρf])
      rw [hfin, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← mul_pow, ← mul_assoc,
        inv_mul_cancel₀ hn.ne', one_mul, Real.pow_rpow_inv_natCast (hμ0 j).le finrank_pos.ne']
      exact hμ j
  refine ⟨E, hE, y, hy, fun j w ↦ (hloc j).1 w, fun j w hw ↦ ?_, fun j w hw ↦ ?_⟩
  · have := (hloc j).2 w
    rwa [show ρf j (w.under K) = 1 by simp [ρf, hw], one_pow] at this
  · have := (hloc j).2 w
    rwa [show ρf j (w.under K) = (Fintype.card ι * μ j) ^ finrank ℚ K by simp [ρf, hw]] at this

/-! ### The parallelepiped `μ ∗ Π` (ES02 §7) -/

open scoped Classical in
/-- The budget of `μ ∗ Π` at the finite places: `μ ^ [K:ℚ]` at `v₀`, `1` elsewhere. -/
noncomputable def paraBudget (v₀ : FinitePlace K) (μ : ℝ) : FinitePlace K → ℝ :=
  fun v ↦ if v = v₀ then μ ^ finrank ℚ K else 1

theorem paraBudget_nonneg (v₀ : FinitePlace K) {μ : ℝ} (hμ : 0 ≤ μ) (v : FinitePlace K) :
    0 ≤ paraBudget v₀ μ v := by
  unfold paraBudget
  split_ifs
  · exact pow_nonneg hμ _
  · exact zero_le_one

theorem hasFiniteMulSupport_paraBudget (v₀ : FinitePlace K) (μ : ℝ) :
    (paraBudget v₀ μ).HasFiniteMulSupport :=
  (Set.finite_singleton v₀).subset fun v hv ↦ by
    by_contra h
    have h' : v ≠ v₀ := h
    exact hv (by simp [paraBudget, h'])

theorem finprod_paraBudget (v₀ : FinitePlace K) (μ : ℝ) :
    ∏ᶠ v, paraBudget v₀ μ v = μ ^ finrank ℚ K :=
  (finprod_eq_single _ v₀ fun _ hv ↦ by simp [paraBudget, hv]).trans (by simp [paraBudget])

variable (L a Ω) in
/-- **The parallelepiped `μ ∗ Π(A)`** of ES02 §7, with the scaling at a finite place `v₀` as in
ES02 (6.13), (6.14): the points of `Ωⁿ` with coordinates in some finite extension `E ⊆ Ω` whose
local factors are at most `1` at every place not above `v₀` and at most `(μ ^ [K:ℚ]) ^ {e f}`
above `v₀` (`‖·‖_w ≤ μ ^ {d(w|v₀)}` absolutely). -/
def paraSet (v₀ : FinitePlace K) (μ : ℝ) : Set (ι → Ω) :=
  {x | ∃ (E : IntermediateField K Ω) (_ : NumberField E) (y : ι → E),
    (∀ i, (y i : Ω) = x i) ∧ L.LocallyLe a (fun _ ↦ 1) (paraBudget v₀ μ) y}

variable (L a Ω) in
/-- **`U_A(μ)`**: the span of `μ ∗ Π`. -/
noncomputable def paraSpace (v₀ : FinitePlace K) (μ : ℝ) : Submodule Ω (ι → Ω) :=
  Submodule.span Ω (L.paraSet a Ω v₀ μ)

variable (L a Ω) in
/-- **The successive minima `μ_i = inf {μ ≥ 0 : dim U_A(μ) ≥ i}` of `Π`** (ES02 §7). -/
noncomputable def paraInf (v₀ : FinitePlace K) (i : ℕ) : ℝ :=
  sInf {μ | 0 ≤ μ ∧ i ≤ finrank Ω (L.paraSpace a Ω v₀ μ)}

variable {v₀ : FinitePlace K}

omit [IsAlgClosed Ω] in
/-- Points of `μ ∗ Π` have height at most `μ`. -/
theorem absMulHeight_le_of_mem_paraSet {μ : ℝ} (hμ : 0 ≤ μ) {x : ι → Ω}
    (hx : x ∈ L.paraSet a Ω v₀ μ) : L.absMulHeight a x ≤ μ := by
  obtain ⟨E, hE, y, hyx, hy⟩ := hx
  obtain rfl : (fun i ↦ (y i : Ω)) = x := funext hyx
  refine (absMulHeight_le_of_locallyLe (fun _ ↦ zero_le_one) (paraBudget_nonneg v₀ hμ)
    (hasFiniteMulSupport_paraBudget v₀ μ) hy).trans (le_of_eq ?_)
  simp only [one_pow, Finset.prod_const_one, one_mul, finprod_paraBudget]
  exact Real.pow_rpow_inv_natCast hμ finrank_pos.ne'

/-- **ES02 Lemma 7.3**: a point `x ≠ 0` with `H(x) < μ` has a nonzero multiple in `μ ∗ Π`. -/
theorem exists_smul_mem_paraSet {μ : ℝ} {x : ι → Ω} (hx : x ≠ 0)
    (hlt : L.absMulHeight a x < μ) : ∃ β : Ω, β ≠ 0 ∧ β • x ∈ L.paraSet a Ω v₀ μ := by
  have hμ : 0 < μ := (L.absMulHeight_pos a hx).trans hlt
  obtain ⟨E, hE, y, hy, hloc⟩ := L.exists_locallyLe_smul a (κ := Unit) (x := fun _ ↦ x)
    (fun _ ↦ hx) (ρa := fun _ _ ↦ 1) (ρf := fun _ ↦ paraBudget v₀ μ) (fun _ _ ↦ one_pos)
    (fun _ v ↦ by
      unfold paraBudget
      split_ifs
      · exact pow_pos hμ _
      · exact one_pos)
    (fun _ ↦ hasFiniteMulSupport_paraBudget v₀ μ) fun _ ↦ by
      simp only [one_pow, Finset.prod_const_one, one_mul, finprod_paraBudget]
      rwa [Real.pow_rpow_inv_natCast hμ.le finrank_pos.ne']
  obtain ⟨β, hβ, hβx⟩ := hy ()
  exact ⟨β, hβ, E, hE, y (), fun i ↦ hβx i, hloc ()⟩

variable (L a)

omit [IsAlgClosed Ω] in
/-- `U_A(μ) ⊆ V_A(μ)`. -/
theorem paraSpace_le_infSpace {μ : ℝ} (hμ : 0 ≤ μ) :
    L.paraSpace a Ω v₀ μ ≤ L.infSpace a Ω μ :=
  Submodule.span_le.mpr fun _ hx ↦ mem_heightSpace (absMulHeight_le_of_mem_paraSet hμ hx)

/-- `V_A(μ) ⊆ U_A(ν)` for `μ < ν`, by ES02 Lemma 7.3. -/
theorem infSpace_le_paraSpace {μ ν : ℝ} (hlt : μ < ν) :
    L.infSpace a Ω μ ≤ L.paraSpace a Ω v₀ ν := by
  refine Submodule.span_le.mpr fun x (hx : L.absMulHeight a x ≤ μ) ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · exact zero_mem _
  obtain ⟨β, hβ, hβx⟩ := exists_smul_mem_paraSet (L := L) (a := a) (v₀ := v₀) hx0 (hx.trans_lt hlt)
  have : x = β⁻¹ • β • x := by rw [smul_smul, inv_mul_cancel₀ hβ, one_smul]
  rw [SetLike.mem_coe, this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hβx)

/-- **ES02 Cor. 7.4**: the successive minima of `Π` are the successive infima of the height. -/
theorem paraInf_eq_successiveInf {i : ℕ} (hi : i ≤ Fintype.card ι) :
    L.paraInf a Ω v₀ i = L.successiveInf a Ω i := by
  have hbdd : BddBelow {μ | 0 ≤ μ ∧ i ≤ finrank Ω (L.paraSpace a Ω v₀ μ)} :=
    ⟨0, fun _ hμ ↦ hμ.1⟩
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ν hν ↦ ?_) ?_
  · have hν0 : 0 ≤ ν := (heightInf_nonneg i).trans hν.le
    set μ := (L.successiveInf a Ω i + ν) / 2
    have h1 : L.successiveInf a Ω i < μ := by simp only [μ]; linarith
    have h2 : μ < ν := by simp only [μ]; linarith
    refine csInf_le hbdd ⟨hν0, (le_finrank_heightSpace hi h1).trans ?_⟩
    exact Submodule.finrank_mono (L.infSpace_le_paraSpace a h2)
  · obtain ⟨M, hM0, hM⟩ := exists_heightSpace_eq_top Ω (L.absMulHeight a)
    have hne : {μ | 0 ≤ μ ∧ i ≤ finrank Ω (L.paraSpace a Ω v₀ μ)}.Nonempty := by
      refine ⟨M + 1, show 0 ≤ M + 1 ∧ _ from ⟨by linarith, ?_⟩⟩
      have htop : L.paraSpace a Ω v₀ (M + 1) = ⊤ :=
        eq_top_iff.mpr ((hM M le_rfl).ge.trans (L.infSpace_le_paraSpace a (by linarith)))
      rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card]
      exact hi
    exact le_csInf hne fun μ ⟨hμ0, hμi⟩ ↦ heightInf_le hμ0
      (hμi.trans (Submodule.finrank_mono (L.paraSpace_le_infSpace a hμ0)))

end FormSystem

end NumberField

end
end IntervalSource15

-- Upstream file QuantitativeSubspace/FormDavenport.lean
section IntervalSource16
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/







/-!
# Davenport's lemma

EF13 Lemma 11.3 = ES02 Lemma 9.2 with EF13's modifications: from linearly independent points
`g_1, …, g_n` close to the successive infima `λ_1 ≤ … ≤ λ_n` of `H_{L,c,Q}`, points `h_j` of
`Eⁿ` spanning the same flag whose coordinates at the places above the distinguished finite place
`v₀` are at most `3^{n²} min(λ_i, λ_j)` in a suitable order `π`, while the local factors stay
`≤ 1/n` at the infinite places and `≤ 1` at the other finite places.

The proof follows ES02 §9 in three parts.

1. **ES02 Lemma 9.1** (`exists_approx`): simultaneous approximation at `v₀`. For `ϑ ∈ Ω^r` there
   are `γ ∈ E^r`, `γ₀ ∈ E^*` with `|γ_j + ϑ_j γ₀|_w ≤ 1` above `v₀` and `|γ₀|_w ≤ D` there, small
   elsewhere. It is EF13 Prop. 9.2 (`prod_successiveInf_le`, Q2.4c) over `F = K(ϑ)` for the forms
   `X_j + ϑ_j X₀`, `X₀` (`approxMatrix`) with weight `D` on `X₀` above `v₀`: the product of the
   infima is below `1`, so `λ₁ < 1`, and Lemma 7.3 (`exists_locallyLe_smul`, Q2.4d) scales a point
   of height `< 1` into the local bounds. `γ₀ ≠ 0` by the product formula.
2. **The permutation** (ES02 (9.24)–(9.33), `exists_perm_hasIntegralEchelon`): the spaces
   `W_r = span(g_j : j < r)` at the block starts `r` (`blockStart`, ES02 (9.14)) are defined over
   `K` (ES02 Cor. 7.5 = EF13 Lemma 9.1, Q2.4b), and one permutation `π` gives each a reduced
   echelon basis in `Kⁿ` with pivots `π 0, …, π (r-1)` and `v₀`-integral entries
   (`HasIntegralEchelon`). ES02 choose `π` from the top, by relations on `W_{n-1}, W_{n-2}, …`;
   here it comes from the bottom, by row reduction with the largest pivot
   (`HasIntegralEchelon.exists_sup`), which keeps the earlier pivots. That `v₀` is
   nonarchimedean makes the reduced vectors integral. Then every point of `W_r` is the graph over
   the coordinates `π k`, `k < r`, of the integral matrix `(N_k(π i))` (`apply_eq`).
3. **The construction** (ES02 (9.35)–(9.48), `exists_davenport_step`,
   `exists_davenport_of_graph`): `h_q = γ₀ g_q + Σ_{j < r} γ_j h_j`, `r` the start of the block of
   `q`, with `γ` from Lemma 9.1 for the coefficients `θ_j` of the point `z = Σ θ_j h_j ∈ W_r` that
   agrees with `g_q` at the coordinates `π k`, `k < r`. Writing
   `h_q = γ₀ (g_q - z) + Σ_j (γ_j + θ_j γ₀) h_j` gives both of ES02's estimates (9.47), (9.48) at
   once: `g_q - z` vanishes at `π k`, `k < r`, and equals `g_q - A g_q` with `|A|_{v₀} ≤ 1`
   elsewhere. The bounds of all points are carried over a common field
   (`FormSystem.DavenportLe`, which passes to larger fields).

`exists_davenport` assembles EF13's statement from EF13 Lemma 11.2 (`exists_smul_le_of_lt`) with
`B = n (1+ε)`, `D = (1+ε) n^n 2^{n(n-1)/2}`, and `D B ≤ (1+ε)^{n+1} n 2^{n²} ≤ 3^{n²}`
(`pow_mul_sqrt_two_pow_le`).

## Main results

* `NumberField.exists_approx`: ES02 Lemma 9.1.
* `NumberField.HasIntegralEchelon`, `NumberField.exists_perm_hasIntegralEchelon`: the integral
  graphs and the permutation of ES02 (9.24)–(9.33).
* `NumberField.FormSystem.DavenportLe`: the bounds (11.6), (11.7) over a field `E ⊆ Ω`.
* `NumberField.FormSystem.exists_davenport_of_graph`: ES02 Lemma 9.2 given the pivots, for any
  forms and weights and any nondecreasing `λ`.
* `NumberField.FormSystem.exists_davenport`: **EF13 Lemma 11.3**.

## Implementation notes

⚠ **`AbsoluteValue.exists_evertse_of_approx` is not reused.** Evertse's lemma (Layer 4.4) changes
`x_j` by `R`-combinations of the earlier vectors over one fixed field, with per-place
permutations. Davenport's lemma rescales `g_q` itself (`γ₀`), needs extensions of the field at
every step, and has one permutation for the places above `v₀`; Lemma 9.1 is a `t`-dimensional
Minkowski problem, not an approximation of one scalar.

⚠ **Normalization.** As in `FormParallelepiped.lean`: EF13's `‖x‖_w ≤ C^{d(w|v₀)}` is
`|x|_w ≤ (C ^ [K:ℚ]) ^ {e f}` with Mathlib's `FinitePlace` and `e f` the local degree over `K`,
and `n^{-s(w)}` at an infinite place is a local factor `≤ 1/n`.

⚠ **Constants.** ES02's `(1+ε)^t 2^{t²}` in Lemma 9.1 is `t^t 2^{t(t-1)/2}` here (any `D` above
it), from Q2.4c's `2^{n(n-1)/2}`. EF13 (11.1) is used with `≤` in place of `<`.

## References

J.-H. Evertse and H. P. Schlickewei, "A quantitative version of the absolute subspace theorem",
*J. reine angew. Math.* **548** (2002), 21–127, §9.

J.-H. Evertse and R. G. Ferretti, "A further improvement of the Quantitative Subspace Theorem",
*Ann. of Math.* **177** (2013), 513–590, Lemma 11.3.

This is milestone Q2.4e of `QuantitativeSubspace/README.md`.
-/



open Finset Function Module Matrix

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- A finite place is nonarchimedean: a sum of terms at most `M ≥ 0` is at most `M`. -/
theorem FinitePlace.apply_sum_le {E : Type*} [Field E] [NumberField E] (w : FinitePlace E)
    {κ : Type*} (s : Finset κ) {f : κ → E} {M : ℝ} (hM : 0 ≤ M) (h : ∀ j ∈ s, w (f j) ≤ M) :
    w (∑ j ∈ s, f j) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (FinitePlace.add_le w _ _).trans
      (max_le (h j (mem_insert_self _ _)) (ih fun k hk ↦ h k (mem_insert_of_mem hk)))

/-- A `finprod` of reals in `[0, 1]` is at most `1` (also without finite support). -/
theorem finprod_le_one_of_le {α : Type*} {f : α → ℝ} (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) :
    ∏ᶠ a, f a ≤ 1 := by
  by_cases H : f.HasFiniteMulSupport
  · exact (finprod_le_finprod₀ H h0 (by simp [Function.HasFiniteMulSupport]) h1).trans
      finprod_one.le
  · rw [finprod_of_not_hasFiniteMulSupport H]

/-- A bound `b ^ {e f}` at the places above `w.under K` passes up an inclusion of fields. -/
theorem FinitePlace.apply_inclusion_le {Ω : Type*} [Field Ω] [Algebra K Ω]
    {E E' : IntermediateField K Ω} [NumberField E] [NumberField E'] (hEE : E ≤ E')
    (w : FinitePlace E') (z : E) {b : ℝ}
    (h : ∀ u : FinitePlace E, u.under K = w.under K → u z ≤ b ^ u.localDegree K) :
    w (IntermediateField.inclusion hEE z) ≤ b ^ w.localDegree K := by
  let : Algebra E E' := (IntermediateField.inclusion hEE).toAlgebra
  have : IsScalarTower K E E' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hz : IntermediateField.inclusion hEE z = algebraMap E E' z := rfl
  rw [hz, FinitePlace.apply_algebraMap w (w.under E),
    FinitePlace.localDegree_tower (K := K) (E := E) w, mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by positivity)
    (h _ (FinitePlace.under_under (K := K) (E := E) w)) _

/-- Replacing `y` by `x` with `x - c y ∈ U`, `c ≠ 0`, does not change `U ⊔ span {y}`. -/
theorem _root_.Submodule.sup_span_singleton_eq_of_sub_smul_mem {R V : Type*} [Field R]
    [AddCommGroup V] [Module R V] {U : Submodule R V} {x y : V} {c : R} (hc : c ≠ 0)
    (h : x - c • y ∈ U) : U ⊔ Submodule.span R {x} = U ⊔ Submodule.span R {y} := by
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    rw [Submodule.span_singleton_le_iff_mem]
  · have : x = (x - c • y) + c • y := by abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.mem_sup_left h)
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y)))
  · have : y = c⁻¹ • x - c⁻¹ • (x - c • y) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul]
      abel
    rw [this]
    exact Submodule.sub_mem _
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)))
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ h))

/-! ### ES02 Lemma 9.1 -/

section Approx

variable (Ω : Type*) [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]

/-- The matrix of the forms `X_i + ϑ_i X_t` (`i < t`), `X_t` of ES02 (9.7). -/
private noncomputable def approxMatrix {F : Type*} [Field F] {r : ℕ} (ϑ : Fin r → F) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
  1 + Matrix.of fun i j ↦ if j = Fin.last r then Fin.snoc (α := fun _ ↦ F) ϑ 0 i else 0

private theorem approxMatrix_map_mulVec {F E : Type*} [Field F] [Field E] [Algebra F E] {r : ℕ}
    (ϑ : Fin r → F) (x : Fin (r + 1) → E) (i : Fin (r + 1)) :
    (((approxMatrix ϑ).map (algebraMap F E)) *ᵥ x) i =
      x i + algebraMap F E (Fin.snoc (α := fun _ ↦ F) ϑ 0 i) * x (Fin.last r) := by
  simp [approxMatrix, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib,
    Matrix.one_apply, apply_ite (algebraMap F E)]

private theorem det_approxMatrix {F : Type*} [Field F] {r : ℕ} (ϑ : Fin r → F) :
    (approxMatrix ϑ).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hi : i = Fin.last r
    · subst hi
      simp [approxMatrix]
    · simp [approxMatrix, hi]
  · intro i j hji
    have hj : j ≠ Fin.last r := ne_of_lt (lt_of_lt_of_le hji (Fin.le_last i))
    have hij : i ≠ j := fun h ↦ by simp [h] at hji
    simp [approxMatrix, hj, Matrix.one_apply_ne hij]

/-- **ES02 Lemma 9.1**, simultaneous approximation at `v₀`: for `ϑ ∈ Ω^r` and
`D > (r+1)^{r+1} 2^{r(r+1)/2}` there are an extension `E ⊆ Ω` containing the `ϑ_j` and `γ ∈ E^r`,
`γ₀ ∈ E^*`, with `|γ|_w ≤ 1/(r+1)` at the infinite places, `|γ|_w ≤ 1` at the finite places not
above `v₀`, and `|γ_j + ϑ_j γ₀|_w ≤ 1`, `|γ₀|_w ≤ (D ^ [K:ℚ]) ^ {e f}` above `v₀`. The proof is
EF13 Prop. 9.2 (Q2.4c) over `F = K(ϑ)` for the forms `X_j + ϑ_j X₀`, `X₀` above `v₀` with the
weight `D` on `X₀`, which gives `λ₁ < 1`, and Lemma 7.3 (Q2.4d) for a point of height `< 1`. -/
theorem exists_approx_fin (v₀ : FinitePlace K) {r : ℕ} (ϑ : Fin r → Ω) {D : ℝ}
    (hD : ((r : ℝ) + 1) ^ (r + 1) * √2 ^ ((r + 1) * r) < D) :
    ∃ (E : IntermediateField K Ω) (_ : NumberField E) (ϑE γ : Fin r → E) (γ₀ : E),
      (∀ j, (ϑE j : Ω) = ϑ j) ∧ γ₀ ≠ 0 ∧
      (∀ w : InfinitePlace E, w γ₀ ≤ ((r : ℝ) + 1)⁻¹ ∧ ∀ j, w (γ j) ≤ ((r : ℝ) + 1)⁻¹) ∧
      (∀ w : FinitePlace E, w.under K ≠ v₀ → w γ₀ ≤ 1 ∧ ∀ j, w (γ j) ≤ 1) ∧
      ∀ w : FinitePlace E, w.under K = v₀ →
        w γ₀ ≤ (D ^ finrank ℚ K) ^ w.localDegree K ∧ ∀ j, w (γ j + ϑE j * γ₀) ≤ 1 := by
  classical
  have hD0 : 0 < D := lt_of_le_of_lt (by positivity) hD
  set t : ℝ := (r : ℝ) + 1 with ht
  have ht0 : 0 < t := by positivity
  set F := IntermediateField.adjoin K (Set.range ϑ)
  have : NumberField F := Twist.numberField_adjoin_range (K := K) ϑ
  have : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.tower_top (K := K) F
  have hϑF : ∀ j, ϑ j ∈ F := fun j ↦ IntermediateField.subset_adjoin K _ ⟨j, rfl⟩
  set ϑF : Fin r → F := fun j ↦ ⟨ϑ j, hϑF j⟩
  set M := approxMatrix ϑF
  have hpb : ∀ v, 0 < FormSystem.paraBudget v₀ D v := fun v ↦ by
    unfold FormSystem.paraBudget
    split_ifs
    · positivity
    · exact one_pos
  let L : FormSystem F (Fin (r + 1)) :=
    { arch := fun _ ↦ 1
      arch_det_ne_zero := fun _ ↦ by simp
      fin := fun w ↦ if w.under K = v₀ then M else 1
      fin_det_ne_zero := fun w ↦ by split_ifs <;> simp [M, det_approxMatrix]
      finite_range_fin := ((Set.finite_singleton 1).insert M).subset <| by
        rintro _ ⟨w, rfl⟩
        dsimp only
        split_ifs <;> simp }
  let a : FormWeight F (Fin (r + 1)) :=
    { arch := fun _ _ ↦ t⁻¹
      arch_pos := fun _ _ ↦ inv_pos.mpr ht0
      fin := fun w i ↦
        if i = Fin.last r then FormSystem.paraBudget v₀ D (w.under K) ^ w.localDegree K else 1
      fin_pos := fun w i ↦ by
        split_ifs
        · exact pow_pos (hpb _) _
        · exact one_pos
      finite_setOf_fin_ne_one :=
        (FinitePlace.hasFiniteMulSupport_comp_under
          (FormSystem.hasFiniteMulSupport_paraBudget v₀ D)
          (fun w : FinitePlace F ↦ w.localDegree K)).subset fun w hw ↦ by
            refine fun h1 ↦ hw (funext fun i ↦ ?_)
            simp only at h1
            split_ifs <;> simp [h1] }
  -- `Δ_L = 1` and `∏ A = D / (r+1)^{r+1}`.
  have hdet : L.absDet = 1 := by
    have hfin : ∀ w : FinitePlace F, w (L.fin w).det = 1 := fun w ↦ by
      dsimp only [L]
      split_ifs <;> simp [M, det_approxMatrix]
    simp [FormSystem.absDet, FormSystem.mulDet, L, hfin]
  have hprod : a.absProd = (t⁻¹) ^ (r + 1) * D := by
    have hfin : ∀ w : FinitePlace F, ∏ i, a.fin w i =
        FormSystem.paraBudget v₀ D (w.under K) ^ w.localDegree K := fun w ↦ by
      simp [a]
    have hmul : a.mulProd = ((t⁻¹) ^ (r + 1) * D) ^ finrank ℚ F := by
      rw [FormWeight.mulProd, funext hfin,
        FinitePlace.finprod_under_pow_localDegree _
          (FormSystem.hasFiniteMulSupport_paraBudget v₀ D),
        FormSystem.finprod_paraBudget, ← pow_mul, Module.finrank_mul_finrank ℚ K F, mul_pow]
      congr 1
      simp only [a, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    rw [FormWeight.absProd, hmul, Real.pow_rpow_inv_natCast (by positivity) finrank_pos.ne']
  -- Minkowski: `λ₁ < 1`.
  have hmin := L.prod_successiveInf_le a (Ω := Ω) (n := r + 1) (Nat.succ_pos r)
  rw [hdet, hprod] at hmin
  have hRHS : √2 ^ ((r + 1) * (r + 1 - 1)) * (1 / ((t⁻¹) ^ (r + 1) * D)) < 1 := by
    rw [Nat.add_sub_cancel, one_div, mul_inv, inv_pow, inv_inv, ← mul_assoc,
      mul_comm (√2 ^ _), mul_inv_lt_iff₀ hD0, one_mul]
    exact hD
  set lam1 := L.successiveInf a Ω 1
  have hle : lam1 ^ (r + 1) ≤ ∏ i : Fin (r + 1), L.successiveInf a Ω (i + 1) := by
    rw [← Fin.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ heightInf_nonneg _) fun i _ ↦
      heightInf_mono (by omega) (by simp [Nat.succ_le_of_lt i.2])
  have hlam1 : lam1 < 1 := (pow_lt_one_iff_of_nonneg (heightInf_nonneg 1)
    (Nat.succ_ne_zero r)).1 (hle.trans_lt (hmin.trans_lt hRHS))
  obtain ⟨μ, hμ1, hμ2⟩ := exists_between hlam1
  obtain ⟨x, hxli, hxμ⟩ := exists_linearIndependent_of_heightInf_lt (Ω := Ω)
    (h := L.absMulHeight a) (i := 1) (by simp) hμ1
  have hx0 : x 0 ≠ 0 := hxli.ne_zero 0
  -- A multiple of `x` with local factors `≤ 1`.
  obtain ⟨E, hE, y, hy, hloc⟩ := L.exists_locallyLe_smul a (κ := Unit) (x := fun _ ↦ x 0)
    (fun _ ↦ hx0) (ρa := fun _ _ ↦ 1) (ρf := fun _ _ ↦ 1) (fun _ _ ↦ one_pos)
    (fun _ _ ↦ one_pos) (fun _ ↦ by simp [Function.HasFiniteMulSupport]) fun _ ↦ by
      simp only [one_pow, Finset.prod_const_one, finprod_one, mul_one, Real.one_rpow]
      exact (hxμ 0).trans_lt hμ2
  set Y := y ()
  have harch : ∀ (w : InfinitePlace E) i, w (Y i) ≤ t⁻¹ := fun w i ↦ by
    have h2 : w (Y i) / t⁻¹ ≤ L.archFactor a w Y := by
      unfold FormSystem.archFactor
      refine Finite.le_ciSup_of_le i (le_of_eq ?_)
      simp [L, a]
    have := h2.trans ((hloc ()).1 w)
    rwa [div_le_one (inv_pos.mpr ht0)] at this
  have hfin : ∀ (w : FinitePlace E) i,
      w (((L.fin (w.under F)).map (algebraMap F E) *ᵥ Y) i) /
        a.fin (w.under F) i ^ w.localDegree F ≤ 1 := fun w i ↦ by
    refine (Finite.le_ciSup_of_le (f := fun i ↦ w (((L.fin (w.under F)).map (algebraMap F E) *ᵥ
      Y) i) / a.fin (w.under F) i ^ w.localDegree F) i le_rfl).trans
      (((hloc ()).2 w).trans (by simp))
  have hunder : ∀ w : FinitePlace E, (w.under F).under K = w.under K := fun w ↦
    FinitePlace.under_under (K := K) (E := F) w
  have hoff : ∀ w : FinitePlace E, w.under K ≠ v₀ → ∀ i, w (Y i) ≤ 1 := fun w hw i ↦ by
    have := hfin w i
    simpa [L, a, hunder, hw, FormSystem.paraBudget] using this
  have hcast : ∀ w : FinitePlace E, w.under K = v₀ → ∀ j,
      w (Y j.castSucc + algebraMap F E (ϑF j) * Y (Fin.last r)) ≤ 1 := fun w hw j ↦ by
    have := hfin w j.castSucc
    simpa [L, a, hunder, hw, M, approxMatrix_map_mulVec, Fin.castSucc_ne_last] using this
  have hlast : ∀ w : FinitePlace E, w.under K = v₀ →
      w (Y (Fin.last r)) ≤ (D ^ finrank ℚ K) ^ w.localDegree K := fun w hw ↦ by
    have := hfin w (Fin.last r)
    simp only [L, a, hunder, hw, M, approxMatrix_map_mulVec, ite_true] at this
    rw [Fin.snoc_last, map_zero, zero_mul, add_zero, ← pow_mul, mul_comm,
      ← FinitePlace.localDegree_tower (K := K) (E := F) w] at this
    have hpv : FormSystem.paraBudget v₀ D v₀ = D ^ finrank ℚ K := by
      simp [FormSystem.paraBudget]
    rwa [hpv, div_le_one (by positivity)] at this
  -- `γ₀ ≠ 0`, by the product formula.
  have hY0 : Y ≠ 0 := by
    obtain ⟨β, hβ, hβx⟩ := hy ()
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
    intro h0
    have := hβx i
    rw [show y () i = 0 from congrFun h0 i, IntermediateField.coe_zero, eq_comm,
      mul_eq_zero] at this
    exact this.elim hβ hi
  have hγ₀ : Y (Fin.last r) ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hY0
    have hi' : Y i ≠ 0 := hi
    obtain ⟨j, rfl⟩ : ∃ j : Fin r, j.castSucc = i := by
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · exact ⟨j, rfl⟩
      · exact absurd h0 hi'
    have ht2 : 1 < t := by
      rw [ht, lt_add_iff_pos_left]
      exact_mod_cast j.pos
    have h1 : ∏ w : InfinitePlace E, w (Y j.castSucc) ^ w.mult ≤ t⁻¹ ^ finrank ℚ E := by
      rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod₀ (fun w _ ↦ by positivity) fun w _ ↦
        pow_le_pow_left₀ (by positivity) (harch w _) _
    have h2 : ∏ᶠ w : FinitePlace E, w (Y j.castSucc) ≤ 1 :=
      finprod_le_one_of_le (fun w ↦ by positivity) fun w ↦ by
        by_cases hw : w.under K = v₀
        · have := hcast w hw j
          rwa [h0, mul_zero, add_zero] at this
        · exact hoff w hw _
    have h3 : t⁻¹ ^ finrank ℚ E < 1 :=
      pow_lt_one₀ (inv_nonneg.mpr ht0.le) (inv_lt_one_of_one_lt₀ ht2) finrank_pos.ne'
    have hpf := NumberField.prod_abs_eq_one hi'
    have : (1 : ℝ) < 1 := calc
      (1 : ℝ) = _ := hpf.symm
      _ ≤ t⁻¹ ^ finrank ℚ E * 1 := mul_le_mul h1 h2 (finprod_nonneg fun w ↦ by positivity)
          (by positivity)
      _ < 1 := by rwa [mul_one]
    exact lt_irrefl _ this
  exact ⟨E.restrictScalars K, hE, fun j ↦ algebraMap F E (ϑF j), fun j ↦ Y j.castSucc,
    Y (Fin.last r), fun j ↦ rfl, hγ₀, fun w ↦ ⟨harch w _, fun j ↦ harch w _⟩,
    fun w hw ↦ ⟨hoff w hw _, fun j ↦ hoff w hw _⟩, fun w hw ↦ ⟨hlast w hw, hcast w hw⟩⟩

/-- ES02 Lemma 9.1 with the `ϑ_j` indexed by any finite type `κ`, `r = #κ`. -/
theorem exists_approx (v₀ : FinitePlace K) {κ : Type*} [Fintype κ] (ϑ : κ → Ω) {D : ℝ}
    (hD : ((Fintype.card κ : ℝ) + 1) ^ (Fintype.card κ + 1) *
      √2 ^ ((Fintype.card κ + 1) * Fintype.card κ) < D) :
    ∃ (E : IntermediateField K Ω) (_ : NumberField E) (ϑE γ : κ → E) (γ₀ : E),
      (∀ j, (ϑE j : Ω) = ϑ j) ∧ γ₀ ≠ 0 ∧
      (∀ w : InfinitePlace E, w γ₀ ≤ ((Fintype.card κ : ℝ) + 1)⁻¹ ∧
        ∀ j, w (γ j) ≤ ((Fintype.card κ : ℝ) + 1)⁻¹) ∧
      (∀ w : FinitePlace E, w.under K ≠ v₀ → w γ₀ ≤ 1 ∧ ∀ j, w (γ j) ≤ 1) ∧
      ∀ w : FinitePlace E, w.under K = v₀ →
        w γ₀ ≤ (D ^ finrank ℚ K) ^ w.localDegree K ∧ ∀ j, w (γ j + ϑE j * γ₀) ≤ 1 := by
  set e := Fintype.equivFin κ
  obtain ⟨E, hE, ϑE, γ, γ₀, h1, h2, h3, h4, h5⟩ := exists_approx_fin Ω v₀ (ϑ ∘ e.symm) hD
  refine ⟨E, hE, ϑE ∘ e, γ ∘ e, γ₀, fun j ↦ by simp [h1], h2, fun w ↦ ⟨(h3 w).1, fun j ↦
    (h3 w).2 _⟩, fun w hw ↦ ⟨(h4 w hw).1, fun j ↦ (h4 w hw).2 _⟩, fun w hw ↦
    ⟨(h5 w hw).1, fun j ↦ (h5 w hw).2 _⟩⟩

end Approx

/-! ### Local factors of linear combinations -/

/-! ### Blocks of equal infima -/

section Blocks

variable {n : ℕ} (lam : Fin n → ℝ)

/-- **The start of the block of `q`** (ES02 (9.14)): the number of `j` with `λ_j < λ_q`; for
nondecreasing `λ` these are the `j` below it. -/
noncomputable def blockStart (q : Fin n) : ℕ := (Finset.univ.filter fun j ↦ lam j < lam q).card

variable {lam} (hmono : Monotone lam)
include hmono

theorem blockStart_le (q : Fin n) : blockStart lam q ≤ q := by
  calc blockStart lam q ≤ (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < q).card := by
        refine Finset.card_le_card fun j hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra! h
        exact (hmono (Fin.le_iff_val_le_val.mpr h)).not_gt hj
    _ = q := by
        rw [Fin.card_filter_val_lt]
        omega

theorem le_of_blockStart_le {q i : Fin n} (hi : blockStart lam q ≤ i) : lam q ≤ lam i := by
  by_contra! h
  have hsub : Finset.Iic i ⊆ Finset.univ.filter fun j ↦ lam j < lam q := fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hmono (Finset.mem_Iic.mp hj)).trans_lt h
  have := Finset.card_le_card hsub
  rw [Fin.card_Iic] at this
  exact absurd (hi.trans_lt this) (lt_irrefl _)

/-- A block start other than `0` is a jump `λ_{r-1} < λ_r`. -/
theorem lt_of_blockStart {q : Fin n} (h0 : 0 < blockStart lam q) :
    lam ⟨blockStart lam q - 1, by have := blockStart_le hmono q; omega⟩ <
      lam ⟨blockStart lam q, by have := blockStart_le hmono q; omega⟩ := by
  set r := blockStart lam q
  have hrq : r ≤ q := blockStart_le hmono q
  refine lt_of_lt_of_le ?_ (le_of_blockStart_le hmono (le_refl r))
  by_contra! h
  have hsub : (Finset.univ.filter fun j ↦ lam j < lam q) ⊆
      Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < r - 1 := fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra! hj'
    exact (h.trans (hmono (Fin.le_iff_val_le_val.mpr hj'))).not_gt hj
  have := Finset.card_le_card hsub
  rw [Fin.card_filter_val_lt] at this
  change r ≤ min n (r - 1) at this
  omega

end Blocks

/-! ### The permutation of ES02 (9.24)–(9.33) -/

section Echelon

variable {Ω : Type*} [Field Ω] [Algebra K Ω] {n : ℕ}

/-- **An integral reduced echelon basis**: `W ⊆ Ωⁿ` is spanned by vectors `N_k ∈ Kⁿ`, `k < r`,
with `N_k(π m) = δ_km` for `k, m < r` and all entries of `v`-absolute value at most `1`. -/
def HasIntegralEchelon (v : FinitePlace K) (π : Equiv.Perm (Fin n)) (r : ℕ)
    (W : Submodule Ω (Fin n → Ω)) : Prop :=
  ∃ N : Fin n → Fin n → K,
    (∀ k m : Fin n, (k : ℕ) < r → (m : ℕ) < r → N k (π m) = if k = m then 1 else 0) ∧
    (∀ k c, v (N k c) ≤ 1) ∧
    W = Submodule.span Ω ((fun k ↦ algebraMap K Ω ∘ N k) '' {k | (k : ℕ) < r})

variable {v : FinitePlace K} {π : Equiv.Perm (Fin n)} {r : ℕ} {W : Submodule Ω (Fin n → Ω)}

/-- An echelon basis only depends on the first `r` pivots. -/
theorem HasIntegralEchelon.congr {π' : Equiv.Perm (Fin n)}
    (hπ : ∀ m : Fin n, (m : ℕ) < r → π' m = π m) (h : HasIntegralEchelon v π r W) :
    HasIntegralEchelon v π' r W := by
  obtain ⟨N, h1, h2, h3⟩ := h
  exact ⟨N, fun k m hk hm ↦ by rw [hπ m hm]; exact h1 k m hk hm, h2, h3⟩

omit [NumberField K] in
/-- **The graph relation** (ES02 (9.32)): a point of `W` is determined by its coordinates
`π k`, `k < r`, through the `N_k`. -/
theorem HasIntegralEchelon.apply_eq {N : Fin n → Fin n → K}
    (h1 : ∀ k m : Fin n, (k : ℕ) < r → (m : ℕ) < r → N k (π m) = if k = m then 1 else 0)
    {z : Fin n → Ω}
    (hz : z ∈ Submodule.span Ω ((fun k ↦ algebraMap K Ω ∘ N k) '' {k | (k : ℕ) < r}))
    (c : Fin n) :
    z c = ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < r),
      z (π k) * algebraMap K Ω (N k c) := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k₀, hk₀, rfl⟩ := hx
    have hmem : k₀ ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < r) := by simpa using hk₀
    rw [Finset.sum_eq_single_of_mem k₀ hmem]
    · simp [h1 k₀ k₀ hk₀ hk₀]
    · intro k hk hne
      have hk' : (k : ℕ) < r := (Finset.mem_filter.mp hk).2
      simp [h1 k₀ k hk₀ hk', Ne.symm hne]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy, add_mul, Finset.sum_add_distrib]
  | smul c' x _ hx => simp [hx, Finset.mul_sum, mul_assoc]

/-- The echelon vectors are linearly independent, so `dim W = r`. -/
theorem HasIntegralEchelon.finrank_eq (h : HasIntegralEchelon v π r W) :
    finrank Ω W = Fintype.card {k : Fin n // (k : ℕ) < r} := by
  obtain ⟨N, h1, -, rfl⟩ := h
  set u : {k : Fin n // (k : ℕ) < r} → Fin n → Ω := fun k ↦ algebraMap K Ω ∘ N k
  have hli : LinearIndependent Ω u := by
    let f : (Fin n → Ω) →ₗ[Ω] ({k : Fin n // (k : ℕ) < r} → Ω) :=
      LinearMap.pi fun m ↦ LinearMap.proj (π m)
    refine LinearIndependent.of_comp f ?_
    have hfu : f ∘ u = fun k ↦ Pi.basisFun Ω _ k := by
      funext k m
      simp only [Function.comp_apply, f, u, LinearMap.pi_apply, LinearMap.proj_apply,
        Pi.basisFun_apply, h1 k m k.2 m.2, Pi.single_apply, Subtype.ext_iff]
      split_ifs <;> simp_all [eq_comm]
    rw [hfu]
    exact (Pi.basisFun Ω _).linearIndependent
  rw [Set.image_eq_range]
  exact finrank_span_eq_card hli

/-- **One pivot step** (ES02 (9.24)–(9.31)): a vector `y ∈ Kⁿ` outside `W` extends an integral
echelon basis of `W` to one of `W + Ω y`, keeping the first `r` pivots. The new pivot is a
coordinate where `y` reduced by the `N_k` is largest, so the new vector is integral after
normalization, and the old ones stay integral after reduction because `v` is nonarchimedean. -/
theorem HasIntegralEchelon.exists_sup (h : HasIntegralEchelon v π r W) (hr : r < n)
    {y : Fin n → K} (hy : algebraMap K Ω ∘ y ∉ W) :
    ∃ π' : Equiv.Perm (Fin n), (∀ m : Fin n, (m : ℕ) < r → π' m = π m) ∧
      HasIntegralEchelon v π' (r + 1) (W ⊔ Submodule.span Ω {algebraMap K Ω ∘ y}) := by
  classical
  obtain ⟨N, h1, h2, rfl⟩ := h
  set Sr := Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < r)
  have hSr : ∀ k, k ∈ Sr ↔ (k : ℕ) < r := fun k ↦ by simp [Sr]
  set φ : Fin n → Fin n → Ω := fun k ↦ algebraMap K Ω ∘ N k
  set z : Fin n → K := y - ∑ k ∈ Sr, y (π k) • N k
  have hz0 : ∀ m : Fin n, (m : ℕ) < r → z (π m) = 0 := by
    intro m hm
    simp only [z, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem m ((hSr m).mpr hm), h1 m m hm hm]
    · simp
    intro k hk hne
    rw [h1 k m ((hSr k).mp hk) hm]
    simp [hne]
  have hY : algebraMap K Ω ∘ y = algebraMap K Ω ∘ z + ∑ k ∈ Sr, algebraMap K Ω (y (π k)) • φ k := by
    funext c
    simp [z, φ, Finset.sum_apply, Algebra.smul_def]
  have hφW : ∀ k ∈ Sr, φ k ∈ Submodule.span Ω (φ '' {k | (k : ℕ) < r}) := fun k hk ↦
    Submodule.subset_span ⟨k, (hSr k).mp hk, rfl⟩
  have hsumW : ∑ k ∈ Sr, algebraMap K Ω (y (π k)) • φ k ∈
      Submodule.span Ω (φ '' {k | (k : ℕ) < r}) :=
    Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ (hφW k hk)
  have hzne : z ≠ 0 := by
    intro hz
    apply hy
    rw [hY, hz]
    simpa using hsumW
  have : Nonempty (Fin n) := ⟨⟨r, hr⟩⟩
  obtain ⟨c₀, -, hc₀⟩ := Finset.exists_max_image Finset.univ (fun c ↦ v (z c))
    Finset.univ_nonempty
  have hzc₀ : z c₀ ≠ 0 := by
    obtain ⟨c, hc⟩ := Function.ne_iff.mp hzne
    intro h0
    have := hc₀ c (Finset.mem_univ _)
    rw [h0, map_zero] at this
    exact hc (by simpa using le_antisymm this (by positivity))
  have hvc₀ : 0 < v (z c₀) :=
    lt_of_le_of_ne (by positivity) fun h ↦ hzc₀ (by simpa using h.symm)
  have hc₀π : ∀ m : Fin n, (m : ℕ) < r → π m ≠ c₀ := fun m hm h ↦ hzc₀ (h ▸ hz0 m hm)
  set p : Fin n := ⟨r, hr⟩
  have hmp : ∀ m : Fin n, (m : ℕ) < r → m ≠ p := fun m hm h ↦ by
    rw [h] at hm
    exact lt_irrefl r hm
  set π' : Equiv.Perm (Fin n) := π.trans (Equiv.swap (π p) c₀)
  have hπ'm : ∀ m : Fin n, (m : ℕ) < r → π' m = π m := fun m hm ↦
    Equiv.swap_apply_of_ne_of_ne (π.injective.ne (hmp m hm)) (hc₀π m hm)
  have hπ'p : π' p = c₀ := Equiv.swap_apply_left _ _
  set z' : Fin n → K := (z c₀)⁻¹ • z
  have hz'c₀ : z' c₀ = 1 := by simp [z', hzc₀]
  have hz'π : ∀ m : Fin n, (m : ℕ) < r → z' (π m) = 0 := fun m hm ↦ by simp [z', hz0 m hm]
  have hz'v : ∀ c, v (z' c) ≤ 1 := fun c ↦ by
    simp only [z', Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    rw [inv_mul_le_iff₀ hvc₀, mul_one]
    exact hc₀ c (Finset.mem_univ _)
  set N' : Fin n → Fin n → K := fun k ↦ if k = p then z' else N k - N k c₀ • z'
  set φ' : Fin n → Fin n → Ω := fun k ↦ algebraMap K Ω ∘ N' k
  have hφ'p : φ' p = (algebraMap K Ω (z c₀))⁻¹ • algebraMap K Ω ∘ z := by
    funext c
    simp [φ', N', z']
  have hφ'k : ∀ k, k ≠ p → φ' k = φ k - algebraMap K Ω (N k c₀) • φ' p := fun k hk ↦ by
    funext c
    simp [φ', N', φ, hk, Algebra.smul_def]
  refine ⟨π', hπ'm, N', fun k m hk hm ↦ ?_, fun k c ↦ ?_, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | hm
    · simp [N', hmp k hk, hπ'm m hm, h1 k m hk hm, hz'π m hm]
    · rw [show m = p from Fin.ext hm]
      simp [N', hmp k hk, hπ'p, hz'c₀]
    · rw [show k = p from Fin.ext hk]
      simp [N', hπ'm m hm, hz'π m hm, (hmp m hm).symm]
    · rw [show k = p from Fin.ext hk, show m = p from Fin.ext hm]
      simp [N', hπ'p, hz'c₀]
  · by_cases hk : k = p
    · simpa [N', hk] using hz'v c
    · simp only [N', hk, ite_false]
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_add_neg]
      refine (FinitePlace.add_le v _ _).trans (max_le (h2 k c) ?_)
      rw [map_neg_eq_map, map_mul]
      exact (mul_le_mul (h2 k c₀) (hz'v c) (by positivity) zero_le_one).trans_eq (one_mul 1)
  · change _ = Submodule.span Ω (φ' '' {k | (k : ℕ) < r + 1})
    have hp : (p : ℕ) < r + 1 := Nat.lt_succ_self r
    have hφ'mem : ∀ k : Fin n, (k : ℕ) < r + 1 →
        φ' k ∈ Submodule.span Ω (φ' '' {k | (k : ℕ) < r + 1}) := fun k hk ↦
      Submodule.subset_span ⟨k, hk, rfl⟩
    have hφin : ∀ k ∈ Sr, φ k ∈ Submodule.span Ω (φ' '' {k | (k : ℕ) < r + 1}) := by
      intro k hk
      have hk' := (hSr k).mp hk
      have : φ k = φ' k + algebraMap K Ω (N k c₀) • φ' p := by
        rw [hφ'k k (hmp k hk')]
        abel
      rw [this]
      exact Submodule.add_mem _ (hφ'mem k (by omega)) (Submodule.smul_mem _ _ (hφ'mem p hp))
    have hzφ : algebraMap K Ω ∘ z = algebraMap K Ω (z c₀) • φ' p := by
      rw [hφ'p, smul_smul, mul_inv_cancel₀ (by simpa using hzc₀), one_smul]
    apply le_antisymm
    · refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨k, hk, rfl⟩
        exact hφin k ((hSr k).mpr hk)
      · rintro _ rfl
        rw [SetLike.mem_coe, hY, hzφ]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hφ'mem p hp))
          (Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ (hφin k hk))
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, hk, rfl⟩
      have hpmem : φ' p ∈ Submodule.span Ω (φ '' {k | (k : ℕ) < r}) ⊔
          Submodule.span Ω {algebraMap K Ω ∘ y} := by
        have : algebraMap K Ω ∘ z = algebraMap K Ω ∘ y -
            ∑ k ∈ Sr, algebraMap K Ω (y (π k)) • φ k := by
          rw [hY]
          abel
        rw [hφ'p, this]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
          (Submodule.mem_sup_left hsumW))
      by_cases hkp : k = p
      · rw [hkp]
        exact hpmem
      · have hk' : (k : ℕ) < r := by
          have : (k : ℕ) ≠ r := fun h ↦ hkp (Fin.ext h)
          have hk2 : (k : ℕ) < r + 1 := hk
          omega
        rw [SetLike.mem_coe, hφ'k k hkp]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨k, hk', rfl⟩))
          (Submodule.smul_mem _ _ hpmem)

theorem _root_.Fin.card_subtype_val_lt {n r : ℕ} (hr : r ≤ n) :
    Fintype.card {k : Fin n // (k : ℕ) < r} = r := by
  rw [Fintype.card_subtype]
  simp [Fin.card_filter_val_lt, hr]

/-- **Several pivot steps**: an integral echelon basis of `W ⊆ W'`, `W'` defined over `K`, extends
to one of `W'`, keeping the first `r` pivots. -/
theorem HasIntegralEchelon.exists_of_le {W' : Submodule Ω (Fin n → Ω)}
    (hdef : W'.IsDefinedOver K) : ∀ (d r : ℕ) (π : Equiv.Perm (Fin n))
      (W : Submodule Ω (Fin n → Ω)), finrank Ω W' = r + d → r ≤ n →
      HasIntegralEchelon v π r W → W ≤ W' →
      ∃ π' : Equiv.Perm (Fin n), (∀ m : Fin n, (m : ℕ) < r → π' m = π m) ∧
        HasIntegralEchelon v π' (finrank Ω W') W' := by
  intro d
  induction d with
  | zero =>
    intro r π W hd hr h hWW
    have hfr : finrank Ω W = r := h.finrank_eq.trans (Fin.card_subtype_val_lt hr)
    obtain rfl : W = W' := Submodule.eq_of_le_of_finrank_eq hWW (by omega)
    exact ⟨π, fun _ _ ↦ rfl, by rwa [hfr]⟩
  | succ d ih =>
    intro r π W hd hr h hWW
    obtain ⟨s, hs⟩ := hdef
    have hfr : finrank Ω W = r := h.finrank_eq.trans (Fin.card_subtype_val_lt hr)
    obtain ⟨y, hys, hyW⟩ : ∃ y ∈ s, algebraMap K Ω ∘ y ∉ W := by
      by_contra! hall
      have hle : W' ≤ W := by
        rw [← hs]
        exact Submodule.span_le.mpr fun _ ⟨y, hy, hyx⟩ ↦ hyx ▸ hall y hy
      have := Submodule.finrank_mono hle
      omega
    have hrn : r < n := by
      have := Submodule.finrank_le W'
      rw [Module.finrank_fin_fun] at this
      omega
    obtain ⟨π₁, hπ₁, h₁⟩ := h.exists_sup hrn hyW
    have hle : W ⊔ Submodule.span Ω {algebraMap K Ω ∘ y} ≤ W' := by
      refine sup_le hWW (Submodule.span_le.mpr ?_)
      rintro _ rfl
      rw [← hs]
      exact Submodule.subset_span ⟨y, hys, rfl⟩
    obtain ⟨π', hπ', h'⟩ := ih (r + 1) π₁ _ (by omega) hrn h₁ hle
    exact ⟨π', fun m hm ↦ (hπ' m (by omega)).trans (hπ₁ m hm), h'⟩

/-- `⊥` has the empty echelon basis. -/
theorem hasIntegralEchelon_bot (v : FinitePlace K) (π : Equiv.Perm (Fin n)) :
    HasIntegralEchelon (Ω := Ω) v π 0 ⊥ :=
  ⟨0, fun _ _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ ↦ by simp, by simp⟩

/-- **The permutation of ES02 (9.24)–(9.33)**: for nested subspaces `W_r ⊆ Ωⁿ` of dimension `r`
defined over `K`, `r` in a finite set `R`, one permutation `π` gives each `W_r` an integral echelon
basis with pivots `π 0, …, π (r-1)`. ES02 build `π` from the top with relations; here it is built
from the bottom by row reduction with the largest pivot. -/
theorem exists_perm_hasIntegralEchelon (v : FinitePlace K) (R : Finset ℕ)
    (W : ℕ → Submodule Ω (Fin n → Ω)) (hdef : ∀ r ∈ R, (W r).IsDefinedOver K)
    (hdim : ∀ r ∈ R, finrank Ω (W r) = r) (hmono : ∀ r ∈ R, ∀ r' ∈ R, r ≤ r' → W r ≤ W r') :
    ∃ π : Equiv.Perm (Fin n), ∀ r ∈ R, HasIntegralEchelon v π r (W r) := by
  classical
  have hrn : ∀ r ∈ R, r ≤ n := fun r hr ↦ by
    have := Submodule.finrank_le (W r)
    rwa [Module.finrank_fin_fun, hdim r hr] at this
  have key : ∀ r, r ∈ R → ∃ π : Equiv.Perm (Fin n), ∀ r' ∈ R, r' ≤ r →
      HasIntegralEchelon v π r' (W r') := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro hr
      set R' := R.filter (· < r)
      -- the previous level `r₀` (or `0` with `⊥`), and its permutation
      obtain ⟨r₀, π₀, W₀, hr₀, hW₀, h₀, hprev⟩ : ∃ (r₀ : ℕ) (π₀ : Equiv.Perm (Fin n))
          (W₀ : Submodule Ω (Fin n → Ω)), r₀ ≤ r ∧ W₀ ≤ W r ∧ HasIntegralEchelon v π₀ r₀ W₀ ∧
          ∀ r' ∈ R, r' < r → r' ≤ r₀ ∧ HasIntegralEchelon v π₀ r' (W r') := by
        by_cases hR' : R'.Nonempty
        · set r₀ := R'.max' hR'
          have hr₀ : r₀ ∈ R ∧ r₀ < r := Finset.mem_filter.mp (R'.max'_mem hR')
          obtain ⟨π₀, h₀⟩ := ih r₀ hr₀.2 hr₀.1
          exact ⟨r₀, π₀, W r₀, hr₀.2.le, hmono _ hr₀.1 _ hr hr₀.2.le, h₀ r₀ hr₀.1 le_rfl,
            fun r' hr' hlt ↦ have hle := R'.le_max' r' (Finset.mem_filter.mpr ⟨hr', hlt⟩)
              ⟨hle, h₀ r' hr' hle⟩⟩
        · refine ⟨0, 1, ⊥, Nat.zero_le _, bot_le, hasIntegralEchelon_bot v 1,
            fun r' hr' hlt ↦ absurd ⟨r', Finset.mem_filter.mpr ⟨hr', hlt⟩⟩ hR'⟩
      obtain ⟨π, hπ, h⟩ := HasIntegralEchelon.exists_of_le (hdef r hr) (r - r₀) r₀ π₀ W₀
        (by rw [hdim r hr]; omega) (hr₀.trans (hrn r hr)) h₀ hW₀
      rw [hdim r hr] at h
      refine ⟨π, fun r' hr' hle ↦ ?_⟩
      rcases hle.lt_or_eq with hlt | rfl
      · obtain ⟨hle', h'⟩ := hprev r' hr' hlt
        exact h'.congr fun m hm ↦ hπ m (lt_of_lt_of_le hm hle')
      · exact h
  by_cases hR : R.Nonempty
  · obtain ⟨π, hπ⟩ := key _ (R.max'_mem hR)
    exact ⟨π, fun r hr ↦ hπ r hr (R.le_max' r hr)⟩
  · exact ⟨1, fun r hr ↦ absurd ⟨r, hr⟩ hR⟩

end Echelon

namespace FormSystem

section Combination

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (L : FormSystem K ι) (a : FormWeight K ι)
  {E : Type*} [Field E] [NumberField E] [Algebra K E]

omit [NumberField E] in
/-- The triangle inequality for the local factor at an infinite place. -/
theorem archFactor_sum_smul_le {κ : Type*} (s : Finset κ) (w : InfinitePlace E) (c : κ → E)
    (x : κ → ι → E) :
    L.archFactor a w (∑ j ∈ s, c j • x j) ≤ ∑ j ∈ s, w (c j) * L.archFactor a w (x j) := by
  refine Real.iSup_le (fun i ↦ ?_) (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (by positivity) (L.archFactor_nonneg a w _))
  set M := (L.arch (w.comap (algebraMap K E))).map (algebraMap K E)
  have hA := a.arch_pos (w.comap (algebraMap K E)) i
  rw [Matrix.mulVec_sum, Finset.sum_apply, div_le_iff₀ hA, Finset.sum_mul]
  refine (AbsoluteValue.sum_le _ _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have h1 : w ((M *ᵥ x j) i) ≤ L.archFactor a w (x j) * a.arch (w.comap (algebraMap K E)) i := by
    rw [← div_le_iff₀ hA]
    exact Finite.le_ciSup_of_le i le_rfl
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The ultrametric inequality for the local factor at a finite place. -/
theorem finFactor_sum_smul_le {κ : Type*} (s : Finset κ) (w : FinitePlace E) (c : κ → E)
    (x : κ → ι → E) {M : ℝ} (hM : 0 ≤ M) (h : ∀ j ∈ s, w (c j) * L.finFactor a w (x j) ≤ M) :
    L.finFactor a w (∑ j ∈ s, c j • x j) ≤ M := by
  refine Real.iSup_le (fun i ↦ ?_) hM
  set P := (L.fin (w.under K)).map (algebraMap K E)
  have hA : 0 < a.fin (w.under K) i ^ w.localDegree K := pow_pos (a.fin_pos _ i) _
  rw [Matrix.mulVec_sum, Finset.sum_apply, div_le_iff₀ hA]
  refine w.apply_sum_le s (by positivity) fun j hj ↦ ?_
  have h1 : w ((P *ᵥ x j) i) ≤ L.finFactor a w (x j) * a.fin (w.under K) i ^ w.localDegree K := by
    rw [← div_le_iff₀ hA]
    exact Finite.le_ciSup_of_le i le_rfl
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul]
  calc w (c j) * w ((P *ᵥ x j) i)
      ≤ w (c j) * (L.finFactor a w (x j) * a.fin (w.under K) i ^ w.localDegree K) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = w (c j) * L.finFactor a w (x j) * a.fin (w.under K) i ^ w.localDegree K := by ring
    _ ≤ M * a.fin (w.under K) i ^ w.localDegree K := mul_le_mul_of_nonneg_right (h j hj) hA.le

end Combination

/-! ### Davenport bounds -/

section Bounds

variable {Ω : Type*} [Field Ω] [Algebra K Ω] {n : ℕ} (L : FormSystem K (Fin n))
  (a : FormWeight K (Fin n)) (v₀ : FinitePlace K)

/-- **The bounds of EF13 (11.6), (11.7)** for `x ∈ Ωⁿ` over a finite extension `E ⊆ Ω`
containing its coordinates: the local factors are at most `1/n` at the infinite places and at most
`1` at the finite places not above `v₀`, and the coordinates satisfy `|x_i|_w ≤ (b_i ^ [K:ℚ]) ^
{e f}` at the places above `v₀` (`‖x_i‖_w ≤ b_i ^ {d(w|v₀)}` absolutely). -/
def DavenportLe (E : IntermediateField K Ω) [NumberField E] (b : Fin n → ℝ) (x : Fin n → Ω) :
    Prop :=
  ∃ hx : ∀ i, x i ∈ E,
    (∀ w : InfinitePlace E, L.archFactor a w (fun i ↦ ⟨x i, hx i⟩) ≤ (n : ℝ)⁻¹) ∧
    (∀ w : FinitePlace E, w.under K ≠ v₀ → L.finFactor a w (fun i ↦ ⟨x i, hx i⟩) ≤ 1) ∧
    ∀ w : FinitePlace E, w.under K = v₀ → ∀ i,
      w ⟨x i, hx i⟩ ≤ (b i ^ finrank ℚ K) ^ w.localDegree K

variable {L a v₀}

/-- The bounds pass to larger fields. -/
theorem DavenportLe.mono {E E' : IntermediateField K Ω} [NumberField E] [NumberField E']
    (hEE : E ≤ E') {b : Fin n → ℝ} {x : Fin n → Ω}
    (h : L.DavenportLe a v₀ E b x) : L.DavenportLe a v₀ E' b x := by
  obtain ⟨hx, h1, h2, h3⟩ := h
  let : Algebra E E' := (IntermediateField.inclusion hEE).toAlgebra
  have : IsScalarTower K E E' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hy : (fun i ↦ (⟨x i, hEE (hx i)⟩ : E')) = algebraMap E E' ∘ fun i ↦ ⟨x i, hx i⟩ := rfl
  refine ⟨fun i ↦ hEE (hx i), fun w ↦ ?_, fun w hw ↦ ?_, fun w hw i ↦ ?_⟩
  · rw [hy, archFactor_algebraMap]
    exact h1 _
  · rw [hy, finFactor_algebraMap]
    exact pow_le_one₀ (L.finFactor_nonneg a _ _)
      (h2 _ (by rwa [FinitePlace.under_under (K := K) (E := E) w]))
  · have hy' : (⟨x i, hEE (hx i)⟩ : E') = algebraMap E E' ⟨x i, hx i⟩ := rfl
    rw [hy', FinitePlace.apply_algebraMap w (w.under E),
      FinitePlace.localDegree_tower (K := K) (E := E) w, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      (h3 _ (by rwa [FinitePlace.under_under (K := K) (E := E) w]) i) _

variable [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]

/-- **One step of Davenport's construction** (ES02 (9.35)–(9.48), EF13 Lemma 11.3). Let `g_q`
satisfy the bounds with `B λ_q` above `v₀`, let `h_j` (`j < r ≤ q`) satisfy them with
`D B min(λ_i, λ_j)` at the coordinate `π i` and span the same space `W` as the `g_j`, `j < r`,
and let `W` be the graph over the coordinates `π k`, `k < r`, of a matrix `A` over `K` with
`|A|_{v₀} ≤ 1`. If `λ_q ≤ λ_i` for `i ≥ r`, then `h_q = γ₀ g_q + Σ_j γ_j h_j` satisfies the bounds
with `D B min(λ_i, λ_q)`, the `γ` from ES02 Lemma 9.1 for the coefficients `ϑ_j` of the point of
`W` agreeing with `g_q` at the coordinates `π k`, `k < r`. -/
theorem exists_davenport_step {lam : Fin n → ℝ} (hlam0 : ∀ j, 0 ≤ lam j) (hmono : Monotone lam)
    {B D : ℝ} (hB : 0 ≤ B) (hD : ∀ r < n, ((r : ℝ) + 1) ^ (r + 1) * √2 ^ ((r + 1) * r) < D)
    (π : Equiv.Perm (Fin n)) {g : Fin n → Fin n → Ω} (hgli : LinearIndependent Ω g) (q : Fin n)
    {r : ℕ} (hrq : r ≤ q) (hlamq : ∀ i : Fin n, r ≤ i → lam q ≤ lam i)
    (A : Fin n → Fin n → K) (hA0 : ∀ i k : Fin n, r ≤ k → A i k = 0)
    (hA1 : ∀ i k, v₀ (A i k) ≤ 1)
    (hAW : ∀ z ∈ Submodule.span Ω (g '' {j | (j : ℕ) < r}), ∀ i : Fin n, r ≤ i →
      z (π i) = ∑ k, algebraMap K Ω (A i k) * z (π k))
    {E : IntermediateField K Ω} [NumberField E]
    (hgE : L.DavenportLe a v₀ E (fun _ ↦ B * lam q) (g q)) {h : Fin n → Fin n → Ω}
    (hhE : ∀ j : Fin n, (j : ℕ) < r →
      L.DavenportLe a v₀ E (fun c ↦ D * B * min (lam (π.symm c)) (lam j)) (h j))
    (hspan : Submodule.span Ω (h '' {j | (j : ℕ) < r}) =
      Submodule.span Ω (g '' {j | (j : ℕ) < r})) :
    ∃ (E' : IntermediateField K Ω) (_ : NumberField E'), E ≤ E' ∧ ∃ x : Fin n → Ω,
      L.DavenportLe a v₀ E' (fun c ↦ D * B * min (lam (π.symm c)) (lam q)) x ∧
      ∃ c : Ω, c ≠ 0 ∧ x - c • g q ∈ Submodule.span Ω (h '' {j | (j : ℕ) < r}) := by
  classical
  set S : Set (Fin n) := {j | (j : ℕ) < r}
  set W := Submodule.span Ω (g '' S) with hWdef
  -- The coordinates `π k`, `k < r`, determine the points of `W`.
  have hinj : ∀ z ∈ W, (∀ k : Fin n, (k : ℕ) < r → z (π k) = 0) → z = 0 := by
    intro z hz h0
    funext c
    obtain ⟨i, rfl⟩ := π.surjective c
    by_cases hi : (i : ℕ) < r
    · exact h0 i hi
    · rw [hAW z hz i (not_lt.mp hi), Pi.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : (k : ℕ) < r
      · rw [h0 k hk, mul_zero]
      · rw [hA0 i k (not_lt.mp hk), map_zero, zero_mul]
  -- So, by dimension, some `z ∈ W` agrees with `g_q` there.
  obtain ⟨z, hzW, hzg⟩ : ∃ z ∈ W, ∀ k : Fin n, (k : ℕ) < r → z (π k) = g q (π k) := by
    let P : W →ₗ[Ω] (S → Ω) :=
      (LinearMap.pi fun k : S ↦ LinearMap.proj (π k)) ∘ₗ W.subtype
    have hPinj : Function.Injective P := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro z hz
      exact Subtype.ext (hinj z z.2 fun k hk ↦ congrFun hz ⟨k, hk⟩)
    have hdim : finrank Ω W = finrank Ω (S → Ω) := by
      rw [Module.finrank_fintype_fun_eq_card, hWdef, Set.image_eq_range]
      exact finrank_span_eq_card (hgli.comp _ Subtype.val_injective)
    obtain ⟨z, hz⟩ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hPinj
        (fun k ↦ g q (π k))
    exact ⟨z, z.2, fun k hk ↦ congrFun hz ⟨k, hk⟩⟩
  have hzh : z ∈ Submodule.span Ω (Set.range fun j : S ↦ h j) := by
    rw [← Set.image_eq_range]
    exact hspan ▸ hzW
  obtain ⟨θ, hθ⟩ := Submodule.mem_span_range_iff_exists_fun Ω |>.mp hzh
  -- ES02 Lemma 9.1 for the `θ_j`.
  have hcard : Fintype.card S < n := by
    refine (Fintype.card_subtype_lt (p := (· ∈ S)) (x := q) ?_).trans_eq (Fintype.card_fin n)
    simpa [S] using hrq
  obtain ⟨Eγ, hEγ, ϑE, γ, γ₀, hϑE, hγ₀, hγa, hγf, hγv⟩ := exists_approx Ω v₀ θ (hD _ hcard)
  -- The common field `E' = E ⊔ E_γ`.
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  have : FiniteDimensional K Eγ := Module.Finite.of_restrictScalars_finite ℚ K Eγ
  set E' := E ⊔ Eγ
  have : FiniteDimensional K E' := IntermediateField.finiteDimensional_sup E Eγ
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : NumberField E' := { to_finiteDimensional := Module.Finite.trans K _ }
  have hE1 : E ≤ E' := le_sup_left
  have hE2 : Eγ ≤ E' := le_sup_right
  obtain ⟨hgx, hg1, hg2, hg3⟩ := hgE.mono hE1
  choose hhx hh1 hh2 hh3 using fun j : S ↦ (hhE j j.2).mono hE1
  set ι' := IntermediateField.inclusion hE2
  -- Bounds for the coefficients over `E'`.
  have hca : ∀ w : InfinitePlace E', w (ι' γ₀) ≤ ((Fintype.card S : ℝ) + 1)⁻¹ ∧
      ∀ j, w (ι' (γ j)) ≤ ((Fintype.card S : ℝ) + 1)⁻¹ := fun w ↦
    hγa (w.comap (ι' : Eγ →+* E'))
  have hcf : ∀ w : FinitePlace E', w.under K ≠ v₀ → w (ι' γ₀) ≤ 1 ∧ ∀ j, w (ι' (γ j)) ≤ 1 := by
    intro w hw
    have key : ∀ z : Eγ, (∀ u : FinitePlace Eγ, u.under K ≠ v₀ → u z ≤ 1) → w (ι' z) ≤ 1 := by
      intro z hz
      have := FinitePlace.apply_inclusion_le hE2 w z (b := 1) fun u hu ↦ by
        rw [one_pow]
        exact hz u (by rw [hu]; exact hw)
      rwa [one_pow] at this
    exact ⟨key _ fun u hu ↦ (hγf u hu).1, fun j ↦ key _ fun u hu ↦ (hγf u hu).2 j⟩
  have hcv : ∀ w : FinitePlace E', w.under K = v₀ →
      w (ι' γ₀) ≤ (D ^ finrank ℚ K) ^ w.localDegree K ∧
        ∀ j, w (ι' (γ j) + ι' (ϑE j) * ι' γ₀) ≤ 1 := by
    intro w hw
    refine ⟨FinitePlace.apply_inclusion_le hE2 w γ₀ fun u hu ↦ (hγv u (hu.trans hw)).1,
      fun j ↦ ?_⟩
    have := FinitePlace.apply_inclusion_le hE2 w (γ j + ϑE j * γ₀) (b := 1) fun u hu ↦ by
      rw [one_pow]
      exact (hγv u (hu.trans hw)).2 j
    rwa [one_pow, map_add, map_mul] at this
  -- The new point `y = γ₀ g_q + Σ_j γ_j h_j`.
  set gq : Fin n → E' := fun i ↦ ⟨g q i, hgx i⟩
  set hj : S → Fin n → E' := fun j i ↦ ⟨h j i, hhx j i⟩
  set cc : Option S → E' := fun o ↦ o.elim (ι' γ₀) fun j ↦ ι' (γ j)
  set xx : Option S → Fin n → E' := fun o ↦ o.elim gq hj
  set y : Fin n → E' := ∑ o, cc o • xx o
  have hy : ∀ i, (y i : Ω) = (γ₀ : Ω) * g q i + ∑ j : S, (γ j : Ω) * h j i := by
    intro i
    simp [y, cc, xx, gq, hj, Fintype.sum_option, ι']
  refine ⟨E', inferInstance, hE1, fun i ↦ y i, ⟨fun i ↦ (y i).2, fun w ↦ ?_, fun w hw ↦ ?_, ?_⟩,
    γ₀, fun h0 ↦ hγ₀ (Subtype.ext h0), ?_⟩
  · change L.archFactor a w y ≤ _
    refine (L.archFactor_sum_smul_le a _ w cc xx).trans ?_
    have hterm : ∀ o, w (cc o) * L.archFactor a w (xx o) ≤
        ((Fintype.card S : ℝ) + 1)⁻¹ * (n : ℝ)⁻¹ := by
      rintro (_ | j)
      · exact mul_le_mul (hca w).1 (hg1 w) (L.archFactor_nonneg a w _) (by positivity)
      · exact mul_le_mul ((hca w).2 j) (hh1 j w) (L.archFactor_nonneg a w _) (by positivity)
    calc ∑ o, w (cc o) * L.archFactor a w (xx o)
        ≤ ∑ _o : Option S, ((Fintype.card S : ℝ) + 1)⁻¹ * (n : ℝ)⁻¹ :=
          Finset.sum_le_sum fun o _ ↦ hterm o
      _ = (n : ℝ)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, nsmul_eq_mul,
            ← mul_assoc, Nat.cast_add, Nat.cast_one, mul_inv_cancel₀ (by positivity), one_mul]
  · change L.finFactor a w y ≤ 1
    refine L.finFactor_sum_smul_le a _ w cc xx zero_le_one fun o _ ↦ ?_
    rcases o with _ | j
    · exact (mul_le_mul (hcf w hw).1 (hg2 w hw) (L.finFactor_nonneg a w _)
        zero_le_one).trans_eq (one_mul 1)
    · exact (mul_le_mul ((hcf w hw).2 j) (hh2 j w hw) (L.finFactor_nonneg a w _)
        zero_le_one).trans_eq (one_mul 1)
  · intro w hw c
    obtain ⟨i, rfl⟩ := π.surjective c
    change w (y (π i)) ≤
      ((D * B * min (lam (π.symm (π i))) (lam q)) ^ finrank ℚ K) ^ w.localDegree K
    rw [Equiv.symm_apply_apply]
    have hD0 : 0 ≤ D := zero_le_one.trans (by simpa using (hD 0 q.pos).le)
    have hDB : 0 ≤ D * B := mul_nonneg hD0 hB
    set G := ((B * lam q) ^ finrank ℚ K) ^ w.localDegree K
    set T := ((D * B * min (lam i) (lam q)) ^ finrank ℚ K) ^ w.localDegree K
    have hT : 0 ≤ T := pow_nonneg (pow_nonneg (mul_nonneg hDB (le_min (hlam0 i) (hlam0 q))) _) _
    -- `y_{π i} = γ₀ e + Σ_j (γ_j + θ_j γ₀) h_{j, π i}`, `e = g_{q, π i} - Σ_j θ_j h_{j, π i}`.
    set θ' : S → E' := fun j ↦ ι' (ϑE j)
    set e : E' := gq (π i) - ∑ j, θ' j * hj j (π i) with he
    have hdec : y (π i) = ι' γ₀ * e + ∑ j, (ι' (γ j) + θ' j * ι' γ₀) * hj j (π i) := by
      have h1 : y (π i) = ι' γ₀ * gq (π i) + ∑ j, ι' (γ j) * hj j (π i) := by
        simp [y, cc, xx, Fintype.sum_option, Finset.sum_apply]
      have h2 : ∑ j, θ' j * ι' γ₀ * hj j (π i) = ι' γ₀ * ∑ j, θ' j * hj j (π i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, he]
      simp only [add_mul, Finset.sum_add_distrib, h2]
      ring
    -- `e = 0` at the coordinates `π i`, `i < r`, and `e = g_{q, π i} - Σ_k A_ik g_{q, π k}`
    -- otherwise, since `z = Σ_j θ_j h_j ∈ W` agrees with `g_q` at the `π k`, `k < r`.
    have hecoe : (e : Ω) = g q (π i) - z (π i) := by
      rw [← hθ]
      simp [he, θ', gq, hj, hϑE, Finset.sum_apply, ι']
    have hG : 0 ≤ G := pow_nonneg (pow_nonneg (mul_nonneg hB (hlam0 q)) _) _
    have hgq : ∀ c, w (gq c) ≤ G := fun c ↦ hg3 w hw c
    have hwA : ∀ k, w (algebraMap K E' (A i k)) ≤ 1 := fun k ↦ by
      rw [FinitePlace.apply_algebraMap w (w.under K), hw]
      exact pow_le_one₀ (by positivity) (hA1 i k)
    have hterm1 : w (ι' γ₀ * e) ≤ T := by
      by_cases hi : (i : ℕ) < r
      · have he0 : e = 0 := Subtype.ext (by rw [hecoe, hzg i hi, sub_self]; rfl)
        rw [he0, mul_zero, map_zero]
        exact hT
      have hri : r ≤ i := not_lt.mp hi
      have he' : e = gq (π i) - ∑ k, algebraMap K E' (A i k) * gq (π k) := by
        apply Subtype.ext
        have hs : ∑ k, algebraMap K Ω (A i k) * z (π k) =
            ∑ k, algebraMap K Ω (A i k) * g q (π k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : (k : ℕ) < r
          · rw [hzg k hk]
          · rw [hA0 i k (not_lt.mp hk), map_zero, zero_mul, zero_mul]
        rw [hecoe, hAW z hzW i hri, hs]
        simp [gq]
      have hwe : w e ≤ G := by
        rw [he', sub_eq_add_neg]
        refine (FinitePlace.add_le w _ _).trans (max_le (hgq _) ?_)
        rw [map_neg_eq_map]
        refine w.apply_sum_le _ hG fun k _ ↦ ?_
        rw [map_mul]
        exact (mul_le_mul (hwA k) (hgq _) (by positivity) zero_le_one).trans_eq (one_mul _)
      rw [map_mul]
      calc w (ι' γ₀) * w e ≤ (D ^ finrank ℚ K) ^ w.localDegree K * G :=
            mul_le_mul (hcv w hw).1 hwe (by positivity) (by positivity)
        _ = T := by
            change (D ^ finrank ℚ K) ^ w.localDegree K * ((B * lam q) ^ finrank ℚ K) ^
              w.localDegree K = ((D * B * min (lam i) (lam q)) ^ finrank ℚ K) ^ w.localDegree K
            rw [min_eq_right (hlamq i hri), ← mul_pow, ← mul_pow, mul_assoc]
    have hterm2 : ∀ j : S, w ((ι' (γ j) + θ' j * ι' γ₀) * hj j (π i)) ≤ T := fun j ↦ by
      rw [map_mul]
      have hjq : lam j ≤ lam q := hmono (Fin.le_iff_val_le_val.mpr (j.2.le.trans hrq))
      have h3 := hh3 j w hw (π i)
      simp only [Equiv.symm_apply_apply] at h3
      calc _ ≤ 1 * ((D * B * min (lam i) (lam j)) ^ finrank ℚ K) ^ w.localDegree K :=
            mul_le_mul ((hcv w hw).2 j) h3 (by positivity) zero_le_one
        _ ≤ T := by
            rw [one_mul]
            have h0 : 0 ≤ D * B * min (lam i) (lam j) :=
              mul_nonneg hDB (le_min (hlam0 i) (hlam0 j))
            exact pow_le_pow_left₀ (pow_nonneg h0 _) (pow_le_pow_left₀ h0
              (mul_le_mul_of_nonneg_left (min_le_min_left _ hjq) hDB) _) _
    rw [hdec]
    exact (FinitePlace.add_le w _ _).trans
      (max_le hterm1 (w.apply_sum_le _ hT fun j _ ↦ hterm2 j))
  · have hx : (fun i ↦ (y i : Ω)) - (γ₀ : Ω) • g q = ∑ j : S, (γ j : Ω) • h j := by
      funext i
      simp [hy, Finset.sum_apply]
    rw [hx]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, j.2, rfl⟩)

/-- **ES02 Lemma 9.2, EF13 Lemma 11.3, given the pivots.** Let `g_1, …, g_n` be linearly
independent with the bounds `B λ_j` above `v₀`, `λ` nonnegative and nondecreasing, and for each
`q` let `r_q ≤ q` start a block (`λ_q ≤ λ_i` for `i ≥ r_q`) such that `span(g_j : j < r_q)` is the
graph over the coordinates `π k`, `k < r_q`, of a matrix over `K` with `|·|_{v₀} ≤ 1`. Then there
are `h_1, …, h_n` over one finite extension with `span(h_j : j < k) = span(g_j : j < k)` for all
`k`, the bounds `1/n` and `1` off `v₀`, and `|h_{j, π i}|_w ≤ ((D B min(λ_i, λ_j)) ^ [K:ℚ]) ^ {e f}`
above `v₀` (EF13 (11.5)–(11.7)), `D` beating the constants of ES02 Lemma 9.1. -/
theorem exists_davenport_of_graph {lam : Fin n → ℝ} (hlam0 : ∀ j, 0 ≤ lam j)
    (hmono : Monotone lam) {B D : ℝ} (hB : 0 ≤ B)
    (hD : ∀ r < n, ((r : ℝ) + 1) ^ (r + 1) * √2 ^ ((r + 1) * r) < D) (π : Equiv.Perm (Fin n))
    {g : Fin n → Fin n → Ω} (hgli : LinearIndependent Ω g) (rq : Fin n → ℕ)
    (hrq : ∀ q : Fin n, rq q ≤ q) (hlamq : ∀ q i : Fin n, rq q ≤ i → lam q ≤ lam i)
    (A : Fin n → Fin n → Fin n → K) (hA0 : ∀ q i k : Fin n, rq q ≤ k → A q i k = 0)
    (hA1 : ∀ q i k, v₀ (A q i k) ≤ 1)
    (hAW : ∀ q, ∀ z ∈ Submodule.span Ω (g '' {j | (j : ℕ) < rq q}), ∀ i : Fin n, rq q ≤ i →
      z (π i) = ∑ k, algebraMap K Ω (A q i k) * z (π k))
    {E₀ : IntermediateField K Ω} [NumberField E₀]
    (hgE : ∀ q, L.DavenportLe a v₀ E₀ (fun _ ↦ B * lam q) (g q)) :
    ∃ (E : IntermediateField K Ω) (_ : NumberField E) (h : Fin n → Fin n → Ω),
      (∀ j, L.DavenportLe a v₀ E (fun c ↦ D * B * min (lam (π.symm c)) (lam j)) (h j)) ∧
      ∀ k ≤ n, Submodule.span Ω (h '' {j | (j : ℕ) < k}) =
        Submodule.span Ω (g '' {j | (j : ℕ) < k}) := by
  suffices H : ∀ m ≤ n, ∃ (E : IntermediateField K Ω) (_ : NumberField E), E₀ ≤ E ∧
      ∃ h : Fin n → Fin n → Ω, (∀ j : Fin n, (j : ℕ) < m →
        L.DavenportLe a v₀ E (fun c ↦ D * B * min (lam (π.symm c)) (lam j)) (h j)) ∧
      ∀ k ≤ m, Submodule.span Ω (h '' {j | (j : ℕ) < k}) =
        Submodule.span Ω (g '' {j | (j : ℕ) < k}) by
    obtain ⟨E, hE, -, h, h1, h2⟩ := H n le_rfl
    exact ⟨E, hE, h, fun j ↦ h1 j j.2, h2⟩
  intro m hm
  induction m with
  | zero =>
    exact ⟨E₀, inferInstance, le_rfl, g, fun j hj ↦ absurd hj (Nat.not_lt_zero _),
      fun k hk ↦ by obtain rfl := Nat.le_zero.mp hk; rfl⟩
  | succ m ih =>
    obtain ⟨E, hE, hE₀, h, h1, h2⟩ := ih (Nat.le_of_succ_le hm)
    set q : Fin n := ⟨m, hm⟩
    obtain ⟨E', hE', hEE', x, hx, c, hc, hxc⟩ := L.exists_davenport_step (a := a) (v₀ := v₀)
      hlam0 hmono hB hD π hgli q (hrq q) (hlamq q) (A q) (hA0 q) (hA1 q) (hAW q)
      ((hgE q).mono hE₀) (h := h) (fun j hj ↦ h1 j (lt_of_lt_of_le hj (hrq q)))
      (h2 _ (hrq q))
    set T : Set (Fin n) := {j | (j : ℕ) < m}
    have hTq : ∀ j ∈ T, j ≠ q := fun j hj hjq ↦ by
      rw [hjq] at hj
      exact lt_irrefl m hj
    have hTimg : Function.update h q x '' T = h '' T :=
      Set.image_congr fun j hj ↦ Function.update_of_ne (hTq j hj) _ _
    refine ⟨E', hE', hE₀.trans hEE', Function.update h q x, fun j hj ↦ ?_, fun k hk ↦ ?_⟩
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | hj
      · rw [Function.update_of_ne (hTq j hj)]
        exact (h1 j hj).mono hEE'
      · obtain rfl : j = q := Fin.ext hj
        rw [Function.update_self]
        exact hx
    · rcases lt_or_eq_of_le hk with hk | rfl
      · have hk' : k ≤ m := Nat.le_of_lt_succ hk
        rw [← h2 k hk']
        congr 1
        exact Set.image_congr fun j hj ↦
          Function.update_of_ne (hTq j (lt_of_lt_of_le (show (j : ℕ) < k from hj) hk')) _ _
      · have hset : {j : Fin n | (j : ℕ) < m + 1} = insert q T := by
          ext j
          simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, T, q, Fin.ext_iff]
          omega
        rw [hset, Set.image_insert_eq, Set.image_insert_eq, Submodule.span_insert,
          Submodule.span_insert, Function.update_self, hTimg, ← h2 m le_rfl, sup_comm,
          sup_comm (Submodule.span Ω {g q})]
        have hsub : h '' {j : Fin n | (j : ℕ) < rq q} ⊆ h '' T :=
          Set.image_mono fun j (hj : (j : ℕ) < rq q) ↦ lt_of_lt_of_le hj (hrq q)
        exact Submodule.sup_span_singleton_eq_of_sub_smul_mem
          (U := Submodule.span Ω (h '' T)) hc (Submodule.span_mono hsub hxc)

end Bounds

end FormSystem

/-! ### EF13 Lemma 11.3 -/

/-- `n^n 2^{n(n-1)/2} ≤ 2^{n²}`, from `n² ≤ 2^{n+1}`. -/
theorem pow_mul_sqrt_two_pow_le (n : ℕ) : (n : ℝ) ^ n * √2 ^ (n * (n - 1)) ≤ 2 ^ (n ^ 2) := by
  have h1 : n ^ 2 ≤ 2 ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ m ih =>
      have := Nat.lt_two_pow_self (n := m)
      have h2 : 2 ^ (m + 1 + 1) = 2 * 2 * 2 ^ m := by ring
      have h3 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      rw [h2]
      nlinarith
  have h1' : ((n : ℝ) ^ 2) ≤ 2 ^ (n + 1) := by exact_mod_cast h1
  have hs : √2 ^ (n * (n - 1) * 2) = (2 : ℝ) ^ (n * (n - 1)) := by
    rw [mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  have key : ((n : ℝ) ^ n * √2 ^ (n * (n - 1))) ^ 2 ≤ ((2 : ℝ) ^ (n ^ 2)) ^ 2 := by
    calc ((n : ℝ) ^ n * √2 ^ (n * (n - 1))) ^ 2
        = ((n : ℝ) ^ 2) ^ n * 2 ^ (n * (n - 1)) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, hs, mul_comm n 2, pow_mul]
      _ ≤ ((2 : ℝ) ^ (n + 1)) ^ n * 2 ^ (n * (n - 1)) := by gcongr
      _ = ((2 : ℝ) ^ (n ^ 2)) ^ 2 := by
          rw [← pow_mul, ← pow_add, ← pow_mul]
          congr 1
          cases n with
          | zero => simp
          | succ m => simp only [Nat.add_sub_cancel]; ring
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp key

namespace FormSystem

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]
  {n : ℕ} (L : FormSystem K (Fin n)) (a : FormWeight K (Fin n))

/-- The successive infima are positive (EF13 Prop. 9.2, lower bound). -/
theorem successiveInf_pos (i : Fin n) : 0 < L.successiveInf a Ω (i + 1) := by
  have h := L.le_prod_successiveInf a (Ω := Ω)
  have hpos : 0 < L.absDet / a.absProd := div_pos L.absDet_pos a.absProd_pos
  by_contra h0
  have h0' : L.successiveInf a Ω (i + 1) = 0 :=
    le_antisymm (not_lt.mp h0) (heightInf_nonneg _)
  rw [Finset.prod_eq_zero (Finset.mem_univ i) h0', mul_zero] at h
  exact absurd h (not_le.mpr hpos)

variable {v₀ : FinitePlace K}

/-- **EF13 Lemma 11.3 (Davenport's lemma)**, ES02 Lemma 9.2 with EF13's modifications. Let `v₀`
be a finite place where the forms are the coordinates and the weights are `1` (EF13 (8.7),
(8.8)), `λ_i` the successive infima, `ε > 0` with EF13 (11.1) (`(1+ε)² λ_i < λ_{i+1}` at every
jump, `(1+ε)^{n+1} n 2^{n²} ≤ 3^{n²}`), and `g_1, …, g_n` linearly independent with
`H(g_j) ≤ (1 + ε/2) λ_j` (11.2). Then there are a finite extension `E ⊆ Ω`, a permutation `π` and
`h_1, …, h_n ∈ Eⁿ` with (11.5) `span(h_1, …, h_k) = span(g_1, …, g_k)`, (11.6) local factors at
most `1/n` at the infinite places and at most `1` at the finite places off `v₀`, and (11.7)
`|h_{j, π(i)}|_w ≤ ((3^{n²} min(λ_i, λ_j)) ^ [K:ℚ]) ^ {e f}` above `v₀`. -/
theorem exists_davenport (hL : L.fin v₀ = 1) (ha : a.fin v₀ = 1) (hn : 0 < n) {ε : ℝ}
    (hε : 0 < ε)
    (hgap : ∀ i : ℕ, i + 1 < n → L.successiveInf a Ω (i + 1) < L.successiveInf a Ω (i + 2) →
      (1 + ε) ^ 2 * L.successiveInf a Ω (i + 1) < L.successiveInf a Ω (i + 2))
    (hε3 : (1 + ε) ^ (n + 1) * n * 2 ^ (n ^ 2) ≤ 3 ^ (n ^ 2))
    {g : Fin n → Fin n → Ω} (hgli : LinearIndependent Ω g)
    (hg : ∀ j : Fin n, L.absMulHeight a (g j) ≤ (1 + ε / 2) * L.successiveInf a Ω (j + 1)) :
    ∃ (E : IntermediateField K Ω) (_ : NumberField E) (π : Equiv.Perm (Fin n))
      (h : Fin n → Fin n → E),
      (∀ k ≤ n, Submodule.span Ω ((fun j i ↦ (h j i : Ω)) '' {j | (j : ℕ) < k}) =
        Submodule.span Ω (g '' {j | (j : ℕ) < k})) ∧
      (∀ j (w : InfinitePlace E), L.archFactor a w (h j) ≤ (n : ℝ)⁻¹) ∧
      (∀ j (w : FinitePlace E), w.under K ≠ v₀ → L.finFactor a w (h j) ≤ 1) ∧
      ∀ i j (w : FinitePlace E), w.under K = v₀ →
        w (h j (π i)) ≤ ((3 ^ (n ^ 2) * min (L.successiveInf a Ω (i + 1))
          (L.successiveInf a Ω (j + 1))) ^ finrank ℚ K) ^ w.localDegree K := by
  classical
  set lam : Fin n → ℝ := fun j ↦ L.successiveInf a Ω (j + 1) with hlam
  have hlampos : ∀ j, 0 < lam j := L.successiveInf_pos a
  have hmono : Monotone lam := fun i j hij ↦
    heightInf_mono (by simpa using hij) (by simp [Nat.succ_le_of_lt j.2])
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- EF13 Lemma 11.2: scalar multiples `g'_j` with the local bounds.
  obtain ⟨E₀, hE₀, y, hy, hya, hyf, hyv⟩ := exists_smul_le_of_lt (L := L) (a := a)
    (fun j ↦ hgli.ne_zero j) v₀ (μ := fun j ↦ (1 + ε) * lam j)
    fun j ↦ (hg j).trans_lt (by nlinarith [hlampos j])
  choose β hβ0 hβ using hy
  set g' : Fin n → Fin n → Ω := fun j i ↦ (y j i : Ω)
  have hg' : ∀ j, g' j = β j • g j := fun j ↦ funext fun i ↦ hβ j i
  have hg'li : LinearIndependent Ω g' := by
    have := hgli.units_smul fun j ↦ Units.mk0 (β j) (hβ0 j)
    convert this using 1
    funext j
    rw [hg' j]
    rfl
  have hspan' : ∀ k : ℕ, Submodule.span Ω (g' '' {j | (j : ℕ) < k}) =
      Submodule.span Ω (g '' {j | (j : ℕ) < k}) := fun k ↦ by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, hj, rfl⟩
      rw [SetLike.mem_coe, hg' j]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · rintro _ ⟨j, hj, rfl⟩
      have : g j = (β j)⁻¹ • g' j := by rw [hg' j, smul_smul, inv_mul_cancel₀ (hβ0 j), one_smul]
      rw [SetLike.mem_coe, this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  -- The bounds for the `g'_j`, with `B = n (1 + ε)`.
  set B : ℝ := n * (1 + ε)
  have hgE : ∀ q, L.DavenportLe a v₀ E₀ (fun _ ↦ B * lam q) (g' q) := fun q ↦ by
    refine ⟨fun i ↦ (y q i).2, fun w ↦ ?_, fun w hw ↦ hyf q w hw, fun w hw i ↦ ?_⟩
    · simpa using hya q w
    · have h1 : w (y q i) ≤ L.finFactor a w (y q) := by
        unfold finFactor
        refine Finite.le_ciSup_of_le i (le_of_eq ?_)
        simp [hw, hL, ha]
      have h2 := h1.trans (hyv q w hw)
      simp only [Fintype.card_fin] at h2
      convert h2 using 3
      simp only [B]
      ring
  -- The spaces `W_r` at the block starts are defined over `K` (ES02 Cor. 7.5).
  set rq := blockStart lam
  have hrq_lt : ∀ q : Fin n, rq q < n := fun q ↦ (blockStart_le hmono q).trans_lt q.2
  set R : Finset ℕ := Finset.univ.image rq
  set W : ℕ → Submodule Ω (Fin n → Ω) := fun r ↦ Submodule.span Ω (g' '' {j | (j : ℕ) < r})
  have hWrank : ∀ r ≤ n, finrank Ω (W r) = r := fun r hr ↦ by
    change finrank Ω (Submodule.span Ω (g' '' {j : Fin n | (j : ℕ) < r})) = r
    rw [Set.image_eq_range]
    exact (finrank_span_eq_card (hg'li.comp _ Subtype.val_injective)).trans
      (Fin.card_subtype_val_lt hr)
  have hdef : ∀ r ∈ R, (W r).IsDefinedOver K := by
    intro r hr
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hr
    rcases Nat.eq_zero_or_pos (rq q) with h0 | h0
    · refine ⟨∅, ?_⟩
      simp [W, h0]
    · set r := rq q
      have hrn : r < n := hrq_lt q
      have hjump := lt_of_blockStart hmono h0
      have hlr1 : lam ⟨r - 1, by omega⟩ = L.successiveInf a Ω r := by
        simp only [lam]
        congr 1
        omega
      have hlr : lam ⟨r, hrn⟩ = L.successiveInf a Ω (r - 1 + 2) := by
        simp only [lam]
        congr 1
        omega
      have hj' : L.successiveInf a Ω (r - 1 + 1) < L.successiveInf a Ω (r - 1 + 2) := by
        rw [Nat.sub_add_cancel h0, ← hlr1, ← hlr]
        exact hjump
      have hgap' := hgap (r - 1) (by omega) hj'
      rw [← hlr, Nat.sub_add_cancel h0, ← hlr1] at hgap'
      have h0r := (hlampos ⟨r - 1, by omega⟩).le
      have hle1 : (1 + ε / 2) * lam ⟨r - 1, by omega⟩ ≤ (1 + ε) ^ 2 * lam ⟨r - 1, by omega⟩ :=
        mul_le_mul_of_nonneg_right (by nlinarith) h0r
      obtain ⟨μ, hμ1, hμ2⟩ : ∃ μ, (1 + ε / 2) * lam ⟨r - 1, by omega⟩ < μ ∧
          μ < lam ⟨r, hrn⟩ := exists_between (lt_of_le_of_lt hle1 hgap')
      have hle : W r ≤ L.infSpace a Ω μ := Submodule.span_le.mpr fun _ ⟨j, hj, hjx⟩ ↦ by
        rw [← hjx, hg' j]
        refine mem_heightSpace ?_
        rw [L.absMulHeight_smul a _ (hβ0 j)]
        refine (hg j).trans (lt_of_le_of_lt ?_ hμ1).le
        exact mul_le_mul_of_nonneg_left (hmono (Fin.le_iff_val_le_val.mpr
          (by have : (j : ℕ) < r := hj; simp only; omega))) (by positivity)
      have hfin : finrank Ω (L.infSpace a Ω μ) = r :=
        finrank_heightSpace_of_lt (by simpa using hrn)
          (by
            change L.successiveInf a Ω r < μ
            rw [← hlr1]
            exact lt_of_le_of_lt (le_mul_of_one_le_left h0r (by linarith)) hμ1)
          (by simpa [lam] using hμ2)
      rw [Submodule.eq_of_le_of_finrank_eq hle (by rw [hWrank r hrn.le, hfin])]
      exact L.infSpace_isDefinedOver a μ
  have hdim : ∀ r ∈ R, finrank Ω (W r) = r := fun r hr ↦ by
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hr
    exact hWrank _ (hrq_lt q).le
  have hWmono : ∀ r ∈ R, ∀ r' ∈ R, r ≤ r' → W r ≤ W r' := fun r _ r' _ hrr ↦
    Submodule.span_mono (Set.image_mono fun j (hj : (j : ℕ) < r) ↦ lt_of_lt_of_le hj hrr)
  -- The permutation and the graph matrices.
  obtain ⟨π, hπ⟩ := exists_perm_hasIntegralEchelon v₀ R W hdef hdim hWmono
  choose N hN1 hN2 hNW using fun q ↦ hπ (rq q) (Finset.mem_image_of_mem rq (Finset.mem_univ q))
  set A : Fin n → Fin n → Fin n → K := fun q i k ↦ if (k : ℕ) < rq q then N q k (π i) else 0
  have hA0 : ∀ q i k : Fin n, rq q ≤ k → A q i k = 0 := fun q i k hk ↦ by
    simp [A, not_lt.mpr hk]
  have hA1 : ∀ q i k, v₀ (A q i k) ≤ 1 := fun q i k ↦ by
    simp only [A]
    split_ifs
    · exact hN2 q k (π i)
    · simp
  have hAW : ∀ q, ∀ z ∈ Submodule.span Ω (g' '' {j | (j : ℕ) < rq q}), ∀ i : Fin n,
      rq q ≤ i → z (π i) = ∑ k, algebraMap K Ω (A q i k) * z (π k) := by
    intro q z hz i _
    have hz' : z ∈ Submodule.span Ω ((fun k ↦ algebraMap K Ω ∘ N q k) ''
        {k | (k : ℕ) < rq q}) := hNW q ▸ hz
    rw [HasIntegralEchelon.apply_eq (hN1 q) hz' (π i), Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [A]
    split_ifs <;> simp [mul_comm]
  -- The constant of ES02 Lemma 9.1.
  set D : ℝ := (1 + ε) * ((n : ℝ) ^ n * √2 ^ (n * (n - 1)))
  have hD : ∀ r < n, ((r : ℝ) + 1) ^ (r + 1) * √2 ^ ((r + 1) * r) < D := fun r hr ↦ by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : ((r : ℝ) + 1) ^ (r + 1) ≤ (n : ℝ) ^ n :=
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hr) _).trans
        (pow_le_pow_right₀ hn1 hr)
    have h2 : √2 ^ ((r + 1) * r) ≤ √2 ^ (n * (n - 1)) :=
      pow_le_pow_right₀ (Real.one_le_sqrt.mpr one_le_two)
        (Nat.mul_le_mul hr (by omega))
    have hpos : 0 < (n : ℝ) ^ n * √2 ^ (n * (n - 1)) := by positivity
    calc ((r : ℝ) + 1) ^ (r + 1) * √2 ^ ((r + 1) * r) ≤ (n : ℝ) ^ n * √2 ^ (n * (n - 1)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ < D := by simp only [D]; nlinarith
  -- ES02 Lemma 9.2.
  obtain ⟨E, hE, h, h1, h2⟩ := exists_davenport_of_graph (L := L) (a := a) (v₀ := v₀)
    (fun j ↦ (hlampos j).le) hmono
    (B := B) (D := D) (by positivity) hD π hg'li rq (blockStart_le hmono)
    (fun q i hi ↦ le_of_blockStart_le hmono hi) A hA0 hA1 hAW hgE
  have hC : D * B ≤ 3 ^ (n ^ 2) := by
    have h3 := pow_mul_sqrt_two_pow_le n
    have h4 : (1 + ε) ^ 2 ≤ (1 + ε) ^ (n + 1) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    calc D * B = (1 + ε) ^ 2 * n * ((n : ℝ) ^ n * √2 ^ (n * (n - 1))) := by
          simp only [D, B]
          ring
      _ ≤ (1 + ε) ^ (n + 1) * n * 2 ^ (n ^ 2) := by gcongr
      _ ≤ 3 ^ (n ^ 2) := hε3
  choose hx hxa hxf hxv using h1
  refine ⟨E, hE, π, fun j i ↦ ⟨h j i, hx j i⟩, fun k hk ↦ (h2 k hk).trans (hspan' k),
    hxa, hxf, fun i j w hw ↦ ?_⟩
  refine (hxv j w hw (π i)).trans ?_
  simp only [Equiv.symm_apply_apply]
  have hmin : 0 ≤ min (lam i) (lam j) := le_min (hlampos i).le (hlampos j).le
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right hC hmin) _) _

end FormSystem

end NumberField

end
end IntervalSource16

-- Upstream file QuantitativeSubspace/FormExteriorPower.lean
section IntervalSource17
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# Inequalities in an exterior power

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, §11 ((11.10)–(11.21), Lemmas 11.4, 11.5) and (6.10).

EF13 pass from a system `(L, c)` on `Ωⁿ` to its `(n-k)`-th exterior power: the forms
`L̂_I^{(v)} = L_{i_1}^{(v)} ∧ ⋯ ∧ L_{i_{n-k}}^{(v)}` and exponents `ĉ_{I,v} = Σ_{i ∈ I} c_{iv}`,
indexed by the `(n-k)`-element subsets `I` (11.10), and the points
`ĥ_J = h_{j_1} ∧ ⋯ ∧ h_{j_{n-k}}` built from the vectors `h_j` of Davenport's lemma
(`FormSystem.exists_davenport`, EF13 Lemma 11.3). Here the forms of `L̂^{(v)}` are the rows of the
compound matrix `Matrix.compound`, and `ĥ_J` is the Plücker vector `plucker`.

* Off `v₀`, Davenport's bounds (11.6) for the `h_j` give the local bounds (11.14), (11.17) for the
  `ĥ_J` with respect to `L̂` and the weights `â_I = ∏_{i ∈ I} a_i`: Hadamard's inequality at the
  infinite places (the factor `(n-k)! / n^{n-k} ≤ 1`) and the ultrametric inequality at the finite
  ones.
* Above `v₀`, where the forms are the coordinates, Davenport's bounds (11.7)
  `|h_{j, π(i)}| ≤ B min(λ_i, λ_j)` give `|ĥ_J(I)| ≤ B^{n-k} min(ν_{π̂⁻¹(I)}, ν_J)` with
  `ν_J = ∏_{j ∈ J} λ_j` (11.12). For `J ≠ I_N = {k, …, n-1}` this is at most
  `B^{n-k} topBound λ π I`, which is `ν_{π̂⁻¹(I)}` except that `ν_{I_N}` is replaced by
  `ν_{I_N} λ_{k-1}/λ_k` (11.15). Its product over `I` is `(λ_0 ⋯ λ_{n-1})^{C(n-1, n-k-1)}
  λ_{k-1}/λ_k`, the identity behind (11.21).
* Lemma 11.4 (11.18)–(11.20): the sums, bounds and global sums of the `ĉ_{I,v}` off `v₀`.
* Lemma 11.5: the entries of `(L̂^{(v)})⁻¹ = (L^{(v)⁻¹})^{∧(n-k)}` are minors of `L^{(v)⁻¹}`, whose
  entries are quotients `d / det L^{(v)}` with `d` an `n × n` determinant of forms of the system
  once the coordinate forms belong to it. The product of the local bounds is
  `p!^{[K:ℚ]} (H_L / Δ_L)^p`, and with (7.4) at most `p! H_L^{p C(r, n)}` absolutely. EF13 have
  `H_L^{R^n}`, using the complementary-minor identity instead.

The inequalities (11.21), (11.22) themselves need EF13 Lemmas 9.3, 9.4 and the constant `C_2` of
Theorem 8.1, and Lemma 11.6 needs Lemma 10.3; they belong to the proof of Theorem 8.1 (Q4.1).

## Main definitions

* `NumberField.FormSystem.exteriorPower L p`: the system `L̂` of (11.10).
* `NumberField.FormWeight.exteriorPower a p`, `NumberField.FormExponent.exteriorPower c p`: the
  weights `â` and the exponents `ĉ` of (11.10); `FormExponent.weight_exteriorPower`.
* `NumberField.topSet k`: EF13's `I_N`; `NumberField.topBound λ π I`: the bound of (11.15).

## Main results

* `NumberField.FormSystem.archFactor_exteriorPower_plucker_le`,
  `NumberField.FormSystem.finFactor_exteriorPower_plucker_le`: (11.14), (11.17) off `v₀`.
* `NumberField.FinitePlace.apply_plucker_le_topBound`: (11.14), (11.17) above `v₀`.
* `NumberField.prod_topBound`, `NumberField.sum_logb_topBound`: the identity behind (11.21).
* `NumberField.FormExponent.sum_exteriorPower_arch`, `abs_exteriorPower_arch_le`,
  `sum_iSup_abs_exteriorPower_le` (and the finite-place versions): Lemma 11.4 (11.18)–(11.20).
* `NumberField.FormSystem.apply_inv_exteriorPower_arch_le`, `apply_inv_exteriorPower_fin_le`,
  `prod_invBound`, `prod_invBound_rpow_le`: Lemma 11.5.
* `Finset.prod_powersetCard_prod`: `∏_s ∏_{i ∈ s} f i = ∏_i f i ^ C(n-1, p-1)`.
* `Matrix.abv_det_le_of_col`, `NumberField.FinitePlace.apply_det_le_of_col`: determinant bounds.
-/



open Finset Module Matrix
open exteriorPower (plucker plucker_apply)

namespace Finset

variable {ι : Type*} [Fintype ι]

/-- Each element of `ι` lies in `C(#ι - 1, p - 1)` of the `p`-element subsets. -/
theorem card_filter_mem_powersetCard [DecidableEq ι] {p : ℕ} (hp : 1 ≤ p) (i : ι) :
    #{s ∈ powersetCard p (univ : Finset ι) | i ∈ s} = (Fintype.card ι - 1).choose (p - 1) := by
  have h := card_filter_powersetCard_subset {i} univ p (by simp) (by simpa using hp)
  simp only [singleton_subset_iff, card_singleton, card_univ] at h
  exact h

/-- **The product over the `p`-element subsets of the products over their elements**:
`∏_s ∏_{i ∈ s} f i = ∏_i f i ^ C(#ι - 1, p - 1)`. -/
@[to_additive /-- **The sum over the `p`-element subsets of the sums over their elements**:
`Σ_s Σ_{i ∈ s} f i = C(#ι - 1, p - 1) • Σ_i f i`. -/]
theorem prod_powersetCard_prod {M : Type*} [CommMonoid M] {p : ℕ} (hp : 1 ≤ p) (f : ι → M) :
    ∏ s ∈ powersetCard p (univ : Finset ι), ∏ i ∈ s, f i =
      ∏ i, f i ^ (Fintype.card ι - 1).choose (p - 1) := by
  classical
  calc ∏ s ∈ powersetCard p (univ : Finset ι), ∏ i ∈ s, f i
      = ∏ s ∈ powersetCard p (univ : Finset ι), ∏ i, if i ∈ s then f i else 1 :=
        prod_congr rfl fun s _ ↦ by rw [prod_ite_mem, univ_inter]
    _ = ∏ i, ∏ s ∈ powersetCard p (univ : Finset ι), if i ∈ s then f i else 1 := prod_comm
    _ = ∏ i, f i ^ (Fintype.card ι - 1).choose (p - 1) := by
        refine prod_congr rfl fun i _ ↦ ?_
        rw [prod_ite, prod_const_one, mul_one, prod_const, card_filter_mem_powersetCard hp]

/-- **EF13 (11.19)**: if `Σ_i c_i = 0` and `c_i ≤ M` for all `i`, then the sum of the `c_i` over a
nonempty proper subset is at most `(#ι - 1) M` in absolute value. -/
theorem abs_sum_le_of_sum_eq_zero {c : ι → ℝ} (h0 : ∑ i, c i = 0) {M : ℝ} (hM : ∀ i, c i ≤ M)
    {s : Finset ι} (hs : s.Nonempty) (hs' : s ≠ univ) :
    |∑ i ∈ s, c i| ≤ (Fintype.card ι - 1 : ℕ) * M := by
  classical
  obtain ⟨i₀, -⟩ := id hs
  have hM0 : 0 ≤ M := by
    by_contra h
    have : ∑ i, c i < 0 :=
      sum_neg (fun i _ ↦ (hM i).trans_lt (not_le.1 h)) ⟨i₀, mem_univ _⟩
    linarith
  have hsc : sᶜ.Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, compl_eq_empty_iff]
    exact hs'
  have hcard : #s + #sᶜ = Fintype.card ι := card_add_card_compl s
  have h1 : #s ≤ Fintype.card ι - 1 := by have := hsc.card_pos; omega
  have h2 : #sᶜ ≤ Fintype.card ι - 1 := by have := hs.card_pos; omega
  have hsum : ∑ i ∈ s, c i + ∑ i ∈ sᶜ, c i = 0 := by rw [sum_add_sum_compl, h0]
  have hle (t : Finset ι) (ht : #t ≤ Fintype.card ι - 1) :
      ∑ i ∈ t, c i ≤ (Fintype.card ι - 1 : ℕ) * M :=
    (sum_le_sum fun i _ ↦ hM i).trans <| by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hM0
  rw [abs_le]
  constructor
  · linarith [hle sᶜ h2]
  · exact hle s h1

end Finset

namespace Set.powersetCard

variable {ι : Type*} [LinearOrder ι] {p : ℕ}

/-- The product over the enumeration of a `p`-element subset is the product over its elements. -/
@[to_additive /-- The sum over the enumeration of a `p`-element subset is the sum over its
elements. -/]
theorem prod_ofFinEmbEquiv_symm {M : Type*} [CommMonoid M] (s : Set.powersetCard ι p)
    (f : ι → M) : ∏ q, f (ofFinEmbEquiv.symm s q) = ∏ i ∈ s.val, f i := by
  rw [ofFinEmbEquiv_symm_apply]
  conv_rhs => rw [← map_orderEmbOfFin_univ s.val s.prop, prod_map]
  rfl

omit [LinearOrder ι] in
variable [Fintype ι] in
/-- The product over the `p`-element subsets as a product over a finset. -/
@[to_additive /-- The sum over the `p`-element subsets as a sum over a finset. -/]
theorem prod_eq_prod_powersetCard {M : Type*} [CommMonoid M] (f : Finset ι → M) :
    ∏ s : Set.powersetCard ι p, f s.val =
      ∏ s ∈ Finset.powersetCard p (Finset.univ : Finset ι), f s := by
  rw [← prod_subtype (Finset.powersetCard p Finset.univ) (p := fun s ↦ s ∈ Set.powersetCard ι p)
    (fun s ↦ by simp) f]

end Set.powersetCard

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [IsDomain R]

/-- A determinant is at most the sum over the permutations of the products of the absolute values
of the entries. -/
theorem abv_det_le_sum (f : AbsoluteValue R ℝ) (M : Matrix n n R) :
    f M.det ≤ ∑ σ : Equiv.Perm n, ∏ i, f (M (σ i) i) := by
  rw [det_apply]
  refine (f.sum_le _ _).trans (sum_le_sum fun σ _ ↦ ?_)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
    simp [h, Units.smul_def]

/-- **Hadamard-type bound**: if the entries of the `j`-th column are at most `b j`, then the
determinant is at most `#n ! ∏_j b j`. -/
theorem abv_det_le_of_col (f : AbsoluteValue R ℝ) (M : Matrix n n R) {b : n → ℝ}
    (hb : ∀ i j, f (M i j) ≤ b j) : f M.det ≤ (Fintype.card n).factorial * ∏ j, b j := by
  refine (abv_det_le_sum f M).trans ?_
  calc ∑ σ : Equiv.Perm n, ∏ i, f (M (σ i) i) ≤ ∑ _σ : Equiv.Perm n, ∏ j, b j :=
        sum_le_sum fun σ _ ↦ prod_le_prod₀ (fun i _ ↦ apply_nonneg _ _) fun i _ ↦ hb _ _
    _ = (Fintype.card n).factorial * ∏ j, b j := by
        rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]

end Matrix

namespace NumberField.FinitePlace

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]

/-- **The ultrametric bound for a determinant**: if every product along a permutation is at most
`B`, so is the determinant. -/
theorem apply_det_le (w : FinitePlace E) (M : Matrix n n E) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ σ : Equiv.Perm n, ∏ i, w (M (σ i) i) ≤ B) : w M.det ≤ B := by
  rw [det_apply]
  refine apply_sum_le w _ hB fun σ _ ↦ ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
    simpa [hσ, Units.smul_def, map_prod] using h σ

/-- If the entries of the `j`-th column are at most `b j`, then the determinant is at most
`∏_j b j`. -/
theorem apply_det_le_of_col (w : FinitePlace E) (M : Matrix n n E) {b : n → ℝ}
    (hb : ∀ i j, w (M i j) ≤ b j) : w M.det ≤ ∏ j, b j :=
  apply_det_le w M (prod_nonneg fun j _ ↦ (apply_nonneg _ _).trans (hb j j)) fun _ ↦
    prod_le_prod₀ (fun _ _ ↦ apply_nonneg _ _) fun _ _ ↦ hb _ _

end NumberField.FinitePlace

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]

namespace FinitePlace

variable {E : Type*} [Field E] [NumberField E]

/-- **EF13 (11.14) above `v₀`**: if `|x_{r,i}|_w ≤ (D min(μ_i, ν_r))^m`, then the Plücker
coordinates of `x_0 ∧ ⋯ ∧ x_{p-1}` are at most `(D^p min(∏_{i ∈ s} μ_i, ∏_r ν_r))^m`. -/
theorem apply_plucker_le (w : FinitePlace E) {p : ℕ} {x : Fin p → ι → E} {D : ℝ} (hD : 0 ≤ D)
    {μ : ι → ℝ} {ν : Fin p → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ r, 0 ≤ ν r) (m : ℕ)
    (h : ∀ r i, w (x r i) ≤ (D * min (μ i) (ν r)) ^ m) (s : Set.powersetCard ι p) :
    w (plucker p x s) ≤ (D ^ p * min (∏ i ∈ s.val, μ i) (∏ r, ν r)) ^ m := by
  have hmin : 0 ≤ min (∏ i ∈ s.val, μ i) (∏ r, ν r) :=
    le_min (prod_nonneg fun i _ ↦ hμ i) (prod_nonneg fun r _ ↦ hν r)
  rw [plucker_apply]
  refine apply_det_le w _ (by positivity) fun σ ↦ ?_
  set e := Set.powersetCard.ofFinEmbEquiv.symm s
  calc ∏ q, w (Matrix.of (fun r q ↦ x r (e q)) (σ q) q)
      ≤ ∏ q, (D * min (μ (e q)) (ν (σ q))) ^ m :=
        prod_le_prod₀ (fun _ _ ↦ apply_nonneg _ _) fun q _ ↦ h _ _
    _ = (D ^ p * ∏ q, min (μ (e q)) (ν (σ q))) ^ m := by
        rw [prod_pow, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    _ ≤ (D ^ p * min (∏ i ∈ s.val, μ i) (∏ r, ν r)) ^ m := by
        gcongr
        · exact mul_nonneg (pow_nonneg hD _) (prod_nonneg fun q _ ↦ le_min (hμ _) (hν _))
        refine le_min ?_ ?_
        · rw [← Set.powersetCard.prod_ofFinEmbEquiv_symm s μ]
          exact prod_le_prod₀ (fun q _ ↦ le_min (hμ _) (hν _)) fun q _ ↦ min_le_left _ _
        · rw [← Equiv.prod_comp σ ν]
          exact prod_le_prod₀ (fun q _ ↦ le_min (hμ _) (hν _)) fun q _ ↦ min_le_right _ _

end FinitePlace

namespace FormWeight

/-- **The weights of the exterior power**: `â_{s,v} = ∏_{i ∈ s} a_{iv}` for a `p`-element subset
`s`, the weights matching EF13's `ĉ` of (11.10). -/
noncomputable def exteriorPower (a : FormWeight K ι) (p : ℕ) :
    FormWeight K (Set.powersetCard ι p) where
  arch v s := ∏ i ∈ s.val, a.arch v i
  arch_pos v _ := prod_pos fun i _ ↦ a.arch_pos v i
  fin v s := ∏ i ∈ s.val, a.fin v i
  fin_pos v _ := prod_pos fun i _ ↦ a.fin_pos v i
  finite_setOf_fin_ne_one := a.finite_setOf_fin_ne_one.subset fun v hv h ↦ hv <| by
    funext s
    simp [h]

end FormWeight

namespace FormExponent

/-- **EF13 (11.10)**: the exponents `ĉ_{s,v} = Σ_{i ∈ s} c_{iv}` of the exterior power, for
`p`-element subsets `s`. -/
noncomputable def exteriorPower (c : FormExponent K ι) (p : ℕ) :
    FormExponent K (Set.powersetCard ι p) where
  arch v s := ∑ i ∈ s.val, c.arch v i
  fin v s := ∑ i ∈ s.val, c.fin v i
  finite_setOf_fin_ne_zero := c.finite_setOf_fin_ne_zero.subset fun v hv h ↦ hv <| by
    funext s
    simp [h]

omit [Fintype ι] [LinearOrder ι] in
/-- The weights `Q ^ ĉ` of the exterior power are the weights `â` built from `Q ^ c`. -/
theorem weight_exteriorPower (c : FormExponent K ι) (p : ℕ) {Q : ℝ} (hQ : 0 < Q) :
    (c.exteriorPower p).weight hQ = (c.weight hQ).exteriorPower p := by
  have harch : ((c.exteriorPower p).weight hQ).arch = ((c.weight hQ).exteriorPower p).arch := by
    funext v s
    change Q ^ ((∑ i ∈ s.val, c.arch v i) * _ / _) = ∏ i ∈ s.val, Q ^ (c.arch v i * _ / _)
    rw [sum_mul, sum_div, Real.rpow_sum_of_pos hQ]
  have hfin : ((c.exteriorPower p).weight hQ).fin = ((c.weight hQ).exteriorPower p).fin := by
    funext v s
    change Q ^ ((∑ i ∈ s.val, c.fin v i) * _) = ∏ i ∈ s.val, Q ^ (c.fin v i * _)
    rw [sum_mul, Real.rpow_sum_of_pos hQ]
  generalize (c.exteriorPower p).weight hQ = b at harch hfin
  cases b
  cases harch
  cases hfin
  rfl

end FormExponent

namespace FormSystem

variable (L : FormSystem K ι) (a : FormWeight K ι)

/-- **EF13 (11.10)**: the exterior power `L̂` of a system of forms, whose forms at `v` are the
`L_{i_1}^{(v)} ∧ ⋯ ∧ L_{i_p}^{(v)}`, i.e. the rows of the `p`-th compound matrix of `L^{(v)}`. -/
noncomputable def exteriorPower (p : ℕ) : FormSystem K (Set.powersetCard ι p) where
  arch v := (L.arch v).compound p
  arch_det_ne_zero v := det_compound_ne_zero p (L.arch_det_ne_zero v)
  fin v := (L.fin v).compound p
  fin_det_ne_zero v := det_compound_ne_zero p (L.fin_det_ne_zero v)
  finite_range_fin := (L.finite_range_fin.image fun M ↦ M.compound p).subset <| by
    rintro _ ⟨v, rfl⟩
    exact ⟨L.fin v, ⟨v, rfl⟩, rfl⟩

variable {E : Type*} [Field E] [NumberField E] [Algebra K E]

omit [NumberField K] [NumberField E] in
/-- **EF13 (6.10)**: `(L_{i_1} ∧ ⋯ ∧ L_{i_p})(x_1 ∧ ⋯ ∧ x_p) = det(L_{i_k}(x_l))`, in matrix form:
the compound matrix acts on Plücker coordinates as the matrix acts on vectors. -/
theorem compound_map_mulVec_plucker (M : Matrix ι ι K) {p : ℕ} (x : Fin p → ι → E) :
    (M.compound p).map (algebraMap K E) *ᵥ plucker p x =
      plucker p fun r ↦ M.map (algebraMap K E) *ᵥ x r := by
  rw [← compound_map, compound_mulVec_plucker]

omit [NumberField E] in
/-- **EF13 (11.14), infinite places**: if every `x_r` has local factor at most `1/n` at an
infinite place `w`, then `x_0 ∧ ⋯ ∧ x_{p-1}` has local factor at most `1` for `L̂` and `â`. -/
theorem archFactor_exteriorPower_plucker_le {p : ℕ} (hp : p ≤ Fintype.card ι)
    (w : InfinitePlace E) {x : Fin p → ι → E}
    (hx : ∀ r, L.archFactor a w (x r) ≤ (Fintype.card ι : ℝ)⁻¹) :
    (L.exteriorPower p).archFactor (a.exteriorPower p) w (plucker p x) ≤ 1 := by
  set v := w.comap (algebraMap K E)
  set n := Fintype.card ι
  have hn : (p.factorial : ℝ) * ((n : ℝ)⁻¹) ^ p ≤ 1 := by
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    · simp
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hp0.trans_le hp
    rw [inv_pow, ← div_eq_mul_inv, div_le_one (pow_pos hn0 _)]
    exact_mod_cast (Nat.factorial_le_pow p).trans (Nat.pow_le_pow_left hp p)
  have hy (r : Fin p) (i : ι) :
      w (((L.arch v).map (algebraMap K E) *ᵥ x r) i) ≤ a.arch v i * (n : ℝ)⁻¹ := by
    have h1 : w (((L.arch v).map (algebraMap K E) *ᵥ x r) i) / a.arch v i ≤ (n : ℝ)⁻¹ :=
      (le_ciSup (Finite.bddAbove_range _) i).trans (hx r)
    rwa [div_le_iff₀ (a.arch_pos v i), mul_comm] at h1
  have : Nonempty (Set.powersetCard ι p) := Set.powersetCard.nonempty_iff.2 hp
  refine ciSup_le fun s ↦ ?_
  have hpos : 0 < ∏ i ∈ s.val, a.arch v i := prod_pos fun i _ ↦ a.arch_pos v i
  change w ((((L.arch v).compound p).map (algebraMap K E) *ᵥ plucker p x) s) /
    ∏ i ∈ s.val, a.arch v i ≤ 1
  rw [compound_map_mulVec_plucker, plucker_apply, div_le_one hpos]
  calc w (Matrix.of fun r q ↦ ((L.arch v).map (algebraMap K E) *ᵥ x r)
        (Set.powersetCard.ofFinEmbEquiv.symm s q)).det
      ≤ (Fintype.card (Fin p)).factorial *
          ∏ q, a.arch v (Set.powersetCard.ofFinEmbEquiv.symm s q) * (n : ℝ)⁻¹ :=
        abv_det_le_of_col w.1 _ fun r q ↦ hy r _
    _ = p.factorial * ((n : ℝ)⁻¹) ^ p * ∏ i ∈ s.val, a.arch v i := by
        rw [Fintype.card_fin, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
          Set.powersetCard.prod_ofFinEmbEquiv_symm]
        ring
    _ ≤ ∏ i ∈ s.val, a.arch v i := mul_le_of_le_one_left hpos.le hn

/-- **EF13 (11.14), finite places**: if every `x_r` has local factor at most `1` at a finite
place `w`, then so has `x_0 ∧ ⋯ ∧ x_{p-1}` for `L̂` and `â`. -/
theorem finFactor_exteriorPower_plucker_le {p : ℕ} (w : FinitePlace E) {x : Fin p → ι → E}
    (hx : ∀ r, L.finFactor a w (x r) ≤ 1) :
    (L.exteriorPower p).finFactor (a.exteriorPower p) w (plucker p x) ≤ 1 := by
  set v := w.under K
  set e := w.localDegree K
  have hy (r : Fin p) (i : ι) :
      w (((L.fin v).map (algebraMap K E) *ᵥ x r) i) ≤ a.fin v i ^ e := by
    have h1 : w (((L.fin v).map (algebraMap K E) *ᵥ x r) i) / a.fin v i ^ e ≤ 1 :=
      (le_ciSup (Finite.bddAbove_range _) i).trans (hx r)
    rwa [div_le_one (pow_pos (a.fin_pos v i) _)] at h1
  rcases isEmpty_or_nonempty (Set.powersetCard ι p) with hs | hs
  · simp [finFactor]
  refine ciSup_le fun s ↦ ?_
  have hpos : 0 < (∏ i ∈ s.val, a.fin v i) ^ e := pow_pos (prod_pos fun i _ ↦ a.fin_pos v i) _
  change w ((((L.fin v).compound p).map (algebraMap K E) *ᵥ plucker p x) s) /
    (∏ i ∈ s.val, a.fin v i) ^ e ≤ 1
  rw [compound_map_mulVec_plucker, plucker_apply, div_le_one hpos, ← prod_pow,
    ← Set.powersetCard.prod_ofFinEmbEquiv_symm]
  exact FinitePlace.apply_det_le_of_col w _ fun r q ↦ hy r _

end FormSystem

/-! ### The exponents above `v₀` (EF13 (11.12), (11.15)–(11.17), (11.21)) -/

section TopExponents

variable {n : ℕ} (k : Fin n)

/-- The top `(n - k)`-element subset `{k, …, n - 1}` of `Fin n`, EF13's `I_N`. -/
def topSet : Set.powersetCard (Fin n) (n - k) :=
  ⟨univ.filter fun i : Fin n ↦ (k : ℕ) ≤ i, by
    have : (univ.filter fun i : Fin n ↦ (k : ℕ) ≤ i) = Ici k := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_Ici]
      exact Iff.rfl
    simp only [Set.powersetCard.mem_iff]
    rw [this, Fin.card_Ici]⟩

theorem mem_topSet {i : Fin n} : i ∈ (topSet k).val ↔ (k : ℕ) ≤ i := by
  simp [topSet]

variable {k} {lam : Fin n → ℝ}

/-- **The products `ν_J = ∏_{j ∈ J} λ_j` off the top subset** (EF13 (11.12)): for increasing
`λ > 0` and `0 < k`, every `(n - k)`-element subset `J ≠ I_N` has
`ν_J ≤ ν_{I_N} λ_{k-1} / λ_k = ν_{I_{N-1}}`. -/
theorem prod_le_prod_topSet_mul (hk : 0 < (k : ℕ)) (hpos : ∀ i, 0 < lam i) (hmono : Monotone lam)
    {J : Set.powersetCard (Fin n) (n - k)} (hJ : J ≠ topSet k) :
    ∏ j ∈ J.val, lam j ≤
      (∏ i ∈ (topSet k).val, lam i) * (lam ⟨k - 1, by omega⟩ / lam k) := by
  set T := (topSet k).val
  set k' : Fin n := ⟨k - 1, by omega⟩
  set P := ∏ i ∈ J.val ∩ T, lam i
  have hP : 0 ≤ P := prod_nonneg fun i _ ↦ (hpos i).le
  have hJeq : ∏ j ∈ J.val, lam j = (∏ j ∈ J.val \ T, lam j) * P := by
    rw [← sdiff_inter_self_left J.val T, prod_sdiff inter_subset_left]
  have hTeq : ∏ j ∈ T, lam j = (∏ j ∈ T \ J.val, lam j) * P := by
    rw [← sdiff_inter_self_right T J.val, prod_sdiff inter_subset_right]
  have hcard : #(J.val \ T) = #(T \ J.val) := by
    have h1 := card_sdiff_add_card_inter J.val T
    have h2 := card_sdiff_add_card_inter T J.val
    rw [inter_comm] at h2
    have h3 : #J.val = #T := by rw [J.prop, (topSet k).prop]
    omega
  set d := #(J.val \ T)
  have hd : 1 ≤ d := by
    refine Nat.one_le_iff_ne_zero.2 fun h0 ↦ hJ ?_
    rw [Set.powersetCard.eq_iff_subset]
    exact sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h0)
  have hA : ∏ j ∈ J.val \ T, lam j ≤ lam k' ^ d := by
    rw [← prod_const]
    refine prod_le_prod₀ (fun i _ ↦ (hpos i).le) fun i hi ↦ hmono ?_
    have : ¬ (k : ℕ) ≤ i := fun h ↦ (mem_sdiff.1 hi).2 ((mem_topSet k).2 h)
    change (i : ℕ) ≤ k - 1
    omega
  have hB : lam k ^ d ≤ ∏ j ∈ T \ J.val, lam j := by
    rw [hcard, ← prod_const]
    exact prod_le_prod₀ (fun _ _ ↦ (hpos k).le) fun i hi ↦
      hmono ((mem_topSet k).1 (mem_sdiff.1 hi).1)
  have hkk : lam k' ≤ lam k := hmono (by change k - 1 ≤ (k : ℕ); omega)
  have hk0 := hpos k
  obtain ⟨e, he⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  calc ∏ j ∈ J.val, lam j ≤ lam k' ^ d * P := by
        rw [hJeq]
        exact mul_le_mul_of_nonneg_right hA hP
    _ = lam k' ^ e * lam k' * P := by rw [he, pow_succ]
    _ ≤ lam k ^ e * lam k' * P :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hpos _).le hkk e) (hpos _).le) hP
    _ = lam k ^ d * P * (lam k' / lam k) := by
        rw [he, pow_succ]
        field_simp
    _ ≤ (∏ j ∈ T \ J.val, lam j) * P * (lam k' / lam k) := by
        gcongr
        exact div_nonneg (hpos _).le hk0.le
    _ = (∏ i ∈ T, lam i) * (lam k' / lam k) := by rw [hTeq]

variable (lam) (π : Equiv.Perm (Fin n))

/-- **EF13 (11.15)**: `ν_{π̂⁻¹(I)} = ∏_{i ∈ I} λ_{π⁻¹ i}`, replaced by
`ν_{N-1} = ν_{I_N} λ_{k-1}/λ_k` when `π̂⁻¹(I) = I_N`. With `D = 3^{n³}`,
`Q^{ĉ_{I,v₀}(Q)} = D · topBound λ π I`. -/
noncomputable def topBound (I : Set.powersetCard (Fin n) (n - k)) : ℝ :=
  if ∀ i ∈ I.val, (k : ℕ) ≤ π.symm i then
    (∏ i ∈ I.val, lam (π.symm i)) * (lam ⟨k - 1, by omega⟩ / lam k)
  else ∏ i ∈ I.val, lam (π.symm i)

variable {lam π}

/-- `π̂⁻¹(I) = I_N` exactly for `I = π̂(I_N)`. -/
theorem forall_le_symm_iff (I : Set.powersetCard (Fin n) (n - k)) :
    (∀ i ∈ I.val, (k : ℕ) ≤ π.symm i) ↔
      I = Set.powersetCard.map (n - k) π.toEmbedding (topSet k) := by
  constructor
  · intro h
    rw [Set.powersetCard.eq_iff_subset]
    intro i hi
    simp only [Set.powersetCard.val_map, mem_map, Equiv.coe_toEmbedding]
    exact ⟨π.symm i, (mem_topSet k).2 (h i hi), by simp⟩
  · rintro rfl i hi
    simp only [Set.powersetCard.val_map, mem_map, Equiv.coe_toEmbedding] at hi
    obtain ⟨t, ht, rfl⟩ := hi
    simpa using (mem_topSet k).1 ht

omit [Fintype ι] in
theorem topBound_pos (hpos : ∀ i, 0 < lam i) (I : Set.powersetCard (Fin n) (n - k)) :
    0 < topBound lam π I := by
  unfold topBound
  split_ifs
  · exact mul_pos (prod_pos fun i _ ↦ hpos _) (div_pos (hpos _) (hpos _))
  · exact prod_pos fun i _ ↦ hpos _

omit [Fintype ι] in
/-- **EF13 (11.17) above `v₀`, the combinatorial core**: for `J ≠ I_N`,
`min(ν_{π̂⁻¹(I)}, ν_J) ≤ topBound λ π k I`. -/
theorem min_le_topBound (hk : 0 < (k : ℕ)) (hpos : ∀ i, 0 < lam i) (hmono : Monotone lam)
    (I : Set.powersetCard (Fin n) (n - k)) {J : Set.powersetCard (Fin n) (n - k)}
    (hJ : J ≠ topSet k) :
    min (∏ i ∈ I.val, lam (π.symm i)) (∏ j ∈ J.val, lam j) ≤ topBound lam π I := by
  unfold topBound
  split_ifs with h
  · refine (min_le_right _ _).trans ((prod_le_prod_topSet_mul hk hpos hmono hJ).trans_eq ?_)
    rw [(forall_le_symm_iff I).1 h]
    simp [prod_map]
  · exact min_le_left _ _

omit [Fintype ι] in
/-- **EF13 (11.21), the product**: `∏_I topBound λ π k I = (λ_0 ⋯ λ_{n-1})^{C(n-1, n-k-1)}
λ_{k-1} / λ_k`, since `I ↦ π̂⁻¹(I)` permutes the subsets and exactly one is replaced. -/
theorem prod_topBound (hk : 0 < (k : ℕ)) :
    ∏ I : Set.powersetCard (Fin n) (n - k), topBound lam π I =
      (∏ i, lam i) ^ ((n - 1).choose (n - k - 1)) * (lam ⟨k - 1, by omega⟩ / lam k) := by
  set I₀ := Set.powersetCard.map (n - k) π.toEmbedding (topSet k)
  set r := lam ⟨k - 1, by omega⟩ / lam k
  have h1 (I : Set.powersetCard (Fin n) (n - k)) :
      topBound lam π I = (∏ i ∈ I.val, lam (π.symm i)) * if I = I₀ then r else 1 := by
    unfold topBound
    split_ifs with h2 h3 h3
    · rfl
    · exact absurd ((forall_le_symm_iff I).1 h2) h3
    · exact absurd ((forall_le_symm_iff I).2 h3) h2
    · rw [mul_one]
  rw [prod_congr rfl fun I _ ↦ h1 I, prod_mul_distrib, prod_ite_eq' univ I₀ fun _ ↦ r,
    ite_eq_left (mem_univ _),
    Set.powersetCard.prod_eq_prod_powersetCard (f := fun s ↦ ∏ i ∈ s, lam (π.symm i)),
    prod_powersetCard_prod (by omega), Fintype.card_fin, prod_pow,
    Equiv.prod_comp π.symm lam]

omit [Fintype ι] in
/-- **EF13 (11.21)**: with `Q^{ĉ_{I,v₀}} = D · topBound λ π k I`, the sum of the `ĉ_{I,v₀}` is the
logarithm to base `Q` of `D^N (λ_0 ⋯ λ_{n-1})^{C(n-1, n-k-1)} λ_{k-1}/λ_k`, `N = C(n, n-k)`. -/
theorem sum_logb_topBound (hk : 0 < (k : ℕ)) (hpos : ∀ i, 0 < lam i) {D : ℝ} (hD : 0 < D)
    (Q : ℝ) :
    ∑ I : Set.powersetCard (Fin n) (n - k), Real.logb Q (D * topBound lam π I) =
      Real.logb Q (D ^ n.choose (n - k) *
        ((∏ i, lam i) ^ ((n - 1).choose (n - k - 1)) * (lam ⟨k - 1, by omega⟩ / lam k))) := by
  have hD' : ∏ _I : Set.powersetCard (Fin n) (n - k), D = D ^ n.choose (n - k) := by
    rw [Set.powersetCard.prod_eq_prod_powersetCard (f := fun _ ↦ D), prod_const,
      card_powersetCard, card_univ, Fintype.card_fin]
  rw [← hD', ← prod_topBound hk, ← prod_mul_distrib,
    Real.logb_prod _ _ fun I _ ↦ (mul_pos hD (topBound_pos hpos I)).ne']

omit [Fintype ι] in
/-- **EF13 (11.14), (11.17) above `v₀`**: if Davenport's lemma gives
`|h_{j, π(i)}|_w ≤ (B min(λ_i, λ_j))^m` (EF13 (11.7)), then for every `(n-k)`-element subset
`J ≠ I_N`, the Plücker coordinates of `ĥ_J = h_{j_1} ∧ ⋯ ∧ h_{j_{n-k}}` satisfy
`|ĥ_J(I)|_w ≤ (B^{n-k} · topBound λ π k I)^m`. -/
theorem FinitePlace.apply_plucker_le_topBound {E : Type*} [Field E] [NumberField E]
    (w : FinitePlace E) (hk : 0 < (k : ℕ)) (hpos : ∀ i, 0 < lam i) (hmono : Monotone lam)
    {h : Fin n → Fin n → E} {B : ℝ} (hB : 0 ≤ B) (m : ℕ)
    (hb : ∀ i j, w (h j (π i)) ≤ (B * min (lam i) (lam j)) ^ m)
    {J : Set.powersetCard (Fin n) (n - k)} (hJ : J ≠ topSet k)
    (I : Set.powersetCard (Fin n) (n - k)) :
    w (plucker (n - k) (fun r ↦ h (Set.powersetCard.ofFinEmbEquiv.symm J r)) I) ≤
      (B ^ (n - k) * topBound lam π I) ^ m := by
  have h' (r : Fin (n - k)) (i : Fin n) :
      w (h (Set.powersetCard.ofFinEmbEquiv.symm J r) i) ≤
        (B * min (lam (π.symm i)) (lam (Set.powersetCard.ofFinEmbEquiv.symm J r))) ^ m := by
    simpa using hb (π.symm i) (Set.powersetCard.ofFinEmbEquiv.symm J r)
  refine (FinitePlace.apply_plucker_le w hB (fun i ↦ (hpos _).le) (fun r ↦ (hpos _).le) m h'
    I).trans ?_
  rw [Set.powersetCard.prod_ofFinEmbEquiv_symm J lam]
  gcongr
  · exact mul_nonneg (pow_nonneg hB _) (le_min (prod_nonneg fun i _ ↦ (hpos _).le)
      (prod_nonneg fun i _ ↦ (hpos _).le))
  · exact min_le_topBound hk hpos hmono I hJ

end TopExponents

/-! ### The exponents `ĉ` off `v₀` (EF13 Lemma 11.4, (11.18)–(11.20)) -/

namespace FormExponent

variable (c : FormExponent K ι) {p : ℕ}

omit [LinearOrder ι] in
/-- **EF13 (11.18)**, infinite places: `Σ_s ĉ_{s,v} = C(n-1, p-1) Σ_i c_{iv}`. -/
theorem sum_exteriorPower_arch (hp : 1 ≤ p) (v : InfinitePlace K) :
    ∑ s, (c.exteriorPower p).arch v s =
      (Fintype.card ι - 1).choose (p - 1) * ∑ i, c.arch v i := by
  change ∑ s : Set.powersetCard ι p, ∑ i ∈ s.val, c.arch v i = _
  rw [Set.powersetCard.sum_eq_sum_powersetCard (f := fun s ↦ ∑ i ∈ s, c.arch v i),
    sum_powersetCard_sum hp]
  simp only [nsmul_eq_mul, ← mul_sum]

omit [LinearOrder ι] in
/-- **EF13 (11.18)**, finite places. -/
theorem sum_exteriorPower_fin (hp : 1 ≤ p) (v : FinitePlace K) :
    ∑ s, (c.exteriorPower p).fin v s =
      (Fintype.card ι - 1).choose (p - 1) * ∑ i, c.fin v i := by
  change ∑ s : Set.powersetCard ι p, ∑ i ∈ s.val, c.fin v i = _
  rw [Set.powersetCard.sum_eq_sum_powersetCard (f := fun s ↦ ∑ i ∈ s, c.fin v i),
    sum_powersetCard_sum hp]
  simp only [nsmul_eq_mul, ← mul_sum]

omit [LinearOrder ι] in
/-- A `p`-element subset with `1 ≤ p < #ι` is nonempty and proper. -/
theorem _root_.Set.powersetCard.nonempty_ne_univ (hp : 1 ≤ p) (hpn : p < Fintype.card ι)
    (s : Set.powersetCard ι p) : s.val.Nonempty ∧ s.val ≠ univ := by
  have hs := Set.powersetCard.card_eq s
  refine ⟨card_pos.1 (by omega), fun h ↦ ?_⟩
  rw [h, card_univ] at hs
  omega

omit [LinearOrder ι] in
/-- **EF13 (11.19)**, infinite places: if `Σ_i c_{iv} = 0`, then
`|ĉ_{s,v}| ≤ (n - 1) max_i c_{iv}`. -/
theorem abs_exteriorPower_arch_le (hp : 1 ≤ p) (hpn : p < Fintype.card ι) {v : InfinitePlace K}
    (h0 : ∑ i, c.arch v i = 0) (s : Set.powersetCard ι p) :
    |(c.exteriorPower p).arch v s| ≤ (Fintype.card ι - 1 : ℕ) * ⨆ i, c.arch v i :=
  abs_sum_le_of_sum_eq_zero h0 (fun i ↦ le_ciSup (Finite.bddAbove_range _) i)
    (Set.powersetCard.nonempty_ne_univ hp hpn s).1
    (Set.powersetCard.nonempty_ne_univ hp hpn s).2

omit [LinearOrder ι] in
/-- **EF13 (11.19)**, finite places. -/
theorem abs_exteriorPower_fin_le (hp : 1 ≤ p) (hpn : p < Fintype.card ι) {v : FinitePlace K}
    (h0 : ∑ i, c.fin v i = 0) (s : Set.powersetCard ι p) :
    |(c.exteriorPower p).fin v s| ≤ (Fintype.card ι - 1 : ℕ) * ⨆ i, c.fin v i :=
  abs_sum_le_of_sum_eq_zero h0 (fun i ↦ le_ciSup (Finite.bddAbove_range _) i)
    (Set.powersetCard.nonempty_ne_univ hp hpn s).1
    (Set.powersetCard.nonempty_ne_univ hp hpn s).2

omit [LinearOrder ι] in
/-- **EF13 (11.20)**: if `Σ_i c_{iv} = 0` at every place, then
`Σ_v max_s |ĉ_{s,v}| ≤ (n - 1) Σ_v max_i c_{iv}`. -/
theorem sum_iSup_abs_exteriorPower_le (hp : 1 ≤ p) (hpn : p < Fintype.card ι)
    (h0a : ∀ v, ∑ i, c.arch v i = 0) (h0f : ∀ v, ∑ i, c.fin v i = 0) :
    (∑ v, ⨆ s, |(c.exteriorPower p).arch v s|) + ∑ᶠ v, ⨆ s, |(c.exteriorPower p).fin v s| ≤
      (Fintype.card ι - 1 : ℕ) * ((∑ v, ⨆ i, c.arch v i) + ∑ᶠ v, ⨆ i, c.fin v i) := by
  have : Nonempty (Set.powersetCard ι p) := Set.powersetCard.nonempty_iff.2 hpn.le
  have hfin (v : FinitePlace K) (hv : c.fin v = 0) :
      (⨆ s, |(c.exteriorPower p).fin v s|) = 0 ∧ (⨆ i, c.fin v i) = 0 := by
    have : (c.exteriorPower p).fin v = 0 := by
      funext s
      simp [exteriorPower, hv]
    simp [this, hv]
  have hsupp1 : (Function.support fun v ↦ ⨆ s, |(c.exteriorPower p).fin v s|).Finite :=
    c.finite_setOf_fin_ne_zero.subset fun v hv h ↦ hv (hfin v h).1
  have hsupp2 : (Function.support fun v ↦ ⨆ i, c.fin v i).Finite :=
    c.finite_setOf_fin_ne_zero.subset fun v hv h ↦ hv (hfin v h).2
  rw [mul_add, mul_sum, mul_finsum' _ _ hsupp2]
  gcongr with v
  · exact ciSup_le fun s ↦ c.abs_exteriorPower_arch_le hp hpn (h0a v) s
  · refine finsum_le_finsum hsupp1 ?_ fun v ↦ ciSup_le fun s ↦
      c.abs_exteriorPower_fin_le hp hpn (h0f v) s
    exact hsupp2.subset fun v hv h ↦ hv (by simp [h])

end FormExponent

/-! ### The inverses of the exterior powers (EF13 Lemma 11.5) -/

theorem _root_.Matrix.inv_compound {F : Type*} [Field F] {κ : Type*} [Fintype κ] [LinearOrder κ]
    (p : ℕ) {M : Matrix κ κ F} (h : M.det ≠ 0) : (M.compound p)⁻¹ = M⁻¹.compound p :=
  inv_eq_right_inv (by rw [← compound_mul, mul_nonsing_inv _ h.isUnit, compound_one])

namespace FormSystem

variable (L : FormSystem K ι)

/-- If the forms at `v₀` are the coordinates (EF13 (8.8)), the coordinate forms are among the
forms of the system. -/
theorem one_mem_forms {v₀ : FinitePlace K} (hL : L.fin v₀ = 1) (i : ι) :
    (1 : Matrix ι ι K) i ∈ L.forms := by
  rw [← hL]
  exact L.fin_mem_forms v₀ i

variable {L}

/-- The entries of `B⁻¹`, for `B` with rows among the forms, are at most `max_d |d| / |det B|`
over `d ∈ detSet`, when the coordinate forms belong to the system. -/
theorem apply_inv_le (f : AbsoluteValue K ℝ) (h1 : ∀ i, (1 : Matrix ι ι K) i ∈ L.forms)
    {B : Matrix ι ι K} (hB : ∀ i, B i ∈ L.forms) (i j : ι) :
    f (B⁻¹ i j) ≤ (⨆ e : L.detSet, f e) / f B.det := by
  simpa using L.apply_mul_inv_le f hB h1 i j

/-- **EF13 Lemma 11.5, local form at an infinite place**: the entries of the inverse of the
matrix of `L̂^{(v)}` are at most `p! (max_d |d|_v / |det L^{(v)}|_v)^p`. -/
theorem apply_inv_exteriorPower_arch_le (h1 : ∀ i, (1 : Matrix ι ι K) i ∈ L.forms)
    (v : InfinitePlace K) (p : ℕ) (s t : Set.powersetCard ι p) :
    v (((L.exteriorPower p).arch v)⁻¹ s t) ≤
      p.factorial * ((⨆ e : L.detSet, v e) / v (L.arch v).det) ^ p := by
  change v (((L.arch v).compound p)⁻¹ s t) ≤ _
  rw [inv_compound p (L.arch_det_ne_zero v), compound_apply, plucker_apply]
  refine (abv_det_le_of_col v.1 _ (b := fun _ ↦ (⨆ e : L.detSet, v e) / v (L.arch v).det)
    fun r q ↦ apply_inv_le v.1 h1 (L.arch_mem_forms v) _ _).trans_eq ?_
  simp [prod_const, div_pow]

/-- **EF13 Lemma 11.5, local form at a finite place**: the entries of the inverse of the matrix
of `L̂^{(v)}` are at most `(max_d |d|_v / |det L^{(v)}|_v)^p`. -/
theorem apply_inv_exteriorPower_fin_le (h1 : ∀ i, (1 : Matrix ι ι K) i ∈ L.forms)
    (v : FinitePlace K) (p : ℕ) (s t : Set.powersetCard ι p) :
    v (((L.exteriorPower p).fin v)⁻¹ s t) ≤ ((⨆ e : L.detSet, v e) / v (L.fin v).det) ^ p := by
  change v (((L.fin v).compound p)⁻¹ s t) ≤ _
  rw [inv_compound p (L.fin_det_ne_zero v), compound_apply, plucker_apply]
  refine (FinitePlace.apply_det_le_of_col v _
    (b := fun _ ↦ (⨆ e : L.detSet, v e) / v (L.fin v).det)
    fun r q ↦ apply_inv_le v.1 h1 (L.fin_mem_forms v) _ _).trans_eq ?_
  simp [prod_const, div_pow]

variable (L)

/-- **EF13 Lemma 11.5, product form**, relative to `K`: the product over the places of the local
bounds is `p!^{[K:ℚ]} (H_L / Δ_L)^p`. -/
theorem prod_invBound (p : ℕ) :
    (∏ v : InfinitePlace K,
        (p.factorial * ((⨆ e : L.detSet, v e) / v (L.arch v).det) ^ p) ^ v.mult) *
      ∏ᶠ v : FinitePlace K, ((⨆ e : L.detSet, v e) / v (L.fin v).det) ^ p =
      (p.factorial : ℝ) ^ finrank ℚ K * (L.mulFormHeight / L.mulDet) ^ p := by
  have hM := L.hasFiniteMulSupport_iSup_detSet
  have hD := L.hasFiniteMulSupport_det_fin
  have hMD : (fun v : FinitePlace K ↦
      (⨆ e : L.detSet, v e) / v (L.fin v).det).HasFiniteMulSupport :=
    (hM.union hD).subset (Function.mulSupport_div _ _)
  rw [← finprod_pow hMD, finprod_div_distrib hM hD, mulFormHeight, mulDet]
  simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
    div_pow, prod_div_distrib, ← pow_mul]
  have hpow (f : InfinitePlace K → ℝ) : ∏ v, f v ^ (p * v.mult) = (∏ v, f v ^ v.mult) ^ p := by
    rw [← prod_pow]
    exact prod_congr rfl fun v _ ↦ by ring
  rw [hpow, hpow]
  ring

/-- **EF13 Lemma 11.5**, absolute form: the product over the places of the bounds for the entries
of the inverses of the matrices of `L̂` is, after the `[K:ℚ]`-th root, at most
`p! · H_L^{p C(r, n)}`, `r` the number of distinct forms (through EF13 (7.4)). EF13 bound it by
`H_L^{R^n}` through Jacobi's complementary-minor identity; we bound the minors of `L^{(v)⁻¹}`
directly, which costs the factor `p!`. -/
theorem prod_invBound_rpow_le (p : ℕ) :
    ((∏ v : InfinitePlace K,
        (p.factorial * ((⨆ e : L.detSet, v e) / v (L.arch v).det) ^ p) ^ v.mult) *
      ∏ᶠ v : FinitePlace K, ((⨆ e : L.detSet, v e) / v (L.fin v).det) ^ p) ^
        ((finrank ℚ K : ℝ))⁻¹ ≤
      p.factorial * L.absFormHeight ^ ((p : ℝ) * L.forms.card.choose (Fintype.card ι)) := by
  set d := finrank ℚ K
  have hd : d ≠ 0 := finrank_pos.ne'
  set C : ℝ := (L.forms.card.choose (Fintype.card ι) : ℝ)
  have hH1 : 1 ≤ L.mulFormHeight := L.one_le_mulFormHeight
  have hD0 := L.mulDet_pos
  have hA1 : 1 ≤ L.absFormHeight := Real.one_le_rpow hH1 (by positivity)
  have hA0 : 0 < L.absFormHeight := zero_lt_one.trans_le hA1
  have hX : 0 ≤ L.mulFormHeight / L.mulDet := div_nonneg (zero_le_one.trans hH1) hD0.le
  have key : ((p.factorial : ℝ) ^ d * (L.mulFormHeight / L.mulDet) ^ p) ^ ((d : ℝ))⁻¹ =
      p.factorial * (L.absFormHeight / L.absDet) ^ p := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.pow_rpow_inv_natCast (by positivity) hd]
    congr 1
    rw [← Real.rpow_natCast (L.mulFormHeight / L.mulDet) p, ← Real.rpow_mul hX,
      mul_comm (p : ℝ), Real.rpow_mul hX, Real.rpow_natCast,
      Real.div_rpow (zero_le_one.trans hH1) hD0.le]
    rfl
  rw [prod_invBound, key]
  gcongr
  calc (L.absFormHeight / L.absDet) ^ p ≤ (L.absFormHeight ^ C) ^ p := by
        refine pow_le_pow_left₀ (div_nonneg hA0.le L.absDet_pos.le) ?_ p
        calc L.absFormHeight / L.absDet ≤ L.absFormHeight / L.absFormHeight ^ (1 - C) :=
              div_le_div_of_nonneg_left hA0.le (Real.rpow_pos_of_pos hA0 _)
                L.absFormHeight_rpow_le_absDet
          _ = L.absFormHeight ^ C := by
              rw [div_eq_iff (Real.rpow_pos_of_pos hA0 _).ne', ← Real.rpow_add hA0]
              norm_num
    _ = L.absFormHeight ^ ((p : ℝ) * C) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le, mul_comm]

end FormSystem

end NumberField

end
end IntervalSource17

-- Upstream file QuantitativeSubspace/FormInverseHeight.lean
section IntervalSource18
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# The joint height of the inverses of the exterior powers (EF13 Lemma 11.5)

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, Lemma 11.5.

EF13's Lemma 11.5 bounds the joint height `H*(Â_1⁻¹, …, Â_s⁻¹)` of the inverses of the distinct
matrices `Â_v` of the exterior power `L̂` by `H_L^{R^n}`. Lemma 13.5 uses it through Siegel's
lemma: one place `w` has to dominate the entries of *all* the inverse matrices at once, whatever
the place `v` they come from. The per-place bound of `QuantitativeSubspace.FormExteriorPower`
(`apply_inv_exteriorPower_arch_le`, `v = w`) is not enough for that.

Here the joint bound is stated in the form the multihomogeneous Siegel lemma of
`DiophantineApproximation.SubspaceAuxiliary` consumes: a *reference tuple* `L.invTuple p`, made of
the entries of all the `((L^{(v)})^{∧p})⁻¹` together with `1`, whose local factor at every
absolute value dominates each matrix (`le_iSup_invTuple`), and whose height is bounded
(`mulHeight_invTuple_le`):

`H(invTuple) ≤ p!^{[K:ℚ]} H_L^{2 p s}`, relative to `K`, `s = #matSet` the number of distinct
matrices `L^{(v)}`.

## Main results

* `NumberField.FormSystem.matSet`: the finitely many matrices `L^{(v)}`.
* `NumberField.FormSystem.apply_inv_compound_le` and `apply_inv_compound_le_of_isNonarchimedean`:
  the local bounds of Lemma 11.5 at any absolute value `w`, for any of the matrices.
* `NumberField.FormSystem.mulHeight_invTuple_le`: **the joint form of Lemma 11.5.**

## Implementation notes

⚠ **The constant is not EF13's.** EF13 bound `max_v ‖det L^{(v)}‖_w⁻¹` through Lemma 10.1 and
get the exponent `1 + N' (C(r, n) - 1) ≤ R^n`. Here every inverse determinant is cleared with the
product `δ = ∏_{B ∈ matSet} det B`: `1 / |det B|_w ≤ m_w^{s-1} / |δ|_w` with
`m_w = max_{e ∈ detSet} |e|_w`, and `H(δ) ≤ H_L^s`. This gives `p!^{[K:ℚ]} H_L^{2ps}`, with
`s ≤ R^n` (ordered `n`-tuples of forms). The factor `p!` at the infinite places is Hadamard's,
which EF13 hide in their `‖·‖_{v,1}`-normalization.
-/



open Finset Module Matrix
open exteriorPower (plucker plucker_apply)

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [IsDomain R]

/-- **The ultrametric Hadamard bound** at a nonarchimedean absolute value: if the entries of the
`j`-th column are at most `b j`, the determinant is at most `∏_j b j`. -/
theorem abv_det_le_of_col_of_isNonarchimedean {f : AbsoluteValue R ℝ} (hf : IsNonarchimedean f)
    (M : Matrix n n R) {b : n → ℝ} (hb : ∀ i j, f (M i j) ≤ b j) : f M.det ≤ ∏ j, b j := by
  have hle (σ : Equiv.Perm n) : f (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ ∏ j, b j := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
    · simp only [h, Units.smul_def, one_smul, Units.val_neg, Units.val_one, neg_smul,
        AbsoluteValue.map_neg, map_prod]
      exact prod_le_prod₀ (fun _ _ ↦ apply_nonneg _ _) fun i _ ↦ hb _ _
  rw [det_apply]
  exact (hf.apply_sum_le_sup univ_nonempty).trans (Finset.sup'_le _ _ fun σ _ ↦ hle σ)

end Matrix

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]

namespace FormSystem

variable (L : FormSystem K ι)

/-- **The matrices `L^{(v)}`** of the system, over all places: a finite set (EF13's
`A_1, …, A_s`). -/
noncomputable def matSet : Finset (Matrix ι ι K) :=
  ((Set.finite_range L.arch).union L.finite_range_fin).toFinset

theorem arch_mem_matSet (v : InfinitePlace K) : L.arch v ∈ L.matSet := by
  simp [matSet]

theorem fin_mem_matSet (v : FinitePlace K) : L.fin v ∈ L.matSet := by
  simp [matSet]

variable {L}

theorem mem_forms_of_mem_matSet {B : Matrix ι ι K} (hB : B ∈ L.matSet) (i : ι) :
    B i ∈ L.forms := by
  simp only [matSet, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_range] at hB
  rcases hB with ⟨v, rfl⟩ | ⟨v, rfl⟩
  exacts [L.arch_mem_forms v i, L.fin_mem_forms v i]

open scoped Classical in
theorem det_mem_detSet_of_mem_matSet {B : Matrix ι ι K} (hB : B ∈ L.matSet) :
    B.det ∈ L.detSet :=
  Finset.mem_image.mpr ⟨B, Fintype.mem_piFinset.mpr (mem_forms_of_mem_matSet hB), rfl⟩

theorem det_ne_zero_of_mem_matSet {B : Matrix ι ι K} (hB : B ∈ L.matSet) : B.det ≠ 0 := by
  simp only [matSet, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_range] at hB
  rcases hB with ⟨v, rfl⟩ | ⟨v, rfl⟩
  exacts [L.arch_det_ne_zero v, L.fin_det_ne_zero v]

variable (L)

theorem matSet_nonempty : L.matSet.Nonempty :=
  ⟨_, L.arch_mem_matSet (Classical.arbitrary _)⟩

/-- If the coordinate forms belong to the system, `1 ∈ detSet`. -/
theorem one_mem_detSet (h1 : ∀ i, (1 : Matrix ι ι K) i ∈ L.forms) : (1 : K) ∈ L.detSet := by
  classical
  exact Finset.mem_image.mpr ⟨fun i ↦ (1 : Matrix ι ι K) i, Fintype.mem_piFinset.mpr h1,
    Matrix.det_one⟩

variable {L}

/-- The local factor `max_{e ∈ detSet} |e|_w` is at least `1` once `1 ∈ detSet`. -/
theorem one_le_iSup_detSet (h1 : ∀ i, (1 : Matrix ι ι K) i ∈ L.forms) (w : AbsoluteValue K ℝ) :
    1 ≤ ⨆ e : L.detSet, w e := by
  simpa using L.le_iSup_detSet w (L.one_mem_detSet h1)

/-! ### The local bounds of Lemma 11.5 at any absolute value -/

/-- **EF13 Lemma 11.5, local form, archimedean type**: at any absolute value `w`, the entries of
`(B^{∧p})⁻¹` for `B ∈ matSet` are at most `p! (max_{e ∈ detSet} |e|_w / |det B|_w)^p`. -/
theorem apply_inv_compound_le (h1 : ∀ i, (1 : Matrix ι ι K) i ∈ L.forms) {B : Matrix ι ι K}
    (hB : B ∈ L.matSet) (w : AbsoluteValue K ℝ) (p : ℕ) (s t : Set.powersetCard ι p) :
    w ((B.compound p)⁻¹ s t) ≤ p.factorial * ((⨆ e : L.detSet, w e) / w B.det) ^ p := by
  rw [inv_compound p (det_ne_zero_of_mem_matSet hB), compound_apply, plucker_apply]
  refine (abv_det_le_of_col w _ (b := fun _ ↦ (⨆ e : L.detSet, w e) / w B.det)
    fun r q ↦ apply_inv_le w h1 (mem_forms_of_mem_matSet hB) _ _).trans_eq ?_
  simp [prod_const, div_pow]

/-- **EF13 Lemma 11.5, local form, nonarchimedean type**: at a nonarchimedean absolute value the
factor `p!` drops out. -/
theorem apply_inv_compound_le_of_isNonarchimedean (h1 : ∀ i, (1 : Matrix ι ι K) i ∈ L.forms)
    {B : Matrix ι ι K} (hB : B ∈ L.matSet) {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w)
    (p : ℕ) (s t : Set.powersetCard ι p) :
    w ((B.compound p)⁻¹ s t) ≤ ((⨆ e : L.detSet, w e) / w B.det) ^ p := by
  rw [inv_compound p (det_ne_zero_of_mem_matSet hB), compound_apply, plucker_apply]
  refine (abv_det_le_of_col_of_isNonarchimedean hw _
    (b := fun _ ↦ (⨆ e : L.detSet, w e) / w B.det)
    fun r q ↦ apply_inv_le w h1 (mem_forms_of_mem_matSet hB) _ _).trans_eq ?_
  simp [prod_const, div_pow]

variable (L)

/-- The product `δ = ∏_{B ∈ matSet} det B` that clears all the inverse determinants. -/
noncomputable def detProd : K := ∏ B ∈ L.matSet, B.det

theorem detProd_ne_zero : L.detProd ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hB ↦ det_ne_zero_of_mem_matSet hB

variable {L}

/-- `max_e |e|_w / |det B|_w ≤ max_e |e|_w ^ s / |δ|_w` with `s = #matSet`. -/
theorem iSup_detSet_div_le (h1 : ∀ i, (1 : Matrix ι ι K) i ∈ L.forms) {B : Matrix ι ι K}
    (hB : B ∈ L.matSet) (w : AbsoluteValue K ℝ) :
    (⨆ e : L.detSet, w e) / w B.det ≤
      (⨆ e : L.detSet, w e) ^ #L.matSet * w L.detProd⁻¹ := by
  classical
  set m := ⨆ e : L.detSet, w e
  have hm1 : 1 ≤ m := one_le_iSup_detSet h1 w
  have hdB : 0 < w B.det := w.pos (det_ne_zero_of_mem_matSet hB)
  have hδ : 0 < w L.detProd := w.pos L.detProd_ne_zero
  have hsplit : w L.detProd = w B.det * ∏ B' ∈ L.matSet.erase B, w B'.det := by
    rw [detProd, ← mul_prod_erase _ _ hB, map_mul, map_prod]
  have hle : ∏ B' ∈ L.matSet.erase B, w B'.det ≤ m ^ (#L.matSet - 1) := by
    rw [← card_erase_of_mem hB, ← prod_const]
    exact prod_le_prod₀ (fun _ _ ↦ apply_nonneg _ _) fun B' hB' ↦
      L.le_iSup_detSet w (det_mem_detSet_of_mem_matSet (mem_of_mem_erase hB'))
  have hP : 0 < ∏ B' ∈ L.matSet.erase B, w B'.det :=
    prod_pos fun B' hB' ↦ w.pos (det_ne_zero_of_mem_matSet (mem_of_mem_erase hB'))
  have hcard : #L.matSet = (#L.matSet - 1) + 1 := by
    have := card_pos.mpr ⟨B, hB⟩
    omega
  calc m / w B.det = m * (∏ B' ∈ L.matSet.erase B, w B'.det) / w L.detProd := by
        rw [hsplit, mul_div_mul_right _ _ hP.ne']
    _ ≤ m * m ^ (#L.matSet - 1) / w L.detProd :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (zero_le_one.trans hm1)) hδ.le
    _ = m ^ #L.matSet * w L.detProd⁻¹ := by
        rw [map_inv₀, ← pow_succ', ← hcard, div_eq_mul_inv]

/-! ### The reference tuple -/

variable (L) in
/-- **The reference tuple of Lemma 11.5**: `1` and the entries of the inverses of the `p`-th
compounds of all the matrices `L^{(v)}`. -/
noncomputable def invTuple (p : ℕ) :
    Option (L.matSet × Set.powersetCard ι p × Set.powersetCard ι p) → K :=
  fun q ↦ q.elim 1 fun q ↦ ((q.1 : Matrix ι ι K).compound p)⁻¹ q.2.1 q.2.2

/-- **The reference tuple dominates every inverse matrix**, at every absolute value: the hypothesis
`hMy` of the multihomogeneous Siegel lemma. -/
theorem le_iSup_invTuple {p : ℕ} {B : Matrix ι ι K} (hB : B ∈ L.matSet)
    (w : AbsoluteValue K ℝ) :
    (⨆ q : Set.powersetCard ι p × Set.powersetCard ι p, w ((B.compound p)⁻¹ q.1 q.2)) ⊔ 1 ≤
      ⨆ s, w (L.invTuple p s) := by
  have hbdd : BddAbove (Set.range fun s ↦ w (L.invTuple p s)) := Finite.bddAbove_range _
  have h1 : 1 ≤ ⨆ s, w (L.invTuple p s) :=
    le_ciSup_of_le hbdd none (by simp [invTuple])
  refine sup_le (Real.iSup_le (fun q ↦ le_ciSup_of_le hbdd (some (⟨B, hB⟩, q)) le_rfl)
    (zero_le_one.trans h1)) h1

theorem invTuple_ne_zero (p : ℕ) : L.invTuple p ≠ 0 := fun h ↦ by
  simpa [invTuple] using congrFun h none

/-- The local factor of `invTuple` at any absolute value, against the local factors of `δ⁻¹ ^ p`
(with `1`) and of `detSet`. -/
theorem iSup_invTuple_le (h1 : ∀ i, (1 : Matrix ι ι K) i ∈ L.forms) (p : ℕ)
    (w : AbsoluteValue K ℝ) {C : ℝ} (hC : 1 ≤ C)
    (hloc : ∀ B ∈ L.matSet, ∀ s t : Set.powersetCard ι p,
      w ((B.compound p)⁻¹ s t) ≤ C * ((⨆ e : L.detSet, w e) / w B.det) ^ p) :
    (⨆ q, w (L.invTuple p q)) ≤
      C * ((⨆ i, w (![L.detProd⁻¹ ^ p, 1] i)) *
        (⨆ e : L.detSet, w e) ^ (p * #L.matSet)) := by
  set m := ⨆ e : L.detSet, w e
  have hm1 : 1 ≤ m := one_le_iSup_detSet h1 w
  have hz : ∀ i, w (![L.detProd⁻¹ ^ p, 1] i) ≤ ⨆ i, w (![L.detProd⁻¹ ^ p, 1] i) :=
    fun i ↦ le_ciSup (f := fun i ↦ w (![L.detProd⁻¹ ^ p, 1] i)) (Finite.bddAbove_range _) i
  have hz0 := hz 0
  have hz1 := hz 1
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, map_one] at hz0 hz1
  have hmp : 1 ≤ m ^ (p * #L.matSet) := one_le_pow₀ hm1
  refine Real.iSup_le (fun q ↦ ?_) (by positivity)
  rcases q with _ | ⟨⟨B, hB⟩, s, t⟩
  · simp only [invTuple, Option.elim_none, map_one]
    calc (1 : ℝ) ≤ C * (1 * 1) := by simpa using hC
      _ ≤ _ := by gcongr
  · simp only [invTuple, Option.elim_some]
    refine (hloc B hB s t).trans ?_
    gcongr
    calc (m / w B.det) ^ p ≤ (m ^ #L.matSet * w L.detProd⁻¹) ^ p := by
          exact pow_le_pow_left₀ (div_nonneg (zero_le_one.trans hm1) (apply_nonneg _ _))
            (iSup_detSet_div_le h1 hB w) p
      _ = w (L.detProd⁻¹ ^ p) * m ^ (p * #L.matSet) := by
          rw [mul_pow, ← pow_mul, map_pow, mul_comm, mul_comm (#L.matSet)]
      _ ≤ _ := by gcongr

variable (L) in
/-- `H(det B) ≤ H_L` for a determinant of the system, relative to `K`. -/
theorem mulHeight₁_le_mulFormHeight (h1 : ∀ i, (1 : Matrix ι ι K) i ∈ L.forms) {d : K}
    (hd : d ∈ L.detSet) : Height.mulHeight₁ d ≤ L.mulFormHeight := by
  have hy : (fun e : L.detSet ↦ (e : K)) ≠ 0 := fun h ↦ by
    simpa using congrFun h ⟨1, L.one_mem_detSet h1⟩
  have hloc (w : AbsoluteValue K ℝ) : (⨆ i, w (![d, 1] i)) ≤ (⨆ e : L.detSet, w e) := by
    refine ciSup_le fun i ↦ ?_
    fin_cases i
    · exact L.le_iSup_detSet w hd
    · simpa using one_le_iSup_detSet h1 w
  have := Height.mulHeight_le_pow_mul_pow (C := 1) (D := 1) le_rfl hy
    (fun w _ ↦ by simpa using hloc w) fun w _ ↦ by simpa using hloc w
  rw [Height.mulHeight₁_eq_mulHeight]
  refine this.trans_eq ?_
  rw [one_pow, one_mul, pow_one, NumberField.mulHeight_eq hy]
  rfl

variable (L) in
/-- **EF13 Lemma 11.5, joint form**: the reference tuple has height at most
`p!^{[K:ℚ]} H_L^{2 p s}`, relative to `K`, `s = #matSet`. -/
theorem mulHeight_invTuple_le (h1 : ∀ i, (1 : Matrix ι ι K) i ∈ L.forms) (p : ℕ) :
    Height.mulHeight (L.invTuple p) ≤
      (p.factorial : ℝ) ^ finrank ℚ K * L.mulFormHeight ^ (2 * p * #L.matSet) := by
  have hy : (fun e : L.detSet ↦ (e : K)) ≠ 0 := fun h ↦ by
    simpa using congrFun h ⟨1, L.one_mem_detSet h1⟩
  have hz : ![L.detProd⁻¹ ^ p, 1] ≠ 0 := fun h ↦ by simpa using congrFun h 1
  have hC : (1 : ℝ) ≤ p.factorial := by exact_mod_cast p.factorial_pos
  have key := Height.mulHeight_le_pow_mul_mul_pow (x := L.invTuple p)
    (D := p * #L.matSet) hC hz hy
    (fun w _ ↦ iSup_invTuple_le h1 p w hC fun B hB s t ↦ apply_inv_compound_le h1 hB w p s t)
    fun w hw ↦ by
      simpa using iSup_invTuple_le h1 p w le_rfl fun B hB s t ↦ by
        simpa using apply_inv_compound_le_of_isNonarchimedean h1 hB
          (Height.AdmissibleAbsValues.isNonarchimedean w hw) p s t
  have hY : Height.mulHeight (fun e : L.detSet ↦ (e : K)) = L.mulFormHeight := by
    rw [NumberField.mulHeight_eq hy]
    rfl
  have hZ : Height.mulHeight ![L.detProd⁻¹ ^ p, 1] ≤ L.mulFormHeight ^ (p * #L.matSet) := by
    rw [← Height.mulHeight₁_eq_mulHeight, Height.mulHeight₁_pow, Height.mulHeight₁_inv,
      pow_mul', detProd]
    gcongr
    refine (Height.mulHeight₁_prod_le _ _).trans ?_
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ ↦ (zero_le_one.trans (Height.one_le_mulHeight₁ _)))
      fun B hB ↦ L.mulHeight₁_le_mulFormHeight h1
        (det_mem_detSet_of_mem_matSet hB)
  rw [NumberField.totalWeight_eq_finrank, hY] at key
  refine key.trans ?_
  have hH1 := L.one_le_mulFormHeight
  rw [show 2 * p * #L.matSet = p * #L.matSet + p * #L.matSet by ring, pow_add]
  gcongr

end FormSystem

end NumberField

end
end IntervalSource18

-- Upstream file QuantitativeSubspace/FormMonomialCount.lean
section IntervalSource19
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.





/-!
# Counting the monomials of a multihomogeneous polynomial

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, (13.4), (13.5) and Lemmas 13.2, 13.3.

For a tuple `r = (r_1, …, r_m)` of positive integers, `U(r)` is the set of exponent tuples
`j = (j_{hl})` with `Σ_l j_{hl} = r_h` for each block `h`, that is, of the monomials of a
polynomial in `m` blocks of `N` variables that is homogeneous of degree `r_h` in the `h`-th block.
Its size is `V = ∏_h C(r_h + N - 1, N - 1) ≤ N^{Σ r_h} ≤ (eN)^{Σ r_h}` (EF13 (13.4), (13.5)).

EF13 Lemma 13.3 says that for reals `|c_{hl}| ≤ γ` (EF13's `c_{hl}` carry a hat), at most
`e^{-mε²/2} V` of the `j ∈ U(r)` satisfy `Σ_h r_h⁻¹ Σ_l j_{hl} c_{hl} ≥ N⁻¹ Σ_{h,l} c_{hl} + mγε`.
EF13 deduce it from Hoeffding's inequality (EF13 Lemma 13.2) for the uniform distribution on
`U(r)`, under which the blocks are independent. We run the underlying Chernoff argument
directly on the finite sums: the uniform average of `exp (t S)` for `S = Σ_h Y_h`, with `Y_h`
depending on the `h`-th block only, factors into a product of averages over the blocks. Each
factor is bounded by Hoeffding's lemma, which Mathlib proves for probability measures
(`hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`) and `Finset.sum_exp_mul_le_of_sum_eq_zero`
restates for finite averages.

## Main definitions

* `Finset.blockCompositions r`: EF13's `U(r)`, as a finset of `ι → κ → ℕ`.

## Main results

* `Finset.sum_exp_mul_le_of_sum_eq_zero`: Hoeffding's lemma for a finite average.
* `Finset.card_piAntidiag_univ`, `Finset.card_blockCompositions`: EF13 (13.4).
* `Finset.card_blockCompositions_le`, `Finset.card_blockCompositions_le_exp`: EF13 (13.5).
* `Finset.card_filter_blockCompositions_le`: EF13 Lemma 13.3.
-/



open Real

namespace Finset

/-- **Hoeffding's lemma** for a finite average: if `f` takes values in `[a, b]` on `s` and sums
to zero over `s`, then the sum of `exp (t f)` over `s` is at most `#s · exp ((b - a)² t² / 8)`. -/
theorem sum_exp_mul_le_of_sum_eq_zero {α : Type*} {s : Finset α} {f : α → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ s, f x ∈ Set.Icc a b) (h0 : ∑ x ∈ s, f x = 0) (t : ℝ) :
    ∑ x ∈ s, exp (t * f x) ≤ #s * exp ((b - a) ^ 2 * t ^ 2 / 8) := by
  open MeasureTheory ProbabilityTheory in
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let _ : MeasurableSpace s := ⊤
  have : Nonempty s := hs.to_subtype
  have : MeasurableSingletonClass s := ⟨fun _ ↦ trivial⟩
  let μ : Measure s := uniformOn Set.univ
  have hμ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hint (g : s → ℝ) : μ[g] = (∑ x : s, g x) / #s := by
    rw [integral_fintype .of_finite]
    simp [μ, uniformOn_univ, Measure.real, div_eq_inv_mul, mul_sum]
  have key := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (X := fun x : s ↦ f x) (μ := μ)
    (a := a) (b := b) Measurable.of_discrete.aemeasurable
    (ae_of_all _ fun x ↦ hf x x.2) (by rw [hint, ← h0, sum_coe_sort s f]; simp [h0])).mgf_le t
  rw [mgf, hint, sum_coe_sort s fun x ↦ exp (t * f x)] at key
  have hpos : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  rw [div_le_iff₀ hpos, mul_comm] at key
  convert key using 3
  simp only [NNReal.coe_pow, NNReal.coe_div, div_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs,
    NNReal.coe_ofNat]
  ring

section Compositions

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The number of compositions of `r` into `N` parts indexed by `κ` is the number of multisets of
size `r` from `N` elements, `C(r + N - 1, N - 1)`. -/
theorem card_piAntidiag_univ (r : ℕ) :
    #(piAntidiag (univ : Finset κ) r) = (Fintype.card κ).multichoose r := by
  rw [← card_univ, ← card_finsuppAntidiag_nat_eq_multichoose]
  refine card_nbij' (Finsupp.equivFunOnFinite.symm) (⇑) (fun f hf ↦ ?_) (fun f hf ↦ ?_)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  · simpa using hf
  · simpa using hf

/-- The number of multisets of size `k` from `n` elements is at most `n ^ k`. -/
theorem _root_.Nat.multichoose_le_pow (n k : ℕ) : n.multichoose k ≤ n ^ k := by
  rw [← Fintype.card_fin n, ← Sym.card_sym_eq_multichoose, ← card_vector]
  refine Fintype.card_le_of_surjective Sym.ofVector fun s ↦ ?_
  obtain ⟨⟨l⟩, hl⟩ := s
  exact ⟨⟨l, hl⟩, rfl⟩

/-- The sum of the `l`-th parts over all compositions of `r` does not depend on `l`, so it is
`r / N` times the number of compositions. -/
theorem card_mul_sum_piAntidiag_univ (r : ℕ) (l : κ) :
    Fintype.card κ * ∑ x ∈ piAntidiag (univ : Finset κ) r, (x l : ℝ) =
      r * #(piAntidiag (univ : Finset κ) r) := by
  have hsymm (l' : κ) : ∑ x ∈ piAntidiag (univ : Finset κ) r, (x l' : ℝ) =
      ∑ x ∈ piAntidiag (univ : Finset κ) r, (x l : ℝ) := by
    let σ := Equiv.swap l l'
    refine sum_nbij' (· ∘ σ) (· ∘ σ) (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x _ ↦ ?_)
      (fun x _ ↦ ?_) (fun x _ ↦ ?_)
    · simpa [Function.comp_def, Equiv.sum_comp σ x] using hx
    · simpa [Function.comp_def, Equiv.sum_comp σ x] using hx
    · ext; simp [σ]
    · ext; simp [σ]
    · simp [σ]
  calc Fintype.card κ * ∑ x ∈ piAntidiag (univ : Finset κ) r, (x l : ℝ)
      = ∑ l' : κ, ∑ x ∈ piAntidiag (univ : Finset κ) r, (x l' : ℝ) := by
        simp [hsymm]
    _ = ∑ x ∈ piAntidiag (univ : Finset κ) r, (r : ℝ) := by
        rw [sum_comm]
        refine sum_congr rfl fun x hx ↦ ?_
        rw [mem_piAntidiag] at hx
        exact_mod_cast hx.1
    _ = r * #(piAntidiag (univ : Finset κ) r) := by simp [mul_comm]

variable [Fintype ι] [DecidableEq ι]

/-- EF13's `U(r)`: the tuples `j = (j_{hl})` of nonnegative integers with `Σ_l j_{hl} = r_h` for
every block `h`, that is, the exponents of the monomials of multidegree `r` in `#ι` blocks of
`#κ` variables. -/
def blockCompositions (r : ι → ℕ) : Finset (ι → κ → ℕ) :=
  Fintype.piFinset fun h ↦ piAntidiag univ (r h)

theorem mem_blockCompositions {r : ι → ℕ} {j : ι → κ → ℕ} :
    j ∈ blockCompositions r ↔ ∀ h, ∑ l, j h l = r h := by
  simp [blockCompositions]

/-- EF13 (13.4): `#U(r) = ∏_h C(r_h + N - 1, N - 1)`. -/
theorem card_blockCompositions (r : ι → ℕ) :
    #(blockCompositions (κ := κ) r) = ∏ h, (Fintype.card κ).multichoose (r h) := by
  simp [blockCompositions, card_piAntidiag_univ]

/-- `#U(r) ≤ N ^ {Σ r_h}`. -/
theorem card_blockCompositions_le (r : ι → ℕ) :
    #(blockCompositions (κ := κ) r) ≤ Fintype.card κ ^ ∑ h, r h := by
  rw [card_blockCompositions, ← prod_pow_eq_pow_sum]
  exact prod_le_prod fun h _ ↦ Nat.multichoose_le_pow _ _

/-- EF13 (13.5): `#U(r) ≤ (eN) ^ {Σ r_h}`. -/
theorem card_blockCompositions_le_exp (r : ι → ℕ) :
    (#(blockCompositions (κ := κ) r) : ℝ) ≤ (exp 1 * Fintype.card κ) ^ ∑ h, r h := by
  calc (#(blockCompositions (κ := κ) r) : ℝ) ≤ (Fintype.card κ : ℝ) ^ ∑ h, r h := by
        exact_mod_cast card_blockCompositions_le r
    _ ≤ (exp 1 * Fintype.card κ) ^ ∑ h, r h := by
        gcongr
        exact le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_exp zero_le_one)

/-- **EF13 Lemma 13.3.** If `|c_{hl}| ≤ γ`, then at most `e^{-mε²/2} #U(r)` of the `j ∈ U(r)`
satisfy `Σ_h r_h⁻¹ Σ_l j_{hl} c_{hl} ≥ N⁻¹ Σ_{h,l} c_{hl} + mγε`, where `m = #ι`, `N = #κ`. -/
theorem card_filter_blockCompositions_le [Nonempty κ] {r : ι → ℕ} (hr : ∀ h, r h ≠ 0)
    {c : ι → κ → ℝ} {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 ≤ ε) (hc : ∀ h l, |c h l| ≤ γ) :
    (#{j ∈ blockCompositions r | (∑ h, ∑ l, c h l) / Fintype.card κ +
        Fintype.card ι * γ * ε ≤ ∑ h, (∑ l, (j h l : ℝ) * c h l) / r h} : ℝ) ≤
      exp (-(Fintype.card ι * ε ^ 2 / 2)) * #(blockCompositions (κ := κ) r) := by
  set N : ℝ := (Fintype.card κ : ℝ)
  set m : ℝ := (Fintype.card ι : ℝ)
  have hN : 0 < N := by simp [N, Fintype.card_pos]
  -- The centred block averages `Y_h = X_h - μ_h`.
  set Y : ι → (κ → ℕ) → ℝ := fun h x ↦ (∑ l, (x l : ℝ) * c h l) / r h - (∑ l, c h l) / N
  have hY0 (h : ι) : ∑ x ∈ piAntidiag univ (r h), Y h x = 0 := by
    have hr' : (r h : ℝ) ≠ 0 := by exact_mod_cast hr h
    have hS (l : κ) : ∑ x ∈ piAntidiag univ (r h), (x l : ℝ) =
        r h * #(piAntidiag (univ : Finset κ) (r h)) / N := by
      rw [eq_div_iff hN.ne', mul_comm]
      exact card_mul_sum_piAntidiag_univ (r h) l
    have hsum : ∑ x ∈ piAntidiag univ (r h), ∑ l, (x l : ℝ) * c h l =
        ∑ l, c h l * (r h * #(piAntidiag (univ : Finset κ) (r h)) / N) := by
      rw [sum_comm]
      exact sum_congr rfl fun l _ ↦ by rw [← sum_mul, hS, mul_comm]
    simp only [Y, sum_sub_distrib, ← sum_div, hsum, sum_const, nsmul_eq_mul, ← sum_mul]
    field_simp
    ring
  have hYmem (h : ι) (x) (hx : x ∈ piAntidiag univ (r h)) :
      Y h x ∈ Set.Icc (-γ - (∑ l, c h l) / N) (γ - (∑ l, c h l) / N) := by
    have hr' : (0 : ℝ) < r h := by exact_mod_cast Nat.pos_of_ne_zero (hr h)
    have hsum : ∑ l, (x l : ℝ) = r h := by
      rw [mem_piAntidiag] at hx; exact_mod_cast hx.1
    have habs : |∑ l, (x l : ℝ) * c h l| ≤ r h * γ := by
      calc |∑ l, (x l : ℝ) * c h l| ≤ ∑ l, (x l : ℝ) * γ := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ ↦ ?_)
            rw [abs_mul, Nat.abs_cast]
            exact mul_le_mul_of_nonneg_left (hc h l) (Nat.cast_nonneg _)
        _ = r h * γ := by rw [← sum_mul, hsum]
    have := abs_le.1 habs
    constructor
    · simp only [Y]; gcongr
      rw [le_div_iff₀ hr']; linarith
    · simp only [Y]; gcongr
      rw [div_le_iff₀ hr']; linarith
  -- Hoeffding's lemma for each block, with `t = ε / γ`.
  set t := ε / γ
  have hblock (h : ι) : ∑ x ∈ piAntidiag univ (r h), exp (t * Y h x) ≤
      #(piAntidiag (univ : Finset κ) (r h)) * exp (γ ^ 2 * t ^ 2 / 2) := by
    refine (sum_exp_mul_le_of_sum_eq_zero (hYmem h) (hY0 h) t).trans_eq ?_
    congr 2
    ring
  -- The Chernoff bound.
  have hcond (j : ι → κ → ℕ) : ((∑ h, ∑ l, c h l) / N + m * γ * ε ≤
      ∑ h, (∑ l, (j h l : ℝ) * c h l) / r h) ↔ m * γ * ε ≤ ∑ h, Y h (j h) := by
    simp only [Y, sum_sub_distrib, ← sum_div]
    constructor <;> intro h <;> linarith
  have ht : 0 ≤ t := div_nonneg hε hγ.le
  calc (#{j ∈ blockCompositions r | (∑ h, ∑ l, c h l) / N + m * γ * ε ≤
        ∑ h, (∑ l, (j h l : ℝ) * c h l) / r h} : ℝ)
      ≤ ∑ j ∈ blockCompositions r, exp (t * (∑ h, Y h (j h) - m * γ * ε)) := by
        rw [card_filter, Nat.cast_sum]
        refine sum_le_sum fun j _ ↦ ?_
        split_ifs with hj
        · rw [hcond] at hj
          simpa using one_le_exp (mul_nonneg ht (sub_nonneg.2 hj))
        · simpa using (exp_pos _).le
    _ = exp (-(t * (m * γ * ε))) * ∏ h, ∑ x ∈ piAntidiag univ (r h), exp (t * Y h x) := by
        rw [blockCompositions, prod_univ_sum, mul_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [← exp_sum, ← exp_add, mul_sub, mul_sum]
        ring_nf
    _ ≤ exp (-(t * (m * γ * ε))) *
          ∏ h, (#(piAntidiag (univ : Finset κ) (r h)) * exp (γ ^ 2 * t ^ 2 / 2)) := by
        gcongr with h
        exact hblock h
    _ = exp (-(m * ε ^ 2 / 2)) * #(blockCompositions (κ := κ) r) := by
        rw [prod_mul_distrib, prod_const, ← exp_nat_mul, card_blockCompositions, ← mul_assoc,
          mul_comm _ (exp _), ← mul_assoc, ← exp_add]
        simp only [card_piAntidiag_univ, Nat.cast_prod, card_univ]
        congr 2
        simp only [t, m]
        field_simp
        ring

end Compositions

end Finset

end
end IntervalSource19

-- Upstream file QuantitativeSubspace/FormAuxiliaryPolynomial.lean
section IntervalSource20
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.


/-!
# The auxiliary polynomial (EF13 Lemmas 13.4, 13.5, Prop. 13.6)

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, §13.

EF13 build the auxiliary polynomial `P` in `m` blocks of `N = C(n, n-k)` variables, homogeneous
of degree `r_h` in block `h`, whose Hasse derivatives of small order vanish to high order along
the forms `L̂^{(v)}` of the exterior power (§11) at every place. The polynomial machinery is
Schmidt's, already in `DiophantineApproximation` (Layer 5.2): `MvPolynomial.blockSubst`,
`MvPolynomial.multiMons`, the chain rule `MvPolynomial.coeff_blockSubst_hasseDeriv_eq_zero`, and
the multihomogeneous Siegel lemma. This file supplies EF13's counting and choice of places.

* **Lemma 13.4.** EF13's `d^{(v)}_{I,J}(a_P)`, the coefficient of `∏ L̂_l^{(v)}(X_h)^{J_{hl}}` in
  `P_I = ∂_I P`, is `(blockSubst (L̂^{(v)})⁻¹ (∂_I P)).coeff J`; (13.10) is
  `MvPolynomial.blockSubst_blockSubst`. The bounds (13.11) are
  `FormSystem.iSup_coeff_blockSubst_hasseDeriv_le` (archimedean type) and
  `iSup_coeff_blockSubst_hasseDeriv_le_of_isNonarchimedean`, against the reference tuple
  `FormSystem.invTuple` of the joint Lemma 11.5 (`QuantitativeSubspace.FormInverseHeight`).
* **Lemma 13.3 on the monomials.** `MvPolynomial.blockAvg r ν f` is EF13's
  `Σ_h r_h⁻¹ Σ_l ν_{hl} f_{hl}`, and `MvPolynomial.card_filter_multiMons_le` is Lemma 13.3 on
  `multiMons r` (`multiMons_eq_map`: these are `U(r)`).
* **Siegel's lemma for families of conditions**:
  `MvPolynomial.exists_ne_zero_coeff_blockSubst_eq_zero_of_card`.
* **Lemma 13.5**: `FormSystem.exists_auxiliaryPolynomial`.
* **Prop. 13.6**: `FormSystem.exists_representatives` (the set `S₀` of (13.30)–(13.32)),
  `FormSystem.exists_auxiliaryPolynomial_hasseDeriv` ((i)–(iii)) and
  `FormSystem.prod_iSup_coeff_blockSubst_hasseDeriv_le` ((iv), (13.29)).

## Implementation notes

⚠ **Heights.** `P.logHeight` is the logarithmic height of the coefficient vector relative to `K`
with sup norms at every place (`Height.mulHeight`), where EF13 use `H₂` (ℓ² norms) and absolute
heights. The constants are therefore different. The bound (13.18) reads
`h(P) ≤ ½ log |D_K| + ([K:ℚ](N/2 + log N + log p!) + 2ps log H_L) Σ_h r_h` here, with
`p = n - k` and `s = #matSet ≤ R^n`; EF13 have `log H₂(P) ≤ log C_K + (3n log 2 + R^n log H_L) Σ r`.
The factor `2` in the exponent of `H_L` comes from the joint Lemma 11.5.

⚠ **(13.22) is replaced by an explicit count.** EF13 derive (13.13) from (13.22)
`m ≥ 2nε⁻² log(4R/ε)` through `s₀ ≤ (3R/ε)^n`, and two steps there do not go through as written.
The points `c_{iv}/γ_v` lie in `[-(n-1), 1]^n`, not `[-1, 1]^n`, since `Σ_i c_{iv} = 0`. And
`2((3R/ε)^n + 1) ≤ (4R/ε)^n` fails for `n = 2`. Here
`FormSystem.exists_representatives` cuts `[-(n-1), 1]^n` into cells of side `ε` and gets
`s₀ ≤ #matSet (n/ε + 2)^n`. Prop. 13.6 assumes `2 (#matSet (n/ε + 2)^n + 1) ≤ e^{mε²/2}`.

⚠ **The exponents at `v₀` are an input.** EF13's `ĉ_{l,v₀}(Q_h)` come from Davenport's lemma and
satisfy (11.21) and (11.22) only through Lemmas 9.3, 9.4 and Theorem 8.1's constant `C₂`, which
are Q4.1. Lemma 13.5 and Prop. 13.6 take reals `e_{hs}` with `|e_{hs}| ≤ n` and
`Σ_s e_{hs} ≤ -δ/n` instead.

⚠ **Prop. 13.6 (i) holds at every place**, `v₀` included: at a place with `c_v = 0` there is no
`J` with (13.24). At the other places the conditions are imposed at a representative `v₁ ∈ S₀`
with the same matrix and nearby `c_{v₁}/γ_{v₁}`, and propagated to the derivatives by the chain
rule.
-/



open Finset Module Matrix Real

namespace MvPolynomial

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-! ### Block averages and the monomial count on `multiMons` -/

/-- EF13's weighted block average `Σ_h r_h⁻¹ Σ_l ν_{hl} f_{hl}` of a monomial `ν` against reals
`f`, as in (13.7), (13.14), (13.16). -/
noncomputable def blockAvg (r : κ → ℕ) (ν : κ × ι →₀ ℕ) (f : κ → ι → ℝ) : ℝ :=
  ∑ h, (∑ l, (ν (h, l) : ℝ) * f h l) / r h

omit [DecidableEq κ] [DecidableEq ι] in
theorem blockAvg_add_left (r : κ → ℕ) (ν μ : κ × ι →₀ ℕ) (f : κ → ι → ℝ) :
    blockAvg r (ν + μ) f = blockAvg r ν f + blockAvg r μ f := by
  simp only [blockAvg, Finsupp.add_apply, Nat.cast_add, add_mul, sum_add_distrib, add_div]

omit [DecidableEq κ] [DecidableEq ι] in
theorem blockAvg_add_right (r : κ → ℕ) (ν : κ × ι →₀ ℕ) (f g : κ → ι → ℝ) :
    blockAvg r ν (f + g) = blockAvg r ν f + blockAvg r ν g := by
  simp only [blockAvg, Pi.add_apply, mul_add, sum_add_distrib, add_div]

omit [DecidableEq κ] [DecidableEq ι] in
theorem blockAvg_smul (r : κ → ℕ) (ν : κ × ι →₀ ℕ) (a : ℝ) (f : κ → ι → ℝ) :
    blockAvg r ν (a • f) = a * blockAvg r ν f := by
  simp only [blockAvg, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun h _ ↦ by
    rw [sum_div, sum_div, mul_sum]
    exact sum_congr rfl fun l _ ↦ by ring

omit [DecidableEq κ] [DecidableEq ι] in
theorem blockAvg_mono (r : κ → ℕ) (ν : κ × ι →₀ ℕ) {f g : κ → ι → ℝ} (h : ∀ h l, f h l ≤ g h l) :
    blockAvg r ν f ≤ blockAvg r ν g :=
  sum_le_sum fun h' _ ↦ div_le_div_of_nonneg_right
    (sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (h h' l) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

omit [DecidableEq κ] [DecidableEq ι] in
/-- A block average against a bounded `f` is bounded by the block average of the constant. -/
theorem abs_blockAvg_le (r : κ → ℕ) (ν : κ × ι →₀ ℕ) {f : κ → ι → ℝ} {C : ℝ}
    (h : ∀ h l, |f h l| ≤ C) :
    |blockAvg r ν f| ≤ C * blockAvg r ν 1 := by
  rw [abs_le]
  constructor
  · have := blockAvg_mono r ν (f := (-C) • (1 : κ → ι → ℝ)) (g := f) fun h' l ↦ by
      simpa using neg_le_of_abs_le (h h' l)
    rwa [blockAvg_smul, neg_mul] at this
  · have := blockAvg_mono r ν (f := f) (g := C • (1 : κ → ι → ℝ)) fun h' l ↦ by
      simpa using le_of_abs_le (h h' l)
    rwa [blockAvg_smul] at this

/-- The block average of `1` over a monomial of multidegree `r` is the number of blocks. -/
theorem blockAvg_one_of_mem {r : κ → ℕ} (hr : ∀ h, r h ≠ 0) {ν : κ × ι →₀ ℕ}
    (hν : ν ∈ multiMons (ι := ι) r) : blockAvg r ν 1 = Fintype.card κ := by
  simp only [blockAvg, Pi.one_apply, mul_one]
  rw [← card_univ, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine sum_congr rfl fun h _ ↦ ?_
  rw [← Nat.cast_sum, mem_multiMons.mp hν h, div_self (Nat.cast_ne_zero.mpr (hr h))]

omit [DecidableEq κ] [DecidableEq ι] in
/-- The block average of `1` depends only on the degrees in the blocks. -/
theorem blockAvg_one_eq {r : κ → ℕ} {ν μ : κ × ι →₀ ℕ}
    (h : ∀ h, ∑ l, ν (h, l) = ∑ l, μ (h, l)) : blockAvg r ν 1 = blockAvg r μ 1 := by
  simp only [blockAvg, Pi.one_apply, mul_one, ← Nat.cast_sum, h]

/-- The monomial of a block tuple `j : κ → ι → ℕ`. -/
noncomputable def blockExp : (κ → ι → ℕ) ≃ (κ × ι →₀ ℕ) :=
  (Equiv.curry κ ι ℕ).symm.trans Finsupp.equivFunOnFinite.symm

omit [DecidableEq κ] [DecidableEq ι] in
@[simp]
theorem blockExp_apply (j : κ → ι → ℕ) (x : κ × ι) : blockExp j x = j x.1 x.2 := rfl

omit [DecidableEq κ] [DecidableEq ι] in
@[simp]
theorem blockExp_symm_apply (ν : κ × ι →₀ ℕ) (h : κ) (l : ι) : blockExp.symm ν h l = ν (h, l) :=
  rfl

/-- The monomials of multidegree `r` are EF13's `U(r)` (`Finset.blockCompositions`). -/
theorem multiMons_eq_map (r : κ → ℕ) :
    multiMons (ι := ι) r = (blockCompositions r).map blockExp.toEmbedding := by
  ext ν
  rw [mem_map_equiv, mem_blockCompositions, mem_multiMons]
  rfl

/-- **EF13 Lemma 13.3** on the monomials of multidegree `r`: if `|c_{hl}| ≤ γ`, at most
`e^{-mε²/2} #U(r)` of them have block average at least `N⁻¹ Σ_{h,l} c_{hl} + mγε`. -/
theorem card_filter_multiMons_le [Nonempty ι] {r : κ → ℕ} (hr : ∀ h, r h ≠ 0)
    {c : κ → ι → ℝ} {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 ≤ ε) (hc : ∀ h l, |c h l| ≤ γ) :
    (#{ν ∈ multiMons (ι := ι) r | (∑ h, ∑ l, c h l) / Fintype.card ι +
        Fintype.card κ * γ * ε ≤ blockAvg r ν c} : ℝ) ≤
      exp (-(Fintype.card κ * ε ^ 2 / 2)) * #(multiMons (ι := ι) r) := by
  rw [multiMons_eq_map, filter_map, card_map, card_map]
  exact card_filter_blockCompositions_le hr hγ hε hc

/-- A coefficient of a multihomogeneous polynomial of multidegree `r`, read in any coordinates,
vanishes outside the monomials of multidegree `r`. -/
theorem coeff_blockSubst_eq_zero_of_notMem {K : Type*} [Field K] {r : κ → ℕ}
    {P : MvPolynomial (κ × ι) K} (hP : IsMultiHomogeneous r P) (M : Matrix ι ι K)
    {ν : κ × ι →₀ ℕ} (hν : ν ∉ multiMons (ι := ι) r) : (blockSubst M P).coeff ν = 0 := by
  by_contra h
  exact hν (mem_multiMons.mpr ((hP.blockSubst M) h))

/-! ### Siegel's lemma for families of conditions -/

section Siegel

variable {K : Type*} [Field K] [NumberField K] {ρ : Type*} [Finite ρ]

/-- **Siegel's lemma for families of conditions** (the core of EF13 Lemma 13.5): for each `t` in a
finite set `T`, the coefficients of `P` read in the coordinates `Mat t` at the monomials in `Bad t`
are to vanish. If there are at most half as many conditions as monomials of multidegree `r`, and
a reference tuple `y` dominates every `Mat t` at every absolute value, there is such a nonzero
multihomogeneous `P` of logarithmic height `O(Σ_h r_h)`. -/
theorem exists_ne_zero_coeff_blockSubst_eq_zero_of_card [Nonempty ι] {r : κ → ℕ} {τ : Type*}
    (T : Finset τ) (Mat : τ → Matrix ι ι K) (Bad : τ → Finset (κ × ι →₀ ℕ)) {y : ρ → K}
    (hy : y ≠ 0)
    (hMy : ∀ t ∈ T, ∀ w : AbsoluteValue K ℝ,
      (⨆ p : ι × ι, w (Mat t p.1 p.2)) ⊔ 1 ≤ ⨆ s, w (y s))
    (hcard : 2 * ∑ t ∈ T, (#(Bad t) : ℝ) ≤ #(multiMons (ι := ι) r)) :
    ∃ P : MvPolynomial (κ × ι) K, P ≠ 0 ∧ IsMultiHomogeneous r P ∧
      (∀ t ∈ T, ∀ ν ∈ Bad t, (blockSubst (Mat t) P).coeff ν = 0) ∧
      P.logHeight ≤ 2⁻¹ * Real.log |(NumberField.discr K : ℝ)|
        + ((finrank ℚ K : ℝ) / 2 * Fintype.card ι
            + Height.totalWeight K * Real.log (Fintype.card ι)
            + Real.log (Height.mulHeight y)) * ∑ h, (r h : ℝ) := by
  classical
  obtain ⟨P, hP0, hPh, hPc, hPh'⟩ := exists_ne_zero_isMultiHomogeneous_coeff_blockSubst_eq_zero
    (Row := Σ t : T, Bad t) (fun q ↦ Mat q.1) (fun q ↦ q.2) hy (fun q w ↦ hMy q.1 q.1.2 w)
    (by
      rw [Fintype.card_sigma]
      simpa [Fintype.card_coe, ← sum_coe_sort T (fun t ↦ (#(Bad t) : ℝ))] using hcard)
  exact ⟨P, hP0, hPh, fun t ht ν hν ↦ hPc ⟨⟨t, ht⟩, ⟨ν, hν⟩⟩, hPh'⟩

end Siegel

/-! ### Local factors over the support -/

section Support

variable {K : Type*} [Field K] {σ : Type*}

omit [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
/-- The local factor of a polynomial is the supremum over its support. -/
theorem iSup_coeff_eq_iSup_support (Q : MvPolynomial σ K) (w : AbsoluteValue K ℝ) :
    (⨆ J, w (Q.coeff J)) = ⨆ J : Q.support, w (Q.coeff J) := by
  refine le_antisymm (Real.iSup_le (fun J ↦ ?_) (Real.iSup_nonneg fun _ ↦ apply_nonneg _ _))
    (Real.iSup_le (fun J ↦ le_iSup_coeff Q w J) (iSup_coeff_nonneg Q w))
  by_cases hJ : J ∈ Q.support
  · exact le_ciSup (f := fun J : Q.support ↦ w (Q.coeff J)) (Finite.bddAbove_range _) ⟨J, hJ⟩
  · rw [notMem_support_iff.mp hJ, map_zero]
    exact Real.iSup_nonneg fun _ ↦ apply_nonneg _ _

omit [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
theorem coeff_support_ne_zero {Q : MvPolynomial σ K} (hQ : Q ≠ 0) :
    (fun J : Q.support ↦ Q.coeff J) ≠ 0 := by
  obtain ⟨J, hJ⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hQ)
  exact fun h ↦ mem_support_iff.mp hJ (congrFun h ⟨J, hJ⟩)

omit [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
/-- The local factors of a nonzero polynomial are `1` at all but finitely many finite places. -/
theorem hasFiniteMulSupport_iSup_coeff [NumberField K] {Q : MvPolynomial σ K} (hQ : Q ≠ 0) :
    (fun v : NumberField.FinitePlace K ↦ ⨆ J, v (Q.coeff J)).HasFiniteMulSupport := by
  rw [show (fun v : NumberField.FinitePlace K ↦ ⨆ J, v (Q.coeff J)) =
      fun v ↦ ⨆ J : Q.support, v (Q.coeff J) from
    _root_.funext fun v : NumberField.FinitePlace K ↦ iSup_coeff_eq_iSup_support Q v.1]
  exact Height.hasFiniteMulSupport_iSup (coeff_support_ne_zero hQ)

omit [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
/-- The height of a nonzero polynomial as a product of local factors. -/
theorem mulHeight_eq_prod [NumberField K] {Q : MvPolynomial σ K} (hQ : Q ≠ 0) :
    Q.mulHeight = (∏ v : NumberField.InfinitePlace K, (⨆ J, v (Q.coeff J)) ^ v.mult) *
      ∏ᶠ v : NumberField.FinitePlace K, ⨆ J, v (Q.coeff J) := by
  rw [show (fun v : NumberField.FinitePlace K ↦ ⨆ J, v (Q.coeff J)) =
      fun v ↦ ⨆ J : Q.support, v (Q.coeff J) from
    _root_.funext fun v : NumberField.FinitePlace K ↦ iSup_coeff_eq_iSup_support Q v.1]
  rw [Finset.prod_congr rfl fun v _ ↦ by
    rw [show (⨆ J, v (Q.coeff J)) = ⨆ J : Q.support, v (Q.coeff J) from
      iSup_coeff_eq_iSup_support Q v.1]]
  rw [MvPolynomial.mulHeight, Finsupp.mulHeight_eq_mulHeight_subtype Q.coeff (s := Q.support)
    fun J hJ ↦ mem_support_iff.mpr (Finsupp.mem_support_iff.mp hJ),
    NumberField.mulHeight_eq (coeff_support_ne_zero hQ)]

omit [DecidableEq κ] [DecidableEq ι] in
/-- A Hasse derivative has no more monomials than the polynomial. -/
theorem card_support_hasseDeriv_le (I : σ →₀ ℕ) (P : MvPolynomial σ K) :
    #(hasseDeriv I P).support ≤ #P.support := by
  refine card_le_card_of_injOn (· + I) (fun ν hν ↦ ?_) fun a _ b _ h ↦ add_right_cancel h
  rw [mem_coe, mem_support_iff] at hν ⊢
  intro hc
  rw [hasseDeriv_coeff, hc, mul_zero] at hν
  exact hν rfl

end Support

end MvPolynomial

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]

open MvPolynomial

/-! ### The data at all places -/

namespace FormSystem

variable (L : FormSystem K ι)

/-- The matrix `L^{(v)}` at a place `v` of `K`, infinite or finite. -/
def mat : InfinitePlace K ⊕ FinitePlace K → Matrix ι ι K := Sum.elim L.arch L.fin

theorem mat_mem_matSet (v : InfinitePlace K ⊕ FinitePlace K) : L.mat v ∈ L.matSet := by
  rcases v with v | v
  exacts [L.arch_mem_matSet v, L.fin_mem_matSet v]

end FormSystem

namespace FormExponent

variable (c : FormExponent K ι)

/-- The exponents `c_v` at a place `v` of `K`, infinite or finite. -/
def vec : InfinitePlace K ⊕ FinitePlace K → ι → ℝ := Sum.elim c.arch c.fin

omit [Fintype ι] [LinearOrder ι] in
theorem exteriorPower_vec (p : ℕ) (v : InfinitePlace K ⊕ FinitePlace K)
    (s : Set.powersetCard ι p) : (c.exteriorPower p).vec v s = ∑ i ∈ s.val, c.vec v i := by
  rcases v with v | v <;> rfl

variable {c}

omit [LinearOrder ι] in
/-- With `Σ_i c_{iv} = 0` (EF13 (8.3)), the largest exponent is nonnegative. -/
theorem iSup_vec_nonneg [Nonempty ι] {v : InfinitePlace K ⊕ FinitePlace K}
    (h0 : ∑ i, c.vec v i = 0) : 0 ≤ ⨆ i, c.vec v i := by
  by_contra h
  have : ∑ i, c.vec v i < 0 :=
    sum_neg (fun i _ ↦ (le_ciSup (Finite.bddAbove_range _) i).trans_lt (not_le.1 h))
      univ_nonempty
  linarith

omit [LinearOrder ι] in
/-- With `Σ_i c_{iv} = 0`, every exponent is at least `-(n-1) max_i c_{iv}`. -/
theorem neg_le_vec {v : InfinitePlace K ⊕ FinitePlace K} (h0 : ∑ i, c.vec v i = 0) (i : ι) :
    -((Fintype.card ι - 1 : ℕ) * ⨆ i, c.vec v i) ≤ c.vec v i := by
  classical
  have hsplit := add_sum_erase univ (c.vec v) (mem_univ i)
  have hle : ∑ j ∈ univ.erase i, c.vec v j ≤ #(univ.erase i) * ⨆ i, c.vec v i := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun j _ ↦ le_ciSup (Finite.bddAbove_range _) j
  rw [card_erase_of_mem (mem_univ i), card_univ] at hle
  linarith

omit [LinearOrder ι] in
/-- If the largest exponent is `≤ 0` while `Σ_i c_{iv} = 0`, all exponents vanish. -/
theorem vec_eq_zero_of_iSup_nonpos {v : InfinitePlace K ⊕ FinitePlace K}
    (h0 : ∑ i, c.vec v i = 0) (hγ : (⨆ i, c.vec v i) ≤ 0) (i : ι) : c.vec v i = 0 := by
  have hle : ∀ j, c.vec v j ≤ 0 := fun j ↦ (le_ciSup (Finite.bddAbove_range _) j).trans hγ
  exact le_antisymm (hle i) (by
    have := (sum_eq_zero_iff_of_nonpos fun j _ ↦ hle j).1 h0 i (mem_univ i)
    rw [this])

omit [LinearOrder ι] in
/-- **EF13 (11.18)** at one place: `Σ_s ĉ_{sv} = 0` when `Σ_i c_{iv} = 0`. -/
theorem sum_exteriorPower_vec_eq_zero {p : ℕ} (hp : 1 ≤ p) {v : InfinitePlace K ⊕ FinitePlace K}
    (h0 : ∑ i, c.vec v i = 0) : ∑ s, (c.exteriorPower p).vec v s = 0 := by
  rcases v with v | v
  · change ∑ s, (c.exteriorPower p).arch v s = 0
    rw [c.sum_exteriorPower_arch hp]
    simp [show ∑ i, c.arch v i = 0 from h0]
  · change ∑ s, (c.exteriorPower p).fin v s = 0
    rw [c.sum_exteriorPower_fin hp]
    simp [show ∑ i, c.fin v i = 0 from h0]

omit [LinearOrder ι] in
/-- **EF13 (11.19)** at one place, in the weaker form `|ĉ_{sv}| ≤ n max_i c_{iv}`. -/
theorem abs_exteriorPower_vec_le {p : ℕ} (hp : 1 ≤ p) (hpn : p < Fintype.card ι)
    {v : InfinitePlace K ⊕ FinitePlace K} (h0 : ∑ i, c.vec v i = 0) (s : Set.powersetCard ι p) :
    |(c.exteriorPower p).vec v s| ≤ Fintype.card ι * ⨆ i, c.vec v i := by
  have : Nonempty ι := ⟨(Set.powersetCard.nonempty_ne_univ hp hpn s).1.choose⟩
  have hγ := iSup_vec_nonneg h0
  have hle : |(c.exteriorPower p).vec v s| ≤ (Fintype.card ι - 1 : ℕ) * ⨆ i, c.vec v i := by
    rcases v with v | v
    · exact c.abs_exteriorPower_arch_le hp hpn h0 s
    · exact c.abs_exteriorPower_fin_le hp hpn h0 s
  refine hle.trans (mul_le_mul_of_nonneg_right ?_ hγ)
  exact_mod_cast Nat.sub_le _ _

omit [LinearOrder ι] in
/-- `|ĉ_{sv}| ≤ n γ` for any upper bound `γ` of the `c_{iv}`. -/
theorem abs_exteriorPower_vec_le_of_le {p : ℕ} (hp : 1 ≤ p) (hpn : p < Fintype.card ι)
    {v : InfinitePlace K ⊕ FinitePlace K} (h0 : ∑ i, c.vec v i = 0) {γ : ℝ}
    (hγ : ∀ i, c.vec v i ≤ γ) (s : Set.powersetCard ι p) :
    |(c.exteriorPower p).vec v s| ≤ Fintype.card ι * γ := by
  have : Nonempty ι := ⟨(Set.powersetCard.nonempty_ne_univ hp hpn s).1.choose⟩
  exact (abs_exteriorPower_vec_le hp hpn h0 s).trans
    (mul_le_mul_of_nonneg_left (ciSup_le hγ) (Nat.cast_nonneg _))

end FormExponent

/-! ### EF13 Lemma 13.5 -/

namespace FormSystem

variable {L : FormSystem K ι} {κ : Type*} [Fintype κ]

/-- **EF13 Lemma 13.5**, with exponents `c_h` that may depend on the block `h`. Let `L^{(v₀)}` be
the coordinates (8.8), `Σ_i c_{h,iv} = 0` (8.3), `1 ≤ p < n` (`p = n - k`), `N = C(n, p)`, and
`r_h ≥ 1`. Let `γ_v ≥ c_{h,iv}` for all `h, i`, `S₀` a finite set of places with `γ_v > 0`,
`m = #κ` and `2 (#S₀ + 1) ≤ e^{mε²/2}` (13.13). Let `e_{hs}` (EF13's `ĉ_{s,v₀}(Q_h)`) satisfy
`|e_{hs}| ≤ n` (11.22) and `Σ_s e_{hs} ≤ -δ/n` (11.21). Then there is a nonzero polynomial `P`,
multihomogeneous of multidegree `r` in `m` blocks of `N` variables, such that

* (i) for `v ∈ S₀`, the coefficients of `P` read in the coordinates `L̂^{(v)}` vanish at every
  monomial `ν` with `Σ_h r_h⁻¹ Σ_s ν_{hs} ĉ_{h,sv} ≥ mnε γ_v` (13.14), (13.15);
* (ii) the coefficients of `P` vanish at every `ν` with
  `Σ_h r_h⁻¹ Σ_s ν_{hs} e_{hs} ≥ -mδ/(nN) + mnε` (13.16), (13.17);
* (iii) `h(P) ≤ ½ log |D_K| + ([K:ℚ](N/2 + log N + log p!) + 2ps log H_L) Σ_h r_h`, relative to
  `K`, `s = #matSet` (13.18). -/
theorem exists_auxiliaryPolynomial {v₀ : FinitePlace K} (hL : L.fin v₀ = 1)
    {c : κ → FormExponent K ι} (hc0 : ∀ h v, ∑ i, (c h).vec v i = 0) {p : ℕ} (hp : 1 ≤ p)
    (hpn : p < Fintype.card ι) {r : κ → ℕ} (hr : ∀ h, r h ≠ 0)
    {γ : InfinitePlace K ⊕ FinitePlace K → ℝ} (hγ : ∀ h v i, (c h).vec v i ≤ γ v)
    (S₀ : Finset (InfinitePlace K ⊕ FinitePlace K)) (hS₀ : ∀ v ∈ S₀, 0 < γ v)
    {ε : ℝ} (hε : 0 ≤ ε) (hm : 2 * (#S₀ + 1 : ℝ) ≤ exp (Fintype.card κ * ε ^ 2 / 2))
    (e : κ → Set.powersetCard ι p → ℝ) {δ : ℝ} (he : ∀ h s, |e h s| ≤ Fintype.card ι)
    (hes : ∀ h, ∑ s, e h s ≤ -δ / Fintype.card ι) :
    ∃ P : MvPolynomial (κ × Set.powersetCard ι p) K, P ≠ 0 ∧ IsMultiHomogeneous r P ∧
      (∀ v ∈ S₀, ∀ ν, Fintype.card κ * Fintype.card ι * ε * γ v ≤
          blockAvg r ν (fun h s ↦ ((c h).exteriorPower p).vec v s) →
        (blockSubst ((L.mat v).compound p)⁻¹ P).coeff ν = 0) ∧
      (∀ ν, -(Fintype.card κ * δ / (Fintype.card ι * Fintype.card (Set.powersetCard ι p))) +
          Fintype.card κ * Fintype.card ι * ε ≤ blockAvg r ν e → P.coeff ν = 0) ∧
      P.logHeight ≤ 2⁻¹ * Real.log |(NumberField.discr K : ℝ)|
        + ((finrank ℚ K : ℝ) / 2 * Fintype.card (Set.powersetCard ι p)
            + finrank ℚ K * Real.log (Fintype.card (Set.powersetCard ι p))
            + finrank ℚ K * Real.log p.factorial
            + 2 * p * #L.matSet * Real.log L.mulFormHeight) * ∑ h, (r h : ℝ) := by
  classical
  have : Nonempty (Set.powersetCard ι p) := Set.powersetCard.nonempty_iff.2 hpn.le
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  set m : ℝ := (Fintype.card κ : ℝ) with hm_def
  set N : ℝ := (Fintype.card (Set.powersetCard ι p) : ℝ) with hN_def
  have hn : 0 < n := by rw [hn_def]; exact_mod_cast (Nat.zero_lt_of_lt hpn)
  have hN : 0 < N := by rw [hN_def]; exact_mod_cast Fintype.card_pos
  have h1 := L.one_mem_forms hL
  -- the conditions: `none` stands for `v₀`
  set T : Finset (Option (InfinitePlace K ⊕ FinitePlace K)) :=
    insert none (S₀.map Function.Embedding.some) with hT
  set Bmat : Option (InfinitePlace K ⊕ FinitePlace K) → Matrix ι ι K :=
    fun t ↦ t.elim (L.fin v₀) L.mat with hBmat
  set cv : Option (InfinitePlace K ⊕ FinitePlace K) → κ → Set.powersetCard ι p → ℝ :=
    fun t ↦ t.elim e fun v h s ↦ ((c h).exteriorPower p).vec v s with hcv
  set γv : Option (InfinitePlace K ⊕ FinitePlace K) → ℝ :=
    fun t ↦ t.elim n fun v ↦ n * γ v with hγv
  set Bad : Option (InfinitePlace K ⊕ FinitePlace K) → Finset (κ × Set.powersetCard ι p →₀ ℕ) :=
    fun t ↦ {ν ∈ multiMons r | (∑ h, ∑ s, cv t h s) / N + m * γv t * ε ≤ blockAvg r ν (cv t)}
    with hBad
  have hcount : ∀ t ∈ T, (#(Bad t) : ℝ) ≤
      exp (-(m * ε ^ 2 / 2)) * #(multiMons (ι := Set.powersetCard ι p) r) := by
    intro t ht
    rcases t with _ | v
    · exact card_filter_multiMons_le hr hn hε he
    · have hv : v ∈ S₀ := by simpa [hT] using ht
      exact card_filter_multiMons_le hr (mul_pos hn (hS₀ v hv)) hε fun h s ↦
        (c h).abs_exteriorPower_vec_le_of_le hp hpn (hc0 h v) (hγ h v) s
  have hTcard : (#T : ℝ) ≤ #S₀ + 1 := by
    have := card_insert_le none (S₀.map Function.Embedding.some)
    rw [card_map] at this
    exact_mod_cast this
  have hcard : 2 * ∑ t ∈ T, (#(Bad t) : ℝ) ≤ #(multiMons (ι := Set.powersetCard ι p) r) := by
    have hV : (0 : ℝ) ≤ #(multiMons (ι := Set.powersetCard ι p) r) := Nat.cast_nonneg _
    calc 2 * ∑ t ∈ T, (#(Bad t) : ℝ)
        ≤ 2 * ∑ _t ∈ T, exp (-(m * ε ^ 2 / 2)) * #(multiMons (ι := Set.powersetCard ι p) r) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hcount) zero_le_two
      _ = (2 * #T * exp (-(m * ε ^ 2 / 2))) * #(multiMons (ι := Set.powersetCard ι p) r) := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * #(multiMons (ι := Set.powersetCard ι p) r) := by
          refine mul_le_mul_of_nonneg_right ?_ hV
          rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
          exact (mul_le_mul_of_nonneg_left hTcard zero_le_two).trans hm
      _ = _ := one_mul _
  have hMy : ∀ t ∈ T, ∀ w : AbsoluteValue K ℝ,
      (⨆ q : Set.powersetCard ι p × Set.powersetCard ι p,
        w (((Bmat t).compound p)⁻¹ q.1 q.2)) ⊔ 1 ≤ ⨆ s, w (L.invTuple p s) := by
    intro t _ w
    refine le_iSup_invTuple ?_ w
    rcases t with _ | v
    exacts [L.fin_mem_matSet v₀, L.mat_mem_matSet v]
  obtain ⟨P, hP0, hPh, hPc, hPht⟩ := exists_ne_zero_coeff_blockSubst_eq_zero_of_card T
    (fun t ↦ ((Bmat t).compound p)⁻¹) Bad (L.invTuple_ne_zero p) hMy hcard
  refine ⟨P, hP0, hPh, fun v hv ν hν ↦ ?_, fun ν hν ↦ ?_, ?_⟩
  · -- (i)
    by_cases hmem : ν ∈ multiMons (ι := Set.powersetCard ι p) r
    · refine hPc (some v) (by simp [hT, hv]) ν (mem_filter.mpr ⟨hmem, ?_⟩)
      change (∑ h : κ, ∑ s, ((c h).exteriorPower p).vec v s) / N + m * (n * γ v) * ε ≤
        blockAvg r ν fun h s ↦ ((c h).exteriorPower p).vec v s
      rw [sum_eq_zero fun h _ ↦ (c h).sum_exteriorPower_vec_eq_zero hp (hc0 h v), zero_div,
        zero_add]
      linarith
    · exact coeff_blockSubst_eq_zero_of_notMem hPh _ hmem
  · -- (ii)
    have hP1 : blockSubst ((Bmat none).compound p)⁻¹ P = P := by
      simp [hBmat, hL, blockSubst_one]
    by_cases hmem : ν ∈ multiMons (ι := Set.powersetCard ι p) r
    · rw [← hP1]
      refine hPc none (mem_insert_self _ _) ν (mem_filter.mpr ⟨hmem, ?_⟩)
      change (∑ h, ∑ s, e h s) / N + m * n * ε ≤ blockAvg r ν e
      have hsum : ∑ h, ∑ s, e h s ≤ m * (-δ / n) := by
        calc ∑ h, ∑ s, e h s ≤ ∑ _h : κ, -δ / n := sum_le_sum fun h _ ↦ hes h
          _ = m * (-δ / n) := by rw [sum_const, card_univ, nsmul_eq_mul]
      have : (∑ h, ∑ s, e h s) / N ≤ -(m * δ / (n * N)) := by
        rw [div_le_iff₀ hN]
        calc ∑ h, ∑ s, e h s ≤ m * (-δ / n) := hsum
          _ = -(m * δ / (n * N)) * N := by field_simp
      linarith
    · by_contra h
      exact hmem (mem_multiMons.mpr (hPh h))
  · -- (iii)
    refine hPht.trans ?_
    have hy := L.mulHeight_invTuple_le h1 p
    have hH1 := L.one_le_mulFormHeight
    have hlog : Real.log (Height.mulHeight (L.invTuple p)) ≤
        finrank ℚ K * Real.log p.factorial + 2 * p * #L.matSet * Real.log L.mulFormHeight := by
      refine (Real.log_le_log (Height.mulHeight_pos _) hy).trans_eq ?_
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      ring
    rw [NumberField.totalWeight_eq_finrank]
    have hr0 : (0 : ℝ) ≤ ∑ h, (r h : ℝ) := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hlog hr0]

/-! ### EF13 Prop. 13.6 -/

omit [Fintype κ] in
/-- **The representatives of EF13 (13.30)–(13.32).** There is a finite set `S₀` of places with
`c_v ≠ 0`, of size at most `#matSet (n/ε + 2)^n`, such that every place `v` with `c_v ≠ 0` has a
representative `v₁ ∈ S₀` with the same matrix `L^{(v₁)} = L^{(v)}` and
`|c_{iv}/γ_v - c_{iv₁}/γ_{v₁}| < ε`, `γ_v = max_i c_{iv}`. -/
theorem exists_representatives {c : FormExponent K ι} (hc0 : ∀ v, ∑ i, c.vec v i = 0)
    (hn : 1 ≤ Fintype.card ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ S₀ : Finset (InfinitePlace K ⊕ FinitePlace K), (∀ v ∈ S₀, 0 < ⨆ i, c.vec v i) ∧
      (#S₀ : ℝ) ≤ #L.matSet * (Fintype.card ι / ε + 2) ^ Fintype.card ι ∧
      ∀ v, 0 < ⨆ i, c.vec v i → ∃ v₁ ∈ S₀, L.mat v₁ = L.mat v ∧
        ∀ i, |c.vec v i / (⨆ j, c.vec v j) - c.vec v₁ i / (⨆ j, c.vec v₁ j)| < ε := by
  classical
  set γ : InfinitePlace K ⊕ FinitePlace K → ℝ := fun v ↦ ⨆ j, c.vec v j with hγ
  have hS1fin : {v : InfinitePlace K ⊕ FinitePlace K | 0 < γ v}.Finite := by
    refine ((Set.finite_range Sum.inl).union (c.finite_setOf_fin_ne_zero.image Sum.inr)).subset ?_
    rintro (v | v) hv
    · exact Or.inl ⟨v, rfl⟩
    · refine Or.inr ⟨v, fun h ↦ ?_, rfl⟩
      change 0 < ⨆ j, c.fin v j at hv
      rw [h] at hv
      simp at hv
  set S₁ := hS1fin.toFinset
  set key : InfinitePlace K ⊕ FinitePlace K → Matrix ι ι K × (ι → ℤ) :=
    fun v ↦ (L.mat v, fun i ↦ ⌊c.vec v i / γ v / ε⌋) with hkey
  set rep := Function.invFunOn key (S₁ : Set (InfinitePlace K ⊕ FinitePlace K))
  refine ⟨(S₁.image key).image rep, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
    obtain ⟨v', hv', rfl⟩ := mem_image.mp hk
    have := Function.invFunOn_mem (f := key) (⟨v', by simpa using hv', rfl⟩ :
      ∃ a ∈ (S₁ : Set _), key a = key v')
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at this
    exact this
  · -- the count
    set n : ℝ := (Fintype.card ι : ℝ)
    set lo : ℤ := ⌊-((Fintype.card ι - 1 : ℕ) : ℝ) / ε⌋
    set hi : ℤ := ⌊1 / ε⌋
    have hn1 : ((Fintype.card ι - 1 : ℕ) : ℝ) = n - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    have hsub : S₁.image key ⊆ L.matSet ×ˢ Fintype.piFinset fun _ : ι ↦ Icc lo hi := by
      intro k hk
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hk
      have hγv : 0 < γ v := by simpa [S₁] using hv
      refine mem_product.mpr ⟨L.mat_mem_matSet v, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
      have hle : c.vec v i ≤ γ v := le_ciSup (Finite.bddAbove_range _) i
      have hge := FormExponent.neg_le_vec (hc0 v) i
      refine mem_Icc.mpr ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩
      · refine div_le_div_of_nonneg_right ?_ hε.le
        rw [le_div_iff₀ hγv]
        linarith
      · refine div_le_div_of_nonneg_right ?_ hε.le
        rw [div_le_one hγv]
        exact hle
    have hlohi : lo ≤ hi + 1 := by
      have : -((Fintype.card ι - 1 : ℕ) : ℝ) / ε ≤ 1 / ε :=
        div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι - 1)])
          hε.le
      have := Int.floor_mono this
      omega
    have hIcc : (#(Icc lo hi) : ℝ) ≤ n / ε + 2 := by
      have h := Int.card_Icc_of_le _ _ hlohi
      have h' : (#(Icc lo hi) : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by
        rw [← h]
        push_cast
        rfl
      rw [h']
      push_cast
      have h1 : (hi : ℝ) ≤ 1 / ε := Int.floor_le _
      have h2 : -((Fintype.card ι - 1 : ℕ) : ℝ) / ε - 1 < lo := Int.sub_one_lt_floor _
      rw [hn1] at h2
      have h3 : -(n - 1) / ε = -(n / ε) + 1 / ε := by field_simp; ring
      rw [h3] at h2
      linarith
    calc (#((S₁.image key).image rep) : ℝ) ≤ #(S₁.image key) := by
          exact_mod_cast card_image_le
      _ ≤ #(L.matSet ×ˢ Fintype.piFinset fun _ : ι ↦ Icc lo hi) := by
          exact_mod_cast card_le_card hsub
      _ = #L.matSet * #(Icc lo hi) ^ Fintype.card ι := by
          rw [card_product, Fintype.card_piFinset, prod_const, card_univ]
          push_cast
          rfl
      _ ≤ #L.matSet * (n / ε + 2) ^ Fintype.card ι := by
          gcongr
  · intro v hv
    have hvS : v ∈ (S₁ : Set (InfinitePlace K ⊕ FinitePlace K)) := by simpa [S₁] using hv
    have hex : ∃ a ∈ (S₁ : Set (InfinitePlace K ⊕ FinitePlace K)), key a = key v := ⟨v, hvS, rfl⟩
    have heq : key (rep (key v)) = key v := Function.invFunOn_eq hex
    have hmem : rep (key v) ∈ (S₁ : Set (InfinitePlace K ⊕ FinitePlace K)) :=
      Function.invFunOn_mem hex
    have hγ1 : 0 < γ (rep (key v)) := by simpa [S₁] using hmem
    refine ⟨rep (key v), mem_image.mpr ⟨key v, mem_image_of_mem _ (by simpa [S₁] using hv), rfl⟩,
      (congrArg Prod.fst heq), fun i ↦ ?_⟩
    have hfl := congrFun (congrArg Prod.snd heq) i
    have := Int.abs_sub_lt_one_of_floor_eq_floor hfl.symm
    rw [← sub_div, abs_div, abs_of_pos hε, div_lt_one hε] at this
    exact this

omit [Fintype κ] [LinearOrder ι] in
/-- Comparing the `ĉ` at a place and at its representative (EF13 (13.32)). -/
theorem abs_exteriorPower_div_sub_le {c : FormExponent K ι} {p : ℕ}
    {v v₁ : InfinitePlace K ⊕ FinitePlace K} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i, |c.vec v i / (⨆ j, c.vec v j) - c.vec v₁ i / (⨆ j, c.vec v₁ j)| < ε)
    (s : Set.powersetCard ι p) :
    |(c.exteriorPower p).vec v s / (⨆ j, c.vec v j) -
      (c.exteriorPower p).vec v₁ s / (⨆ j, c.vec v₁ j)| ≤ Fintype.card ι * ε := by
  rw [c.exteriorPower_vec, c.exteriorPower_vec, sum_div, sum_div, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ s.val, |c.vec v i / (⨆ j, c.vec v j) - c.vec v₁ i / (⨆ j, c.vec v₁ j)|
      ≤ ∑ _i ∈ s.val, ε := sum_le_sum fun i _ ↦ (h i).le
    _ = #s.val * ε := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Fintype.card ι * ε :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ s.val) hε

/-- **EF13 Prop. 13.6.** Under the hypotheses of `exists_auxiliaryPolynomial`, with `ε > 0` and
`2 (#matSet (n/ε + 2)^n + 1) ≤ e^{mε²/2}` in place of (13.13), there is a nonzero polynomial
`P`, multihomogeneous of multidegree `r`, such that for every order `I` with
`Σ_h r_h⁻¹ Σ_s I_{hs} ≤ 2mε` (13.23):

* (i) at every place `v`, the coefficients of `∂_I P` read in the coordinates `L̂^{(v)}` vanish at
  every `J` with `Σ_h r_h⁻¹ Σ_s J_{hs} ĉ_{sv} > 4mnε max_i c_{iv}` (13.24), (13.25);
* (ii) the coefficients of `∂_I P` vanish at every `J` with
  `Σ_h r_h⁻¹ Σ_s J_{hs} e_{hs} > -mδ/(nN) + 4mnε` (13.26), (13.27);
* (iii) the height bound of `exists_auxiliaryPolynomial` (13.28). -/
theorem exists_auxiliaryPolynomial_hasseDeriv {v₀ : FinitePlace K} (hL : L.fin v₀ = 1)
    {c : FormExponent K ι} (hc0 : ∀ v, ∑ i, c.vec v i = 0) {p : ℕ} (hp : 1 ≤ p)
    (hpn : p < Fintype.card ι) {r : κ → ℕ} (hr : ∀ h, r h ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hm : 2 * (#L.matSet * (Fintype.card ι / ε + 2) ^ Fintype.card ι + 1) ≤
      exp (Fintype.card κ * ε ^ 2 / 2))
    (e : κ → Set.powersetCard ι p → ℝ) {δ : ℝ} (he : ∀ h s, |e h s| ≤ Fintype.card ι)
    (hes : ∀ h, ∑ s, e h s ≤ -δ / Fintype.card ι) :
    ∃ P : MvPolynomial (κ × Set.powersetCard ι p) K, P ≠ 0 ∧ IsMultiHomogeneous r P ∧
      (∀ v (I J : κ × Set.powersetCard ι p →₀ ℕ), blockAvg r I 1 ≤ 2 * Fintype.card κ * ε →
        4 * Fintype.card κ * Fintype.card ι * ε * (⨆ i, c.vec v i) <
          blockAvg r J (fun _ s ↦ (c.exteriorPower p).vec v s) →
        (blockSubst ((L.mat v).compound p)⁻¹ (hasseDeriv I P)).coeff J = 0) ∧
      (∀ I J : κ × Set.powersetCard ι p →₀ ℕ, blockAvg r I 1 ≤ 2 * Fintype.card κ * ε →
        -(Fintype.card κ * δ / (Fintype.card ι * Fintype.card (Set.powersetCard ι p))) +
          4 * Fintype.card κ * Fintype.card ι * ε < blockAvg r J e →
        (hasseDeriv I P).coeff J = 0) ∧
      P.logHeight ≤ 2⁻¹ * Real.log |(NumberField.discr K : ℝ)|
        + ((finrank ℚ K : ℝ) / 2 * Fintype.card (Set.powersetCard ι p)
            + finrank ℚ K * Real.log (Fintype.card (Set.powersetCard ι p))
            + finrank ℚ K * Real.log p.factorial
            + 2 * p * #L.matSet * Real.log L.mulFormHeight) * ∑ h, (r h : ℝ) := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hpn)
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  set m : ℝ := (Fintype.card κ : ℝ) with hm_def
  have hn : 0 < n := by rw [hn_def]; exact_mod_cast Nat.zero_lt_of_lt hpn
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨S₀, hS₀, hS₀card, hrep⟩ := exists_representatives (L := L) hc0 (Nat.zero_lt_of_lt hpn) hε
  have hm' : 2 * (#S₀ + 1 : ℝ) ≤ exp (m * ε ^ 2 / 2) :=
    (mul_le_mul_of_nonneg_left (by linarith) zero_le_two).trans hm
  obtain ⟨P, hP0, hPh, hPi, hPii, hPht⟩ :=
    exists_auxiliaryPolynomial hL (c := fun _ ↦ c) (fun _ ↦ hc0) hp hpn hr
      (γ := fun v ↦ ⨆ i, c.vec v i) (fun _ _ i ↦ le_ciSup (Finite.bddAbove_range _) i) S₀ hS₀
      hε.le hm' e he hes
  refine ⟨P, hP0, hPh, fun v I J hI hJ ↦ ?_, fun I J hI hJ ↦ ?_, hPht⟩
  · -- (i)
    set f : κ → Set.powersetCard ι p → ℝ := fun _ s ↦ (c.exteriorPower p).vec v s with hf
    have hγ0 := FormExponent.iSup_vec_nonneg (hc0 v)
    rcases hγ0.lt_or_eq with hγ | hγ
    swap
    · -- `c_v = 0`: there is no such `J`
      have hf0 : f = 0 := by
        funext h s
        simp [hf, c.exteriorPower_vec, FormExponent.vec_eq_zero_of_iSup_nonpos (hc0 v) hγ.ge]
      rw [hf0, ← hγ] at hJ
      simp [blockAvg] at hJ
    obtain ⟨v₁, hv₁, hmat, hclose⟩ := hrep v hγ
    have hγ₁ := hS₀ v₁ hv₁
    set A := (L.mat v).compound p with hA
    have hdet : A.det ≠ 0 :=
      det_compound_ne_zero p (det_ne_zero_of_mem_matSet (L.mat_mem_matSet v))
    have hAM : A * A⁻¹ = 1 := mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)
    have hMA : A⁻¹ * A = 1 := nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)
    have key := coeff_blockSubst_hasseDeriv_eq_zero hAM (∑ t, I t) I rfl (blockSubst A⁻¹ P) J
      fun I' hI' ↦ ?_
    · rwa [blockSubst_blockSubst hMA] at key
    by_cases hmem : J + I' ∈ multiMons (ι := Set.powersetCard ι p) r
    swap
    · exact coeff_blockSubst_eq_zero_of_notMem hPh _ hmem
    rw [hA, ← hmat]
    refine hPi v₁ hv₁ (J + I') ?_
    -- the threshold at `v` …
    have hI'1 : blockAvg r I' 1 = blockAvg r I 1 := blockAvg_one_eq hI'
    have hfb : ∀ h s, |f h s| ≤ n * ⨆ i, c.vec v i := fun h s ↦
      c.abs_exteriorPower_vec_le hp hpn (hc0 v) s
    have hI'f := abs_blockAvg_le r I' hfb
    rw [hI'1] at hI'f
    have hX : 2 * m * n * ε * (⨆ i, c.vec v i) < blockAvg r (J + I') f := by
      rw [blockAvg_add_left]
      have := neg_abs_le (blockAvg r I' f)
      have hγn : 0 ≤ n * ⨆ i, c.vec v i := mul_nonneg hn.le hγ.le
      nlinarith [mul_le_mul_of_nonneg_left hI hγn]
    -- … transported to `v₁`
    set f₁ : κ → Set.powersetCard ι p → ℝ := fun _ s ↦ (c.exteriorPower p).vec v₁ s with hf₁
    set g : κ → Set.powersetCard ι p → ℝ :=
      (⨆ i, c.vec v i)⁻¹ • f - (⨆ i, c.vec v₁ i)⁻¹ • f₁ with hg
    have hgb : ∀ h s, |g h s| ≤ n * ε := fun h s ↦ by
      simpa [hg, hf, hf₁, div_eq_inv_mul] using
        abs_exteriorPower_div_sub_le (p := p) hε.le hclose s
    have hgJ := abs_blockAvg_le r (J + I') hgb
    rw [blockAvg_one_of_mem hr hmem, ← hm_def] at hgJ
    have hsplit : (⨆ i, c.vec v i)⁻¹ • f = g + (⨆ i, c.vec v₁ i)⁻¹ • f₁ := by
      rw [hg, sub_add_cancel]
    have h1 := congrArg (blockAvg r (J + I')) hsplit
    rw [blockAvg_smul, blockAvg_add_right, blockAvg_smul] at h1
    have hX' : 2 * m * n * ε < (⨆ i, c.vec v i)⁻¹ * blockAvg r (J + I') f := by
      rw [← div_eq_inv_mul, lt_div_iff₀ hγ]
      linarith
    have hY : m * n * ε < (⨆ i, c.vec v₁ i)⁻¹ * blockAvg r (J + I') f₁ := by
      have := le_abs_self (blockAvg r (J + I') g)
      linarith
    rw [← div_eq_inv_mul, lt_div_iff₀ hγ₁] at hY
    exact hY.le
  · -- (ii)
    rw [hasseDeriv_coeff, hPii (J + I), mul_zero]
    rw [blockAvg_add_left, ← hm_def, ← hn_def]
    have hIe := abs_blockAvg_le r I he
    have := neg_abs_le (blockAvg r I e)
    nlinarith [mul_le_mul_of_nonneg_left hI hn.le, mul_nonneg (mul_nonneg hm0 hn.le) hε.le]

/-- **EF13 Prop. 13.6 for exponents depending on the block**, at the places of a fixed finite set
`S₁` instead of representatives. Let `Σ_i c_{h,iv} = 0`, `0 ≤ γ_v` with `c_{h,iv} ≤ γ_v`, let
`c_{h,v} = 0` for `v ∉ S₁`, and `2 (#S₁ + 1) ≤ e^{mε²/2}`. Then there is a nonzero polynomial `P`,
multihomogeneous of multidegree `r`, such that for every order `I` with
`Σ_h r_h⁻¹ Σ_s I_{hs} ≤ 2mε`:

* (i) at every place `v`, the coefficients of `∂_I P` read in the coordinates `L̂^{(v)}` vanish at
  every `J` with `Σ_h r_h⁻¹ Σ_s J_{hs} ĉ_{h,sv} > 4mnε γ_v`;
* (ii) and (iii) as in `exists_auxiliaryPolynomial_hasseDeriv`. -/
theorem exists_auxiliaryPolynomial_hasseDeriv_of_places {v₀ : FinitePlace K} (hL : L.fin v₀ = 1)
    {c : κ → FormExponent K ι} (hc0 : ∀ h v, ∑ i, (c h).vec v i = 0) {p : ℕ} (hp : 1 ≤ p)
    (hpn : p < Fintype.card ι) {r : κ → ℕ} (hr : ∀ h, r h ≠ 0)
    {γ : InfinitePlace K ⊕ FinitePlace K → ℝ} (hγ : ∀ h v i, (c h).vec v i ≤ γ v)
    (hγ0 : ∀ v, 0 ≤ γ v) (S₁ : Finset (InfinitePlace K ⊕ FinitePlace K))
    (hS₁ : ∀ h v, v ∉ S₁ → (c h).vec v = 0) {ε : ℝ} (hε : 0 ≤ ε)
    (hm : 2 * (#S₁ + 1 : ℝ) ≤ exp (Fintype.card κ * ε ^ 2 / 2))
    (e : κ → Set.powersetCard ι p → ℝ) {δ : ℝ} (he : ∀ h s, |e h s| ≤ Fintype.card ι)
    (hes : ∀ h, ∑ s, e h s ≤ -δ / Fintype.card ι) :
    ∃ P : MvPolynomial (κ × Set.powersetCard ι p) K, P ≠ 0 ∧ IsMultiHomogeneous r P ∧
      (∀ v (I J : κ × Set.powersetCard ι p →₀ ℕ), blockAvg r I 1 ≤ 2 * Fintype.card κ * ε →
        4 * Fintype.card κ * Fintype.card ι * ε * γ v <
          blockAvg r J (fun h s ↦ ((c h).exteriorPower p).vec v s) →
        (blockSubst ((L.mat v).compound p)⁻¹ (hasseDeriv I P)).coeff J = 0) ∧
      (∀ I J : κ × Set.powersetCard ι p →₀ ℕ, blockAvg r I 1 ≤ 2 * Fintype.card κ * ε →
        -(Fintype.card κ * δ / (Fintype.card ι * Fintype.card (Set.powersetCard ι p))) +
          4 * Fintype.card κ * Fintype.card ι * ε < blockAvg r J e →
        (hasseDeriv I P).coeff J = 0) ∧
      P.logHeight ≤ 2⁻¹ * Real.log |(NumberField.discr K : ℝ)|
        + ((finrank ℚ K : ℝ) / 2 * Fintype.card (Set.powersetCard ι p)
            + finrank ℚ K * Real.log (Fintype.card (Set.powersetCard ι p))
            + finrank ℚ K * Real.log p.factorial
            + 2 * p * #L.matSet * Real.log L.mulFormHeight) * ∑ h, (r h : ℝ) := by
  classical
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  set m : ℝ := (Fintype.card κ : ℝ) with hm_def
  have hn : 0 < n := by rw [hn_def]; exact_mod_cast Nat.zero_lt_of_lt hpn
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  set S₀ := S₁.filter fun v ↦ 0 < γ v with hS₀
  have hm' : 2 * (#S₀ + 1 : ℝ) ≤ exp (m * ε ^ 2 / 2) := by
    refine le_trans ?_ hm
    have : (#S₀ : ℝ) ≤ #S₁ := by exact_mod_cast card_filter_le _ _
    linarith
  obtain ⟨P, hP0, hPh, hPi, hPii, hPht⟩ := exists_auxiliaryPolynomial hL hc0 hp hpn hr hγ S₀
    (fun v hv ↦ (mem_filter.1 hv).2) hε hm' e he hes
  refine ⟨P, hP0, hPh, fun v I J hI hJ ↦ ?_, fun I J hI hJ ↦ ?_, hPht⟩
  · -- (i)
    set f : κ → Set.powersetCard ι p → ℝ := fun h s ↦ ((c h).exteriorPower p).vec v s with hf
    have hγv := hγ0 v
    by_cases hv : v ∈ S₀
    swap
    · -- off `S₀` all the `c_{h,v}` vanish: there is no such `J`
      have hc : ∀ h i, (c h).vec v i = 0 := by
        intro h i
        by_cases hv₁ : v ∈ S₁
        · have hγ' : γ v ≤ 0 := not_lt.1 fun h' ↦ hv (mem_filter.2 ⟨hv₁, h'⟩)
          have : Nonempty ι := ⟨i⟩
          exact FormExponent.vec_eq_zero_of_iSup_nonpos (hc0 h v)
            ((ciSup_le (hγ h v)).trans hγ') i
        · rw [hS₁ h v hv₁]
          rfl
      have hf0 : f = 0 := by
        funext h s
        simp [hf, (c h).exteriorPower_vec, hc]
      rw [hf0] at hJ
      simp only [blockAvg, Pi.zero_apply, mul_zero, sum_const_zero, zero_div] at hJ
      have : 0 ≤ 4 * m * n * ε * γ v := by positivity
      linarith
    set A := (L.mat v).compound p with hA
    have hdet : A.det ≠ 0 :=
      det_compound_ne_zero p (det_ne_zero_of_mem_matSet (L.mat_mem_matSet v))
    have hAM : A * A⁻¹ = 1 := mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)
    have hMA : A⁻¹ * A = 1 := nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)
    have key := coeff_blockSubst_hasseDeriv_eq_zero hAM (∑ t, I t) I rfl (blockSubst A⁻¹ P) J
      fun I' hI' ↦ ?_
    · rwa [blockSubst_blockSubst hMA] at key
    by_cases hmem : J + I' ∈ multiMons (ι := Set.powersetCard ι p) r
    swap
    · exact coeff_blockSubst_eq_zero_of_notMem hPh _ hmem
    refine hPi v hv (J + I') ?_
    have hI'1 : blockAvg r I' 1 = blockAvg r I 1 := blockAvg_one_eq hI'
    have hfb : ∀ h s, |f h s| ≤ n * γ v := fun h s ↦
      (c h).abs_exteriorPower_vec_le_of_le hp hpn (hc0 h v) (hγ h v) s
    have hI'f := abs_blockAvg_le r I' hfb
    rw [hI'1] at hI'f
    rw [blockAvg_add_left]
    have := neg_abs_le (blockAvg r I' f)
    have hγn : 0 ≤ n * γ v := mul_nonneg hn.le hγv
    have hmnε : 0 ≤ m * n * ε * γ v := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hI hγn]
  · -- (ii)
    rw [hasseDeriv_coeff, hPii (J + I), mul_zero]
    rw [blockAvg_add_left, ← hm_def, ← hn_def]
    have hIe := abs_blockAvg_le r I he
    have := neg_abs_le (blockAvg r I e)
    nlinarith [mul_le_mul_of_nonneg_left hI hn.le, mul_nonneg (mul_nonneg hm0 hn.le) hε]

/-! ### EF13 Lemma 13.4 and (13.29) -/

/-- A product over all places of local bounds `f_v ≤ g_v`. -/
private theorem prod_places_le' {f g : InfinitePlace K → ℝ} {f' g' : FinitePlace K → ℝ}
    (hf : ∀ v, 0 ≤ f v) (hf' : ∀ v, 0 ≤ f' v) (hfs : f'.HasFiniteMulSupport)
    (hgs : g'.HasFiniteMulSupport) (h : ∀ v, f v ≤ g v) (h' : ∀ v, f' v ≤ g' v) :
    (∏ v, f v ^ v.mult) * ∏ᶠ v, f' v ≤ (∏ v, g v ^ v.mult) * ∏ᶠ v, g' v :=
  mul_le_mul (Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (hf v) _)
      fun v _ ↦ pow_le_pow_left₀ (hf v) (h v) _)
    (Twist.finprod_le_finprod_of_nonneg hfs hgs hf' h')
    (finprod_nonneg hf') (Finset.prod_nonneg fun v _ ↦ pow_nonneg ((hf v).trans (h v)) _)

omit [NumberField K] [LinearOrder ι] in
private theorem sum_le_of_isMultiHomogeneous {p : ℕ} {r : κ → ℕ}
    {P : MvPolynomial (κ × Set.powersetCard ι p) K} (hP : IsMultiHomogeneous r P)
    (I : κ × Set.powersetCard ι p →₀ ℕ) :
    ∀ ν ∈ (hasseDeriv I P).support, ∑ t, ν t ≤ ∑ h, r h := by
  intro ν hν
  rw [(hP.hasseDeriv I).sum_eq (mem_support_iff.mp hν)]
  exact sum_le_sum fun h _ ↦ Nat.sub_le _ _

variable (L) in
/-- **EF13 Lemma 13.4, (13.11), at an archimedean-type absolute value.** For `P` multihomogeneous
of multidegree `r` and `B` one of the matrices `L^{(v)}`, the coefficients of `∂_I P` read in the
coordinates `B^{∧p}` (EF13's `d_{I,J}(a_P)`) are at most
`#supp P · 2^{Σr} (N max_s |y_s|_w)^{Σr} max_ν |P_ν|_w`, `y = invTuple`. -/
theorem iSup_coeff_blockSubst_hasseDeriv_le {p : ℕ} (hpn : p ≤ Fintype.card ι) {r : κ → ℕ}
    {P : MvPolynomial (κ × Set.powersetCard ι p) K} (hP : IsMultiHomogeneous r P)
    {B : Matrix ι ι K} (hB : B ∈ L.matSet) (w : AbsoluteValue K ℝ)
    (I : κ × Set.powersetCard ι p →₀ ℕ) :
    (⨆ J, w ((blockSubst (B.compound p)⁻¹ (hasseDeriv I P)).coeff J)) ≤
      #P.support * 2 ^ (∑ h, r h) *
        (Fintype.card (Set.powersetCard ι p) * ⨆ s, w (L.invTuple p s)) ^ (∑ h, r h) *
          ⨆ ν, w (P.coeff ν) := by
  have : Nonempty (Set.powersetCard ι p) := Set.powersetCard.nonempty_iff.2 hpn
  set D := ∑ h, r h
  refine (iSup_coeff_blockSubst_le w _ (sum_le_of_isMultiHomogeneous hP I)).trans ?_
  have hsupp : (#(hasseDeriv I P).support : ℝ) ≤ #P.support := by
    exact_mod_cast card_support_hasseDeriv_le I P
  have htd : P.totalDegree ≤ D := Finset.sup_le fun ν hν ↦ by
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    exact (hP.sum_eq (mem_support_iff.mp hν)).le
  have hder : (⨆ m, w ((hasseDeriv I P).coeff m)) ≤ 2 ^ D * ⨆ m, w (P.coeff m) :=
    (iSup_coeff_hasseDeriv_le w I P).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one_le_two htd) (iSup_coeff_nonneg _ _))
  have hy := le_iSup_invTuple (p := p) hB w
  have h0 := iSup_coeff_nonneg (hasseDeriv I P) w
  have h0' := iSup_coeff_nonneg P w
  have hy0 : 0 ≤ (⨆ q : Set.powersetCard ι p × Set.powersetCard ι p,
      w ((B.compound p)⁻¹ q.1 q.2)) ⊔ 1 := zero_le_one.trans le_sup_right
  calc (#(hasseDeriv I P).support : ℝ) * ((⨆ m, w ((hasseDeriv I P).coeff m)) *
        ((Fintype.card (Set.powersetCard ι p) : ℝ) *
          ((⨆ q : Set.powersetCard ι p × Set.powersetCard ι p,
            w ((B.compound p)⁻¹ q.1 q.2)) ⊔ 1)) ^ D)
      ≤ #P.support * ((2 ^ D * ⨆ m, w (P.coeff m)) *
        ((Fintype.card (Set.powersetCard ι p) : ℝ) * ⨆ s, w (L.invTuple p s)) ^ D) := by
        gcongr
    _ = _ := by ring

variable (L) in
/-- **EF13 Lemma 13.4, (13.11), at a nonarchimedean absolute value**: neither the number of
monomials nor the binomial factors appear. -/
theorem iSup_coeff_blockSubst_hasseDeriv_le_of_isNonarchimedean {p : ℕ} {r : κ → ℕ}
    {P : MvPolynomial (κ × Set.powersetCard ι p) K} (hP : IsMultiHomogeneous r P)
    {B : Matrix ι ι K} (hB : B ∈ L.matSet) {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w)
    (I : κ × Set.powersetCard ι p →₀ ℕ) :
    (⨆ J, w ((blockSubst (B.compound p)⁻¹ (hasseDeriv I P)).coeff J)) ≤
      (⨆ s, w (L.invTuple p s)) ^ (∑ h, r h) * ⨆ ν, w (P.coeff ν) := by
  refine (iSup_coeff_blockSubst_le_of_isNonarchimedean hw _
    (sum_le_of_isMultiHomogeneous hP I)).trans ?_
  have hy := le_iSup_invTuple (p := p) hB w
  have hy0 : 0 ≤ (⨆ q : Set.powersetCard ι p × Set.powersetCard ι p,
      w ((B.compound p)⁻¹ q.1 q.2)) ⊔ 1 := zero_le_one.trans le_sup_right
  rw [mul_comm]
  exact mul_le_mul (pow_le_pow_left₀ hy0 hy _)
    (iSup_coeff_hasseDeriv_le_of_isNonarchimedean hw I P) (iSup_coeff_nonneg _ _)
    (pow_nonneg (hy0.trans hy) _)

variable (L) in
/-- **EF13 (13.29)**: for `P ≠ 0` multihomogeneous of multidegree `r` and any order `I`,
`∏_v max_J |d^{(v)}_{I,J}(a_P)|_v ≤ (#supp P · 2^{Σr} N^{Σr})^{[K:ℚ]} H(P) H(invTuple)^{Σr}`,
relative to `K`. With `mulHeight_invTuple_le` and Lemma 13.5 (iii) this is EF13's
`C_K 2^{6n} H_L^{2R^n Σr}`. -/
theorem prod_iSup_coeff_blockSubst_hasseDeriv_le {p : ℕ} (hpn : p ≤ Fintype.card ι)
    {r : κ → ℕ} {P : MvPolynomial (κ × Set.powersetCard ι p) K} (hP : IsMultiHomogeneous r P)
    (hP0 : P ≠ 0) (I : κ × Set.powersetCard ι p →₀ ℕ) :
    (∏ v : InfinitePlace K,
        (⨆ J, v ((blockSubst ((L.arch v).compound p)⁻¹ (hasseDeriv I P)).coeff J)) ^ v.mult) *
      ∏ᶠ v : FinitePlace K,
        ⨆ J, v ((blockSubst ((L.fin v).compound p)⁻¹ (hasseDeriv I P)).coeff J) ≤
      ((#P.support : ℝ) * 2 ^ (∑ h, r h) * Fintype.card (Set.powersetCard ι p) ^ (∑ h, r h)) ^
          finrank ℚ K * P.mulHeight * Height.mulHeight (L.invTuple p) ^ (∑ h, r h) := by
  classical
  set D := ∑ h, r h
  set N : ℝ := (Fintype.card (Set.powersetCard ι p) : ℝ)
  set C : ℝ := (#P.support : ℝ) * 2 ^ D * N ^ D with hC
  have hC0 : 0 ≤ C := by positivity
  have hRHS0 : 0 ≤ C ^ finrank ℚ K * P.mulHeight * Height.mulHeight (L.invTuple p) ^ D := by
    have := MvPolynomial.mulHeight_pos P
    have := Height.mulHeight_pos (L.invTuple p)
    positivity
  by_cases hΔ : hasseDeriv I P = 0
  · rw [hΔ]
    have hz (B : Matrix (Set.powersetCard ι p) (Set.powersetCard ι p) K) (w : AbsoluteValue K ℝ) :
        (⨆ J, w ((blockSubst B (0 : MvPolynomial (κ × Set.powersetCard ι p) K)).coeff J)) = 0 := by
      simp
    have : (∏ v : InfinitePlace K,
        (⨆ J, v ((blockSubst ((L.arch v).compound p)⁻¹
          (0 : MvPolynomial (κ × Set.powersetCard ι p) K)).coeff J)) ^ v.mult) = 0 := by
      refine prod_eq_zero (mem_univ (Classical.arbitrary _)) ?_
      rw [show (⨆ J, (Classical.arbitrary (InfinitePlace K))
          ((blockSubst ((L.arch (Classical.arbitrary _)).compound p)⁻¹
            (0 : MvPolynomial (κ × Set.powersetCard ι p) K)).coeff J)) = 0 from hz _ _]
      exact zero_pow (Classical.arbitrary (InfinitePlace K)).mult_ne_zero
    rw [this, zero_mul]
    exact hRHS0
  -- the substituted derivatives are nonzero
  have hQ : ∀ B ∈ L.matSet, blockSubst (B.compound p)⁻¹ (hasseDeriv I P) ≠ 0 := by
    intro B hB h
    have hdet : (B.compound p).det ≠ 0 := det_compound_ne_zero p (det_ne_zero_of_mem_matSet hB)
    have hMA : (B.compound p)⁻¹ * B.compound p = 1 :=
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
    refine hΔ ?_
    rw [← blockSubst_blockSubst hMA (hasseDeriv I P), h, map_zero]
  set G : Matrix ι ι K → FinitePlace K → ℝ :=
    fun B v ↦ ⨆ J, v ((blockSubst (B.compound p)⁻¹ (hasseDeriv I P)).coeff J) with hG
  have hfs : (fun v : FinitePlace K ↦ G (L.fin v) v).HasFiniteMulSupport := by
    refine (L.matSet.finite_toSet.biUnion fun B hB ↦
      hasFiniteMulSupport_iSup_coeff (hQ B hB)).subset fun v hv ↦ ?_
    refine Set.mem_biUnion (x := L.fin v) (L.fin_mem_matSet v) ?_
    rw [Function.mem_mulSupport] at hv ⊢
    exact hv
  have ha : (fun v : FinitePlace K ↦ ⨆ ν, v (P.coeff ν)).HasFiniteMulSupport :=
    hasFiniteMulSupport_iSup_coeff hP0
  have hb : (fun v : FinitePlace K ↦ ⨆ s, v (L.invTuple p s)).HasFiniteMulSupport :=
    Height.hasFiniteMulSupport_iSup (L.invTuple_ne_zero p)
  have hbD : Function.HasFiniteMulSupport fun v : FinitePlace K ↦
      (⨆ s, v (L.invTuple p s)) ^ D := Function.HasFiniteMulSupport.pow hb D
  refine (prod_places_le' (g := fun v ↦ C * ((⨆ ν, v (P.coeff ν)) * (⨆ s, v (L.invTuple p s)) ^ D))
    (g' := fun v ↦ (⨆ ν, v (P.coeff ν)) * (⨆ s, v (L.invTuple p s)) ^ D)
    (fun v ↦ iSup_coeff_nonneg _ v.1) (fun v ↦ iSup_coeff_nonneg _ v.1) hfs
    (Function.HasFiniteMulSupport.mul ha hbD)
    (fun v ↦ ?_) fun v ↦ ?_).trans_eq ?_
  · have : (⨆ J, v ((blockSubst ((L.arch v).compound p)⁻¹ (hasseDeriv I P)).coeff J)) ≤
        #P.support * 2 ^ D * (N * ⨆ s, v (L.invTuple p s)) ^ D * ⨆ ν, v (P.coeff ν) :=
      iSup_coeff_blockSubst_hasseDeriv_le L hpn hP (L.arch_mem_matSet v) v.1 I
    refine this.trans_eq ?_
    simp only [C, N, mul_pow]
    ring
  · have : (⨆ J, v ((blockSubst ((L.fin v).compound p)⁻¹ (hasseDeriv I P)).coeff J)) ≤
        (⨆ s, v (L.invTuple p s)) ^ D * ⨆ ν, v (P.coeff ν) :=
      iSup_coeff_blockSubst_hasseDeriv_le_of_isNonarchimedean L hP (L.fin_mem_matSet v)
        (Height.AdmissibleAbsValues.isNonarchimedean v.1 v.2) I
    exact this.trans_eq (mul_comm _ _)
  · rw [mulHeight_eq_prod hP0, NumberField.mulHeight_eq (L.invTuple_ne_zero p),
      finprod_mul_distrib ha hbD, ← finprod_pow hb]
    simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    rw [show ∏ v : InfinitePlace K, ((⨆ s, v (L.invTuple p s)) ^ D) ^ v.mult =
        (∏ v : InfinitePlace K, (⨆ s, v (L.invTuple p s)) ^ v.mult) ^ D by
      rw [← prod_pow]
      exact prod_congr rfl fun v _ ↦ by rw [← pow_mul, ← pow_mul, mul_comm]]
    ring

end FormSystem

end NumberField

end
end IntervalSource20

-- Upstream file QuantitativeSubspace/FormEvalBound.lean
section IntervalSource21
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.


/-!
# The value of the auxiliary polynomial at the wedge points (EF13 (14.10)–(14.17))

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, §14.

EF13 finish the proof of Theorem 8.1 by bounding `‖P_I(x_1, …, x_m)‖_w` at every place `w` of a
number field `F` containing the points, and by the product formula. This file proves those
bounds and the resulting inequality.

* `MvPolynomial.map_blockSubst`: a change of coefficients commutes with `blockSubst`.
* `MvPolynomial.card_support_le_of_isMultiHomogeneous`: at most `2^{N Σ r}` monomials.
* `MvPolynomial.sum_log_mul_le`: the exponent count of (14.16), (14.17), with
  `Λ ≤ r_h log Q_h ≤ (1 + ε) Λ` (14.8).
* `MvPolynomial.prod_apply_pow_le`: the bound on one monomial at the point, at any absolute
  value.
* `NumberField.FormSystem.one_le_evalBound`: (14.16), (14.17) and the product formula. The
  output is the inequality
  `1 ≤ (∏_v A_v) (2^{N Σ r} G^{Σ r})^{[K:ℚ]} e^{[K:ℚ] Λ m (10 n ε - δ/nN)}`, with `A_v`
  EF13's `max_J |d^{(v)}_{I,J}(a_P)|_v`, to be combined with Prop. 13.6 (iv).

## Implementation notes

The point `x_h` enters only through bounds for `L̂_l^{(v)}(x_h)`: at the infinite places
`G Q_h^{ĉ_{lv} [K:ℚ] / mult v}` (`G` absorbs the grid of (14.7)), at the finite places off `v₀`
`(Q_h^{ĉ_{lv} [K:ℚ]})^{e_w}`, and above `v₀`, where `L^{(v₀)}` is the identity,
`(Q_h^{e_{hl} [K:ℚ]})^{e_w}`, `e_w` the local degree. These are the local factors of
`FormSystem.archFactor` and `FormSystem.finFactor` for the exterior power, in the normalization
of `QuantitativeSubspace.FormHeight`.

This is part of milestone Q4.1d of `QuantitativeSubspace/README.md`.
-/



open Finset Module Matrix Real

namespace MvPolynomial

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-! ### Polynomial lemmas -/

omit [Fintype κ] in
/-- A change of coefficient ring commutes with the block substitution. -/
theorem map_blockSubst {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix ι ι R)
    (P : MvPolynomial (κ × ι) R) :
    map f (blockSubst A P) = blockSubst (A.map f) (map f P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [blockSubst, algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p t hp =>
    obtain ⟨h, j⟩ := t
    simp [hp, blockSubst_X, map_sum]

/-- A multihomogeneous polynomial of multidegree at most `r` has at most `2^{#ι Σ r}` monomials. -/
theorem card_support_le_of_isMultiHomogeneous {R : Type*} [CommRing R] {d r : κ → ℕ}
    {P : MvPolynomial (κ × ι) R} (hP : IsMultiHomogeneous d P) (hdr : ∀ h, d h ≤ r h) :
    (#P.support : ℝ) ≤ 2 ^ (Fintype.card ι * ∑ h, r h) := by
  classical
  have hsub : P.support ⊆ multiMons (ι := ι) d := fun ν hν ↦
    mem_multiMons.mpr fun h ↦ hP (mem_support_iff.mp hν) h
  have h1 : #P.support ≤ ∏ t : κ × ι, (d t.1 + 1) :=
    (card_le_card hsub).trans (card_multiMons_le d)
  have h2 : ∏ t : κ × ι, (d t.1 + 1) ≤ ∏ t : κ × ι, 2 ^ r t.1 :=
    prod_le_prod fun t _ ↦ (Nat.succ_le_of_lt (Nat.lt_two_pow_self)).trans
      (Nat.pow_le_pow_right two_pos (hdr t.1))
  have h3 : ∏ t : κ × ι, 2 ^ r t.1 = 2 ^ (Fintype.card ι * ∑ h, r h) := by
    rw [prod_pow_eq_pow_sum, Fintype.sum_prod_type]
    simp [sum_const, card_univ, sum_mul, mul_comm]
  exact_mod_cast (h1.trans h2).trans_eq h3

omit [Fintype ι] in
/-- **The exponent count of EF13 (14.16), (14.17).** If `Λ ≤ r_h log Q_h ≤ (1 + ε) Λ` (14.8),
`Σ_l J_{hl} ≤ r_h` and `|f_{hl}| ≤ F₀`, then
`Σ_h log Q_h Σ_l J_{hl} f_{hl} ≤ Λ Σ_h r_h⁻¹ Σ_l J_{hl} f_{hl} + ε Λ m F₀`. -/
theorem sum_log_mul_le [Fintype ι] {r : κ → ℕ} (hr : ∀ h, 0 < r h) {Q : κ → ℝ} {Λ ε F₀ : ℝ}
    (hΛ : 0 ≤ Λ) (hε : 0 ≤ ε) (hF₀ : 0 ≤ F₀)
    (ht : ∀ h, Λ ≤ r h * Real.log (Q h) ∧ r h * Real.log (Q h) ≤ (1 + ε) * Λ)
    (J : κ × ι →₀ ℕ) (hJ : ∀ h, ∑ l, J (h, l) ≤ r h) (f : κ → ι → ℝ)
    (hf : ∀ h l, |f h l| ≤ F₀) :
    ∑ h, Real.log (Q h) * ∑ l, (J (h, l) : ℝ) * f h l ≤
      Λ * blockAvg r J f + ε * Λ * Fintype.card κ * F₀ := by
  rw [blockAvg, mul_sum, show ε * Λ * Fintype.card κ * F₀ = ∑ _h : κ, ε * Λ * F₀ by
    rw [sum_const, card_univ, nsmul_eq_mul]; ring, ← sum_add_distrib]
  refine sum_le_sum fun h _ ↦ ?_
  set S := ∑ l, (J (h, l) : ℝ) * f h l
  have hr0 : (0 : ℝ) < r h := by exact_mod_cast hr h
  have hS : |S| ≤ F₀ * r h := by
    calc |S| ≤ ∑ l, |(J (h, l) : ℝ) * f h l| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ l, (J (h, l) : ℝ) * F₀ := sum_le_sum fun l _ ↦ by
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left (hf h l) (Nat.cast_nonneg _)
      _ = F₀ * ∑ l, (J (h, l) : ℝ) := by rw [← sum_mul, mul_comm]
      _ ≤ F₀ * r h := mul_le_mul_of_nonneg_left (by exact_mod_cast hJ h) hF₀
  set a := (r h : ℝ) * Real.log (Q h)
  have hlog : Real.log (Q h) = a / r h := by
    rw [mul_div_cancel_left₀ _ hr0.ne']
  obtain ⟨h1, h2⟩ := ht h
  have key : (a - Λ) * S ≤ ε * Λ * F₀ * r h := by
    calc (a - Λ) * S ≤ (a - Λ) * |S| :=
          mul_le_mul_of_nonneg_left (le_abs_self S) (by linarith)
      _ ≤ (ε * Λ) * (F₀ * r h) :=
          mul_le_mul (by linarith) hS (abs_nonneg S) (mul_nonneg hε hΛ)
      _ = ε * Λ * F₀ * r h := by ring
  have hsplit : a / r h * S = Λ * S / r h + (a - Λ) * S / r h := by
    field_simp
    ring
  rw [hlog, hsplit, mul_div_assoc]
  have : (a - Λ) * S / r h ≤ ε * Λ * F₀ := by
    rw [div_le_iff₀ hr0]
    exact key
  linarith

/-- **One monomial at the point, at any absolute value** (EF13 (14.16), (14.17)). If
`w(u_{hl}) ≤ G Q_h^{ρ f_{hl}}` with `G ≥ 1`, `ρ ≥ 0`, `|f| ≤ F₀`, and `J` has block degrees at most
`r` and `Σ_h r_h⁻¹ Σ_l J_{hl} f_{hl} ≤ T`, then under (14.8)
`∏ w(u_t)^{J_t} ≤ G^{Σ r} e^{ρ Λ (T + ε m F₀)}`. -/
theorem prod_apply_pow_le {F : Type*} [Field F] (w : AbsoluteValue F ℝ) {r : κ → ℕ}
    (hr : ∀ h, 0 < r h) {Q : κ → ℝ} (hQ : ∀ h, 0 < Q h) {Λ ε F₀ G ρ T : ℝ} (hΛ : 0 ≤ Λ)
    (hε : 0 ≤ ε) (hF₀ : 0 ≤ F₀) (hG : 1 ≤ G) (hρ : 0 ≤ ρ)
    (ht : ∀ h, Λ ≤ r h * Real.log (Q h) ∧ r h * Real.log (Q h) ≤ (1 + ε) * Λ)
    (f : κ → ι → ℝ) (hf : ∀ h l, |f h l| ≤ F₀) (u : κ × ι → F)
    (hu : ∀ t, w (u t) ≤ G * Q t.1 ^ (ρ * f t.1 t.2)) (J : κ × ι →₀ ℕ)
    (hJ : ∀ h, ∑ l, J (h, l) ≤ r h) (hT : blockAvg r J f ≤ T) :
    ∏ t, w (u t) ^ J t ≤ G ^ (∑ h, r h) * Real.exp (ρ * Λ * (T + ε * Fintype.card κ * F₀)) := by
  have hG0 : 0 ≤ G := zero_le_one.trans hG
  have hexp : ∀ t : κ × ι, (Q t.1 ^ (ρ * f t.1 t.2)) ^ J t =
      Real.exp (J t * (Real.log (Q t.1) * (ρ * f t.1 t.2))) := fun t ↦ by
    rw [Real.rpow_def_of_pos (hQ t.1), ← Real.exp_nat_mul]
  have hsumJ : ∑ t, J t ≤ ∑ h, r h := by
    rw [Fintype.sum_prod_type]
    exact sum_le_sum fun h _ ↦ hJ h
  have hsum : ∑ t : κ × ι, (J t : ℝ) * (Real.log (Q t.1) * (ρ * f t.1 t.2)) =
      ρ * ∑ h, Real.log (Q h) * ∑ l, (J (h, l) : ℝ) * f h l := by
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun h _ ↦ ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun l _ ↦ by ring
  have hlog := sum_log_mul_le hr hΛ hε hF₀ ht J hJ f hf
  calc ∏ t, w (u t) ^ J t ≤ ∏ t, (G * Q t.1 ^ (ρ * f t.1 t.2)) ^ J t :=
        prod_le_prod₀ (fun t _ ↦ pow_nonneg (w.nonneg _) _)
          fun t _ ↦ pow_le_pow_left₀ (w.nonneg _) (hu t) _
    _ = G ^ (∑ t, J t) * Real.exp (ρ * ∑ h, Real.log (Q h) * ∑ l, (J (h, l) : ℝ) * f h l) := by
        rw [← hsum, Real.exp_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
        exact prod_congr rfl fun t _ ↦ by rw [mul_pow, hexp]
    _ ≤ G ^ (∑ h, r h) * Real.exp (ρ * Λ * (T + ε * Fintype.card κ * F₀)) := by
        refine mul_le_mul (pow_le_pow_right₀ hG hsumJ) (Real.exp_le_exp.mpr ?_)
          (Real.exp_pos _).le (pow_nonneg hG0 _)
        calc ρ * ∑ h, Real.log (Q h) * ∑ l, (J (h, l) : ℝ) * f h l
            ≤ ρ * (Λ * blockAvg r J f + ε * Λ * Fintype.card κ * F₀) :=
              mul_le_mul_of_nonneg_left hlog hρ
          _ ≤ ρ * (Λ * T + ε * Λ * Fintype.card κ * F₀) := by gcongr
          _ = ρ * Λ * (T + ε * Fintype.card κ * F₀) := by ring

end MvPolynomial

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]

open MvPolynomial

namespace FormSystem

variable {L : FormSystem K ι} {κ : Type*} [Fintype κ] {F : Type*} [Field F] [Algebra K F]
  {p : ℕ} {r : κ → ℕ} {P : MvPolynomial (κ × Set.powersetCard ι p) K} {Q : κ → ℝ} {Λ ε : ℝ}

/-! ### The local bounds (14.16), (14.17) -/

omit [NumberField K] [Fintype ι] [Fintype κ] in
/-- `P_I(x)` read in the coordinates `B x_h`: EF13 (14.11). -/
private theorem eval_map_hasseDeriv_eq [Fintype ι]
    {B : Matrix (Set.powersetCard ι p) (Set.powersetCard ι p) K} (hB : B.det ≠ 0)
    (I : κ × Set.powersetCard ι p →₀ ℕ) (y : κ → Set.powersetCard ι p → F) :
    eval (fun t ↦ y t.1 t.2) (map (algebraMap K F) (hasseDeriv I P)) =
      eval (fun t ↦ (B.map (algebraMap K F) *ᵥ y t.1) t.2)
        (map (algebraMap K F) (blockSubst B⁻¹ (hasseDeriv I P))) := by
  have hMA : B⁻¹.map (algebraMap K F) * B.map (algebraMap K F) = 1 := by
    rw [← Matrix.map_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB),
      Matrix.map_one _ (map_zero _) (map_one _)]
  rw [eval_eq_eval_blockSubst hMA, map_blockSubst]
  rfl

omit [NumberField K] [LinearOrder ι] [Fintype κ] in
private theorem isMultiHomogeneous_map_blockSubst [Finite κ] (hP : IsMultiHomogeneous r P)
    (B : Matrix (Set.powersetCard ι p) (Set.powersetCard ι p) K)
    (I : κ × Set.powersetCard ι p →₀ ℕ) :
    IsMultiHomogeneous (fun h ↦ r h - ∑ s, I (h, s))
      (map (algebraMap K F) (blockSubst B (hasseDeriv I P))) := fun _ hν ↦
  (hP.hasseDeriv I).blockSubst B fun h ↦ hν (by rw [coeff_map, h, map_zero])

/-- **EF13 (14.16) at an infinite place `w` of `F`.** If the coefficients of `∂_I P` read in the
coordinates `L̂^{(v)}` vanish beyond `T` for the exponents `f` (Prop. 13.6 (i),
`f_{hs} = ĉ_{h,sv}`), `|f_{hs}| ≤ F₀`, and `|L̂_s^{(v)}(x_h)|_w ≤ G Q_h^{f_{hs} [K:ℚ] / mult v}`,
then `|P_I(x)|_w ≤ 2^{N Σ r} A_v G^{Σ r} e^{([K:ℚ]/mult v) Λ (T + ε m F₀)}`. -/
theorem apply_eval_le_arch {v : InfinitePlace K} (hr : ∀ h, 0 < r h)
    (hP : IsMultiHomogeneous r P) (I : κ × Set.powersetCard ι p →₀ ℕ) (hQ : ∀ h, 0 < Q h)
    {G T F₀ : ℝ} (hΛ : 0 ≤ Λ) (hε : 0 ≤ ε) (hF₀ : 0 ≤ F₀) (hG : 1 ≤ G)
    (ht : ∀ h, Λ ≤ r h * Real.log (Q h) ∧ r h * Real.log (Q h) ≤ (1 + ε) * Λ)
    {w : InfinitePlace F} (hv : w.comap (algebraMap K F) = v)
    (f : κ → Set.powersetCard ι p → ℝ) (hf : ∀ h s, |f h s| ≤ F₀)
    (hPi : ∀ J, T < blockAvg r J f →
      (blockSubst ((L.arch v).compound p)⁻¹ (hasseDeriv I P)).coeff J = 0)
    (y : κ → Set.powersetCard ι p → F)
    (hy : ∀ h s, w ((((L.arch v).compound p).map (algebraMap K F) *ᵥ y h) s) ≤
      G * Q h ^ (f h s * finrank ℚ K / v.mult)) :
    w (eval (fun t ↦ y t.1 t.2) (map (algebraMap K F) (hasseDeriv I P))) ≤
      2 ^ (Fintype.card (Set.powersetCard ι p) * ∑ h, r h) *
        (⨆ J, v ((blockSubst ((L.arch v).compound p)⁻¹ (hasseDeriv I P)).coeff J)) *
        (G ^ (∑ h, r h) *
          Real.exp (finrank ℚ K / v.mult * Λ * (T + ε * Fintype.card κ * F₀))) := by
  set B := (L.arch v).compound p
  have hB : B.det ≠ 0 := det_compound_ne_zero p (L.arch_det_ne_zero v)
  rw [eval_map_hasseDeriv_eq hB]
  have hR := isMultiHomogeneous_map_blockSubst (F := F) hP B⁻¹ I
  have hcoeff : (⨆ J, v ((blockSubst B⁻¹ (hasseDeriv I P)).coeff J)) =
      ⨆ J, w ((map (algebraMap K F) (blockSubst B⁻¹ (hasseDeriv I P))).coeff J) := by
    refine iSup_congr fun J ↦ ?_
    rw [coeff_map, ← hv, InfinitePlace.comap_apply]
  rw [hcoeff]
  refine apply_eval_le_of_forall_support w.1 _ (by positivity) (fun J hJ ↦ ?_)
    (card_support_le_of_isMultiHomogeneous hR fun h ↦ Nat.sub_le _ _)
  have hJ0 := mem_support_iff.mp hJ
  have hJ0' : (blockSubst B⁻¹ (hasseDeriv I P)).coeff J ≠ 0 := fun h ↦
    hJ0 (by rw [coeff_map, h, map_zero])
  refine prod_apply_pow_le w.1 hr hQ hΛ hε hF₀ hG (by positivity) ht _ hf _ (fun t ↦ ?_) J
    (fun h ↦ ?_) (not_lt.mp fun h ↦ hJ0' (hPi J h))
  · have := hy t.1 t.2
    rwa [show f t.1 t.2 * finrank ℚ K / v.mult = finrank ℚ K / v.mult * f t.1 t.2 by ring] at this
  · rw [hR hJ0 h]
    exact Nat.sub_le _ _

/-- **EF13 (14.16), (14.17) at a finite place `w` of `F`**, for any invertible `B` (`L̂^{(v)}`, or
the identity above `v₀`). If the coefficients of `∂_I P` read in the coordinates `B` vanish
beyond `T` for the exponents `f`, and `|(B x_h)_s|_w ≤ (Q_h^{f_{hs} [K:ℚ]})^{e_w}`, then
`|P_I(x)|_w ≤ (A_v e^{[K:ℚ] Λ (T + ε m F₀)})^{e_w}`. -/
theorem apply_eval_le_fin [NumberField F]
    {B : Matrix (Set.powersetCard ι p) (Set.powersetCard ι p) K} (hB : B.det ≠ 0)
    (hr : ∀ h, 0 < r h) (hP : IsMultiHomogeneous r P) (I : κ × Set.powersetCard ι p →₀ ℕ)
    (hQ : ∀ h, 0 < Q h) {T F₀ : ℝ} (hΛ : 0 ≤ Λ) (hε : 0 ≤ ε) (hF₀ : 0 ≤ F₀)
    (ht : ∀ h, Λ ≤ r h * Real.log (Q h) ∧ r h * Real.log (Q h) ≤ (1 + ε) * Λ)
    {w : FinitePlace F} {v : FinitePlace K} (hv : w.under K = v)
    (f : κ → Set.powersetCard ι p → ℝ) (hf : ∀ h s, |f h s| ≤ F₀)
    (hPi : ∀ J, T < blockAvg r J f → (blockSubst B⁻¹ (hasseDeriv I P)).coeff J = 0)
    (y : κ → Set.powersetCard ι p → F)
    (hy : ∀ h s, w ((B.map (algebraMap K F) *ᵥ y h) s) ≤
      (Q h ^ (f h s * finrank ℚ K)) ^ w.localDegree K) :
    w (eval (fun t ↦ y t.1 t.2) (map (algebraMap K F) (hasseDeriv I P))) ≤
      ((⨆ J, v ((blockSubst B⁻¹ (hasseDeriv I P)).coeff J)) *
        Real.exp (finrank ℚ K * Λ * (T + ε * Fintype.card κ * F₀))) ^ w.localDegree K := by
  subst hv
  rw [eval_map_hasseDeriv_eq hB]
  have hR := isMultiHomogeneous_map_blockSubst (F := F) hP B⁻¹ I
  have hna : IsNonarchimedean w.1 := fun a b ↦ FinitePlace.add_le w a b
  set e := w.localDegree K
  refine (apply_eval_le_of_forall_support_of_isNonarchimedean hna _
    (G := 1 ^ (∑ h, r h) * Real.exp ((finrank ℚ K * e) * Λ * (T + ε * Fintype.card κ * F₀)))
    (by positivity) (fun J hJ ↦ ?_)).trans ?_
  · have hJ0 := mem_support_iff.mp hJ
    have hJ0' : (blockSubst B⁻¹ (hasseDeriv I P)).coeff J ≠ 0 := fun h ↦
      hJ0 (by rw [coeff_map, h, map_zero])
    refine prod_apply_pow_le w.1 hr hQ hΛ hε hF₀ le_rfl (by positivity) ht f hf _ (fun t ↦ ?_) J
      (fun h ↦ ?_) (not_lt.mp fun h ↦ hJ0' (hPi J h))
    · have := hy t.1 t.2
      rw [← Real.rpow_mul_natCast (hQ t.1).le] at this
      rw [one_mul]
      refine this.trans_eq ?_
      congr 1
      ring
    · rw [hR hJ0 h]
      exact Nat.sub_le _ _
  · set R := blockSubst B⁻¹ (hasseDeriv I P)
    have hA0 : 0 ≤ ⨆ J, (w.under K) (R.coeff J) := Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
    have hsup : (⨆ J, w.1 ((map (algebraMap K F) R).coeff J)) ≤
        (⨆ J, (w.under K) (R.coeff J)) ^ e := by
      refine ciSup_le fun J ↦ ?_
      rw [coeff_map]
      change w (algebraMap K F (R.coeff J)) ≤ _
      rw [FinitePlace.apply_algebraMap w (w.under K)]
      exact pow_le_pow_left₀ (apply_nonneg _ _)
        (le_ciSup (Finsupp.bddAbove_range_apply R.coeff (w.under K).1) J) _
    rw [one_pow, one_mul, mul_pow, ← Real.exp_nat_mul]
    refine mul_le_mul hsup (le_of_eq ?_) (Real.exp_pos _).le (pow_nonneg hA0 _)
    congr 1
    ring

/-! ### The product formula -/

omit [NumberField K] in
/-- A finite product of exponentials is the exponential of the finite sum. -/
private theorem finprod_exp {α : Type*} {g : α → ℝ} (hg : (Function.support g).Finite) :
    ∏ᶠ a, Real.exp (g a) = Real.exp (∑ᶠ a, g a) := by
  classical
  rw [finsum_eq_sum_of_support_subset g (s := hg.toFinset) (by simp),
    finprod_eq_prod_of_mulSupport_subset _ (s := hg.toFinset) fun a ha ↦ by
      rw [Set.Finite.coe_toFinset]
      intro h
      exact ha (by simp [h]),
    Real.exp_sum]

/-- **EF13 (14.10)–(14.17) and the product formula**, for exponents `c_h` depending on the block,
with `c_{h,iv} ≤ γ_v`, `γ_{v₀} = 0` and `Σ_v γ_v ≤ 1` (EF13's (8.4) for `γ_v = max_i c_{iv}`).
Let `x_h ∈ F^N` (`N = C(n, p)`) satisfy the local bounds of (14.15), `P` the polynomial of
Prop. 13.6 with (i), (ii) for the order `I`, and `P_I(x) ≠ 0`. Then, with
`A_v = max_J |d^{(v)}_{I,J}(a_P)|_v`,
`1 ≤ (∏_v A_v) (2^{N Σ r} G^{Σ r})^{[K:ℚ]} e^{[K:ℚ] Λ m (10 n ε - δ/(nN))}`. -/
theorem one_le_evalBound [NumberField F] (hp : 1 ≤ p) (hpn : p < Fintype.card ι)
    {c : κ → FormExponent K ι} (hc0 : ∀ h v, ∑ i, (c h).vec v i = 0)
    {γ : InfinitePlace K ⊕ FinitePlace K → ℝ} (hγc : ∀ h v i, (c h).vec v i ≤ γ v)
    (hγ0 : ∀ v, 0 ≤ γ v) (hγs : (Function.support fun v : FinitePlace K ↦ γ (.inr v)).Finite)
    (hγ : (∑ v, γ (.inl v)) + ∑ᶠ v, γ (.inr v) ≤ 1) {v₀ : FinitePlace K}
    (hL : L.fin v₀ = 1) (hγ₀ : γ (.inr v₀) = 0) (hr : ∀ h, 0 < r h) (hP : IsMultiHomogeneous r P)
    (I : κ × Set.powersetCard ι p →₀ ℕ) (hQ : ∀ h, 0 < Q h) {G δ : ℝ} (hΛ : 0 ≤ Λ)
    (hε : 0 ≤ ε) (hG : 1 ≤ G)
    (ht : ∀ h, Λ ≤ r h * Real.log (Q h) ∧ r h * Real.log (Q h) ≤ (1 + ε) * Λ)
    (e : κ → Set.powersetCard ι p → ℝ) (he : ∀ h s, |e h s| ≤ Fintype.card ι)
    (hPi : ∀ v J, 4 * Fintype.card κ * Fintype.card ι * ε * γ v <
        blockAvg r J (fun h s ↦ ((c h).exteriorPower p).vec v s) →
      (blockSubst ((L.mat v).compound p)⁻¹ (hasseDeriv I P)).coeff J = 0)
    (hPii : ∀ J, -(Fintype.card κ * δ / (Fintype.card ι * Fintype.card (Set.powersetCard ι p))) +
        4 * Fintype.card κ * Fintype.card ι * ε < blockAvg r J e → (hasseDeriv I P).coeff J = 0)
    (y : κ → Set.powersetCard ι p → F)
    (harch : ∀ h (w : InfinitePlace F) s,
      w ((((L.arch (w.comap (algebraMap K F))).compound p).map (algebraMap K F) *ᵥ y h) s) ≤
        G * Q h ^ (((c h).exteriorPower p).arch (w.comap (algebraMap K F)) s * finrank ℚ K /
          (w.comap (algebraMap K F)).mult))
    (hfin : ∀ h (w : FinitePlace F), w.under K ≠ v₀ → ∀ s,
      w ((((L.fin (w.under K)).compound p).map (algebraMap K F) *ᵥ y h) s) ≤
        (Q h ^ (((c h).exteriorPower p).fin (w.under K) s * finrank ℚ K)) ^ w.localDegree K)
    (hv₀ : ∀ h (w : FinitePlace F), w.under K = v₀ → ∀ s,
      w (y h s) ≤ (Q h ^ (e h s * finrank ℚ K)) ^ w.localDegree K)
    (hne : eval (fun t ↦ y t.1 t.2) (map (algebraMap K F) (hasseDeriv I P)) ≠ 0) :
    1 ≤ ((∏ v : InfinitePlace K,
        (⨆ J, v ((blockSubst ((L.arch v).compound p)⁻¹ (hasseDeriv I P)).coeff J)) ^ v.mult) *
      ∏ᶠ v : FinitePlace K,
        ⨆ J, v ((blockSubst ((L.fin v).compound p)⁻¹ (hasseDeriv I P)).coeff J)) *
      (2 ^ (Fintype.card (Set.powersetCard ι p) * ∑ h, r h) * G ^ (∑ h, r h)) ^ finrank ℚ K *
      Real.exp (finrank ℚ K * Λ * (Fintype.card κ * (10 * Fintype.card ι * ε -
        δ / (Fintype.card ι * Fintype.card (Set.powersetCard ι p))))) := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hpn)
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  set m : ℝ := (Fintype.card κ : ℝ) with hm_def
  set N : ℝ := (Fintype.card (Set.powersetCard ι p) : ℝ) with hN_def
  set d : ℝ := (finrank ℚ K : ℝ) with hd_def
  set D := ∑ h, r h
  set φ := algebraMap K F
  set x := eval (fun t ↦ y t.1 t.2) (map φ (hasseDeriv I P))
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set Aa : InfinitePlace K → ℝ :=
    fun v ↦ ⨆ J, v ((blockSubst ((L.arch v).compound p)⁻¹ (hasseDeriv I P)).coeff J) with hAa
  set Af : FinitePlace K → ℝ :=
    fun v ↦ ⨆ J, v ((blockSubst ((L.fin v).compound p)⁻¹ (hasseDeriv I P)).coeff J) with hAf
  set γa : InfinitePlace K → ℝ := fun v ↦ γ (.inl v) with hγa
  set γf : FinitePlace K → ℝ := fun v ↦ γ (.inr v) with hγf
  set C : ℝ := 2 ^ (Fintype.card (Set.powersetCard ι p) * D) * G ^ D with hC
  set ga : InfinitePlace K → ℝ :=
    fun v ↦ C * Aa v * Real.exp (d / v.mult * Λ * (5 * m * n * ε * γa v)) with hga
  set ψ : FinitePlace K → ℝ := fun v ↦ 5 * m * n * ε * γf v +
    if v = v₀ then -(m * δ / (n * N)) + 5 * m * n * ε else 0 with hψ
  set gf : FinitePlace K → ℝ := fun v ↦ Af v * Real.exp (d * Λ * ψ v) with hgf
  have hγa0 : ∀ v, 0 ≤ γa v := fun v ↦ hγ0 _
  have hγf0 : ∀ v, 0 ≤ γf v := fun v ↦ hγ0 _
  have hAa0 : ∀ v, 0 ≤ Aa v := fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
  have hAf0 : ∀ v, 0 ≤ Af v := fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
  have hC0 : 0 ≤ C := by positivity
  -- the local bounds
  have hloca : ∀ w : InfinitePlace F, w x ≤ ga (w.comap φ) := by
    intro w
    set v := w.comap φ
    have h := apply_eval_le_arch (L := L) (v := v) hr hP I hQ (T := 4 * m * n * ε * γa v)
      (F₀ := n * γa v) hΛ hε (mul_nonneg (Nat.cast_nonneg _) (hγa0 v)) hG ht rfl
      (fun h s ↦ ((c h).exteriorPower p).arch v s)
      (fun h s ↦ (c h).abs_exteriorPower_vec_le_of_le (v := .inl v) hp hpn (hc0 h _) (hγc h _) s)
      (fun J hJ ↦ hPi (Sum.inl v) J hJ) y (fun h s ↦ harch h w s)
    simp only [← hm_def, ← hd_def] at h
    refine h.trans (le_of_eq ?_)
    rw [show 4 * m * n * ε * γa v + ε * m * (n * γa v) = 5 * m * n * ε * γa v by ring]
    simp only [hga, hC]
    ring
  have hlocf : ∀ w : FinitePlace F, w x ≤ gf (w.under K) ^ w.localDegree K := by
    intro w
    by_cases hw : w.under K = v₀
    · have hB : (L.fin v₀).compound p = 1 := by rw [hL, compound_one]
      have h := apply_eval_le_fin (B := (L.fin v₀).compound p)
        (det_compound_ne_zero p (L.fin_det_ne_zero v₀)) hr hP I hQ
        (T := -(m * δ / (n * N)) + 4 * m * n * ε) (F₀ := n) hΛ hε hn0 ht hw e he
        (fun J hJ ↦ by rw [hB, inv_one, blockSubst_one]; exact hPii J hJ) y
        (fun h s ↦ by
          rw [hB, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
          exact hv₀ h w hw s)
      have hγv₀ : γf v₀ = 0 := hγ₀
      have hgv₀ : gf v₀ = Af v₀ *
          Real.exp (d * Λ * (-(m * δ / (n * N)) + 4 * m * n * ε + ε * m * n)) := by
        simp only [hgf, hψ, hγv₀, ↓reduceIte]
        congr 3
        ring
      refine h.trans (le_of_eq ?_)
      rw [hw, hgv₀]
    · set v := w.under K
      have hf : ∀ h s, |((c h).exteriorPower p).fin v s| ≤ n * γf v := fun h s ↦
        (c h).abs_exteriorPower_vec_le_of_le (v := .inr v) hp hpn (hc0 h _) (hγc h _) s
      have h := apply_eval_le_fin (B := (L.fin v).compound p)
        (det_compound_ne_zero p (L.fin_det_ne_zero v)) hr hP I hQ
        (T := 4 * m * n * ε * γf v) (F₀ := n * γf v) hΛ hε (mul_nonneg hn0 (hγf0 v)) ht rfl
        (fun h s ↦ ((c h).exteriorPower p).fin v s) hf (fun J hJ ↦ hPi (Sum.inr v) J hJ) y
        (fun h s ↦ hfin h w hw s)
      have hgv : gf v = Af v * Real.exp (d * Λ * (4 * m * n * ε * γf v + ε * m * (n * γf v))) := by
        simp only [hgf, hψ, hw, ↓reduceIte, add_zero]
        congr 3
        ring
      refine h.trans (le_of_eq ?_)
      rw [hgv]
  -- the finite supports
  have hΔ : hasseDeriv I P ≠ 0 := fun h ↦ hne (by simp [x, h])
  have hQne : ∀ B ∈ L.matSet, blockSubst (B.compound p)⁻¹ (hasseDeriv I P) ≠ 0 := by
    intro B hB h
    have hdet : (B.compound p).det ≠ 0 := det_compound_ne_zero p (det_ne_zero_of_mem_matSet hB)
    have hMA : (B.compound p)⁻¹ * B.compound p = 1 :=
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
    refine hΔ ?_
    rw [← blockSubst_blockSubst hMA (hasseDeriv I P), h, map_zero]
  have hAfs : Af.HasFiniteMulSupport := by
    refine (L.matSet.finite_toSet.biUnion fun B hB ↦
      hasFiniteMulSupport_iSup_coeff (hQne B hB)).subset fun v hv ↦ ?_
    refine Set.mem_biUnion (x := L.fin v) (L.fin_mem_matSet v) ?_
    rw [Function.mem_mulSupport] at hv ⊢
    exact hv
  have hγfs : (Function.support γf).Finite := hγs
  have hψs : (Function.support (fun v ↦ d * Λ * ψ v)).Finite :=
    (hγfs.union (Set.finite_singleton v₀)).subset fun v hv ↦ by
      by_contra hcon
      simp only [Set.mem_union, Function.mem_support, Set.mem_singleton_iff, not_or,
        not_not] at hcon
      exact hv (by simp [hψ, hcon.1, hcon.2])
  have hEs : (fun v ↦ Real.exp (d * Λ * ψ v)).HasFiniteMulSupport :=
    hψs.subset fun v hv h ↦ hv (by
      change Real.exp (d * Λ * ψ v) = 1
      rw [show d * Λ * ψ v = 0 from h, Real.exp_zero])
  have hgfs : gf.HasFiniteMulSupport := Function.HasFiniteMulSupport.mul hAfs hEs
  have hga0 : ∀ v, 0 ≤ ga v := fun v ↦ by have := hAa0 v; positivity
  have hgf0 : ∀ v, 0 ≤ gf v := fun v ↦ by have := hAf0 v; positivity
  -- the product formula
  have hpf := NumberField.prod_abs_eq_one hne
  have hk : 0 < finrank K F := Module.finrank_pos
  have harch_le : ∏ w : InfinitePlace F, w x ^ w.mult ≤ (∏ v, ga v ^ v.mult) ^ finrank K F := by
    rw [← prod_infinitePlace_pow_mult_eq ga (fun w ↦ ga (w.comap φ)) fun _ ↦ rfl]
    exact prod_le_prod₀ (fun w _ ↦ pow_nonneg (apply_nonneg _ _) _)
      fun w _ ↦ pow_le_pow_left₀ (apply_nonneg _ _) (hloca w) _
  have hfin_le : ∏ᶠ w : FinitePlace F, w x ≤ (∏ᶠ v, gf v) ^ finrank K F := by
    rw [← FinitePlace.finprod_under_pow_localDegree (F := F) gf hgfs]
    exact Twist.finprod_le_finprod_of_nonneg (FinitePlace.hasFiniteMulSupport hne)
      (FinitePlace.hasFiniteMulSupport_comp_under hgfs _) (fun w ↦ apply_nonneg _ _) hlocf
  have hX : 1 ≤ (∏ v, ga v ^ v.mult) * ∏ᶠ v, gf v := by
    refine not_lt.mp fun hlt ↦ ?_
    have h0 : 0 ≤ (∏ v, ga v ^ v.mult) * ∏ᶠ v, gf v :=
      mul_nonneg (prod_nonneg fun v _ ↦ pow_nonneg (hga0 v) _) (finprod_nonneg hgf0)
    have h1 := pow_lt_one₀ h0 hlt hk.ne'
    rw [mul_pow] at h1
    have h2 := mul_le_mul harch_le hfin_le (finprod_nonneg fun w ↦ apply_nonneg _ _)
      (pow_nonneg (prod_nonneg fun v _ ↦ pow_nonneg (hga0 v) _) _)
    linarith
  -- the two products
  have hga_eq : ∏ v, ga v ^ v.mult = (∏ v, Aa v ^ v.mult) * C ^ finrank ℚ K *
      Real.exp (d * Λ * (5 * m * n * ε * ∑ v, γa v)) := by
    have hexp : ∀ v : InfinitePlace K,
        Real.exp (d / v.mult * Λ * (5 * m * n * ε * γa v)) ^ v.mult =
          Real.exp (d * Λ * (5 * m * n * ε * γa v)) := fun v ↦ by
      rw [← Real.exp_nat_mul]
      congr 1
      have : (v.mult : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr v.mult_ne_zero
      field_simp
    simp only [hga, mul_pow, prod_mul_distrib]
    rw [prod_congr rfl fun v _ ↦ hexp v, ← Real.exp_sum, prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, mul_sum, mul_sum]
    ring
  have hgf_eq : ∏ᶠ v, gf v = (∏ᶠ v, Af v) *
      Real.exp (d * Λ * (5 * m * n * ε * (∑ᶠ v, γf v) + (-(m * δ / (n * N)) + 5 * m * n * ε))) := by
    rw [finprod_mul_distrib hAfs hEs, finprod_exp hψs]
    congr 2
    rw [← mul_finsum, show (fun v ↦ ψ v) = (fun v ↦ 5 * m * n * ε * γf v +
      (if v = v₀ then -(m * δ / (n * N)) + 5 * m * n * ε else 0)) from rfl,
      finsum_add_distrib (hγfs.subset fun v hv h ↦ hv (by simp [h]))
        ((Set.finite_singleton v₀).subset fun v hv ↦ by
          by_contra h
          exact hv (by simp [show v ≠ v₀ from h])),
      ← mul_finsum, finsum_eq_single (fun v ↦ if v = v₀ then -(m * δ / (n * N)) +
        5 * m * n * ε else 0) v₀ fun v hv ↦ by simp [hv]]
    simp
  refine hX.trans ?_
  rw [hga_eq, hgf_eq]
  have hsum : (∑ v, γa v) + ∑ᶠ v, γf v ≤ 1 := hγ
  have hexp : Real.exp (d * Λ * (5 * m * n * ε * ∑ v, γa v)) *
      Real.exp (d * Λ * (5 * m * n * ε * (∑ᶠ v, γf v) + (-(m * δ / (n * N)) + 5 * m * n * ε))) ≤
      Real.exp (d * Λ * (m * (10 * n * ε - δ / (n * N)))) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h5 : 0 ≤ d * Λ * (5 * m * n * ε) := by positivity
    have h6 := mul_le_mul_of_nonneg_left hsum h5
    have e1 : d * Λ * (5 * m * n * ε * ∑ v, γa v) + d * Λ * (5 * m * n * ε * (∑ᶠ v, γf v) +
        (-(m * δ / (n * N)) + 5 * m * n * ε)) = d * Λ * (5 * m * n * ε) *
          ((∑ v, γa v) + ∑ᶠ v, γf v) + d * Λ * (-(m * δ / (n * N)) + 5 * m * n * ε) := by ring
    have e2 : d * Λ * (m * (10 * n * ε - δ / (n * N))) = d * Λ * (5 * m * n * ε) * 1 +
        d * Λ * (-(m * δ / (n * N)) + 5 * m * n * ε) := by ring
    rw [e1, e2]
    linarith
  have hP0 : 0 ≤ (∏ v, Aa v ^ v.mult) * ∏ᶠ v, Af v * C ^ finrank ℚ K :=
    mul_nonneg (prod_nonneg fun v _ ↦ pow_nonneg (hAa0 v) _)
      (finprod_nonneg fun v ↦ mul_nonneg (hAf0 v) (pow_nonneg hC0 _))
  calc (∏ v, Aa v ^ v.mult) * C ^ finrank ℚ K * Real.exp (d * Λ * (5 * m * n * ε * ∑ v, γa v)) *
        ((∏ᶠ v, Af v) * Real.exp (d * Λ * (5 * m * n * ε * (∑ᶠ v, γf v) +
          (-(m * δ / (n * N)) + 5 * m * n * ε))))
      = ((∏ v, Aa v ^ v.mult) * (∏ᶠ v, Af v)) * C ^ finrank ℚ K *
          (Real.exp (d * Λ * (5 * m * n * ε * ∑ v, γa v)) *
            Real.exp (d * Λ * (5 * m * n * ε * (∑ᶠ v, γf v) +
              (-(m * δ / (n * N)) + 5 * m * n * ε)))) := by ring
    _ ≤ ((∏ v, Aa v ^ v.mult) * (∏ᶠ v, Af v)) * C ^ finrank ℚ K *
          Real.exp (d * Λ * (m * (10 * n * ε - δ / (n * N)))) := by
        refine mul_le_mul_of_nonneg_left hexp (mul_nonneg (mul_nonneg
          (prod_nonneg fun v _ ↦ pow_nonneg (hAa0 v) _) (finprod_nonneg hAf0))
          (pow_nonneg hC0 _))

end FormSystem

end NumberField

end
end IntervalSource21
