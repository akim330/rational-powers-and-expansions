import Proofs.NumberTheory.EFFamily
import Proofs.NumberTheory.EFDomains
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Adapted for Lean 4.36 from rwst/Subspace-Theorems at commit
30cdebcd87e4d990b3f08e1b3828b3bda7883c06. See Subspace-LICENSE.txt.
The original copyright and authorship are recorded at each source
boundary. The port groups imports and uses individual Lean sections.
Only the approximation-domain part of FormSystemFamily is needed.
-/

-- Upstream file QuantitativeSubspace/FormDomainSystem.lean
section IntervalSource131
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






-- Used only inside proofs.




/-!
# The interval result for approximation domains

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, §5: (5.1)–(5.10), Lemmas 5.1, 5.2 and Theorem 3.3.

An approximation domain of Layer 6.1 (`NumberField.approxDomain`) is given by forms `L_i^{(v)}` on
`Kⁱ` at the infinite places and at the places of `Sfin`, exponents `c_iv` and a level `Q`:
`|L_i^{(v)}(x)|_v ≤ Q ^ {c_iv}` there, and integrality elsewhere. EF13 (5.1)–(5.3) turn this into
a system in the sense of EF13 §2: the forms of `L` at the places of `S`, the coordinates
`X_1, …, X_n` elsewhere, and the centered exponents

```text
c'_iv = (c_iv - (1/n) Σ_j c_jv) · mult v / κ   (v infinite),
c'_iv = (c_iv - (1/n) Σ_j c_jv) / κ            (v ∈ Sfin),       c'_iv = 0 elsewhere,
```

which sum to `0` at every place (EF13 (2.8)). For `κ` at least the spread
`M = approxSupWeight - approxWeight / n = Σ_v mult v · max_i (c_iv - (1/n) Σ_j c_jv)` they satisfy
EF13 (2.9) (`domainExponent_sup_le_spread`; `M ≤ 2 · absolute weight`,
`domainExponent_sup_le`). Lemma 5.1: at the level `Q' = Q ^ {κ / [K : ℚ]}`, a nonzero point of
the domain at level `Q` has `H_{L,c',Q'}(x) ≤ Q ^ {W / (n [K : ℚ])}`, `W` the weight of `c`
(`absMulHeight_domainSystem_le`).

Theorem 2.3 for this system (`NumberField.FormSystem.exists_intervals_cover`) is then an interval
result for the domains, in the shape of Layer 6.1's
`NumberField.exists_forall_mem_interval_approxDomain`, which Q0.3's assembly
(`NumberField.exists_finset_submodule_of_forall_interval`) takes: with `κ = 2A ≥ M`, the level
`Q' = Q ^ {2A / [K : ℚ]}` and `δ' = ε / 4nA`, a point of the domain has
`H_{L,c',Q'}(x) ≤ Q'^{-2δ'} ≤ Δ_L^{1/n} Q'^{-δ'}` above a threshold linear in the height of the
forms, and an interval `[b, b^{ω₀})` of `Q'` is an interval `[t, ω₀ t)` of `log Q` (EF13
Lemma 5.2).

## Main definitions

* `NumberField.domainMatrix`: the matrix of the forms of `L` at a place, reindexed by
  `ι ≃ Fin n`.
* `NumberField.domainSystem`: the system of EF13 (5.1)–(5.3), a `FormSystem K (Fin n)`.
* `NumberField.domainExponent`: the centered exponents `c'`.
* `NumberField.domainDelta`, `NumberField.domainThreshold`: `δ' = ε / 4nA` and the threshold.
* `NumberField.domainComap`: the points of `Kⁱ` in a subspace of `Ωⁿ`.

## Main results

* `NumberField.domainExponent_sum`: EF13 (2.8) in sum, `Σ_v Σ_i c'_iv = 0`.
* `NumberField.domainExponent_sup_le_spread`: EF13 (5.5), `Σ_v max_i c'_iv ≤ M / κ`, `M` the
  spread; `NumberField.domainExponent_sup_le`: the cruder `≤ 2 A / κ`, `A` the absolute weight.
* `NumberField.absMulHeight_domainSystem_le`: **EF13 Lemma 5.1** for approximation domains.
* `NumberField.card_forms_domainSystem_le`: EF13 (5.6), at most `s + n` distinct forms.
* `NumberField.log_absFormHeight_domainSystem_le`: EF13 (5.10),
  `log H_L ≤ log n! + n · formLogHeight / [K : ℚ]`.
* `NumberField.exists_forall_mem_interval_approxDomain_ef`: **EF13 Theorem 3.3** for approximation
  domains: one proper subspace and `intervalCount n (s + n) δ'` intervals of ratio
  `cutRatio (s + n) δ'`.

## Implementation notes

⚠ **The level, not the height of the point.** EF13 take `Q = H(x) ^ {1 + ε/n}` for a solution of
their system (3.7), which involves `‖x‖_v`. The approximation domain has no `‖x‖_v` and asks for
integrality off `S`, so Lemma 5.1 holds at any level `Q`, with the coordinates contributing at
most `1` off `S`.

⚠ **The forms are indexed by `Fin n`**, as Theorem 2.3 needs (its quotient systems live on
`Fin (n - k)`); `ι ≃ Fin n` transports the domain.

⚠ **The exceptional subspace is taken over `AlgebraicClosure K`**, where Theorem 2.3
lives; its `K`-points are a proper subspace of `Kⁱ` (`domainComap_ne_top`).

This is milestone Q4.2a–c of `QuantitativeSubspace/README.md`.
-/



open Finset Module Matrix

namespace NumberField

variable {K : Type} [Field K] {ι : Type*} [Fintype ι] {n : ℕ}

/-! ### The system -/

section System

variable [DecidableEq ι] (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (e : ι ≃ Fin n)

/-- **The forms of an approximation domain at a place**, reindexed by `ι ≃ Fin n`: the row `i` is
the coefficient vector of `L_{e⁻¹ i}^{(v)}`. -/
noncomputable def domainMatrix (v : AbsoluteValue K ℝ) : Matrix (Fin n) (Fin n) K :=
  (formMatrix L v).reindex e e

theorem domainMatrix_apply (v : AbsoluteValue K ℝ) (i j : Fin n) :
    domainMatrix L e v i j = L v (e.symm i) (Pi.single (e.symm j) 1) := by
  rw [domainMatrix, reindex_apply, submatrix_apply, formMatrix_apply]

theorem domainMatrix_mulVec (v : AbsoluteValue K ℝ) (x : ι → K) :
    domainMatrix L e v *ᵥ (x ∘ e.symm) = fun i ↦ L v (e.symm i) x := by
  rw [domainMatrix, reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc,
    Equiv.symm_comp_self, Function.comp_id, formMatrix, LinearMap.toMatrix'_mulVec]
  rfl

theorem det_domainMatrix_ne_zero {v : AbsoluteValue K ℝ} (hL : LinearIndependent K (L v)) :
    (domainMatrix L e v).det ≠ 0 := by
  rw [domainMatrix, det_reindex_self]
  exact (isUnit_det_formMatrix hL).ne_zero

variable [NumberField K] (Sfin : Finset (FinitePlace K))

open scoped Classical in
/-- **The system of an approximation domain** (EF13 (5.1)–(5.3)): the forms of `L` at the
infinite places and at the places of `Sfin`, the coordinates at the other finite places. -/
noncomputable def domainSystem (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) : FormSystem K (Fin n) where
  arch w := domainMatrix L e w.1
  arch_det_ne_zero w := det_domainMatrix_ne_zero L e (hLInf w)
  fin v := if v ∈ Sfin then domainMatrix L e v.1 else 1
  fin_det_ne_zero v := by
    split_ifs with hv
    · exact det_domainMatrix_ne_zero L e (hLFin v hv)
    · simp
  finite_range_fin := by
    refine (((Sfin.image fun v ↦ domainMatrix L e v.1) ∪ {1} : Finset _).finite_toSet).subset ?_
    rintro _ ⟨v, rfl⟩
    by_cases hv : v ∈ Sfin
    · simp only [hv, ite_true, coe_union, coe_image, coe_singleton, Set.mem_union,
        Set.mem_image, mem_coe]
      exact Or.inl ⟨v, hv, rfl⟩
    · simp [hv]

end System

/-- A finite place has local degree `1` over its own field. -/
theorem FinitePlace.localDegree_self [NumberField K] (v : FinitePlace K) : v.localDegree K = 1 := by
  have h := FinitePlace.sum_localDegree (F := K) v
  rw [finrank_self] at h
  have hv : v ∈ FinitePlace.placesOverFinset K v := by
    rw [FinitePlace.mem_placesOverFinset]
    exact ⟨by ext x; rfl⟩
  have h1 := single_le_sum (f := fun w : FinitePlace K ↦ w.localDegree K)
    (fun w _ ↦ Nat.zero_le _) hv
  have h0 := v.localDegree_pos (K := K)
  omega

/-! ### The exponents -/

section Exponent

/-- The values centered at their mean sum to `0`. -/
theorem sum_sub_mean (a : ι → ℝ) (e : ι ≃ Fin n) :
    ∑ i : Fin n, (a (e.symm i) - (∑ j, a j) / n) = 0 := by
  rw [sum_sub_distrib, e.symm.sum_comp a, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [← e.symm.sum_comp a]; simp
  · field_simp
    ring

/-- A value centered at the mean is at most twice the `ℓ¹` norm. -/
theorem iSup_sub_mean_mul_le (a : ι → ℝ) (e : ι ≃ Fin n) {t : ℝ} (ht : 0 ≤ t) :
    ⨆ i : Fin n, (a (e.symm i) - (∑ j, a j) / n) * t ≤ 2 * t * ∑ j, |a j| := by
  have hS : 0 ≤ ∑ j, |a j| := sum_nonneg fun j _ ↦ abs_nonneg _
  refine Real.iSup_le (fun i ↦ ?_) (by positivity)
  have h1 : |a (e.symm i)| ≤ ∑ j, |a j| :=
    single_le_sum (f := fun j ↦ |a j|) (fun j _ ↦ abs_nonneg _) (mem_univ _)
  have h2 : |(∑ j, a j) / n| ≤ ∑ j, |a j| := by
    rw [abs_div, Nat.abs_cast]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hS
    · refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hS ?_
      calc |∑ j, a j| ≤ ∑ j, |a j| := abs_sum_le_sum_abs _ _
        _ ≤ (∑ j, |a j|) * n := le_mul_of_one_le_right hS (Nat.one_le_cast.2 hn)
  calc (a (e.symm i) - (∑ j, a j) / n) * t ≤ |a (e.symm i) - (∑ j, a j) / n| * t :=
        mul_le_mul_of_nonneg_right (le_abs_self _) ht
    _ ≤ (|a (e.symm i)| + |(∑ j, a j) / n|) * t := by gcongr; exact abs_sub _ _
    _ ≤ 2 * t * ∑ j, |a j| := by nlinarith

/-- A value centered at the mean is at most the largest value centered at the mean. -/
theorem iSup_sub_mean_mul_le_iSup [Nonempty ι] (a : ι → ℝ) (e : ι ≃ Fin n) {t : ℝ}
    (ht : 0 ≤ t) :
    ⨆ i : Fin n, (a (e.symm i) - (∑ j, a j) / n) * t ≤ ((⨆ j, a j) - (∑ j, a j) / n) * t := by
  have : Nonempty (Fin n) := ⟨e (Classical.arbitrary ι)⟩
  exact ciSup_le fun i ↦ mul_le_mul_of_nonneg_right
    (sub_le_sub_right (le_ciSup (Set.finite_range a).bddAbove _) _) ht

variable [NumberField K] (Sfin : Finset (FinitePlace K)) (c : AbsoluteValue K ℝ → ι → ℝ)
  (e : ι ≃ Fin n) (κ : ℝ)

open scoped Classical in
/-- **The centered exponents** of EF13 (5.2), in the normalization of `FormExponent`: at a place
`v` of `S`, `(c_iv - (1/n) Σ_j c_jv) / κ`, times `mult v` at an infinite place; `0` elsewhere. -/
noncomputable def domainExponent : FormExponent K (Fin n) where
  arch w i := (c w.1 (e.symm i) - (∑ j, c w.1 j) / n) * w.mult / κ
  fin v i := if v ∈ Sfin then (c v.1 (e.symm i) - (∑ j, c v.1 j) / n) / κ else 0
  finite_setOf_fin_ne_zero := Sfin.finite_toSet.subset fun v hv ↦ by
    by_contra h
    rw [Finset.mem_coe] at h
    exact hv (funext fun i ↦ by simp [h])

/-- **EF13 (2.8) in sum**: the centered exponents sum to `0`. -/
theorem domainExponent_sum : (domainExponent Sfin c e κ).sum = 0 := by
  classical
  have harch : ∀ w : InfinitePlace K, ∑ i, (domainExponent Sfin c e κ).arch w i = 0 := by
    intro w
    simp only [domainExponent, ← sum_div, ← sum_mul, sum_sub_mean, zero_mul, zero_div]
  have hfin : ∀ v : FinitePlace K, ∑ i, (domainExponent Sfin c e κ).fin v i = 0 := by
    intro v
    by_cases hv : v ∈ Sfin
    · simp only [domainExponent, hv, ite_true, ← sum_div, sum_sub_mean, zero_div]
    · simp [domainExponent, hv]
  simp [FormExponent.sum, harch, hfin]

/-- **EF13 (5.5)**: the largest centered exponents sum to at most `2 A / κ`, `A` the absolute
weight of `c`. -/
theorem domainExponent_sup_le (hκ : 0 < κ) :
    (∑ w, ⨆ i, (domainExponent Sfin c e κ).arch w i) +
        ∑ᶠ v, ⨆ i, (domainExponent Sfin c e κ).fin v i ≤
      2 * approxAbsWeight Sfin c / κ := by
  classical
  have harch : ∀ w : InfinitePlace K, ⨆ i, (domainExponent Sfin c e κ).arch w i ≤
      2 * (w.mult * ∑ j, |c w.1 j|) / κ := by
    intro w
    have h := iSup_sub_mean_mul_le (c w.1) e (t := w.mult / κ) (by positivity)
    simp only [domainExponent, mul_div_assoc]
    refine h.trans_eq ?_
    ring
  have hfin : ∀ v ∈ Sfin, ⨆ i, (domainExponent Sfin c e κ).fin v i ≤
      2 * (∑ j, |c v.1 j|) / κ := by
    intro v hv
    have h := iSup_sub_mean_mul_le (c v.1) e (t := κ⁻¹) (by positivity)
    simp only [domainExponent, hv, ite_true, div_eq_mul_inv]
    refine h.trans_eq ?_
    ring
  have hsupp : (fun v ↦ ⨆ i, (domainExponent Sfin c e κ).fin v i).support ⊆ Sfin := by
    intro v hv
    by_contra h
    rw [Finset.mem_coe] at h
    exact hv (by simp [domainExponent, h])
  rw [finsum_eq_sum_of_support_subset _ hsupp, approxAbsWeight, mul_add, add_div, mul_sum,
    mul_sum, sum_div, sum_div]
  exact add_le_add (sum_le_sum fun w _ ↦ harch w) (sum_le_sum fun v hv ↦ hfin v hv)

/-- **EF13 (5.5), sharp**: the largest centered exponents sum to at most `M / κ`, with
`M = approxSupWeight - approxWeight / n` the spread `∑_v mult v · max_i (c_iv - (1/n) ∑_j c_jv)`.
EF13 take `κ = M`; for the exponents of a normalized system `M ≍ [E : K]`, while the absolute
weight is `≍ n [E : K]`. -/
theorem domainExponent_sup_le_spread [Nonempty ι] (hκ : 0 < κ) :
    (∑ w, ⨆ i, (domainExponent Sfin c e κ).arch w i) +
        ∑ᶠ v, ⨆ i, (domainExponent Sfin c e κ).fin v i ≤
      (approxSupWeight Sfin c - approxWeight Sfin c / n) / κ := by
  classical
  have harch : ∀ w : InfinitePlace K, ⨆ i, (domainExponent Sfin c e κ).arch w i ≤
      ((⨆ j, c w.1 j) - (∑ j, c w.1 j) / n) * (w.mult / κ) := by
    intro w
    have h := iSup_sub_mean_mul_le_iSup (c w.1) e (t := w.mult / κ) (by positivity)
    simp only [domainExponent, mul_div_assoc]
    exact h
  have hfin : ∀ v ∈ Sfin, ⨆ i, (domainExponent Sfin c e κ).fin v i ≤
      ((⨆ j, c v.1 j) - (∑ j, c v.1 j) / n) * κ⁻¹ := by
    intro v hv
    have h := iSup_sub_mean_mul_le_iSup (c v.1) e (t := κ⁻¹) (by positivity)
    simp only [domainExponent, hv, ite_true, div_eq_mul_inv]
    exact h
  have hsupp : (fun v ↦ ⨆ i, (domainExponent Sfin c e κ).fin v i).support ⊆ Sfin := by
    intro v hv
    by_contra h
    rw [Finset.mem_coe] at h
    exact hv (by simp [domainExponent, h])
  have hM : approxSupWeight Sfin c - approxWeight Sfin c / n =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * ((⨆ j, c w.1 j) - (∑ j, c w.1 j) / n) +
        ∑ v ∈ Sfin, ((⨆ j, c v.1 j) - (∑ j, c v.1 j) / n) := by
    rw [approxSupWeight, approxWeight]
    simp only [mul_sub, sum_sub_distrib, add_div, sum_div, mul_div_assoc]
    ring
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  refine (add_le_add (sum_le_sum fun w _ ↦ harch w) (sum_le_sum fun v hv ↦ hfin v hv)).trans_eq ?_
  rw [hM, div_eq_inv_mul, mul_add, mul_sum, mul_sum]
  congr 1 <;> exact sum_congr rfl fun _ _ ↦ by ring

end Exponent

/-! ### EF13 Lemma 5.1 -/

section Lemma51

variable [NumberField K] {Sfin : Finset (FinitePlace K)} {c : AbsoluteValue K ℝ → ι → ℝ}
  (e : ι ≃ Fin n) {κ Q : ℝ}

variable (K κ) in
/-- The level `Q ^ {κ / [K : ℚ]}` of the twisted height for the domain at level `Q`. -/
theorem domainLevel_pos (hQ : 0 < Q) : 0 < Q ^ (κ / finrank ℚ K) := Real.rpow_pos_of_pos hQ _

/-- At an infinite place the weight of the centered exponents at the level `Q ^ {κ / [K : ℚ]}`
is `Q ^ {c_iv - (1/n) Σ_j c_jv}`. -/
theorem domainExponent_weight_arch (hκ : 0 < κ) (hQ : 0 < Q) (w : InfinitePlace K) (i : Fin n) :
    ((domainExponent Sfin c e κ).weight (domainLevel_pos K κ hQ)).arch w i =
      Q ^ (c w.1 (e.symm i) - (∑ j, c w.1 j) / n) := by
  have hm : (w.mult : ℝ) ≠ 0 := by exact_mod_cast w.mult_pos.ne'
  have hd : (finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  change (Q ^ (κ / finrank ℚ K)) ^ ((c w.1 (e.symm i) - (∑ j, c w.1 j) / n) * w.mult / κ *
    finrank ℚ K / w.mult) = _
  rw [← Real.rpow_mul hQ.le]
  congr 1
  field_simp

/-- At a finite place of `Sfin` the weight is `Q ^ {c_iv - (1/n) Σ_j c_jv}`. -/
theorem domainExponent_weight_fin_of_mem (hκ : 0 < κ) (hQ : 0 < Q) {v : FinitePlace K}
    (hv : v ∈ Sfin) (i : Fin n) :
    ((domainExponent Sfin c e κ).weight (domainLevel_pos K κ hQ)).fin v i =
      Q ^ (c v.1 (e.symm i) - (∑ j, c v.1 j) / n) := by
  classical
  have hd : (finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  change (Q ^ (κ / finrank ℚ K)) ^ ((domainExponent Sfin c e κ).fin v i * finrank ℚ K) = _
  rw [← Real.rpow_mul hQ.le]
  simp only [domainExponent, hv, ite_true]
  congr 1
  field_simp

/-- At a finite place outside `Sfin` the weight is `1`. -/
theorem domainExponent_weight_fin_of_notMem (hQ : 0 < Q) {v : FinitePlace K} (hv : v ∉ Sfin)
    (i : Fin n) :
    ((domainExponent Sfin c e κ).weight (domainLevel_pos K κ hQ)).fin v i = 1 := by
  classical
  change (Q ^ (κ / finrank ℚ K)) ^ ((domainExponent Sfin c e κ).fin v i * finrank ℚ K) = _
  simp [domainExponent, hv]

omit [NumberField K] in
private theorem map_algebraMap_self' (M : Matrix (Fin n) (Fin n) K) :
    M.map (algebraMap K K) = M := by
  ext
  simp

variable [DecidableEq ι] {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
  (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
  (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1))

/-- **The local factor at an infinite place** of a point of the domain is at most
`Q ^ {(1/n) Σ_j c_jv}`. -/
theorem archFactor_domainSystem_le (hκ : 0 < κ) (hQ : 0 < Q) {x : ι → K}
    (hx : x ∈ approxDomain Sfin L c Q) (w : InfinitePlace K) :
    (domainSystem L e Sfin hLInf hLFin).archFactor
        ((domainExponent Sfin c e κ).weight (domainLevel_pos K κ hQ)) w (x ∘ e.symm) ≤
      Q ^ ((∑ j, c w.1 j) / n) := by
  have hw : w.comap (algebraMap K K) = w := by rw [Algebra.algebraMap_self]; rfl
  rw [FormSystem.archFactor, hw, map_algebraMap_self']
  refine Real.iSup_le (fun i ↦ ?_) (Real.rpow_nonneg hQ.le _)
  rw [domainExponent_weight_arch e hκ hQ, div_le_iff₀ (Real.rpow_pos_of_pos hQ _),
    ← Real.rpow_add hQ, add_sub_cancel]
  change w ((domainMatrix L e w.1 *ᵥ (x ∘ e.symm)) i) ≤ _
  rw [domainMatrix_mulVec]
  exact hx.1 w (e.symm i)

/-- **The local factor at a finite place of `Sfin`** is at most `Q ^ {(1/n) Σ_j c_jv}`. -/
theorem finFactor_domainSystem_le_of_mem (hκ : 0 < κ) (hQ : 0 < Q) {x : ι → K}
    (hx : x ∈ approxDomain Sfin L c Q) {v : FinitePlace K} (hv : v ∈ Sfin) :
    (domainSystem L e Sfin hLInf hLFin).finFactor
        ((domainExponent Sfin c e κ).weight (domainLevel_pos K κ hQ)) v (x ∘ e.symm) ≤
      Q ^ ((∑ j, c v.1 j) / n) := by
  classical
  rw [FormSystem.finFactor, FinitePlace.under_self, map_algebraMap_self',
    FinitePlace.localDegree_self]
  refine Real.iSup_le (fun i ↦ ?_) (Real.rpow_nonneg hQ.le _)
  rw [pow_one, domainExponent_weight_fin_of_mem e hκ hQ hv,
    div_le_iff₀ (Real.rpow_pos_of_pos hQ _), ← Real.rpow_add hQ, add_sub_cancel]
  change v (((if v ∈ Sfin then domainMatrix L e v.1 else 1) *ᵥ (x ∘ e.symm)) i) ≤ _
  simp only [hv, ite_true, domainMatrix_mulVec]
  exact hx.2.1 v hv (e.symm i)

/-- **The local factor at a finite place outside `Sfin`** is at most `1`: the point is integral
there. -/
theorem finFactor_domainSystem_le_of_notMem (hQ : 0 < Q) {x : ι → K}
    (hx : x ∈ approxDomain Sfin L c Q) {v : FinitePlace K} (hv : v ∉ Sfin) :
    (domainSystem L e Sfin hLInf hLFin).finFactor
        ((domainExponent Sfin c e κ).weight (domainLevel_pos K κ hQ)) v (x ∘ e.symm) ≤ 1 := by
  classical
  rw [FormSystem.finFactor, FinitePlace.under_self, map_algebraMap_self',
    FinitePlace.localDegree_self]
  refine Real.iSup_le (fun i ↦ ?_) zero_le_one
  rw [pow_one, domainExponent_weight_fin_of_notMem e hQ hv, div_one]
  change v (((if v ∈ Sfin then domainMatrix L e v.1 else 1) *ᵥ (x ∘ e.symm)) i) ≤ _
  simp only [hv, ite_false, one_mulVec, Function.comp_apply]
  exact hx.2.2 v hv (e.symm i)

/-- **EF13 Lemma 5.1, relative to `K`**: a nonzero point of the domain at level `Q` has twisted
height at most `Q ^ {W / n}` at the level `Q ^ {κ / [K : ℚ]}`, `W` the weight of `c`. -/
theorem mulHeight_domainSystem_le (hκ : 0 < κ) (hQ : 0 < Q) {x : ι → K} (hx0 : x ≠ 0)
    (hx : x ∈ approxDomain Sfin L c Q) :
    (domainSystem L e Sfin hLInf hLFin).mulHeight
        ((domainExponent Sfin c e κ).weight (domainLevel_pos K κ hQ)) (x ∘ e.symm) ≤
      Q ^ (approxWeight Sfin c / n) := by
  classical
  set L' := domainSystem L e Sfin hLInf hLFin
  set a := (domainExponent Sfin c e κ).weight (domainLevel_pos K κ hQ)
  have hy : x ∘ e.symm ≠ 0 := fun h ↦ hx0 (funext fun j ↦ by simpa using congrFun h (e j))
  have harch : ∏ w, L'.archFactor a w (x ∘ e.symm) ^ w.mult ≤
      Q ^ (∑ w : InfinitePlace K, w.mult * ((∑ j, c w.1 j) / n)) := by
    rw [Real.rpow_sum_of_pos hQ]
    refine prod_le_prod₀ (fun w _ ↦ pow_nonneg (L'.archFactor_nonneg a w _) _) fun w _ ↦ ?_
    rw [mul_comm, Real.rpow_mul_natCast hQ.le]
    exact pow_le_pow_left₀ (L'.archFactor_nonneg a w _)
      (archFactor_domainSystem_le e hLInf hLFin hκ hQ hx w) _
  set g : FinitePlace K → ℝ := fun v ↦ if v ∈ Sfin then Q ^ ((∑ j, c v.1 j) / n) else 1
  have hgsupp : Function.mulSupport g ⊆ Sfin := fun v hv ↦ by
    by_contra h
    rw [mem_coe] at h
    exact hv (by simp [g, h])
  have hfin : ∏ᶠ v, L'.finFactor a v (x ∘ e.symm) ≤ Q ^ (∑ v ∈ Sfin, (∑ j, c v.1 j) / n) := by
    calc ∏ᶠ v, L'.finFactor a v (x ∘ e.symm) ≤ ∏ᶠ v, g v :=
          finprod_le_finprod₀ (L'.hasFiniteMulSupport_finFactor a hy)
            (fun v ↦ L'.finFactor_nonneg a v _) (Sfin.finite_toSet.subset hgsupp) fun v ↦ by
              by_cases hv : v ∈ Sfin
              · simpa [g, hv] using finFactor_domainSystem_le_of_mem e hLInf hLFin hκ hQ hx hv
              · simpa [g, hv] using finFactor_domainSystem_le_of_notMem e hLInf hLFin hQ hx hv
      _ = ∏ v ∈ Sfin, Q ^ ((∑ j, c v.1 j) / n) := by
          rw [finprod_eq_prod_of_mulSupport_subset g hgsupp]
          exact prod_congr rfl fun v hv ↦ by simp [g, hv]
      _ = _ := (Real.rpow_sum_of_pos hQ _ _).symm
  rw [FormSystem.mulHeight]
  calc (∏ w, L'.archFactor a w (x ∘ e.symm) ^ w.mult) * ∏ᶠ v, L'.finFactor a v (x ∘ e.symm)
      ≤ Q ^ (∑ w : InfinitePlace K, w.mult * ((∑ j, c w.1 j) / n)) *
          Q ^ (∑ v ∈ Sfin, (∑ j, c v.1 j) / n) :=
        mul_le_mul harch hfin (finprod_nonneg fun v ↦ L'.finFactor_nonneg a v _)
          (Real.rpow_nonneg hQ.le _)
    _ = Q ^ (approxWeight Sfin c / n) := by
        rw [← Real.rpow_add hQ, approxWeight, add_div, sum_div, sum_div]
        simp only [mul_div_assoc]

/-- **EF13 Lemma 5.1** for approximation domains: a nonzero point `x` of the domain at level `Q`
has `H_{L,c',Q'}(x) ≤ Q ^ {W / (n [K : ℚ])}`, `Q' = Q ^ {κ / [K : ℚ]}` and `W` the weight of `c`. -/
theorem absMulHeight_domainSystem_le {Ω : Type*} [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] (hκ : 0 < κ) (hQ : 0 < Q) {x : ι → K} (hx0 : x ≠ 0)
    (hx : x ∈ approxDomain Sfin L c Q) :
    (domainSystem L e Sfin hLInf hLFin).absMulHeight
        ((domainExponent Sfin c e κ).weight (domainLevel_pos K κ hQ))
        (algebraMap K Ω ∘ (x ∘ e.symm)) ≤
      Q ^ (approxWeight Sfin c / (n * finrank ℚ K)) := by
  rw [FormSystem.absMulHeight_algebraMap]
  calc _ ≤ (Q ^ (approxWeight Sfin c / n)) ^ ((finrank ℚ K : ℝ))⁻¹ :=
        Real.rpow_le_rpow (FormSystem.mulHeight_nonneg _ _ _)
          (mulHeight_domainSystem_le e hLInf hLFin hκ hQ hx0 hx) (by positivity)
    _ = _ := by
        rw [← Real.rpow_mul hQ.le]
        congr 1
        ring

end Lemma51

/-! ### The forms and their height (EF13 (5.6), (5.10)) -/

section Heights

variable [DecidableEq ι] [NumberField K] {Sfin : Finset (FinitePlace K)}
  {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (e : ι ≃ Fin n)
  (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
  (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1))

/-- The coefficient vector of a form on `Kⁱ`, reindexed by `ι ≃ Fin n`. -/
private noncomputable def coeffVec (ℓ : Dual K (ι → K)) : Fin n → K :=
  fun j ↦ ℓ (Pi.single (e.symm j) 1)

/-- Every form of the system is the coefficient vector of a form of `L` at a place of `S`, or a
row of the identity. -/
private theorem mem_forms_domainSystem {g : Fin n → K}
    (hg : g ∈ (domainSystem L e Sfin hLInf hLFin).forms) :
    (∃ q : (InfinitePlace K ⊕ Sfin) × ι, coeffVec e (L (sPlace Sfin q.1) q.2) = g) ∨
      ∃ i : Fin n, (1 : Matrix (Fin n) (Fin n) K) i = g := by
  classical
  rw [FormSystem.forms, Set.Finite.mem_toFinset] at hg
  rcases hg with ⟨w, i, rfl⟩ | ⟨v, i, rfl⟩
  · refine Or.inl ⟨(.inl w, e.symm i), funext fun j ↦ ?_⟩
    change _ = domainMatrix L e w.1 i j
    rw [domainMatrix_apply]
    rfl
  · by_cases hv : v ∈ Sfin
    · refine Or.inl ⟨(.inr ⟨v, hv⟩, e.symm i), funext fun j ↦ ?_⟩
      change _ = (if v ∈ Sfin then domainMatrix L e v.1 else 1) i j
      simp only [hv, ite_true, domainMatrix_apply]
      rfl
    · refine Or.inr ⟨i, ?_⟩
      change _ = (if v ∈ Sfin then domainMatrix L e v.1 else 1) i
      simp only [hv, ite_false]

/-- **EF13 (5.6)**: the system has at most `s + n` distinct forms, `s` the number of distinct
forms of `L` at the places of `S`. -/
theorem card_forms_domainSystem_le :
    #(domainSystem L e Sfin hLInf hLFin).forms ≤ formCount Sfin L + n := by
  classical
  set f : (InfinitePlace K ⊕ Sfin) × ι → Dual K (ι → K) := fun q ↦ L (sPlace Sfin q.1) q.2
  have hsub : (domainSystem L e Sfin hLInf hLFin).forms ⊆
      (univ.image f).image (coeffVec e) ∪ univ.image fun i : Fin n ↦ (1 : Matrix _ _ K) i := by
    intro g hg
    rcases mem_forms_domainSystem e hLInf hLFin hg with ⟨q, rfl⟩ | ⟨i, rfl⟩
    · exact mem_union_left _ (mem_image_of_mem _ (mem_image_of_mem _ (mem_univ q)))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  calc #(domainSystem L e Sfin hLInf hLFin).forms
      ≤ #((univ.image f).image (coeffVec e) ∪ univ.image fun i : Fin n ↦ (1 : Matrix _ _ K) i) :=
        card_le_card hsub
    _ ≤ #((univ.image f).image (coeffVec e)) + #(univ.image fun i : Fin n ↦ (1 : Matrix _ _ K) i) :=
        card_union_le _ _
    _ ≤ #(univ.image f) + n := add_le_add card_image_le (card_image_le.trans (by simp))
    _ = formCount Sfin L + n := by
        rw [formCount, ← Set.ncard_coe_finset, coe_image, coe_univ, Set.image_univ]

/-- The entries of the forms of `L` at the places of `S`, completed by `1`. -/
private noncomputable def entryVec (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) :
    ((InfinitePlace K ⊕ Sfin) × ι × ι) ⊕ Unit → K :=
  Sum.elim (fun t ↦ formMatrix L (sPlace Sfin t.1) t.2.1 t.2.2) fun _ ↦ 1

/-- An entry of a form of the system is at most the largest entry of `entryVec`. -/
private theorem apply_le_iSup_entryVec (v : AbsoluteValue K ℝ) {g : Fin n → K}
    (hg : g ∈ (domainSystem L e Sfin hLInf hLFin).forms) (j : Fin n) :
    v (g j) ≤ ⨆ r, v (entryVec Sfin L r) := by
  have hle : ∀ r, v (entryVec Sfin L r) ≤ ⨆ r, v (entryVec Sfin L r) :=
    fun r ↦ le_ciSup (f := fun r ↦ v (entryVec Sfin L r)) (Finite.bddAbove_range _) r
  have h1 : 1 ≤ ⨆ r, v (entryVec Sfin L r) := by simpa [entryVec] using hle (.inr ())
  rcases mem_forms_domainSystem e hLInf hLFin hg with ⟨q, rfl⟩ | ⟨i, rfl⟩
  · refine (le_of_eq ?_).trans (hle (.inl (q.1, q.2, e.symm j)))
    simp [entryVec, coeffVec, formMatrix_apply]
  · rw [Matrix.one_apply]
    split_ifs
    · simpa using h1
    · simpa using zero_le_one.trans h1

/-- The largest determinant of the system at a place is at most `C (max entry)ⁿ`. -/
private theorem iSup_detSet_le (v : AbsoluteValue K ℝ) {C : ℝ}
    (hdet : ∀ M : Matrix (Fin n) (Fin n) K, (∀ i j, v (M i j) ≤ ⨆ r, v (entryVec Sfin L r)) →
      v M.det ≤ C * (⨆ r, v (entryVec Sfin L r)) ^ n) (hC : 0 ≤ C) :
    (⨆ d : (domainSystem L e Sfin hLInf hLFin).detSet, v d) ≤
      C * (⨆ r, v (entryVec Sfin L r)) ^ n := by
  classical
  refine Real.iSup_le (fun ⟨d, hd⟩ ↦ ?_)
    (mul_nonneg hC (pow_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) _))
  obtain ⟨M, hM, rfl⟩ := mem_image.1 hd
  exact hdet (Matrix.of M) fun i j ↦
    apply_le_iSup_entryVec e hLInf hLFin v (Fintype.mem_piFinset.1 hM i) j

/-- **EF13 (5.10)**, relative to `K`: `H_L ≤ n!^{[K:ℚ]} H(entries)ⁿ`. -/
theorem log_mulFormHeight_domainSystem_le :
    Real.log (domainSystem L e Sfin hLInf hLFin).mulFormHeight ≤
      finrank ℚ K * Real.log n.factorial + n * formLogHeight Sfin L := by
  classical
  set L' := domainSystem L e Sfin hLInf hLFin
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace K) := inferInstance
  have hd₀ : (L'.arch w₀).det ∈ L'.detSet := L'.det_arch_mem_detSet w₀
  have hx : (fun d : L'.detSet ↦ (d : K)) ≠ 0 := fun h ↦
    L'.arch_det_ne_zero w₀ (by simpa using congrFun h ⟨_, hd₀⟩)
  have hy : entryVec Sfin L ≠ 0 := fun h ↦ by simpa [entryVec] using congrFun h (.inr ())
  have hY : Height.mulHeight (fun d : L'.detSet ↦ (d : K)) = L'.mulFormHeight := by
    rw [NumberField.mulHeight_eq hx]
    rfl
  have hC : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  have key := Height.mulHeight_le_pow_mul_pow (x := fun d : L'.detSet ↦ (d : K))
    (y := entryVec Sfin L) (D := n) hC hy
    (fun v _ ↦ iSup_detSet_le e hLInf hLFin v (fun M hM ↦ by
      simpa [prod_const] using AbsoluteValue.apply_det_le_factorial_mul_prod v M hM)
      (by positivity))
    fun v hv ↦ by
      simpa using iSup_detSet_le e hLInf hLFin v (C := 1) (fun M hM ↦ by
        simpa [prod_const] using AbsoluteValue.apply_det_le_prod_of_isNonarchimedean
          (Height.AdmissibleAbsValues.isNonarchimedean v hv) M
          (fun _ ↦ Real.iSup_nonneg fun _ ↦ v.nonneg _) hM) zero_le_one
  rw [hY, NumberField.totalWeight_eq_finrank] at key
  have hlogy : Real.log (Height.mulHeight (entryVec Sfin L)) ≤ formLogHeight Sfin L :=
    log_mulHeight_sum_elim_one_le _
  calc Real.log L'.mulFormHeight
      ≤ Real.log ((n.factorial : ℝ) ^ finrank ℚ K *
          Height.mulHeight (entryVec Sfin L) ^ n) :=
        Real.log_le_log (zero_lt_one.trans_le L'.one_le_mulFormHeight) key
    _ = finrank ℚ K * Real.log n.factorial + n * Real.log (Height.mulHeight (entryVec Sfin L)) := by
        rw [Real.log_mul (by positivity) (pow_ne_zero _ (Height.mulHeight_pos _).ne'),
          Real.log_pow, Real.log_pow]
    _ ≤ _ := by gcongr

/-- **EF13 (5.10)**: `log H_L ≤ log n! + n · formLogHeight / [K : ℚ]`. -/
theorem log_absFormHeight_domainSystem_le :
    Real.log (domainSystem L e Sfin hLInf hLFin).absFormHeight ≤
      Real.log n.factorial + n * formLogHeight Sfin L / finrank ℚ K := by
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  have h := log_mulFormHeight_domainSystem_le e hLInf hLFin
  rw [FormSystem.log_mulFormHeight] at h
  have h' : Real.log (domainSystem L e Sfin hLInf hLFin).absFormHeight ≤
      (finrank ℚ K * Real.log n.factorial + n * formLogHeight Sfin L) / finrank ℚ K :=
    (le_div_iff₀ hd).2 (by linarith)
  refine h'.trans_eq ?_
  field_simp

end Heights

/-! ### The interval result (EF13 Theorem 3.3) -/

section Interval

/-- **The exponent `δ' = ε / 4nA`** of Theorem 2.3 for the system of a domain of weight `≤ -ε`
and spread `≤ 2A`. -/
noncomputable def domainDelta (n : ℕ) (ε A : ℝ) : ℝ := ε / (4 * n * A)

/-- **The threshold** of the interval result for approximation domains, in `log Q`:
`[K:ℚ] / 2A · (ℓ + log n / δ' + C(s + n, n) ℓ / (n δ'))` with `ℓ = log n! + n F / [K:ℚ]`, `F` the
logarithmic height of the forms. It is linear in `F`. -/
noncomputable def domainThreshold (n d s : ℕ) (ε A F : ℝ) : ℝ :=
  d / (2 * A) * ((Real.log n.factorial + n * F / d) + Real.log n / domainDelta n ε A +
    ((s + n).choose n : ℝ) * (Real.log n.factorial + n * F / d) / (n * domainDelta n ε A))

/-- The weight is at least minus the absolute weight. -/
theorem neg_approxWeight_le_approxAbsWeight [NumberField K] (Sfin : Finset (FinitePlace K))
    (c : AbsoluteValue K ℝ → ι → ℝ) : -approxWeight Sfin c ≤ approxAbsWeight Sfin c := by
  rw [approxWeight, approxAbsWeight, neg_add, ← sum_neg_distrib, ← sum_neg_distrib]
  refine add_le_add (sum_le_sum fun w _ ↦ ?_) (sum_le_sum fun v _ ↦ ?_)
  · rw [← mul_neg, ← sum_neg_distrib]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ neg_le_abs _) (Nat.cast_nonneg _)
  · rw [← sum_neg_distrib]
    exact sum_le_sum fun i _ ↦ neg_le_abs _

variable (K) (e : ι ≃ Fin n) {Ω : Type*} [Field Ω] [Algebra K Ω]

/-- **The points of `Kⁱ` in a subspace of `Ωⁿ`**, through `ι ≃ Fin n`. -/
def domainComap (T : Submodule Ω (Fin n → Ω)) : Submodule K (ι → K) where
  carrier := {x | algebraMap K Ω ∘ (x ∘ e.symm) ∈ T}
  add_mem' {x y} hx hy := by
    have : algebraMap K Ω ∘ ((x + y) ∘ e.symm) =
        algebraMap K Ω ∘ (x ∘ e.symm) + algebraMap K Ω ∘ (y ∘ e.symm) := by
      funext j; simp
    simpa [this] using T.add_mem hx hy
  zero_mem' := by
    have : algebraMap K Ω ∘ ((0 : ι → K) ∘ e.symm) = 0 := by funext j; simp
    change _ ∈ T
    rw [this]
    exact T.zero_mem
  smul_mem' a x hx := by
    have : algebraMap K Ω ∘ ((a • x) ∘ e.symm) =
        algebraMap K Ω a • algebraMap K Ω ∘ (x ∘ e.symm) := by
      funext j; simp
    simpa [this] using T.smul_mem (algebraMap K Ω a) hx

omit [Fintype ι] in
theorem mem_domainComap {T : Submodule Ω (Fin n → Ω)} {x : ι → K} :
    x ∈ domainComap K e T ↔ algebraMap K Ω ∘ (x ∘ e.symm) ∈ T := Iff.rfl

omit [Fintype ι] in
/-- The `K`-points of a proper subspace of `Ωⁿ` form a proper subspace of `Kⁱ`. -/
theorem domainComap_ne_top {T : Submodule Ω (Fin n → Ω)} (hT : T ≠ ⊤) :
    domainComap K e T ≠ ⊤ := by
  classical
  intro htop
  apply hT
  rw [eq_top_iff, ← (Pi.basisFun Ω (Fin n)).span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have hmem : (Pi.single (e.symm j) 1 : ι → K) ∈ domainComap K e T :=
    htop ▸ Submodule.mem_top
  rw [mem_domainComap] at hmem
  have hj : Pi.basisFun Ω (Fin n) j = algebraMap K Ω ∘ (Pi.single (e.symm j) 1 ∘ e.symm) := by
    funext k
    rw [Pi.basisFun_apply]
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk, e.symm.injective.ne hk]
  rw [SetLike.mem_coe, hj]
  exact hmem

open scoped Classical in
/-- **The interval of a level whose domain leaves `W`**: the step from EF13 Theorem 2.3 to
Theorem 3.3. Let `L`, `c`, `ε`, `A` and `X₀` be as in
`NumberField.exists_forall_mem_interval_approxDomain_ef`, and suppose that the reals of a finite
set `b` cover, by intervals `[b', b'^{ω₀})`, `ω₀ = cutRatio R δ'`, every level `Q' ≥ C₀` at which a
point outside `T` has height `≤ Δ^{1/n} Q'^{-δ'}` for the system of the domain and the centered
exponents with `κ = 2A`. If the domain at a level `Q` with `log Q ≥ X₀` does not lie in the
`K`-points `W` of `T`, then `log Q` lies in one of the intervals `[t, ω₀ t)`,
`t = max X₀ (log b' / M)`, `M = 2A / [K : ℚ]`. -/
theorem exists_interval_of_not_subset_approxDomain [Nontrivial ι] [DecidableEq ι] [NumberField K]
    {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {c : AbsoluteValue K ℝ → ι → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hc : approxWeight Sfin c ≤ -ε) {A : ℝ}
    (hεA : ε ≤ 4 * n * A) {s : ℕ} (hs : formCount Sfin L ≤ s) {R : ℕ}
    (hsR : s + n ≤ R) {X₀ : ℝ}
    (hX₀ : domainThreshold (n) (finrank ℚ K) s ε A (formLogHeight Sfin L) ≤ X₀)
    {T : Submodule (AlgebraicClosure K) (Fin n → AlgebraicClosure K)}
    {b : Finset ℝ}
    (hbge : ∀ b' ∈ b, max ((domainSystem L (e) Sfin hLInf hLFin).absFormHeight ^
      ((R : ℝ)⁻¹)) ((n : ℝ) ^ (domainDelta (n) ε A)⁻¹) ≤ b')
    (hb : ∀ (Q : ℝ) (hQ : 1 ≤ Q),
      max ((domainSystem L (e) Sfin hLInf hLFin).absFormHeight ^ ((R : ℝ)⁻¹))
        ((n : ℝ) ^ (domainDelta (n) ε A)⁻¹) ≤ Q →
      ∀ x, x ∉ T → (domainSystem L (e) Sfin hLInf hLFin).absMulHeight
        ((domainExponent Sfin c (e) (2 * A)).weight (zero_lt_one.trans_le hQ)) x ≤
        (domainSystem L (e) Sfin hLInf hLFin).absDet ^
          ((n : ℝ)⁻¹) * Q ^ (-domainDelta (n) ε A) →
      ∃ b' ∈ b, b' ≤ Q ∧ Q < b' ^ FormSystem.cutRatio R (domainDelta (n) ε A))
    {Q : ℝ} (hQ : 1 < Q) (hXQ : X₀ ≤ Real.log Q)
    (hsub : ¬ approxDomain Sfin L c Q ⊆ domainComap K (e) T) :
    ∃ t ∈ b.image fun b' ↦ max X₀ (Real.log b' / (2 * A / finrank ℚ K)), t ≤ Real.log Q ∧
      Real.log Q < FormSystem.cutRatio R (domainDelta (n) ε A) * t := by
  have hn2 : 2 ≤ n := by
    have := Fintype.one_lt_card (α := ι)
    rwa [Fintype.card_congr e, Fintype.card_fin] at this
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set d := finrank ℚ K with hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast finrank_pos
  have hA0 : 0 < A := by
    by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hn0.le h]
  set κ := 2 * A with hκ
  have hκ0 : 0 < κ := by positivity
  set L' := domainSystem L e Sfin hLInf hLFin
  set c' := domainExponent Sfin c e κ
  set δ' := domainDelta n ε A with hδ'
  have hδ'0 : 0 < δ' := by rw [hδ', domainDelta]; positivity
  have hδ'1 : δ' ≤ 1 := by
    rw [hδ', domainDelta, div_le_one (by positivity)]
    linarith
  have hR'2 : 2 ≤ R := by omega
  have hR : #L'.forms ≤ s + n := (card_forms_domainSystem_le e hLInf hLFin).trans (by omega)
  -- the logarithmic height `ℓ` of the forms bounds `log H_{L'}`
  set ℓ := Real.log n.factorial + n * formLogHeight Sfin L / d with hℓ
  have hH1 : 1 ≤ L'.absFormHeight := L'.one_le_absFormHeight
  have hlH0 : 0 ≤ Real.log L'.absFormHeight := Real.log_nonneg hH1
  have hlHℓ : Real.log L'.absFormHeight ≤ ℓ := log_absFormHeight_domainSystem_le e hLInf hLFin
  have hℓ0 : 0 ≤ ℓ := hlH0.trans hlHℓ
  set C : ℝ := ((s + n).choose n : ℝ) with hCdef
  have hC0 : 0 ≤ C := Nat.cast_nonneg _
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  set M := κ / d with hM
  have hM0 : 0 < M := by positivity
  -- above the threshold
  have hthrQ : ℓ + Real.log n / δ' + C * ℓ / (n * δ') ≤ M * Real.log Q := by
    have h1 : M * domainThreshold n d s ε A (formLogHeight Sfin L) =
        ℓ + Real.log n / δ' + C * ℓ / (n * δ') := by
      rw [domainThreshold, ← hδ', ← hℓ, ← hCdef, hM, hκ]
      field_simp
    rw [← h1]
    exact mul_le_mul_of_nonneg_left (hX₀.trans hXQ) hM0.le
  have hterm1 : 0 ≤ Real.log n / δ' := div_nonneg hlogn hδ'0.le
  have hterm2 : 0 ≤ C * ℓ / (n * δ') := by positivity
  obtain ⟨x, hx, hxW⟩ := Set.not_subset.1 hsub
  have hx0 : x ≠ 0 := by rintro rfl; exact hxW (domainComap K e T).zero_mem
  have hQ0 : 0 < Q := zero_lt_one.trans hQ
  set Q' := Q ^ M with hQ'
  have hQ'0 : 0 < Q' := Real.rpow_pos_of_pos hQ0 _
  have hQ'1 : 1 ≤ Q' := Real.one_le_rpow hQ.le hM0.le
  have hlQ' : Real.log Q' = M * Real.log Q := Real.log_rpow hQ0 _
  -- `Q' ≥ C₀`
  have hC₀ : max (L'.absFormHeight ^ ((R : ℝ)⁻¹)) ((n : ℝ) ^ δ'⁻¹) ≤ Q' := by
    refine max_le ?_ ?_
    · rw [← Real.log_le_log_iff (by positivity) hQ'0, Real.log_rpow (by positivity), hlQ']
      have hR'1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
      calc (R : ℝ)⁻¹ * Real.log L'.absFormHeight ≤ Real.log L'.absFormHeight :=
            mul_le_of_le_one_left hlH0 (inv_le_one_of_one_le₀ hR'1)
        _ ≤ M * Real.log Q := by linarith
    · rw [← Real.log_le_log_iff (by positivity) hQ'0, Real.log_rpow hn0, hlQ']
      rw [inv_mul_eq_div]
      linarith
  -- Lemma 5.1 and the determinant
  have hLem := absMulHeight_domainSystem_le (Ω := AlgebraicClosure K) e hLInf hLFin hκ0 hQ0 hx0 hx
  have hH : L'.absMulHeight (c'.weight (zero_lt_one.trans_le hQ'1))
      (algebraMap K (AlgebraicClosure K) ∘ (x ∘ e.symm)) ≤
        L'.absDet ^ ((n : ℝ)⁻¹) * Q' ^ (-δ') := by
    refine hLem.trans ?_
    have h2 : Q ^ (approxWeight Sfin c / (n * d)) ≤ Q' ^ (-δ') * Q' ^ (-δ') := by
      rw [← Real.rpow_add hQ'0, hQ', ← Real.rpow_mul hQ0.le]
      refine Real.rpow_le_rpow_of_exponent_le hQ.le ?_
      have key : M * (-δ' + -δ') = -ε / (n * d) := by
        rw [hM, hκ, hδ', domainDelta]
        field_simp
        ring
      rw [key]
      exact div_le_div_of_nonneg_right hc (by positivity)
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hQ'0.le _))
    -- `Q'^{-δ'} ≤ Δ^{1/n}`
    have hΔ0 := L'.absDet_pos
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow hQ'0,
      Real.log_rpow hΔ0, hlQ']
    have hΔ : (1 - (#L'.forms).choose n : ℝ) * Real.log L'.absFormHeight ≤ Real.log L'.absDet := by
      have h := L'.absFormHeight_rpow_le_absDet
      rw [Fintype.card_fin] at h
      rw [← Real.log_rpow (by positivity)]
      exact Real.log_le_log (by positivity) h
    have hCr : ((#L'.forms).choose n : ℝ) ≤ C := Nat.cast_le.2 (Nat.choose_le_choose n hR)
    have hlow : -(C * ℓ) ≤ Real.log L'.absDet := by
      refine le_trans ?_ hΔ
      nlinarith
    have hδlog : C * ℓ / n ≤ δ' * (M * Real.log Q) := by
      have h3 : C * ℓ / (n * δ') ≤ M * Real.log Q := by linarith
      calc C * ℓ / n = δ' * (C * ℓ / (n * δ')) := by field_simp
        _ ≤ δ' * (M * Real.log Q) := mul_le_mul_of_nonneg_left h3 hδ'0.le
    have h4 : -(C * ℓ / n) ≤ Real.log L'.absDet / n := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hlow hn0.le
    rw [inv_mul_eq_div]
    linarith
  have hyT : algebraMap K (AlgebraicClosure K) ∘ (x ∘ e.symm) ∉ T := hxW
  obtain ⟨b', hb', hbQ, hQb⟩ := hb Q' hQ'1 hC₀ _ hyT hH
  have hb1 : 1 < b' := by
    have := hbge b' hb'
    exact (Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < n)) (inv_pos.2 hδ'0)).trans_le
      ((le_max_right _ _).trans this)
  have hb0 : 0 < b' := zero_lt_one.trans hb1
  have hρ : 0 ≤ FormSystem.cutRatio R δ' :=
    (zero_lt_one.trans (FormSystem.one_lt_cutRatio hR'2 hδ'0 hδ'1)).le
  have hlb : Real.log b' ≤ M * Real.log Q := by
    rw [← hlQ']; exact Real.log_le_log hb0 hbQ
  have hlb2 : M * Real.log Q < FormSystem.cutRatio R δ' * Real.log b' := by
    rw [← hlQ', ← Real.log_rpow hb0]; exact Real.log_lt_log hQ'0 hQb
  refine ⟨max X₀ (Real.log b' / M), mem_image_of_mem _ hb', max_le hXQ ?_, ?_⟩
  · rw [div_le_iff₀ hM0]; linarith
  · calc Real.log Q < FormSystem.cutRatio R δ' * (Real.log b' / M) := by
          rw [mul_div_assoc', lt_div_iff₀ hM0]; linarith
      _ ≤ FormSystem.cutRatio R δ' * max X₀ (Real.log b' / M) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hρ

open scoped Classical in
/-- **EF13 Theorem 3.3 for approximation domains** (with Lemmas 5.1 and 5.2), in the shape of Layer
6.1's `NumberField.exists_forall_mem_interval_approxDomain`. Let `L` be forms on `Kⁱ`, `#ι ≥ 2`,
independent at the infinite places and at the places of `Sfin`, with at most `s` distinct forms,
and let `c` have weight `≤ -ε` and spread `approxSupWeight - approxWeight / n ≤ 2A`, with
`ε ≤ 4nA`. Then there is one proper subspace `W`
(the `K`-points of EF13's `T(L', c')` over `AlgebraicClosure K`) and at most
`intervalCount n (s + n) δ'` reals `t ≥ X₀`, `δ' = ε / 4nA`, such that for every level `Q` with
`log Q ≥ X₀` the domain at level `Q` lies in `W`, or `log Q` lies in one of the intervals
`[t, ω₀ t)`, `ω₀ = cutRatio (s + n) δ'`. The threshold `X₀ ≥ domainThreshold` is linear in the
height of the forms. -/
theorem exists_forall_mem_interval_approxDomain_ef [Nontrivial ι] [DecidableEq ι] [NumberField K]
    {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {c : AbsoluteValue K ℝ → ι → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hc : approxWeight Sfin c ≤ -ε) {A : ℝ}
    (hεA : ε ≤ 4 * Fintype.card ι * A)
    (hA : approxSupWeight Sfin c - approxWeight Sfin c / Fintype.card ι ≤ 2 * A) {s : ℕ}
    (hs : formCount Sfin L ≤ s) {X₀ : ℝ}
    (hX₀ : domainThreshold (Fintype.card ι) (finrank ℚ K) s ε A (formLogHeight Sfin L) ≤ X₀) :
    ∃ T : Finset (Submodule K (ι → K)), #T ≤ 1 ∧ (∀ W ∈ T, W ≠ ⊤) ∧
      ∃ 𝒯 : Finset ℝ,
        #𝒯 ≤ FormSystem.intervalCount (Fintype.card ι) (s + Fintype.card ι)
          (domainDelta (Fintype.card ι) ε A) ∧
        (∀ t ∈ 𝒯, X₀ ≤ t) ∧ ∀ Q : ℝ, 1 < Q → X₀ ≤ Real.log Q →
          (∃ W ∈ T, approxDomain Sfin L c Q ⊆ W) ∨
            ∃ t ∈ 𝒯, t ≤ Real.log Q ∧ Real.log Q <
              FormSystem.cutRatio (s + Fintype.card ι) (domainDelta (Fintype.card ι) ε A) * t := by
  set n := Fintype.card ι with hn
  have hn2 : 2 ≤ n := Fintype.one_lt_card
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set e := Fintype.equivFin ι
  have hA0 : 0 < A := by
    by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hn0.le h]
  have hκ0 : 0 < 2 * A := by positivity
  set L' := domainSystem L e Sfin hLInf hLFin
  set c' := domainExponent Sfin c e (2 * A)
  set δ' := domainDelta n ε A with hδ'
  have hδ'0 : 0 < δ' := by rw [hδ', domainDelta]; positivity
  have hδ'1 : δ' ≤ 1 := by
    rw [hδ', domainDelta, div_le_one (by positivity)]
    linarith
  obtain ⟨T, hT, -⟩ := L'.exists_isDestabilizing_top (Ω := AlgebraicClosure K) c'
  have hR : #L'.forms ≤ s + n := (card_forms_domainSystem_le e hLInf hLFin).trans (by omega)
  have hsup : (∑ w, ⨆ i, c'.arch w i) + ∑ᶠ v, ⨆ i, c'.fin v i ≤ 1 :=
    (domainExponent_sup_le_spread Sfin c e (2 * A) hκ0).trans (by rw [div_le_one hκ0]; linarith)
  obtain ⟨S, hScard, hSge, hS⟩ := L'.exists_intervals_cover c' hn2
    (domainExponent_sum Sfin c e (2 * A)) hsup hR hδ'0 hδ'1 hT
  set W := domainComap K e T with hW
  refine ⟨{W}, (card_singleton W).le, ?_, S.image fun b ↦ max X₀ (Real.log b /
    (2 * A / finrank ℚ K)), card_image_le.trans hScard, fun t ht ↦ ?_, fun Q hQ hXQ ↦ ?_⟩
  · intro W' hW'
    rw [mem_singleton] at hW'
    rw [hW']
    exact domainComap_ne_top K e hT.lt.ne
  · obtain ⟨b, -, rfl⟩ := mem_image.1 ht
    exact le_max_left _ _
  by_cases hsub : approxDomain Sfin L c Q ⊆ W
  · exact Or.inl ⟨W, mem_singleton_self W, hsub⟩
  exact Or.inr (exists_interval_of_not_subset_approxDomain K e hLInf hLFin hε hc hεA hs le_rfl hX₀
    hSge hS hQ hXQ hsub)

end Interval

end NumberField

end
end IntervalSource131

-- Upstream file QuantitativeSubspace/FormIntervalCount.lean
section IntervalSource132
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.


/-!
# A closed form for the number of intervals

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, Theorem 2.3, (2.22).

The number of intervals of Theorem 2.3 (`NumberField.FormSystem.intervalCount`) is the cut count
`⌊log θ / log ω₀⌋ + 1`, `ω₀ = δ⁻¹ log 3R`, of the threshold ratio `intervalBound`, plus the
largest over the quotients of the cut counts of the ratios `2 ω` of Theorem 8.1, weighted by
Theorem 8.1's numbers of intervals. With `mb = 64000 n⁸ 4ⁿ δ⁻² log(64 n R / δ) + 2`
(`chainBound`), a bound for the number of blocks `m` of Theorem 8.1 for every quotient, and
`μ = log(640 n³ 2ⁿ mb / δ)` (`countLog`):

```text
intervalCount n R δ ≤ (n + 3) mb (μ / log ω₀ + 1) ≤ 60 n (n + 3) mb,
```

that is `O(n¹⁰ 4ⁿ δ⁻² log(nR/δ))`: EF13's `m₀ = 10⁵ 2^{2n} n^{10} δ⁻² log(3δ⁻¹R)` up to the
constant. The second step is EF13's at the end of §18: `μ ≤ log c + 4 log ω₀` with
`c = 2744320000 n¹² 8ⁿ` (`countBase_le`), so `μ / log ω₀ = O(n)`.

## Main definitions

* `NumberField.FormSystem.chainBound`: `mb`.
* `NumberField.FormSystem.countLog`: `μ`.
* `NumberField.FormSystem.countConst`: `c = 2744320000 n¹² 8ⁿ`.

## Main results

* `Real.cutCount_le_div`: `cutCount θ ω ≤ log θ / log ω + 1`.
* `NumberField.FormSystem.half_le_log_cutRatio`: `log ω₀ ≥ 1/2`.
* `NumberField.FormSystem.gapBlocks_le_chainBound`: `m ≤ mb` for every quotient.
* `NumberField.FormSystem.gapThreshold_le`: Theorem 8.1's threshold is at most
  `200 n⁷ 8ⁿ R^{2n} m³ (m/ε)^m / (ε δ) · (1 + ℓ)`.
* `NumberField.FormSystem.gapThreshold_quot_le`: for a quotient, `≤ 600 Y^{15} Y^{M} B^{3n²}`,
  `B = 64 n R / δ`.
* `NumberField.FormSystem.log_intervalBound_le`: `log intervalBound ≤ 3 M μ`.
* `NumberField.FormSystem.gapIntervals_mul_cutCount_le`: Theorem 8.1's intervals for one
  quotient, cut, are at most `n M (μ / log ω₀ + 1)`.
* `NumberField.FormSystem.countBase_le`: `Y ≤ c ω₀⁴`.
* `NumberField.FormSystem.intervalCount_le_div`, `NumberField.FormSystem.intervalCount_le`: the
  closed forms.

## Implementation notes

⚠ **Where `μ` goes.** `log C` carries `(m/ε)^m` from the auxiliary polynomial (EF13 Prop. 12.1),
so `log(log C / log C₀) ≍ m μ`, and each interval of Theorem 8.1 has ratio `2ω = 8m/ε ≤ Y`. Cut
into intervals of ratio `ω₀`, both give `μ / log ω₀` pieces per block, and `Y` is polynomial in
`ω₀` with a coefficient `c^{O(1)}`, `log c = O(n)`: EF13's
`log m* / log(δ⁻¹ log 3R) ≤ 2n log 50 / log log 6 + 3`.

This is milestone Q4.2d of `QuantitativeSubspace/README.md`.
-/



open Finset

namespace Real

/-- **The cut count is at most `2 log θ + 1`** once `log ω ≥ 1/2`. -/
theorem cutCount_le {θ ω : ℝ} (hθ : 1 ≤ θ) (hω : 1 / 2 ≤ Real.log ω) :
    (cutCount θ ω : ℝ) ≤ 2 * Real.log θ + 1 := by
  unfold cutCount
  push_cast
  have hl := Real.log_nonneg hθ
  have h1 : (⌊Real.log θ / Real.log ω⌋₊ : ℝ) ≤ Real.log θ / Real.log ω :=
    Nat.floor_le (div_nonneg hl (by linarith))
  have h2 : Real.log θ / Real.log ω ≤ 2 * Real.log θ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **The cut count is at most `log θ / log ω + 1`.** -/
theorem cutCount_le_div {θ ω : ℝ} (hθ : 1 ≤ θ) (hω : 1 < ω) :
    (cutCount θ ω : ℝ) ≤ Real.log θ / Real.log ω + 1 := by
  unfold cutCount
  push_cast
  have := Nat.floor_le (div_nonneg (Real.log_nonneg hθ) (Real.log_pos hω).le)
  linarith

end Real

namespace NumberField.FormSystem

/-- **`log ω₀ ≥ 1/2`**: `ω₀ = δ⁻¹ log 3R ≥ log 6 > 5/3 > e^{1/2}`. -/
theorem half_le_log_cutRatio {R : ℕ} (hR : 2 ≤ R) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 / 2 ≤ Real.log (cutRatio R δ) := by
  have h6 : (6 : ℝ) ≤ 3 * R := by
    have : (2 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have he := Real.exp_one_lt_d9
  have h53 : (5 : ℝ) / 3 < Real.log 6 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hcube : Real.exp (5 / 3) ^ 3 = Real.exp 1 ^ 5 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    have h5 : Real.exp 1 ^ 5 < 216 :=
      (pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
    by_contra h
    have := pow_le_pow_left₀ (by norm_num) (not_lt.1 h) 3
    linarith
  have hhalf : Real.exp (1 / 2) ≤ 5 / 3 := by
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have hl6 : Real.log 6 ≤ cutRatio R δ := by
    rw [cutRatio, le_div_iff₀ hδ]
    have := Real.log_le_log (by norm_num) h6
    have h0 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    nlinarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith

/-! ### The number of blocks -/

/-- **`mb = 64000 n⁸ 4ⁿ δ⁻² log(64 n R / δ) + 2`**, a bound for the number of blocks `m` of
Theorem 8.1 for every quotient (`gapBlocks_le_chainBound`). -/
noncomputable def chainBound (n R : ℕ) (δ : ℝ) : ℝ :=
  64000 * n ^ 8 * 4 ^ n / δ ^ 2 * Real.log (64 * n * R / δ) + 2

/-- `ε` of Theorem 8.1 for a quotient with `p` variables. -/
theorem gapEps_eq (p n : ℕ) (δ : ℝ) :
    gapEps p (δ / (2 * n)) = δ / (80 * n * p ^ 2 * 2 ^ p) := by
  rw [gapEps, div_div]
  ring_nf

theorem four_pow_eq (p : ℕ) : ((2 : ℝ) ^ p) ^ 2 = 4 ^ p := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

/-- **The number of blocks of Theorem 8.1** for a quotient with `p ≤ n` variables, `Rⁿ` forms and
`δ / 2n` is at most `mb`. -/
theorem gapBlocks_le_chainBound {n R p : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p) (hpn : p ≤ n) (hR : 1 ≤ R)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (gapBlocks p (R ^ n) (δ / (2 * n)) : ℝ) ≤ chainBound n R δ := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpn' : (p : ℝ) ≤ n := by exact_mod_cast hpn
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  set B : ℝ := 64 * n * R / δ with hB
  have hδ' : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hBR : (R : ℝ) ≤ B := by
    rw [hB, le_div_iff₀ hδ]
    nlinarith
  have hB4 : 4 ≤ B := by
    rw [hB, le_div_iff₀ hδ]
    nlinarith
  have hB1 : 1 ≤ B := by linarith
  set ε := gapEps p (δ / (2 * n)) with hε
  have hεeq : ε = δ / (80 * n * p ^ 2 * 2 ^ p) := gapEps_eq p n δ
  have hε0 : 0 < ε := by rw [hεeq]; positivity
  -- `2 / ε² ≤ 12800 n⁶ 4ⁿ / δ²`
  have h1 : 2 / ε ^ 2 ≤ 12800 * n ^ 6 * 4 ^ n / δ ^ 2 := by
    have he : 2 / ε ^ 2 = 12800 * n ^ 2 * p ^ 4 * 4 ^ p / δ ^ 2 := by
      rw [hεeq, ← four_pow_eq]
      field_simp
      ring
    rw [he]
    have h4p : (4 : ℝ) ^ p ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hpn
    have hnum : 12800 * (n : ℝ) ^ 2 * (p : ℝ) ^ 4 * (4 : ℝ) ^ p ≤ 12800 * (n : ℝ) ^ 6 * 4 ^ n := by
      calc 12800 * (n : ℝ) ^ 2 * (p : ℝ) ^ 4 * (4 : ℝ) ^ p
          ≤ 12800 * (n : ℝ) ^ 2 * (n : ℝ) ^ 4 * (4 : ℝ) ^ n := by gcongr
        _ = 12800 * (n : ℝ) ^ 6 * 4 ^ n := by ring
    exact div_le_div_of_nonneg_right hnum (by positivity)
  -- the logarithm
  set X : ℝ := ((R ^ n : ℕ) : ℝ) ^ p with hX
  set Y : ℝ := ((p : ℝ) / ε + 2) ^ p with hY
  have hX1 : 1 ≤ X := one_le_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ (by omega))
  have hpε0 : 0 ≤ (p : ℝ) / ε := by positivity
  have hY1 : 1 ≤ Y := one_le_pow₀ (by linarith)
  have hXB : X ≤ B ^ (n ^ 2) := by
    rw [hX, Nat.cast_pow, ← pow_mul, sq]
    calc (R : ℝ) ^ (n * p) ≤ R ^ (n * n) := pow_le_pow_right₀ hR1 (Nat.mul_le_mul_left _ hpn)
      _ ≤ B ^ (n * n) := pow_le_pow_left₀ (by linarith) hBR _
  have hpε : (p : ℝ) / ε + 2 ≤ B ^ (n + 4) := by
    have he : (p : ℝ) / ε = 80 * n * p ^ 3 * 2 ^ p / δ := by
      rw [hεeq]
      field_simp
    have h2n : (2 : ℝ) ^ p ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hpn
    have hp3 : (p : ℝ) ^ 3 ≤ n ^ 3 := by gcongr
    have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hn1 : (1 : ℝ) ≤ n := by linarith
    calc (p : ℝ) / ε + 2 ≤ 82 * n ^ 4 * 2 ^ n / δ := by
          rw [he, le_div_iff₀ hδ, add_mul, div_mul_cancel₀ _ hδ.ne']
          have h3 : 80 * (n : ℝ) * p ^ 3 * 2 ^ p ≤ 80 * n * n ^ 3 * 2 ^ n := by gcongr
          have h4 : 2 * δ ≤ 2 * n ^ 4 * 2 ^ n := by
            have : (1 : ℝ) ≤ n ^ 4 := one_le_pow₀ hn1
            nlinarith
          nlinarith
      _ ≤ B ^ n * B ^ 4 := by
          rw [div_le_iff₀ hδ]
          have hBn : (2 : ℝ) ^ n ≤ B ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) _
          have hB4' : 82 * (n : ℝ) ^ 4 ≤ B ^ 4 * δ := by
            have hd4 : δ ^ 4 ≤ δ := pow_le_of_le_one hδ.le hδ1 (by norm_num)
            have hBδ : B ^ 4 * δ ^ 4 = 64 ^ 4 * n ^ 4 * R ^ 4 := by
              rw [hB, div_pow]
              field_simp
            have hR4 : (1 : ℝ) ≤ R ^ 4 := one_le_pow₀ hR1
            have hB40 : 0 ≤ B ^ 4 := by positivity
            have h44 := mul_le_mul_of_nonneg_left hd4 hB40
            have hn4 : (0 : ℝ) ≤ n ^ 4 := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hR4 hn4]
          calc 82 * (n : ℝ) ^ 4 * 2 ^ n = 82 * n ^ 4 * 2 ^ n := rfl
            _ ≤ B ^ 4 * δ * B ^ n := by
                have := mul_le_mul hB4' hBn (by positivity) (by positivity)
                linarith
            _ = B ^ n * B ^ 4 * δ := by ring
      _ = B ^ (n + 4) := (pow_add _ _ _).symm
  have hYB : Y ≤ B ^ ((n + 4) * n) := by
    rw [hY, pow_mul]
    calc ((p : ℝ) / ε + 2) ^ p ≤ (B ^ (n + 4)) ^ p :=
          pow_le_pow_left₀ (by positivity) hpε _
      _ ≤ (B ^ (n + 4)) ^ n := pow_le_pow_right₀ (one_le_pow₀ hB1) hpn
  have hinner : 2 * (X * Y + 1) ≤ B ^ (5 * n ^ 2) := by
    calc 2 * (X * Y + 1) ≤ B * (X * Y) := by nlinarith [one_le_mul_of_one_le_of_one_le hX1 hY1]
      _ ≤ B * (B ^ (n ^ 2) * B ^ ((n + 4) * n)) := by gcongr
      _ = B ^ (1 + n ^ 2 + (n + 4) * n) := by ring
      _ ≤ B ^ (5 * n ^ 2) := pow_le_pow_right₀ hB1 (by nlinarith)
  have h2 : Real.log (2 * (X * Y + 1)) ≤ 5 * n ^ 2 * Real.log B := by
    calc Real.log (2 * (X * Y + 1)) ≤ Real.log (B ^ (5 * n ^ 2)) :=
          Real.log_le_log (by positivity) hinner
      _ = 5 * n ^ 2 * Real.log B := by rw [Real.log_pow]; push_cast; ring
  have hΛ0 : 0 ≤ Real.log (2 * (X * Y + 1)) :=
    Real.log_nonneg (by nlinarith [one_le_mul_of_one_le_of_one_le hX1 hY1])
  have h3 : (gapBlocks p (R ^ n) (δ / (2 * n)) : ℝ) ≤
      2 / ε ^ 2 * Real.log (2 * (X * Y + 1)) + 2 := by
    rw [gapBlocks, gapChain]
    push_cast
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 / ε ^ 2 * Real.log (2 * (X * Y + 1)) by positivity)
    rw [hX, hY, hε] at this ⊢
    push_cast at this ⊢
    linarith
  calc (gapBlocks p (R ^ n) (δ / (2 * n)) : ℝ) ≤ 2 / ε ^ 2 * Real.log (2 * (X * Y + 1)) + 2 := h3
    _ ≤ 12800 * n ^ 6 * 4 ^ n / δ ^ 2 * (5 * n ^ 2 * Real.log B) + 2 := by
        gcongr
    _ = chainBound n R δ := by rw [chainBound, hB]; ring

/-! ### The threshold of Theorem 8.1 -/

section Terms

variable {N G X M P E D ℓ : ℝ}

private theorem le_mul_of_one_le {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) : a ≤ a * b :=
  le_mul_of_one_le_right ha hb

private theorem one_le_mul {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b :=
  one_le_mul_of_one_le_of_one_le ha hb

private theorem gapTerm₁ (hN : 1 ≤ N) (hX : 1 ≤ X) (hD : 1 ≤ D) (hℓ : 0 ≤ ℓ) :
    (N ^ 2 + X * ℓ) * D ≤ 2 * (N ^ 2 * X * D * (1 + ℓ)) := by
  have h1 : N ^ 2 * D ≤ N ^ 2 * X * D * (1 + ℓ) := by
    have := le_mul_of_one_le (a := N ^ 2 * D) (by positivity)
      (one_le_mul hX (show (1 : ℝ) ≤ 1 + ℓ by linarith))
    linarith [show N ^ 2 * D * (X * (1 + ℓ)) = N ^ 2 * X * D * (1 + ℓ) by ring]
  have h2 : X * ℓ * D ≤ N ^ 2 * X * D * (1 + ℓ) := by
    have h := mul_le_mul (le_mul_of_one_le (a := X * D) (by positivity) (one_le_pow₀ (n := 2) hN))
      (show ℓ ≤ 1 + ℓ by linarith) hℓ (by positivity)
    linarith [show X * D * N ^ 2 * (1 + ℓ) = N ^ 2 * X * D * (1 + ℓ) by ring,
      show X * D * ℓ = X * ℓ * D by ring]
  linarith [show (N ^ 2 + X * ℓ) * D = N ^ 2 * D + X * ℓ * D by ring]

private theorem gapTerm₂ (hN : 1 ≤ N) (hX : 1 ≤ X) (hD : 1 ≤ D) (hℓ : 0 ≤ ℓ) :
    3 * N ^ 2 + 3 * N * X * ℓ ≤ 6 * (N ^ 2 * X * D * (1 + ℓ)) := by
  have hW : 1 ≤ X * D := one_le_mul hX hD
  have h1 : N ^ 2 ≤ N ^ 2 * X * D * (1 + ℓ) := by
    have := le_mul_of_one_le (a := N ^ 2) (by positivity)
      (one_le_mul hW (show (1 : ℝ) ≤ 1 + ℓ by linarith))
    linarith [show N ^ 2 * (X * D * (1 + ℓ)) = N ^ 2 * X * D * (1 + ℓ) by ring]
  have h2 : N * X * ℓ ≤ N ^ 2 * X * D * (1 + ℓ) := by
    have hNN : N ≤ N ^ 2 := by nlinarith
    have hND : N * X ≤ N ^ 2 * X * D := by
      have := le_mul_of_one_le (a := N * X) (by positivity) (one_le_mul (show 1 ≤ N by linarith) hD)
      nlinarith
    have := mul_le_mul hND (show ℓ ≤ 1 + ℓ by linarith) hℓ (by positivity)
    linarith
  linarith

private theorem gapTerm₃ (hN : 1 ≤ N) (hX : 1 ≤ X) (hD : 1 ≤ D) (hℓ : 0 ≤ ℓ) :
    3 * N ^ 2 + 6 * ℓ ≤ 9 * (N ^ 2 * X * D * (1 + ℓ)) := by
  have hW : 1 ≤ N ^ 2 * X * D := one_le_mul (one_le_mul (one_le_pow₀ hN) hX) hD
  have h1 : N ^ 2 ≤ N ^ 2 * X * D * (1 + ℓ) := by
    have := le_mul_of_one_le (a := N ^ 2) (by positivity)
      (one_le_mul (one_le_mul hX hD) (show 1 ≤ 1 + ℓ by linarith))
    linarith [show N ^ 2 * (X * D * (1 + ℓ)) = N ^ 2 * X * D * (1 + ℓ) by ring]
  have h2 : ℓ ≤ N ^ 2 * X * D * (1 + ℓ) := by
    have := mul_le_mul hW (show ℓ ≤ 1 + ℓ by linarith) hℓ (by positivity)
    linarith
  linarith

private theorem gapTerm₄ (hN : 1 ≤ N) (hD : 1 ≤ D) (hℓ : 0 ≤ ℓ) :
    4 * N ^ 3 ≤ 4 * (N ^ 3 * D * (1 + ℓ)) := by
  have := le_mul_of_one_le (a := N ^ 3) (by positivity) (one_le_mul hD (show 1 ≤ 1 + ℓ by linarith))
  linarith [show N ^ 3 * (D * (1 + ℓ)) = N ^ 3 * D * (1 + ℓ) by ring]

private theorem gapTerm₅ (hN : 1 ≤ N) (hG : 1 ≤ G) (hD : 1 ≤ D) (hℓ : 0 ≤ ℓ) :
    N ^ 2 * G * (3 * N ^ 3 + ℓ) * D ≤ 4 * (N ^ 5 * G * D * (1 + ℓ)) := by
  have h0 : 1 ≤ N ^ 3 := one_le_pow₀ hN
  have h1 : 3 * N ^ 3 + ℓ ≤ 4 * N ^ 3 * (1 + ℓ) := by nlinarith
  have h2 : 0 ≤ N ^ 2 * G * D := by positivity
  calc N ^ 2 * G * (3 * N ^ 3 + ℓ) * D = N ^ 2 * G * D * (3 * N ^ 3 + ℓ) := by ring
    _ ≤ N ^ 2 * G * D * (4 * N ^ 3 * (1 + ℓ)) := mul_le_mul_of_nonneg_left h1 h2
    _ = 4 * (N ^ 5 * G * D * (1 + ℓ)) := by ring

private theorem gapTerm₆ (hN : 1 ≤ N) (hX : 1 ≤ X) (hD : 1 ≤ D) (hℓ : 0 ≤ ℓ) :
    3 * N * X * (3 * N ^ 2 + ℓ) * D ≤ 12 * (N ^ 3 * X * D * (1 + ℓ)) := by
  have h0 : 1 ≤ N ^ 2 := one_le_pow₀ hN
  have h1 : 3 * N ^ 2 + ℓ ≤ 4 * N ^ 2 * (1 + ℓ) := by nlinarith
  have h2 : 0 ≤ 3 * N * X * D := by positivity
  calc 3 * N * X * (3 * N ^ 2 + ℓ) * D = 3 * N * X * D * (3 * N ^ 2 + ℓ) := by ring
    _ ≤ 3 * N * X * D * (4 * N ^ 2 * (1 + ℓ)) := mul_le_mul_of_nonneg_left h1 h2
    _ = 12 * (N ^ 3 * X * D * (1 + ℓ)) := by ring

private theorem gapTerm₇ (hN : 1 ≤ N) (hG : 1 ≤ G) (hX : 1 ≤ X) (hM : 1 ≤ M) (hP : 1 ≤ P)
    (hD : 1 ≤ D) (hℓ : 0 ≤ ℓ) :
    3 * X * D * (G + G * P * (20 * M ^ 3 + M + 2 * M ^ 2 * (2 * G + N ^ 2)) +
      G * P * (2 * M ^ 2 * (2 * N * X)) * ℓ + 1) ≤
      99 * (N ^ 2 * G ^ 2 * X ^ 2 * M ^ 3 * P * D * (1 + ℓ)) := by
  set Q := G ^ 2 * N ^ 2 * X * M ^ 3 * P with hQ
  have hN2 := one_le_pow₀ (n := 2) hN
  have hG2 := one_le_pow₀ (n := 2) hG
  have hM2 := one_le_pow₀ (n := 2) hM
  have hM3 := one_le_pow₀ (n := 3) hM
  have q1 : G ≤ Q := by
    have := le_mul_of_one_le (a := G) (by positivity)
      (one_le_mul (one_le_mul (one_le_mul (one_le_mul hG hN2) hX) hM3) hP)
    linarith [show G * (G * N ^ 2 * X * M ^ 3 * P) = Q by rw [hQ]; ring]
  have q2 : G * P * M ^ 3 ≤ Q := by
    have := le_mul_of_one_le (a := G * P * M ^ 3) (by positivity)
      (one_le_mul (one_le_mul hG hN2) hX)
    linarith [show G * P * M ^ 3 * (G * N ^ 2 * X) = Q by rw [hQ]; ring]
  have q3 : G * P * M ≤ Q := by
    have := le_mul_of_one_le (a := G * P * M) (by positivity)
      (one_le_mul (one_le_mul (one_le_mul hG hN2) hX) hM2)
    linarith [show G * P * M * (G * N ^ 2 * X * M ^ 2) = Q by rw [hQ]; ring]
  have q4 : G ^ 2 * P * M ^ 2 ≤ Q := by
    have := le_mul_of_one_le (a := G ^ 2 * P * M ^ 2) (by positivity)
      (one_le_mul (one_le_mul hN2 hX) hM)
    linarith [show G ^ 2 * P * M ^ 2 * (N ^ 2 * X * M) = Q by rw [hQ]; ring]
  have q5 : G * P * M ^ 2 * N ^ 2 ≤ Q := by
    have := le_mul_of_one_le (a := G * P * M ^ 2 * N ^ 2) (by positivity)
      (one_le_mul (one_le_mul hG hX) hM)
    linarith [show G * P * M ^ 2 * N ^ 2 * (G * X * M) = Q by rw [hQ]; ring]
  have q6 : G * P * M ^ 2 * N * X ≤ Q := by
    have := le_mul_of_one_le (a := G * P * M ^ 2 * N * X) (by positivity)
      (one_le_mul (one_le_mul hG hN) hM)
    linarith [show G * P * M ^ 2 * N * X * (G * N * M) = Q by rw [hQ]; ring]
  have q7 : 1 ≤ Q := hG.trans q1
  have h6 : G * P * M ^ 2 * N * X * ℓ ≤ Q * ℓ := mul_le_mul_of_nonneg_right q6 hℓ
  have hQℓ : 0 ≤ Q * ℓ := by positivity
  have inner : G + G * P * (20 * M ^ 3 + M + 2 * M ^ 2 * (2 * G + N ^ 2)) +
      G * P * (2 * M ^ 2 * (2 * N * X)) * ℓ + 1 ≤ 33 * (Q * (1 + ℓ)) := by
    have e : G + G * P * (20 * M ^ 3 + M + 2 * M ^ 2 * (2 * G + N ^ 2)) +
        G * P * (2 * M ^ 2 * (2 * N * X)) * ℓ + 1 =
        G + 20 * (G * P * M ^ 3) + G * P * M + 4 * (G ^ 2 * P * M ^ 2) +
          2 * (G * P * M ^ 2 * N ^ 2) + 4 * (G * P * M ^ 2 * N * X * ℓ) + 1 := by ring
    rw [e, mul_add, mul_one]
    linarith
  have h2 : 0 ≤ 3 * X * D := by positivity
  calc _ ≤ 3 * X * D * (33 * (Q * (1 + ℓ))) := mul_le_mul_of_nonneg_left inner h2
    _ = 99 * (N ^ 2 * G ^ 2 * X ^ 2 * M ^ 3 * P * D * (1 + ℓ)) := by rw [hQ]; ring

private theorem gapTerm₈ (hN : 1 ≤ N) (hG : 1 ≤ G) (hX : 1 ≤ X) (hE : 1 ≤ E) (hD : 1 ≤ D)
    (hℓ : 0 ≤ ℓ) :
    2 * N * G * D * (1 + 2 * (5 * G + 2 * N ^ 2 + 1 + G * (G * E + 1)) + 2 * (4 * N * X) * ℓ) ≤
      58 * (N ^ 3 * G ^ 3 * X * E * D * (1 + ℓ)) := by
  set Q := G ^ 2 * N ^ 2 * X * E with hQ
  have hN2 := one_le_pow₀ (n := 2) hN
  have hG2 := one_le_pow₀ (n := 2) hG
  have r1 : G ≤ Q := by
    have := le_mul_of_one_le (a := G) (by positivity)
      (one_le_mul (one_le_mul (one_le_mul hG hN2) hX) hE)
    linarith [show G * (G * N ^ 2 * X * E) = Q by rw [hQ]; ring]
  have r2 : N ^ 2 ≤ Q := by
    have := le_mul_of_one_le (a := N ^ 2) (by positivity) (one_le_mul (one_le_mul hG2 hX) hE)
    linarith [show N ^ 2 * (G ^ 2 * X * E) = Q by rw [hQ]; ring]
  have r3 : G ^ 2 * E ≤ Q := by
    have := le_mul_of_one_le (a := G ^ 2 * E) (by positivity) (one_le_mul hN2 hX)
    linarith [show G ^ 2 * E * (N ^ 2 * X) = Q by rw [hQ]; ring]
  have r4 : N * X ≤ Q := by
    have := le_mul_of_one_le (a := N * X) (by positivity) (one_le_mul (one_le_mul hG2 hN) hE)
    linarith [show N * X * (G ^ 2 * N * E) = Q by rw [hQ]; ring]
  have r5 : 1 ≤ Q := hG.trans r1
  have h6 : N * X * ℓ ≤ Q * ℓ := mul_le_mul_of_nonneg_right r4 hℓ
  have hQℓ : 0 ≤ Q * ℓ := by positivity
  have inner : 1 + 2 * (5 * G + 2 * N ^ 2 + 1 + G * (G * E + 1)) + 2 * (4 * N * X) * ℓ ≤
      29 * (Q * (1 + ℓ)) := by
    have e : 1 + 2 * (5 * G + 2 * N ^ 2 + 1 + G * (G * E + 1)) + 2 * (4 * N * X) * ℓ =
        3 + 12 * G + 4 * N ^ 2 + 2 * (G ^ 2 * E) + 8 * (N * X * ℓ) := by ring
    rw [e, mul_add, mul_one]
    linarith
  have h2 : 0 ≤ 2 * N * G * D := by positivity
  calc _ ≤ 2 * N * G * D * (29 * (Q * (1 + ℓ))) := mul_le_mul_of_nonneg_left inner h2
    _ = 58 * (N ^ 3 * G ^ 3 * X * E * D * (1 + ℓ)) := by rw [hQ]; ring

end Terms

/-- **A product bound for the threshold of Theorem 8.1**:
`log C₂ ≤ 200 n⁷ 8ⁿ R^{2n} m³ (m/ε)^m / (ε δ) · (1 + ℓ)`, `m` the number of blocks and `ε` of
(14.1). -/
theorem gapThreshold_le {n R : ℕ} {δ ℓ : ℝ} (hn : 1 ≤ n) (hR : 1 ≤ R) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hℓ : 0 ≤ ℓ) :
    gapThreshold n R δ ℓ ≤ 200 * ((n : ℝ) ^ 7 * ((2 : ℝ) ^ n) ^ 3 * ((R : ℝ) ^ n) ^ 2 *
      (gapBlocks n R δ : ℝ) ^ 3 * ((gapBlocks n R δ : ℝ) * (gapEps n δ)⁻¹) ^ gapBlocks n R δ *
      (gapEps n δ)⁻¹ * δ⁻¹) * (1 + ℓ) := by
  have hε0 := gapEps_pos hn hδ
  have hε1 := gapEps_le_one hn hδ1
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hM : (1 : ℝ) ≤ gapBlocks n R δ := by
    have : 1 ≤ gapBlocks n R δ := Nat.le_add_left 1 _
    exact_mod_cast this
  rw [gapThreshold]
  unfold thetaOneA thetaOneB thetaTwoA thetaTwoB
  simp only [div_eq_mul_inv]
  set m := gapBlocks n R δ with hm
  set ε := gapEps n δ
  set N : ℝ := (n : ℝ)
  set G : ℝ := 2 ^ n
  set X : ℝ := (R : ℝ) ^ n
  set M : ℝ := (m : ℝ)
  set E : ℝ := ε⁻¹
  set D : ℝ := δ⁻¹
  set P : ℝ := (M * E) ^ m
  have hG : 1 ≤ G := one_le_pow₀ (by norm_num)
  have hX : 1 ≤ X := one_le_pow₀ (by exact_mod_cast hR)
  have hE : 1 ≤ E := (one_le_inv₀ hε0).2 hε1
  have hD : 1 ≤ D := (one_le_inv₀ hδ).2 hδ1
  have hP : 1 ≤ P := one_le_pow₀ (one_le_mul hM hE)
  have hu : 0 ≤ 1 + ℓ := by linarith
  set Z := N ^ 7 * G ^ 3 * X ^ 2 * M ^ 3 * P * E * D with hZ
  have hN2 := one_le_pow₀ (n := 2) hN
  have hN4 := one_le_pow₀ (n := 4) hN
  have hG2 := one_le_pow₀ (n := 2) hG
  have hG3 := one_le_pow₀ (n := 3) hG
  have hX2 := one_le_pow₀ (n := 2) hX
  have hM3 := one_le_pow₀ (n := 3) hM
  -- every monomial is at most `Z`
  have k1 : N ^ 2 * X * D ≤ Z := by
    have := le_mul_of_one_le (a := N ^ 2 * X * D) (by positivity)
      (one_le_mul (one_le_mul (one_le_mul (one_le_mul (one_le_mul (one_le_pow₀ (n := 5) hN) hG3) hX)
        hM3) hP) hE)
    linarith [show N ^ 2 * X * D * (N ^ 5 * G ^ 3 * X * M ^ 3 * P * E) = Z by rw [hZ]; ring]
  have k2 : N ^ 3 * D ≤ Z := by
    have := le_mul_of_one_le (a := N ^ 3 * D) (by positivity)
      (one_le_mul (one_le_mul (one_le_mul (one_le_mul (one_le_mul hN4 hG3) hX2) hM3) hP) hE)
    linarith [show N ^ 3 * D * (N ^ 4 * G ^ 3 * X ^ 2 * M ^ 3 * P * E) = Z by rw [hZ]; ring]
  have k3 : N ^ 5 * G * D ≤ Z := by
    have := le_mul_of_one_le (a := N ^ 5 * G * D) (by positivity)
      (one_le_mul (one_le_mul (one_le_mul (one_le_mul (one_le_mul hN2 hG2) hX2) hM3) hP) hE)
    linarith [show N ^ 5 * G * D * (N ^ 2 * G ^ 2 * X ^ 2 * M ^ 3 * P * E) = Z by rw [hZ]; ring]
  have k4 : N ^ 3 * X * D ≤ Z := by
    have := le_mul_of_one_le (a := N ^ 3 * X * D) (by positivity)
      (one_le_mul (one_le_mul (one_le_mul (one_le_mul (one_le_mul hN4 hG3) hX) hM3) hP) hE)
    linarith [show N ^ 3 * X * D * (N ^ 4 * G ^ 3 * X * M ^ 3 * P * E) = Z by rw [hZ]; ring]
  have k5 : N ^ 2 * G ^ 2 * X ^ 2 * M ^ 3 * P * D ≤ Z := by
    have := le_mul_of_one_le (a := N ^ 2 * G ^ 2 * X ^ 2 * M ^ 3 * P * D) (by positivity)
      (one_le_mul (one_le_mul (one_le_pow₀ (n := 5) hN) hG) hE)
    linarith [show N ^ 2 * G ^ 2 * X ^ 2 * M ^ 3 * P * D * (N ^ 5 * G * E) = Z by rw [hZ]; ring]
  have k6 : N ^ 3 * G ^ 3 * X * E * D ≤ Z := by
    have := le_mul_of_one_le (a := N ^ 3 * G ^ 3 * X * E * D) (by positivity)
      (one_le_mul (one_le_mul (one_le_mul hN4 hX) hM3) hP)
    linarith [show N ^ 3 * G ^ 3 * X * E * D * (N ^ 4 * X * M ^ 3 * P) = Z by rw [hZ]; ring]
  have z := fun (a : ℝ) (h : a ≤ Z) ↦ mul_le_mul_of_nonneg_right h hu
  have hZu : 0 ≤ Z * (1 + ℓ) := by positivity
  calc _ ≤ 2 * (N ^ 2 * X * D * (1 + ℓ)) + 6 * (N ^ 2 * X * D * (1 + ℓ)) +
          9 * (N ^ 2 * X * D * (1 + ℓ)) + 4 * (N ^ 3 * D * (1 + ℓ)) +
          4 * (N ^ 5 * G * D * (1 + ℓ)) + 12 * (N ^ 3 * X * D * (1 + ℓ)) +
          99 * (N ^ 2 * G ^ 2 * X ^ 2 * M ^ 3 * P * D * (1 + ℓ)) +
          58 * (N ^ 3 * G ^ 3 * X * E * D * (1 + ℓ)) :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          (gapTerm₁ hN hX hD hℓ) (gapTerm₂ hN hX hD hℓ)) (gapTerm₃ hN hX hD hℓ))
          (gapTerm₄ hN hD hℓ)) (gapTerm₅ hN hG hD hℓ)) (gapTerm₆ hN hX hD hℓ))
          (gapTerm₇ hN hG hX hM hP hD hℓ)) (gapTerm₈ hN hG hX hE hD hℓ)
    _ ≤ 200 * Z * (1 + ℓ) := by
        have := z _ k1; have := z _ k2; have := z _ k3; have := z _ k4; have := z _ k5
        have := z _ k6
        nlinarith

/-! ### The bases `Y` and `B` -/

/-- **`Y = 640 n³ 2ⁿ mb / δ`**, the base of the count; `μ = log Y` (`countLog`). -/
noncomputable def countBase (n R : ℕ) (δ : ℝ) : ℝ := 640 * n ^ 3 * 2 ^ n * chainBound n R δ / δ

/-- **`μ = log(640 n³ 2ⁿ mb / δ)`**. -/
noncomputable def countLog (n R : ℕ) (δ : ℝ) : ℝ := Real.log (countBase n R δ)

section Bases

variable {n R : ℕ} {δ : ℝ}

theorem one_le_heightBase (hn : 1 ≤ n) (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 ≤ 64 * (n : ℝ) * R / δ := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : (1 : ℝ) ≤ R := by exact_mod_cast hR
  rw [le_div_iff₀ hδ]
  nlinarith

theorem log_heightBase_nonneg (hn : 1 ≤ n) (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ Real.log (64 * (n : ℝ) * R / δ) :=
  Real.log_nonneg (one_le_heightBase hn hR hδ hδ1)

theorem two_le_chainBound (hn : 1 ≤ n) (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    2 ≤ chainBound n R δ := by
  have := log_heightBase_nonneg hn hR hδ hδ1
  rw [chainBound]
  have : 0 ≤ 64000 * (n : ℝ) ^ 8 * 4 ^ n / δ ^ 2 := by positivity
  nlinarith

/-- `4 n² log B ≤ mb`. -/
theorem sq_mul_log_le_chainBound (hn : 1 ≤ n) (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    4 * n ^ 2 * Real.log (64 * (n : ℝ) * R / δ) ≤ chainBound n R δ := by
  have hl := log_heightBase_nonneg hn hR hδ hδ1
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 4 * (n : ℝ) ^ 2 ≤ 64000 * n ^ 8 * 4 ^ n / δ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have hd2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
    have h4 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
    have h6 : (n : ℝ) ^ 2 ≤ n ^ 8 := pow_le_pow_right₀ hN (by norm_num)
    have h8 : (n : ℝ) ^ 2 * 1 ≤ n ^ 8 * 4 ^ n := mul_le_mul h6 h4 zero_le_one (by positivity)
    nlinarith
  rw [chainBound]
  nlinarith

theorem one_le_countBase (hn : 1 ≤ n) (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 ≤ countBase n R δ := by
  have hm := two_le_chainBound hn hR hδ hδ1
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [countBase, le_div_iff₀ hδ]
  have : (1 : ℝ) ≤ n ^ 3 * 2 ^ n := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN)
    (one_le_pow₀ (by norm_num))
  nlinarith

/-- `Y ≥ (80 n³ 2ⁿ / δ) mb`, and `80 n³ 2ⁿ / δ ≥ 1`. -/
theorem le_countBase (hn : 1 ≤ n) (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    80 * n ^ 3 * 2 ^ n / δ * chainBound n R δ ≤ countBase n R δ := by
  have hm := two_le_chainBound hn hR hδ hδ1
  rw [countBase]
  have : 0 ≤ (n : ℝ) ^ 3 * 2 ^ n * chainBound n R δ / δ := by positivity
  have e : 640 * (n : ℝ) ^ 3 * 2 ^ n * chainBound n R δ / δ =
      8 * (80 * n ^ 3 * 2 ^ n / δ * chainBound n R δ) := by ring
  rw [e]
  have : 0 ≤ 80 * (n : ℝ) ^ 3 * 2 ^ n / δ * chainBound n R δ := by positivity
  linarith

theorem one_le_countLog (hn : 1 ≤ n) (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 ≤ countLog n R δ := by
  rw [countLog, Real.le_log_iff_exp_le (zero_lt_one.trans_le (one_le_countBase hn hR hδ hδ1))]
  have hm := two_le_chainBound hn hR hδ hδ1
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9).le.trans (by norm_num)
  refine h3.trans ?_
  rw [countBase, le_div_iff₀ hδ]
  have : (1 : ℝ) ≤ n ^ 3 * 2 ^ n := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN)
    (one_le_pow₀ (by norm_num))
  nlinarith

end Bases

/-! ### The threshold for the quotients -/

section Quotients

variable {n R p : ℕ} {δ : ℝ}

/-- `K = 80 n³ 2ⁿ / δ ≤ Y`. -/
theorem le_countBase' (hn : 1 ≤ n) (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    80 * (n : ℝ) ^ 3 * 2 ^ n / δ ≤ countBase n R δ := by
  have h := le_countBase hn hR hδ hδ1
  have hm := two_le_chainBound hn hR hδ hδ1
  have : 0 ≤ 80 * (n : ℝ) ^ 3 * 2 ^ n / δ := by positivity
  nlinarith

theorem one_le_K (hn : 1 ≤ n) (hδ : 0 < δ) (hδ1 : δ ≤ 1) : 1 ≤ 80 * (n : ℝ) ^ 3 * 2 ^ n / δ := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : (1 : ℝ) ≤ n ^ 3 * 2 ^ n :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN) (one_le_pow₀ (by norm_num))
  rw [le_div_iff₀ hδ]
  nlinarith

theorem chainBound_le_countBase (hn : 1 ≤ n) (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    chainBound n R δ ≤ countBase n R δ := by
  have h := le_countBase hn hR hδ hδ1
  have hK := one_le_K hn hδ hδ1
  have hm := two_le_chainBound hn hR hδ hδ1
  nlinarith

theorem cast_le_countBase (hn : 1 ≤ n) (hpn : p ≤ n) (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (p : ℝ) ≤ countBase n R δ := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpn' : (p : ℝ) ≤ n := by exact_mod_cast hpn
  have h1 : (n : ℝ) ≤ n ^ 3 := le_self_pow₀ hN (by norm_num)
  have h2 : (n : ℝ) ^ 3 ≤ 80 * n ^ 3 * 2 ^ n / δ := by
    rw [le_div_iff₀ hδ]
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have : 0 ≤ (n : ℝ) ^ 3 := by positivity
    nlinarith
  linarith [le_countBase' hn hR hδ hδ1]

theorem two_pow_le_countBase (hn : 1 ≤ n) (hpn : p ≤ n) (hR : 1 ≤ R) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) : (2 : ℝ) ^ p ≤ countBase n R δ := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (2 : ℝ) ^ p ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hpn
  have h2 : (2 : ℝ) ^ n ≤ 80 * n ^ 3 * 2 ^ n / δ := by
    rw [le_div_iff₀ hδ]
    have : (1 : ℝ) ≤ n ^ 3 := one_le_pow₀ hN
    have : 0 ≤ (2 : ℝ) ^ n := by positivity
    nlinarith
  linarith [le_countBase' hn hR hδ hδ1]

theorem inv_gapEps_le (hn : 1 ≤ n) (hp : 1 ≤ p) (hpn : p ≤ n) (hδ : 0 < δ) :
    (gapEps p (δ / (2 * n)))⁻¹ ≤ 80 * (n : ℝ) ^ 3 * 2 ^ n / δ := by
  have hpn' : (p : ℝ) ≤ n := by exact_mod_cast hpn
  rw [gapEps_eq, inv_div]
  refine div_le_div_of_nonneg_right ?_ hδ.le
  calc 80 * (n : ℝ) * (p : ℝ) ^ 2 * (2 : ℝ) ^ p ≤ 80 * (n : ℝ) * (n : ℝ) ^ 2 * (2 : ℝ) ^ n := by
        gcongr
        exact one_le_two
    _ = 80 * (n : ℝ) ^ 3 * 2 ^ n := by ring

theorem inv_div_le_countBase (hn : 1 ≤ n) (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (δ / (2 * n))⁻¹ ≤ countBase n R δ := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [inv_div]
  have h : 2 * (n : ℝ) / δ ≤ 80 * n ^ 3 * 2 ^ n / δ := by
    refine div_le_div_of_nonneg_right ?_ hδ.le
    have h1 : (n : ℝ) ≤ n ^ 3 := le_self_pow₀ hN (by norm_num)
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have : 0 ≤ (n : ℝ) ^ 3 := by positivity
    nlinarith
  linarith [le_countBase' hn hR hδ hδ1]

theorem pow_gapBlocks_le (hn : 2 ≤ n) (hp : 1 ≤ p) (hpn : p ≤ n) (hR : 1 ≤ R) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ((gapBlocks p (R ^ n) (δ / (2 * n)) : ℝ) * (gapEps p (δ / (2 * n)))⁻¹) ^
      gapBlocks p (R ^ n) (δ / (2 * n)) ≤ countBase n R δ ^ chainBound n R δ := by
  have hn1 : 1 ≤ n := by omega
  have hm := gapBlocks_le_chainBound hn hp hpn hR hδ hδ1
  have hε := inv_gapEps_le hn1 hp hpn hδ
  have hε0 : 0 < gapEps p (δ / (2 * n)) := gapEps_pos hp (by positivity)
  have hY := le_countBase hn1 hR hδ hδ1
  have hY1 := one_le_countBase hn1 hR hδ hδ1
  have hb : (gapBlocks p (R ^ n) (δ / (2 * n)) : ℝ) * (gapEps p (δ / (2 * n)))⁻¹ ≤
      countBase n R δ := by
    have : (gapBlocks p (R ^ n) (δ / (2 * n)) : ℝ) * (gapEps p (δ / (2 * n)))⁻¹ ≤
        chainBound n R δ * (80 * (n : ℝ) ^ 3 * 2 ^ n / δ) :=
      mul_le_mul hm hε (by positivity) (by linarith [two_le_chainBound hn1 hR hδ hδ1])
    linarith
  calc _ ≤ countBase n R δ ^ gapBlocks p (R ^ n) (δ / (2 * n)) :=
        pow_le_pow_left₀ (by positivity) hb _
    _ = countBase n R δ ^ ((gapBlocks p (R ^ n) (δ / (2 * n)) : ℕ) : ℝ) :=
        (Real.rpow_natCast _ _).symm
    _ ≤ countBase n R δ ^ chainBound n R δ := Real.rpow_le_rpow_of_exponent_le hY1 hm

theorem cast_pow_le_heightBase (hn : 1 ≤ n) (hpn : p ≤ n) (hR : 1 ≤ R) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) : (((R ^ n : ℕ) : ℝ)) ^ p ≤ (64 * (n : ℝ) * R / δ) ^ (n ^ 2) := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hBR : (R : ℝ) ≤ 64 * n * R / δ := by
    rw [le_div_iff₀ hδ]
    nlinarith
  rw [Nat.cast_pow, ← pow_mul, sq]
  calc (R : ℝ) ^ (n * p) ≤ R ^ (n * n) := pow_le_pow_right₀ hR1 (Nat.mul_le_mul_left _ hpn)
    _ ≤ (64 * (n : ℝ) * R / δ) ^ (n * n) := pow_le_pow_left₀ (by linarith) hBR _

theorem one_add_le_heightBase (hn : 1 ≤ n) (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 + (8 * (R : ℝ)) ^ n * (Real.log 2 + 1) ≤ 3 * (64 * (n : ℝ) * R / δ) ^ (n ^ 2) := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hB1 := one_le_heightBase hn hR hδ hδ1
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h8 : 8 * (R : ℝ) ≤ 64 * n * R / δ := by
    rw [le_div_iff₀ hδ]
    nlinarith
  have hnn : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
  have h8n : (8 * (R : ℝ)) ^ n ≤ (64 * (n : ℝ) * R / δ) ^ (n ^ 2) :=
    (pow_le_pow_left₀ (by positivity) h8 n).trans (pow_le_pow_right₀ hB1 hnn)
  have h1 : (1 : ℝ) ≤ (8 * R) ^ n := one_le_pow₀ (by linarith)
  nlinarith

private theorem prod_le_of_le {a g X m P E D u Y W B : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g)
    (hX : 0 ≤ X) (hm : 0 ≤ m) (hP : 0 ≤ P) (hE : 0 ≤ E) (hD : 0 ≤ D) (hu : 0 ≤ u)
    (h1 : a ≤ Y) (h2 : g ≤ Y) (h3 : X ≤ B) (h4 : m ≤ Y) (h5 : P ≤ W) (h6 : E ≤ Y) (h7 : D ≤ Y)
    (h8 : u ≤ 3 * B) :
    200 * (a ^ 7 * g ^ 3 * X ^ 2 * m ^ 3 * P * E * D) * u ≤ 600 * (Y ^ 15 * W * B ^ 3) := by
  have hY0 : 0 ≤ Y := ha.trans h1
  have hW0 : 0 ≤ W := hP.trans h5
  have hB0 : 0 ≤ B := hX.trans h3
  calc 200 * (a ^ 7 * g ^ 3 * X ^ 2 * m ^ 3 * P * E * D) * u
      ≤ 200 * (Y ^ 7 * Y ^ 3 * B ^ 2 * Y ^ 3 * W * Y * Y) * (3 * B) := by
        gcongr
    _ = 600 * (Y ^ 15 * W * B ^ 3) := by ring

/-- **The threshold of Theorem 8.1 for a quotient** with `p ≤ n` variables, `Rⁿ` forms, `δ / 2n`
and `ℓ = (8R)ⁿ (log 2 + 1)`: at most `600 Y^{15} Y^{M} B^{3n²}`. -/
theorem gapThreshold_quot_le (hn : 2 ≤ n) (hp : 1 ≤ p) (hpn : p ≤ n) (hR : 1 ≤ R)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    gapThreshold p (R ^ n) (δ / (2 * n)) ((8 * R) ^ n * (Real.log 2 + 1)) ≤
      600 * (countBase n R δ ^ 15 * countBase n R δ ^ chainBound n R δ *
        ((64 * (n : ℝ) * R / δ) ^ (n ^ 2)) ^ 3) := by
  have hn1 : 1 ≤ n := by omega
  have hδ' : 0 < δ / (2 * n) := by positivity
  have hδ'1 : δ / (2 * n) ≤ 1 := by
    have : (2 : ℝ) ≤ 2 * n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      linarith
    rw [div_le_one (by positivity)]
    linarith
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hℓ : 0 ≤ (8 * (R : ℝ)) ^ n * (Real.log 2 + 1) := by positivity
  have hε0 : 0 < gapEps p (δ / (2 * n)) := gapEps_pos hp hδ'
  refine (gapThreshold_le (n := p) (R := R ^ n) hp (Nat.one_le_pow _ _ hR) hδ' hδ'1 hℓ).trans ?_
  refine prod_le_of_le (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (cast_le_countBase hn1 hpn hR hδ hδ1) (two_pow_le_countBase hn1 hpn hR hδ hδ1)
    (cast_pow_le_heightBase hn1 hpn hR hδ hδ1)
    ((gapBlocks_le_chainBound hn hp hpn hR hδ hδ1).trans (chainBound_le_countBase hn1 hR hδ hδ1))
    (pow_gapBlocks_le hn hp hpn hR hδ hδ1)
    ((inv_gapEps_le hn1 hp hpn hδ).trans (le_countBase' hn1 hR hδ hδ1))
    (inv_div_le_countBase hn1 hR hδ hδ1) (one_add_le_heightBase hn1 hR hδ hδ1)

end Quotients

/-! ### The threshold ratio -/

section Bound

variable {n R : ℕ} {δ : ℝ}

/-- `V = Y^{15} Y^{M} (B^{n²})³ ≥ 1`. -/
theorem one_le_quotBase (hn : 1 ≤ n) (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 ≤ countBase n R δ ^ 15 * countBase n R δ ^ chainBound n R δ *
      ((64 * (n : ℝ) * R / δ) ^ (n ^ 2)) ^ 3 := by
  have hY := one_le_countBase hn hR hδ hδ1
  have hB := one_le_heightBase hn hR hδ hδ1
  have hm : 0 ≤ chainBound n R δ := by linarith [two_le_chainBound hn hR hδ hδ1]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hY)
    (Real.one_le_rpow hY hm)) (one_le_pow₀ (one_le_pow₀ hB))

theorem quotTerm₂_le (hn : 1 ≤ n) (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    2 * n / δ * (Real.log n + (4 * R) ^ n * (Real.log 2 + 1) + 1) ≤
      4 * (countBase n R δ * (64 * (n : ℝ) * R / δ) ^ (n ^ 2)) := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hB1 := one_le_heightBase hn hR hδ hδ1
  have hY := inv_div_le_countBase hn hR hδ hδ1
  rw [inv_div] at hY
  set B : ℝ := 64 * n * R / δ
  have hnn : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
  have hBn : B ≤ B ^ (n ^ 2) := le_self_pow₀ hB1 (by positivity)
  have hnB : (n : ℝ) ≤ B := by
    simp only [B]
    rw [le_div_iff₀ hδ]
    nlinarith
  have h4 : (4 * (R : ℝ)) ^ n ≤ B ^ (n ^ 2) := by
    have : 4 * (R : ℝ) ≤ B := by
      simp only [B]
      rw [le_div_iff₀ hδ]
      nlinarith
    exact (pow_le_pow_left₀ (by positivity) this n).trans (pow_le_pow_right₀ hB1 hnn)
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hlogn : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hln0 : 0 ≤ Real.log n := Real.log_nonneg hN
  have hinner : Real.log n + (4 * R) ^ n * (Real.log 2 + 1) + 1 ≤ 4 * B ^ (n ^ 2) := by
    have : (4 * (R : ℝ)) ^ n * (Real.log 2 + 1) ≤ 2 * B ^ (n ^ 2) := by nlinarith
    have : (1 : ℝ) ≤ B ^ (n ^ 2) := one_le_pow₀ hB1
    linarith
  have h2n : 0 ≤ 2 * (n : ℝ) / δ := by positivity
  calc 2 * n / δ * (Real.log n + (4 * R) ^ n * (Real.log 2 + 1) + 1)
      ≤ countBase n R δ * (4 * B ^ (n ^ 2)) := mul_le_mul hY hinner (by positivity)
        (zero_le_one.trans (one_le_countBase hn hR hδ hδ1))
    _ = 4 * (countBase n R δ * B ^ (n ^ 2)) := by ring

theorem quotTerm₃_le (hn : 1 ≤ n) (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    2 * n / δ * ((8 * R) ^ n * R ^ n * (Real.log 2 + 1)) ≤
      2 * (countBase n R δ * ((64 * (n : ℝ) * R / δ) ^ (n ^ 2)) ^ 2) := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hB1 := one_le_heightBase hn hR hδ hδ1
  have hY := inv_div_le_countBase hn hR hδ hδ1
  rw [inv_div] at hY
  set B : ℝ := 64 * n * R / δ
  have hnn : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
  have h8 : (8 * (R : ℝ)) ^ n * R ^ n ≤ (B ^ (n ^ 2)) ^ 2 := by
    have hRB : 8 * (R : ℝ) ≤ B := by
      simp only [B]
      rw [le_div_iff₀ hδ]
      nlinarith
    have hRB' : (R : ℝ) ≤ B := by linarith
    have hBn : B ^ n ≤ B ^ (n ^ 2) := pow_le_pow_right₀ hB1 hnn
    calc (8 * (R : ℝ)) ^ n * R ^ n ≤ B ^ n * B ^ n :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hRB n)
            (pow_le_pow_left₀ (by positivity) hRB' n) (by positivity) (by positivity)
      _ ≤ B ^ (n ^ 2) * B ^ (n ^ 2) := mul_le_mul hBn hBn (by positivity) (by positivity)
      _ = (B ^ (n ^ 2)) ^ 2 := by ring
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hinner : (8 * (R : ℝ)) ^ n * R ^ n * (Real.log 2 + 1) ≤ 2 * (B ^ (n ^ 2)) ^ 2 := by
    have : 0 ≤ (8 * (R : ℝ)) ^ n * R ^ n := by positivity
    nlinarith
  calc 2 * n / δ * ((8 * R) ^ n * R ^ n * (Real.log 2 + 1))
      ≤ countBase n R δ * (2 * (B ^ (n ^ 2)) ^ 2) := mul_le_mul hY hinner (by positivity)
        (zero_le_one.trans (one_le_countBase hn hR hδ hδ1))
    _ = 2 * (countBase n R δ * (B ^ (n ^ 2)) ^ 2) := by ring

/-- **The threshold at `ℓ = 1`** is at most `(600 n + 7) V`. -/
theorem quotThreshold_one_le (hn : 2 ≤ n) (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    quotThreshold n R δ 1 ≤ (600 * n + 7) * (countBase n R δ ^ 15 *
      countBase n R δ ^ chainBound n R δ * ((64 * (n : ℝ) * R / δ) ^ (n ^ 2)) ^ 3) := by
  have hn1 : 1 ≤ n := by omega
  set V := countBase n R δ ^ 15 * countBase n R δ ^ chainBound n R δ *
    ((64 * (n : ℝ) * R / δ) ^ (n ^ 2)) ^ 3 with hV
  set Y := countBase n R δ
  set B := (64 * (n : ℝ) * R / δ) ^ (n ^ 2)
  have hY1 : 1 ≤ Y := one_le_countBase hn1 hR hδ hδ1
  have hB1 : 1 ≤ B := one_le_pow₀ (one_le_heightBase hn1 hR hδ hδ1)
  have hW1 : 1 ≤ Y ^ chainBound n R δ :=
    Real.one_le_rpow hY1 (by linarith [two_le_chainBound hn1 hR hδ hδ1])
  have hV1 : 1 ≤ V := one_le_quotBase hn1 hR hδ hδ1
  have hYV : Y * B ≤ V := by
    have h1 : Y ≤ Y ^ 15 := le_self_pow₀ hY1 (by norm_num)
    have h2 : B ≤ B ^ 3 := le_self_pow₀ hB1 (by norm_num)
    calc Y * B = Y * 1 * B := by ring
      _ ≤ Y ^ 15 * Y ^ chainBound n R δ * B ^ 3 := by gcongr
  have hYV2 : Y * B ^ 2 ≤ V := by
    have h1 : Y ≤ Y ^ 15 := le_self_pow₀ hY1 (by norm_num)
    have h2 : B ^ 2 ≤ B ^ 3 := pow_le_pow_right₀ hB1 (by norm_num)
    calc Y * B ^ 2 = Y * 1 * B ^ 2 := by ring
      _ ≤ Y ^ 15 * Y ^ chainBound n R δ * B ^ 3 := by gcongr
  have hsum : ∑ p ∈ Icc 1 n, gapThreshold p (R ^ n) (δ / (2 * n)) ((8 * R) ^ n *
      (Real.log 2 + 1)) ≤ n * (600 * V) := by
    calc _ ≤ ∑ _p ∈ Icc 1 n, 600 * V := sum_le_sum fun p hp ↦
          gapThreshold_quot_le hn (mem_Icc.1 hp).1 (mem_Icc.1 hp).2 hR hδ hδ1
      _ = n * (600 * V) := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  have h2 := quotTerm₂_le hn1 hR hδ hδ1
  have h3 := quotTerm₃_le hn1 hR hδ hδ1
  rw [quotThreshold]
  nlinarith

/-- `δ / log 2 ≤ 2`. -/
theorem div_log_two_le (hδ1 : δ ≤ 1) : δ / Real.log 2 ≤ 2 := by
  have h := Real.log_two_gt_d9
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **`intervalBound ≤ (R + 2) · quotThreshold n R δ 1`**, and it is at least `1`. -/
theorem intervalBound_le (hn : 1 ≤ n) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    intervalBound n R δ ≤ (R + 2) * quotThreshold n R δ 1 := by
  have h0 := quotThreshold_pos (R := R) hn hδ (le_refl (0 : ℝ))
  have hmono := quotThreshold_mono (R := R) hn hδ (zero_le_one : (0 : ℝ) ≤ 1)
  have hd := div_log_two_le hδ1
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  rw [intervalBound, mul_div_assoc]
  nlinarith

theorem one_le_intervalBound (hn : 1 ≤ n) (hR : 1 ≤ R) (hδ : 0 < δ) :
    1 ≤ intervalBound n R δ := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h3 := (terms_le_quotThreshold (R := R) hn le_rfl hδ (le_refl (0 : ℝ))).2.2
  have hmono := quotThreshold_mono (R := R) hn hδ (zero_le_one : (0 : ℝ) ≤ 1)
  have hl2 := Real.log_two_gt_d9
  have h8 : (1 : ℝ) ≤ (8 * R) ^ n * R ^ n :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ hR1)
  rw [intervalBound]
  have hR2 : 0 ≤ (R : ℝ) * (quotThreshold n R δ 1 - quotThreshold n R δ 0) :=
    mul_nonneg (by linarith) (by linarith)
  have hq : 2 * n / δ * Real.log 2 ≤ quotThreshold n R δ 0 := by
    refine le_trans ?_ h3.le
    rw [add_zero]
    have hpos : 0 ≤ 2 * n / δ * Real.log 2 := by positivity
    calc 2 * n / δ * Real.log 2 = 2 * n / δ * (1 * Real.log 2) := by ring
      _ ≤ 2 * n / δ * ((8 * R) ^ n * R ^ n * Real.log 2) := by gcongr
  have : 1 ≤ quotThreshold n R δ 0 * δ / Real.log 2 := by
    rw [le_div_iff₀ (by linarith), one_mul]
    have e : 2 * n / δ * Real.log 2 * δ = 2 * n * Real.log 2 := by field_simp
    have := mul_le_mul_of_nonneg_right hq hδ.le
    nlinarith
  linarith

end Bound

/-! ### The closed form -/

section ClosedForm

variable {n R : ℕ} {δ : ℝ}

theorem one_le_log_heightBase (hn : 2 ≤ n) (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 ≤ Real.log (64 * (n : ℝ) * R / δ) := by
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  rw [Real.le_log_iff_exp_le (by positivity)]
  have he := Real.exp_one_lt_d9
  have : (3 : ℝ) ≤ 64 * n * R / δ := by
    rw [le_div_iff₀ hδ]
    nlinarith
  linarith

theorem sixteen_le_chainBound (hn : 2 ≤ n) (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    16 ≤ chainBound n R δ := by
  have h := sq_mul_log_le_chainBound (by omega : 1 ≤ n) hR hδ hδ1
  have hl := one_le_log_heightBase hn hR hδ hδ1
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : (16 : ℝ) ≤ 4 * n ^ 2 := by nlinarith
  nlinarith

/-- **`log intervalBound ≤ 3 M μ`**. -/
theorem log_intervalBound_le (hn : 2 ≤ n) (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.log (intervalBound n R δ) ≤ 3 * chainBound n R δ * countLog n R δ := by
  have hn1 : 1 ≤ n := by omega
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  set Y := countBase n R δ with hY
  set B : ℝ := 64 * n * R / δ with hB
  set mb := chainBound n R δ with hmb
  have hY1 : 1 ≤ Y := one_le_countBase hn1 hR hδ hδ1
  have hB1 : 1 ≤ B := one_le_heightBase hn1 hR hδ hδ1
  have hmb16 : 16 ≤ mb := sixteen_le_chainBound hn hR hδ hδ1
  have hμ : 1 ≤ countLog n R δ := one_le_countLog hn1 hR hδ hδ1
  have hlam := sq_mul_log_le_chainBound hn1 hR hδ hδ1
  have hlam0 : 0 ≤ Real.log B := Real.log_nonneg hB1
  -- `intervalBound ≤ B Y V`
  have hRB : (R : ℝ) + 2 ≤ B := by
    rw [hB, le_div_iff₀ hδ]
    nlinarith
  have hnY : 600 * (n : ℝ) + 7 ≤ Y := by
    have h := le_countBase' hn1 hR hδ hδ1
    have h8 : (8 : ℝ) ≤ n ^ 3 := by nlinarith
    have h4 : (4 : ℝ) ≤ 2 ^ n := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    have hK : 80 * (n : ℝ) ^ 3 * 2 ^ n ≤ 80 * n ^ 3 * 2 ^ n / δ := by
      rw [le_div_iff₀ hδ]
      have : 0 ≤ 80 * (n : ℝ) ^ 3 * 2 ^ n := by positivity
      nlinarith
    have : 600 * (n : ℝ) + 7 ≤ 80 * n ^ 3 * 2 ^ n := by nlinarith
    linarith
  have hV1 := one_le_quotBase hn1 hR hδ hδ1
  have hq := quotThreshold_one_le hn hR hδ hδ1
  have hib := intervalBound_le (R := R) hn1 hδ hδ1
  have hib1 := one_le_intervalBound hn1 hR hδ
  have hq0 : 0 ≤ quotThreshold n R δ 1 := (quotThreshold_pos hn1 hδ zero_le_one).le
  have hbound : intervalBound n R δ ≤
      B * Y * (Y ^ 15 * Y ^ mb * (B ^ (n ^ 2)) ^ 3) := by
    calc intervalBound n R δ ≤ (R + 2) * quotThreshold n R δ 1 := hib
      _ ≤ B * ((600 * n + 7) * (Y ^ 15 * Y ^ mb * (B ^ (n ^ 2)) ^ 3)) :=
          mul_le_mul hRB hq hq0 (by positivity)
      _ ≤ B * (Y * (Y ^ 15 * Y ^ mb * (B ^ (n ^ 2)) ^ 3)) := by gcongr
      _ = B * Y * (Y ^ 15 * Y ^ mb * (B ^ (n ^ 2)) ^ 3) := by ring
  have hY0 : 0 < Y := zero_lt_one.trans_le hY1
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  have hlog : Real.log (B * Y * (Y ^ 15 * Y ^ mb * (B ^ (n ^ 2)) ^ 3)) =
      (3 * n ^ 2 + 1) * Real.log B + (16 + mb) * Real.log Y := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_rpow hY0, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlY : Real.log Y = countLog n R δ := rfl
  calc Real.log (intervalBound n R δ)
      ≤ Real.log (B * Y * (Y ^ 15 * Y ^ mb * (B ^ (n ^ 2)) ^ 3)) :=
        Real.log_le_log (by linarith) hbound
    _ = (3 * n ^ 2 + 1) * Real.log B + (16 + mb) * countLog n R δ := by rw [hlog, hlY]
    _ ≤ 3 * mb * countLog n R δ := by
        have h1 : (3 * (n : ℝ) ^ 2 + 1) * Real.log B ≤ mb := by
          have : (1 : ℝ) ≤ n ^ 2 := by nlinarith
          nlinarith
        have h2 : mb ≤ mb * countLog n R δ := le_mul_of_one_le_right (by linarith) hμ
        nlinarith

/-- `2 ω = 8 m / ε ≤ Y` for every quotient. -/
theorem two_gapRatio_le (hn : 2 ≤ n) {p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) (hR : 1 ≤ R)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    2 * gapRatio p (R ^ n) (δ / (2 * n)) ≤ countBase n R δ := by
  have hn1 : 1 ≤ n := by omega
  have hm := gapBlocks_le_chainBound hn hp hpn hR hδ hδ1
  have hε := inv_gapEps_le hn1 hp hpn hδ
  have hε0 : 0 < gapEps p (δ / (2 * n)) := gapEps_pos hp (by positivity)
  have e : countBase n R δ = 8 * (chainBound n R δ * (80 * (n : ℝ) ^ 3 * 2 ^ n / δ)) := by
    rw [countBase]
    ring
  rw [gapRatio, e, div_eq_mul_inv]
  have : (gapBlocks p (R ^ n) (δ / (2 * n)) : ℝ) * (gapEps p (δ / (2 * n)))⁻¹ ≤
      chainBound n R δ * (80 * (n : ℝ) ^ 3 * 2 ^ n / δ) :=
    mul_le_mul hm hε (by positivity) (by linarith [two_le_chainBound hn1 hR hδ hδ1])
  nlinarith

/-- **The intervals of Theorem 8.1 for one quotient**, cut: at most `n M (μ / log ω₀ + 1)`. -/
theorem gapIntervals_mul_cutCount_le (hn : 2 ≤ n) {p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    (hR : 2 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ((gapIntervals p (R ^ n) (δ / (2 * n)) *
        Real.cutCount (2 * gapRatio p (R ^ n) (δ / (2 * n))) (cutRatio R δ) : ℕ) : ℝ) ≤
      n * chainBound n R δ * (countLog n R δ / Real.log (cutRatio R δ) + 1) := by
  have hn1 : 1 ≤ n := by omega
  have hR1 : 1 ≤ R := by omega
  have hm := gapBlocks_le_chainBound hn hp hpn hR1 hδ hδ1
  have hgi : (gapIntervals p (R ^ n) (δ / (2 * n)) : ℝ) ≤ n * chainBound n R δ := by
    have hle : gapIntervals p (R ^ n) (δ / (2 * n)) ≤ n * gapBlocks p (R ^ n) (δ / (2 * n)) := by
      rw [gapIntervals, gapBlocks]
      exact Nat.mul_le_mul (by omega) (Nat.le_succ _)
    calc (gapIntervals p (R ^ n) (δ / (2 * n)) : ℝ)
        ≤ ((n * gapBlocks p (R ^ n) (δ / (2 * n)) : ℕ) : ℝ) := by exact_mod_cast hle
      _ = n * (gapBlocks p (R ^ n) (δ / (2 * n)) : ℝ) := by push_cast; ring
      _ ≤ n * chainBound n R δ := by gcongr
  have hratio := two_gapRatio_le hn hp hpn hR1 hδ hδ1
  have hm1 : (1 : ℝ) ≤ gapBlocks p (R ^ n) (δ / (2 * n)) := by
    have : 1 ≤ gapBlocks p (R ^ n) (δ / (2 * n)) := Nat.le_add_left 1 _
    exact_mod_cast this
  have hε0 : 0 < gapEps p (δ / (2 * n)) := gapEps_pos hp (by positivity)
  have hε1 : gapEps p (δ / (2 * n)) ≤ 1 := gapEps_le_one hp (by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith)
  have hr1 : 1 ≤ 2 * gapRatio p (R ^ n) (δ / (2 * n)) := by
    rw [gapRatio]
    have : (gapBlocks p (R ^ n) (δ / (2 * n)) : ℝ) ≤
        4 * (gapBlocks p (R ^ n) (δ / (2 * n)) : ℝ) / gapEps p (δ / (2 * n)) := by
      rw [le_div_iff₀ hε0]
      nlinarith
    linarith
  have hω := one_lt_cutRatio hR hδ hδ1
  have hlω := Real.log_pos hω
  have hcut := Real.cutCount_le_div hr1 hω
  have hcut' : (Real.cutCount (2 * gapRatio p (R ^ n) (δ / (2 * n))) (cutRatio R δ) : ℝ) ≤
      countLog n R δ / Real.log (cutRatio R δ) + 1 := by
    have : Real.log (2 * gapRatio p (R ^ n) (δ / (2 * n))) ≤ countLog n R δ :=
      Real.log_le_log (by linarith) hratio
    have := div_le_div_of_nonneg_right this hlω.le
    linarith
  have hμ0 : 0 ≤ countLog n R δ / Real.log (cutRatio R δ) :=
    div_nonneg (by linarith [one_le_countLog hn1 hR1 hδ hδ1]) hlω.le
  push_cast
  exact mul_le_mul hgi hcut' (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (by linarith [two_le_chainBound hn1 hR1 hδ hδ1]))

/-- **The closed form for the number of intervals of Theorem 2.3, with `log ω₀`**:
`intervalCount n R δ ≤ (n + 3) M (μ / log ω₀ + 1)` with `M = 64000 n⁸ 4ⁿ δ⁻² log(64 n R / δ) + 2`,
`μ = log(640 n³ 2ⁿ M / δ)` and `ω₀ = δ⁻¹ log 3R`. -/
theorem intervalCount_le_div (hn : 2 ≤ n) (hR : 2 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (intervalCount n R δ : ℝ) ≤
      (n + 3) * chainBound n R δ * (countLog n R δ / Real.log (cutRatio R δ) + 1) := by
  have hn1 : 1 ≤ n := by omega
  have hR1 : 1 ≤ R := by omega
  have hmb := two_le_chainBound hn1 hR1 hδ hδ1
  have hμ := one_le_countLog hn1 hR1 hδ hδ1
  have hω := one_lt_cutRatio hR hδ hδ1
  have hlω := Real.log_pos hω
  set lam := Real.log (cutRatio R δ) with hlam
  set x := countLog n R δ / lam with hx
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hlω.le
  have hcut := Real.cutCount_le_div (one_le_intervalBound hn1 hR1 hδ) hω
  have hlog := log_intervalBound_le hn hR1 hδ hδ1
  have hcut' : (Real.cutCount (intervalBound n R δ) (cutRatio R δ) : ℝ) ≤
      3 * chainBound n R δ * x + 1 := by
    have h := div_le_div_of_nonneg_right hlog hlω.le
    have e : 3 * chainBound n R δ * countLog n R δ / lam = 3 * chainBound n R δ * x := by
      rw [hx, mul_div_assoc]
    linarith
  obtain ⟨p, hp, hpeq⟩ := exists_mem_eq_sup (Icc 1 n) (nonempty_Icc.2 hn1)
    fun p ↦ gapIntervals p (R ^ n) (δ / (2 * n)) *
      Real.cutCount (2 * gapRatio p (R ^ n) (δ / (2 * n))) (cutRatio R δ)
  have hsup := gapIntervals_mul_cutCount_le hn (mem_Icc.1 hp).1 (mem_Icc.1 hp).2 hR hδ hδ1
  rw [intervalCount, Nat.cast_add, hpeq]
  rw [← hx] at hsup
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith

/-- **The constant `2744320000 n¹² 8ⁿ`** with `Y ≤ c ω₀⁴` (`countBase_le`). -/
noncomputable def countConst (n : ℕ) : ℝ := 2744320000 * n ^ 12 * 8 ^ n

/-- `log(64 n R / δ) ≤ 66 n ω₀`. -/
theorem log_heightBase_le (hn : 1 ≤ n) (hR : 2 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.log (64 * (n : ℝ) * R / δ) ≤ 66 * n * cutRatio R δ := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hL3 : 1 ≤ Real.log (3 * R) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have hD : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hω : 1 / δ ≤ cutRatio R δ := by
    rw [cutRatio, div_le_div_iff_of_pos_right hδ]; exact hL3
  have hL3ω : Real.log (3 * R) ≤ cutRatio R δ := by
    rw [cutRatio, le_div_iff₀ hδ]; nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 3 * R)]
  have e : 64 * (n : ℝ) * R / δ = (64 * n / 3) * (3 * R) * (1 / δ) := by field_simp
  rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 64 * n / 3)
  have h3 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / δ)
  have hω1 : 1 ≤ cutRatio R δ := hD.trans hω
  nlinarith

/-- `Y ≤ 2744320000 n¹² 8ⁿ ω₀⁴`, over abstract reals. -/
private theorem countBase_le_aux {a P Q D ω ℓ : ℝ} (ha : 1 ≤ a) (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (hD : 1 ≤ D) (hDω : D ≤ ω) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ 66 * a * ω) :
    640 * a ^ 3 * Q * (64000 * a ^ 8 * P * D ^ 2 * ℓ + 2) * D ≤
      2744320000 * a ^ 12 * (Q * P) * ω ^ 4 := by
  have hω1 : 1 ≤ ω := hD.trans hDω
  have hD2 : D ^ 2 ≤ ω ^ 2 := pow_le_pow_left₀ (by linarith) hDω 2
  have hDℓ : D ^ 2 * ℓ ≤ 66 * a * ω ^ 3 := by
    calc D ^ 2 * ℓ ≤ ω ^ 2 * (66 * a * ω) := mul_le_mul hD2 hℓ hℓ0 (by positivity)
      _ = 66 * a * ω ^ 3 := by ring
  have ha9 : 1 ≤ a ^ 9 := one_le_pow₀ ha
  have hω3 : 1 ≤ ω ^ 3 := one_le_pow₀ hω1
  have h1 : 64000 * a ^ 8 * P * D ^ 2 * ℓ + 2 ≤ 64000 * 67 * a ^ 9 * P * ω ^ 3 := by
    have e : 64000 * a ^ 8 * P * D ^ 2 * ℓ = 64000 * a ^ 8 * P * (D ^ 2 * ℓ) := by ring
    have h2 : 64000 * a ^ 8 * P * (D ^ 2 * ℓ) ≤ 64000 * a ^ 8 * P * (66 * a * ω ^ 3) :=
      mul_le_mul_of_nonneg_left hDℓ (by positivity)
    have h3 : (2 : ℝ) ≤ 64000 * a ^ 9 * P * ω ^ 3 := by
      have : (1 : ℝ) ≤ a ^ 9 * P * ω ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha9 hP) hω3
      nlinarith
    have e2 : 64000 * a ^ 8 * P * (66 * a * ω ^ 3) = 64000 * 66 * a ^ 9 * P * ω ^ 3 := by ring
    nlinarith
  calc 640 * a ^ 3 * Q * (64000 * a ^ 8 * P * D ^ 2 * ℓ + 2) * D
      ≤ 640 * a ^ 3 * Q * (64000 * 67 * a ^ 9 * P * ω ^ 3) * ω := by
        gcongr
    _ = 2744320000 * a ^ 12 * (Q * P) * ω ^ 4 := by ring

/-- **`Y ≤ 2744320000 n¹² 8ⁿ ω₀⁴`**: the base of the count is polynomial in `ω₀ = δ⁻¹ log 3R`
with a coefficient depending on `n` only. -/
theorem countBase_le (hn : 1 ≤ n) (hR : 2 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    countBase n R δ ≤ countConst n * cutRatio R δ ^ 4 := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hL3 : 1 ≤ Real.log (3 * R) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have hω : 1 / δ ≤ cutRatio R δ := by
    rw [cutRatio, div_le_div_iff_of_pos_right hδ]; exact hL3
  have h := countBase_le_aux (P := (4 : ℝ) ^ n) (Q := (2 : ℝ) ^ n) hN
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)) hD hω
    (log_heightBase_nonneg hn (by omega) hδ hδ1)
    (log_heightBase_le hn hR hδ hδ1)
  have e1 : countBase n R δ = 640 * (n : ℝ) ^ 3 * 2 ^ n * (64000 * n ^ 8 * 4 ^ n * (1 / δ) ^ 2 *
      Real.log (64 * n * R / δ) + 2) * (1 / δ) := by
    rw [countBase, chainBound]
    field_simp
  have e2 : countConst n * cutRatio R δ ^ 4 =
      2744320000 * (n : ℝ) ^ 12 * (2 ^ n * 4 ^ n) * cutRatio R δ ^ 4 := by
    rw [countConst, ← mul_pow]
    norm_num
  rw [e1, e2]
  exact h

theorem one_le_countConst (hn : 1 ≤ n) : 1 ≤ countConst n := by
  rw [countConst]
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : (1 : ℝ) ≤ n ^ 12 * 8 ^ n :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN) (one_le_pow₀ (by norm_num))
  nlinarith

/-- **`μ / log ω₀ + 1 ≤ 2 log c + 5`**, `c = 2744320000 n¹² 8ⁿ`: the factor that EF13 bound by
`log m* / log(δ⁻¹ log 3R) ≤ O(n)` in §18. -/
theorem countLog_div_add_one_le (hn : 1 ≤ n) (hR : 2 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    countLog n R δ / Real.log (cutRatio R δ) + 1 ≤ 2 * Real.log (countConst n) + 5 := by
  have hω := one_lt_cutRatio hR hδ hδ1
  have hlω := half_le_log_cutRatio hR hδ hδ1
  have hc := one_le_countConst hn
  have hlc := Real.log_nonneg hc
  have hY := countBase_le hn hR hδ hδ1
  have hμ : countLog n R δ ≤ Real.log (countConst n) + 4 * Real.log (cutRatio R δ) := by
    rw [countLog]
    calc Real.log (countBase n R δ) ≤ Real.log (countConst n * cutRatio R δ ^ 4) :=
          Real.log_le_log (zero_lt_one.trans_le (one_le_countBase hn (by omega) hδ hδ1)) hY
      _ = _ := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
          push_cast
          ring
  have hl0 : 0 < Real.log (cutRatio R δ) := by linarith
  rw [div_add_one hl0.ne', div_le_iff₀ hl0]
  nlinarith

/-- `2 log(2744320000 n¹² 8ⁿ) + 5 ≤ 60 n`. -/
theorem two_log_countConst_add_five_le (hn : 1 ≤ n) :
    2 * Real.log (countConst n) + 5 ≤ 60 * n := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 := Real.log_two_lt_d9
  have hlog : Real.log (countConst n) =
      Real.log 2744320000 + 12 * Real.log n + n * (3 * Real.log 2) := by
    rw [countConst, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    rw [this]
    push_cast
    ring
  have hc : Real.log 2744320000 ≤ 32 * Real.log 2 := by
    calc Real.log 2744320000 ≤ Real.log (2 ^ 32) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 32 * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  have hn' := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hN)
  rw [hlog]
  nlinarith

/-- **The closed form for the number of intervals of Theorem 2.3**:
`intervalCount n R δ ≤ 60 n (n + 3) M` with `M = 64000 n⁸ 4ⁿ δ⁻² log(64 n R / δ) + 2`, i.e.
`O(n¹⁰ 4ⁿ δ⁻² log(nR/δ))`: EF13's `m₀ = 10⁵ 2^{2n} n^{10} δ⁻² log(3δ⁻¹R)` up to the constant. -/
theorem intervalCount_le (hn : 2 ≤ n) (hR : 2 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (intervalCount n R δ : ℝ) ≤ 60 * n * (n + 3) * chainBound n R δ := by
  have h := intervalCount_le_div hn hR hδ hδ1
  have h2 := (countLog_div_add_one_le (by omega) hR hδ hδ1).trans
    (two_log_countConst_add_five_le (n := n) (by omega))
  have hm := two_le_chainBound (n := n) (R := R) (by omega) (by omega) hδ hδ1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  calc (intervalCount n R δ : ℝ)
      ≤ (n + 3) * chainBound n R δ * (countLog n R δ / Real.log (cutRatio R δ) + 1) := h
    _ ≤ (n + 3) * chainBound n R δ * (60 * n) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (by positivity) (by linarith))
    _ = 60 * n * (n + 3) * chainBound n R δ := by ring

end ClosedForm

end NumberField.FormSystem

end
end IntervalSource132

-- Upstream file QuantitativeSubspace/FormSystemFamily.lean
section IntervalSource141
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






/-!
# EF13's interval result for a set of approximation domains with the same forms

EF13's Theorem 3.3 (`NumberField.exists_forall_mem_interval_approxDomain_ef`) for a set `𝒞` of
exponents with the same forms `L` and places: the domains of every `c ∈ 𝒞` at the levels
`log Q ≥ X₀` lie in one of at most `J = (n + 1) (2^{2ⁿ})^t` proper subspaces of `Kⁱ`, or `log Q`
lies in one of at most `J (nⁿ)^t intervalCount n R δ'` intervals `[s, ω₀ s)`, where `t` is the
number of places. Neither count depends on `𝒞`. It is EF13's Theorem 2.3 for a set of exponents
(`NumberField.FormSystem.exists_intervals_cover_family`) applied to the centered exponents of
EF13 (5.2), with one normalization `κ = 2A` for the whole set: `A` bounds `t` times the absolute
weight of every `c ∈ 𝒞`, so that the centered exponents are at most `1 / t` at every place.

## Main definitions

* `NumberField.FormSystem.familyCount n t`: the number `(n + 1) (2^{2ⁿ})^t` of subspaces.

## Main results

* `NumberField.domainExponent_vec_sum`, `NumberField.domainExponent_vec_le`: the centered
  exponents sum to `0` at every place and are at most `2 A / κ`, `A` the absolute weight.
* `NumberField.exists_forall_mem_interval_approxDomain_ef_family`: the interval result for a set
  of exponents.

## References

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, Theorems 2.3 and 3.3, §5.

R. Stephan, *The Evertse–Ferretti interval result for a set of weights, and the exponent `1/2` in
three complexity bounds* (2026), Proposition 4.1.
-/



open Finset Module IsDedekindDomain Height

namespace NumberField

/-- **The number of subspaces of EF13's Theorem 2.3 for a set of exponents** vanishing outside
`t` places: `(n + 1) (2^{2ⁿ})^t`, a bound for the number of weight types. -/
def FormSystem.familyCount (n t : ℕ) : ℕ := (n + 1) * (2 ^ 2 ^ n) ^ t

/-- **The number of intervals of EF13's Theorem 2.3 for a set of exponents** vanishing outside
`t` places: `familyCount n t · (nⁿ)^t · intervalCount n R δ`. -/
noncomputable def FormSystem.familyIntervalCount (n t R : ℕ) (δ : ℝ) : ℕ :=
  familyCount n t * ((n ^ n) ^ t * intervalCount n R δ)

variable {K : Type} [Field K] {ι : Type*} [Fintype ι] {n : ℕ}

section Exponent

variable [NumberField K] (Sfin : Finset (FinitePlace K)) (c : AbsoluteValue K ℝ → ι → ℝ)
  (e : ι ≃ Fin n) (κ : ℝ)

/-- **EF13 (2.8) at every place**: the centered exponents sum to `0` at each place. -/
theorem domainExponent_vec_sum (v : InfinitePlace K ⊕ FinitePlace K) :
    ∑ i, (domainExponent Sfin c e κ).vec v i = 0 := by
  classical
  rcases v with w | v
  · simp only [FormExponent.vec, Sum.elim_inl, domainExponent, ← sum_div, ← sum_mul,
      sum_sub_mean, zero_mul, zero_div]
  · by_cases hv : v ∈ Sfin
    · simp only [FormExponent.vec, Sum.elim_inr, domainExponent, hv, ite_true, ← sum_div,
        sum_sub_mean, zero_div]
    · simp [FormExponent.vec, domainExponent, hv]

/-- **The centered exponents are small at every place**: at most `2 A / κ`, `A` the absolute
weight of `c`. -/
theorem domainExponent_vec_le (hκ : 0 < κ) (v : InfinitePlace K ⊕ FinitePlace K) (i : Fin n) :
    (domainExponent Sfin c e κ).vec v i ≤ 2 * approxAbsWeight Sfin c / κ := by
  classical
  have hA := approxAbsWeight_nonneg Sfin c
  rcases v with w | v
  · have h := iSup_sub_mean_mul_le (c w.1) e (t := w.mult / κ) (by positivity)
    have hi : (c w.1 (e.symm i) - (∑ j, c w.1 j) / n) * (w.mult / κ) ≤
        ⨆ i : Fin n, (c w.1 (e.symm i) - (∑ j, c w.1 j) / n) * (w.mult / κ) :=
      le_ciSup (f := fun i : Fin n ↦ (c w.1 (e.symm i) - (∑ j, c w.1 j) / n) * (w.mult / κ))
        (Set.finite_range _).bddAbove i
    have hw : (w.mult : ℝ) * ∑ j, |c w.1 j| ≤ approxAbsWeight Sfin c := by
      rw [approxAbsWeight]
      refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)
      exact single_le_sum (f := fun w : InfinitePlace K ↦ (w.mult : ℝ) * ∑ j, |c w.1 j|)
        (fun _ _ ↦ by positivity) (mem_univ w)
    change (c w.1 (e.symm i) - (∑ j, c w.1 j) / n) * w.mult / κ ≤ _
    rw [mul_div_assoc]
    refine (hi.trans h).trans ?_
    rw [mul_div_assoc', div_mul_eq_mul_div, mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by norm_num)) hκ.le
  · by_cases hv : v ∈ Sfin
    · have h := iSup_sub_mean_mul_le (c v.1) e (t := κ⁻¹) (by positivity)
      have hi : (c v.1 (e.symm i) - (∑ j, c v.1 j) / n) * κ⁻¹ ≤
          ⨆ i : Fin n, (c v.1 (e.symm i) - (∑ j, c v.1 j) / n) * κ⁻¹ :=
        le_ciSup (f := fun i : Fin n ↦ (c v.1 (e.symm i) - (∑ j, c v.1 j) / n) * κ⁻¹)
          (Set.finite_range _).bddAbove i
      have hw : ∑ j, |c v.1 j| ≤ approxAbsWeight Sfin c := by
        rw [approxAbsWeight]
        refine le_add_of_nonneg_of_le
          (sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
            (sum_nonneg fun _ _ ↦ abs_nonneg _)) ?_
        exact single_le_sum (f := fun v : FinitePlace K ↦ ∑ j, |c v.1 j|)
          (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) hv
      change (if v ∈ Sfin then (c v.1 (e.symm i) - (∑ j, c v.1 j) / n) / κ else 0) ≤ _
      simp only [hv, ↓reduceIte, div_eq_mul_inv]
      refine (hi.trans h).trans ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by norm_num))
        (by positivity)
    · change (if v ∈ Sfin then (c v.1 (e.symm i) - (∑ j, c v.1 j) / n) / κ else 0) ≤ _
      simp only [hv, ↓reduceIte]
      positivity

end Exponent

section Interval

open scoped Classical in
/-- **EF13 Theorem 3.3 for a set of approximation domains with the same forms.** Let `L` be forms
on `Kⁱ`, `#ι = n ≥ 2`, independent at the `t = #∞ + #Sfin` places, with at most `s` distinct
forms, let `𝒞` be a set of exponents of weight `≤ -ε`, and let `A ≥ ε / 4n` bound `t` times the
absolute weight of every `c ∈ 𝒞`. For `R ≥ s + n` with `t ≤ Rⁿ` there are at most
`J = familyCount n t` proper subspaces `W` and at most `J (nⁿ)^t intervalCount n R δ'` reals
`x ≥ X₀`, `δ' = ε / 4nA`, such that for every `c ∈ 𝒞` and every level `Q` with `log Q ≥ X₀` the
domain of `c` at level `Q` lies in one of the `W`, or `log Q` lies in one of the intervals
`[x, ω₀ x)`, `ω₀ = cutRatio R δ'`. -/
theorem exists_forall_mem_interval_approxDomain_ef_family [Nontrivial ι] [DecidableEq ι]
    [NumberField K] {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (𝒞 : Set (AbsoluteValue K ℝ → ι → ℝ))
    {ε : ℝ} (hε : 0 < ε) (hc : ∀ c ∈ 𝒞, approxWeight Sfin c ≤ -ε) {A : ℝ}
    (hεA : ε ≤ 4 * Fintype.card ι * A)
    (hA : ∀ c ∈ 𝒞, (Fintype.card (InfinitePlace K) + #Sfin) * approxAbsWeight Sfin c ≤ A)
    {s : ℕ} (hs : formCount Sfin L ≤ s) {R : ℕ} (hsR : s + Fintype.card ι ≤ R)
    (htR : Fintype.card (InfinitePlace K) + #Sfin ≤ R ^ Fintype.card ι) {X₀ : ℝ}
    (hX₀ : domainThreshold (Fintype.card ι) (finrank ℚ K) s ε A (formLogHeight Sfin L) ≤ X₀) :
    ∃ T : Finset (Submodule K (ι → K)),
      #T ≤ FormSystem.familyCount (Fintype.card ι) (Fintype.card (InfinitePlace K) + #Sfin) ∧
      (∀ W ∈ T, W ≠ ⊤) ∧ ∃ 𝒯 : Finset ℝ,
        #𝒯 ≤ FormSystem.familyIntervalCount (Fintype.card ι)
          (Fintype.card (InfinitePlace K) + #Sfin) R (domainDelta (Fintype.card ι) ε A) ∧
        (∀ x ∈ 𝒯, X₀ ≤ x) ∧ ∀ c ∈ 𝒞, ∀ Q : ℝ, 1 < Q → X₀ ≤ Real.log Q →
          (∃ W ∈ T, approxDomain Sfin L c Q ⊆ W) ∨
            ∃ x ∈ 𝒯, x ≤ Real.log Q ∧ Real.log Q <
              FormSystem.cutRatio R (domainDelta (Fintype.card ι) ε A) * x := by
  set n := Fintype.card ι with hn
  have hn2 : 2 ≤ n := Fintype.one_lt_card
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set e := Fintype.equivFin ι
  set t := Fintype.card (InfinitePlace K) + #Sfin with ht
  have ht1 : 1 ≤ t := by
    have := Fintype.card_pos (α := InfinitePlace K)
    omega
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hA0 : 0 < A := by
    by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hn0.le h]
  have hκ0 : 0 < 2 * A := by positivity
  set L' := domainSystem L e Sfin hLInf hLFin
  set δ' := domainDelta n ε A with hδ'
  have hδ'0 : 0 < δ' := by rw [hδ', domainDelta]; positivity
  have hδ'1 : δ' ≤ 1 := by
    rw [hδ', domainDelta, div_le_one (by positivity)]
    linarith
  have hR : #L'.forms ≤ R := (card_forms_domainSystem_le e hLInf hLFin).trans (by omega)
  -- the places and the common bound `1 / t`
  set S₁ : Finset (InfinitePlace K ⊕ FinitePlace K) :=
    (univ : Finset (InfinitePlace K)).disjSum Sfin with hS₁
  have hS₁card : #S₁ = t := by rw [hS₁, card_disjSum, card_univ]
  obtain ⟨γ, hγin, hγout⟩ : ∃ γ : InfinitePlace K ⊕ FinitePlace K → ℝ,
      (∀ v ∈ S₁, γ v = (t : ℝ)⁻¹) ∧ ∀ v ∉ S₁, γ v = 0 :=
    ⟨fun v ↦ if v ∈ S₁ then (t : ℝ)⁻¹ else 0, fun v hv ↦ by simp [hv], fun v hv ↦ by simp [hv]⟩
  set 𝒞' : Set (FormExponent K (Fin n)) := (fun c ↦ domainExponent Sfin c e (2 * A)) '' 𝒞
  have hle : ∀ c ∈ 𝒞, 2 * approxAbsWeight Sfin c / (2 * A) ≤ (t : ℝ)⁻¹ := by
    intro c hc
    rw [mul_div_mul_left _ _ (two_ne_zero), div_le_iff₀ hA0, ← div_eq_inv_mul,
      le_div_iff₀ ht0, mul_comm, ht]
    push_cast
    exact hA c hc
  have hvec0 : ∀ c, ∀ v ∉ S₁, (domainExponent Sfin c e (2 * A)).vec v = 0 := by
    intro c v hv
    rcases v with w | v
    · exact absurd (mem_disjSum.2 (Or.inl ⟨w, mem_univ _, rfl⟩)) hv
    · have hv' : v ∉ Sfin := fun h ↦ hv (mem_disjSum.2 (Or.inr ⟨v, h, rfl⟩))
      funext i
      simp [FormExponent.vec, domainExponent, hv']
  obtain ⟨𝒯, h𝒯card, h𝒯top, b, hbcard, hbge, hcov⟩ := L'.exists_intervals_cover_family
    (Ω := AlgebraicClosure K) hn2 𝒞'
    (by rintro _ ⟨c, -, rfl⟩ v; exact domainExponent_vec_sum Sfin c e _ v)
    (by
      rintro _ ⟨c, hc, rfl⟩
      exact (domainExponent_sup_le Sfin c e _ hκ0).trans ((hle c hc).trans
        (inv_le_one_of_one_le₀ (by exact_mod_cast ht1))))
    (γ := γ)
    (by
      rintro _ ⟨c, hc, rfl⟩ v i
      by_cases hv : v ∈ S₁
      · rw [hγin v hv]
        exact (domainExponent_vec_le Sfin c e _ hκ0 v i).trans (hle c hc)
      · rw [hvec0 c v hv, hγout v hv]; rfl)
    (fun v ↦ by
      by_cases hv : v ∈ S₁
      · rw [hγin v hv]; positivity
      · rw [hγout v hv])
    (by
      have hfin : ∑ᶠ v, γ (.inr v) = ∑ v ∈ Sfin, (t : ℝ)⁻¹ := by
        rw [finsum_eq_sum_of_support_subset _ (s := Sfin) ?_]
        · refine sum_congr rfl fun v hv ↦ ?_
          rw [hγin _ (mem_disjSum.2 (Or.inr ⟨v, hv, rfl⟩))]
        · intro v hv
          by_contra h
          exact hv (hγout _ fun h' ↦ h (by simpa [hS₁] using h'))
      have hinf : ∑ w, γ (.inl w) = ∑ _w : InfinitePlace K, (t : ℝ)⁻¹ :=
        sum_congr rfl fun w _ ↦ hγin _ (mem_disjSum.2 (Or.inl ⟨w, mem_univ _, rfl⟩))
      rw [hfin, hinf, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, ← add_mul,
]
      have htc : ((Fintype.card (InfinitePlace K) : ℝ) + #Sfin) = t := by rw [ht]; push_cast; rfl
      rw [htc, mul_inv_cancel₀ ht0.ne'])
    S₁ (by rintro _ ⟨c, -, rfl⟩ v hv; exact hvec0 c v hv)
    hγout hR (by rw [hS₁card]; exact htR) hδ'0 hδ'1
  rw [hS₁card] at h𝒯card hbcard
  refine ⟨𝒯.image (domainComap K e), card_image_le.trans h𝒯card, ?_,
    b.image fun b' ↦ max X₀ (Real.log b' / (2 * A / finrank ℚ K)), card_image_le.trans hbcard,
    fun x hx ↦ ?_, fun c hc𝒞 Q hQ hXQ ↦ ?_⟩
  · intro W hW
    obtain ⟨T, hT, rfl⟩ := mem_image.1 hW
    exact domainComap_ne_top K e (h𝒯top T hT)
  · obtain ⟨b', -, rfl⟩ := mem_image.1 hx
    exact le_max_left _ _
  obtain ⟨T, hT, -, hTcov⟩ := hcov _ ⟨c, hc𝒞, rfl⟩
  by_cases hsub : approxDomain Sfin L c Q ⊆ domainComap K e T
  · exact Or.inl ⟨_, mem_image_of_mem _ hT, hsub⟩
  exact Or.inr (exists_interval_of_not_subset_approxDomain K e hLInf hLFin hε (hc c hc𝒞) hεA hs
    hsR hX₀ hbge hTcov hQ hXQ hsub)

end Interval

end NumberField

end
end IntervalSource141
