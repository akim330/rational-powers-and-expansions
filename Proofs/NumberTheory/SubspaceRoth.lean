import Proofs.NumberTheory.SubspaceRothLemma
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.DedekindDomain.SelmerGroup
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.Regulator
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Analysis.Normed.Ring.WithAbs
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
Standalone adaptation for Lean 4.36.0 of selected proofs from
rwst/Subspace-Theorems at e345643c2531c6902c38d316c3490f5b55b182cc.
Original authors and licenses are indicated at each source boundary.
Changes include regrouping imports and delimiting module scopes.
-/

-- Upstream file DiophantineApproximation/RothAuxiliary.lean
section Upstream67
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






/-!
# Steps I and II of Roth's proof

Step I is Layer 2.6: for `m + 1` variables, `|S|` target points and a multidegree `d` with every
`d j` large, the index theorem produces a nonzero `P` over `K` with `degreeOf j P ≤ d j`, with
index at least `(1/2 − ε)(m + 1)` at every target point, and with
`h(P) ≤ [K : ℚ] ∑ j, C₁ j d j`. In Roth's theorem the target points are the diagonals
`(α v, …, α v)`; with moving targets (Layer 3.8) the `j`-th coordinate is the target of `β j`. The
feasibility hypothesis is Lemma 6.3.5, `V_{m+1}((1/2 − ε)(m + 1)) ≤ exp (−6 (m + 1) ε²)`, and it
is what fixes the number of variables: `r |S| exp (−6 (m + 1) ε²) < 1/2`.

Step II is Layer 2.7: `P` may well vanish at `β`, and Roth's lemma says it cannot vanish *much* —
the index of `P` at `β` is at most `2 (m + 1) σ ^ (1/2)^m`, which is `2 (m + 1) ε` at
`σ = ε ^ 2^m`. So some Hasse derivative `∂_μ P` with `∑ j, μ j / d j < 3 (m + 1) ε` survives at
`β`; that derivative is the `Q` the rest of the proof works with. Differentiating costs
`(1/2 − ε)(m + 1) − 3 (m + 1) ε = (1/2 − 4ε)(m + 1)` in the index at the targets and a factor
`2 ^ (∑ j, d j)` in the height, which is the whole of Lemma 6.4.7.

## Main results

* `NumberField.exists_auxiliary_deriv`: **Steps I and II** (Bombieri–Gubler 6.4.5–6.4.7), with the
  three conclusions Step III consumes — `Q(β) ≠ 0`, the index at every target, and the height.

## Implementation notes

⚠ **The `D₀` of the index theorem is existential and comes first.** It depends on `ε`, on the
number of variables and on the targets, but on nothing that is chosen later; so the statement is
`∃ D₀, ∀ d ≥ D₀, …` and the caller picks `D` large enough afterwards. The largeness conditions on
`d` that Roth's lemma needs — the ratios and the height — are hypotheses, because they involve the
heights of the `β j` and those are not known here.

⚠ **The index of `Q` at a target is `(1/2 − 4ε)(m + 1)`, not the book's `(1/2 − 3ε)(m + 1)`.**
Roth's lemma is quoted through the infimum, so a strict inequality is needed to produce an order,
and `2 (m + 1) ε < 3 (m + 1) ε` is the cheapest one. Since `ε` is at the caller's disposal the
constant is immaterial, and nothing downstream sees it.

⚠ **The height bound is `[K : ℚ] ∑ j, (C₁ j + log 2) d j`, with `C₁` a hypothesis.** The index
theorem's constant is `r / (1 − r ∑ V)` times a sum of volumes; under the feasibility hypothesis
the first factor is at most `2r` and the volumes sum to less than `1 / (2r)`, so the two cancel and
only the heights of the targets survive. That cancellation is why `m` may be taken as large as the
feasibility demands without the height of `P` growing with it.

⚠ **`C₁` is indexed by the coordinate, and that is the whole of Layer 3.8's change here.** The
heights of the targets enter `h(P)` as `∑ j, h(α j) d j`, the book's (6.11): the target of `β j`
is weighed by `d j ≈ D / h(β j)`. With one constant for all coordinates the bound is
`C₁ ∑ j, d j = O(D / L)`; with moving targets it is `∑ j, C₁ j d j`, which is `o(D)` exactly when
`h(α j) = o(h(β j))`.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
§6.4.5 to §6.4.7.

This is part of Layer 3.2 of the `DiophantineApproximation` roadmap.
-/

section

open Height MeasureTheory MvPolynomial Module

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

/-- **Steps I and II of Roth's proof** (Bombieri–Gubler 6.4.5–6.4.7): the auxiliary polynomial of
Layer 2.6, differentiated until it survives at `β` by Layer 2.7. The index is taken at the point
`tgt a` for every `a`, and `C₁ j` bounds the heights of the `j`-th coordinates of those points; in
Roth's theorem the points are diagonal and `C₁` is constant, and in Layer 3.8 they are not. -/
theorem exists_auxiliary_deriv {A : Type*} [Fintype A] {m : ℕ} (tgt : A → Fin (m + 1) → F)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hfeas : (finrank K F : ℝ) * (Fintype.card A : ℝ)
      * Real.exp (-(6 * ((m : ℝ) + 1) * ε ^ 2)) < 1 / 2)
    {C₁ : Fin (m + 1) → ℝ} (hC₁0 : ∀ j, 0 ≤ C₁ j)
    (hC₁ : ∀ a j, absLogHeight₁ (tgt a j) + Real.log 2 + 1 ≤ C₁ j) :
    ∃ D₀ : ℕ, ∀ d : Fin (m + 1) → ℕ, (∀ j, D₀ ≤ d j) → ∀ β : Fin (m + 1) → K,
      (∀ j : Fin m, (d j.succ : ℝ) ≤ ε ^ (2 ^ m) * (d j.castSucc : ℝ)) →
      (∀ j, (totalWeight K : ℝ) * ∑ i, C₁ i * (d i : ℝ)
            + 4 * ((m : ℝ) + 1) * (d 0 : ℝ) * (totalWeight K : ℝ)
          ≤ ε ^ (2 ^ m) * ((d j : ℝ) * logHeight₁ (β j))) →
      ∃ Q : MvPolynomial (Fin (m + 1)) K, eval β Q ≠ 0 ∧ (∀ j, Q.degreeOf j ≤ d j) ∧
        (∀ a, ENNReal.ofReal ((1 / 2 - 4 * ε) * ((m : ℝ) + 1))
          ≤ index (fun j ↦ (d j : ℝ)) (tgt a) (Q.map (algebraMap K F))) ∧
        Real.log Q.mulHeight ≤ (totalWeight K : ℝ) * ∑ i, (C₁ i + Real.log 2) * (d i : ℝ) := by
  classical
  have hr0 : (0 : ℝ) ≤ (finrank K F : ℝ) := Nat.cast_nonneg _
  set e := (Fintype.equivFin A).symm with hedef
  set V : ℝ := cubeSimplexVolume (m + 1) ((1 / 2 - ε) * ((m + 1 : ℕ) : ℝ)) with hVdef
  have hV0 : (0 : ℝ) ≤ V := cubeSimplexVolume_nonneg _ _
  have hVexp : V ≤ Real.exp (-(6 * ((m : ℝ) + 1) * ε ^ 2)) := by
    have h := cubeSimplexVolume_le_exp_neg (m + 1) hε0.le
    rw [hVdef]
    push_cast at h ⊢
    exact h
  have hsumV : (∑ _k : Fin (Fintype.card A), V) = (Fintype.card A : ℝ) * V := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have hfeas2 : (finrank K F : ℝ) * (∑ _k : Fin (Fintype.card A), V) < 1 / 2 := by
    rw [hsumV]
    calc (finrank K F : ℝ) * ((Fintype.card A : ℝ) * V)
        ≤ (finrank K F : ℝ) * ((Fintype.card A : ℝ)
            * Real.exp (-(6 * ((m : ℝ) + 1) * ε ^ 2))) := by gcongr
      _ = (finrank K F : ℝ) * (Fintype.card A : ℝ)
            * Real.exp (-(6 * ((m : ℝ) + 1) * ε ^ 2)) := by ring
      _ < 1 / 2 := hfeas
  obtain ⟨D₀, hD₀⟩ := MvPolynomial.exists_ne_zero_le_index_logHeight_le (K := K) (F := F)
    (α := fun k : Fin (Fintype.card A) ↦ tgt (e k))
    (t := fun _ : Fin (Fintype.card A) ↦ (1 / 2 - ε) * ((m + 1 : ℕ) : ℝ))
    (fun _ ↦ by positivity) (by rw [← hVdef]; linarith) (δ := 1) one_pos
  refine ⟨max D₀ 1, fun d hd β hratio hheight ↦ ?_⟩
  have hd1 : ∀ j, 1 ≤ d j := fun j ↦ le_trans (le_max_right D₀ 1) (hd j)
  obtain ⟨P, hP0, hPdeg, hPindex, hPheight⟩ := hD₀ d fun j ↦ le_trans (le_max_left D₀ 1) (hd j)
  rw [← hVdef] at hPheight
  -- the height of the auxiliary polynomial
  have hCd0 : (0 : ℝ) ≤ ∑ i, C₁ i * (d i : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC₁0 i) (Nat.cast_nonneg _)
  have hPh : Real.log P.mulHeight ≤ (totalWeight K : ℝ) * ∑ i, C₁ i * (d i : ℝ) := by
    have hstep1 : (∑ k : Fin (Fintype.card A), ∑ j : Fin (m + 1),
          V * (absLogHeight₁ (tgt (e k) j) + Real.log 2 + 1) * (d j : ℝ))
        ≤ ((Fintype.card A : ℝ) * V) * ∑ i, C₁ i * (d i : ℝ) := by
      calc (∑ k : Fin (Fintype.card A), ∑ j : Fin (m + 1),
            V * (absLogHeight₁ (tgt (e k) j) + Real.log 2 + 1) * (d j : ℝ))
          ≤ ∑ _k : Fin (Fintype.card A), ∑ j : Fin (m + 1), V * (C₁ j * (d j : ℝ)) := by
            refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hC₁ (e k) j) hV0) (Nat.cast_nonneg _)
        _ = ∑ _k : Fin (Fintype.card A), V * ∑ j : Fin (m + 1), C₁ j * (d j : ℝ) :=
            Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ((Fintype.card A : ℝ) * V) * ∑ i, C₁ i * (d i : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
            ring
    have hcoef : (finrank K F : ℝ)
        / (1 - (finrank K F : ℝ) * ∑ _k : Fin (Fintype.card A), V)
        ≤ 2 * (finrank K F : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hstep2 : (finrank K F : ℝ)
        / (1 - (finrank K F : ℝ) * ∑ _k : Fin (Fintype.card A), V)
        * (∑ k : Fin (Fintype.card A), ∑ j : Fin (m + 1),
            V * (absLogHeight₁ (tgt (e k) j) + Real.log 2 + 1) * (d j : ℝ))
        ≤ ∑ i, C₁ i * (d i : ℝ) := by
      calc (finrank K F : ℝ) / (1 - (finrank K F : ℝ) * ∑ _k : Fin (Fintype.card A), V)
            * (∑ k : Fin (Fintype.card A), ∑ j : Fin (m + 1),
              V * (absLogHeight₁ (tgt (e k) j) + Real.log 2 + 1) * (d j : ℝ))
          ≤ (2 * (finrank K F : ℝ)) * (((Fintype.card A : ℝ) * V) * ∑ i, C₁ i * (d i : ℝ)) := by
            refine mul_le_mul hcoef hstep1 ?_ (by positivity)
            refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
            have h3 : (0 : ℝ) ≤ absLogHeight₁ (tgt (e k) j) := absLogHeight₁_nonneg _
            have h4 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
            exact mul_nonneg (mul_nonneg hV0 (by linarith)) (Nat.cast_nonneg _)
        _ = (2 * ((finrank K F : ℝ) * ((Fintype.card A : ℝ) * V))) * ∑ i, C₁ i * (d i : ℝ) := by
            ring
        _ ≤ 1 * ∑ i, C₁ i * (d i : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ hCd0
            rw [← hsumV]
            linarith
        _ = ∑ i, C₁ i * (d i : ℝ) := one_mul _
    have hfr : (0 : ℝ) < (finrank ℚ K : ℝ) := by
      exact_mod_cast Module.finrank_pos
    rw [div_le_iff₀ hfr] at hPheight
    calc Real.log P.mulHeight ≤ _ * (finrank ℚ K : ℝ) := hPheight
      _ ≤ (∑ i, C₁ i * (d i : ℝ)) * (finrank ℚ K : ℝ) :=
          mul_le_mul_of_nonneg_right hstep2 hfr.le
      _ = (totalWeight K : ℝ) * ∑ i, C₁ i * (d i : ℝ) := by
          rw [totalWeight_eq_finrank]
          ring
  -- Roth's lemma
  have hσ0 : (0 : ℝ) < ε ^ 2 ^ m := pow_pos hε0 _
  have hσ1 : ε ^ 2 ^ m ≤ 1 / 2 := by
    calc ε ^ 2 ^ m ≤ ε ^ 1 :=
          pow_le_pow_of_le_one hε0.le (by linarith) Nat.one_le_two_pow
      _ = ε := pow_one _
      _ ≤ 1 / 2 := hε1.le
  have hPidx := MvPolynomial.index_le_of_degree_ratio hd1 hσ0 hσ1 hratio hP0 hPdeg β
    (fun j ↦ by
      rw [MvPolynomial.logHeight_eq_log_mulHeight]
      have := hheight j
      linarith)
  have hexpid : (ε ^ 2 ^ m : ℝ) ^ ((1 / 2 : ℝ) ^ m) = ε := by
    have h2 : (((2 ^ m : ℕ) : ℝ)) * ((1 / 2 : ℝ) ^ m) = 1 := by
      push_cast
      rw [← mul_pow]
      norm_num
    rw [← Real.rpow_natCast ε (2 ^ m), ← Real.rpow_mul hε0.le, h2, Real.rpow_one]
  rw [hexpid] at hPidx
  -- a derivative that survives at `β`
  have hexμ : ∃ μ : Fin (m + 1) →₀ ℕ, eval β (hasseDeriv μ P) ≠ 0 ∧
      (μ.sum fun j k ↦ (k : ℝ) / d j) < 3 * ((m : ℝ) + 1) * ε := by
    by_contra hcon
    push Not at hcon
    have hge := MvPolynomial.le_index (fun j ↦ (d j : ℝ)) (α := β) (P := P)
      (c := ENNReal.ofReal (3 * ((m : ℝ) + 1) * ε))
      fun μ hμ ↦ ENNReal.ofReal_le_ofReal (hcon μ hμ)
    have h2 := le_trans hge hPidx
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    nlinarith
  obtain ⟨μ, hμne, hμw⟩ := hexμ
  have hμw0 : (0 : ℝ) ≤ μ.sum fun j k ↦ (k : ℝ) / d j :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨hasseDeriv μ P, hμne, fun j ↦ ?_, fun a ↦ ?_, ?_⟩
  · exact le_trans (le_trans (degreeOf_hasseDeriv_le μ P j) (Nat.sub_le _ _)) (hPdeg j)
  · -- the index at the target drops by at most the weight of `μ`
    have hmap : (hasseDeriv μ P).map (algebraMap K F) = hasseDeriv μ (P.map (algebraMap K F)) :=
      map_hasseDeriv _ μ P
    have hPa : ENNReal.ofReal ((1 / 2 - ε) * ((m + 1 : ℕ) : ℝ))
        ≤ index (fun j ↦ (d j : ℝ)) (tgt a) (P.map (algebraMap K F)) := by
      have h := hPindex (e.symm a)
      rwa [Equiv.apply_symm_apply] at h
    have hdrop := MvPolynomial.index_le_hasseDeriv_add (fun j ↦ (d j : ℝ))
      (fun j ↦ Nat.cast_nonneg _) (tgt a) (P.map (algebraMap K F)) μ
    rw [hmap]
    have hchain : ENNReal.ofReal ((1 / 2 - ε) * ((m + 1 : ℕ) : ℝ))
        ≤ index (fun j ↦ (d j : ℝ)) (tgt a) (hasseDeriv μ (P.map (algebraMap K F)))
          + ENNReal.ofReal (μ.sum fun j k ↦ (k : ℝ) / d j) := le_trans hPa hdrop
    rw [← tsub_le_iff_right, ← ENNReal.ofReal_sub _ hμw0] at hchain
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hchain
    push_cast
    nlinarith
  · -- the height of the derivative
    have hCle : (1 : ℝ) ≤ 2 ^ ∑ i, d i := one_le_pow₀ (by norm_num)
    have hQle : (hasseDeriv μ P).mulHeight
        ≤ (2 ^ ∑ i, d i : ℝ) ^ totalWeight K * P.mulHeight ^ 1 := by
      refine MvPolynomial.mulHeight_le_pow_of_forall_iSup_le hP0 hCle (fun v _ ↦ ?_) fun v hv ↦ ?_
      · rw [pow_one]
        refine le_trans (iSup_coeff_hasseDeriv_le v μ P) ?_
        refine mul_le_mul_of_nonneg_right ?_ (Real.iSup_nonneg fun _ ↦ v.nonneg _)
        exact pow_le_pow_right₀ one_le_two (totalDegree_le_sum hPdeg)
      · rw [pow_one]
        exact iSup_coeff_hasseDeriv_le_of_isNonarchimedean
          (AdmissibleAbsValues.isNonarchimedean v hv) μ P
    rw [pow_one] at hQle
    have hlog := Real.log_le_log (MvPolynomial.mulHeight_pos _) hQle
    rw [Real.log_mul (by positivity) (MvPolynomial.mulHeight_pos P).ne', ← Real.rpow_natCast
      ((2 : ℝ) ^ ∑ i, d i) (totalWeight K), Real.log_rpow (by positivity), Real.log_pow] at hlog
    have hcast : ((∑ i, d i : ℕ) : ℝ) = ∑ i, (d i : ℝ) := by push_cast; ring
    rw [hcast] at hlog
    have hsplit : ∑ i, (C₁ i + Real.log 2) * (d i : ℝ)
        = ∑ i, C₁ i * (d i : ℝ) + Real.log 2 * ∑ i, (d i : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit]
    rw [totalWeight_eq_finrank] at hPh hlog ⊢
    nlinarith [hlog, hPh]

end NumberField

end

end Upstream67

-- Upstream file DiophantineApproximation/ApproximationClass.lean
section Upstream68
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






/-!
# Approximation classes

**Mahler's reduction** (Bombieri–Gubler 6.4.2–6.4.4) sorts the solutions of a Diophantine
inequality by *where* they are well approximated, so that the ones that are left behave alike at
every place. It is a partition of a set into finitely many classes, and nothing in it is about
places, heights or number fields: a family of maps `φ a : X → ℝ` whose values are nonnegative and
sum to at most `1` sends a point of `X` to a point of the unit simplex, the simplex is cut into
half-open cells of side `1/N`, and two points lie in the same class when they land in the same
cell.

Three statements come out of it, and Layers 3.2, 3.7 and 5.1 each use them for a different `φ`.

*The classes are finitely many.* A cell that meets the simplex carries a label `c : A → ℕ` with
`∑ a, c a ≤ N`, and there are `(N + |A|).choose |A|` of those — the book's Lemma 6.4.3. Only the
count of Layer 3.7 needs the exact value; the proof of Roth's theorem needs finiteness alone.

*An infinite set has an infinite class.* Pigeonhole, and the reason the reduction is allowed.

*The class pins every coordinate at once.* For a family `f` of numbers in `(0, 1]` whose product
is `< 1`, the profile `log (f a) / log (∏ b, f b)` is a point of the simplex, and the cell
containing it traps each `f a` between two powers of that product — the book's (6.9). This is
what a consumer wants: `|A|` unrelated quantities are replaced by one quantity raised to `|A|`
exponents, each known to within `1/N`.

## Main results

* `Set.ncard_setOf_sum_le`: **Lemma 6.4.3**, the number of labels, `(N + |A|).choose |A|`.
* `Set.Infinite.exists_cellIndex_eq`: an infinite set has an infinite approximation class.
* `Real.le_rpow_cellIndex_div` and `Real.rpow_cellIndex_add_one_div_lt`: the two halves of (6.9).
* `Real.one_sub_card_div_lt_sum_cellIndex_div`: the book's (6.10), the lower bound on the label of
  a cell whose point lies *on* the hyperplane `∑ a, y a = 1`.

## Implementation notes

⚠ **The cell is indexed by its scaled south-west corner**, `c a = ⌊N * y a⌋₊`, and not by the
corner itself: the label is a tuple of natural numbers, which is what makes the count a binomial
coefficient and the pigeonhole a statement about a finite set. The book writes `λ = (⌊N x⌋/N)`
and carries the division; here the division appears only in the estimates that use it.

⚠ **The count is of labels, not of nonempty classes**, and the two differ: a label with
`∑ a, c a ≤ N` need not be attained. This is the direction the applications use — an upper bound
on the number of classes — and it is the direction the book proves.

⚠ **The index type `A` is arbitrary**, and over a number field it is *not* a set of places: the
roadmap's convention is two typed finsets, `Sinf : Finset (InfinitePlace K)` and
`Sfin : Finset (FinitePlace K)`, so a consumer instantiates `A` with the disjoint union of their
coercions to types. Nothing here knows that, which is the point of stating it abstractly — Layer
5.1 uses the same lemmas with `A` a set of *forms*.

⚠ **`∑ a, φ a x ≤ 1` is enough for everything except (6.10)**, which needs the point to lie on
the hyperplane. The book's profile does lie on it, so the distinction costs nothing there; it is
stated as it is so that the pigeonhole can be used for a family that is only subadditive.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
6.4.2–6.4.4.

This is part of Layer 3.1 of the `DiophantineApproximation` roadmap.
-/

section

open Finset

namespace Set

/-- The tuples `c : A → ℕ` with `∑ a, c a ≤ N` — the labels of the cells of side `1/N` that meet
the unit simplex — are finitely many. -/
theorem finite_setOf_sum_le (A : Type*) [Fintype A] (N : ℕ) :
    {c : A → ℕ | ∑ a, c a ≤ N}.Finite := by
  classical
  refine Set.Finite.subset (Finset.finite_toSet
    (Fintype.piFinset fun _ : A ↦ Finset.range (N + 1))) fun c hc ↦ ?_
  have hc' : ∑ a, c a ≤ N := hc
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
  exact fun a ↦ Nat.lt_succ_of_le
    ((Finset.single_le_sum (f := c) (fun i _ ↦ Nat.zero_le (c i)) (Finset.mem_univ a)).trans hc')

/-- **Lemma 6.4.3**: there are `(N + |A|).choose |A|` labels of cells of side `1/N`, one for each
solution in natural numbers of `∑ a, c a ≤ N`. -/
theorem ncard_setOf_sum_le (A : Type*) [Fintype A] (N : ℕ) :
    {c : A → ℕ | ∑ a, c a ≤ N}.ncard = (N + Fintype.card A).choose (Fintype.card A) := by
  classical
  have hfin := finite_setOf_sum_le A N
  have hbij : hfin.toFinset.card
      = #(Finset.finsuppAntidiag (Finset.univ : Finset (Option A)) N) := by
    refine Finset.card_nbij'
      (fun c ↦ Finsupp.equivFunOnFinite.symm fun o ↦ o.elim (N - ∑ a, c a) c)
      (fun F a ↦ F (some a)) (fun c hc ↦ ?_) (fun F hF ↦ ?_) (fun c hc ↦ ?_) fun F hF ↦ ?_
    · have hc' : ∑ a, c a ≤ N := by simpa using hc
      simp only [Finset.mem_coe, Finset.mem_finsuppAntidiag]
      refine ⟨?_, Finset.subset_univ _⟩
      rw [Fintype.sum_option]
      simpa [Finsupp.coe_equivFunOnFinite_symm] using Nat.sub_add_cancel hc'
    · have hF' : F none + ∑ a, F (some a) = N := by simpa using hF
      have hle : ∑ a, F (some a) ≤ N := hF' ▸ Nat.le_add_left _ _
      simpa using hle
    · funext a
      simp
    · have hF' : F none + ∑ a, F (some a) = N := by simpa using hF
      have hnone : N - ∑ a, F (some a) = F none := by rw [← hF', Nat.add_sub_cancel]
      refine Finsupp.ext fun o ↦ ?_
      cases o with
      | none => simpa using hnone
      | some a => simp
  rw [Set.ncard_eq_toFinset_card _ hfin, hbij, Finset.card_finsuppAntidiag_nat_eq_choose,
    Finset.card_univ, Fintype.card_option,
    show Fintype.card A + 1 + N - 1 = N + Fintype.card A from by omega,
    ← Nat.choose_symm (Nat.le_add_left (Fintype.card A) N), Nat.add_sub_cancel]

/-- **Pigeonhole for an infinite set.** If `f` maps `X` into a finite set `T`, then some fibre of
`f` meets `X` in an infinite set. -/
theorem Infinite.exists_infinite_fiber {ι γ : Type*} {X : Set ι} (hX : X.Infinite) {f : ι → γ}
    {T : Set γ} (hT : T.Finite) (hf : ∀ x ∈ X, f x ∈ T) :
    ∃ c ∈ T, {x ∈ X | f x = c}.Infinite := by
  by_contra h
  push Not at h
  refine hX (Set.Finite.subset (hT.biUnion fun c hc ↦ h c hc) fun x hx ↦ ?_)
  exact Set.mem_biUnion (hf x hx) ⟨hx, rfl⟩

end Set

namespace Real

variable {A : Type*}

/-- The label of the half-open cell of side `1/N` containing `y`: its south-west corner, scaled
by `N`. -/
noncomputable def cellIndex (N : ℕ) (y : A → ℝ) (a : A) : ℕ := ⌊(N : ℝ) * y a⌋₊

theorem cellIndex_apply (N : ℕ) (y : A → ℝ) (a : A) :
    cellIndex N y a = ⌊(N : ℝ) * y a⌋₊ := rfl

/-- The south-west corner of the cell of `y` is at most `y`. -/
theorem cellIndex_div_le {N : ℕ} (hN : 0 < N) {y : A → ℝ} {a : A} (hy : 0 ≤ y a) :
    (cellIndex N y a : ℝ) / N ≤ y a := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_iff₀ hN']
  rw [cellIndex_apply]
  calc (⌊(N : ℝ) * y a⌋₊ : ℝ) ≤ (N : ℝ) * y a :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) hy)
  _ = y a * N := mul_comm _ _

/-- `y` is below the north-east corner of its cell. -/
theorem lt_cellIndex_add_one_div {N : ℕ} (hN : 0 < N) (y : A → ℝ) (a : A) :
    y a < ((cellIndex N y a : ℝ) + 1) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [lt_div_iff₀ hN', cellIndex_apply, mul_comm]
  exact Nat.lt_floor_add_one ((N : ℝ) * y a)

/-- **The label of a cell that meets the unit simplex** solves `∑ a, c a ≤ N`. -/
theorem sum_cellIndex_le [Fintype A] {N : ℕ} {y : A → ℝ} (hy : ∀ a, 0 ≤ y a)
    (hsum : ∑ a, y a ≤ 1) : ∑ a, cellIndex N y a ≤ N := by
  have key : ((∑ a, cellIndex N y a : ℕ) : ℝ) ≤ (N : ℝ) := by
    push_cast
    calc ∑ a, (cellIndex N y a : ℝ)
        ≤ ∑ a, (N : ℝ) * y a :=
          Finset.sum_le_sum fun a _ ↦ Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (hy a))
      _ = (N : ℝ) * ∑ a, y a := by rw [Finset.mul_sum]
      _ ≤ (N : ℝ) * 1 := by
          exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (N : ℝ) := mul_one _
  exact_mod_cast key

/-- **The book's (6.10).** A point *on* the hyperplane `∑ a, y a = 1` has a label whose sum is
larger than `N - |A|`. -/
theorem one_sub_card_div_lt_sum_cellIndex_div [Fintype A] {N : ℕ} (hN : 0 < N) {y : A → ℝ}
    (hsum : ∑ a, y a = 1) :
    1 - (Fintype.card A : ℝ) / N < ∑ a, (cellIndex N y a : ℝ) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hlt : ∑ a, y a < ∑ a, ((cellIndex N y a : ℝ) + 1) / N :=
    Finset.sum_lt_sum_of_nonempty
      (by
        rcases isEmpty_or_nonempty A with h | h
        · exfalso
          simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
          exact absurd hsum (by norm_num)
        · exact Finset.univ_nonempty)
      fun a _ ↦ lt_cellIndex_add_one_div hN y a
  have hsplit : ∑ a, ((cellIndex N y a : ℝ) + 1) / N
      = (∑ a, (cellIndex N y a : ℝ) / N) + (Fintype.card A : ℝ) / N := by
    simp only [add_div]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one_div]
  rw [hsum, hsplit] at hlt
  linarith

variable [Fintype A]

/-- The normalized logarithmic profile of a family `f` of numbers in `(0, 1]` whose product is
`< 1`: the point of the unit simplex whose `a`-th coordinate is `log (f a) / log (∏ b, f b)`. -/
noncomputable def logProfile (f : A → ℝ) (a : A) : ℝ := log (f a) / log (∏ b, f b)

theorem logProfile_apply (f : A → ℝ) (a : A) :
    logProfile f a = log (f a) / log (∏ b, f b) := rfl

theorem log_prod_neg {f : A → ℝ} (hpos : ∀ a, 0 < f a) (hprod : ∏ b, f b < 1) :
    log (∏ b, f b) < 0 :=
  Real.log_neg (Finset.prod_pos fun a _ ↦ hpos a) hprod

/-- The profile is nonnegative: both logarithms are `≤ 0`. -/
theorem logProfile_nonneg {f : A → ℝ} (hpos : ∀ a, 0 < f a) (hf : ∀ a, f a ≤ 1)
    (hprod : ∏ b, f b < 1) (a : A) : 0 ≤ logProfile f a :=
  div_nonneg_iff.mpr <| Or.inr ⟨Real.log_nonpos (hpos a).le (hf a),
    (log_prod_neg hpos hprod).le⟩

/-- **The profile lies on the hyperplane.** -/
theorem sum_logProfile {f : A → ℝ} (hpos : ∀ a, 0 < f a) (hprod : ∏ b, f b < 1) :
    ∑ a, logProfile f a = 1 := by
  have hlog : log (∏ b, f b) = ∑ a, log (f a) :=
    Real.log_prod fun a _ ↦ (hpos a).ne'
  simp only [logProfile_apply]
  rw [show (∑ a, log (f a) / log (∏ b, f b)) = (∑ a, log (f a)) / log (∏ b, f b) from
    (Finset.sum_div _ _ _).symm, ← hlog]
  exact div_self (log_prod_neg hpos hprod).ne

/-- **The upper half of the book's (6.9).** -/
theorem le_rpow_cellIndex_div {N : ℕ} (hN : 0 < N) {f : A → ℝ} (hpos : ∀ a, 0 < f a)
    (hf : ∀ a, f a ≤ 1) (hprod : ∏ b, f b < 1) (a : A) :
    f a ≤ (∏ b, f b) ^ ((cellIndex N (logProfile f) a : ℝ) / N) := by
  have hprod0 : 0 < ∏ b, f b := Finset.prod_pos fun b _ ↦ hpos b
  have hL : log (∏ b, f b) < 0 := log_prod_neg hpos hprod
  rw [← Real.log_le_log_iff (hpos a) (Real.rpow_pos_of_pos hprod0 _), Real.log_rpow hprod0]
  have hcell := cellIndex_div_le (y := logProfile f) hN (logProfile_nonneg hpos hf hprod a)
  rw [logProfile_apply, le_div_iff_of_neg hL] at hcell
  exact hcell

/-- **The lower half of the book's (6.9).** -/
theorem rpow_cellIndex_add_one_div_lt {N : ℕ} (hN : 0 < N) {f : A → ℝ} (hpos : ∀ a, 0 < f a)
    (hprod : ∏ b, f b < 1) (a : A) :
    (∏ b, f b) ^ (((cellIndex N (logProfile f) a : ℝ) + 1) / N) < f a := by
  have hprod0 : 0 < ∏ b, f b := Finset.prod_pos fun b _ ↦ hpos b
  have hL : log (∏ b, f b) < 0 := log_prod_neg hpos hprod
  rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hprod0 _) (hpos a), Real.log_rpow hprod0]
  have hcell := lt_cellIndex_add_one_div hN (logProfile f) a
  rw [logProfile_apply, div_lt_iff_of_neg hL] at hcell
  exact hcell

end Real

namespace Set

/-- **Lemma 6.4.3, in the form the applications quote**: at most `(N + |A|).choose |A|` of the
classes of size `1/N` are nonempty. -/
theorem ncard_image_cellIndex_le {ι A : Type*} [Fintype A] {X : Set ι} (φ : A → ι → ℝ)
    (hφ0 : ∀ a, ∀ x ∈ X, 0 ≤ φ a x) (hφ1 : ∀ x ∈ X, ∑ a, φ a x ≤ 1) (N : ℕ) :
    ((fun x ↦ Real.cellIndex N fun a ↦ φ a x) '' X).ncard
      ≤ (N + Fintype.card A).choose (Fintype.card A) := by
  rw [← ncard_setOf_sum_le A N]
  refine Set.ncard_le_ncard ?_ (finite_setOf_sum_le A N)
  rintro c ⟨x, hx, rfl⟩
  exact Real.sum_cellIndex_le (fun a ↦ hφ0 a x hx) (hφ1 x hx)

/-- **An infinite set has an infinite approximation class.** For any `N`, one of the finitely many
cells of side `1/N` contains the profile of infinitely many points of `X`; the class is named by
its label, which solves `∑ a, c a ≤ N`. -/
theorem Infinite.exists_cellIndex_eq {ι A : Type*} [Fintype A] {X : Set ι} (hX : X.Infinite)
    (φ : A → ι → ℝ) (hφ0 : ∀ a, ∀ x ∈ X, 0 ≤ φ a x) (hφ1 : ∀ x ∈ X, ∑ a, φ a x ≤ 1) (N : ℕ) :
    ∃ c : A → ℕ, (∑ a, c a ≤ N) ∧ {x ∈ X | Real.cellIndex N (fun a ↦ φ a x) = c}.Infinite := by
  obtain ⟨c, hc, hinf⟩ := hX.exists_infinite_fiber (f := fun x ↦ Real.cellIndex N fun a ↦ φ a x)
    (T := {c : A → ℕ | ∑ a, c a ≤ N}) (finite_setOf_sum_le A N)
    fun x hx ↦ Real.sum_cellIndex_le (fun a ↦ hφ0 a x hx) (hφ1 x hx)
  exact ⟨c, hc, hinf⟩

end Set

/-!
### Acceptance criteria

The formula is checked against a hand count, the hypothesis that the point lies in the simplex is
shown to be load-bearing, and the upper half of (6.9) is shown to be attained.
-/

/-- **Acceptance test: at `N = 0` there is exactly one class**, the one the formula counts. -/
example : {c : Fin 2 → ℕ | ∑ a, c a ≤ 0} = {0} := by
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.sum_univ_two, Nat.le_zero,
    Nat.add_eq_zero_iff]
  constructor
  · rintro ⟨h0, h1⟩
    funext a
    fin_cases a <;> assumption
  · rintro rfl
    exact ⟨rfl, rfl⟩

example : {c : Fin 2 → ℕ | ∑ a, c a ≤ 0}.ncard = (0 + Fintype.card (Fin 2)).choose 2 := by
  rw [Set.ncard_setOf_sum_le]
  norm_num

/-- **Rejection test: the classes are the cells of the simplex, not of the cube.** The constant
family `y a = 1` has every coordinate in `[0, 1]`, and its label at `N = 1` sums to `2`: without
`∑ a, y a ≤ 1` the labels are not the `(N + |A|).choose |A|` solutions of `∑ a, c a ≤ N` but the
`(N + 1) ^ |A|` cells of the cube, which at `N = 1` and `|A| = 2` is `4` against `3`. -/
example : ¬ ∑ a, Real.cellIndex 1 (fun _ : Fin 2 ↦ (1 : ℝ)) a ≤ 1 := by
  norm_num [Real.cellIndex_apply, Fin.sum_univ_two]

/-- **Acceptance test: the upper half of (6.9) is attained**, so its exponent is not off by one.
For the constant family `f = 1/4` in one coordinate the profile is `1`, the label at `N = 2` is
`2`, and the bound `f a ≤ (∏ b, f b) ^ (c a / N)` holds with equality. -/
example : (∏ _b : Fin 1, (1 / 4 : ℝ)) ^
    ((Real.cellIndex 2 (Real.logProfile fun _ : Fin 1 ↦ (1 / 4 : ℝ)) 0 : ℝ) / 2) = 1 / 4 := by
  have hp : (∏ _b : Fin 1, (1 / 4 : ℝ)) = 1 / 4 := by simp
  have hlog : Real.log (1 / 4 : ℝ) ≠ 0 := by
    have : Real.log (1 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    exact this.ne
  have hprof : Real.logProfile (fun _ : Fin 1 ↦ (1 / 4 : ℝ)) 0 = 1 := by
    rw [Real.logProfile_apply, hp]
    exact div_self hlog
  rw [hp, Real.cellIndex_apply, hprof]
  norm_num [Real.rpow_one]

end
end Upstream68

-- Upstream file DiophantineApproximation/IndependentHeights.lean
section Upstream69
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# `(L, M)`-independent sequences

The second half of Mahler's reduction (Bombieri–Gubler 6.4.4). Roth's theorem is proved by
contradiction from an infinite set of solutions, and the proof needs from that set not one
solution but a whole tuple, with the heights spread out: `h (β 0) ≥ L`, so that the auxiliary
polynomial's error terms are small against every `h (β j)`, and `h (β (j + 1)) ≥ M h (β j)`, so
that the degrees `d j ≈ D / h (β j)` drop fast enough for Roth's lemma. Such a tuple exists
inside *every* infinite subset of a number field, and the only thing that makes it exist is
**Northcott's theorem**: a set of bounded height is finite, so an infinite set contains an
element of height above any bound at all.

Put together with `DiophantineApproximation/ApproximationClass.lean`, this is the reduction the
proof of Roth's theorem opens with: an infinite set of solutions contains an `(L, M)`-independent
sequence *all of whose terms lie in one approximation class*.

## Main results

* `NumberField.IsHeightIndependent`: the property, for a sequence.
* `NumberField.exists_isHeightIndependent`: every infinite subset of a number field contains an
  `(L, M)`-independent sequence, for every `L` and `M`.
* `NumberField.exists_isHeightIndependent_comp`: the same for a family of points indexed by an
  arbitrary set of unbounded height, choosing indices rather than points.
* `NumberField.IsHeightIndependent.injective`: with `0 < L` and `1 < M` the terms are distinct,
  their heights being strictly increasing.
* `NumberField.exists_cellIndex_eq_and_isHeightIndependent`: **6.4.4**, the two reductions at
  once.

## Implementation notes

⚠ **The heights are Mathlib's relative `logHeight₁`, not the book's absolute `h`**, and the two
differ by the factor `totalWeight K`. Nothing is lost: `M` is a ratio of two heights, so it reads
the same in both normalizations, and `L` is universally quantified, so the statement with a
relative `L` and the statement with an absolute one are the same statement. A consumer that
mixes this bound with an absolute one has to put the factor back, as everywhere else in this
roadmap.

⚠ **The sequence is indexed by `ℕ`, not by `Fin m`.** The book takes an infinite subsequence and
then uses its first `m` terms; an infinite sequence is the stronger statement and the `Fin m`
form is `fun j : Fin m ↦ β j`, so it is what is proved here.

⚠ **`1 < M` is not needed for existence**, only for distinctness: at `M ≤ 1` the sequence may
repeat a value and the conclusion is still true, and it is the consumer of 3.2 — where `M` is
large — that needs the terms to differ.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
6.4.4 and Theorem 1.6.8.

This is part of Layer 3.1 of the `DiophantineApproximation` roadmap.
-/

section

open Height

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- **`(L, M)`-independence** (Bombieri–Gubler 6.4.4): the first term has height at least `L`, and
each term has height at least `M` times the height of its predecessor. -/
def IsHeightIndependent (L M : ℝ) (β : ℕ → K) : Prop :=
  L ≤ logHeight₁ (β 0) ∧ ∀ j, M * logHeight₁ (β j) ≤ logHeight₁ (β (j + 1))

/-- **An infinite set contains elements of arbitrarily large height**, by Northcott's theorem. -/
theorem exists_mem_lt_logHeight₁ {X : Set K} (hX : X.Infinite) (C : ℝ) :
    ∃ x ∈ X, C < logHeight₁ x := by
  by_contra h
  push Not at h
  exact hX ((NumberField.finite_setOfPred_logHeight₁_le K C).subset fun x hx ↦ h x hx)

/-- **A family of points of unbounded height on `X` has an `(L, M)`-independent subsequence.**
What is chosen is a sequence of *indices* `x j ∈ X`, and the terms are the points `g (x j)`: two
indices may carry the same point. That is the form Layer 3.8 needs, where every index is a pair
of a point and its own targets. -/
theorem exists_isHeightIndependent_comp {ι : Type*} (g : ι → K) {X : Set ι}
    (hX : ∀ C : ℝ, ∃ x ∈ X, C < logHeight₁ (g x)) (L M : ℝ) :
    ∃ x : ℕ → ι, (∀ j, x j ∈ X) ∧ IsHeightIndependent L M fun j ↦ g (x j) := by
  choose y hyX hy using hX
  refine ⟨fun j ↦ Nat.rec (motive := fun _ ↦ ι) (y L)
    (fun _ prev ↦ y (M * logHeight₁ (g prev))) j, fun j ↦ ?_, (hy L).le, fun j ↦ (hy _).le⟩
  cases j with
  | zero => exact hyX L
  | succ j => exact hyX _

/-- **Every infinite subset of a number field contains an `(L, M)`-independent sequence.** -/
theorem exists_isHeightIndependent {X : Set K} (hX : X.Infinite) (L M : ℝ) :
    ∃ β : ℕ → K, (∀ j, β j ∈ X) ∧ IsHeightIndependent L M β :=
  exists_isHeightIndependent_comp id (exists_mem_lt_logHeight₁ hX) L M

/-- The heights of an `(L, M)`-independent sequence are strictly increasing, once `L` is positive
and `M` exceeds `1`. -/
theorem IsHeightIndependent.strictMono_logHeight₁ {L M : ℝ} {β : ℕ → K}
    (hβ : IsHeightIndependent L M β) (hL : 0 < L) (hM : 1 < M) :
    StrictMono fun j ↦ logHeight₁ (β j) := by
  have hpos : ∀ j, 0 < logHeight₁ (β j) := by
    intro j
    induction j with
    | zero => exact lt_of_lt_of_le hL hβ.1
    | succ j ih => exact lt_of_lt_of_le (by nlinarith) (hβ.2 j)
  exact strictMono_nat_of_lt_succ fun j ↦
    lt_of_lt_of_le (by nlinarith [hpos j]) (hβ.2 j)

/-- **The terms of an `(L, M)`-independent sequence are distinct**, once `0 < L` and `1 < M`. -/
theorem IsHeightIndependent.injective {L M : ℝ} {β : ℕ → K} (hβ : IsHeightIndependent L M β)
    (hL : 0 < L) (hM : 1 < M) : Function.Injective β :=
  fun _ _ hij ↦ (hβ.strictMono_logHeight₁ hL hM).injective (congrArg logHeight₁ hij)

/-- **Bombieri–Gubler 6.4.4**, the two reductions at once: an infinite set of points of a number
field contains an `(L, M)`-independent sequence all of whose terms lie in one approximation class
of size `1/N`. -/
theorem exists_cellIndex_eq_and_isHeightIndependent {A : Type*} [Fintype A] (φ : A → K → ℝ)
    {X : Set K} (hX : X.Infinite) (hφ0 : ∀ a, ∀ x ∈ X, 0 ≤ φ a x) (hφ1 : ∀ x ∈ X, ∑ a, φ a x ≤ 1)
    (N : ℕ) (L M : ℝ) :
    ∃ c : A → ℕ, (∑ a, c a ≤ N) ∧ ∃ β : ℕ → K, (∀ j, β j ∈ X) ∧
      (∀ j, Real.cellIndex N (fun a ↦ φ a (β j)) = c) ∧ IsHeightIndependent L M β := by
  obtain ⟨c, hc, hinf⟩ := hX.exists_cellIndex_eq φ hφ0 hφ1 N
  obtain ⟨β, hβX, hβ⟩ := exists_isHeightIndependent hinf L M
  exact ⟨c, hc, β, fun j ↦ (hβX j).1, fun j ↦ (hβX j).2, hβ⟩

/-- The `Fin (m + 1)`-indexed form: a tuple whose heights start above `L` and grow by a factor
`M` at each step, which is the shape the auxiliary polynomial and Roth's lemma consume. -/
theorem exists_fin_le_logHeight₁ {X : Set K} (hX : X.Infinite) (L M : ℝ) (m : ℕ) :
    ∃ β : Fin (m + 1) → K, (∀ j, β j ∈ X) ∧ L ≤ logHeight₁ (β 0) ∧
      ∀ j : Fin m, M * logHeight₁ (β j.castSucc) ≤ logHeight₁ (β j.succ) := by
  obtain ⟨β, hβX, hβ0, hβs⟩ := exists_isHeightIndependent hX L M
  refine ⟨fun j ↦ β j, fun j ↦ hβX _, hβ0, fun j ↦ ?_⟩
  simpa [Fin.val_succ] using hβs j

/-!
### Acceptance criteria

The sequence the existence theorem produces is checked to be genuinely infinite, and the
hypothesis that `X` is infinite is checked to be load-bearing.
-/

/-- **Acceptance test: the terms are distinct and their heights are unbounded.** -/
example : ∃ β : ℕ → ℚ, StrictMono fun j ↦ logHeight₁ (β j) := by
  obtain ⟨β, -, hβ⟩ := exists_isHeightIndependent (X := (Set.univ : Set ℚ)) Set.infinite_univ 1 2
  exact ⟨β, hβ.strictMono_logHeight₁ one_pos one_lt_two⟩

/-- **Rejection test: `X.Infinite` is load-bearing**, and not merely a convenience. The set
`{0, 1}` of rationals is nonempty and every element of it has height `1`, so no sequence in it is
`(1, 2)`-independent: Northcott's theorem is used at full strength, on a set that has to be
infinite before it can contain an element of height above a given bound. -/
example : ¬ ∃ β : ℕ → ℚ, (∀ j, β j ∈ ({0, 1} : Set ℚ)) ∧ IsHeightIndependent 1 2 β := by
  rintro ⟨β, hβX, hβ0, -⟩
  have hzero : logHeight₁ (β 0) = 0 := by
    rcases hβX 0 with h | h <;> rw [h]
    · exact logHeight₁_zero
    · exact logHeight₁_one
  rw [hzero] at hβ0
  norm_num at hβ0

end NumberField

end
end Upstream69

-- Upstream file DiophantineApproximation/RothClass.lean
section Upstream70
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/



/-!
# One approximation class, in the form Roth's proof consumes

Layer 3.1 partitions an infinite set into approximation classes and finds an `(L, M)`-independent
sequence inside one of them. What Roth's proof uses is the *consequence*: a family of exponents
`λ a ≥ 0`, one for each place of `S`, with `∑ a, λ a ≥ 1 − |S| / N`, such that every term of the
sequence satisfies

```text
f a (β j) ≤ H(β j) ^ (−κ λ a)
```

at every place — the local approximation factors of all the `β j` are governed by *one* vector of
exponents and by the height of the term alone. That is the book's (6.9) and (6.10) read together
against the hypothesis `Λ(β) ≤ H(β)^{−κ}`, and it is the only thing Steps I to V ever quote.

The statement is proved for an arbitrary finite index type and an arbitrary family
`f : A → K → ℝ`, as in Layer 3.1: nothing here is about places. The arithmetic is Northcott's
theorem, inside Layer 3.1.

## Main results

* `NumberField.exists_isHeightIndependent_forall_le_rpow`: **Step 0 of Roth's proof**
  (Bombieri–Gubler 6.4.2–6.4.4) in the form the rest of the proof consumes.

## Implementation notes

⚠ **The hypotheses force `Λ(β) < 1`, and that is where `0 < κ` and `1 < H(β)` are used.** A
member of `X` with height `1` would have `Λ(β) ≤ 1` with no room, the logarithmic profile would
divide by `log 1 = 0`, and the classification would be vacuous. The consumer discards the finitely
many elements of height at most `1` by Northcott before applying this lemma.

⚠ **`λ a` is `c a / N`, not the profile itself.** The profile varies inside a class; the *label*
`c a` does not, and it is the label that (6.10) bounds from below. The exponents are therefore
rational with denominator `N`, which is what lets `N → ∞` recover the full strength.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
§6.4.2 to §6.4.4.

This is part of Layer 3.2 of the `DiophantineApproximation` roadmap, and consumes Layer 3.1.
-/

section

open Height

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {A : Type*} [Fintype A]

/-- **Step 0 of Roth's proof** (Bombieri–Gubler 6.4.2–6.4.4), in the form the rest of the proof
consumes. -/
theorem exists_isHeightIndependent_forall_le_rpow (f : A → K → ℝ) {X : Set K} (hX : X.Infinite)
    (hpos : ∀ a, ∀ β ∈ X, 0 < f a β) (hle : ∀ a, ∀ β ∈ X, f a β ≤ 1)
    {κ : ℝ} (hκ : 0 < κ)
    (happrox : ∀ β ∈ X, (∏ a, f a β) ≤ mulHeight₁ β ^ (-κ))
    (hheight : ∀ β ∈ X, 1 < mulHeight₁ β)
    {N : ℕ} (hN : 0 < N) (L M : ℝ) :
    ∃ lam : A → ℝ, (∀ a, 0 ≤ lam a) ∧ 1 - (Fintype.card A : ℝ) / N ≤ ∑ a, lam a ∧
      ∃ β : ℕ → K, (∀ j, β j ∈ X) ∧ IsHeightIndependent L M β ∧
        ∀ j a, f a (β j) ≤ mulHeight₁ (β j) ^ (-κ * lam a) := by
  -- every member of `X` is a non-trivial approximation
  have hprod : ∀ β ∈ X, (∏ a, f a β) < 1 := fun β hβ ↦
    lt_of_le_of_lt (happrox β hβ) (Real.rpow_lt_one_of_one_lt_of_neg (hheight β hβ) (by linarith))
  set φ : A → K → ℝ := fun a β ↦ Real.logProfile (fun b ↦ f b β) a with hφdef
  have hφ0 : ∀ a, ∀ β ∈ X, 0 ≤ φ a β := fun a β hβ ↦
    Real.logProfile_nonneg (fun b ↦ hpos b β hβ) (fun b ↦ hle b β hβ) (hprod β hβ) a
  have hφsum : ∀ β ∈ X, ∑ a, φ a β = 1 := fun β hβ ↦
    Real.sum_logProfile (fun b ↦ hpos b β hβ) (hprod β hβ)
  obtain ⟨c, _, β, hβX, hβc, hβind⟩ :=
    exists_cellIndex_eq_and_isHeightIndependent φ hX hφ0
      (fun β hβ ↦ le_of_eq (hφsum β hβ)) N L M
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun a ↦ (c a : ℝ) / N, fun a ↦ by positivity, ?_, β, hβX, hβind, fun j a ↦ ?_⟩
  · have h610 := Real.one_sub_card_div_lt_sum_cellIndex_div (y := fun a ↦ φ a (β 0)) hN
      (hφsum (β 0) (hβX 0))
    rw [hβc 0] at h610
    exact h610.le
  · have hβj := hβX j
    have hpos' : ∀ b, 0 < f b (β j) := fun b ↦ hpos b (β j) hβj
    have hprod0 : (0 : ℝ) < ∏ b, f b (β j) := Finset.prod_pos fun b _ ↦ hpos' b
    have hcell := Real.le_rpow_cellIndex_div (f := fun b ↦ f b (β j)) hN hpos'
      (fun b ↦ hle b (β j) hβj) (hprod (β j) hβj) a
    rw [show Real.logProfile (fun b ↦ f b (β j)) = fun a ↦ φ a (β j) from rfl, hβc j] at hcell
    refine le_trans hcell ?_
    calc (∏ b, f b (β j)) ^ ((c a : ℝ) / N)
        ≤ (mulHeight₁ (β j) ^ (-κ)) ^ ((c a : ℝ) / N) :=
          Real.rpow_le_rpow hprod0.le (happrox (β j) hβj) (by positivity)
      _ = mulHeight₁ (β j) ^ (-κ * ((c a : ℝ) / N)) := by
          rw [← Real.rpow_mul (le_of_lt (lt_trans zero_lt_one (hheight (β j) hβj)))]

end NumberField

end

end Upstream70

-- Upstream file DiophantineApproximation/FundamentalInequality.lean
section Upstream71
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/



-- Used only inside proofs.




/-!
# The fundamental inequality

Let `K` be a number field and `x ≠ 0` an element of it. Pick any set of infinite places and any
set of finite places of `K` and multiply the local factors of `x` over them, the infinite ones
weighted by `InfinitePlace.mult`. The **fundamental inequality** says that the result is trapped
between the multiplicative height of `x` and its reciprocal:

```text
(mulHeight₁ x)⁻¹ ≤ (∏ v ∈ S∞, |x|_v ^ mult v) * ∏ v ∈ S₀, |x|_v ≤ mulHeight₁ x.
```

Both bounds are sharp — at `K = ℚ`, `x = 2` the empty set of finite places and the one infinite
place give the right-hand equality, and the `2`-adic place alone gives the left-hand one.

The same bookkeeping in the form Liouville's inequality uses replaces each local factor by
`min 1 |x|_v` and takes *all* places: then the product is exactly `(mulHeight₁ x)⁻¹`, because
`min 1 t * max t 1 = t` turns the product formula into the definition of the height. Cutting the
product down to a finite set of places can only increase it, since every factor is at most `1`,
and that is the fundamental inequality in the shape Layer 0.4's second half consumes.

## Main results

* `NumberField.prod_apply_le_mulHeight₁` and `NumberField.inv_mulHeight₁_le_prod_apply`: the two
  halves of the fundamental inequality. Bombieri–Gubler (1.8).
* `NumberField.prod_min_one_apply_eq_inv_mulHeight₁`: over *all* places the truncated product is
  the reciprocal of the height, on the nose.
* `NumberField.inv_mulHeight₁_le_prod_min_one_apply`: the truncated product over a finite set of
  places is at least `(mulHeight₁ x)⁻¹`, and `NumberField.finprod_min_one_le_prod` is the finite
  half of it on its own.
* `NumberField.max_apply_one_le_mulHeight₁_of_liesOver_infinitePlace` and its finite twin: an
  absolute value of an extension over a place of `K` is at most the height,
  `max |x|_w 1 ≤ H(x)`; `NumberField.InfinitePlace.max_apply_one_le_mulHeight₁` and
  `NumberField.FinitePlace.max_apply_one_le_mulHeight₁` are the case of a place.
* `NumberField.FinitePlace.hasFiniteMulSupport_max_one` and
  `NumberField.FinitePlace.hasFiniteMulSupport_min_one`: the two truncations of `v ↦ |x|_v` still
  have finite multiplicative support, which is what makes the `finprod`s above meaningful.

## Implementation notes

⚠ **The lower bound needs no product formula.** The obvious route — the complementary product is
the reciprocal, by the product formula, and the upper bound applies to it — runs into the
complement of a `Finset` of finite places, which is not a `Finset`. Replacing `x` by `x⁻¹` avoids
it: the product over the *same* two sets is inverted, and `Height.mulHeight₁_inv` says the bound
is unchanged. The product formula enters only in
`NumberField.prod_min_one_apply_eq_inv_mulHeight₁`, where the products do run over all places.

⚠ **`min` is written `min 1 t` and `max` is written `max t 1`.** The first is the truncation
Liouville's inequality takes, the second is the one `Height.mulHeight₁_eq` is stated with;
`min_mul_max` multiplies them in that order only after a `max_comm`, and keeping both spellings
as they are found avoids rewriting the height of a whole number field into a nonstandard form.

⚠ **Two `finprod`-versus-`Finset.prod` comparisons are needed and Mathlib has neither.** A
subproduct of factors `≥ 1` is at most the whole `finprod`, and a subproduct of factors `≤ 1` is
at least it. Both are `finprod_le_finprod₀` against the function that is `f` on the `Finset` and
`1` off it, which is the same device `DiophantineApproximation/SAdicHeight.lean` uses.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
(1.8) and Lemma 1.5.18.

This is the first half of Layer 0.4 of the `DiophantineApproximation` roadmap; the bound at one
absolute value over a place was added for Layer 3.8, and it is the one statement of the file that
quotes Layer 0.1.
-/

section

open Height

namespace NumberField

/-!
### Comparing a `Finset.prod` with a `finprod`
-/

section Finprod

variable {α : Type*}

private theorem hasFiniteMulSupport_mulIndicator (s : Finset α) (f : α → ℝ) :
    Function.HasFiniteMulSupport ((s : Set α).mulIndicator f) := by
  refine Set.Finite.subset s.finite_toSet fun a ha ↦ ?_
  simp only [Function.mem_mulSupport, Set.mulIndicator_apply_ne_one] at ha
  exact ha.1

private theorem finprod_mulIndicator_eq_prod (s : Finset α) (f : α → ℝ) :
    (∏ᶠ a, (s : Set α).mulIndicator f a) = ∏ a ∈ s, f a := by
  rw [← finprod_mem_def, finprod_mem_coe_finset]

/-- A subproduct of factors `≥ 1` is at most the whole `finprod`. -/
private theorem prod_le_finprod_of_one_le {f : α → ℝ} (s : Finset α) (hf : ∀ a, 1 ≤ f a)
    (hfin : Function.HasFiniteMulSupport f) : ∏ a ∈ s, f a ≤ ∏ᶠ a, f a := by
  rw [← finprod_mulIndicator_eq_prod s f]
  exact finprod_le_finprod₀ (hasFiniteMulSupport_mulIndicator s f)
    (fun a ↦ le_trans zero_le_one (Set.one_le_mulIndicator (fun b _ ↦ hf b) a)) hfin
    (Set.mulIndicator_le_self' fun b _ ↦ hf b)

/-- A subproduct of factors `≤ 1` is at least the whole `finprod`. -/
private theorem finprod_le_prod_of_le_one {f : α → ℝ} (s : Finset α) (hf0 : ∀ a, 0 ≤ f a)
    (hf : ∀ a, f a ≤ 1) (hfin : Function.HasFiniteMulSupport f) : ∏ᶠ a, f a ≤ ∏ a ∈ s, f a := by
  rw [← finprod_mulIndicator_eq_prod s f]
  exact finprod_le_finprod₀ hfin hf0 (hasFiniteMulSupport_mulIndicator s f)
    (Set.le_mulIndicator (fun _ _ ↦ le_rfl) fun b _ ↦ hf b)

end Finprod

variable {K : Type*} [Field K] [NumberField K]

/-- **Truncating from below keeps the finite multiplicative support.** -/
theorem FinitePlace.hasFiniteMulSupport_max_one {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport fun v : FinitePlace K ↦ max (v x) 1 :=
  Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) fun v hv ↦ by
    simp only [Function.mem_mulSupport] at hv ⊢
    exact fun h ↦ hv (by rw [h, max_self])

/-- **Truncating from above keeps the finite multiplicative support.** -/
theorem FinitePlace.hasFiniteMulSupport_min_one {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport fun v : FinitePlace K ↦ min 1 (v x) :=
  Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) fun v hv ↦ by
    simp only [Function.mem_mulSupport] at hv ⊢
    exact fun h ↦ hv (by rw [h, min_self])

/-!
### The fundamental inequality
-/

variable (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))

/-- **The fundamental inequality, upper bound** (Bombieri–Gubler (1.8)). The product of the local
factors of `x` over any set of places is at most the height of `x`. -/
theorem prod_apply_le_mulHeight₁ {x : K} (hx : x ≠ 0) :
    (∏ v ∈ Sinf, v x ^ v.mult) * ∏ v ∈ Sfin, v x ≤ mulHeight₁ x := by
  rw [mulHeight₁_eq]
  have hinf : (∏ v ∈ Sinf, v x ^ v.mult) ≤ ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult :=
    calc (∏ v ∈ Sinf, v x ^ v.mult) ≤ ∏ v ∈ Sinf, max (v x) 1 ^ v.mult :=
          Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (apply_nonneg _ _) _)
            fun v _ ↦ pow_le_pow_left₀ (apply_nonneg _ _) (le_max_left _ _) _
      _ ≤ ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult :=
          Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
            (fun v _ ↦ pow_nonneg (le_trans (apply_nonneg _ _) (le_max_left _ _)) _)
            fun v _ _ ↦ one_le_pow₀ (le_max_right _ _)
  have hfin : (∏ v ∈ Sfin, v x) ≤ ∏ᶠ v : FinitePlace K, max (v x) 1 :=
    calc (∏ v ∈ Sfin, v x) ≤ ∏ v ∈ Sfin, max (v x) 1 :=
          Finset.prod_le_prod₀ (fun v _ ↦ apply_nonneg _ _) fun v _ ↦ le_max_left _ _
      _ ≤ ∏ᶠ v : FinitePlace K, max (v x) 1 :=
          prod_le_finprod_of_one_le _ (fun _ ↦ le_max_right _ _)
            (FinitePlace.hasFiniteMulSupport_max_one hx)
  exact mul_le_mul hinf hfin (Finset.prod_nonneg fun v _ ↦ apply_nonneg _ _)
    (Finset.prod_nonneg fun v _ ↦ pow_nonneg (le_trans (apply_nonneg _ _) (le_max_left _ _)) _)

/-- The product of the local factors of a nonzero `x` over any set of places is positive. -/
theorem prod_apply_pos {x : K} (hx : x ≠ 0) :
    0 < (∏ v ∈ Sinf, v x ^ v.mult) * ∏ v ∈ Sfin, v x :=
  mul_pos (Finset.prod_pos fun _ _ ↦ pow_pos (InfinitePlace.pos_iff.mpr hx) _)
    (Finset.prod_pos fun _ _ ↦ FinitePlace.pos_iff.mpr hx)

/-- **The fundamental inequality, lower bound** (Bombieri–Gubler (1.8)). The product of the local
factors of `x` over any set of places is at least the reciprocal of the height of `x`. -/
theorem inv_mulHeight₁_le_prod_apply {x : K} (hx : x ≠ 0) :
    (mulHeight₁ x)⁻¹ ≤ (∏ v ∈ Sinf, v x ^ v.mult) * ∏ v ∈ Sfin, v x := by
  have h := prod_apply_le_mulHeight₁ Sinf Sfin (inv_ne_zero hx)
  rw [mulHeight₁_inv] at h
  have heq : (∏ v ∈ Sinf, v x⁻¹ ^ v.mult) * ∏ v ∈ Sfin, v x⁻¹
      = ((∏ v ∈ Sinf, v x ^ v.mult) * ∏ v ∈ Sfin, v x)⁻¹ := by
    rw [mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
    refine congrArg₂ _ (Finset.prod_congr rfl fun v _ ↦ ?_)
      (Finset.prod_congr rfl fun v _ ↦ map_inv₀ _ _)
    rw [map_inv₀, inv_pow]
  rw [heq] at h
  exact (inv_le_comm₀ (prod_apply_pos Sinf Sfin hx) (mulHeight₁_pos x)).mp h

/-!
### The truncated product
-/

/-- **The truncated local factors of `x` multiply to the reciprocal of its height.** This is the
product formula read through `min 1 t * max t 1 = t`, and it is the form Liouville's inequality
starts from. -/
theorem prod_min_one_apply_eq_inv_mulHeight₁ {x : K} (hx : x ≠ 0) :
    ((∏ v : InfinitePlace K, min 1 (v x) ^ v.mult) * ∏ᶠ v : FinitePlace K, min 1 (v x))
      = (mulHeight₁ x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have hAC : ((∏ v : InfinitePlace K, min 1 (v x) ^ v.mult)
      * ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult) = ∏ v : InfinitePlace K, v x ^ v.mult := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [← mul_pow, max_comm, min_mul_max, one_mul]
  have hBD : ((∏ᶠ v : FinitePlace K, min 1 (v x)) * ∏ᶠ v : FinitePlace K, max (v x) 1)
      = ∏ᶠ v : FinitePlace K, v x := by
    rw [← finprod_mul_distrib (FinitePlace.hasFiniteMulSupport_min_one hx)
      (FinitePlace.hasFiniteMulSupport_max_one hx)]
    exact finprod_congr fun v ↦ by rw [max_comm, min_mul_max, one_mul]
  calc ((∏ v : InfinitePlace K, min 1 (v x) ^ v.mult) * ∏ᶠ v : FinitePlace K, min 1 (v x))
        * mulHeight₁ x
      = ((∏ v : InfinitePlace K, min 1 (v x) ^ v.mult)
          * ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult)
        * ((∏ᶠ v : FinitePlace K, min 1 (v x)) * ∏ᶠ v : FinitePlace K, max (v x) 1) := by
        rw [mulHeight₁_eq]; ring
    _ = (∏ v : InfinitePlace K, v x ^ v.mult) * ∏ᶠ v : FinitePlace K, v x := by rw [hAC, hBD]
    _ = 1 := prod_abs_eq_one hx

/-- **The truncated finite part of the height is at most any of its finite subproducts.** Every
factor being at most `1`, dropping the places outside `Sfin` can only increase the product. -/
theorem finprod_min_one_le_prod {x : K} (hx : x ≠ 0) :
    (∏ᶠ v : FinitePlace K, min 1 (v x)) ≤ ∏ v ∈ Sfin, min 1 (v x) :=
  finprod_le_prod_of_le_one _ (fun _ ↦ le_min zero_le_one (apply_nonneg _ _))
    (fun _ ↦ min_le_left _ _) (FinitePlace.hasFiniteMulSupport_min_one hx)

/-- **The fundamental inequality in truncated form.** Cutting the product of
`NumberField.prod_min_one_apply_eq_inv_mulHeight₁` down to a finite set of places can only
increase it, every factor being at most `1`. -/
theorem inv_mulHeight₁_le_prod_min_one_apply {x : K} (hx : x ≠ 0) :
    (mulHeight₁ x)⁻¹
      ≤ (∏ v ∈ Sinf, min 1 (v x) ^ v.mult) * ∏ v ∈ Sfin, min 1 (v x) := by
  rw [← prod_min_one_apply_eq_inv_mulHeight₁ hx]
  have hle0 : ∀ v : InfinitePlace K, 0 ≤ min 1 (v x) :=
    fun _ ↦ le_min zero_le_one (apply_nonneg _ _)
  have hinf : (∏ v : InfinitePlace K, min 1 (v x) ^ v.mult)
      ≤ ∏ v ∈ Sinf, min 1 (v x) ^ v.mult :=
    Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ _)
      (fun v _ ↦ pow_nonneg (hle0 v) _) fun v _ _ ↦ pow_le_one₀ (hle0 v) (min_le_left _ _)
  have hfin : (∏ᶠ v : FinitePlace K, min 1 (v x)) ≤ ∏ v ∈ Sfin, min 1 (v x) :=
    finprod_min_one_le_prod Sfin hx
  exact mul_le_mul hinf hfin (finprod_nonneg fun _ ↦ le_min zero_le_one (apply_nonneg _ _))
    (Finset.prod_nonneg fun v _ ↦ pow_nonneg (hle0 v) _)

/-!
### One absolute value at a time

The upper bound at a single place, and then at an absolute value of an extension lying over a
place: `max |x|_w 1 ≤ H(x)`. The second is the size of a target bounded by its height, which
Layer 3.8 needs when the targets move; it is the upper bound read through Layer 0.1's
classification, and it is false for an arbitrary absolute value — `|·|_2 ^ 2` on `ℚ` takes the
value `4` at `1/2`, whose height is `2` — so the exponent `t ≤ 1` of the classification is what
it uses.
-/

section OnePlace

variable {F : Type*} [Field F] [NumberField F]

/-- **An infinite place is bounded by the height**: `max |x|_w 1 ≤ H(x)`. -/
theorem InfinitePlace.max_apply_one_le_mulHeight₁ (w : InfinitePlace F) (x : F) :
    max (w x) 1 ≤ mulHeight₁ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [mulHeight₁_zero]
  refine max_le ?_ (one_le_mulHeight₁ x)
  have h := prod_apply_le_mulHeight₁ {w} (∅ : Finset (FinitePlace F)) hx
  rw [Finset.prod_singleton, Finset.prod_empty, mul_one] at h
  rcases le_or_gt (w x) 1 with h1 | h1
  · exact le_trans h1 (one_le_mulHeight₁ x)
  · exact le_trans (le_self_pow₀ h1.le InfinitePlace.mult_ne_zero) h

/-- **A finite place is bounded by the height**: `max |x|_w 1 ≤ H(x)`. -/
theorem FinitePlace.max_apply_one_le_mulHeight₁ (w : FinitePlace F) (x : F) :
    max (w x) 1 ≤ mulHeight₁ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [mulHeight₁_zero]
  refine max_le ?_ (one_le_mulHeight₁ x)
  have h := prod_apply_le_mulHeight₁ (∅ : Finset (InfinitePlace F)) {w} hx
  rwa [Finset.prod_singleton, Finset.prod_empty, one_mul] at h

variable [Algebra K F]

/-- **An absolute value over an infinite place is bounded by the height**, `max |x|_w 1 ≤ H(x)`:
by Layer 0.1 it is an infinite place of `F`. -/
theorem max_apply_one_le_mulHeight₁_of_liesOver_infinitePlace (v : InfinitePlace K)
    (w : AbsoluteValue F ℝ) [w.LiesOver v.1] (x : F) : max (w x) 1 ≤ mulHeight₁ x := by
  obtain ⟨w', rfl⟩ := exists_infinitePlace_eq_of_liesOver v w
  exact w'.max_apply_one_le_mulHeight₁ x

/-- **An absolute value over a finite place is bounded by the height**, `max |x|_w 1 ≤ H(x)`: by
Layer 0.1 it is a power of exponent at most `1` of a finite place of `F`. -/
theorem max_apply_one_le_mulHeight₁_of_liesOver_finitePlace (v : FinitePlace K)
    (w : AbsoluteValue F ℝ) [w.LiesOver v.1] (x : F) : max (w x) 1 ≤ mulHeight₁ x := by
  obtain ⟨P, t, ht0, ht1, hw⟩ := exists_finitePlace_rpow_eq_of_liesOver v w
  refine le_trans ?_ ((FinitePlace.mk P).max_apply_one_le_mulHeight₁ x)
  rw [hw]
  rcases le_or_gt (FinitePlace.mk P x) 1 with h1 | h1
  · rw [max_eq_right (Real.rpow_le_one (apply_nonneg _ _) h1 ht0.le)]
    exact le_max_right _ _
  · refine max_le_max_right 1 ?_
    calc FinitePlace.mk P x ^ t ≤ FinitePlace.mk P x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1.le ht1
      _ = FinitePlace.mk P x := Real.rpow_one _

end OnePlace

/-! ### Acceptance criteria -/

/-- **Conformance: at the empty set of places the fundamental inequality is
`Height.one_le_mulHeight₁`.** Both products are empty, so the statement reads `1 ≤ mulHeight₁ x`,
and the bound is therefore not vacuous at the bottom end. -/
example {x : K} (hx : x ≠ 0) : (1 : ℝ) ≤ mulHeight₁ x := by
  simpa using prod_apply_le_mulHeight₁ (K := K) ∅ ∅ hx

/-- **Conformance: the truncated identity is the product formula.** Multiplied out against the
height it says exactly that all the local factors of `x` multiply to `1`. -/
example {x : K} (hx : x ≠ 0) :
    ((∏ v : InfinitePlace K, min 1 (v x) ^ v.mult) * ∏ᶠ v : FinitePlace K, min 1 (v x))
      * mulHeight₁ x = 1 := by
  rw [prod_min_one_apply_eq_inv_mulHeight₁ hx, inv_mul_cancel₀ (mulHeight₁_ne_zero x)]

/-- **Rejection test: `x ≠ 0` is needed for the lower bound.** At `x = 0` the height is `1`, so
the left-hand side is `1`, while every local factor vanishes and the product is `0`. The upper
bound survives at `x = 0`; the lower one does not. -/
example : ¬ ((mulHeight₁ (0 : K))⁻¹ ≤ (∏ v : InfinitePlace K, v (0 : K) ^ v.mult)
    * ∏ v ∈ (∅ : Finset (FinitePlace K)), v (0 : K)) := by
  obtain ⟨v₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  rw [Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [zero_pow v₀.mult_ne_zero])]
  simp

end NumberField

end
end Upstream71

-- Upstream file ArithmeticHeights/UnitHeight.lean
section Upstream72
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






/-!
# The height of a unit, and Dirichlet's logarithmic embedding

A unit of the ring of integers of a number field `K` has absolute value `1` at every finite
place, so its height is carried entirely by the infinite ones:

```text
logHeight₁ u = ∑ w | ∞, mult w * log⁺ (w u),   2 * logHeight₁ u = ∑ w | ∞, |mult w * log (w u)|,
```

the second because the same vector of weighted logarithms sums to `0` by the product formula.
That vector is exactly Mathlib's `NumberField.Units.logEmbedding`, except that `logEmbedding`
**drops the coordinate at a distinguished place** `w₀`: its codomain is `{w // w ≠ w₀} → ℝ`. This
file writes the height in terms of the coordinates `logEmbedding` keeps, recovering the missing
one as minus their sum, and reads off the two-sided comparison between the height and the
ℓ¹ norm of the embedding. The last section deduces that a set of units of bounded height is
finite, and records that Mathlib's discreteness of the unit lattice is that same statement read
the other way.

## Main results

* `NumberField.FinitePlace.apply_units_eq_one`: a unit has absolute value `1` at every finite
  place, and hence `NumberField.Units.mulHeight₁_eq_prod_infinitePlace` and
  `NumberField.Units.logHeight₁_eq_sum_infinitePlace`, the height of a unit as a product or sum
  over the infinite places alone, the latter also as
  `NumberField.Units.logHeight₁_eq_sum_posPart`.
* `NumberField.Units.two_mul_logHeight₁_eq_sum_abs`: `2 h(u)` is the ℓ¹ norm of the **full**
  vector of weighted logarithms, over all infinite places.
* `NumberField.Units.logHeight₁_eq_sum_posPart_logEmbedding`: the height in the coordinates
  Mathlib's `logEmbedding` keeps — the positive parts of those coordinates, plus the positive
  part of minus their sum, which is the dropped coordinate at `w₀`.
* `NumberField.Units.two_mul_logHeight₁_eq_sum_abs_logEmbedding_add_abs_sum`: the same
  bookkeeping for the ℓ¹ norm, and with it
  `NumberField.Units.sum_abs_logEmbedding_le_two_mul_logHeight₁` and
  `NumberField.Units.logHeight₁_le_sum_abs_logEmbedding`: the height and the ℓ¹ norm of the
  embedding differ by a factor of at most `2`.
* `NumberField.Units.absLogHeight₁_le_sum_abs_logEmbedding_div` and
  `NumberField.Units.sum_abs_logEmbedding_le_two_mul_finrank_mul_absLogHeight₁`: the same
  comparison in the absolute logarithmic height, which is the relative one divided by the degree.
  This is the form Layer 6.3 consumes.
* `NumberField.Units.finite_setOf_logHeight₁_le`: a set of units of bounded height is finite.

## Implementation notes

⚠ **The two identities that suggest themselves are both false**, and the file states exactly how.
Neither `logHeight₁ u = ∑ (logEmbedding u w)⁺` nor `2 logHeight₁ u = ∑ |logEmbedding u w|` holds:
both sums run over `{w ≠ w₀}` while the height runs over every infinite place, and the term the
embedding drops is not zero. `NumberField.Units.logHeight₁_eq_sum_posPart_logEmbedding_iff` and
`NumberField.Units.two_mul_logHeight₁_eq_sum_abs_logEmbedding_iff` say precisely when each does
hold — when `w₀ u ≤ 1`, respectively `w₀ u = 1` — so a unit whose only large conjugate sits at
the distinguished place refutes both. What survives unconditionally is the two-sided comparison,
and the factor `2` in it is not slack that a sharper argument removes.

⚠ **The ℓ¹ norm here is written as a sum, not as `‖·‖`.** `logSpace K` is a `Pi` type, whose
`norm` in Mathlib is the supremum norm; `NumberField.Units.norm_logEmbedding_le_two_mul_logHeight₁`
and `NumberField.Units.logHeight₁_le_rank_mul_norm_logEmbedding` are the supremum-norm forms, and
the second pays `Units.rank K` for the conversion. The supremum form is what meets Mathlib's
`unitLattice_inter_ball_finite`, whose ball is a ball for that norm.

⚠ **Sums over `{w : InfinitePlace K // w ≠ w₀}` need a `Fintype` instance that only `Classical`
supplies**, since `InfinitePlace K` has no `DecidableEq`; the statements below carry
`open scoped Classical in` for the same reason Mathlib's `sum_logEmbedding_component` does.

⚠ **Finiteness of the units of bounded height is Northcott's theorem restricted along an
injection**, and that is the whole of the proof here. The example at the end of the file runs the
implication in the other direction: it proves Mathlib's `unitLattice_inter_ball_finite`, the
discreteness of the unit lattice that Dirichlet's theorem rests on, from Northcott's theorem and
the comparison above. The two are one fact, which is why this file proves the easy direction and
does not restate Mathlib's.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
§1.5; the comparison between the height of a unit and its logarithmic embedding is their
Proposition 1.5.12, and the finiteness of units of bounded height is the case of Northcott's
theorem (Theorem 1.6.8) that Dirichlet's unit theorem consumes.

This is Layer 6.1 of the `ArithmeticHeights` roadmap.
-/

section

open Height Module NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem Real

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-!
### A unit is a unit at every finite place
-/

/-- **A unit of `𝓞 K` has absolute value `1` at every finite place.** Both `u` and `u⁻¹` are
algebraic integers, so both absolute values are at most `1` by
`NumberField.FinitePlace.apply_le_one`, and their product is `1`. -/
theorem FinitePlace.apply_units_eq_one (v : FinitePlace K) (u : (𝓞 K)ˣ) :
    v ((u : 𝓞 K) : K) = 1 := by
  have hmul : v ((u : 𝓞 K) : K) * v (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
    rw [← map_mul]; norm_num
  have hu := FinitePlace.apply_le_one v (u : 𝓞 K)
  have hu' := FinitePlace.apply_le_one v ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
  nlinarith [v.pos_iff.mpr (Units.coe_ne_zero u), v.pos_iff.mpr (Units.coe_ne_zero u⁻¹)]

namespace Units

/-- The multiplicative height of a unit is a product over the infinite places alone. -/
theorem mulHeight₁_eq_prod_infinitePlace (u : (𝓞 K)ˣ) :
    mulHeight₁ ((u : 𝓞 K) : K)
      = ∏ w : InfinitePlace K, max (w ((u : 𝓞 K) : K)) 1 ^ w.mult := by
  rw [NumberField.mulHeight₁_eq]
  simp [FinitePlace.apply_units_eq_one]

/-- The logarithmic height of a unit is a sum over the infinite places alone. -/
theorem logHeight₁_eq_sum_infinitePlace (u : (𝓞 K)ˣ) :
    logHeight₁ ((u : 𝓞 K) : K)
      = ∑ w : InfinitePlace K, w.mult * log⁺ (w ((u : 𝓞 K) : K)) := by
  rw [NumberField.logHeight₁_eq]
  simp [FinitePlace.apply_units_eq_one]

/-- **The height of a unit is the sum of the positive parts of its weighted logarithms**, over
all infinite places. This is `logHeight₁_eq_sum_infinitePlace` with the weight moved inside the
positive part, which it may be because the weight is nonnegative. -/
theorem logHeight₁_eq_sum_posPart (u : (𝓞 K)ˣ) :
    logHeight₁ ((u : 𝓞 K) : K)
      = ∑ w : InfinitePlace K, ((w.mult : ℝ) * log (w ((u : 𝓞 K) : K)))⁺ := by
  refine (logHeight₁_eq_sum_infinitePlace u).trans (Finset.sum_congr rfl fun w _ ↦ ?_)
  rw [posLog_apply, posPart_def, mul_max_of_nonneg _ _ (Nat.cast_nonneg w.mult), mul_zero,
    max_comm]

/-- `2 * max 0 a = |a| + a`, weighted by a nonnegative scalar. -/
private theorem two_mul_mul_max_eq (c a : ℝ) (hc : 0 ≤ c) :
    2 * (c * max 0 a) = |c * a| + c * a := by
  rw [mul_max_of_nonneg _ _ hc, mul_zero, abs_mul, abs_of_nonneg hc]
  rcases le_or_gt 0 a with h | h
  · rw [abs_of_nonneg h, max_eq_right (mul_nonneg hc h)]; ring
  · rw [abs_of_neg h, max_eq_left (by nlinarith)]; ring

/-- **Twice the height of a unit is the ℓ¹ norm of its vector of weighted logarithms**, taken
over *all* infinite places. The positive parts alone give the height; the product formula, in the
form `NumberField.Units.sum_mult_mul_log`, says the vector sums to `0`, so the negative parts
repeat them. -/
theorem two_mul_logHeight₁_eq_sum_abs (u : (𝓞 K)ˣ) :
    2 * logHeight₁ ((u : 𝓞 K) : K)
      = ∑ w : InfinitePlace K, |(w.mult : ℝ) * log (w ((u : 𝓞 K) : K))| := by
  have key : ∀ w : InfinitePlace K,
      2 * ((w.mult : ℝ) * log⁺ (w ((u : 𝓞 K) : K)))
        = |(w.mult : ℝ) * log (w ((u : 𝓞 K) : K))| + (w.mult : ℝ) * log (w ((u : 𝓞 K) : K)) :=
    fun w ↦ by rw [posLog_apply]; exact two_mul_mul_max_eq _ _ (Nat.cast_nonneg _)
  rw [logHeight₁_eq_sum_infinitePlace, Finset.mul_sum, Finset.sum_congr rfl fun w _ ↦ key w,
    Finset.sum_add_distrib, sum_mult_mul_log u, add_zero]

/-!
### The height in the coordinates of `logEmbedding`

`logEmbedding` omits the coordinate at the distinguished place `w₀`; by the product formula that
coordinate is minus the sum of the others, which is how it re-enters every statement below.
-/

open scoped Classical in
/-- The coordinate `logEmbedding` drops, recovered from the ones it keeps. This is Mathlib's
`sum_logEmbedding_component` with the sign moved. -/
private theorem mult_w₀_mul_log_eq (u : (𝓞 K)ˣ) :
    ((w₀ : InfinitePlace K).mult : ℝ) * log (w₀ ((u : 𝓞 K) : K))
      = -∑ w : {w : InfinitePlace K // w ≠ w₀}, logEmbedding K (Additive.ofMul u) w := by
  rw [sum_logEmbedding_component u]; ring

open scoped Classical in
/-- **The height of a unit through Dirichlet's logarithmic embedding.** The sum of the positive
parts of the coordinates `logEmbedding` keeps, plus the positive part of the coordinate it drops,
which is minus their sum. ⚠ The second summand is not zero in general; see
`NumberField.Units.logHeight₁_eq_sum_posPart_logEmbedding_iff`. -/
theorem logHeight₁_eq_sum_posPart_logEmbedding (u : (𝓞 K)ˣ) :
    logHeight₁ ((u : 𝓞 K) : K)
      = (∑ w : {w : InfinitePlace K // w ≠ w₀}, (logEmbedding K (Additive.ofMul u) w)⁺)
        + (-∑ w : {w : InfinitePlace K // w ≠ w₀}, logEmbedding K (Additive.ofMul u) w)⁺ := by
  rw [logHeight₁_eq_sum_posPart, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K),
    mult_w₀_mul_log_eq u, add_comm]
  rfl

open scoped Classical in
/-- **Twice the height of a unit, through Dirichlet's logarithmic embedding.** The ℓ¹ norm of the
coordinates `logEmbedding` keeps, plus the absolute value of their sum — which is the size of the
coordinate it drops. ⚠ The second summand is not zero in general; see
`NumberField.Units.two_mul_logHeight₁_eq_sum_abs_logEmbedding_iff`. -/
theorem two_mul_logHeight₁_eq_sum_abs_logEmbedding_add_abs_sum (u : (𝓞 K)ˣ) :
    2 * logHeight₁ ((u : 𝓞 K) : K)
      = (∑ w : {w : InfinitePlace K // w ≠ w₀}, |logEmbedding K (Additive.ofMul u) w|)
        + |∑ w : {w : InfinitePlace K // w ≠ w₀}, logEmbedding K (Additive.ofMul u) w| := by
  rw [two_mul_logHeight₁_eq_sum_abs,
    Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K), mult_w₀_mul_log_eq u, abs_neg,
    add_comm]
  rfl

open scoped Classical in
/-- Half of the two-sided comparison: the ℓ¹ norm of the logarithmic embedding is at most twice
the height. -/
theorem sum_abs_logEmbedding_le_two_mul_logHeight₁ (u : (𝓞 K)ˣ) :
    (∑ w : {w : InfinitePlace K // w ≠ w₀}, |logEmbedding K (Additive.ofMul u) w|)
      ≤ 2 * logHeight₁ ((u : 𝓞 K) : K) := by
  rw [two_mul_logHeight₁_eq_sum_abs_logEmbedding_add_abs_sum]
  linarith [abs_nonneg
    (∑ w : {w : InfinitePlace K // w ≠ w₀}, logEmbedding K (Additive.ofMul u) w)]

open scoped Classical in
/-- The other half: the height is at most the ℓ¹ norm of the logarithmic embedding. The dropped
coordinate is bounded by the triangle inequality against the ones that are kept. -/
theorem logHeight₁_le_sum_abs_logEmbedding (u : (𝓞 K)ˣ) :
    logHeight₁ ((u : 𝓞 K) : K)
      ≤ ∑ w : {w : InfinitePlace K // w ≠ w₀}, |logEmbedding K (Additive.ofMul u) w| := by
  have htri := Finset.abs_sum_le_sum_abs
    (fun w : {w : InfinitePlace K // w ≠ w₀} ↦ logEmbedding K (Additive.ofMul u) w) Finset.univ
  have h := two_mul_logHeight₁_eq_sum_abs_logEmbedding_add_abs_sum u
  linarith

/-!
### The two identities that fail, and exactly when they hold
-/

open scoped Classical in
/-- ⚠ **`logHeight₁ u` is the sum of the positive parts of `logEmbedding u` only when the
distinguished place is not the large one.** -/
theorem logHeight₁_eq_sum_posPart_logEmbedding_iff (u : (𝓞 K)ˣ) :
    logHeight₁ ((u : 𝓞 K) : K)
        = ∑ w : {w : InfinitePlace K // w ≠ w₀}, (logEmbedding K (Additive.ofMul u) w)⁺
      ↔ w₀ ((u : 𝓞 K) : K) ≤ 1 := by
  have hm : (0 : ℝ) < ((w₀ : InfinitePlace K).mult : ℝ) := by
    exact_mod_cast (w₀ : InfinitePlace K).mult_pos
  have hlog : log (w₀ ((u : 𝓞 K) : K)) ≤ 0 ↔ w₀ ((u : 𝓞 K) : K) ≤ 1 := by
    rw [← Real.log_one]
    exact Real.log_le_log_iff (pos_at_place u w₀) one_pos
  rw [logHeight₁_eq_sum_posPart_logEmbedding u, add_eq_left, posPart_eq_zero,
    ← mult_w₀_mul_log_eq u, ← hlog]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

open scoped Classical in
/-- ⚠ **`2 * logHeight₁ u` is the ℓ¹ norm of `logEmbedding u` only when the distinguished place
is trivial on `u`.** -/
theorem two_mul_logHeight₁_eq_sum_abs_logEmbedding_iff (u : (𝓞 K)ˣ) :
    2 * logHeight₁ ((u : 𝓞 K) : K)
        = ∑ w : {w : InfinitePlace K // w ≠ w₀}, |logEmbedding K (Additive.ofMul u) w|
      ↔ w₀ ((u : 𝓞 K) : K) = 1 := by
  rw [two_mul_logHeight₁_eq_sum_abs_logEmbedding_add_abs_sum u, add_eq_left, abs_eq_zero,
    ← neg_eq_zero, ← mult_w₀_mul_log_eq u, mult_log_place_eq_zero]

/-!
### The supremum norm, and finiteness
-/

open scoped Classical in
/-- The supremum norm of `logEmbedding u` — the norm of `logSpace K` as a `Pi` type, and the one
whose balls Mathlib's `unitLattice_inter_ball_finite` uses — is at most twice the height. -/
theorem norm_logEmbedding_le_two_mul_logHeight₁ (u : (𝓞 K)ˣ) :
    ‖logEmbedding K (Additive.ofMul u)‖ ≤ 2 * logHeight₁ ((u : 𝓞 K) : K) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w ↦ ?_
  refine le_trans ?_ (sum_abs_logEmbedding_le_two_mul_logHeight₁ u)
  exact Finset.single_le_sum (f := fun w : {w : InfinitePlace K // w ≠ w₀} ↦
    |logEmbedding K (Additive.ofMul u) w|) (fun i _ ↦ abs_nonneg _) (Finset.mem_univ w)

open scoped Classical in
private theorem card_ne_w₀ : Fintype.card {w : InfinitePlace K // w ≠ w₀} = rank K := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, rank]

open scoped Classical in
/-- Conversely the height is at most `Units.rank K` times the supremum norm of the logarithmic
embedding: the conversion from the supremum norm back to the ℓ¹ norm costs the number of
coordinates, which is the unit rank. -/
theorem logHeight₁_le_rank_mul_norm_logEmbedding (u : (𝓞 K)ˣ) :
    logHeight₁ ((u : 𝓞 K) : K) ≤ rank K * ‖logEmbedding K (Additive.ofMul u)‖ := by
  refine (logHeight₁_le_sum_abs_logEmbedding u).trans ?_
  have h := Finset.sum_le_card_nsmul (Finset.univ : Finset {w : InfinitePlace K // w ≠ w₀})
    (fun w ↦ |logEmbedding K (Additive.ofMul u) w|) ‖logEmbedding K (Additive.ofMul u)‖
    fun w _ ↦ by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (logEmbedding K (Additive.ofMul u)) w
  rwa [Finset.card_univ, card_ne_w₀, nsmul_eq_mul] at h

/-- **A set of units of bounded height is finite.** This is Northcott's theorem for `K`
restricted along the injection of `(𝓞 K)ˣ` into `K`; the example at the end of this file runs the
same comparison the other way, and gets Mathlib's `unitLattice_inter_ball_finite` out of it. -/
theorem finite_setOf_logHeight₁_le (B : ℝ) :
    {u : (𝓞 K)ˣ | logHeight₁ ((u : 𝓞 K) : K) ≤ B}.Finite := by
  refine Set.Finite.of_finite_image (f := fun u : (𝓞 K)ˣ ↦ ((u : 𝓞 K) : K)) ?_ ?_
  · exact (NumberField.finite_setOfPred_logHeight₁_le K B).subset
      (by rintro _ ⟨u, hu, rfl⟩; exact hu)
  · exact Set.injOn_of_injective (Units.coe_injective K)

/-!
### The absolute height

The absolute logarithmic height is the relative one divided by the degree, so the comparison
above transfers verbatim. This is the form Layer 6.3 consumes: a fundamental system of units
whose logarithmic embeddings are short has small absolute height.
-/

open scoped Classical in
/-- The absolute logarithmic height of a unit, against the ℓ¹ norm of its logarithmic
embedding. -/
theorem absLogHeight₁_le_sum_abs_logEmbedding_div (u : (𝓞 K)ˣ) :
    absLogHeight₁ ((u : 𝓞 K) : K)
      ≤ (∑ w : {w : InfinitePlace K // w ≠ w₀}, |logEmbedding K (Additive.ofMul u) w|)
          / finrank ℚ K := by
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K))
  rw [absLogHeight₁_eq]
  gcongr
  exact logHeight₁_le_sum_abs_logEmbedding u

open scoped Classical in
/-- The converse comparison in the absolute height. -/
theorem sum_abs_logEmbedding_le_two_mul_finrank_mul_absLogHeight₁ (u : (𝓞 K)ˣ) :
    (∑ w : {w : InfinitePlace K // w ≠ w₀}, |logEmbedding K (Additive.ofMul u) w|)
      ≤ 2 * finrank ℚ K * absLogHeight₁ ((u : 𝓞 K) : K) := by
  have hd : (finrank ℚ K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hcancel : 2 * (finrank ℚ K : ℝ) * (logHeight₁ ((u : 𝓞 K) : K) / finrank ℚ K)
      = 2 * logHeight₁ ((u : 𝓞 K) : K) := by field_simp
  rw [absLogHeight₁_eq, hcancel]
  exact sum_abs_logEmbedding_le_two_mul_logHeight₁ u

/-!
### Acceptance criteria
-/

section Examples

open scoped Classical in
/-- **Mathlib's `unitLattice_inter_ball_finite` is Northcott's theorem.** The discreteness of the
unit lattice, on which Dirichlet's unit theorem rests, follows from the finiteness of the units
of bounded height and the comparison `logHeight₁_le_rank_mul_norm_logEmbedding`. Mathlib proves
it directly, from `Embeddings.finite_of_norm_le`; this is the same fact read through the
height. -/
example (r : ℝ) : ((unitLattice K : Set (logSpace K)) ∩ Metric.closedBall 0 r).Finite := by
  refine ((finite_setOf_logHeight₁_le (K := K) (rank K * r)).image
    (fun u ↦ logEmbedding K (Additive.ofMul u))).subset ?_
  rintro x ⟨hx, hball⟩
  obtain ⟨y, -, rfl⟩ := hx
  refine ⟨y.toMul, ?_, rfl⟩
  have hle := logHeight₁_le_rank_mul_norm_logEmbedding (K := K) y.toMul
  have hnorm : ‖logEmbedding K (Additive.ofMul y.toMul)‖ ≤ r := by
    simpa using mem_closedBall_zero_iff.mp hball
  have hrank : (0 : ℝ) ≤ rank K := Nat.cast_nonneg _
  simp only [Set.mem_ofPred_eq]
  nlinarith

end Examples

end Units

end NumberField

end
end Upstream72

-- Upstream file ArithmeticHeights/SUnit.lean
section Upstream73
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# `S`-integers, `S`-units, and where their height lives

Let `K` be a number field and `S` a set of finite places, carried as Mathlib carries it, as a set
of height-one primes of `𝓞 K`. Mathlib defines the `S`-integers `S.integer K` and the `S`-units
`S.unit K` by the adic valuations away from `S`, and this file adds nothing to those definitions:
it translates them into the language of `NumberField.FinitePlace` and then reads off where the
height of such an element lives. For `x` an `S`-integer,

```text
mulHeight₁ x = (∏_{w | ∞} max (w x) 1 ^ mult w) * ∏ᶠ v ∈ S, max (|x|_v) 1,
```

so that only the infinite places and the places of `S` contribute — and conversely, an element
whose height is carried by those places alone is an `S`-integer. An `S`-unit is an `S`-integer, so
the display holds for it too; `S = ∅` recovers the ring of integers, its units, and the height of
a unit as a product over the infinite places alone.

## Main results

* `NumberField.FinitePlace.mk_apply_le_one_iff` and
  `NumberField.FinitePlace.mk_apply_eq_one_iff`: the dictionary between the absolute value at a
  finite place and the adic valuation of the corresponding prime — `|x|_v ≤ 1` iff `v x ≤ 1`, and
  `|x|_v = 1` iff `v x = 1`. Everything else in the file is a consequence.
* `Set.mem_integer_iff_finitePlace` and `Set.mem_unit_iff_finitePlace`: membership of the
  `S`-integers and of the `S`-units read at the finite places. The second contains the converse
  the milestone asks for: an element of `Kˣ` whose absolute values at the finite places outside
  `S` are all `1` is an `S`-unit.
* `NumberField.mulHeight₁_eq_of_mem_integer` and `NumberField.logHeight₁_eq_of_mem_integer`: the
  display above and its logarithmic form, with `NumberField.mulHeight₁_eq_of_mem_unit` and
  `NumberField.logHeight₁_eq_of_mem_unit` for `S`-units and
  `NumberField.mulHeight₁_eq_prod_of_mem_integer` for `S` given as a `Finset`.
* `NumberField.mulHeight₁_eq_iff_mem_integer`: the converse, so that the display *characterizes*
  the `S`-integers among the nonzero elements of `K`.
* `Set.mem_integer_empty_iff` and `Set.mem_unit_empty_iff`: the `∅`-integers are the algebraic
  integers and the `∅`-units are the units of `𝓞 K`; with
  `NumberField.Units.valuation_eq_one`, a unit of `𝓞 K` is an `S`-unit for every `S`.
* `NumberField.FinitePlace.finprod_apply_ratCast`: the finite part of the height of a rational,
  `∏ᶠ w, w q = (|q| ^ [K : ℚ])⁻¹`, the acceptance test the roadmap names for this layer.

## Implementation notes

⚠ **The height identity needs only the `S`-integer hypothesis, not the `S`-unit one.** The
milestone states it for `x ∈ S.unit K`, and it is true there, but the proof uses only that the
local factor `max (|x|_v) 1` is trivial away from `S`, and that is `|x|_v ≤ 1`, the defining
condition of an `S`-integer. What the `S`-unit condition buys is that the same holds for `x⁻¹`,
which is what makes the collection a *group* and is what Layer 6.5 needs; it buys nothing here.
The `S`-unit forms are stated as corollaries so that the milestone's statement is present under a
name of its own.

⚠ **The converse holds in the stronger, height-theoretic form.** The milestone asks only for the
converse on membership — all finite absolute values outside `S` equal to `1` implies `S`-unit —
which is the backwards direction of `Set.mem_unit_iff_finitePlace` and costs nothing once the
dictionary is in place. `NumberField.mulHeight₁_eq_iff_mem_integer` says more: for `x ≠ 0` the
height identity *itself* forces `x` to be an `S`-integer, because every local factor is at least
`1`, so a single place outside `S` with `|x|_v > 1` makes the full finite product strictly larger
than the part over `S`. That is the sense in which `S` cannot be shrunk.

⚠ **The dictionary is a statement about `WithZeroMulInt.toNNReal`, and it is an equivalence only
because the norm of a prime exceeds `1`.** `NumberField.HeightOneSpectrum.adicAbv` is the
composite of the valuation with `WithZeroMulInt.toNNReal (absNorm v.asIdeal)`, which is strictly
monotone exactly when that base is `> 1`; Mathlib records the base's size as
`IsDedekindDomain.HeightOneSpectrum.one_lt_absNorm`, and without it the absolute value would
collapse and the dictionary would read only in one direction. Mathlib's own
`NumberField.FinitePlace.norm_eq_one_iff_notMem` is the same statement restricted to algebraic
integers, where the valuation condition becomes membership in the prime.

⚠ **`S = ∅` is a theorem here, not a definitional unfolding.** Mathlib's `integer_empty` says
`(∅ : Set _).integer K = ⊥` as subalgebras, and `Set.unitEquivUnitsInteger` identifies `S`-units
with the units of the `S`-integers, but composing them to reach `(𝓞 K)ˣ` goes through
`Algebra.botEquivOfInjective`. `Set.mem_unit_empty_iff` instead argues directly: `x` and `x⁻¹`
both have all valuations `≤ 1`, so both are algebraic integers by
`IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one`, and they are inverse to
each other there. With it, `NumberField.Units.mulHeight₁_eq_prod_infinitePlace` of Layer 6.1 is
the `S = ∅` case of this layer's display.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
§1.5.10, where the `S`-integers and `S`-units are introduced and the height of an `S`-unit is
described by the places of `S` together with the infinite ones.

The naming of the `S`-adic objects follows mathlib4#40791.

This is Layer 6.4 of the `ArithmeticHeights` roadmap.
-/

section

open Function Height IsDedekindDomain Module Real

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-!
### The dictionary between finite places and adic valuations
-/

namespace FinitePlace

/-- **An element is `v`-integral iff its absolute value at the corresponding finite place is at
most `1`.** -/
theorem mk_apply_le_one_iff (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    mk v x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  rw [mk_apply, norm_embedding, HeightOneSpectrum.adicAbv_def,
    show (1 : ℝ) = ((1 : NNReal) : ℝ) from rfl, NNReal.coe_le_coe]
  exact WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal v)

/-- **An element is a `v`-unit iff its absolute value at the corresponding finite place is `1`.**
This is the dictionary the whole file runs on; Mathlib's
`NumberField.FinitePlace.norm_eq_one_iff_notMem` is its restriction to algebraic integers. -/
theorem mk_apply_eq_one_iff (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    mk v x = 1 ↔ v.valuation K x = 1 := by
  rw [mk_apply, norm_embedding, HeightOneSpectrum.adicAbv_def,
    show (1 : ℝ) = ((1 : NNReal) : ℝ) from rfl, NNReal.coe_inj]
  exact WithZeroMulInt.toNNReal_eq_one_iff _ (HeightOneSpectrum.absNorm_ne_zero v)
    (HeightOneSpectrum.one_lt_absNorm_nnreal v).ne'

/-- `mk_apply_le_one_iff` for a finite place presented as such. -/
theorem apply_le_one_iff (w : FinitePlace K) (x : K) :
    w x ≤ 1 ↔ w.maximalIdeal.valuation K x ≤ 1 := by
  rw [← mk_apply_le_one_iff w.maximalIdeal x, mk_maximalIdeal]

/-- `mk_apply_eq_one_iff` for a finite place presented as such. -/
theorem apply_eq_one_iff (w : FinitePlace K) (x : K) :
    w x = 1 ↔ w.maximalIdeal.valuation K x = 1 := by
  rw [← mk_apply_eq_one_iff w.maximalIdeal x, mk_maximalIdeal]

end FinitePlace

/-!
### Membership in the `S`-integers and the `S`-units
-/

/-- **An `S`-integer is an element whose absolute values at the finite places outside `S` are at
most `1`.** -/
theorem _root_.Set.mem_integer_iff_finitePlace (S : Set (HeightOneSpectrum (𝓞 K))) (x : K) :
    x ∈ S.integer K ↔ ∀ v ∉ S, FinitePlace.mk v x ≤ 1 :=
  forall₂_congr fun v _ ↦ (FinitePlace.mk_apply_le_one_iff v x).symm

/-- **An `S`-unit is an element of `Kˣ` whose absolute values at the finite places outside `S` are
all `1`.** The backwards direction is the converse the milestone asks for. -/
theorem _root_.Set.mem_unit_iff_finitePlace (S : Set (HeightOneSpectrum (𝓞 K))) (x : Kˣ) :
    x ∈ S.unit K ↔ ∀ v ∉ S, FinitePlace.mk v (x : K) = 1 :=
  forall₂_congr fun v _ ↦ (FinitePlace.mk_apply_eq_one_iff v (x : K)).symm

/-- `Set.mem_unit_iff_finitePlace` for a nonzero element of `K` rather than an element of `Kˣ`. -/
theorem _root_.Set.mk0_mem_unit_iff_finitePlace (S : Set (HeightOneSpectrum (𝓞 K))) {x : K}
    (hx : x ≠ 0) :
    Units.mk0 x hx ∈ S.unit K ↔ ∀ v ∉ S, FinitePlace.mk v x = 1 :=
  S.mem_unit_iff_finitePlace (Units.mk0 x hx)

/-- **An `S`-unit is an `S`-integer.** -/
theorem _root_.Set.mem_integer_of_mem_unit {S : Set (HeightOneSpectrum (𝓞 K))} {x : Kˣ}
    (hx : x ∈ S.unit K) : (x : K) ∈ S.integer K :=
  fun v hv ↦ (hx v hv).le

/-!
### The height of an `S`-integer
-/

section Height

variable (S : Set (HeightOneSpectrum (𝓞 K)))

/-- The local factor of an `S`-integer is trivial at every finite place outside `S`. -/
private theorem max_mk_apply_one_eq_one {x : K} (hx : x ∈ S.integer K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) : max (FinitePlace.mk v x) 1 = 1 :=
  max_eq_right ((FinitePlace.mk_apply_le_one_iff v x).mpr (hx v hv))

/-- **The height of an `S`-integer is carried by the infinite places and the places of `S`.**
The `S`-unit case of this is Bombieri–Gubler 1.5.10; the hypothesis the proof uses is only that
`x` is an `S`-integer. -/
theorem mulHeight₁_eq_of_mem_integer {x : K} (hx : x ∈ S.integer K) :
    mulHeight₁ x
      = (∏ w : InfinitePlace K, max (w x) 1 ^ w.mult)
        * ∏ᶠ v ∈ S, max (FinitePlace.mk v x) 1 := by
  rw [NumberField.mulHeight₁_eq]
  congr 1
  rw [← finprod_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm]
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, ← FinitePlace.mk_apply]
  rw [← finprod_mem_univ]
  refine finprod_mem_inter_mulSupport_eq' _ Set.univ S fun v hv ↦ ?_
  simp only [Set.mem_univ, true_iff]
  by_contra hvS
  exact hv (max_mk_apply_one_eq_one S hx hvS)

/-- The logarithmic form of `NumberField.mulHeight₁_eq_of_mem_integer`. -/
theorem logHeight₁_eq_of_mem_integer {x : K} (hx : x ∈ S.integer K) :
    logHeight₁ x
      = (∑ w : InfinitePlace K, w.mult * log⁺ (w x))
        + ∑ᶠ v ∈ S, log⁺ (FinitePlace.mk v x) := by
  rw [NumberField.logHeight₁_eq]
  congr 1
  rw [← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm]
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, ← FinitePlace.mk_apply]
  rw [← finsum_mem_univ]
  refine finsum_mem_inter_support_eq' _ Set.univ S fun v hv ↦ ?_
  simp only [Set.mem_univ, true_iff]
  by_contra hvS
  refine hv ?_
  change log⁺ (FinitePlace.mk v x) = 0
  rw [posLog_eq_log_max_one (apply_nonneg _ _), max_comm,
    max_mk_apply_one_eq_one S hx hvS, log_one]

/-- **The height of an `S`-unit**, the statement of Bombieri–Gubler 1.5.10. -/
theorem mulHeight₁_eq_of_mem_unit {x : Kˣ} (hx : x ∈ S.unit K) :
    mulHeight₁ (x : K)
      = (∏ w : InfinitePlace K, max (w (x : K)) 1 ^ w.mult)
        * ∏ᶠ v ∈ S, max (FinitePlace.mk v (x : K)) 1 :=
  mulHeight₁_eq_of_mem_integer S (Set.mem_integer_of_mem_unit hx)

/-- The logarithmic form of `NumberField.mulHeight₁_eq_of_mem_unit`. -/
theorem logHeight₁_eq_of_mem_unit {x : Kˣ} (hx : x ∈ S.unit K) :
    logHeight₁ (x : K)
      = (∑ w : InfinitePlace K, w.mult * log⁺ (w (x : K)))
        + ∑ᶠ v ∈ S, log⁺ (FinitePlace.mk v (x : K)) :=
  logHeight₁_eq_of_mem_integer S (Set.mem_integer_of_mem_unit hx)

end Height

/-- `NumberField.mulHeight₁_eq_of_mem_integer` with `S` a `Finset`, so that the finite part is an
ordinary product. This is the form Layer 6.5 consumes, `S` there being finite. -/
theorem mulHeight₁_eq_prod_of_mem_integer (S : Finset (HeightOneSpectrum (𝓞 K))) {x : K}
    (hx : x ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) :
    mulHeight₁ x
      = (∏ w : InfinitePlace K, max (w x) 1 ^ w.mult)
        * ∏ v ∈ S, max (FinitePlace.mk v x) 1 := by
  rw [mulHeight₁_eq_of_mem_integer _ hx, finprod_mem_coe_finset]

/-!
### The identity characterizes the `S`-integers
-/

/-- The finite local factors of a nonzero element have finite multiplicative support, read on
height-one primes rather than on finite places. -/
private theorem hasFiniteMulSupport_max_mk_apply_one {x : K} (hx : x ≠ 0) :
    HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 K) ↦ max (FinitePlace.mk v x) 1 := by
  have h := FinitePlace.hasFiniteMulSupport (K := K) hx
  refine Set.Finite.subset (h.preimage
    (FinitePlace.equivHeightOneSpectrum (K := K)).symm.injective.injOn) fun v hv ↦ ?_
  simp only [Set.mem_preimage, mem_mulSupport] at hv ⊢
  intro hone
  exact hv (by rw [show FinitePlace.mk v x = 1 from hone, max_self])

/-- **The display of `NumberField.mulHeight₁_eq_of_mem_integer` characterizes the `S`-integers.**
Every local factor is at least `1`, so a finite place outside `S` at which `x` has absolute value
greater than `1` makes the full finite product strictly larger than its part over `S`. -/
theorem mulHeight₁_eq_iff_mem_integer (S : Set (HeightOneSpectrum (𝓞 K))) {x : K} (hx : x ≠ 0) :
    mulHeight₁ x
        = (∏ w : InfinitePlace K, max (w x) 1 ^ w.mult)
          * ∏ᶠ v ∈ S, max (FinitePlace.mk v x) 1
      ↔ x ∈ S.integer K := by
  refine ⟨fun h v hv ↦ ?_, mulHeight₁_eq_of_mem_integer S⟩
  rw [← FinitePlace.mk_apply_le_one_iff]
  have hone : ∀ w : HeightOneSpectrum (𝓞 K), (1 : ℝ) ≤ max (FinitePlace.mk w x) 1 :=
    fun w ↦ le_max_right _ _
  have hfin := hasFiniteMulSupport_max_mk_apply_one (K := K) hx
  have harch : (∏ w : InfinitePlace K, max (w x) 1 ^ w.mult) ≠ 0 :=
    (Finset.prod_pos fun w _ ↦ pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _).ne'
  -- the full finite product coincides with its part over `S`
  have hall : ∏ᶠ w : HeightOneSpectrum (𝓞 K), max (FinitePlace.mk w x) 1
      = ∏ᶠ w ∈ S, max (FinitePlace.mk w x) 1 := by
    rw [NumberField.mulHeight₁_eq] at h
    replace h := mul_left_cancel₀ harch h
    rw [← finprod_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm] at h
    simpa only [FinitePlace.equivHeightOneSpectrum_symm_apply, ← FinitePlace.mk_apply] using h
  -- so the part outside `S` is trivial
  have hsplit := finprod_mem_inter_mul_sdiff'
    (f := fun w : HeightOneSpectrum (𝓞 K) ↦ max (FinitePlace.mk w x) 1) (s := Set.univ) S
    (by rw [Set.univ_inter]; exact hfin)
  rw [Set.univ_inter, ← Set.compl_eq_univ_sdiff, finprod_mem_univ, hall] at hsplit
  have hSpos : (0 : ℝ) < ∏ᶠ w ∈ S, max (FinitePlace.mk w x) 1 :=
    lt_of_lt_of_le zero_lt_one (one_le_finprod fun w ↦ one_le_finprod fun _ ↦ hone w)
  have hcompl : ∏ᶠ w ∈ Sᶜ, max (FinitePlace.mk w x) 1 = 1 :=
    mul_left_cancel₀ hSpos.ne' (by rw [mul_one]; exact hsplit)
  -- and then so is the single factor at `v`
  have hsing := finprod_mem_inter_mul_sdiff'
    (f := fun w : HeightOneSpectrum (𝓞 K) ↦ max (FinitePlace.mk w x) 1) (s := Sᶜ) {v}
    (hfin.subset Set.inter_subset_right)
  rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hv), finprod_mem_singleton,
    hcompl] at hsing
  have hrest : (1 : ℝ) ≤ ∏ᶠ w ∈ (Sᶜ \ {v} : Set (HeightOneSpectrum (𝓞 K))),
      max (FinitePlace.mk w x) 1 :=
    one_le_finprod fun w ↦ one_le_finprod fun _ ↦ hone w
  have key := mul_le_mul_of_nonneg_left hrest (le_trans zero_le_one (hone v))
  rw [mul_one, hsing] at key
  exact le_of_max_le_left key

/-!
### `S = ∅`
-/

namespace Units

/-- **A unit of `𝓞 K` has adic valuation `1` at every prime**, hence is an `S`-unit for every `S`.
This is `NumberField.FinitePlace.apply_units_eq_one` of Layer 6.1 read through the dictionary. -/
theorem valuation_eq_one (v : HeightOneSpectrum (𝓞 K)) (u : (𝓞 K)ˣ) :
    v.valuation K ((u : 𝓞 K) : K) = 1 :=
  (FinitePlace.mk_apply_eq_one_iff v _).mp (FinitePlace.apply_units_eq_one (FinitePlace.mk v) u)

end Units

/-- **The `∅`-integers are the algebraic integers.** This is Mathlib's
`IsDedekindDomain.integer_empty` on elements. -/
theorem _root_.Set.mem_integer_empty_iff {x : K} :
    x ∈ (∅ : Set (HeightOneSpectrum (𝓞 K))).integer K ↔ ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = x :=
  ⟨fun hx ↦ HeightOneSpectrum.mem_integers_of_valuation_le_one K x
      fun v ↦ hx v (Set.notMem_empty v),
    fun ⟨a, ha⟩ v _ ↦ ha ▸ v.valuation_le_one a⟩

/-- **The `∅`-units are the units of `𝓞 K`.** Mathlib reaches this through `integer_empty` and
`Set.unitEquivUnitsInteger`; the argument here is direct, and is the statement rather than the
equivalence. -/
theorem _root_.Set.mem_unit_empty_iff {x : Kˣ} :
    x ∈ (∅ : Set (HeightOneSpectrum (𝓞 K))).unit K ↔ ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) = (x : K) := by
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K (x : K)
      fun v ↦ (hx v (Set.notMem_empty v)).le
    obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K ((x⁻¹ : Kˣ) : K)
      fun v ↦ ((inv_mem hx) v (Set.notMem_empty v)).le
    have hab : a * b = 1 := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      rw [map_mul, ha, hb, map_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ha⟩
  · rintro ⟨u, hu⟩ v -
    rw [← hu]
    exact Units.valuation_eq_one v u

/-!
### The finite part of the height of a rational
-/

namespace FinitePlace

/-- **The finite part of the height of a rational number**, `∏ᶠ w, w q = (|q| ^ [K : ℚ])⁻¹`: the
acceptance test the roadmap names for this layer. A rational is an `S`-unit exactly when `S`
contains every prime dividing its numerator or denominator, and then this product is the finite
factor of its height. -/
theorem finprod_apply_ratCast {q : ℚ} (hq : q ≠ 0) :
    ∏ᶠ w : FinitePlace K, w (q : K) = (|(q : ℝ)| ^ finrank ℚ K)⁻¹ := by
  have hK : ((q : ℚ) : K) ≠ 0 := by
    simpa using hq
  rw [prod_eq_inv_abs_norm hK, show ((q : ℚ) : K) = algebraMap ℚ K q from rfl,
    Algebra.norm_algebraMap]
  push_cast [abs_pow]
  ring

end FinitePlace

/-!
### Worked examples
-/

section Examples

variable {K : Type*} [Field K] [NumberField K]

/-- **Conformance with Layer 6.1.** The height of a unit of `𝓞 K` is a product over the infinite
places alone — `NumberField.Units.mulHeight₁_eq_prod_infinitePlace` — and that is the `S = ∅` case
of this layer's display, a unit of `𝓞 K` being an `∅`-integer. -/
example (u : (𝓞 K)ˣ) :
    mulHeight₁ ((u : 𝓞 K) : K)
      = ∏ w : InfinitePlace K, max (w ((u : 𝓞 K) : K)) 1 ^ w.mult := by
  rw [mulHeight₁_eq_of_mem_integer (∅ : Set (HeightOneSpectrum (𝓞 K)))
    fun v _ ↦ (Units.valuation_eq_one v u).le, finprod_mem_empty, mul_one]

/-- **Conformance with Mathlib.** A unit of `𝓞 K` is an `∅`-unit, so
`IsDedekindDomain.integer_empty` and `Set.unitEquivUnitsInteger` are matched by
`Set.mem_unit_empty_iff` on elements. -/
example (u : (𝓞 K)ˣ) (hu : ((u : 𝓞 K) : K) ≠ 0) :
    Units.mk0 _ hu ∈ (∅ : Set (HeightOneSpectrum (𝓞 K))).unit K :=
  Set.mem_unit_empty_iff.mpr ⟨u, rfl⟩

/-- **Acceptance test: the finite part of the height of a rational.** The roadmap names
`∏ᶠ w, w q = (|q| ^ [K : ℚ])⁻¹` as the check for this layer. At `q = 2` it says that the finite
places above `2` carry `2 ^ [K : ℚ]` between them — exactly the factor that
`NumberField.mulHeight₁_eq_of_mem_integer` moves inside `S` once `S` contains those places. -/
example : ∏ᶠ w : FinitePlace K, w ((2 : ℚ) : K) = ((2 : ℝ) ^ finrank ℚ K)⁻¹ := by
  rw [FinitePlace.finprod_apply_ratCast (K := K) (by norm_num : (2 : ℚ) ≠ 0)]
  norm_num

/-- **Rejection test: the `S`-integer hypothesis is load-bearing.** At `S = ∅` and `x = 1/2` the
infinite factor is `1`, every infinite place giving `1/2 < 1`, while the height is `2 ^ [K : ℚ]`;
the whole height of `1/2` sits at the finite places above `2`, which is the `S` this element
needs. By `NumberField.mulHeight₁_eq_iff_mem_integer` the failure is equivalent to `1/2` not
being an algebraic integer. -/
example : mulHeight₁ (((1 : ℚ) / 2 : ℚ) : K)
    ≠ ∏ w : InfinitePlace K, max (w (((1 : ℚ) / 2 : ℚ) : K)) 1 ^ w.mult := by
  have hd : 0 < finrank ℚ K := Module.finrank_pos
  have h2 : ((2 : ℚ) : K) ∈ (∅ : Set (HeightOneSpectrum (𝓞 K))).integer K := by
    have he : ((2 : ℚ) : K) = algebraMap (𝓞 K) K (2 : 𝓞 K) := by rw [map_ofNat]; push_cast; ring
    rw [he]
    exact Subalgebra.algebraMap_mem _ _
  have hhalf : ∀ w : InfinitePlace K, max (w (((1 : ℚ) / 2 : ℚ) : K)) 1 = 1 := fun w ↦ by
    rw [InfinitePlace.map_ratCast, ← Rat.norm_cast_real]
    push_cast
    rw [Real.norm_eq_abs]
    norm_num
  have htwo : ∀ w : InfinitePlace K, max (w (((2 : ℚ) : K))) 1 = 2 := fun w ↦ by
    rw [InfinitePlace.map_ratCast, ← Rat.norm_cast_real]
    push_cast
    rw [Real.norm_eq_abs]
    norm_num
  have hrhs : (∏ w : InfinitePlace K, max (w (((1 : ℚ) / 2 : ℚ) : K)) 1 ^ w.mult) = 1 :=
    Finset.prod_eq_one fun w _ ↦ by rw [hhalf w, one_pow]
  have hlhs : mulHeight₁ (((1 : ℚ) / 2 : ℚ) : K) = 2 ^ finrank ℚ K := by
    rw [show (((1 : ℚ) / 2 : ℚ) : K) = (((2 : ℚ) : K))⁻¹ by push_cast; ring, mulHeight₁_inv,
      mulHeight₁_eq_of_mem_integer _ h2, finprod_mem_empty, mul_one]
    calc (∏ w : InfinitePlace K, max (w (((2 : ℚ) : K))) 1 ^ w.mult)
        = ∏ w : InfinitePlace K, (2 : ℝ) ^ w.mult :=
          Finset.prod_congr rfl fun w _ ↦ by rw [htwo w]
      _ = 2 ^ ∑ w : InfinitePlace K, w.mult := Finset.prod_pow_eq_pow_sum _ _ _
      _ = 2 ^ finrank ℚ K := by rw [← totalWeight_eq_sum_mult, totalWeight_eq_finrank]
  rw [hlhs, hrhs]
  exact (one_lt_pow₀ (one_lt_two (α := ℝ)) hd.ne').ne'

end Examples

end NumberField

end
end Upstream73

-- Upstream file ArithmeticHeights/SUnitTheorem.lean
section Upstream74
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






/-!
# The `S`-unit theorem

Let `K` be a number field and `S` a finite set of finite places, carried as Mathlib carries it, as
a set of height-one primes of `𝓞 K`. Dirichlet's `S`-unit theorem says that the group `S.unit K`
of `S`-units is finitely generated of rank `r₁ + r₂ - 1 + |S|`, with the roots of unity of `K` for
its torsion subgroup. This file proves it, in the form and under the name of mathlib4#40791:

```text
finrank ℤ (Additive (S.unit K)) = Units.rank K + Nat.card S.
```

The route is the short exact sequence

```text
1 → (𝓞 K)ˣ → S.unit K → ⊕_{v ∈ S} ℤ
```

whose first map is the inclusion and whose second is `x ↦ (ord_v x)_{v ∈ S}`. The kernel of the
second map is the image of the first — that is Layer 6.4's `S = ∅` statement — and its image has
finite index in `⊕_{v ∈ S} ℤ`, because the class of a prime `v` has finite order in the class
group, so a power of `v` is principal and its generator is an `S`-unit whose valuation is
concentrated at `v`. Rank-nullity over `ℤ` then adds the two ranks.

Beside the rank statement the file carries the usable form, in the shape of Mathlib's
`NumberField.Units.exist_unique_eq_mul_prod`: a fundamental system of `Units.rank K + |S|`
`S`-units such that every `S`-unit is uniquely a root of unity times a product of their integer
powers.

## Main results

* `NumberField.exists_mem_asIdeal_iff_eq`: a nonzero algebraic integer lying in a given prime and
  in no other — the one use the proof makes of the finiteness of the class group, and the input
  Layer 0.3 of the `DiophantineApproximation` roadmap consumes as well.
* `Set.unitValuation`: the map `S.unit K → ⊕_{v ∈ S} ℤ` of the sequence above, with
  `Set.range_unitOfUnitsₗ` identifying its kernel with the units of `𝓞 K`.
* `Set.finrank_range_unitValuationₗ`: its image has rank `|S|`, from the class group.
* `Set.unit_moduleFinite` and `Set.unit_fg`: the `S`-units are finitely generated. This is one of
  the two open TODOs of Mathlib's `Mathlib/RingTheory/DedekindDomain/SInteger.lean`.
* `Set.unit_finrank_numberField`: **the `S`-unit theorem**, `finrank ℤ (Additive (S.unit K))
  = Units.rank K + Nat.card S`, the other of those two TODOs.
* `Set.exists_unit_fundSystem` and `Set.exists_unit_fundSystem'`: a fundamental system of
  `S`-units, with the decomposition of an arbitrary `S`-unit unique in the exponents alone and
  then in the pair (root of unity, exponents).

## Implementation notes

⚠ **The class group enters only through "some power of a prime ideal is principal", and the class
number is never named.** What the proof needs of `v` is a single `S`-unit whose valuation is
nonzero at `v` and zero at every other prime, and the class of `v` having finite order in
`ClassGroup (𝓞 K)` — which is all the finiteness of the class group is used for — produces one:
a generator of `v ^ orderOf [v]`. The *size* of that valuation is never computed, so
`FractionalIdeal.count` and the factorization API of
`Mathlib/RingTheory/DedekindDomain/Factorization.lean` do not appear, and neither does the class
number.

⚠ **The sequence is not exhibited as short exact, and its cokernel is not embedded in the class
group.** The usual proof identifies `⊕_{v ∈ S} ℤ / image` with a subgroup of the class group and
reads off that the index is finite. Rank-nullity over `ℤ` needs much less: it needs the quotient
to have rank zero, that is, to be a torsion module, and that follows from a nonzero multiple of
each basis vector lying in the image. The index is never computed, and the sequence is never
shown to split.

⚠ **The kernel of the valuation map is Layer 6.4's `S = ∅` statement.** An `S`-unit with trivial
valuation at every place of `S` has trivial valuation at every place, and `Set.mem_unit_empty_iff`
then says it is a unit of `𝓞 K`. So the left-hand end of the sequence costs nothing here, and
`NumberField.Units.finrank_eq` — Mathlib's Dirichlet theorem — supplies its rank.

⚠ **`S` must be finite, and the failure for infinite `S` is not a technicality.** For infinite
`S` the `S`-unit group has infinite rank, so `finrank` reads `0`, while `Nat.card S` also reads
`0` and the right-hand side is `Units.rank K`: the statement is false as soon as `K` has positive
unit rank. `hS` is therefore used twice, once to give `↥S` a `Fintype` for `⊕_{v ∈ S} ℤ` and once
to make `Nat.card S` the rank of that module.

⚠ **The fundamental system is built from the torsion *submodule*, not from a group quotient.**
Mathlib's Dirichlet theorem goes through `(𝓞 K)ˣ ⧸ torsion K` as a quotient *group*, which forces
`QuotientGroup`, `MonoidHom.toAdditive` and `AddMonoidHom.toMultiplicativeRight` into every
statement. Quotienting the `ℤ`-module `Additive (S.unit K)` by `Submodule.torsion ℤ` instead keeps
everything linear: the quotient is finitely generated and torsion-free, hence free over the
principal ideal domain `ℤ` by `Module.free_of_finite_type_torsion_free'`, and
`finrank_quotient_eq_of_le_torsion` says quotienting did not change the rank. The torsion subgroup
of `S.unit K` is never shown to be finite, and the roots of unity of `K` are never mentioned.

⚠ **The uniqueness the milestone asks for is the weaker of the two available.** It asks that the
exponent vector be unique; the root of unity is then determined by it, so the pair is unique as
well. `Set.exists_unit_fundSystem` carries the milestone's shape and
`Set.exists_unit_fundSystem'` the pair form, in the shape of Mathlib's
`NumberField.Units.exist_unique_eq_mul_prod`.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Theorem 1.5.13, where the rank is stated as `|S| - 1` in the convention that `S` contains the
archimedean places.

The statement, the carrier `Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))` and the name
`Set.unit_finrank_numberField` follow mathlib4#40791.

This is Layer 6.5 of the `ArithmeticHeights` roadmap.
-/

section

open IsDedekindDomain Module
open scoped nonZeroDivisors

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))

/-!
### The valuation map on the `S`-units

The right-hand map of the sequence: an `S`-unit is sent to its vector of valuations at the places
of `S`. Mathlib's `IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero` is the valuation of a
*unit* of `K`, with values in `Multiplicative ℤ` rather than in `ℤᵐ⁰`, which is what makes this an
additive map.
-/

/-- **The valuation map on the `S`-units**, `x ↦ (ord_v x)_{v ∈ S}`. Mathlib's
`Mathlib/RingTheory/DedekindDomain/SInteger.lean` records as a TODO that the `S`-units are the
kernel of a map to a product; this is that map, and `Set.range_unitOfUnitsₗ` is that statement. -/
noncomputable def _root_.Set.unitValuation : Additive ↥(S.unit K) →+ (↥S → ℤ) :=
  AddMonoidHom.mk'
    (fun x v => Multiplicative.toAdd ((v : HeightOneSpectrum (𝓞 K)).valuationOfNeZero
      ((Additive.toMul x : ↥(S.unit K)) : Kˣ)))
    (fun x y => by funext v; simp [map_mul])

theorem _root_.Set.unitValuation_apply (x : ↥(S.unit K)) (v : ↥S) :
    S.unitValuation (Additive.ofMul x) v =
      Multiplicative.toAdd ((v : HeightOneSpectrum (𝓞 K)).valuationOfNeZero (x : Kˣ)) := rfl

/-- A coordinate of the valuation map vanishes exactly where the adic valuation is trivial. -/
theorem _root_.Set.unitValuation_apply_eq_zero_iff (x : ↥(S.unit K)) (v : ↥S) :
    S.unitValuation (Additive.ofMul x) v = 0 ↔
      (v : HeightOneSpectrum (𝓞 K)).valuation K ((x : Kˣ) : K) = 1 := by
  have h : S.unitValuation (Additive.ofMul x) v = 0 ↔
      (v : HeightOneSpectrum (𝓞 K)).valuationOfNeZero (x : Kˣ) = 1 := Iff.rfl
  rw [h, ← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq, WithZero.coe_one]

/-- The valuation map, as a `ℤ`-linear map, which is the form every rank statement needs. -/
noncomputable def _root_.Set.unitValuationₗ : Additive ↥(S.unit K) →ₗ[ℤ] (↥S → ℤ) :=
  (S.unitValuation).toIntLinearMap

/-!
### The kernel: the units of `𝓞 K`
-/

/-- **A unit of `𝓞 K` is an `S`-unit**, by Layer 6.4's `NumberField.Units.valuation_eq_one`. -/
noncomputable def _root_.Set.unitOfUnits : (𝓞 K)ˣ →* ↥(S.unit K) :=
  MonoidHom.codRestrict (Units.map (algebraMap (𝓞 K) K : (𝓞 K) →* K)) (S.unit K)
    fun u _ _ => NumberField.Units.valuation_eq_one _ u

@[simp]
theorem _root_.Set.unitOfUnits_apply (u : (𝓞 K)ˣ) :
    ((S.unitOfUnits u : ↥(S.unit K)) : Kˣ)
      = Units.map (algebraMap (𝓞 K) K : (𝓞 K) →* K) u := rfl

theorem _root_.Set.unitOfUnits_injective : Function.Injective (S.unitOfUnits) := by
  intro u u' h
  have hK := congrArg (fun y => ((y : ↥(S.unit K)) : Kˣ)) h
  simp only [Set.unitOfUnits_apply] at hK
  exact Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K) hK

/-- The inclusion of the units of `𝓞 K` into the `S`-units, as a `ℤ`-linear map. -/
noncomputable def _root_.Set.unitOfUnitsₗ : Additive (𝓞 K)ˣ →ₗ[ℤ] Additive ↥(S.unit K) :=
  (MonoidHom.toAdditive (S.unitOfUnits)).toIntLinearMap

theorem _root_.Set.unitOfUnitsₗ_injective : Function.Injective (S.unitOfUnitsₗ) :=
  fun _ _ h => S.unitOfUnits_injective h

/-- **The sequence is exact at the `S`-units**: an `S`-unit whose valuations vanish on `S` is a
unit of `𝓞 K`, and conversely. This is Layer 6.4's `Set.mem_unit_empty_iff` in the form the rank
computation uses. -/
theorem _root_.Set.range_unitOfUnitsₗ :
    LinearMap.range (S.unitOfUnitsₗ) = LinearMap.ker (S.unitValuationₗ) := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨u, rfl⟩
    funext v
    exact (S.unitValuation_apply_eq_zero_iff _ v).mpr
      (NumberField.Units.valuation_eq_one _ (Additive.toMul u))
  · intro hx
    have hall : ∀ v : HeightOneSpectrum (𝓞 K),
        v.valuation K ((((Additive.toMul x : ↥(S.unit K)) : Kˣ) : K)) = 1 := by
      intro v
      by_cases hv : v ∈ S
      · exact (S.unitValuation_apply_eq_zero_iff _ ⟨v, hv⟩).mp (congrFun hx ⟨v, hv⟩)
      · exact (Additive.toMul x).2 v hv
    obtain ⟨u, hu⟩ := Set.mem_unit_empty_iff.mp fun v _ => hall v
    exact ⟨Additive.ofMul u, Additive.toMul.injective (Subtype.ext (Units.ext hu))⟩

/-- The kernel of the valuation map, as a `ℤ`-module, is the unit group of `𝓞 K`. -/
noncomputable def _root_.Set.unitKerEquiv :
    Additive (𝓞 K)ˣ ≃ₗ[ℤ] ↥(LinearMap.ker (S.unitValuationₗ)) :=
  (LinearEquiv.ofInjective _ S.unitOfUnitsₗ_injective).trans
    (LinearEquiv.ofEq _ _ S.range_unitOfUnitsₗ)

/-- **The left-hand rank of the sequence is Dirichlet's**, by `NumberField.Units.finrank_eq`. -/
theorem _root_.Set.finrank_ker_unitValuationₗ :
    finrank ℤ ↥(LinearMap.ker (S.unitValuationₗ)) = NumberField.Units.rank K := by
  rw [← LinearEquiv.finrank_eq S.unitKerEquiv, NumberField.Units.finrank_eq]

/-!
### The image: finite index in `⊕_{v ∈ S} ℤ`
-/

/-- **There is a nonzero algebraic integer lying in a given prime and in no other.** The class of
`v₀` in `ClassGroup (𝓞 K)` has finite order because the class group is finite, so
`v₀ ^ orderOf [v₀]` is principal; a generator `a` of it lies in `v₀` because the exponent is
positive, and in no other prime `w`, because `w` is prime and `v₀ ^ n ≤ w` would force the maximal
ideals `v₀` and `w` to be equal. ⚠ The exponent of `a` at `v₀` is never computed: only that it is
nonzero. -/
theorem exists_mem_asIdeal_iff_eq (v₀ : HeightOneSpectrum (𝓞 K)) :
    ∃ a : 𝓞 K, a ≠ 0 ∧ ∀ w : HeightOneSpectrum (𝓞 K), a ∈ w.asIdeal ↔ w = v₀ := by
  have hI0 : v₀.asIdeal ≠ 0 := v₀.ne_bot
  have hImem : v₀.asIdeal ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hI0
  set c := ClassGroup.mk0 (⟨v₀.asIdeal, hImem⟩ : (Ideal (𝓞 K))⁰) with hc
  have hpos : 0 < orderOf c := orderOf_pos c
  have hprin : (v₀.asIdeal ^ orderOf c).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (pow_mem hImem (orderOf c)), ← SubmonoidClass.mk_pow, map_pow]
    exact pow_orderOf_eq_one c
  obtain ⟨a, ha⟩ := hprin
  have hpowne : v₀.asIdeal ^ orderOf c ≠ ⊥ := pow_ne_zero _ hI0
  have hane : a ≠ 0 := by
    rintro rfl
    rw [Submodule.span_singleton_eq_bot.mpr rfl] at ha
    exact hpowne ha
  refine ⟨a, hane, fun w ↦ ⟨fun hmem ↦ ?_, fun hw ↦ ?_⟩⟩
  · have hle : v₀.asIdeal ^ orderOf c ≤ w.asIdeal := by
      rw [ha]; exact (Submodule.span_singleton_le_iff_mem _ _).mpr hmem
    exact HeightOneSpectrum.ext
      (v₀.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le hle)).symm
  · subst hw
    have hle : (𝓞 K ∙ a) ≤ w.asIdeal := by
      rw [← ha]; exact Ideal.pow_le_self hpos.ne'
    exact hle (Submodule.mem_span_singleton_self a)

/-- **Every place of `S` supports an `S`-unit alone**: for `v₀ ∈ S` there is an `S`-unit whose
valuation is nonzero at `v₀` and zero at every other place of `S`. This is the whole use the proof
makes of the finiteness of the class group. -/
theorem _root_.Set.exists_unitValuation_apply_ne_zero (v₀ : ↥S) :
    ∃ y : Additive ↥(S.unit K), S.unitValuation y v₀ ≠ 0 ∧
      ∀ v : ↥S, v ≠ v₀ → S.unitValuation y v = 0 := by
  obtain ⟨a, hane, ha⟩ := exists_mem_asIdeal_iff_eq (K := K) (v₀ : HeightOneSpectrum (𝓞 K))
  have hmem : a ∈ (v₀ : HeightOneSpectrum (𝓞 K)).asIdeal := (ha _).mpr rfl
  have hnot : ∀ w : HeightOneSpectrum (𝓞 K), w ≠ (v₀ : HeightOneSpectrum (𝓞 K)) →
      a ∉ w.asIdeal := fun w hw hw' ↦ hw ((ha w).mp hw')
  have hK : algebraMap (𝓞 K) K a ≠ 0 :=
    fun h => hane ((injective_iff_map_eq_zero _).mp
      (FaithfulSMul.algebraMap_injective (𝓞 K) K) a h)
  have hx : (Units.mk0 (algebraMap (𝓞 K) K a) hK) ∈ S.unit K := fun w hw =>
    (HeightOneSpectrum.valuation_eq_one_iff_notMem _).mpr (hnot w fun h => hw (h ▸ v₀.2))
  refine ⟨Additive.ofMul ⟨_, hx⟩, ?_, ?_⟩
  · rw [Ne, S.unitValuation_apply_eq_zero_iff ⟨_, hx⟩ v₀]
    exact fun h => ((HeightOneSpectrum.valuation_eq_one_iff_notMem _).mp h) hmem
  · intro v hv
    rw [S.unitValuation_apply_eq_zero_iff ⟨_, hx⟩ v]
    exact (HeightOneSpectrum.valuation_eq_one_iff_notMem _).mpr
      (hnot v fun h => hv (Subtype.ext h))

/-- **Every place of `S` supports an `S`-unit alone, read at the finite places.** This is
`Set.exists_unitValuation_apply_ne_zero` through Layer 6.4's dictionary, and it is the form Layer
6.5's spanning argument for the `S`-unit lattice consumes. -/
theorem _root_.Set.exists_mem_unit_finitePlace (v₀ : ↥S) :
    ∃ y : ↥(S.unit K),
      NumberField.FinitePlace.mk (v₀ : HeightOneSpectrum (𝓞 K)) ((y : Kˣ) : K) ≠ 1 ∧
      ∀ v : ↥S, v ≠ v₀ →
        NumberField.FinitePlace.mk (v : HeightOneSpectrum (𝓞 K)) ((y : Kˣ) : K) = 1 := by
  obtain ⟨y, hy0, hy⟩ := S.exists_unitValuation_apply_ne_zero v₀
  refine ⟨Additive.toMul y, ?_, ?_⟩
  · exact fun h => hy0 ((S.unitValuation_apply_eq_zero_iff _ v₀).mpr
      ((FinitePlace.mk_apply_eq_one_iff _ _).mp h))
  · exact fun v hv => (FinitePlace.mk_apply_eq_one_iff _ _).mpr
      ((S.unitValuation_apply_eq_zero_iff _ v).mp (hy v hv))

/-- **The image of the valuation map has rank `|S|`.** A nonzero multiple of each basis vector of
`⊕_{v ∈ S} ℤ` lies in the image, so the quotient is a torsion module and has rank `0`; the index
of the image is never computed. -/
theorem _root_.Set.finrank_range_unitValuationₗ (hS : S.Finite) :
    finrank ℤ ↥(LinearMap.range (S.unitValuationₗ)) = Nat.card S := by
  classical
  have := hS.fintype
  choose y hy0 hy using S.exists_unitValuation_apply_ne_zero
  set c : ↥S → ℤ := fun v => S.unitValuation (y v) v with hcdef
  have hC : (∏ v, c v) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => hy0 v
  have hmem : ∀ z : ↥S → ℤ, (∏ v, c v) • z ∈ LinearMap.range (S.unitValuationₗ) := by
    intro z
    have key : (∏ v, c v) • z
        = ∑ v : ↥S, ((∏ u ∈ Finset.univ.erase v, c u) * z v) • (S.unitValuationₗ (y v)) := by
      funext w
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [Finset.sum_eq_single w]
      · rw [show S.unitValuationₗ (y w) w = c w from rfl, mul_assoc, mul_comm (z w) (c w),
          ← mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ w)]
      · intro v _ hvw
        rw [show S.unitValuationₗ (y v) w = S.unitValuation (y v) w from rfl,
          hy v w (Ne.symm hvw), mul_zero]
      · intro h; exact absurd (Finset.mem_univ w) h
    rw [key]
    exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)
  have hrank : Module.rank ℤ ((↥S → ℤ) ⧸ LinearMap.range (S.unitValuationₗ)) = 0 := by
    rw [rank_eq_zero_iff]
    intro q
    refine ⟨∏ v, c v, hC, ?_⟩
    induction q using Submodule.Quotient.induction_on with
    | H z => exact (Submodule.Quotient.mk_eq_zero _).mpr (hmem z)
  have hq : finrank ℤ ((↥S → ℤ) ⧸ LinearMap.range (S.unitValuationₗ)) = 0 := by
    simp [Module.finrank, hrank]
  have key := Submodule.finrank_quotient_add_finrank (R := ℤ) (LinearMap.range (S.unitValuationₗ))
  rw [hq, zero_add, Module.finrank_fintype_fun_eq_card] at key
  rw [Nat.card_eq_fintype_card]
  exact key

/-!
### The `S`-unit theorem
-/

/-- **The `S`-units are finitely generated as a `ℤ`-module.** The kernel of the valuation map is
`(𝓞 K)ˣ`, finitely generated by Dirichlet, and the quotient by it is a submodule of
`⊕_{v ∈ S} ℤ`, finitely generated because `ℤ` is noetherian. -/
theorem _root_.Set.unit_moduleFinite (hS : S.Finite) :
    Module.Finite ℤ (Additive ↥(S.unit K)) := by
  have := hS.fintype
  have h1 : Module.Finite ℤ ↥(LinearMap.ker (S.unitValuationₗ)) :=
    Module.Finite.equiv S.unitKerEquiv
  have h2 : Module.Finite ℤ ((Additive ↥(S.unit K)) ⧸ LinearMap.ker (S.unitValuationₗ)) :=
    Module.Finite.equiv (LinearMap.quotKerEquivRange (S.unitValuationₗ)).symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker (S.unitValuationₗ))

/-- **The `S`-unit group is finitely generated.** This is one of the two open TODOs of Mathlib's
`Mathlib/RingTheory/DedekindDomain/SInteger.lean`. -/
theorem _root_.Set.unit_fg (hS : S.Finite) : Group.FG ↥(S.unit K) := by
  rw [GroupFG.iff_add_fg, ← Module.Finite.iff_addGroup_fg]
  exact S.unit_moduleFinite hS

/-- **Dirichlet's `S`-unit theorem.** For a finite set `S` of finite places of a number field `K`,
the group of `S`-units has `ℤ`-rank `r₁ + r₂ - 1 + |S|`. `S = ∅` recovers Dirichlet's unit
theorem, `NumberField.Units.finrank_eq`, which is also what the proof consumes at the left-hand
end of the sequence. -/
theorem _root_.Set.unit_finrank_numberField (hS : S.Finite) :
    finrank ℤ (Additive ↥(S.unit K)) = NumberField.Units.rank K + Nat.card S := by
  have := hS.fintype
  have hfin := S.unit_moduleFinite hS
  have key := Submodule.finrank_quotient_add_finrank (R := ℤ) (LinearMap.ker (S.unitValuationₗ))
  rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange (S.unitValuationₗ)),
    S.finrank_range_unitValuationₗ hS, S.finrank_ker_unitValuationₗ] at key
  omega

/-!
### A fundamental system of `S`-units
-/

/-- Torsion in a commutative group and torsion in the `ℤ`-module it becomes are the same thing.
⚠ Mathlib has `Submodule.torsion_int` for the subgroups but not this membership form. -/
theorem _root_.Submodule.ofMul_mem_torsion_int_iff {G : Type*} [CommGroup G] {g : G} :
    Additive.ofMul g ∈ Submodule.torsion ℤ (Additive G) ↔ g ∈ CommGroup.torsion G := by
  rw [← Submodule.mem_toAddSubgroup, Submodule.torsion_int, AddCommGroup.mem_torsion,
    isOfFinAddOrder_ofMul_iff, CommGroup.mem_torsion]

/-- **A fundamental system of `S`-units.** There are `Units.rank K + |S|` of them, and every
`S`-unit is a root of unity times a product of their integer powers, with the exponents uniquely
determined. This is the `S`-analogue of Mathlib's
`NumberField.Units.exist_unique_eq_mul_prod`; see `Set.exists_unit_fundSystem'` for the form in
which the root of unity is unique as well. -/
theorem _root_.Set.exists_unit_fundSystem (hS : S.Finite) :
    ∃ ε : Fin (NumberField.Units.rank K + Nat.card S) → ↥(S.unit K),
      ∀ x : ↥(S.unit K), ∃! e : Fin (NumberField.Units.rank K + Nat.card S) → ℤ,
        ∃ ζ ∈ CommGroup.torsion ↥(S.unit K), x = ζ * ∏ i, ε i ^ e i := by
  classical
  have hfin := S.unit_moduleFinite hS
  have hrank : finrank ℤ ((Additive ↥(S.unit K)) ⧸ Submodule.torsion ℤ (Additive ↥(S.unit K)))
      = NumberField.Units.rank K + Nat.card S := by
    rw [finrank_quotient_eq_of_le_torsion (le_refl _), S.unit_finrank_numberField hS]
  let b : Basis (Fin (NumberField.Units.rank K + Nat.card S)) ℤ
      ((Additive ↥(S.unit K)) ⧸ Submodule.torsion ℤ (Additive ↥(S.unit K))) :=
    Basis.reindex (Module.Free.chooseBasis ℤ _) (Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, hrank, Fintype.card_fin]))
  choose m hm using fun i => Submodule.mkQ_surjective
    (Submodule.torsion ℤ (Additive ↥(S.unit K))) (b i)
  have hzero : ∀ g : ↥(S.unit K), g ∈ CommGroup.torsion ↥(S.unit K) →
      (Submodule.torsion ℤ (Additive ↥(S.unit K))).mkQ (Additive.ofMul g) = 0 := fun g hg => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.ofMul_mem_torsion_int_iff.mpr hg
  refine ⟨fun i => Additive.toMul (m i), fun x => ?_⟩
  have hprod : ∀ e : Fin (NumberField.Units.rank K + Nat.card S) → ℤ,
      (Submodule.torsion ℤ (Additive ↥(S.unit K))).mkQ
        (Additive.ofMul (∏ i, (Additive.toMul (m i)) ^ e i)) = ∑ i, e i • b i := by
    intro e
    rw [ofMul_prod, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [ofMul_zpow, map_zsmul, ofMul_toMul, hm]
  refine ⟨b.repr ((Submodule.torsion ℤ (Additive ↥(S.unit K))).mkQ (Additive.ofMul x)), ?_, ?_⟩
  · refine ⟨x * (∏ i, (Additive.toMul (m i)) ^
      (b.repr ((Submodule.torsion ℤ (Additive ↥(S.unit K))).mkQ (Additive.ofMul x)) i))⁻¹, ?_, ?_⟩
    · rw [← Submodule.ofMul_mem_torsion_int_iff, ofMul_mul, ofMul_inv,
        ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_add, map_neg, hprod,
        b.sum_repr, add_neg_cancel]
    · rw [inv_mul_cancel_right]
  · rintro e ⟨ζ, hζ, hx⟩
    have key : (Submodule.torsion ℤ (Additive ↥(S.unit K))).mkQ (Additive.ofMul x)
        = ∑ i, e i • b i := by
      rw [hx, ofMul_mul, map_add, hprod, hzero ζ hζ, zero_add]
    rw [key, b.repr_sum_self]

/-- **A fundamental system of `S`-units, with the pair unique.** The root of unity is determined
by the exponents, so `Set.exists_unit_fundSystem` upgrades to the shape of Mathlib's
`NumberField.Units.exist_unique_eq_mul_prod`. -/
theorem _root_.Set.exists_unit_fundSystem' (hS : S.Finite) :
    ∃ ε : Fin (NumberField.Units.rank K + Nat.card S) → ↥(S.unit K),
      ∀ x : ↥(S.unit K),
        ∃! ζe : CommGroup.torsion ↥(S.unit K) ×
            (Fin (NumberField.Units.rank K + Nat.card S) → ℤ),
          x = (ζe.1 : ↥(S.unit K)) * ∏ i, ε i ^ ζe.2 i := by
  obtain ⟨ε, hε⟩ := S.exists_unit_fundSystem hS
  refine ⟨ε, fun x => ?_⟩
  obtain ⟨e, ⟨ζ, hζ, hx⟩, huniq⟩ := hε x
  refine ⟨⟨⟨ζ, hζ⟩, e⟩, hx, ?_⟩
  rintro ⟨⟨ζ', hζ'⟩, e'⟩ hx'
  have he' : e' = e := huniq e' ⟨ζ', hζ', hx'⟩
  subst he'
  have hzz : (ζ' : ↥(S.unit K)) = ζ := mul_right_cancel (hx'.symm.trans hx)
  simp [hzz]

/-!
### Acceptance criteria
-/

section Examples

variable {K : Type*} [Field K] [NumberField K]

/-- **Conformance with Dirichlet's unit theorem.** At `S = ∅` the rank formula is Mathlib's
`NumberField.Units.finrank_eq`, which is also what the proof consumes at the left-hand end of the
sequence. -/
example :
    finrank ℤ (Additive ↥((∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K))
      = NumberField.Units.rank K := by
  rw [Set.unit_finrank_numberField _ Set.finite_empty]
  simp

/-- **Conformance with Mathlib.** At `S = ∅` the inclusion of `(𝓞 K)ˣ` into the `S`-units is
onto, which is `IsDedekindDomain.integer_empty` and `Set.unitEquivUnitsInteger` read on
elements. -/
example (x : ↥((∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    ∃ u : (𝓞 K)ˣ, (∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unitOfUnits u = x := by
  obtain ⟨u, hu⟩ := Set.mem_unit_empty_iff.mp x.2
  exact ⟨u, Subtype.ext (Units.ext hu)⟩

/-- **Acceptance test: each new place raises the rank by exactly one.** This is the content of the
formula that no amount of bookkeeping supplies: the `S`-units gain one free generator per place,
and never two, because the image of the valuation map is of finite index and not merely of
positive rank. -/
example (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (hS : S.Finite)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    finrank ℤ (Additive ↥((insert v S).unit K))
      = finrank ℤ (Additive ↥(S.unit K)) + 1 := by
  rw [Set.unit_finrank_numberField _ (hS.insert v), Set.unit_finrank_numberField _ hS,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hv hS, add_assoc]

/-- **Acceptance test: the `S`-units are finitely generated as a group.** Mathlib's
`Mathlib/RingTheory/DedekindDomain/SInteger.lean` records this as an open TODO beside the `S`-unit
theorem itself. -/
example (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (hS : S.Finite) :
    Group.FG ↥(S.unit K) := S.unit_fg hS

end Examples

end NumberField

end
end Upstream74

-- Upstream file ArithmeticHeights/SRegulator.lean
section Upstream75
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# The `S`-logarithmic embedding and the `S`-regulator

Let `K` be a number field and `S` a finite set of finite places, carried as a `Finset` of
height-one primes of `𝓞 K`. The `S`-logarithmic embedding sends an `S`-unit `x` to its vector of
local logarithms

```text
(mult w · log (w x))_{w | ∞, w ≠ w₀}   together with   (log |x|_v)_{v ∈ S},
```

one coordinate for every infinite place except the distinguished one `w₀` and one for every place
of `S`. The coordinate at `w₀` is not lost: the product formula for `S`-units says the full vector
sums to zero, so it is minus the sum of the ones that are kept. This file proves that the image is
a full `ℤ`-lattice in `ℝ^{r₁ + r₂ - 1 + |S|}`, and defines the `S`-regulator as its covolume, so
that `S = ∅` gives back `NumberField.Units.regulator`.

The two halves of "full lattice" are the two halves of Layer 6.1 read for `S`-units.
*Discreteness* is Northcott's theorem: by Layer 6.4 the height of an `S`-unit is carried by the
infinite places and `S`, so a bounded embedding means a bounded height, and there are finitely
many elements of `K` of bounded height. *Spanning* is Mathlib's `unitLattice_span_eq_top` for the
infinite coordinates together with, for each place of `S`, the `S`-unit produced from the class
group in `ArithmeticHeights/SUnitTheorem.lean`.

## Main results

* `NumberField.SUnit.logEmbedding`: the `S`-logarithmic embedding, with
  `NumberField.SUnit.logEmbedding_unitOfUnits` saying that on a unit of `𝓞 K` it is Dirichlet's.
* `NumberField.SUnit.sum_mult_mul_log_add_sum_log`: the product formula for an `S`-unit, and
  `NumberField.SUnit.sum_logEmbedding_eq`, the coordinate the embedding drops.
* `NumberField.SUnit.two_mul_logHeight₁_eq_sum_abs_logEmbedding_add_abs_sum`: **the `S`-analogue
  of Layer 6.1**, an identity and not an inequality, with the two-sided comparison
  `NumberField.SUnit.sum_abs_logEmbedding_le_two_mul_logHeight₁`,
  `NumberField.SUnit.logHeight₁_le_sum_abs_logEmbedding` and their supremum-norm forms beside it.
* `NumberField.SUnit.unitLattice`, `NumberField.SUnit.unitLattice_inter_ball_finite` and
  `NumberField.SUnit.unitLattice_span_eq_top`: the `S`-unit lattice is discrete and spans, so it
  is a full `ℤ`-lattice; `NumberField.SUnit.finrank_unitLattice` reads off its rank.
* `NumberField.SUnit.regulator`: **the `S`-regulator**, with `NumberField.SUnit.regulator_pos` and
  `NumberField.SUnit.regulator_empty`, which is `NumberField.Units.regulator`.

## Implementation notes

⚠ **The product formula is where the `S`-unit hypothesis becomes load-bearing.** Layer 6.4 found
that the height display needs only the `S`-integer condition `|x|_v ≤ 1` away from `S`. The
additive identity `NumberField.SUnit.sum_mult_mul_log_add_sum_log` needs `|x|_v = 1` there, since
the places outside `S` have to contribute `0` and not merely something non-positive. The rejection
test at the end of the file runs `x = 2` with `S = ∅`, an `∅`-integer that is not an `∅`-unit, and
the sum comes out `[K : ℚ] · log 2`.

⚠ **Discreteness is Northcott's theorem, and nothing else.** Mathlib proves the discreteness of
its unit lattice from `NumberField.Embeddings.finite_of_norm_le`, by hand. Layer 6.1 recorded as
an acceptance criterion that this discreteness *is* Northcott's theorem seen through the height,
and deliberately did not use it as a proof because Mathlib already had one. For `S`-units Mathlib
has nothing, and that reading becomes the proof: `NumberField.SUnit.logHeight₁_le_card_mul_norm_
logEmbedding` turns a bounded embedding into a bounded height and
`NumberField.finite_setOfPred_logHeight₁_le` finishes.

⚠ **The spanning half needs no second Dirichlet argument.** The hard half of Dirichlet's theorem
enters once, as Mathlib's `unitLattice_span_eq_top`, and covers the infinite coordinates; the
coordinates over `S` are covered by `Set.exists_mem_unit_finitePlace`, one `S`-unit per place of
`S`, which comes from the finiteness of the class group. So the two inputs of Layer 6.5 —
Dirichlet's theorem and the class number — are consumed once each here, exactly as they are in the
rank computation of `ArithmeticHeights/SUnitTheorem.lean`.

⚠ **The rank of the lattice is computed a second time here, and the agreement is a real check.**
`NumberField.SUnit.finrank_unitLattice` gets `r₁ + r₂ - 1 + |S|` as the real dimension of the
space the lattice fills, by `ZLattice.rank`; `Set.unit_finrank_numberField` gets the same number
from the class group and Dirichlet's theorem, with no analysis in sight. Neither proof uses the
other, and the acceptance criteria check that they agree.

⚠ **`S = ∅` recovers `NumberField.Units.regulator`, but not definitionally.** The roadmap asks
for a definitional recovery and there is none to be had: the index type of the `S`-logarithmic
space is `{w // w ≠ w₀} ⊕ ↥S`, and `α ⊕ Empty` is not `α`. Any indexing that keeps the two kinds
of place apart — which the display of Layer 6.4 forces — has the same obstruction.
`NumberField.SUnit.regulator_empty` is therefore a theorem, proved by transporting the covolume
along the measure-preserving linear equivalence `NumberField.SUnit.emptyEquiv` with Mathlib's
`ZLattice.covolume_comap`.

⚠ **The embedding is defined on `Kˣ` and then restricted.** `NumberField.SUnit.logHom` is the map
on all of `Kˣ`; `NumberField.SUnit.logEmbedding` is its composite with the inclusion of the
`S`-units. Defining it directly on the subgroup makes the additivity proof carry the subgroup
coercion through every rewrite, and the elaborator times out on it.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Theorem 1.5.13 and §1.5.10.

This is Layer 6.5 of the `ArithmeticHeights` roadmap.
-/

section

open Height IsDedekindDomain MeasureTheory Module NumberField.InfinitePlace
open NumberField.Units.dirichletUnitTheorem Real

namespace NumberField.SUnit

variable {K : Type*} [Field K] [NumberField K]
  (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))

/-- The `S`-logarithmic space: one real coordinate for every infinite place except the
distinguished one, and one for every place of `S`. -/
abbrev logSpace : Type _ := ({w : InfinitePlace K // w ≠ w₀} ⊕ ↥S) → ℝ

/-- The `S`-logarithmic coordinates of a nonzero element of `K`. -/
noncomputable def logHom : Additive Kˣ →+ logSpace S :=
  AddMonoidHom.mk'
    (fun x => Sum.elim (fun w => (w.1.mult : ℝ) * Real.log (w.1 ((x.toMul : Kˣ) : K)))
      (fun v => Real.log (FinitePlace.mk v.1 ((x.toMul : Kˣ) : K))))
    (fun x y => by
      have hx : (x.toMul : Kˣ).val ≠ 0 := Units.ne_zero _
      have hy : (y.toMul : Kˣ).val ≠ 0 := Units.ne_zero _
      funext i
      cases i with
      | inl w =>
        simp only [Sum.elim_inl, Pi.add_apply]
        rw [show ((x + y).toMul : Kˣ) = (x.toMul : Kˣ) * (y.toMul : Kˣ) from rfl,
          Units.val_mul, map_mul,
          Real.log_mul (InfinitePlace.pos_iff.mpr hx).ne' (InfinitePlace.pos_iff.mpr hy).ne',
          mul_add]
      | inr v =>
        simp only [Sum.elim_inr, Pi.add_apply]
        rw [show ((x + y).toMul : Kˣ) = (x.toMul : Kˣ) * (y.toMul : Kˣ) from rfl,
          Units.val_mul, map_mul,
          Real.log_mul (FinitePlace.pos_iff.mpr hx).ne' (FinitePlace.pos_iff.mpr hy).ne'])

/-- **The `S`-logarithmic embedding of the `S`-units.** -/
noncomputable def logEmbedding :
    Additive ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K) →+ logSpace S :=
  (logHom S).comp
    (MonoidHom.toAdditive ((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K).subtype)

variable {S}

@[simp]
theorem logEmbedding_apply_inl
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K))
    (w : {w : InfinitePlace K // w ≠ w₀}) :
    logEmbedding S (Additive.ofMul x) (Sum.inl w)
      = (w.1.mult : ℝ) * Real.log (w.1 ((x : Kˣ) : K)) := rfl

@[simp]
theorem logEmbedding_apply_inr
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K))
    (v : ↥S) :
    logEmbedding S (Additive.ofMul x) (Sum.inr v)
      = Real.log (FinitePlace.mk v.1 ((x : Kˣ) : K)) := rfl

/-- **On a unit of `𝓞 K` the `S`-logarithmic embedding is Dirichlet's**, extended by zero over
the places of `S`. -/
theorem logEmbedding_unitOfUnits (u : (𝓞 K)ˣ) :
    logEmbedding S
        (Additive.ofMul ((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unitOfUnits u))
      = Sum.elim (Units.logEmbedding K (Additive.ofMul u)) 0 := by
  funext i
  cases i with
  | inl w =>
    rw [logEmbedding_apply_inl, Sum.elim_inl,
      Units.dirichletUnitTheorem.logEmbedding_component]
    rfl
  | inr v =>
    rw [logEmbedding_apply_inr, Sum.elim_inr, Pi.zero_apply,
      show FinitePlace.mk v.1
          (((((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unitOfUnits u) :
            ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) : Kˣ) : K)
        = FinitePlace.mk v.1 ((u : 𝓞 K) : K) from rfl,
      NumberField.FinitePlace.apply_units_eq_one _ u, Real.log_one]

/-!
### The product formula for `S`-units
-/

/-- **The finite part of the product formula, for an `S`-unit**, is a product over `S` alone.
This is where the `S`-unit hypothesis is used and the `S`-integer hypothesis of Layer 6.4 would
not do: the factor at a place outside `S` has to be `1`, not merely at most `1`. -/
theorem finprod_apply_eq_prod
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    ∏ᶠ w : FinitePlace K, w ((x : Kˣ) : K)
      = ∏ v ∈ S, FinitePlace.mk v ((x : Kˣ) : K) := by
  rw [← finprod_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm]
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, ← FinitePlace.mk_apply]
  rw [← finprod_mem_univ, finprod_mem_inter_mulSupport_eq' _ Set.univ
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) ?_, finprod_mem_coe_finset]
  intro v hv
  simp only [Set.mem_univ, true_iff]
  by_contra hvS
  exact hv ((FinitePlace.mk_apply_eq_one_iff v _).mpr (x.2 v hvS))

/-- **The product formula for an `S`-unit.** The weighted logarithms over the infinite places and
the logarithms over the places of `S` sum to zero: every other place contributes `1`. -/
theorem sum_mult_mul_log_add_sum_log
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w ((x : Kˣ) : K)))
      + ∑ v ∈ S, Real.log (FinitePlace.mk v ((x : Kˣ) : K)) = 0 := by
  have hx : (((x : Kˣ) : K)) ≠ 0 := Units.ne_zero _
  have key := NumberField.prod_abs_eq_one hx
  rw [finprod_apply_eq_prod x] at key
  have h1 : (∏ w : InfinitePlace K, w ((x : Kˣ) : K) ^ w.mult) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne'
  have h2 : (∏ v ∈ S, FinitePlace.mk v ((x : Kˣ) : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => (FinitePlace.pos_iff.mpr hx).ne'
  have hlog := congrArg Real.log key
  rw [Real.log_mul h1 h2, Real.log_one,
    Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne'),
    Real.log_prod (fun v _ => (FinitePlace.pos_iff.mpr hx).ne')] at hlog
  simpa only [Real.log_pow] using hlog

/-!
### The height of an `S`-unit in the coordinates of the `S`-logarithmic embedding
-/

/-- The height of an `S`-unit as a sum over the infinite places and the places of `S`, Layer
6.4's display in the `Finset` form this layer uses. -/
theorem logHeight₁_eq_sum (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    logHeight₁ ((x : Kˣ) : K)
      = (∑ w : InfinitePlace K, (w.mult : ℝ) * log⁺ (w ((x : Kˣ) : K)))
        + ∑ v ∈ S, log⁺ (FinitePlace.mk v ((x : Kˣ) : K)) := by
  rw [NumberField.logHeight₁_eq_of_mem_integer _ (Set.mem_integer_of_mem_unit x.2),
    finsum_mem_coe_finset]

/-- A nonnegative weight may be moved inside a positive part. -/
private theorem mul_posLog_eq_posPart {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    c * log⁺ t = (c * Real.log t)⁺ := by
  rw [posLog_apply, posPart_def, mul_max_of_nonneg _ _ hc, mul_zero, max_comm]

/-- `2 * a⁺ = |a| + a`. -/
private theorem two_mul_posPart (a : ℝ) : 2 * a⁺ = |a| + a := by
  rw [posPart_def]
  rcases le_total 0 a with h | h
  · rw [sup_eq_left.mpr h, abs_of_nonneg h]; ring
  · rw [sup_eq_right.mpr h, abs_of_nonpos h]; ring

/-- **Twice the height of an `S`-unit is the ℓ¹ norm of its vector of local logarithms**, taken
over *all* the infinite places and the places of `S`. The positive parts alone give the height,
and the product formula says the vector sums to `0`, so the negative parts repeat them. -/
theorem two_mul_logHeight₁_eq_sum_abs
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    2 * logHeight₁ ((x : Kˣ) : K)
      = (∑ w : InfinitePlace K, |(w.mult : ℝ) * Real.log (w ((x : Kˣ) : K))|)
        + ∑ v ∈ S, |Real.log (FinitePlace.mk v ((x : Kˣ) : K))| := by
  have hinf : ∀ w : InfinitePlace K,
      2 * ((w.mult : ℝ) * log⁺ (w ((x : Kˣ) : K)))
        = |(w.mult : ℝ) * Real.log (w ((x : Kˣ) : K))|
          + (w.mult : ℝ) * Real.log (w ((x : Kˣ) : K)) := fun w => by
    rw [mul_posLog_eq_posPart (Nat.cast_nonneg w.mult), two_mul_posPart]
  have hfin : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      2 * log⁺ (FinitePlace.mk v ((x : Kˣ) : K))
        = |Real.log (FinitePlace.mk v ((x : Kˣ) : K))|
          + Real.log (FinitePlace.mk v ((x : Kˣ) : K)) := fun v => by
    rw [show log⁺ (FinitePlace.mk v ((x : Kˣ) : K))
        = 1 * log⁺ (FinitePlace.mk v ((x : Kˣ) : K)) from (one_mul _).symm,
      mul_posLog_eq_posPart zero_le_one, two_mul_posPart, one_mul]
  rw [logHeight₁_eq_sum, mul_add, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_congr rfl fun w _ => hinf w, Finset.sum_congr rfl fun v _ => hfin v,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hzero := sum_mult_mul_log_add_sum_log x
  linarith

/-!
### The `S`-analogue of Layer 6.1

The embedding drops the coordinate at the distinguished infinite place `w₀`; by the product
formula above that coordinate is minus the sum of the ones it keeps, which is how it re-enters
every statement below.
-/

open scoped Classical in
/-- The coordinate the `S`-logarithmic embedding drops, recovered from the ones it keeps. This is
the `S`-analogue of Mathlib's `sum_logEmbedding_component`. -/
theorem sum_logEmbedding_eq
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    ∑ i, logEmbedding S (Additive.ofMul x) i
      = -((w₀ : InfinitePlace K).mult : ℝ) * Real.log (w₀ ((x : Kˣ) : K)) := by
  rw [Fintype.sum_sum_type]
  simp only [logEmbedding_apply_inl, logEmbedding_apply_inr]
  rw [Finset.sum_coe_sort S (fun v => Real.log (FinitePlace.mk v ((x : Kˣ) : K)))]
  have h := sum_mult_mul_log_add_sum_log x
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K)] at h
  linarith

open scoped Classical in
/-- **Twice the height of an `S`-unit, through the `S`-logarithmic embedding.** The ℓ¹ norm of the
coordinates the embedding keeps, plus the absolute value of their sum — which is the size of the
coordinate it drops. This is the `S`-analogue of Layer 6.1's
`NumberField.Units.two_mul_logHeight₁_eq_sum_abs_logEmbedding_add_abs_sum`. -/
theorem two_mul_logHeight₁_eq_sum_abs_logEmbedding_add_abs_sum
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    2 * logHeight₁ ((x : Kˣ) : K)
      = (∑ i, |logEmbedding S (Additive.ofMul x) i|)
        + |∑ i, logEmbedding S (Additive.ofMul x) i| := by
  rw [two_mul_logHeight₁_eq_sum_abs, Fintype.sum_sum_type]
  simp only [logEmbedding_apply_inl, logEmbedding_apply_inr]
  rw [Finset.sum_coe_sort S (fun v => |Real.log (FinitePlace.mk v ((x : Kˣ) : K))|),
    sum_logEmbedding_eq, neg_mul, abs_neg,
    Fintype.sum_eq_add_sum_subtype_ne
      (fun w : InfinitePlace K => |(w.mult : ℝ) * Real.log (w ((x : Kˣ) : K))|)
      (w₀ : InfinitePlace K)]
  ring

open scoped Classical in
/-- Half of the two-sided comparison: the ℓ¹ norm of the `S`-logarithmic embedding is at most
twice the height. -/
theorem sum_abs_logEmbedding_le_two_mul_logHeight₁
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    (∑ i, |logEmbedding S (Additive.ofMul x) i|) ≤ 2 * logHeight₁ ((x : Kˣ) : K) := by
  rw [two_mul_logHeight₁_eq_sum_abs_logEmbedding_add_abs_sum]
  linarith [abs_nonneg (∑ i, logEmbedding S (Additive.ofMul x) i)]

open scoped Classical in
/-- The other half: the height is at most the ℓ¹ norm of the `S`-logarithmic embedding, the
dropped coordinate being bounded by the triangle inequality against the ones that are kept. -/
theorem logHeight₁_le_sum_abs_logEmbedding
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    logHeight₁ ((x : Kˣ) : K) ≤ ∑ i, |logEmbedding S (Additive.ofMul x) i| := by
  have htri := Finset.abs_sum_le_sum_abs
    (fun i => logEmbedding S (Additive.ofMul x) i) Finset.univ
  have h := two_mul_logHeight₁_eq_sum_abs_logEmbedding_add_abs_sum x
  linarith

open scoped Classical in
/-- The supremum norm of the `S`-logarithmic embedding — the norm of `SUnit.logSpace S` as a `Pi`
type, and the one whose balls the discreteness statement uses — is at most twice the height. -/
theorem norm_logEmbedding_le_two_mul_logHeight₁
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    ‖logEmbedding S (Additive.ofMul x)‖ ≤ 2 * logHeight₁ ((x : Kˣ) : K) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  refine le_trans ?_ (sum_abs_logEmbedding_le_two_mul_logHeight₁ x)
  exact Finset.single_le_sum (f := fun i => |logEmbedding S (Additive.ofMul x) i|)
    (fun i _ => abs_nonneg _) (Finset.mem_univ i)

open scoped Classical in
/-- Conversely the height is at most the number of coordinates times the supremum norm. -/
theorem logHeight₁_le_card_mul_norm_logEmbedding
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    logHeight₁ ((x : Kˣ) : K)
      ≤ (Fintype.card ({w : InfinitePlace K // w ≠ w₀} ⊕ ↥S) : ℝ)
          * ‖logEmbedding S (Additive.ofMul x)‖ := by
  refine (logHeight₁_le_sum_abs_logEmbedding x).trans ?_
  have h := Finset.sum_le_card_nsmul
    (Finset.univ : Finset ({w : InfinitePlace K // w ≠ w₀} ⊕ ↥S))
    (fun i => |logEmbedding S (Additive.ofMul x) i|) ‖logEmbedding S (Additive.ofMul x)‖
    fun i _ => by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (logEmbedding S (Additive.ofMul x)) i
  rwa [Finset.card_univ, nsmul_eq_mul] at h

/-!
### The `S`-unit lattice
-/

/-- **The `S`-unit lattice**, the image of the `S`-logarithmic embedding. -/
noncomputable def unitLattice (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    Submodule ℤ (logSpace S) :=
  Submodule.map (logEmbedding S).toIntLinearMap ⊤

/-- Membership in the `S`-unit lattice: being the `S`-logarithmic embedding of an `S`-unit. -/
theorem mem_unitLattice_iff {S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))}
    {z : logSpace S} : z ∈ unitLattice S ↔ ∃ x, logEmbedding S x = z := by
  rw [unitLattice, Submodule.map_top]
  rfl

/-- **A set of `S`-units of bounded height is finite**, by Northcott's theorem restricted along
the injection of the `S`-units into `K`. -/
theorem finite_setOf_logHeight₁_le (B : ℝ) :
    {x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K) |
      logHeight₁ ((x : Kˣ) : K) ≤ B}.Finite := by
  refine Set.Finite.of_finite_image
    (f := fun x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K) =>
      ((x : Kˣ) : K)) ?_ ?_
  · exact (NumberField.finite_setOfPred_logHeight₁_le K B).subset
      (by rintro _ ⟨x, hx, rfl⟩; exact hx)
  · exact Set.injOn_of_injective fun a b h => Subtype.ext (Units.ext h)

open scoped Classical in
/-- **The `S`-unit lattice meets every ball in a finite set**, which is its discreteness. This is
Northcott's theorem seen through the comparison above, and it is the `S`-analogue of Mathlib's
`unitLattice_inter_ball_finite`. -/
theorem unitLattice_inter_ball_finite (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (r : ℝ) :
    ((unitLattice S : Set (logSpace S)) ∩ Metric.closedBall 0 r).Finite := by
  obtain hr | hr := lt_or_ge r 0
  · convert! Set.finite_empty
    rw [Metric.closedBall_eq_empty.mpr hr]
    exact Set.inter_empty _
  refine ((finite_setOf_logHeight₁_le
    ((Fintype.card ({w : InfinitePlace K // w ≠ w₀} ⊕ ↥S) : ℝ) * r)).image
      (fun x => logEmbedding S (Additive.ofMul x))).subset ?_
  rintro z ⟨⟨y, -, rfl⟩, hz⟩
  refine ⟨Additive.toMul y, ?_, rfl⟩
  refine (logHeight₁_le_card_mul_norm_logEmbedding (Additive.toMul y)).trans ?_
  have hnorm : ‖logEmbedding S (Additive.ofMul (Additive.toMul y))‖ ≤ r :=
    mem_closedBall_zero_iff.mp hz
  have hcard : (0 : ℝ) ≤ (Fintype.card ({w : InfinitePlace K // w ≠ w₀} ⊕ ↥S) : ℝ) :=
    Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_left hnorm hcard

open scoped Classical in
instance instDiscrete_unitLattice
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    DiscreteTopology (unitLattice S) := by
  refine discreteTopology_of_isOpen_singleton_zero ?_
  refine isOpen_singleton_of_finite_mem_nhds 0 (s := Metric.closedBall 0 1) ?_ ?_
  · exact Metric.closedBall_mem_nhds _ (by simp)
  · refine Set.Finite.of_finite_image ?_ (Set.injOn_of_injective Subtype.val_injective)
    convert! unitLattice_inter_ball_finite S 1
    ext z
    refine ⟨?_, fun ⟨h1, h2⟩ => ⟨⟨z, h1⟩, h2, rfl⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact ⟨Subtype.mem y, hy⟩

/-!
### The `S`-unit lattice spans

The image of Dirichlet's unit lattice spans the infinite coordinates, and the generator supplied
by `Set.exists_unitValuation_apply_ne_zero` at each place of `S` supplies the remaining ones.
-/

/-- Dirichlet's logarithmic space inside the `S`-logarithmic space, by zero over `S`. -/
def inlₗ (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    ({w : InfinitePlace K // w ≠ w₀} → ℝ) →ₗ[ℝ] logSpace S where
  toFun a := Sum.elim a 0
  map_add' a b := by funext i; cases i <;> simp
  map_smul' c a := by funext i; cases i <;> simp

/-- The coordinates over `S` inside the `S`-logarithmic space, by zero over the infinite
places. -/
def inrₗ (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    (↥S → ℝ) →ₗ[ℝ] logSpace S where
  toFun b := Sum.elim 0 b
  map_add' a b := by funext i; cases i <;> simp
  map_smul' c a := by funext i; cases i <;> simp

private theorem inlₗ_mem_span (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (a : {w : InfinitePlace K // w ≠ w₀} → ℝ) :
    inlₗ S a ∈ Submodule.span ℝ (unitLattice S : Set (logSpace S)) := by
  have hmap : (inlₗ S) '' (Units.unitLattice K : Set ({w : InfinitePlace K // w ≠ w₀} → ℝ))
      ⊆ (unitLattice S : Set (logSpace S)) := by
    rintro _ ⟨z, ⟨u, -, rfl⟩, rfl⟩
    refine ⟨Additive.ofMul
        ((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unitOfUnits (Additive.toMul u)),
      trivial, ?_⟩
    have h := logEmbedding_unitOfUnits (S := S) (Additive.toMul u)
    exact h
  have hle : Submodule.map (inlₗ S)
        (Submodule.span ℝ (Units.unitLattice K : Set ({w : InfinitePlace K // w ≠ w₀} → ℝ)))
      ≤ Submodule.span ℝ (unitLattice S : Set (logSpace S)) := by
    rw [← Submodule.span_image]
    exact Submodule.span_mono hmap
  rw [NumberField.Units.dirichletUnitTheorem.unitLattice_span_eq_top] at hle
  exact hle ⟨a, trivial, rfl⟩

open scoped Classical in
private theorem inrₗ_single_mem_span (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (v₀ : ↥S) :
    inrₗ S (Pi.single v₀ 1) ∈ Submodule.span ℝ (unitLattice S : Set (logSpace S)) := by
  obtain ⟨y, hy0, hy⟩ :=
    Set.exists_mem_unit_finitePlace (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
      ⟨v₀.1, Finset.mem_coe.mpr v₀.2⟩
  set c : ℝ := Real.log (FinitePlace.mk (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    ((y : Kˣ) : K)) with hc
  have hcne : c ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (FinitePlace.pos_iff.mpr (Units.ne_zero _)) hy0
  have hsplit : inrₗ S (Pi.single v₀ c)
      = logEmbedding S (Additive.ofMul y)
        - inlₗ S (fun w => logEmbedding S (Additive.ofMul y) (Sum.inl w)) := by
    funext i
    cases i with
    | inl w =>
      simp only [inrₗ, inlₗ, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Pi.sub_apply,
        Pi.zero_apply, sub_self]
    | inr v =>
      simp only [inrₗ, inlₗ, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr, Pi.sub_apply,
        Pi.zero_apply, sub_zero, logEmbedding_apply_inr]
      by_cases hv : v = v₀
      · subst hv; rw [Pi.single_eq_same, hc]
      · rw [Pi.single_eq_of_ne hv,
          hy ⟨v.1, Finset.mem_coe.mpr v.2⟩ (fun h => hv (Subtype.ext (congrArg Subtype.val h))),
          Real.log_one]
  have hmem : logEmbedding S (Additive.ofMul y)
      ∈ Submodule.span ℝ (unitLattice S : Set (logSpace S)) :=
    Submodule.subset_span ⟨Additive.ofMul y, trivial, rfl⟩
  have hdiff : inrₗ S (Pi.single v₀ c)
      ∈ Submodule.span ℝ (unitLattice S : Set (logSpace S)) := by
    rw [hsplit]
    exact Submodule.sub_mem _ hmem (inlₗ_mem_span S _)
  have hsm := Submodule.smul_mem _ c⁻¹ hdiff
  rwa [← LinearMap.map_smul, show c⁻¹ • (Pi.single v₀ c : ↥S → ℝ) = Pi.single v₀ 1 by
    rw [← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ hcne]] at hsm

open scoped Classical in
/-- **The `S`-unit lattice spans the `S`-logarithmic space over `ℝ`.** -/
theorem unitLattice_span_eq_top (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    Submodule.span ℝ (unitLattice S : Set (logSpace S)) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  have hsplit : f = inlₗ S (fun w => f (Sum.inl w)) + inrₗ S (fun v => f (Sum.inr v)) := by
    funext i; cases i <;> simp [inlₗ, inrₗ]
  have hB : ∀ b : ↥S → ℝ, inrₗ S b ∈ Submodule.span ℝ (unitLattice S : Set (logSpace S)) := by
    intro b
    have hb : b = ∑ v : ↥S, b v • Pi.single v 1 := by
      funext v
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hb, map_sum]
    refine Submodule.sum_mem _ fun v _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (inrₗ_single_mem_span S v)
  rw [hsplit]
  exact Submodule.add_mem _ (inlₗ_mem_span S _) (hB _)

/-!
### The `S`-regulator
-/

open scoped Classical in
instance instZLattice_unitLattice (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    IsZLattice ℝ (unitLattice S) where
  span_top := unitLattice_span_eq_top S

open scoped Classical in
/-- The dimension of the `S`-logarithmic space. -/
theorem finrank_logSpace (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    finrank ℝ (logSpace S) = NumberField.Units.rank K + S.card := by
  have hcard : Fintype.card {w : InfinitePlace K // w ≠ w₀} = NumberField.Units.rank K :=
    (Module.finrank_fintype_fun_eq_card (R := ℝ)).symm.trans (NumberField.Units.finrank_eq_rank K)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_coe, hcard]

open scoped Classical in
/-- **The `S`-unit lattice has rank `r₁ + r₂ - 1 + |S|`.** ⚠ This is a second, independent
computation of that rank: here it is the real dimension of the space the lattice is full in,
while `Set.unit_finrank_numberField` computes it from the class group and Dirichlet's theorem.
The acceptance criteria at the end of the file check that the two agree. -/
theorem finrank_unitLattice (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    finrank ℤ (unitLattice S) = NumberField.Units.rank K + S.card := by
  rw [ZLattice.rank ℝ, finrank_logSpace]

open scoped Classical in
/-- **The `S`-regulator of a number field**, the covolume of the `S`-unit lattice. At `S = ∅` it
is `NumberField.Units.regulator`; see `NumberField.SUnit.regulator_empty`. -/
noncomputable def regulator (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) : ℝ :=
  ZLattice.covolume (unitLattice S)

open scoped Classical in
theorem regulator_pos (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    0 < regulator S :=
  ZLattice.covolume_pos _ _

open scoped Classical in
theorem regulator_ne_zero (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    regulator S ≠ 0 :=
  (regulator_pos S).ne'

/-!
### `S = ∅` is Dirichlet's regulator
-/

open scoped Classical in
/-- At `S = ∅` the `S`-logarithmic space is Dirichlet's, up to the empty summand. ⚠ This
identification is a theorem and not a definitional unfolding; see the implementation notes. -/
noncomputable def emptyEquiv :
    ({w : InfinitePlace K // w ≠ w₀} → ℝ)
      ≃L[ℝ] logSpace (∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun a => Sum.elim a 0
      map_add' := fun a b => by funext i; cases i <;> simp
      map_smul' := fun c a => by funext i; cases i <;> simp
      invFun := fun g w => g (Sum.inl w)
      left_inv := fun a => rfl
      right_inv := fun g => by
        funext i
        cases i with
        | inl w => rfl
        | inr v => exact absurd v.2 (Finset.notMem_empty _) }

open scoped Classical in
@[simp] theorem emptyEquiv_apply (a : {w : InfinitePlace K // w ≠ w₀} → ℝ) :
    emptyEquiv a = Sum.elim a 0 := rfl

open scoped Classical in
theorem measurePreserving_emptyEquiv :
    MeasurePreserving (emptyEquiv (K := K)) volume volume := by
  have h := MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : ({w : InfinitePlace K // w ≠ w₀} ⊕
      ↥(∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))) => ℝ)
    (Equiv.sumEmpty {w : InfinitePlace K // w ≠ w₀}
      ↥(∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))).symm
  have hfun : (emptyEquiv (K := K) : ({w : InfinitePlace K // w ≠ w₀} → ℝ) →
      logSpace (∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))))
      = ⇑(MeasurableEquiv.piCongrLeft
        (fun _ : ({w : InfinitePlace K // w ≠ w₀} ⊕
          ↥(∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))) => ℝ)
        (Equiv.sumEmpty {w : InfinitePlace K // w ≠ w₀}
          ↥(∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))).symm) := by
    funext a i
    rw [MeasurableEquiv.coe_piCongrLeft]
    cases i with
    | inl w =>
      exact (Equiv.piCongrLeft_apply_apply
        (fun _ : ({w : InfinitePlace K // w ≠ w₀} ⊕
          ↥(∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))) => ℝ)
        (Equiv.sumEmpty {w : InfinitePlace K // w ≠ w₀}
          ↥(∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))).symm a w).symm
    | inr v => exact absurd v.2 (Finset.notMem_empty _)
  rw [hfun]
  exact h

open scoped Classical in
/-- Under the identification of the two logarithmic spaces, the `∅`-unit lattice is Dirichlet's
unit lattice. -/
theorem comap_unitLattice_empty :
    ZLattice.comap ℝ (unitLattice (∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))))
        (emptyEquiv (K := K)).toLinearMap
      = NumberField.Units.unitLattice K := by
  ext a
  rw [ZLattice.comap, Submodule.mem_comap]
  change Sum.elim a 0 ∈ unitLattice (∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    ↔ a ∈ NumberField.Units.unitLattice K
  constructor
  · rintro ⟨z, -, hz⟩
    have hall : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        v.valuation K (((Additive.toMul z : ↥((↑(∅ :
          Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
          : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) : Kˣ) : K) = 1 :=
      fun v => (Additive.toMul z).2 v (by simp)
    obtain ⟨u, hu⟩ := Set.mem_unit_empty_iff.mp fun v _ => hall v
    have hz' : (↑(∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
        : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unitOfUnits u = Additive.toMul z :=
      Subtype.ext (Units.ext hu)
    have h := logEmbedding_unitOfUnits
      (S := (∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))) u
    rw [hz'] at h
    refine ⟨Additive.ofMul u, trivial, ?_⟩
    funext w
    have hw := congrFun (h.symm.trans hz) (Sum.inl w)
    rw [Sum.elim_inl, Sum.elim_inl] at hw
    exact hw
  · rintro ⟨u, -, rfl⟩
    refine ⟨Additive.ofMul ((↑(∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
      : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unitOfUnits (Additive.toMul u)),
      trivial, ?_⟩
    exact logEmbedding_unitOfUnits
      (S := (∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))) (Additive.toMul u)

open scoped Classical in
/-- **`S = ∅` recovers Dirichlet's regulator.** -/
theorem regulator_empty :
    regulator (∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
      = NumberField.Units.regulator K := by
  rw [regulator, ← ZLattice.covolume_comap _ _ volume measurePreserving_emptyEquiv,
    comap_unitLattice_empty]
  rfl

/-!
### Acceptance criteria
-/

section Examples

open scoped Classical in
/-- **The two computations of the rank agree.** `NumberField.SUnit.finrank_unitLattice` reads the
rank off the real dimension of the space the lattice fills; `Set.unit_finrank_numberField` reads
it off the class group and Dirichlet's theorem. Neither proof uses the other. -/
example (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    finrank ℤ (unitLattice S)
      = finrank ℤ (Additive ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) := by
  rw [finrank_unitLattice, Set.unit_finrank_numberField _ S.finite_toSet]
  congr 1
  simp

open scoped Classical in
/-- **Conformance with Layer 6.1 and with Mathlib.** At `S = ∅` the `S`-regulator is Dirichlet's
regulator. -/
example : regulator (∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    = NumberField.Units.regulator K := regulator_empty

open scoped Classical in
/-- **Acceptance test: the comparison is two-sided and its two halves are compatible.** Both
bounds hold at once, so the height and the embedding of an `S`-unit are comparable in both
directions. -/
example (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    ‖logEmbedding S (Additive.ofMul x)‖ ≤ 2 * logHeight₁ ((x : Kˣ) : K) ∧
      logHeight₁ ((x : Kˣ) : K)
        ≤ (Fintype.card ({w : InfinitePlace K // w ≠ w₀} ⊕ ↥S) : ℝ)
            * ‖logEmbedding S (Additive.ofMul x)‖ :=
  ⟨norm_logEmbedding_le_two_mul_logHeight₁ x, logHeight₁_le_card_mul_norm_logEmbedding x⟩

/-- **Rejection test: the `S`-unit hypothesis is load-bearing in the product formula.** Layer
6.4's height display asks only that `x` be an `S`-integer, and `2` is an `∅`-integer; but the
additive identity `NumberField.SUnit.sum_mult_mul_log_add_sum_log` fails for it, the left-hand
side being `[K : ℚ] · log 2`. What the display can absorb into a `max (·) 1` the product formula
cannot. -/
example : (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w ((2 : ℚ) : K)))
    + ∑ v ∈ (∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))),
        Real.log (FinitePlace.mk v ((2 : ℚ) : K)) ≠ 0 := by
  have hd : 0 < finrank ℚ K := Module.finrank_pos
  have htwo : ∀ w : InfinitePlace K, w ((2 : ℚ) : K) = 2 := fun w => by
    rw [InfinitePlace.map_ratCast, ← Rat.norm_cast_real]
    push_cast
    rw [Real.norm_eq_abs]
    norm_num
  have hsum : (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w ((2 : ℚ) : K)))
      = (finrank ℚ K : ℝ) * Real.log 2 := by
    calc (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w ((2 : ℚ) : K)))
        = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log 2 :=
          Finset.sum_congr rfl fun w _ => by rw [htwo w]
      _ = (∑ w : InfinitePlace K, (w.mult : ℝ)) * Real.log 2 := by rw [Finset.sum_mul]
      _ = (finrank ℚ K : ℝ) * Real.log 2 := by
          rw [← Nat.cast_sum, ← totalWeight_eq_sum_mult, totalWeight_eq_finrank]
  rw [Finset.sum_empty, add_zero, hsum]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (Real.log_ne_zero_of_pos_of_ne_one
    (by norm_num) (by norm_num))

end Examples

end NumberField.SUnit

end
end Upstream75

-- Upstream file DiophantineApproximation/SIntegerLocalization.lean
section Upstream76
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.





/-!
# The `S`-integers of a number field are a localization, and are principal for large `S`

Let `K` be a number field and `S` a finite set of finite places, carried as Mathlib carries it, as
a set of height-one primes of `𝓞 K`. Mathlib defines the `S`-integers `S.integer K` by the adic
valuations away from `S` and proves nothing about the ring they form. This file identifies that
ring: it is the localization of `𝓞 K` at the multiplicative set of elements *supported in `S`*,

```text
S.integerSubmonoid = {a : 𝓞 K | a ≠ 0 ∧ ∀ v ∉ S, a ∉ v},
```

hence a Dedekind domain; and it proves Bombieri–Gubler's Proposition 5.3.6, that **every finite
`S` is contained in a finite `S'` for which `S'.integer K` is a principal ideal domain**.

Both rest on the same one-line consequence of the finiteness of the class group that
`ArithmeticHeights/SUnitTheorem.lean` isolates — `NumberField.exists_mem_asIdeal_iff_eq`, a
nonzero algebraic integer lying in a given prime and in no other. It supplies the denominators
that make `S.integer K` a localization, and, applied to a representative of each ideal class, the
finitely many extra places that kill the class group.

## Main definitions

* `Set.integerSubmonoid`: the multiplicative set of elements of `𝓞 K` supported in `S`, i.e. the
  nonzero elements lying in no prime outside `S`.

## Main results

* `NumberField.isLocalization_integer`: for finite `S`, `S.integer K` is the localization of
  `𝓞 K` at `S.integerSubmonoid`.
* `NumberField.isDedekindDomain_integer`: hence a Dedekind domain.
* `NumberField.exists_finite_superset_isPrincipalIdealRing`: **Bombieri–Gubler, Proposition
  5.3.6.** Every finite `S` is contained in a finite `S'` with `S'.integer K` a principal ideal
  domain.
* `NumberField.exists_mem_integerSubmonoid`: the surjectivity half of the localization, stated on
  its own because it is what clears denominators: an element of `K` integral away from `S` becomes
  an algebraic integer after multiplication by an element supported in `S`.

## Implementation notes

⚠ **The exponents are chosen place by place, and the arithmetic is done in `ℤ`.** For `z` integral
away from `S` the denominator produced by `NumberField.exists_mem_integerSubmonoid` is
`∏_{v ∈ S} π_v ^ k_v` with `π_v` the element supported at `v` alone and `k_v` large enough to
absorb the pole of `z` at `v`. Comparing `k_v` with that pole is an inequality in `ℤᵐ⁰`, which is
awkward; the file therefore moves to `Kˣ` and to
`IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero`, whose values lie in `Multiplicative ℤ`, so
that every comparison becomes linear arithmetic over `ℤ` and `omega` closes it. ⚠ That
normalisation is Mathlib's and is the *negative* of the usual order: an element of `𝓞 K` has
non-positive value and a uniformizer has value `-1`.

⚠ **The principal ideal theorem uses no Dedekind theory of `S'.integer K`.** Only three things
enter: an ideal of a localization is the extension of its contraction
(`IsLocalization.map_under`); the extension of an ideal containing an element of the multiplicative
set is the unit ideal; and, for each ideal class of `𝓞 K`, a representative `I` whose product with
a suitable ideal is principal. Choosing one representative per class and enlarging `S` by the
finitely many primes containing a chosen nonzero element of each makes every one of those
representatives extend to the unit ideal, and the contraction of an arbitrary ideal then becomes
principal after multiplication by one of them. `NumberField.isDedekindDomain_integer` is proved
because consumers will want it, not because the argument needs it.

⚠ **No power of an ideal is taken, and the class number never appears.** The usual proof of
Proposition 5.3.6 factors a representative ideal into primes and adjoins those primes. Here it is
enough to adjoin the primes containing *one* nonzero element of the representative — the set
`{w | g ∈ w}` is finite by `Ideal.finite_factors` — because `g ∈ I` already forces the extension
of `I` to be everything.

⚠ **`S` must be finite for the localization, and is not needed for the primitive-multiple
statement.** Finiteness is used exactly once, to form the finite product of denominators; the
theorem `NumberField.exists_finite_superset_isPrincipalIdealRing` then produces a finite `S'`
because a finite union of finite sets is finite.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Proposition 5.3.6, where the `S`-integers are enlarged to a principal ideal domain, and §1.5.10,
where the `S`-integers are introduced.

This is Layer 0.3 of the `DiophantineApproximation` roadmap.
-/

section

open IsDedekindDomain
open scoped nonZeroDivisors

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))

/-!
### The multiplicative set of elements supported in `S`
-/

/-- **The elements of `𝓞 K` supported in `S`**: the nonzero algebraic integers lying in no prime
outside `S`. These are exactly the elements of `𝓞 K` that become units in the `S`-integers, and
`S.integer K` is the localization of `𝓞 K` at them. -/
def _root_.Set.integerSubmonoid : Submonoid (𝓞 K) where
  carrier := {a | a ≠ 0 ∧ ∀ v ∉ S, a ∉ v.asIdeal}
  mul_mem' := by
    rintro a b ⟨ha0, ha⟩ ⟨hb0, hb⟩
    exact ⟨mul_ne_zero ha0 hb0, fun v hv hmem ↦
      (v.isPrime.mem_or_mem hmem).elim (ha v hv) (hb v hv)⟩
  one_mem' := ⟨one_ne_zero, fun v _ h ↦ v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)⟩

theorem _root_.Set.mem_integerSubmonoid {a : 𝓞 K} :
    a ∈ S.integerSubmonoid ↔ a ≠ 0 ∧ ∀ v ∉ S, a ∉ v.asIdeal := Iff.rfl

theorem _root_.Set.integerSubmonoid_le_nonZeroDivisors : S.integerSubmonoid ≤ (𝓞 K)⁰ :=
  fun _ ha ↦ mem_nonZeroDivisors_of_ne_zero ha.1

/-!
### The additive form of the adic valuation

Mathlib's `IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero` takes values in
`Multiplicative ℤ`, so that `Multiplicative.toAdd` of it is an ordinary integer. Every comparison
in the denominator construction below is then linear arithmetic. ⚠ The sign is Mathlib's: an
algebraic integer has non-positive value.
-/

variable {S}

/-- The additive `v`-adic valuation of a nonzero element of `K`, in Mathlib's normalisation: an
algebraic integer has non-positive value and a uniformizer has value `-1`. -/
private noncomputable def ord (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) : ℤ :=
  Multiplicative.toAdd (v.valuationOfNeZero x)

private theorem ord_mul (v : HeightOneSpectrum (𝓞 K)) (x y : Kˣ) :
    ord v (x * y) = ord v x + ord v y := by
  simp only [ord, map_mul]
  rfl

private theorem ord_pow (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) (n : ℕ) :
    ord v (x ^ n) = n * ord v x := by
  simp only [ord, map_pow]
  simp

private theorem valuation_le_one_iff_ord (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) :
    v.valuation K (x : K) ≤ 1 ↔ ord v x ≤ 0 := by
  rw [← v.valuationOfNeZero_eq x, ← WithZero.coe_one, WithZero.coe_le_coe]
  rfl

private theorem valuation_eq_one_iff_ord (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) :
    v.valuation K (x : K) = 1 ↔ ord v x = 0 := by
  rw [← v.valuationOfNeZero_eq x, ← WithZero.coe_one, WithZero.coe_inj]
  rfl

private theorem valuation_lt_one_iff_ord (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) :
    v.valuation K (x : K) < 1 ↔ ord v x < 0 := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, valuation_le_one_iff_ord,
    ne_eq, ne_eq, valuation_eq_one_iff_ord]

/-!
### Clearing denominators
-/

variable (S)

/-- **An element of `K` integral away from `S` becomes an algebraic integer after multiplication
by an element supported in `S`.** This is the surjectivity half of
`NumberField.isLocalization_integer`, and the only place the finiteness of `S` is used. -/
theorem exists_mem_integerSubmonoid (hS : S.Finite) {z : K} (hz : ∀ v ∉ S, v.valuation K z ≤ 1) :
    ∃ m : 𝓞 K, m ∈ S.integerSubmonoid ∧
      ∃ a : 𝓞 K, z * algebraMap (𝓞 K) K m = algebraMap (𝓞 K) K a := by
  classical
  rcases eq_or_ne z 0 with rfl | hz0
  · exact ⟨1, one_mem _, 0, by simp⟩
  choose π hπ0 hπ using exists_mem_asIdeal_iff_eq (K := K)
  have hπK : ∀ v, algebraMap (𝓞 K) K (π v) ≠ 0 := fun v ↦ by
    simpa using (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr (hπ0 v)
  set T := hS.toFinset with hT
  set k : HeightOneSpectrum (𝓞 K) → ℕ := fun v ↦ (ord v (Units.mk0 z hz0)).toNat with hk
  set m : 𝓞 K := ∏ v ∈ T, π v ^ k v with hm
  have hprod : ∀ (U : Finset (HeightOneSpectrum (𝓞 K))) (w : HeightOneSpectrum (𝓞 K)),
      w ∉ U → (∏ v ∈ U, π v ^ k v) ∉ w.asIdeal := by
    intro U w hw
    have : (∏ v ∈ U, π v ^ k v) ∈ Ideal.primeCompl w.asIdeal :=
      Submonoid.prod_mem _ fun v hv ↦
        pow_mem (show π v ∉ w.asIdeal from fun h ↦ hw ((hπ v w).mp h ▸ hv)) _
    exact this
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero _ (hπ0 v)
  have hmS : ∀ w ∉ S, m ∉ w.asIdeal := fun w hw ↦ hprod T w (by simpa [hT] using hw)
  refine ⟨m, ⟨hm0, hmS⟩, ?_⟩
  have hint : ∀ w : HeightOneSpectrum (𝓞 K),
      w.valuation K (z * algebraMap (𝓞 K) K m) ≤ 1 := fun w ↦ ?_
  · obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K
      (z * algebraMap (𝓞 K) K m) hint
    exact ⟨a, ha.symm⟩
  by_cases hwS : w ∈ S
  · have hwT : w ∈ T := by simpa [hT] using hwS
    set m' : 𝓞 K := ∏ v ∈ T.erase w, π v ^ k v with hm'
    have hm'mem : m' ∉ w.asIdeal := hprod _ w (Finset.notMem_erase w T)
    have hm'0 : m' ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero _ (hπ0 v)
    have hm'K : algebraMap (𝓞 K) K m' ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr hm'0
    have hsplit : π w ^ k w * m' = m := Finset.mul_prod_erase T (fun v ↦ π v ^ k v) hwT
    set uz := Units.mk0 z hz0
    set up := Units.mk0 (algebraMap (𝓞 K) K (π w)) (hπK w)
    set um' := Units.mk0 (algebraMap (𝓞 K) K m') hm'K
    have hcast : z * algebraMap (𝓞 K) K m = ((uz * up ^ k w * um' : Kˣ) : K) := by
      rw [← hsplit]
      push_cast [Units.val_mul, Units.val_pow_eq_pow_val]
      simp only [uz, up, um', Units.val_mk0]
      ring
    rw [hcast, valuation_le_one_iff_ord, ord_mul, ord_mul, ord_pow]
    have hup : ord w up ≤ -1 := by
      have h1 : w.valuation K ((up : Kˣ) : K) < 1 := by
        simp only [up, Units.val_mk0]
        exact (HeightOneSpectrum.valuation_lt_one_iff_mem (K := K) w (π w)).mpr ((hπ w w).mpr rfl)
      rw [valuation_lt_one_iff_ord] at h1
      omega
    have hum' : ord w um' = 0 := by
      rw [← valuation_eq_one_iff_ord]
      simpa [um'] using (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K) w).mpr hm'mem
    have hkz : ord w uz ≤ (k w : ℤ) := by
      simp only [hk, uz]
      exact Int.self_le_toNat _
    have := mul_le_mul_of_nonneg_left hup (Int.natCast_nonneg (k w))
    omega
  · rw [map_mul, (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K) w).mpr (hmS w hwS),
      mul_one]
    exact hz w hwS

/-!
### The `S`-integers as a localization
-/

theorem coe_algebraMap_integer (a : 𝓞 K) :
    ((algebraMap (𝓞 K) ↥(S.integer K) a : ↥(S.integer K)) : K) = algebraMap (𝓞 K) K a := rfl

/-- **An element supported in `S` is a unit of the `S`-integers.** -/
theorem isUnit_algebraMap_integer {a : 𝓞 K} (ha : a ∈ S.integerSubmonoid) :
    IsUnit (algebraMap (𝓞 K) ↥(S.integer K) a) := by
  have h0 : algebraMap (𝓞 K) K a ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr ha.1
  have hinv : (algebraMap (𝓞 K) K a)⁻¹ ∈ S.integer K := fun v hv ↦ by
    rw [map_inv₀, (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K) v).mpr (ha.2 v hv),
      inv_one]
  exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (by
    simpa [coe_algebraMap_integer] using mul_inv_cancel₀ h0))

/-- **The `S`-integers are the localization of `𝓞 K` at the elements supported in `S`.** -/
theorem isLocalization_integer (hS : S.Finite) :
    IsLocalization S.integerSubmonoid ↥(S.integer K) := by
  refine (_root_.isLocalization_iff _ _).mpr ⟨fun m ↦ isUnit_algebraMap_integer S m.2, fun z ↦ ?_,
    ?_⟩
  · obtain ⟨m, hm, a, ha⟩ := exists_mem_integerSubmonoid S hS (z := (z : K)) z.2
    exact ⟨⟨a, ⟨m, hm⟩⟩, Subtype.ext (by simpa [coe_algebraMap_integer] using ha)⟩
  · intro x y h
    refine ⟨1, congrArg _ (FaithfulSMul.algebraMap_injective (𝓞 K) K ?_)⟩
    simpa [coe_algebraMap_integer] using congrArg (fun t : ↥(S.integer K) ↦ (t : K)) h

/-- **The `S`-integers are a Dedekind domain**, being a localization of one. -/
theorem isDedekindDomain_integer (hS : S.Finite) : IsDedekindDomain ↥(S.integer K) :=
  haveI := isLocalization_integer S hS
  IsLocalization.isDedekindDomain (𝓞 K) S.integerSubmonoid_le_nonZeroDivisors _

/-!
### Enlarging `S` to make the `S`-integers principal
-/

/-- Only finitely many primes contain a given nonzero algebraic integer. This is
`Ideal.finite_factors` for a principal ideal. -/
theorem finite_setOf_mem_asIdeal {g : 𝓞 K} (hg : g ≠ 0) :
    {w : HeightOneSpectrum (𝓞 K) | g ∈ w.asIdeal}.Finite := by
  have h : {w : HeightOneSpectrum (𝓞 K) | g ∈ w.asIdeal}
      = {w : HeightOneSpectrum (𝓞 K) | w.asIdeal ∣ Ideal.span {g}} := by
    ext w
    simp only [Set.mem_ofPred_eq, Ideal.dvd_span_singleton]
  rw [h]
  exact Ideal.finite_factors (by simpa using hg)

/-- **Bombieri–Gubler, Proposition 5.3.6.** Every finite set of finite places of a number field is
contained in a finite set for which the ring of `S`-integers is a principal ideal domain. The
extra places are the primes containing a chosen nonzero element of a chosen representative of each
ideal class, finitely many because the class group is finite. -/
theorem exists_finite_superset_isPrincipalIdealRing (S : Set (HeightOneSpectrum (𝓞 K)))
    (hS : S.Finite) :
    ∃ S' : Set (HeightOneSpectrum (𝓞 K)), S ⊆ S' ∧ S'.Finite ∧
      IsPrincipalIdealRing ↥(S'.integer K) := by
  classical
  choose I hI using (ClassGroup.mk0_surjective (R := 𝓞 K))
  have hIne : ∀ c : ClassGroup (𝓞 K), (I c : Ideal (𝓞 K)) ≠ ⊥ := fun c ↦
    nonZeroDivisors.ne_zero (I c).2
  choose g hgmem hgne using fun c : ClassGroup (𝓞 K) ↦
    Submodule.exists_mem_ne_zero_of_ne_bot (p := (I c : Ideal (𝓞 K))) (hIne c)
  set T : Set (HeightOneSpectrum (𝓞 K)) :=
    ⋃ c : ClassGroup (𝓞 K), {w | g c ∈ w.asIdeal} with hT
  have hTfin : T.Finite := Set.finite_iUnion fun c ↦ finite_setOf_mem_asIdeal (hgne c)
  set S' : Set (HeightOneSpectrum (𝓞 K)) := S ∪ T with hS'def
  have hS'fin : S'.Finite := hS.union hTfin
  refine ⟨S', Set.subset_union_left, hS'fin, ?_⟩
  have := isLocalization_integer S' hS'fin
  set f := algebraMap (𝓞 K) ↥(S'.integer K) with hf
  have hgM : ∀ c, g c ∈ S'.integerSubmonoid := fun c ↦
    ⟨hgne c, fun w hw hmem ↦ hw (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨c, hmem⟩))⟩
  have hmapI : ∀ c, Ideal.map f (I c : Ideal (𝓞 K)) = ⊤ := fun c ↦
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem f (hgmem c))
      (isUnit_algebraMap_integer S' (hgM c))
  constructor
  intro 𝔞
  rcases eq_or_ne 𝔞 ⊥ with rfl | h𝔞
  · exact ⟨0, by simp⟩
  obtain ⟨z, hz𝔞, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := 𝔞) h𝔞
  obtain ⟨⟨a, m⟩, hzm⟩ := IsLocalization.surj (M := S'.integerSubmonoid) z
  set J := 𝔞.under (𝓞 K) with hJdef
  have haJ : a ∈ J := by
    rw [hJdef, Ideal.mem_under, ← hzm]
    exact Ideal.mul_mem_right _ _ hz𝔞
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at hzm
    exact hz0 ((mul_eq_zero.mp hzm).resolve_right
      (IsUnit.ne_zero (IsLocalization.map_units ↥(S'.integer K) m)))
  have hJne : J ≠ ⊥ := fun h ↦ ha0 (by simpa [h] using haJ)
  have hJmem : J ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hJne
  set c := (ClassGroup.mk0 (⟨J, hJmem⟩ : (Ideal (𝓞 K))⁰))⁻¹ with hc
  have hprin : (J * (I c : Ideal (𝓞 K))).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (Submonoid.mul_mem _ hJmem (I c).2)]
    have he : (⟨J * (I c : Ideal (𝓞 K)), Submonoid.mul_mem _ hJmem (I c).2⟩ :
        (Ideal (𝓞 K))⁰) = (⟨J, hJmem⟩ : (Ideal (𝓞 K))⁰) * I c := rfl
    rw [he, map_mul, hI c, hc, mul_inv_cancel]
  obtain ⟨b, hb⟩ := hprin
  refine ⟨⟨f b, ?_⟩⟩
  calc 𝔞 = Ideal.map f J := (IsLocalization.map_under (M := S'.integerSubmonoid) _ 𝔞).symm
    _ = Ideal.map f J * ⊤ := (Ideal.mul_top _).symm
    _ = Ideal.map f J * Ideal.map f (I c : Ideal (𝓞 K)) := by rw [hmapI c]
    _ = Ideal.map f (J * (I c : Ideal (𝓞 K))) := (Ideal.map_mul f _ _).symm
    _ = Ideal.map f (Ideal.span {b}) := by rw [hb]
    _ = _ := by rw [Ideal.map_span, Set.image_singleton]

/-! ### Acceptance criteria -/

/-- **Conformance with `IsDedekindDomain.integer_univ`.** At `S = univ` the `S`-integers are all
of `K` and the multiplicative set is every nonzero element of `𝓞 K`, so the localization
statement is `K = Frac (𝓞 K)`. -/
example : (Set.univ : Set (HeightOneSpectrum (𝓞 K))).integerSubmonoid = (𝓞 K)⁰ := by
  ext a
  simp [Set.mem_integerSubmonoid]

/-- **Rejection test: `a ≠ 0` in `Set.integerSubmonoid` is not implied by the rest.** As soon as
some prime lies outside `S` the condition `∀ v ∉ S, a ∉ v` forces `a ≠ 0`; at `S = univ` it is
vacuous, so without the nonvanishing clause the carrier would contain `0` and the localization at
it would be the zero ring, not `K`. -/
example (v₀ : HeightOneSpectrum (𝓞 K)) (hv₀ : v₀ ∉ S) {a : 𝓞 K} (h : ∀ v ∉ S, a ∉ v.asIdeal) :
    a ≠ 0 := fun h0 ↦ h v₀ hv₀ (h0 ▸ Submodule.zero_mem _)

example : ∀ v ∉ (Set.univ : Set (HeightOneSpectrum (𝓞 K))), (0 : 𝓞 K) ∉ v.asIdeal :=
  fun v hv ↦ absurd (Set.mem_univ v) hv

/-- **Conformance with Layer 6.1 of `ArithmeticHeights`: a unit of `𝓞 K` is supported in every
`S`, including the empty one.** So `∅.integerSubmonoid` is the units, and `∅.integer K = ⊥` is
already its own localization. -/
example (u : (𝓞 K)ˣ) : (u : 𝓞 K) ∈ (∅ : Set (HeightOneSpectrum (𝓞 K))).integerSubmonoid :=
  ⟨u.ne_zero, fun v _ hmem ↦ v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem u.isUnit)⟩

/-- **Conformance: the localization statement instantiates at `S = ∅`.** -/
example : IsLocalization (∅ : Set (HeightOneSpectrum (𝓞 K))).integerSubmonoid
    ↥((∅ : Set (HeightOneSpectrum (𝓞 K))).integer K) :=
  isLocalization_integer _ Set.finite_empty

end NumberField

end
end Upstream76

-- Upstream file DiophantineApproximation/SAdicHeight.lean
section Upstream77
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.



/-!
# Where the height of an `S`-integral point lives, and primitive points

Let `K` be a number field and `S` a finite set of finite places, carried as a `Finset` of
height-one primes of `𝓞 K`. For a nonzero tuple `x : ι → K` whose coordinates are `S`-integers,
every local factor of the height away from `S` is at most `1`, so

```text
mulHeight x ≤ (∏_{v | ∞} (⨆ i, v (x i)) ^ mult v) * ∏_{v ∈ S} ⨆ i, |x i|_v,
```

and the two sides are equal exactly when no local factor is lost — which happens as soon as the
coordinates generate the unit ideal of the ring of `S`-integers. Such tuples are called
**`S`-primitive**, and `DiophantineApproximation/SIntegerLocalization.lean` makes them abundant:
once `S` has been enlarged so that `S.integer K` is a principal ideal domain, *every* nonzero
tuple has an `S`-primitive scalar multiple, and the height of an arbitrary point of `Kⁿ⁺¹` is
therefore computed by the places of that enlarged `S` alone.

This is the height bookkeeping Bombieri–Gubler's Theorem 7.2.6 — the affine Subspace Theorem for
`S`-integral points — runs on, and the file closes with the `S`-product formula in multiplicative
form.

## Main definitions

* `Set.IsPrimitive`: a tuple of `S`-integers whose coordinates generate the unit ideal of
  `S.integer K`, stated as `1 ∈ Submodule.span ↥(S.integer K) (Set.range x)`.

## Main results

* `NumberField.mulHeight_le_prod_of_forall_mem_integer`: the display above.
* `NumberField.mulHeight_eq_prod_of_isPrimitive`: it is an equality for an `S`-primitive tuple.
* `NumberField.exists_isPrimitive_mul`: over a principal `S.integer K` every nonzero tuple has an
  `S`-primitive scalar multiple.
* `NumberField.exists_finset_superset_forall_exists_mulHeight_eq`: the two combined — every finite
  `S` is contained in a finite `S'` such that the height of *every* nonzero tuple is, after one
  scaling, the product of the local sup norms over the infinite places and `S'`.
* `NumberField.prod_apply_eq_one_of_mem_unit`: the `S`-product formula for an `S`-unit, in
  multiplicative form.
* `NumberField.FinitePlace.hasFiniteMulSupport_iSup`: the local sup norms of a nonzero tuple are
  `1` at all but finitely many finite places. Mathlib proves this for `AdmissibleAbsValues` but
  keeps it `private`.

## Implementation notes

⚠ **The membership dictionary this layer is stated in is `ArithmeticHeights` 6.4 and is not
restated.** `Set.mem_integer_iff_finitePlace`, `Set.mem_unit_iff_finitePlace` and
`NumberField.FinitePlace.mk_apply_le_one_iff` already say `x ∈ S.integer K ↔ ∀ v ∉ S, |x|_v ≤ 1`
and its `S`-unit counterpart; this file consumes them.

⚠ **Only one direction of "primitive ⇔ full local factors" is proved, and it is the cheap one.**
That an `S`-primitive tuple has `⨆ i, |x i|_v = 1` at every `v ∉ S` is the ultrametric inequality
applied to `1 = ∑ c i x i`: the value of a nonarchimedean absolute value on a sum is at most the
largest value on a summand, and each `|c i|_v ≤ 1`. The converse — full local factors imply
primitivity — is a statement about the maximal ideals of `S.integer K` and needs the localization
of `DiophantineApproximation/SIntegerLocalization.lean` together with the order isomorphism on
primes; it has no consumer here and is not proved.

⚠ **The primitive multiple is produced over a principal `S.integer K` by a one-line module
argument, not by ideal factorization.** Clear denominators so that the coordinates lie in
`R = S.integer K`; the ideal they generate is `R ∙ g` for some `g ≠ 0`; then `g⁻¹ x` has
coordinates in `R` because each `x i` is a multiple of `g`, and its coordinates generate the unit
ideal because `g` is a combination of the `x i`. No finiteness of `S` is used.

⚠ **The finite mulSupport of `v ↦ ⨆ i, v (x i)` has to be reproved.** Mathlib's
`Height.hasFiniteMulSupport_iSup_nonarchAbsVal` is exactly this statement for a field with
`AdmissibleAbsValues`, but it is `private`, and `HasFiniteMulSupport.iSup` needs *every*
coordinate nonzero. The proof here bounds the support by the union over the nonzero coordinates:
if `|x i|_v = 1` for every nonzero coordinate then the supremum is `1`, the zero coordinates
contributing `0`.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
§1.5.10 and Theorem 7.2.6, where the height of an `S`-integral point is expressed through the
places of `S` and the point is normalised to be primitive.

This is Layer 0.3 of the `DiophantineApproximation` roadmap.
-/

section

open Height IsDedekindDomain
open scoped nonZeroDivisors

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι]

/-!
### The local sup norms of a nonzero tuple
-/

/-- **The local sup norm of a nonzero tuple is `1` at all but finitely many finite places.**
Mathlib proves the same statement for a field with `AdmissibleAbsValues`, but keeps it `private`,
and its `HasFiniteMulSupport.iSup` asks for every coordinate to be nonzero. -/
theorem FinitePlace.hasFiniteMulSupport_iSup {x : ι → K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport fun v : FinitePlace K ↦ ⨆ i, v (x i) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  refine Set.Finite.subset (Set.Finite.biUnion (s := {i | x i ≠ 0}) (Set.toFinite _)
    (fun i hi ↦ FinitePlace.hasFiniteMulSupport (K := K) hi)) ?_
  intro v hv
  by_contra hcon
  simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hcon
  refine hv (le_antisymm (Real.iSup_le (fun i ↦ ?_) zero_le_one) ?_)
  · rcases eq_or_ne (x i) 0 with h | h
    · simp [h]
    · exact le_of_eq (hcon i h)
  · exact Finite.le_ciSup_of_le i₀ (le_of_eq (hcon i₀ hi₀).symm)

variable (S : Finset (HeightOneSpectrum (𝓞 K)))

omit [Finite ι] in
/-- The finite part of the height, read on height-one primes rather than on finite places. -/
theorem finprod_iSup_eq {x : ι → K} :
    ∏ᶠ v : FinitePlace K, (⨆ i, v (x i))
      = ∏ᶠ v : HeightOneSpectrum (𝓞 K), ⨆ i, FinitePlace.mk v (x i) := by
  rw [← finprod_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm]
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, ← FinitePlace.mk_apply]

/-- `NumberField.FinitePlace.hasFiniteMulSupport_iSup` read on height-one primes. -/
theorem hasFiniteMulSupport_iSup_mk {x : ι → K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport
      fun v : HeightOneSpectrum (𝓞 K) ↦ ⨆ i, FinitePlace.mk v (x i) := by
  have h := FinitePlace.hasFiniteMulSupport_iSup (K := K) hx
  refine Set.Finite.subset (h.preimage
    (FinitePlace.equivHeightOneSpectrum (K := K)).symm.injective.injOn) fun v hv ↦ ?_
  simp only [Set.mem_preimage, Function.mem_mulSupport] at hv ⊢
  simpa only [FinitePlace.equivHeightOneSpectrum_symm_apply, ← FinitePlace.mk_apply] using hv

omit [Finite ι] in
/-- The local sup norm of a tuple of `S`-integers is at most `1` away from `S`. -/
theorem iSup_mk_le_one {x : ι → K} (hxS : ∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    (⨆ i, FinitePlace.mk v (x i)) ≤ 1 :=
  Real.iSup_le (fun i ↦ (FinitePlace.mk_apply_le_one_iff v (x i)).mpr (hxS i v (by simpa using hv)))
    zero_le_one

/-- The finite part of the height of an `S`-integral tuple is at most its part over `S`. -/
theorem finprod_iSup_le_prod {x : ι → K} (hx : x ≠ 0)
    (hxS : ∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) :
    ∏ᶠ v : FinitePlace K, (⨆ i, v (x i)) ≤ ∏ v ∈ S, ⨆ i, FinitePlace.mk v (x i) := by
  classical
  rw [finprod_iSup_eq]
  set F : HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦ ⨆ i, FinitePlace.mk v (x i) with hF
  set G : HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦ if v ∈ S then F v else 1 with hG
  have hF0 : ∀ v, 0 ≤ F v := fun v ↦ Real.iSup_nonneg fun i ↦ AbsoluteValue.nonneg _ _
  have hGv : ∀ v, G v = if v ∈ S then F v else 1 := fun _ ↦ rfl
  have hGsupp : Function.mulSupport G ⊆ (S : Set (HeightOneSpectrum (𝓞 K))) := by
    intro v hv
    by_contra hvS
    have hvS' : v ∉ S := by simpa using hvS
    exact hv (by rw [hGv]; simp [hvS'])
  have hGfin : Function.HasFiniteMulSupport G := (S.finite_toSet).subset hGsupp
  have hFG : F ≤ G := fun v ↦ by
    rw [hGv]
    split_ifs with hv
    · exact le_rfl
    · exact iSup_mk_le_one S hxS hv
  calc ∏ᶠ v, F v ≤ ∏ᶠ v, G v :=
        finprod_le_finprod₀ (hasFiniteMulSupport_iSup_mk hx) hF0 hGfin hFG
    _ = ∏ v ∈ S, G v := finprod_eq_finsetProd_of_mulSupport_subset G (by simpa using hGsupp)
    _ = ∏ v ∈ S, F v := Finset.prod_congr rfl fun v hv ↦ by rw [hGv]; simp [hv]

/-- **The height of an `S`-integral tuple is carried by the infinite places and `S`**, as an
inequality. Bombieri–Gubler, Theorem 7.2.6, first half. -/
theorem mulHeight_le_prod_of_forall_mem_integer {x : ι → K} (hx : x ≠ 0)
    (hxS : ∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) :
    mulHeight x ≤ (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
      * ∏ v ∈ S, ⨆ i, FinitePlace.mk v (x i) := by
  rw [NumberField.mulHeight_eq hx]
  refine mul_le_mul_of_nonneg_left (finprod_iSup_le_prod S hx hxS) ?_
  exact Finset.prod_nonneg fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg _ _) _

/-!
### Primitive tuples
-/

omit [Finite ι] in
/-- **An `S`-primitive tuple**: a tuple of `S`-integers whose coordinates generate the unit ideal
of the ring of `S`-integers. Since the coordinates lie in `S.integer K`, the submodule they span
is contained in it, so the condition `1 ∈ span` says exactly that the span is all of
`S.integer K`. -/
def _root_.Set.IsPrimitive (S : Set (HeightOneSpectrum (𝓞 K))) (x : ι → K) : Prop :=
  (∀ i, x i ∈ S.integer K) ∧ (1 : K) ∈ Submodule.span ↥(S.integer K) (Set.range x)

omit [Finite ι] in
/-- `Set.IsPrimitive` written out as a linear combination, which is the form every proof uses. -/
theorem _root_.Set.isPrimitive_iff [Fintype ι] (S : Set (HeightOneSpectrum (𝓞 K))) (x : ι → K) :
    S.IsPrimitive x ↔ (∀ i, x i ∈ S.integer K) ∧
      ∃ c : ι → K, (∀ i, c i ∈ S.integer K) ∧ ∑ i, c i * x i = 1 := by
  refine and_congr_right fun _ ↦ ?_
  rw [Submodule.mem_span_range_iff_exists_fun ↥(S.integer K)]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun i ↦ (c i : K), fun i ↦ (c i).2, by simpa [Algebra.smul_def] using hc⟩
  · rintro ⟨c, hcmem, hc⟩
    exact ⟨fun i ↦ ⟨c i, hcmem i⟩, by simpa [Algebra.smul_def] using hc⟩

omit [Finite ι] in
theorem _root_.Set.IsPrimitive.ne_zero {S : Set (HeightOneSpectrum (𝓞 K))} {x : ι → K}
    (h : S.IsPrimitive x) : x ≠ 0 := by
  rintro rfl
  have hle : Submodule.span ↥(S.integer K) (Set.range (0 : ι → K)) ≤ ⊥ :=
    Submodule.span_le.mpr (by rintro y ⟨i, rfl⟩; simp)
  simpa using hle h.2

/-- **An `S`-primitive tuple loses no local factor away from `S`.** The ultrametric inequality
applied to `1 = ∑ c i x i`, the coefficients being `S`-integers. -/
theorem iSup_mk_eq_one_of_isPrimitive {x : ι → K}
    (hprim : (S : Set (HeightOneSpectrum (𝓞 K))).IsPrimitive x)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    (⨆ i, FinitePlace.mk v (x i)) = 1 := by
  let _i : Fintype ι := Fintype.ofFinite ι
  obtain ⟨hxS, c, hcS, hc⟩ := (Set.isPrimitive_iff _ x).mp hprim
  have hι : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    simp at hc
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  refine le_antisymm (iSup_mk_le_one S hxS hv) ?_
  have hna : IsNonarchimedean (FinitePlace.mk v : K → ℝ) := map_add_le_max _
  have h1 : (1 : ℝ) = FinitePlace.mk v (∑ i, c i * x i) := by rw [hc, map_one]
  obtain ⟨i, -, hi⟩ := hna.finset_image_add_of_nonempty (g := fun i ↦ c i * x i) hne
  rw [← h1] at hi
  refine hi.trans ?_
  rw [map_mul]
  refine le_trans (mul_le_of_le_one_left (apply_nonneg _ _)
    ((FinitePlace.mk_apply_le_one_iff v (c i)).mpr (hcS i v (by simpa using hv)))) ?_
  exact Finite.le_ciSup_of_le i le_rfl

/-- **The height of an `S`-primitive tuple is the product of the local sup norms over the infinite
places and `S`.** Bombieri–Gubler, Theorem 7.2.6, second half. -/
theorem mulHeight_eq_prod_of_isPrimitive {x : ι → K}
    (hprim : (S : Set (HeightOneSpectrum (𝓞 K))).IsPrimitive x) :
    mulHeight x = (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
      * ∏ v ∈ S, ⨆ i, FinitePlace.mk v (x i) := by
  classical
  rw [NumberField.mulHeight_eq hprim.ne_zero, finprod_iSup_eq]
  congr 1
  refine finprod_eq_finsetProd_of_mulSupport_subset _ fun v hv ↦ ?_
  by_contra hvS
  exact hv (iSup_mk_eq_one_of_isPrimitive S hprim (by simpa using hvS))

/-!
### Primitive multiples over a principal ring of `S`-integers
-/

/-- **Over a principal ring of `S`-integers every nonzero tuple has an `S`-primitive scalar
multiple.** Clear denominators, take a generator `g` of the ideal the coordinates generate, and
scale by `g⁻¹`. -/
theorem exists_isPrimitive_mul (S : Set (HeightOneSpectrum (𝓞 K)))
    [IsPrincipalIdealRing ↥(S.integer K)] {x : ι → K} (hx : x ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ S.IsPrimitive fun i ↦ c * x i := by
  classical
  let _i : Fintype ι := Fintype.ofFinite ι
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (𝓞 K)⁰ (Finset.univ : Finset ι) x
  set d : K := algebraMap (𝓞 K) K (b : 𝓞 K) with hd
  have hd0 : d ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr
      (nonZeroDivisors.ne_zero b.2)
  have hy : ∀ i, d * x i ∈ S.integer K := fun i ↦ by
    obtain ⟨a, ha⟩ := hb i (Finset.mem_univ i)
    have hdx : d * x i = algebraMap (𝓞 K) K a := by rw [ha, hd, Algebra.smul_def]
    rw [hdx]
    exact Subalgebra.algebraMap_mem _ a
  set Y : ι → ↥(S.integer K) := fun i ↦ ⟨d * x i, hy i⟩ with hY
  obtain ⟨g, hg⟩ := Submodule.IsPrincipal.principal (Ideal.span (Set.range Y))
  have hY0 : Y i₀ ≠ 0 := fun h ↦
    mul_ne_zero hd0 hi₀ (by simpa [hY] using congrArg (fun t : ↥(S.integer K) ↦ (t : K)) h)
  have hgmem : Y i₀ ∈ Ideal.span (Set.range Y) := Submodule.subset_span ⟨i₀, rfl⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [hg, Submodule.span_singleton_eq_bot.mpr rfl] at hgmem
    exact hY0 hgmem
  have hgK : (g : K) ≠ 0 := fun h ↦ hg0 (Subtype.ext h)
  refine ⟨(g : K)⁻¹ * d, mul_ne_zero (inv_ne_zero hgK) hd0, (Set.isPrimitive_iff _ _).mpr ⟨?_, ?_⟩⟩
  · intro i
    have hmem : Y i ∈ (↥(S.integer K) ∙ g) := by
      rw [← hg]; exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have haK : (g : K) * (a : K) = d * x i := by
      simpa [hY, Algebra.smul_def, mul_comm] using congrArg (fun t : ↥(S.integer K) ↦ (t : K)) ha
    have hval : (g : K)⁻¹ * d * x i = (a : K) := by
      have hassoc : (g : K)⁻¹ * d * x i = (g : K)⁻¹ * (d * x i) := by ring
      rw [hassoc, ← haK, ← mul_assoc, inv_mul_cancel₀ hgK, one_mul]
    rw [hval]
    exact a.2
  · have hgspan : g ∈ Ideal.span (Set.range Y) := by
      rw [hg]; exact Submodule.mem_span_singleton_self g
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ↥(S.integer K)).mp hgspan
    refine ⟨fun i ↦ (c i : K), fun i ↦ (c i).2, ?_⟩
    have hcK : ∑ i, (c i : K) * (d * x i) = (g : K) := by
      have := congrArg (fun t : ↥(S.integer K) ↦ (t : K)) hc
      simpa [hY, Algebra.smul_def] using this
    calc ∑ i, (c i : K) * ((g : K)⁻¹ * d * x i)
        = (g : K)⁻¹ * ∑ i, (c i : K) * (d * x i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 1 := by rw [hcK, inv_mul_cancel₀ hgK]

/-- **The height of an arbitrary point is computed by finitely many places.** Every finite set of
finite places is contained in a finite set `S'` such that every nonzero tuple has a scalar
multiple whose height is the product of the local sup norms over the infinite places and `S'`.
This is the normalisation Bombieri–Gubler's Theorem 7.2.6 begins with. -/
theorem exists_finset_superset_forall_exists_mulHeight_eq
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ S' : Finset (HeightOneSpectrum (𝓞 K)), S ⊆ S' ∧
      ∀ x : ι → K, x ≠ 0 → ∃ c : K, c ≠ 0 ∧
        mulHeight x = (∏ v : InfinitePlace K, (⨆ i, v (c * x i)) ^ v.mult)
          * ∏ v ∈ S', ⨆ i, FinitePlace.mk v (c * x i) := by
  classical
  obtain ⟨T, hST, hTfin, hTprin⟩ :=
    exists_finite_superset_isPrincipalIdealRing (S : Set (HeightOneSpectrum (𝓞 K)))
      S.finite_toSet
  have hcoe : (hTfin.toFinset : Set (HeightOneSpectrum (𝓞 K))) = T := hTfin.coe_toFinset
  refine ⟨hTfin.toFinset, fun v hv ↦ by simpa [hTfin.mem_toFinset] using hST hv, fun x hx ↦ ?_⟩
  have : IsPrincipalIdealRing ↥(T.integer K) := hTprin
  obtain ⟨c, hc0, hprim⟩ := exists_isPrimitive_mul T hx
  refine ⟨c, hc0, ?_⟩
  have hsmul : mulHeight (fun i ↦ c * x i) = mulHeight x := by
    have h := Height.mulHeight_smul_eq_mulHeight (K := K) x hc0
    have he : (c • x) = fun i ↦ c * x i := by funext i; simp
    rwa [he] at h
  rw [← hsmul]
  exact mulHeight_eq_prod_of_isPrimitive hTfin.toFinset (by rwa [hcoe])

/-!
### The `S`-product formula
-/

/-- **The `S`-product formula**, in multiplicative form: the local factors of an `S`-unit over the
infinite places and `S` have product `1`, every other place contributing `1`. The logarithmic form
is `ArithmeticHeights` 6.5. -/
theorem prod_apply_eq_one_of_mem_unit (S : Finset (HeightOneSpectrum (𝓞 K))) {u : Kˣ}
    (hu : u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    ((∏ v : InfinitePlace K, v (u : K) ^ v.mult) * ∏ v ∈ S, FinitePlace.mk v (u : K)) = 1 := by
  have h := NumberField.prod_abs_eq_one (K := K) (x := (u : K)) (Units.ne_zero u)
  rwa [NumberField.SUnit.finprod_apply_eq_prod (S := S) ⟨u, hu⟩] at h

/-! ### Acceptance criteria -/

/-- **Conformance: a tuple of `S`-integers with a coordinate `1` is `S`-primitive.** So
`NumberField.mulHeight_eq_prod_of_isPrimitive` is not vacuous, and the affine points of
Bombieri–Gubler's Theorem 7.2.6 — those with a coordinate normalised to `1` — satisfy it. -/
example (S : Set (HeightOneSpectrum (𝓞 K))) {x : ι → K}
    (hx : ∀ i, x i ∈ S.integer K) {i₀ : ι} (h : x i₀ = 1) : S.IsPrimitive x :=
  ⟨hx, h ▸ Submodule.subset_span ⟨i₀, rfl⟩⟩

/-- **Conformance: an `S`-unit is an `S`-primitive `1`-tuple in the `2`-tuple `(1, u)`.** The
`S`-product formula and the height display are then the same statement read twice. -/
example (S : Set (HeightOneSpectrum (𝓞 K))) {u : Kˣ} (hu : u ∈ S.unit K) :
    S.IsPrimitive ![(1 : K), (u : K)] :=
  ⟨fun i ↦ by fin_cases i <;> simp [Set.mem_integer_of_mem_unit hu, one_mem],
    Submodule.subset_span ⟨0, rfl⟩⟩

/-- **Rejection test: `S`-integrality alone does not give the equality of
`NumberField.mulHeight_eq_prod_of_isPrimitive`; primitivity is needed.** The constant tuple
`(2, …, 2)` has algebraic-integer coordinates, so it is `∅`-integral, and its height is `1`
because the height of a tuple is invariant under scaling; but the right-hand side is
`2 ^ [K : ℚ] > 1`, every infinite place reading `2`. The lost factor sits at the finite places
above `2`, which is exactly the `S` this tuple would need. -/
example [Nonempty ι] :
    mulHeight (fun _ : ι ↦ ((2 : ℚ) : K))
      ≠ (∏ v : InfinitePlace K, (⨆ _ : ι, v ((2 : ℚ) : K)) ^ v.mult)
        * ∏ v ∈ (∅ : Finset (HeightOneSpectrum (𝓞 K))),
            ⨆ _ : ι, FinitePlace.mk v ((2 : ℚ) : K) := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have h2 : ((2 : ℚ) : K) ≠ 0 := by simp
  have hlhs : mulHeight (fun _ : ι ↦ ((2 : ℚ) : K)) = 1 := by
    have he : (fun _ : ι ↦ ((2 : ℚ) : K)) = ((2 : ℚ) : K) • (1 : ι → K) := by funext i; simp
    rw [he, Height.mulHeight_smul_eq_mulHeight _ h2, Height.mulHeight_one]
  have htwo : ∀ w : InfinitePlace K, w (((2 : ℚ) : K)) = 2 := fun w ↦ by
    rw [InfinitePlace.map_ratCast, ← Rat.norm_cast_real]
    push_cast
    rw [Real.norm_eq_abs]
    norm_num
  have hrhs : ((∏ v : InfinitePlace K, (⨆ _ : ι, v ((2 : ℚ) : K)) ^ v.mult)
      * ∏ v ∈ (∅ : Finset (HeightOneSpectrum (𝓞 K))), ⨆ _ : ι, FinitePlace.mk v ((2 : ℚ) : K))
      = 2 ^ Module.finrank ℚ K := by
    rw [Finset.prod_empty, mul_one]
    calc (∏ v : InfinitePlace K, (⨆ _ : ι, v ((2 : ℚ) : K)) ^ v.mult)
        = ∏ v : InfinitePlace K, (2 : ℝ) ^ v.mult :=
          Finset.prod_congr rfl fun v _ ↦ by rw [ciSup_const, htwo v]
      _ = 2 ^ ∑ v : InfinitePlace K, v.mult := Finset.prod_pow_eq_pow_sum _ _ _
      _ = 2 ^ Module.finrank ℚ K := by rw [← totalWeight_eq_sum_mult, totalWeight_eq_finrank]
  rw [hlhs, hrhs]
  exact (one_lt_pow₀ (one_lt_two (α := ℝ)) hd.ne').ne

end NumberField

end
end Upstream77

-- Upstream file DiophantineApproximation/GlobalBound.lean
section Upstream78
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# From local upper bounds at every place to a global inequality

Step IV of Roth's proof is one line of mathematics — "since `Q(β) ≠ 0` is in `K`, the lower bound
is given by the product formula" — and this file is that line, in the shape the rest of the proof
hands it. Let `y ≠ 0` in `K`, let `x` be a nonzero tuple, let `β` be a family with exponents `e`,
and suppose that at **every** place of `K`

```text
|y|_v  ≤  C · (⨆ i, |x i|_v) · ∏ i, max (|β i|_v) 1 ^ e i · (a factor that is `1` off `S`).
```

Then the product formula turns the product of the right-hand sides into
`C ^ [K : ℚ] · H(x) · ∏ i, H(β i) ^ e i` times the `S`-factors, and it is at least `1`.

The constant is charged only at the archimedean places, as `C ^ totalWeight K`; at the
nonarchimedean ones the bound must be constant-free, which is what the ultrametric inequality
supplies and what makes the whole estimate finite.

## Main definitions

* `NumberField.sPlaceAbsValue` and `NumberField.sPlaceWeight`: the absolute value and the weight
  attached to a place of `S`, where `S` is the **disjoint union of the two typed finsets**
  `↥Sinf ⊕ ↥Sfin`. This is the index type of Mahler's reduction over a number field; it is never
  a `Finset (AbsoluteValue K ℝ)`.

## Main results

* `NumberField.one_le_of_forall_apply_le`: the transport, with the `S`-factors carried by two
  functions supported on the two finsets.
* `NumberField.one_le_of_forall_apply_le_sum`: the same with the places of `S` collected into one
  index type, which is the form Layer 3.2 consumes.
* `NumberField.FinitePlace.hasFiniteMulSupport_max_one'`: the truncation `max (v x) 1` has finite
  multiplicative support with no hypothesis on `x`.

## Implementation notes

⚠ **The fundamental inequality of Layer 0.4 is not what Step IV needs.** Its lower bound
`(mulHeight₁ y)⁻¹ ≤ ∏_{v ∈ S} min 1 (|y|_v) ^ w_v` cuts the product down to `S`, and the local
bound on `|Q(β)|_v` contains the local factor of the coefficients of `Q`, whose product over `S`
alone is **not** bounded by the height of `Q` — the complementary product can be smaller than `1`.
Using it would charge the height of `Q` and the heights of the `β j` twice and would prove Roth's
theorem only for `κ > 4`. The product over *all* places is what makes the constant `2` come out,
and that is why this file exists beside `DiophantineApproximation/FundamentalInequality.lean`.

⚠ **The uniform hypothesis at the places of `S` carries the constant `C` as well.** A finite place
of `S` is charged `C` once in the conclusion (`(C * g a) ^ sPlaceWeight a`) although the
nonarchimedean bound needs none: the places of `S` are finitely many, so the waste is a bounded
factor, and one hypothesis in place of two is worth it to the caller.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
§1.4.4 and §6.4.9.

This is part of Layer 3.2 of the `DiophantineApproximation` roadmap.
-/

section

open Height

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- **Truncating from below keeps the finite multiplicative support**, with no hypothesis: at
`x = 0` every factor is `1`. -/
theorem FinitePlace.hasFiniteMulSupport_max_one' (x : K) :
    Function.HasFiniteMulSupport fun v : FinitePlace K ↦ max (v x) 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [map_zero, max_eq_right zero_le_one]
    exact Function.hasFiniteMulSupport_one
  · exact FinitePlace.hasFiniteMulSupport_max_one hx

/-- **The product formula against local upper bounds.** -/
theorem one_le_of_forall_apply_le
    {y : K} (hy : y ≠ 0) {γ : Type*} [Finite γ] {x : γ → K} (hx : x ≠ 0)
    {ι : Type*} [Fintype ι] (β : ι → K) (e : ι → ℕ)
    {C : ℝ} (hC : 1 ≤ C)
    {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    {s : InfinitePlace K → ℝ} {t : FinitePlace K → ℝ}
    (hs0 : ∀ v, 0 ≤ s v)
    (hs1 : ∀ v ∉ Sinf, s v = 1) (ht1 : ∀ v ∉ Sfin, t v = 1)
    (hinf : ∀ v : InfinitePlace K,
      v y ≤ C * (⨆ i, v (x i)) * (∏ i, max (v (β i)) 1 ^ e i) * s v)
    (hfin : ∀ v : FinitePlace K,
      v y ≤ (⨆ i, v (x i)) * (∏ i, max (v (β i)) 1 ^ e i) * t v) :
    1 ≤ C ^ totalWeight K * mulHeight x * (∏ i, mulHeight₁ (β i) ^ e i)
      * ((∏ v ∈ Sinf, s v ^ v.mult) * ∏ v ∈ Sfin, t v) := by
  have hsup : ∀ v : AbsoluteValue K ℝ, 0 ≤ ⨆ i, v (x i) :=
    fun v ↦ Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hmax : ∀ (v : AbsoluteValue K ℝ) (i : ι), (0 : ℝ) ≤ max (v (β i)) 1 :=
    fun v i ↦ le_trans zero_le_one (le_max_right _ _)
  have hprodmax : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) ≤ ∏ i, max (v (β i)) 1 ^ e i :=
    fun v ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hmax v i) _
  -- the infinite places
  have hInf : (∏ v : InfinitePlace K, v y ^ v.mult)
      ≤ C ^ totalWeight K * (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
        * (∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i)
        * ∏ v ∈ Sinf, s v ^ v.mult := by
    calc (∏ v : InfinitePlace K, v y ^ v.mult)
        ≤ ∏ v : InfinitePlace K,
            (C * (⨆ i, v (x i)) * (∏ i, max (v (β i)) 1 ^ e i) * s v) ^ v.mult :=
          Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (v.1.nonneg _) _)
            fun v _ ↦ pow_le_pow_left₀ (v.1.nonneg _) (hinf v) _
      _ = (∏ _v : InfinitePlace K, C ^ _v.mult)
            * (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
            * (∏ v : InfinitePlace K, (∏ i, max (v (β i)) 1 ^ e i) ^ v.mult)
            * ∏ v : InfinitePlace K, s v ^ v.mult := by
          simp only [mul_pow]
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = C ^ totalWeight K * (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
            * (∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i)
            * ∏ v ∈ Sinf, s v ^ v.mult := by
          congr 1
          · congr 1
            · congr 1
              · rw [Finset.prod_pow_eq_pow_sum, ← totalWeight_eq_sum_mult]
            · calc ∏ v : InfinitePlace K, (∏ i, max (v (β i)) 1 ^ e i) ^ v.mult
                  = ∏ v : InfinitePlace K, ∏ i, (max (v (β i)) 1 ^ v.mult) ^ e i := by
                    refine Finset.prod_congr rfl fun v _ ↦ ?_
                    rw [← Finset.prod_pow]
                    exact Finset.prod_congr rfl fun i _ ↦ by
                      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
                _ = ∏ i, ∏ v : InfinitePlace K, (max (v (β i)) 1 ^ v.mult) ^ e i :=
                    Finset.prod_comm
                _ = ∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i :=
                    Finset.prod_congr rfl fun i _ ↦ Finset.prod_pow _ _ _
          · exact (Finset.prod_subset (Finset.subset_univ Sinf)
              fun v _ hv ↦ by rw [hs1 v hv, one_pow]).symm
  -- the finite places
  have hfsup : Function.HasFiniteMulSupport fun v : FinitePlace K ↦ ⨆ i, v (x i) :=
    FinitePlace.hasFiniteMulSupport_iSup hx
  have hfmax : ∀ i, Function.HasFiniteMulSupport fun v : FinitePlace K ↦ max (v (β i)) 1 ^ e i :=
    fun i ↦ Set.Finite.subset (FinitePlace.hasFiniteMulSupport_max_one' (β i)) fun v hv ↦ by
      simp only [Function.mem_mulSupport] at hv ⊢
      exact fun h ↦ hv (by rw [h, one_pow])
  have hfprod : Function.HasFiniteMulSupport
      fun v : FinitePlace K ↦ ∏ i, max (v (β i)) 1 ^ e i :=
    Set.Finite.subset ((Finset.univ : Finset ι).finite_toSet.biUnion fun i _ ↦ hfmax i)
      (Finset.mulSupport_prod Finset.univ _)
  have hmulsupp : ∀ {f g : FinitePlace K → ℝ}, Function.HasFiniteMulSupport f →
      Function.HasFiniteMulSupport g → Function.HasFiniteMulSupport fun v ↦ f v * g v :=
    fun {f g} hf hg ↦ Set.Finite.subset (Set.Finite.union hf hg) (Function.mulSupport_mul f g)
  have hft : Function.HasFiniteMulSupport t :=
    Set.Finite.subset Sfin.finite_toSet fun v hv ↦ by
      by_contra hmem
      exact hv (ht1 v hmem)
  have hFin : (∏ᶠ v : FinitePlace K, v y)
      ≤ (∏ᶠ v : FinitePlace K, ⨆ i, v (x i))
        * (∏ i, (∏ᶠ v : FinitePlace K, max (v (β i)) 1) ^ e i)
        * ∏ v ∈ Sfin, t v := by
    calc (∏ᶠ v : FinitePlace K, v y)
        ≤ ∏ᶠ v : FinitePlace K, (⨆ i, v (x i)) * (∏ i, max (v (β i)) 1 ^ e i) * t v :=
          finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport hy) (fun v ↦ v.1.nonneg _)
            (hmulsupp (hmulsupp hfsup hfprod) hft) hfin
      _ = (∏ᶠ v : FinitePlace K, ⨆ i, v (x i))
            * (∏ᶠ v : FinitePlace K, ∏ i, max (v (β i)) 1 ^ e i)
            * ∏ᶠ v : FinitePlace K, t v := by
          rw [finprod_mul_distrib (hmulsupp hfsup hfprod) hft,
            finprod_mul_distrib hfsup hfprod]
      _ = (∏ᶠ v : FinitePlace K, ⨆ i, v (x i))
            * (∏ i, (∏ᶠ v : FinitePlace K, max (v (β i)) 1) ^ e i)
            * ∏ v ∈ Sfin, t v := by
          congr 1
          · congr 1
            rw [finprod_prod_comm _ _ fun i _ ↦ hfmax i]
            exact Finset.prod_congr rfl fun i _ ↦
              (finprod_pow (FinitePlace.hasFiniteMulSupport_max_one' (β i)) (e i)).symm
          · exact finprod_eq_prod_of_mulSupport_subset t fun v hv ↦ by
              by_contra hmem
              exact hv (ht1 v hmem)
  -- putting the two halves together
  have hInf0 : (0 : ℝ) ≤ C ^ totalWeight K * (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
      * (∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i)
      * ∏ v ∈ Sinf, s v ^ v.mult := by
    have h1 : (0 : ℝ) ≤ C ^ totalWeight K := pow_nonneg (le_trans zero_le_one hC) _
    have h2 : (0 : ℝ) ≤ ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult :=
      Finset.prod_nonneg fun v _ ↦ pow_nonneg (hsup v.1) _
    have h3 : (0 : ℝ) ≤ ∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i :=
      Finset.prod_nonneg fun i _ ↦ pow_nonneg
        (Finset.prod_nonneg fun v _ ↦ pow_nonneg (hmax v.1 i) _) _
    have h4 : (0 : ℝ) ≤ ∏ v ∈ Sinf, s v ^ v.mult :=
      Finset.prod_nonneg fun v _ ↦ pow_nonneg (hs0 v) _
    positivity
  calc (1 : ℝ) = (∏ v : InfinitePlace K, v y ^ v.mult) * ∏ᶠ v : FinitePlace K, v y :=
        (prod_abs_eq_one hy).symm
    _ ≤ (C ^ totalWeight K * (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
          * (∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i)
          * ∏ v ∈ Sinf, s v ^ v.mult)
        * ((∏ᶠ v : FinitePlace K, ⨆ i, v (x i))
          * (∏ i, (∏ᶠ v : FinitePlace K, max (v (β i)) 1) ^ e i)
          * ∏ v ∈ Sfin, t v) :=
        mul_le_mul hInf hFin (finprod_nonneg fun v ↦ v.1.nonneg _) hInf0
    _ = C ^ totalWeight K * mulHeight x * (∏ i, mulHeight₁ (β i) ^ e i)
          * ((∏ v ∈ Sinf, s v ^ v.mult) * ∏ v ∈ Sfin, t v) := by
        have hxsplit : (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
            * ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) = mulHeight x := (mulHeight_eq hx).symm
        have hβsplit : (∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i)
            * ∏ i, (∏ᶠ v : FinitePlace K, max (v (β i)) 1) ^ e i
              = ∏ i, mulHeight₁ (β i) ^ e i := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ ↦ by rw [mulHeight₁_eq, mul_pow]
        rw [← hxsplit, ← hβsplit]
        ring


/-- **The places of `S`, as one finite index type.** Over a number field the index set of
Mahler's reduction is the disjoint union of the two typed finsets, never a set of absolute
values; this is the absolute value attached to such an index. -/
def sPlaceAbsValue {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    (a : ↥Sinf ⊕ ↥Sfin) : AbsoluteValue K ℝ :=
  a.elim (fun v : ↥Sinf ↦ (v : InfinitePlace K).1) fun v : ↥Sfin ↦ (v : FinitePlace K).1

@[simp]
theorem sPlaceAbsValue_inl {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    (v : ↥Sinf) :
    (sPlaceAbsValue (Sfin := Sfin) (Sum.inl v)) = (v : InfinitePlace K).1 := rfl

@[simp]
theorem sPlaceAbsValue_inr {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    (v : ↥Sfin) :
    (sPlaceAbsValue (Sinf := Sinf) (Sum.inr v)) = (v : FinitePlace K).1 := rfl

/-- **The weight of a place of `S`** in Mathlib's relative normalisation: `mult` at an infinite
place and `1` at a finite one. -/
noncomputable def sPlaceWeight {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    (a : ↥Sinf ⊕ ↥Sfin) : ℕ :=
  a.elim (fun v : ↥Sinf ↦ (v : InfinitePlace K).mult) fun _ : ↥Sfin ↦ 1

@[simp]
theorem sPlaceWeight_inl {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    (v : ↥Sinf) :
    (sPlaceWeight (Sfin := Sfin) (Sum.inl v)) = (v : InfinitePlace K).mult := rfl

@[simp]
theorem sPlaceWeight_inr {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    (v : ↥Sfin) : (sPlaceWeight (Sinf := Sinf) (Sum.inr v)) = 1 := rfl

/-- The weight of a place of `S` is positive. -/
theorem one_le_sPlaceWeight {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    (a : ↥Sinf ⊕ ↥Sfin) : 1 ≤ sPlaceWeight a := by
  cases a with
  | inl v => exact Nat.one_le_iff_ne_zero.mpr (v : InfinitePlace K).mult_ne_zero
  | inr v => exact le_rfl

/-- The weight of a place of `S` is at most `2`. -/
theorem sPlaceWeight_le_two {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    (a : ↥Sinf ⊕ ↥Sfin) : sPlaceWeight a ≤ 2 := by
  cases a with
  | inl v =>
    change (v : InfinitePlace K).mult ≤ 2
    unfold InfinitePlace.mult
    split_ifs <;> norm_num
  | inr v => exact one_le_two

/-- The weights of the places of `S` add up to at most `2 |S|`. -/
theorem sum_sPlaceWeight_le {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)} :
    ∑ a : ↥Sinf ⊕ ↥Sfin, sPlaceWeight a ≤ 2 * (Sinf.card + Sfin.card) := by
  calc ∑ a : ↥Sinf ⊕ ↥Sfin, sPlaceWeight a ≤ ∑ _a : ↥Sinf ⊕ ↥Sfin, 2 :=
        Finset.sum_le_sum fun a _ ↦ sPlaceWeight_le_two a
    _ = 2 * (Sinf.card + Sfin.card) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_coe,
          Fintype.card_coe, smul_eq_mul, mul_comm]

/-- **The product-formula bound with the places of `S` collected into one index type.** -/
theorem one_le_of_forall_apply_le_sum
    {y : K} (hy : y ≠ 0) {γ : Type*} [Finite γ] {x : γ → K} (hx : x ≠ 0)
    {ι : Type*} [Fintype ι] (β : ι → K) (e : ι → ℕ) {C : ℝ} (hC : 1 ≤ C)
    {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    {g : (↥Sinf ⊕ ↥Sfin) → ℝ} (hg0 : ∀ a, 0 ≤ g a)
    (hinf : ∀ v : InfinitePlace K, v y ≤ C * (⨆ i, v (x i)) * ∏ i, max (v (β i)) 1 ^ e i)
    (hfin : ∀ v : FinitePlace K, v y ≤ (⨆ i, v (x i)) * ∏ i, max (v (β i)) 1 ^ e i)
    (hS : ∀ a : ↥Sinf ⊕ ↥Sfin, sPlaceAbsValue a y ≤ C * (⨆ i, sPlaceAbsValue a (x i))
      * (∏ i, max (sPlaceAbsValue a (β i)) 1 ^ e i) * g a) :
    1 ≤ C ^ totalWeight K * mulHeight x * (∏ i, mulHeight₁ (β i) ^ e i)
      * ∏ a, (C * g a) ^ sPlaceWeight a := by
  classical
  have hC0 : (0 : ℝ) ≤ C := le_trans zero_le_one hC
  set s : InfinitePlace K → ℝ :=
    fun v ↦ if h : v ∈ Sinf then C * g (Sum.inl ⟨v, h⟩) else 1 with hsdef
  set t : FinitePlace K → ℝ :=
    fun v ↦ if h : v ∈ Sfin then C * g (Sum.inr ⟨v, h⟩) else 1 with htdef
  have hs0 : ∀ v, 0 ≤ s v := fun v ↦ by
    simp only [hsdef]
    by_cases h : v ∈ Sinf <;> simp [h, mul_nonneg hC0 (hg0 _)]
  have hs1 : ∀ v ∉ Sinf, s v = 1 := fun v hv ↦ by simp [hsdef, hv]
  have ht1 : ∀ v ∉ Sfin, t v = 1 := fun v hv ↦ by simp [htdef, hv]
  have key := one_le_of_forall_apply_le hy hx β e hC hs0 hs1 ht1
    (fun v ↦ by
      by_cases h : v ∈ Sinf
      · have hsv : s v = C * g (Sum.inl ⟨v, h⟩) := by simp [hsdef, h]
        have hb := hS (Sum.inl ⟨v, h⟩)
        simp only [sPlaceAbsValue_inl] at hb
        have hnn : (0 : ℝ) ≤ (⨆ i, v (x i)) * ∏ i, max (v (β i)) 1 ^ e i :=
          mul_nonneg (Real.iSup_nonneg fun _ ↦ v.1.nonneg _)
            (Finset.prod_nonneg fun i _ ↦ pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _)
        rw [hsv]
        calc v y ≤ C * (⨆ i, v (x i)) * (∏ i, max (v (β i)) 1 ^ e i) * g (Sum.inl ⟨v, h⟩) := hb
          _ ≤ C * (⨆ i, v (x i)) * (∏ i, max (v (β i)) 1 ^ e i) * (C * g (Sum.inl ⟨v, h⟩)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by rw [mul_assoc]; exact mul_nonneg hC0 hnn)
              nlinarith [hg0 (Sum.inl ⟨v, h⟩)]
      · rw [hs1 v h, mul_one]
        exact hinf v)
    (fun v ↦ by
      by_cases h : v ∈ Sfin
      · have htv : t v = C * g (Sum.inr ⟨v, h⟩) := by simp [htdef, h]
        rw [htv]
        have hb := hS (Sum.inr ⟨v, h⟩)
        simp only [sPlaceAbsValue_inr] at hb
        calc v y ≤ C * (⨆ i, v (x i)) * (∏ i, max (v (β i)) 1 ^ e i) * g (Sum.inr ⟨v, h⟩) := hb
          _ = (⨆ i, v (x i)) * (∏ i, max (v (β i)) 1 ^ e i) * (C * g (Sum.inr ⟨v, h⟩)) := by ring
      · rw [ht1 v h, mul_one]
        exact hfin v)
  refine le_trans key (le_of_eq ?_)
  congr 1
  rw [Fintype.prod_sum_type]
  congr 1
  · rw [← Finset.prod_coe_sort Sinf fun v ↦ s v ^ v.mult]
    exact Finset.prod_congr rfl fun v _ ↦ by simp [hsdef, v.2, sPlaceWeight]
  · rw [← Finset.prod_coe_sort Sfin fun v ↦ t v]
    exact Finset.prod_congr rfl fun v _ ↦ by simp [htdef, v.2, sPlaceWeight]

end NumberField

end

end Upstream78

-- Upstream file DiophantineApproximation/RothLocalBound.lean
section Upstream79
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# The local bound at a place of `S`, in the base field

`DiophantineApproximation/MvPolynomialEvalBound.lean` bounds `|Q(β)|_W` for a polynomial and a
point over one field. Roth's theorem has the coefficients of `Q` and the point `β` in `K` and the
targets `α j` in a finite extension `F`, measured by an absolute value `W` of `F` lying over `v`.
This file is the one-step translation: since `W` restricted to `K` is `v`, the value, the local
factor of the coefficients and the local factors of the coordinates are all computed by `v`, and
the only things that stay in `F` are the distances `|β j − α j|_W` to the targets and the sizes
`|α j|_W` of the targets themselves.

The statement is arranged in exactly the shape
`DiophantineApproximation/GlobalBound.lean` consumes: a constant, the local factor of the
coefficient vector, the local factors of the `β j`, and one factor that the approximation class
will make small.

## Main results

* `MvPolynomial.exists_apply_eval_le_of_liesOver`: the local bound at a place carrying targets,
  for a polynomial over the base field, with one target per coordinate.

## Implementation notes

⚠ **`AbsoluteValue.LiesOver` is used through `under_eq` and nothing else.** No place of `F` is
named, no ramification index appears, and the extension is not assumed separable or Galois: the
inequality compares one chosen absolute value above `v` with `v` itself, which is Layer 0.1's
minimal interface.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
§6.4.8.

This is part of Layer 3.2 of the `DiophantineApproximation` roadmap; the target became a point
rather than a diagonal for Layer 3.8.
-/

section

namespace MvPolynomial

variable {σ : Type*} [Fintype σ] {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- **The local bound at a place carrying targets**, for a polynomial over the base field: the
trivial bound times a factor that the approximation class will make small. The target `α j` may
depend on the coordinate — the Taylor expansion is centred at the point `α`, not on the diagonal —
which is what Layer 3.8's moving targets need; Roth's theorem takes `α` constant. -/
theorem exists_apply_eval_le_of_liesOver {v : AbsoluteValue K ℝ} {W : AbsoluteValue F ℝ}
    (hW : W.LiesOver v) {d : σ → ℕ} {Q : MvPolynomial σ K} (hQ : ∀ j, Q.degreeOf j ≤ d j)
    (α : σ → F) {β : σ → K} (hβ : eval β Q ≠ 0) :
    ∃ ν : σ →₀ ℕ, (∀ j, ν j ≤ d j) ∧
      eval α (hasseDeriv ν (Q.map (algebraMap K F))) ≠ 0 ∧
      v (eval β Q) ≤ (∏ j, ((d j : ℝ) + 1)) * (⨆ μ, v (Q.coeff μ))
          * (∏ j, max (v (β j)) 1 ^ d j)
        * ((∏ j, ((d j : ℝ) + 1)) * 4 ^ (∑ j, d j) * (∏ j, max (W (α j)) 1 ^ d j) ^ 2
          * ∏ j, min 1 (W (algebraMap K F (β j) - α j)) ^ ν j) := by
  have hWv : ∀ z : K, W (algebraMap K F z) = v z := fun z ↦ by
    rw [show W (algebraMap K F z) = (W.under K) z from rfl, AbsoluteValue.LiesOver.under_eq W v]
  have hQFdeg : ∀ j, (Q.map (algebraMap K F)).degreeOf j ≤ d j := fun j ↦
    le_trans (degreeOf_map_le _ Q j) (hQ j)
  have hkey : ∀ P : MvPolynomial σ K,
      eval₂ (algebraMap K F) (fun j ↦ algebraMap K F (β j)) P = algebraMap K F (eval β P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp => simp [hp]
  have hevalb : eval (fun j ↦ algebraMap K F (β j)) (Q.map (algebraMap K F))
      = algebraMap K F (eval β Q) := by
    rw [eval_map]
    exact hkey Q
  have hbne : eval (fun j ↦ algebraMap K F (β j)) (Q.map (algebraMap K F)) ≠ 0 := by
    rw [hevalb]
    exact fun h ↦ hβ ((map_eq_zero_iff _ (algebraMap K F).injective).mp h)
  obtain ⟨ν, hν, hνne, hbound⟩ :=
    exists_apply_eval_le_of_sub W hQFdeg α (fun j ↦ algebraMap K F (β j)) hbne
  refine ⟨ν, hν, hνne, ?_⟩
  have hcoeff : (⨆ μ, W ((Q.map (algebraMap K F)).coeff μ)) = ⨆ μ, v (Q.coeff μ) := by
    refine iSup_congr fun μ ↦ ?_
    rw [coeff_map, hWv]
  have hb : ∀ j, max (W (algebraMap K F (β j))) 1 = max (v (β j)) 1 := fun j ↦ by rw [hWv]
  rw [hevalb, hWv] at hbound
  rw [hcoeff] at hbound
  simp only [hb] at hbound
  refine le_trans hbound (le_of_eq ?_)
  ring

end MvPolynomial

end

end Upstream79

-- Upstream file DiophantineApproximation/RothKeyInequality.lean
section Upstream80
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# Steps III to V of Roth's proof, at a fixed multidegree

This file is the heart of the proof: the upper bound at each place, the product formula, and the
comparison of the two. Given a polynomial `Q` that does not vanish at the point
`β = (β 0, …, β m)`, that has index at least `T` at the point `(α 0 v, …, α m v)` of targets for
every `v ∈ S`, and a family of exponents `λ` governing the local approximation factors of the
`β j`, it produces the inequality

```text
κ (∑ a, λ a) T D  ≤  ([K : ℚ] + 2 ∑ a, w_a) ∑ j, log (d j + 1)
                      + (∑ a, w_a) ∑ j, d j (log 4 + 2 log C_α j)
                      + log H(Q) + ∑ j, d j h(β j),
```

where `D` is a lower bound for every `d j h(β j)` and `C_α j` bounds the targets of `β j` at the
places of `S`. Everything on the right is `o(D)` or `O(D / L)`
or `m D` once the parameters are chosen, and the left-hand side is `Θ m D` with `Θ > 1`: that is
the contradiction of Step V.

The three ingredients are `MvPolynomial.exists_apply_eval_le_of_liesOver` at the places of `S`,
`MvPolynomial.apply_eval_le` and its nonarchimedean companion everywhere else, and
`NumberField.one_le_of_forall_apply_le_sum` to multiply them.

## Main definitions

* `NumberField.localApprox`: **the local approximation factor at a place of `S`**,
  `min 1 |β − α_v|_v` raised to the weight of `v`. Its product over the places of `S` is the
  quantity Roth's theorem bounds.

## Main results

* `NumberField.prod_localApprox`: that product, written out over the two typed finsets.
* `NumberField.roth_key_inequality`: **Steps III to V at a fixed multidegree**.

## Implementation notes

⚠ **The `o(D)` of the book is `∑ j, log (d j + 1)` and nothing else.** Every other error term is
`O(D / L)` and is killed by taking `L` large, which happens before `D` is introduced. Keeping the
logarithm explicit avoids any asymptotic machinery: the final contradiction is an inequality
between a linear function of `D` and a logarithm, and `Real.exists_le_and_mul_log_add_lt` settles
it at one explicit `D`.

⚠ **The surviving order `ν a` depends on the place.** The bound
`∏ j, min 1 (|β j − α_a|_a) ^ ν a j ≤ H(β j)^{−κ λ a …}` is uniform over the admissible orders
only *after* the approximation class is used, because the constraint on `ν a` is a lower bound on
`∑ j, ν a j / d j` and the heights enter through `d j h(β j) ≥ D`. That is why the orders are
chosen first and estimated afterwards.

⚠ **The targets may move with the coordinate.** Roth's theorem has one target per place and
reads the statement with `α j = α`; Layer 3.8 gives each `β j` its own targets, and the only
change is that the Taylor expansion at a place of `S` is centred at a point rather than on the
diagonal, so the size of the targets enters as `∏ j, C_α j ^ (2 d j)` instead of
`C_α ^ (2 ∑ j, d j)`.

⚠ **The weights are what make (6.10) usable.** `∑ a, c a ≥ N (1 − |S| / N)` is an *unweighted*
sum, and the product over the places of `S` is weighted; since every weight is at least `1` the
weighted sum is larger, and no separate estimate is needed.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
§6.4.8 to §6.4.10.

This is part of Layer 3.2 of the `DiophantineApproximation` roadmap.
-/

section

open Height MvPolynomial

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [Algebra K F]

/-- **The local approximation factor at a place of `S`**, in Mathlib's relative normalisation:
`min 1 |β - α_v|_v` raised to the weight of `v`. Its product over the places of `S` is the
quantity Roth's theorem bounds. -/
noncomputable def localApprox (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ) (α : AbsoluteValue K ℝ → F)
    (a : ↥Sinf ⊕ ↥Sfin) (β : K) : ℝ :=
  min 1 (w (sPlaceAbsValue a) (algebraMap K F β - α (sPlaceAbsValue a))) ^ sPlaceWeight a

theorem localApprox_nonneg (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ) (α : AbsoluteValue K ℝ → F)
    (a : ↥Sinf ⊕ ↥Sfin) (β : K) : 0 ≤ localApprox Sinf Sfin w α a β :=
  pow_nonneg (le_min zero_le_one ((w _).nonneg _)) _

theorem localApprox_le_one (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ) (α : AbsoluteValue K ℝ → F)
    (a : ↥Sinf ⊕ ↥Sfin) (β : K) : localApprox Sinf Sfin w α a β ≤ 1 :=
  pow_le_one₀ (le_min zero_le_one ((w _).nonneg _)) (min_le_left _ _)

/-- **The product of the local approximation factors** is the quantity the hypothesis of Roth's
theorem bounds, written out over the two typed finsets. -/
theorem prod_localApprox (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ) (α : AbsoluteValue K ℝ → F) (β : K) :
    ∏ a, localApprox Sinf Sfin w α a β
      = (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult)
        * ∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F β - α v.1)) := by
  rw [Fintype.prod_sum_type]
  congr 1
  · rw [← Finset.prod_coe_sort Sinf fun v ↦ min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult]
    rfl
  · rw [← Finset.prod_coe_sort Sfin fun v ↦ min 1 (w v.1 (algebraMap K F β - α v.1))]
    exact Finset.prod_congr rfl fun v _ ↦ pow_one _

/-- **Steps III to V of Roth's proof, at a fixed multidegree.** The coordinate `β j` has its own
targets `α j`, and `Cα j` bounds their sizes at the places of `S`; Roth's theorem takes both
constant, and Layer 3.8 lets them move. -/
theorem roth_key_inequality
    {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    {w : AbsoluteValue K ℝ → AbsoluteValue F ℝ}
    (hw : ∀ a : ↥Sinf ⊕ ↥Sfin, (w (sPlaceAbsValue a)).LiesOver (sPlaceAbsValue a))
    {ι : Type*} [Fintype ι] (α : ι → AbsoluteValue K ℝ → F)
    {d : ι → ℕ} (hd : ∀ j, 0 < d j)
    {Q : MvPolynomial ι K} (hQdeg : ∀ j, Q.degreeOf j ≤ d j)
    {β : ι → K} (hQβ : eval β Q ≠ 0)
    {T : ℝ}
    (hindex : ∀ a : ↥Sinf ⊕ ↥Sfin, ENNReal.ofReal T
      ≤ index (fun j ↦ (d j : ℝ)) (fun j ↦ α j (sPlaceAbsValue a)) (Q.map (algebraMap K F)))
    {lam : (↥Sinf ⊕ ↥Sfin) → ℝ} (hlam0 : ∀ a, 0 ≤ lam a)
    {κ D : ℝ} (hκ0 : 0 ≤ κ) (hD0 : 0 ≤ D)
    (hlocal : ∀ j a, localApprox Sinf Sfin w (α j) a (β j) ≤ mulHeight₁ (β j) ^ (-κ * lam a))
    (hDd : ∀ j, D ≤ (d j : ℝ) * logHeight₁ (β j))
    {Cα : ι → ℝ} (hCα1 : ∀ j, 1 ≤ Cα j)
    (hCα : ∀ (a : ↥Sinf ⊕ ↥Sfin) j, w (sPlaceAbsValue a) (α j (sPlaceAbsValue a)) ≤ Cα j) :
    κ * (∑ a, lam a) * T * D
      ≤ ((totalWeight K : ℝ) + 2 * ∑ a : ↥Sinf ⊕ ↥Sfin, (sPlaceWeight a : ℝ))
            * ∑ j, Real.log ((d j : ℝ) + 1)
        + (∑ a : ↥Sinf ⊕ ↥Sfin, (sPlaceWeight a : ℝ))
            * ∑ j, (d j : ℝ) * (Real.log 4 + 2 * Real.log (Cα j))
        + Real.log Q.mulHeight + ∑ j, (d j : ℝ) * logHeight₁ (β j) := by
  classical
  set n : ℕ := ∑ j, d j with hndef
  set Wsum : ℕ := ∑ a : ↥Sinf ⊕ ↥Sfin, sPlaceWeight a with hWdef
  set Mbox : ℝ := ∏ j, ((d j : ℝ) + 1) with hMboxdef
  set Pα : ℝ := ∏ j, Cα j ^ (2 * d j) with hPαdef
  have hMbox1 : (1 : ℝ) ≤ Mbox := by
    rw [hMboxdef]
    calc (1 : ℝ) = ∏ _j : ι, (1 : ℝ) := by simp
      _ ≤ ∏ j, ((d j : ℝ) + 1) :=
        Finset.prod_le_prod₀ (fun j _ ↦ zero_le_one)
          (fun j _ ↦ le_add_of_nonneg_left (Nat.cast_nonneg (d j)))
  have hMbox0 : (0 : ℝ) < Mbox := lt_of_lt_of_le zero_lt_one hMbox1
  have hCα0 : ∀ j, (0 : ℝ) < Cα j := fun j ↦ lt_of_lt_of_le zero_lt_one (hCα1 j)
  have hPα0 : (0 : ℝ) < Pα := Finset.prod_pos fun j _ ↦ pow_pos (hCα0 j) _
  have hQ0 : Q ≠ 0 := fun h ↦ hQβ (by rw [h, map_zero])
  -- the coefficient vector on the box
  have hxbox0 : (fun I ↦ Q.coeff (boxMonomial d I)) ≠ (0 : (∀ j, Fin (d j + 1)) → K) := by
    obtain ⟨μ, hμ⟩ := support_nonempty.mpr hQ0
    obtain ⟨I, rfl⟩ := mem_range_boxMonomial_of_mem_support hQdeg hμ
    exact fun h ↦ (mem_support_iff.mp hμ) (congrFun h I)
  have hiSup : ∀ v : AbsoluteValue K ℝ,
      (⨆ I : (∀ j, Fin (d j + 1)), v (Q.coeff (boxMonomial d I))) = ⨆ μ, v (Q.coeff μ) :=
    fun v ↦ iSup_coeff_boxMonomial v hQdeg
  have hming : ∀ (a : ↥Sinf ⊕ ↥Sfin) (j : ι),
      0 ≤ min 1 (w (sPlaceAbsValue a) (algebraMap K F (β j) - α j (sPlaceAbsValue a))) :=
    fun a j ↦ le_min zero_le_one ((w _).nonneg _)
  -- the surviving Hasse derivative at each place of `S`
  have hex : ∀ a : ↥Sinf ⊕ ↥Sfin, ∃ μ : ι →₀ ℕ,
      (T ≤ μ.sum fun j k ↦ (k : ℝ) / d j) ∧
      sPlaceAbsValue a (eval β Q)
        ≤ Mbox * (⨆ I : (∀ j, Fin (d j + 1)), sPlaceAbsValue a (Q.coeff (boxMonomial d I)))
          * (∏ j, max (sPlaceAbsValue a (β j)) 1 ^ d j)
          * (Mbox * 4 ^ n
              * (∏ j, max (w (sPlaceAbsValue a) (α j (sPlaceAbsValue a))) 1 ^ d j) ^ 2
            * ∏ j, min 1 (w (sPlaceAbsValue a)
                (algebraMap K F (β j) - α j (sPlaceAbsValue a))) ^ μ j) := by
    intro a
    obtain ⟨μ, _, hμne, hμb⟩ :=
      exists_apply_eval_le_of_liesOver (hw a) hQdeg (fun j ↦ α j (sPlaceAbsValue a)) hQβ
    refine ⟨μ, ?_, ?_⟩
    · have h1 : index (fun j ↦ (d j : ℝ)) (fun j ↦ α j (sPlaceAbsValue a))
          (Q.map (algebraMap K F)) ≤ ENNReal.ofReal (μ.sum fun j k ↦ (k : ℝ) / d j) :=
        index_le _ hμne
      have hnn : (0 : ℝ) ≤ μ.sum fun j k ↦ (k : ℝ) / d j :=
        Finset.sum_nonneg fun j _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      exact (ENNReal.ofReal_le_ofReal_iff hnn).mp (le_trans (hindex a) h1)
    · rw [hiSup, hndef, hMboxdef]
      exact hμb
  choose ν hνT hνbound using hex
  -- the global inequality
  have hg0 : ∀ a : ↥Sinf ⊕ ↥Sfin,
      0 ≤ Mbox * 4 ^ n * (∏ j, max (w (sPlaceAbsValue a) (α j (sPlaceAbsValue a))) 1 ^ d j) ^ 2
        * ∏ j, min 1 (w (sPlaceAbsValue a)
            (algebraMap K F (β j) - α j (sPlaceAbsValue a))) ^ ν a j := fun a ↦
    mul_nonneg (mul_nonneg (mul_nonneg hMbox0.le (by positivity))
        (pow_nonneg (Finset.prod_nonneg fun j _ ↦
          pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _) _))
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hming a j) _)
  have hglob := one_le_of_forall_apply_le_sum hQβ hxbox0 β d hMbox1 hg0
    (fun v : InfinitePlace K ↦ by
      have h := apply_eval_le v.1 hQdeg β
      rw [← hiSup v.1] at h
      simpa only [InfinitePlace.coe_apply] using h)
    (fun v : FinitePlace K ↦ by
      have h := apply_eval_le_of_isNonarchimedean (v := v.1) (FinitePlace.add_le v) hQdeg β
      rw [← hiSup v.1] at h
      simpa only [FinitePlace.coe_apply] using h)
    hνbound
  rw [← mulHeight_eq_mulHeight_coeff_box Q hQdeg] at hglob
  -- collecting the constants place by place
  have hstep : ∀ a : ↥Sinf ⊕ ↥Sfin,
      (Mbox * (Mbox * 4 ^ n
          * (∏ j, max (w (sPlaceAbsValue a) (α j (sPlaceAbsValue a))) 1 ^ d j) ^ 2
        * ∏ j, min 1 (w (sPlaceAbsValue a)
            (algebraMap K F (β j) - α j (sPlaceAbsValue a))) ^ ν a j)) ^ sPlaceWeight a
      ≤ (Mbox ^ 2 * 4 ^ n * Pα) ^ sPlaceWeight a
        * ∏ j, localApprox Sinf Sfin w (α j) a (β j) ^ ν a j := by
    intro a
    have hmax : (∏ j, max (w (sPlaceAbsValue a) (α j (sPlaceAbsValue a))) 1 ^ d j) ^ 2 ≤ Pα := by
      rw [← Finset.prod_pow, hPαdef]
      refine Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (pow_nonneg
        (le_trans zero_le_one (le_max_right _ _)) _) _) fun j _ ↦ ?_
      rw [← pow_mul, Nat.mul_comm]
      exact pow_le_pow_left₀ (le_trans zero_le_one (le_max_right _ _))
        (max_le (hCα a j) (hCα1 j)) _
    have heq : Mbox * (Mbox * 4 ^ n
          * (∏ j, max (w (sPlaceAbsValue a) (α j (sPlaceAbsValue a))) 1 ^ d j) ^ 2
        * ∏ j, min 1 (w (sPlaceAbsValue a)
            (algebraMap K F (β j) - α j (sPlaceAbsValue a))) ^ ν a j)
        = (Mbox ^ 2 * 4 ^ n
            * (∏ j, max (w (sPlaceAbsValue a) (α j (sPlaceAbsValue a))) 1 ^ d j) ^ 2)
          * ∏ j, min 1 (w (sPlaceAbsValue a)
              (algebraMap K F (β j) - α j (sPlaceAbsValue a))) ^ ν a j := by ring
    have hlast : (∏ j, min 1 (w (sPlaceAbsValue a)
          (algebraMap K F (β j) - α j (sPlaceAbsValue a))) ^ ν a j) ^ sPlaceWeight a
        = ∏ j, localApprox Sinf Sfin w (α j) a (β j) ^ ν a j := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [localApprox, ← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [heq, mul_pow, hlast]
    refine mul_le_mul_of_nonneg_right ?_
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (localApprox_nonneg _ _ _ _ _ _) _)
    refine pow_le_pow_left₀ (by positivity) ?_ _
    exact mul_le_mul_of_nonneg_left hmax (by positivity)
  -- the approximation class makes the surviving product exponentially small
  have hTD : ∀ a : ↥Sinf ⊕ ↥Sfin, T * D ≤ ∑ j, (ν a j : ℝ) * logHeight₁ (β j) := by
    intro a
    have hsum : ((ν a).sum fun j k ↦ (k : ℝ) / d j) = ∑ j, (ν a j : ℝ) / d j :=
      Finsupp.sum_fintype _ _ fun j ↦ by simp
    have h1 : ∀ j, ((ν a j : ℝ) / d j) * D ≤ (ν a j : ℝ) * logHeight₁ (β j) := by
      intro j
      have hd0 : (0 : ℝ) < d j := by exact_mod_cast hd j
      have hq : (0 : ℝ) ≤ (ν a j : ℝ) / d j := div_nonneg (Nat.cast_nonneg _) hd0.le
      calc ((ν a j : ℝ) / d j) * D ≤ ((ν a j : ℝ) / d j) * ((d j : ℝ) * logHeight₁ (β j)) :=
            mul_le_mul_of_nonneg_left (hDd j) hq
        _ = (ν a j : ℝ) * logHeight₁ (β j) := by field_simp
    calc T * D ≤ (∑ j, (ν a j : ℝ) / d j) * D := by
          refine mul_le_mul_of_nonneg_right ?_ hD0
          rw [← hsum]
          exact hνT a
      _ = ∑ j, ((ν a j : ℝ) / d j) * D := Finset.sum_mul _ _ _
      _ ≤ ∑ j, (ν a j : ℝ) * logHeight₁ (β j) := Finset.sum_le_sum fun j _ ↦ h1 j
  have hsmall : ∀ a : ↥Sinf ⊕ ↥Sfin, (∏ j, localApprox Sinf Sfin w (α j) a (β j) ^ ν a j)
      ≤ Real.exp (-(κ * lam a * (T * D))) := by
    intro a
    have hc : (0 : ℝ) ≤ κ * lam a := mul_nonneg hκ0 (hlam0 a)
    have hterm : ∀ j, localApprox Sinf Sfin w (α j) a (β j) ^ ν a j
        ≤ Real.exp (-(κ * lam a) * ((ν a j : ℝ) * logHeight₁ (β j))) := by
      intro j
      have hH : (0 : ℝ) < mulHeight₁ (β j) := mulHeight₁_pos _
      calc localApprox Sinf Sfin w (α j) a (β j) ^ ν a j
          ≤ (mulHeight₁ (β j) ^ (-κ * lam a)) ^ ν a j :=
            pow_le_pow_left₀ (localApprox_nonneg _ _ _ _ _ _) (hlocal j a) _
        _ = Real.exp (-(κ * lam a) * ((ν a j : ℝ) * logHeight₁ (β j))) := by
            rw [← Real.rpow_natCast (mulHeight₁ (β j) ^ (-κ * lam a)) (ν a j),
              ← Real.rpow_mul hH.le, Real.rpow_def_of_pos hH, logHeight₁_eq_log_mulHeight₁]
            ring_nf
    calc (∏ j, localApprox Sinf Sfin w (α j) a (β j) ^ ν a j)
        ≤ ∏ j, Real.exp (-(κ * lam a) * ((ν a j : ℝ) * logHeight₁ (β j))) :=
          Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (localApprox_nonneg _ _ _ _ _ _) _)
            fun j _ ↦ hterm j
      _ = Real.exp (∑ j, -(κ * lam a) * ((ν a j : ℝ) * logHeight₁ (β j))) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp (-(κ * lam a * (T * D))) := by
          refine Real.exp_le_exp.mpr ?_
          rw [← Finset.mul_sum, neg_mul]
          exact neg_le_neg (mul_le_mul_of_nonneg_left (hTD a) hc)
  have hsmallprod : (∏ a : ↥Sinf ⊕ ↥Sfin, ∏ j, localApprox Sinf Sfin w (α j) a (β j) ^ ν a j)
      ≤ Real.exp (-(κ * (∑ a : ↥Sinf ⊕ ↥Sfin, lam a) * T * D)) := by
    calc (∏ a : ↥Sinf ⊕ ↥Sfin, ∏ j, localApprox Sinf Sfin w (α j) a (β j) ^ ν a j)
        ≤ ∏ a : ↥Sinf ⊕ ↥Sfin, Real.exp (-(κ * lam a * (T * D))) :=
          Finset.prod_le_prod₀ (fun a _ ↦ Finset.prod_nonneg fun j _ ↦
            pow_nonneg (localApprox_nonneg _ _ _ _ _ _) _) fun a _ ↦ hsmall a
      _ = Real.exp (∑ a : ↥Sinf ⊕ ↥Sfin, -(κ * lam a * (T * D))) := (Real.exp_sum _ _).symm
      _ = Real.exp (-(κ * (∑ a : ↥Sinf ⊕ ↥Sfin, lam a) * T * D)) := by
          congr 1
          have hrw : ∀ a : ↥Sinf ⊕ ↥Sfin, -(κ * lam a * (T * D)) = lam a * (-(κ * (T * D))) :=
            fun a ↦ by ring
          simp only [hrw, ← Finset.sum_mul]
          ring
  -- the constants, collected
  have hbase0 : (0 : ℝ) < Mbox ^ 2 * 4 ^ n * Pα :=
    mul_pos (mul_pos (pow_pos hMbox0 2) (by positivity)) hPα0
  have hprodS : (∏ a : ↥Sinf ⊕ ↥Sfin,
      (Mbox * (Mbox * 4 ^ n
          * (∏ j, max (w (sPlaceAbsValue a) (α j (sPlaceAbsValue a))) 1 ^ d j) ^ 2
        * ∏ j, min 1 (w (sPlaceAbsValue a)
            (algebraMap K F (β j) - α j (sPlaceAbsValue a))) ^ ν a j)) ^ sPlaceWeight a)
      ≤ (Mbox ^ 2 * 4 ^ n * Pα) ^ Wsum
        * Real.exp (-(κ * (∑ a : ↥Sinf ⊕ ↥Sfin, lam a) * T * D)) := by
    calc (∏ a : ↥Sinf ⊕ ↥Sfin,
        (Mbox * (Mbox * 4 ^ n
            * (∏ j, max (w (sPlaceAbsValue a) (α j (sPlaceAbsValue a))) 1 ^ d j) ^ 2
          * ∏ j, min 1 (w (sPlaceAbsValue a)
              (algebraMap K F (β j) - α j (sPlaceAbsValue a))) ^ ν a j)) ^ sPlaceWeight a)
        ≤ ∏ a : ↥Sinf ⊕ ↥Sfin, ((Mbox ^ 2 * 4 ^ n * Pα) ^ sPlaceWeight a
            * ∏ j, localApprox Sinf Sfin w (α j) a (β j) ^ ν a j) :=
          Finset.prod_le_prod₀ (fun a _ ↦ pow_nonneg (mul_nonneg hMbox0.le (hg0 a)) _)
            fun a _ ↦ hstep a
      _ = (Mbox ^ 2 * 4 ^ n * Pα) ^ Wsum
            * ∏ a : ↥Sinf ⊕ ↥Sfin, ∏ j, localApprox Sinf Sfin w (α j) a (β j) ^ ν a j := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hWdef]
      _ ≤ (Mbox ^ 2 * 4 ^ n * Pα) ^ Wsum
            * Real.exp (-(κ * (∑ a : ↥Sinf ⊕ ↥Sfin, lam a) * T * D)) :=
          mul_le_mul_of_nonneg_left hsmallprod (pow_nonneg hbase0.le _)
  -- the multiplicative form of the final inequality
  have hQh0 : (0 : ℝ) < Q.mulHeight := MvPolynomial.mulHeight_pos Q
  have hprodH0 : (0 : ℝ) < ∏ j, mulHeight₁ (β j) ^ d j :=
    Finset.prod_pos fun j _ ↦ pow_pos (mulHeight₁_pos _) _
  have hA0 : (0 : ℝ) < Mbox ^ totalWeight K * Q.mulHeight * (∏ j, mulHeight₁ (β j) ^ d j) :=
    mul_pos (mul_pos (pow_pos hMbox0 _) hQh0) hprodH0
  have hB0 : (0 : ℝ) < (Mbox ^ 2 * 4 ^ n * Pα) ^ Wsum := pow_pos hbase0 _
  have hfinal : 1 ≤ (Mbox ^ totalWeight K * Q.mulHeight * (∏ j, mulHeight₁ (β j) ^ d j))
      * ((Mbox ^ 2 * 4 ^ n * Pα) ^ Wsum
        * Real.exp (-(κ * (∑ a : ↥Sinf ⊕ ↥Sfin, lam a) * T * D))) :=
    le_trans hglob (mul_le_mul_of_nonneg_left hprodS hA0.le)
  have hexp : Real.exp (κ * (∑ a : ↥Sinf ⊕ ↥Sfin, lam a) * T * D)
      ≤ Mbox ^ totalWeight K * Q.mulHeight * (∏ j, mulHeight₁ (β j) ^ d j)
        * (Mbox ^ 2 * 4 ^ n * Pα) ^ Wsum := by
    calc Real.exp (κ * (∑ a : ↥Sinf ⊕ ↥Sfin, lam a) * T * D)
        = 1 * Real.exp (κ * (∑ a : ↥Sinf ⊕ ↥Sfin, lam a) * T * D) := (one_mul _).symm
      _ ≤ ((Mbox ^ totalWeight K * Q.mulHeight * (∏ j, mulHeight₁ (β j) ^ d j))
            * ((Mbox ^ 2 * 4 ^ n * Pα) ^ Wsum
              * Real.exp (-(κ * (∑ a : ↥Sinf ⊕ ↥Sfin, lam a) * T * D))))
            * Real.exp (κ * (∑ a : ↥Sinf ⊕ ↥Sfin, lam a) * T * D) :=
          mul_le_mul_of_nonneg_right hfinal (Real.exp_pos _).le
      _ = (Mbox ^ totalWeight K * Q.mulHeight * (∏ j, mulHeight₁ (β j) ^ d j)
            * (Mbox ^ 2 * 4 ^ n * Pα) ^ Wsum)
            * (Real.exp (-(κ * (∑ a : ↥Sinf ⊕ ↥Sfin, lam a) * T * D))
              * Real.exp (κ * (∑ a : ↥Sinf ⊕ ↥Sfin, lam a) * T * D)) := by ring
      _ = Mbox ^ totalWeight K * Q.mulHeight * (∏ j, mulHeight₁ (β j) ^ d j)
            * (Mbox ^ 2 * 4 ^ n * Pα) ^ Wsum := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  -- take logarithms
  have hM0 : Mbox ≠ 0 := hMbox0.ne'
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rw [Real.log_exp] at hlog
  have e1 : Real.log (Mbox ^ totalWeight K) = (totalWeight K : ℝ) * Real.log Mbox :=
    Real.log_pow _ _
  have e2 : Real.log (∏ j, mulHeight₁ (β j) ^ d j) = ∑ j, (d j : ℝ) * logHeight₁ (β j) := by
    rw [Real.log_prod fun j _ ↦ pow_ne_zero (d j) (mulHeight₁_pos (β j)).ne']
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.log_pow, logHeight₁_eq_log_mulHeight₁]
  have ePα : Real.log Pα = ∑ j, 2 * (d j : ℝ) * Real.log (Cα j) := by
    rw [hPαdef, Real.log_prod fun j _ ↦ pow_ne_zero _ (hCα0 j).ne']
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.log_pow]
      push_cast
      ring
  have e3 : Real.log ((Mbox ^ 2 * 4 ^ n * Pα) ^ Wsum)
      = (Wsum : ℝ) * (2 * Real.log Mbox + (n : ℝ) * Real.log 4 + Real.log Pα) := by
    rw [Real.log_pow, Real.log_mul (mul_pos (pow_pos hMbox0 2) (by positivity)).ne' hPα0.ne',
      Real.log_mul (pow_ne_zero _ hM0) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [Real.log_mul hA0.ne' hB0.ne',
    Real.log_mul (mul_pos (pow_pos hMbox0 _) hQh0).ne' hprodH0.ne',
    Real.log_mul (pow_ne_zero _ hM0) hQh0.ne', e1, e2, e3, ePα] at hlog
  have hlogMbox : Real.log Mbox = ∑ j, Real.log ((d j : ℝ) + 1) := by
    rw [hMboxdef, Real.log_prod fun j _ ↦ by positivity]
  have hncast : (n : ℝ) = ∑ j, (d j : ℝ) := by rw [hndef]; push_cast; ring
  have hWcast : (Wsum : ℝ) = ∑ a : ↥Sinf ⊕ ↥Sfin, (sPlaceWeight a : ℝ) := by
    rw [hWdef]; push_cast; ring
  have hsplit : ∑ j, (d j : ℝ) * (Real.log 4 + 2 * Real.log (Cα j))
      = (∑ j, (d j : ℝ)) * Real.log 4 + ∑ j, 2 * (d j : ℝ) * Real.log (Cα j) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlogMbox, hncast, hWcast] at hlog
  rw [hsplit]
  linarith [hlog]

end NumberField

end

end Upstream80

-- Upstream file DiophantineApproximation/RothTheorem.lean
section Upstream81
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






/-!
# Roth's theorem

**Roth's theorem** (Bombieri–Gubler, Theorem 6.4.1; Roth 1955 over `ℚ` at one place, Ridout 1958
over `ℚ` at several, Lang over a number field). Let `K` be a number field, `S` a finite set of
places of `K` carried as two typed finsets, `F / K` a finite extension, `w v` an absolute value of
`F` over `v` and `α v ∈ F` a target for each `v ∈ S`. Then for every `κ > 2` the set of `β ∈ K`
with

```text
(∏ v ∈ S∞, min 1 |β − α v|_v ^ mult v) * ∏ v ∈ S₀, min 1 |β − α v|_v  ≤  H(β) ^ (−κ)
```

is finite. Heights are Mathlib's relative ones, so this is the book's statement raised to the
power `[K : ℚ]`; every quantity in it is homogeneous of the same degree and the inequality reads
the same in either normalisation.

The proof is the book's, in five steps, and the file is only their assembly:

* **Step 0** (`DiophantineApproximation/RothClass.lean`, on Layer 3.1): discard the finitely many
  `β` of height `1` and the at most `|S|` that equal a target, classify the rest by Mahler's
  reduction, and take an `(L, M)`-independent sequence inside one class. What comes out is a
  vector of exponents `λ` with `∑ a, λ a ≥ 1 − |S| / N` such that every member of the sequence
  satisfies `min 1 |β − α_a|_a ^ w_a ≤ H(β) ^ (−κ λ a)`.
* **Steps I and II** (`DiophantineApproximation/RothAuxiliary.lean`, on Layers 2.6 and 2.7): build
  the auxiliary polynomial at the multidegree `d j = ⌈D / h(β j)⌉` and differentiate it until it
  survives at `β`.
* **Steps III to V** (`DiophantineApproximation/RothKeyInequality.lean`, on Layers 2.1 and 0.3):
  bound the value at every place, multiply by the product formula, and compare.

The parameters are chosen in the book's order — `ε` and `N` from `κ`, then the number of variables
`m + 1` from the feasibility of the index theorem, then `L` and `M`, then the solutions, and only
then `D`. Everything chosen before `L` is a definition depending on `κ`, `|S|` and `[F : K]`
alone, and Steps I to V are proved as a statement about a chain already in hand, in which every
member carries its own targets, `NumberField.roth_no_moving_chain`: no chain of `m + 1` solutions
in one approximation class, with heights growing by the ratio `M`, has targets small against it.
Its constant case is `NumberField.roth_no_chain` — above a height `L` there is no
`(L, M)`-independent chain of solutions in one class — and Roth's theorem is that statement fed
by Step 0.

## Main definitions

* `NumberField.rothEps`, `NumberField.rothClassSize`, `NumberField.rothChainLength` and
  `NumberField.rothRatio`: the `ε`, the `N`, the `m` and the `M` of the proof.
* `NumberField.rothDelta` and `NumberField.rothThreshold`: the `δ` of the core with moving
  targets and the threshold `L` above which no chain exists, both closed forms.

## Main results

* `NumberField.finite_setOf_prod_min_one_le`: **Layer 3.2**, Roth's theorem.
* `NumberField.roth_no_moving_chain`: **the core of the proof, with moving targets** — no chain
  of `rothChainLength κ |S| [F : K] + 1` solutions in one class, each with its own targets, has
  `1 + ∑ v, h(α j v) ≤ δ h(β j)` throughout — which is what Layer 3.8 consumes.
* `NumberField.roth_no_chain`: its constant case — no chain above the height
  `L = rothThreshold` — which is what Layer 3.7 counts with.
* `NumberField.max_apply_one_le_mulHeight₁_sPlaceAbsValue`: the size of a target at a place of
  `S` is at most its height.
* `Real.exists_le_and_mul_log_add_lt`: the elementary fact that replaces the book's `D → ∞`.

## Implementation notes

⚠ **Nothing tends to infinity.** The book lets `D → ∞` and reads off `(6.22)`; here every error
term is explicit, the only one that is not `O(D / L)` is `([K : ℚ] + 2 ∑ a, w_a) log (D + 2)`, and
one `D` large enough is produced by hand. That is also why no filter, no `IsLittleO` and no
`Tendsto` appears anywhere in Layer 3.2.

⚠ **The two degenerate families of solutions are discarded by Northcott and by injectivity.** A
`β` of height at most `1` has no logarithmic profile, and a `β` equal to a target at some place has
local factor `0` there; the first set is finite by Northcott, the second has at most one element
per place, and an infinite solution set stays infinite after both are removed. This is the book's
"non-trivial approximation".

⚠ **`κ > 2` enters exactly once**, through `1 / κ < 1 / 2`: it is what leaves room for the two
losses `4 ε` and `|S| / N`, and the contradiction is `κ (1 − |S| / N) (1/2 − 4 ε) > 1`. No other
step uses the value of `κ`.

⚠ **The proof was restructured for Layer 3.7, and the theorem did not change.** Layer 3.2 first
proved Roth's theorem as one proof by contradiction, with `ε`, `N` and `m` obtained from
existentials inside it. Counting solutions needs the chain statement with its parameters in view,
so the parameters became definitions and the steps after Step 0 became
`NumberField.roth_no_chain`; the statement of `NumberField.finite_setOf_prod_min_one_le` is
unchanged. From outside, the targets enter only through `L`: the length `m`, the ratio `M` and
the class size `N` do not see them.

⚠ **It was restructured again for Layer 3.8, and none of this file's public statements changed.**
The core now takes a chain whose members have their own targets: Steps I and II put the index at the
point `(α 0 v, …, α m v)`, Steps III to V take one target and one size bound per coordinate, and the
condition on the targets is `1 + ∑ v, h(α j v) ≤ δ h(β j)` with `δ` independent of them; the
statements of those steps were generalized, and nothing outside Layer 3.2 quotes them. That needs
the size `|α j v|_v` bounded by the height, which the fixed-target proof could leave as a constant:
`NumberField.max_apply_one_le_mulHeight₁_sPlaceAbsValue`, from Layer 0.1's classification.
`NumberField.roth_no_chain` is then the constant case, with `L = [K : ℚ] (1 + ∑ v, h(α v)) / δ`.

⚠ **`δ` and `L` are definitions, not existentials.** They are milestone Q0.1 of the
`QuantitativeSubspace` roadmap. The core used to produce `δ` inside the proof, as the smaller of
two margins. It now takes `δ` as a parameter, together with the two inequalities it has to
satisfy, and `NumberField.rothDelta` is a closed form meeting both. The total weight
`∑ v ∈ S, mult v` of the places is bounded by `2 |S|` (`NumberField.sum_sPlaceWeight_le`), so
`δ` does not depend on which places are complex. The price is a smaller `δ`, and hence a larger
`L`, when `S` has real places.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Theorem 6.4.1 and §6.4.2 to §6.4.10; Theorem 6.5.2 for the core with moving targets.

This is Layer 3.2 of the `DiophantineApproximation` roadmap.
-/

section

open Height MvPolynomial Module

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

/-! ### The parameters

Everything the proof chooses before it sees a solution, as functions of `κ`, of the number `s`
of places and of `r = [F : K]`. The choices are the book's up to constants, and nothing here
depends on `K` or on the targets: that is what lets Layer 3.7 count solutions with a bound that
does not either.
-/

/-- **The `ε` of Roth's proof**, `(1 / 2 − 1 / κ) / 16`. It is positive exactly when `κ > 2`, and
it leaves room for the two losses `4 ε` of Roth's lemma and `|S| / N` of the classification. -/
noncomputable def rothEps (κ : ℝ) : ℝ := (1 / 2 - 1 / κ) / 16

/-- **The size `1 / N` of the approximation classes of Roth's proof**, as the integer `N`: large
enough that the loss `|S| / N` in (6.10) is at most half the margin `1 / 2 − 1 / κ`. -/
noncomputable def rothClassSize (κ : ℝ) (s : ℕ) : ℕ := ⌈2 * (s : ℝ) / (1 / 2 - 1 / κ)⌉₊ + 1

/-- **The length of the longest chain Roth's proof allows**: the proof uses one more variable than
this, and no `(L, M)`-independent chain of `rothChainLength κ s r + 1` solutions lies in one
approximation class. The number is the book's `log (2 r |S|) / (6 ε ^ 2)`, from the feasibility
of the index theorem. -/
noncomputable def rothChainLength (κ : ℝ) (s r : ℕ) : ℕ :=
  ⌈Real.log (2 * (r : ℝ) * s + 1) / (6 * rothEps κ ^ 2)⌉₊

/-- **The ratio `M` of `(L, M)`-independence in Roth's proof**, `2 / ε ^ (2 ^ m)`: the heights of
consecutive members of a chain must grow at least this fast for Roth's lemma to apply. -/
noncomputable def rothRatio (κ : ℝ) (s r : ℕ) : ℝ := 2 / rothEps κ ^ 2 ^ rothChainLength κ s r

/-- **The `δ` of Roth's proof with moving targets**: targets whose heights add up to at most
`δ h(β) − 1` are small enough for Steps I to V. It is the smaller of two margins:
- `σ / (12 (m + 1))`, what Roth's lemma leaves, with `σ = ε ^ (2 ^ m)` and
  `m = rothChainLength κ s r`;
- `(Θ − 1) / (2 (8 [F : ℚ] s + 8))`, what the final comparison leaves, with
  `Θ = κ (1 − s / N) (1 / 2 − 4 ε)` and `N = rothClassSize κ s`.

It depends on `κ`, `s = |S|`, `r = [F : K]` and `rF = [F : ℚ]` alone. The weights of the
places are bounded by `2`, so no dependence on which places are complex remains. -/
noncomputable def rothDelta (κ : ℝ) (s r : ℕ) (rF : ℝ) : ℝ :=
  min (rothEps κ ^ 2 ^ rothChainLength κ s r / (12 * ((rothChainLength κ s r : ℝ) + 1)))
    ((κ * (1 - (s : ℝ) / rothClassSize κ s) * (1 / 2 - 4 * rothEps κ) - 1)
      / (2 * (8 * rF * s + 8)))

/-- The three facts about `rothEps` that the proof uses. -/
theorem rothEps_spec {κ : ℝ} (hκ : 2 < κ) :
    0 < rothEps κ ∧ rothEps κ < 1 / 2 ∧ 0 < 1 / 2 - 4 * rothEps κ := by
  have hκ0 : (0 : ℝ) < κ := by linarith
  have hη0 : 0 < 1 / 2 - 1 / κ := by
    have h : 1 / κ < 1 / 2 := by
      rw [div_lt_div_iff₀ hκ0 two_pos]
      linarith
    linarith
  have hη1 : 1 / 2 - 1 / κ < 1 / 2 := by
    have : (0 : ℝ) < 1 / κ := by positivity
    linarith
  unfold rothEps
  exact ⟨by positivity, by linarith, by linarith⟩

/-- **The class size is admissible**: `κ (1 − s / N) (1 / 2 − 4 ε) > 1`, which is the inequality
Step V contradicts. -/
theorem rothClassSize_spec {κ : ℝ} (hκ : 2 < κ) (s : ℕ) :
    0 < rothClassSize κ s ∧ (s : ℝ) / rothClassSize κ s ≤ 1 ∧
      1 < κ * (1 - (s : ℝ) / rothClassSize κ s) * (1 / 2 - 4 * rothEps κ) := by
  have hκ0 : (0 : ℝ) < κ := by linarith
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = 1 / 2 - 1 / κ := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hηdef]
    have h : 1 / κ < 1 / 2 := by
      rw [div_lt_div_iff₀ hκ0 two_pos]
      linarith
    linarith
  have hη1 : η < 1 / 2 := by
    rw [hηdef]
    have : (0 : ℝ) < 1 / κ := by positivity
    linarith
  have hε : rothEps κ = η / 16 := by rw [rothEps, hηdef]
  have hNdef : (rothClassSize κ s : ℝ) = (⌈2 * (s : ℝ) / η⌉₊ : ℝ) + 1 := by
    rw [rothClassSize, hηdef]
    push_cast
    ring
  have hNbig : 2 * (s : ℝ) / η < (rothClassSize κ s : ℝ) := by
    rw [hNdef]
    linarith [Nat.le_ceil (2 * (s : ℝ) / η)]
  have hNpos : (0 : ℝ) < (rothClassSize κ s : ℝ) := by
    rw [hNdef]
    positivity
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
  rw [div_lt_iff₀ hη0] at hNbig
  refine ⟨Nat.succ_pos _, ?_, ?_⟩
  · rw [div_le_one hNpos]
    nlinarith [mul_lt_mul_of_pos_left hη1 hNpos]
  rw [hε]
  set N : ℝ := (rothClassSize κ s : ℝ) with hN
  have hx : (s : ℝ) / N < η / 2 := by
    rw [div_lt_div_iff₀ hNpos two_pos]
    linarith
  have hx0 : (0 : ℝ) ≤ (s : ℝ) / N := by positivity
  have h1 : (1 / 2 - 4 * (η / 16)) - (s : ℝ) / N
      ≤ (1 - (s : ℝ) / N) * (1 / 2 - 4 * (η / 16)) := by nlinarith
  have hinv : κ * (1 / κ) = 1 := by field_simp
  have hstep1 : κ * ((1 / 2 - 4 * (η / 16)) - (s : ℝ) / N)
      ≤ κ * ((1 - (s : ℝ) / N) * (1 / 2 - 4 * (η / 16))) :=
    mul_le_mul_of_nonneg_left h1 hκ0.le
  have hk : 1 / κ < (1 / 2 - 4 * (η / 16)) - (s : ℝ) / N := by
    have hkk : 1 / κ = 1 / 2 - η := by rw [hηdef]; ring
    rw [hkk]
    linarith
  have hstep2 : 1 < κ * ((1 / 2 - 4 * (η / 16)) - (s : ℝ) / N) := by
    calc (1 : ℝ) = κ * (1 / κ) := hinv.symm
      _ < κ * ((1 / 2 - 4 * (η / 16)) - (s : ℝ) / N) := mul_lt_mul_of_pos_left hk hκ0
  rw [mul_assoc]
  linarith

/-- **The chain length is feasible for the index theorem**: `r s e ^ {−6 (m + 1) ε ^ 2} < 1 / 2`,
the book's `r V_m(t) < 1 / 2` after Lemma 6.3.5. -/
theorem rothChainLength_spec {κ : ℝ} (hκ : 2 < κ) (s r : ℕ) :
    (r : ℝ) * s * Real.exp (-(6 * ((rothChainLength κ s r : ℝ) + 1) * rothEps κ ^ 2)) < 1 / 2 := by
  obtain ⟨hε0, -, -⟩ := rothEps_spec hκ
  set ε := rothEps κ with hεdef
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
  have hY : (0 : ℝ) < 2 * (r : ℝ) * s + 1 := by positivity
  have hε2 : (0 : ℝ) < 6 * ε ^ 2 := by positivity
  have hm : (rothChainLength κ s r : ℝ)
      = (⌈Real.log (2 * (r : ℝ) * s + 1) / (6 * ε ^ 2)⌉₊ : ℝ) := by
    rw [rothChainLength]
  rw [hm]
  have hmbig : Real.log (2 * (r : ℝ) * s + 1)
      < 6 * ((⌈Real.log (2 * (r : ℝ) * s + 1) / (6 * ε ^ 2)⌉₊ : ℝ) + 1) * ε ^ 2 := by
    have h := Nat.le_ceil (Real.log (2 * (r : ℝ) * s + 1) / (6 * ε ^ 2))
    rw [div_le_iff₀ hε2] at h
    nlinarith
  have h1 : Real.exp (-(6 * ((⌈Real.log (2 * (r : ℝ) * s + 1)
        / (6 * ε ^ 2)⌉₊ : ℝ) + 1) * ε ^ 2))
      ≤ 1 / (2 * (r : ℝ) * s + 1) := by
    rw [show (1 : ℝ) / (2 * (r : ℝ) * s + 1)
        = Real.exp (-(Real.log (2 * (r : ℝ) * s + 1))) by
      rw [Real.exp_neg, Real.exp_log hY, one_div]]
    exact Real.exp_le_exp.mpr (by linarith)
  calc (r : ℝ) * s * Real.exp (-(6 * ((⌈Real.log
          (2 * (r : ℝ) * s + 1) / (6 * ε ^ 2)⌉₊ : ℝ) + 1) * ε ^ 2))
      ≤ (r : ℝ) * s * (1 / (2 * (r : ℝ) * s + 1)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((r : ℝ) * s) / (2 * (r : ℝ) * s + 1) := by rw [mul_one_div]
    _ < 1 / 2 := by
        rw [div_lt_div_iff₀ hY two_pos]
        nlinarith

/-- The ratio of a chain is at least `1`, so the heights along a chain increase. -/
theorem one_le_rothRatio {κ : ℝ} (hκ : 2 < κ) (s r : ℕ) : 1 ≤ rothRatio κ s r := by
  obtain ⟨hε0, hε1, -⟩ := rothEps_spec hκ
  have hσ0 : 0 < rothEps κ ^ 2 ^ rothChainLength κ s r := pow_pos hε0 _
  have hσ1 : rothEps κ ^ 2 ^ rothChainLength κ s r ≤ 1 / 2 :=
    le_trans (pow_le_of_le_one hε0.le (by linarith) (by positivity)) hε1.le
  rw [rothRatio, le_div_iff₀ hσ0]
  linarith

/-- The three facts about `rothDelta` that the proof uses: it is positive, and it fits under both
margins. -/
theorem rothDelta_spec {κ : ℝ} (hκ : 2 < κ) (s r : ℕ) {rF : ℝ} (hrF : 0 ≤ rF) :
    0 < rothDelta κ s r rF ∧
      12 * ((rothChainLength κ s r : ℝ) + 1) * rothDelta κ s r rF
        ≤ rothEps κ ^ 2 ^ rothChainLength κ s r ∧
      2 * (8 * rF * s + 8) * rothDelta κ s r rF
        ≤ κ * (1 - (s : ℝ) / rothClassSize κ s) * (1 / 2 - 4 * rothEps κ) - 1 := by
  obtain ⟨hε0, -, -⟩ := rothEps_spec hκ
  have hΘ := (rothClassSize_spec hκ s).2.2
  have hm : (0 : ℝ) < (rothChainLength κ s r : ℝ) + 1 := by positivity
  have hW : (0 : ℝ) < 2 * (8 * rF * s + 8) := by positivity
  refine ⟨lt_min (by positivity) (div_pos (by linarith) hW), ?_, ?_⟩
  · rw [← le_div_iff₀' (by positivity)]
    exact min_le_left _ _
  · rw [← le_div_iff₀' hW]
    exact min_le_right _ _

/-- **`rothDelta` is positive** for `κ > 2`. -/
theorem rothDelta_pos {κ : ℝ} (hκ : 2 < κ) (s r : ℕ) {rF : ℝ} (hrF : 0 ≤ rF) :
    0 < rothDelta κ s r rF :=
  (rothDelta_spec hκ s r hrF).1

/-! ### The core of the proof -/

/-- **The size of a target is bounded by its height** at every place of `S`: the absolute value
`w v` lies over `v`, so by Layer 0.1 it is an infinite place of `F` or a root of a finite one. -/
theorem max_apply_one_le_mulHeight₁_sPlaceAbsValue {Sinf : Finset (InfinitePlace K)}
    {Sfin : Finset (FinitePlace K)} {w : AbsoluteValue K ℝ → AbsoluteValue F ℝ}
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (a : ↥Sinf ⊕ ↥Sfin) (x : F) : max (w (sPlaceAbsValue a) x) 1 ≤ mulHeight₁ x := by
  rcases a with v | v
  · have := hwInf v.1 v.2
    exact max_apply_one_le_mulHeight₁_of_liesOver_infinitePlace v.1 (w v.1.1) x
  · have := hwFin v.1 v.2
    exact max_apply_one_le_mulHeight₁_of_liesOver_finitePlace v.1 (w v.1.1) x

/-- The core of Roth's proof at arbitrary admissible parameters: Steps I to V, applied to a chain
that is already in hand, each member of which carries its own targets. -/
private theorem roth_no_moving_chain_aux (Sinf : Finset (InfinitePlace K))
    (Sfin : Finset (FinitePlace K)) (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    {κ : ℝ} (hκ0 : 0 < κ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hε4 : 0 < 1 / 2 - 4 * ε) {N : ℕ}
    (hΘ : 1 < κ * (1 - ((Sinf.card + Sfin.card : ℕ) : ℝ) / N) * (1 / 2 - 4 * ε)) {mnum : ℕ}
    (hfeasA : (finrank K F : ℝ) * ((Sinf.card + Sfin.card : ℕ) : ℝ)
      * Real.exp (-(6 * ((mnum : ℝ) + 1) * ε ^ 2)) < 1 / 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδσ : 12 * ((mnum : ℝ) + 1) * δ ≤ ε ^ 2 ^ mnum)
    (hδΘ : 2 * (8 * (finrank ℚ F : ℝ) * ((Sinf.card + Sfin.card : ℕ) : ℝ) + 8) * δ
      ≤ κ * (1 - ((Sinf.card + Sfin.card : ℕ) : ℝ) / N) * (1 / 2 - 4 * ε) - 1) :
    ∀ lam : (↥Sinf ⊕ ↥Sfin) → ℝ, (∀ a, 0 ≤ lam a) →
      1 - ((Sinf.card + Sfin.card : ℕ) : ℝ) / N ≤ ∑ a, lam a →
      ∀ (α : Fin (mnum + 1) → AbsoluteValue K ℝ → F) (β : Fin (mnum + 1) → K),
        (∀ j, 1 + ∑ a : ↥Sinf ⊕ ↥Sfin, absLogHeight₁ (α j (sPlaceAbsValue a))
          ≤ δ * absLogHeight₁ (β j)) →
        (∀ j : Fin mnum, 2 / ε ^ 2 ^ mnum * logHeight₁ (β j.castSucc) ≤ logHeight₁ (β j.succ)) →
        ¬ ∀ j a, localApprox Sinf Sfin w (α j) a (β j) ≤ mulHeight₁ (β j) ^ (-κ * lam a) := by
  have hwA : ∀ a : ↥Sinf ⊕ ↥Sfin, (w (sPlaceAbsValue a)).LiesOver (sPlaceAbsValue a) := by
    rintro (v | v)
    · exact hwInf v v.2
    · exact hwFin v v.2
  set SA : ℕ := Sinf.card + Sfin.card with hSAdef
  have hSAcard : Fintype.card (↥Sinf ⊕ ↥Sfin) = SA := by
    rw [hSAdef, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  clear_value SA
  set Θ : ℝ := κ * (1 - (SA : ℝ) / N) * (1 / 2 - 4 * ε) with hΘdef
  clear_value Θ
  have hΘ1 : (0 : ℝ) < Θ - 1 := by linarith
  rw [← hSAcard] at hfeasA
  -- the parameters that do not see the chain
  set σ : ℝ := ε ^ 2 ^ mnum with hσdef
  have hσ0 : (0 : ℝ) < σ := pow_pos hε0 _
  have hσ1 : σ ≤ 1 / 2 := by
    rw [hσdef]
    calc ε ^ 2 ^ mnum ≤ ε ^ 1 := pow_le_pow_of_le_one hε0.le (by linarith) Nat.one_le_two_pow
      _ = ε := pow_one _
      _ ≤ 1 / 2 := hε1.le
  clear_value σ
  set tw : ℕ := totalWeight K with htwdef
  have htw1 : (1 : ℝ) ≤ (tw : ℝ) := by
    rw [htwdef]
    exact_mod_cast totalWeight_pos K
  clear_value tw
  set Wsum : ℕ := ∑ a : ↥Sinf ⊕ ↥Sfin, sPlaceWeight a with hWdef
  clear_value Wsum
  set rF : ℝ := (finrank ℚ F : ℝ) with hrFdef
  have hrF1 : (1 : ℝ) ≤ rF := by
    rw [hrFdef]
    exact_mod_cast Module.finrank_pos
  set Mind : ℝ := 2 / σ with hMdef
  have hM1 : (1 : ℝ) ≤ Mind := by
    rw [hMdef, le_div_iff₀ hσ0]
    linarith
  clear_value Mind
  have hm1 : (0 : ℝ) < (mnum : ℝ) + 1 := by positivity
  have hW0 : (0 : ℝ) ≤ (Wsum : ℝ) := Nat.cast_nonneg _
  have hWle : (Wsum : ℝ) ≤ 2 * (SA : ℝ) := by
    rw [hWdef, hSAdef]
    exact_mod_cast sum_sPlaceWeight_le
  have hδΘ : 2 * (4 * rF * (Wsum : ℝ) + 8) * δ ≤ Θ - 1 := by
    have h1 : 4 * rF * (Wsum : ℝ) ≤ 8 * rF * (SA : ℝ) := by nlinarith
    have h2 : 2 * (4 * rF * (Wsum : ℝ) + 8) * δ ≤ 2 * (8 * rF * (SA : ℝ) + 8) * δ :=
      mul_le_mul_of_nonneg_right (by linarith) hδ0.le
    linarith
  have hδ1 : δ ≤ 1 := by
    have := mul_nonneg (Nat.cast_nonneg mnum : (0 : ℝ) ≤ mnum) hδ0.le
    linarith
  intro lam hlam0 hlamsum α β hαβ hchain hblocal
  -- the heights of the targets, against the heights of the chain
  set Hα : Fin (mnum + 1) → ℝ :=
    fun j ↦ ∑ a : ↥Sinf ⊕ ↥Sfin, absLogHeight₁ (α j (sPlaceAbsValue a)) with hHαdef
  have hHα0 : ∀ j, 0 ≤ Hα j := fun j ↦ Finset.sum_nonneg fun a _ ↦ absLogHeight₁_nonneg _
  have hsingle : ∀ j a, absLogHeight₁ (α j (sPlaceAbsValue a)) ≤ Hα j := fun j a ↦
    Finset.single_le_sum (f := fun b : ↥Sinf ⊕ ↥Sfin ↦ absLogHeight₁ (α j (sPlaceAbsValue b)))
      (fun b _ ↦ absLogHeight₁_nonneg _) (Finset.mem_univ a)
  have hαβ' : ∀ j, 1 + Hα j ≤ δ * absLogHeight₁ (β j) := fun j ↦ hαβ j
  have hfrK : (0 : ℝ) < (finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have habs : ∀ j, (tw : ℝ) * absLogHeight₁ (β j) = logHeight₁ (β j) := fun j ↦ by
    rw [absLogHeight₁_eq_inv_mul, htwdef, totalWeight_eq_finrank, logHeight₁_eq_log_mulHeight₁]
    field_simp
  have habsF : ∀ x : F, Real.log (mulHeight₁ x) = rF * absLogHeight₁ x := fun x ↦ by
    have hfrF : (0 : ℝ) < (finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
    rw [absLogHeight₁_eq_inv_mul, hrFdef]
    field_simp
  have hsmall : ∀ j, (tw : ℝ) * (1 + Hα j) ≤ δ * logHeight₁ (β j) := fun j ↦ by
    rw [← habs j]
    have h := mul_le_mul_of_nonneg_left (hαβ' j) (by linarith : (0 : ℝ) ≤ (tw : ℝ))
    linarith
  have hβpos : ∀ j, 0 < logHeight₁ (β j) := fun j ↦ by
    have h1 := hsmall j
    have h2 : (0 : ℝ) < (tw : ℝ) * (1 + Hα j) := by
      have := hHα0 j
      positivity
    by_contra hneg
    push Not at hneg
    have h3 := mul_le_mul_of_nonneg_left hneg hδ0.le
    linarith
  have hβ1 : ∀ j, (1 : ℝ) ≤ logHeight₁ (β j) := fun j ↦ by
    have h1 := hsmall j
    have h2 : (1 : ℝ) ≤ (tw : ℝ) * (1 + Hα j) :=
      one_le_mul_of_one_le_of_one_le htw1 (by linarith [hHα0 j])
    have h3 := mul_le_mul_of_nonneg_right hδ1 (hβpos j).le
    linarith
  have hmono : Monotone fun j ↦ logHeight₁ (β j) :=
    Fin.monotone_iff_le_succ.mpr fun j ↦
      le_trans (le_mul_of_one_le_left (hβpos _).le hM1) (hchain j)
  set Hmax : ℝ := logHeight₁ (β (Fin.last mnum)) with hHmaxdef
  have hHmax0 : (0 : ℝ) < Hmax := hβpos _
  have hβle : ∀ j : Fin (mnum + 1), logHeight₁ (β j) ≤ Hmax := fun j ↦ hmono (Fin.le_last j)
  clear_value Hmax
  set Hβ : ℝ := ∑ j : Fin (mnum + 1), logHeight₁ (β j) with hHβdef
  have hHβ0 : (0 : ℝ) ≤ Hβ := Finset.sum_nonneg fun j _ ↦ (hβpos j).le
  clear_value Hβ
  -- the targets as points, and the two constants that measure them
  set tgt : (↥Sinf ⊕ ↥Sfin) → Fin (mnum + 1) → F := fun a j ↦ α j (sPlaceAbsValue a)
    with htgtdef
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  set C₁ : Fin (mnum + 1) → ℝ := fun j ↦ Real.log 2 + 1 + Hα j with hC₁def
  have hC₁0 : ∀ j, 0 ≤ C₁ j := fun j ↦ by
    simp only [hC₁def]
    linarith [hHα0 j]
  have hC₁ : ∀ a j, absLogHeight₁ (tgt a j) + Real.log 2 + 1 ≤ C₁ j := fun a j ↦ by
    simp only [htgtdef, hC₁def]
    linarith [hsingle j a]
  have hC₁le : ∀ j, (tw : ℝ) * C₁ j ≤ 2 * δ * logHeight₁ (β j) := fun j ↦ by
    have h := hsmall j
    have h2 : C₁ j ≤ 2 * (1 + Hα j) := by
      simp only [hC₁def]
      linarith [hHα0 j]
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ (tw : ℝ))
    linarith
  set Cα : Fin (mnum + 1) → ℝ := fun j ↦ Real.exp (rF * Hα j) with hCαdef
  have hCα1 : ∀ j, 1 ≤ Cα j := fun j ↦ Real.one_le_exp (by
    have := hHα0 j
    positivity)
  have hCα : ∀ (a : ↥Sinf ⊕ ↥Sfin) j, w (sPlaceAbsValue a) (α j (sPlaceAbsValue a)) ≤ Cα j := by
    intro a j
    have h1 := max_apply_one_le_mulHeight₁_sPlaceAbsValue hwInf hwFin a (α j (sPlaceAbsValue a))
    have h2 : mulHeight₁ (α j (sPlaceAbsValue a)) ≤ Cα j := by
      rw [← Real.exp_log (mulHeight₁_pos _), habsF]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsingle j a) (by linarith))
    exact le_trans (le_max_left _ _) (le_trans h1 h2)
  have hlogCα : ∀ j, Real.log 4 + 2 * Real.log (Cα j) ≤ 2 * rF * δ * logHeight₁ (β j) := by
    intro j
    rw [show Real.log (Cα j) = rF * Hα j from Real.log_exp _]
    have h := hsmall j
    have hlog4 : Real.log 4 ≤ 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      linarith
    have h2 : Real.log 4 + 2 * (rF * Hα j) ≤ 2 * rF * (1 + Hα j) := by linarith
    have h3 : 2 * rF * (1 + Hα j) ≤ 2 * rF * ((tw : ℝ) * (1 + Hα j)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith [hHα0 j]) htw1)
        (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ 2 * rF)
    linarith
  -- Steps I and II
  obtain ⟨D₀, hD₀⟩ := exists_auxiliary_deriv tgt hε0 hε1 hfeasA hC₁0 hC₁
  rw [← hσdef, ← htwdef] at hD₀
  -- a large `D`
  obtain ⟨D, hDbig, hD0, hDlog⟩ := Real.exists_le_and_mul_log_add_lt
    (B := (tw : ℝ) + 2 * (Wsum : ℝ)) (E := Hβ) (c := (Θ - 1) / 2)
    (D₁ := max (((max D₀ 1 : ℕ) : ℝ) * Hmax) (2 * Hmax / σ))
    (by positivity) (by linarith only [hΘ1])
  have hDD₀ : ((max D₀ 1 : ℕ) : ℝ) * Hmax ≤ D := le_trans (le_max_left _ _) hDbig
  have hDσ : 2 * Hmax / σ ≤ D := le_trans (le_max_right _ _) hDbig
  have hmax1 : (1 : ℝ) ≤ ((max D₀ 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right D₀ 1
  have hDH : ∀ j, logHeight₁ (β j) ≤ D := fun j ↦
    le_trans (hβle j) (le_trans (le_mul_of_one_le_left hHmax0.le hmax1) hDD₀)
  -- the multidegree
  set d : Fin (mnum + 1) → ℕ := fun j ↦ ⌈D / logHeight₁ (β j)⌉₊ with hddef
  have hdlow : ∀ j, D / logHeight₁ (β j) ≤ (d j : ℝ) := fun j ↦ Nat.le_ceil _
  have hdhigh : ∀ j, (d j : ℝ) < D / logHeight₁ (β j) + 1 := fun j ↦
    Nat.ceil_lt_add_one (div_nonneg hD0.le (hβpos j).le)
  have hdD : ∀ j, D ≤ (d j : ℝ) * logHeight₁ (β j) := fun j ↦ by
    rw [← div_le_iff₀ (hβpos j)]
    exact hdlow j
  have hdone : ∀ j, (1 : ℝ) ≤ D / logHeight₁ (β j) := fun j ↦ by
    rw [le_div_iff₀ (hβpos j), one_mul]
    exact hDH j
  have hd2 : ∀ j, (d j : ℝ) * logHeight₁ (β j) ≤ 2 * D := fun j ↦ by
    have h : (d j : ℝ) ≤ 2 * (D / logHeight₁ (β j)) := by linarith only [hdhigh j, hdone j]
    calc (d j : ℝ) * logHeight₁ (β j) ≤ 2 * (D / logHeight₁ (β j)) * logHeight₁ (β j) :=
          mul_le_mul_of_nonneg_right h (hβpos j).le
      _ = 2 * D := by rw [mul_assoc, div_mul_cancel₀ D (hβpos j).ne']
  have hdD₀ : ∀ j, max D₀ 1 ≤ d j := fun j ↦ by
    have h1 : ((max D₀ 1 : ℕ) : ℝ) ≤ (d j : ℝ) := by
      calc ((max D₀ 1 : ℕ) : ℝ) ≤ D / Hmax := by rw [le_div_iff₀ hHmax0]; exact hDD₀
        _ ≤ D / logHeight₁ (β j) := by
            rw [div_le_div_iff₀ hHmax0 (hβpos j)]
            exact mul_le_mul_of_nonneg_left (hβle j) hD0.le
        _ ≤ (d j : ℝ) := hdlow j
    exact_mod_cast h1
  have hd1 : ∀ j, 1 ≤ d j := fun j ↦ le_trans (le_max_right D₀ 1) (hdD₀ j)
  -- the degrees drop fast enough for Roth's lemma
  have hratio : ∀ j : Fin mnum, (d j.succ : ℝ) ≤ σ * (d j.castSucc : ℝ) := by
    intro j
    have hsucc : Mind * logHeight₁ (β j.castSucc) ≤ logHeight₁ (β j.succ) := hchain j
    have hquo0 : (0 : ℝ) ≤ σ / 2 * (D / logHeight₁ (β j.castSucc)) :=
      mul_nonneg (by positivity) (div_nonneg hD0.le (hβpos _).le)
    have heq : σ / 2 * (D / logHeight₁ (β j.castSucc))
        * (Mind * logHeight₁ (β j.castSucc)) = D := by
      rw [hMdef, show σ / 2 * (D / logHeight₁ (β j.castSucc))
          * (2 / σ * logHeight₁ (β j.castSucc))
          = σ / 2 * (2 / σ) * (D / logHeight₁ (β j.castSucc) * logHeight₁ (β j.castSucc)) from
        by ring, div_mul_cancel₀ D (hβpos _).ne', show σ / 2 * (2 / σ) = 1 from by field_simp,
        one_mul]
    have hstep : D / logHeight₁ (β j.succ) ≤ σ / 2 * (D / logHeight₁ (β j.castSucc)) := by
      rw [div_le_iff₀ (hβpos _)]
      calc D = σ / 2 * (D / logHeight₁ (β j.castSucc))
              * (Mind * logHeight₁ (β j.castSucc)) := heq.symm
        _ ≤ σ / 2 * (D / logHeight₁ (β j.castSucc)) * logHeight₁ (β j.succ) :=
            mul_le_mul_of_nonneg_left hsucc hquo0
    have hu2 : 2 / σ ≤ D / logHeight₁ (β j.castSucc) := by
      rw [div_le_div_iff₀ hσ0 (hβpos _)]
      rw [div_le_iff₀ hσ0] at hDσ
      linarith only [hDσ, hβle j.castSucc]
    have hone : (1 : ℝ) ≤ σ / 2 * (D / logHeight₁ (β j.castSucc)) := by
      have h := mul_le_mul_of_nonneg_left hu2 (by positivity : (0 : ℝ) ≤ σ / 2)
      rwa [show σ / 2 * (2 / σ) = 1 by field_simp] at h
    calc (d j.succ : ℝ) ≤ D / logHeight₁ (β j.succ) + 1 := (hdhigh _).le
      _ ≤ σ / 2 * (D / logHeight₁ (β j.castSucc)) + 1 := by linarith only [hstep]
      _ ≤ σ * (D / logHeight₁ (β j.castSucc)) := by linarith only [hone]
      _ ≤ σ * (d j.castSucc : ℝ) := mul_le_mul_of_nonneg_left (hdlow _) hσ0.le
  -- the heights of the targets cost `O(δ D)` per coordinate
  have hterm : ∀ i, (tw : ℝ) * (C₁ i * (d i : ℝ)) ≤ 4 * δ * D := fun i ↦ by
    have hdi : (0 : ℝ) ≤ d i := Nat.cast_nonneg _
    calc (tw : ℝ) * (C₁ i * (d i : ℝ)) = ((tw : ℝ) * C₁ i) * (d i : ℝ) := by ring
      _ ≤ (2 * δ * logHeight₁ (β i)) * (d i : ℝ) := mul_le_mul_of_nonneg_right (hC₁le i) hdi
      _ = 2 * δ * ((d i : ℝ) * logHeight₁ (β i)) := by ring
      _ ≤ 2 * δ * (2 * D) := mul_le_mul_of_nonneg_left (hd2 i) (by positivity)
      _ = 4 * δ * D := by ring
  have hsumC₁ : (tw : ℝ) * ∑ i, C₁ i * (d i : ℝ) ≤ ((mnum : ℝ) + 1) * (4 * δ * D) := by
    rw [Finset.mul_sum]
    calc ∑ i, (tw : ℝ) * (C₁ i * (d i : ℝ)) ≤ ∑ _i : Fin (mnum + 1), 4 * δ * D :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ((mnum : ℝ) + 1) * (4 * δ * D) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
          push_cast
          ring
  -- the height condition of Roth's lemma
  have hRothH : ∀ j, (tw : ℝ) * ∑ i, C₁ i * (d i : ℝ)
      + 4 * ((mnum : ℝ) + 1) * (d 0 : ℝ) * (tw : ℝ)
      ≤ σ * ((d j : ℝ) * logHeight₁ (β j)) := by
    intro j
    have hd0term : (d 0 : ℝ) * (tw : ℝ) ≤ 2 * δ * D := by
      have h1 : (tw : ℝ) ≤ δ * logHeight₁ (β 0) := by
        have := mul_nonneg (by linarith only [htw1] : (0 : ℝ) ≤ (tw : ℝ)) (hHα0 0)
        linarith only [hsmall 0, this]
      calc (d 0 : ℝ) * (tw : ℝ) ≤ (d 0 : ℝ) * (δ * logHeight₁ (β 0)) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ = δ * ((d 0 : ℝ) * logHeight₁ (β 0)) := by ring
        _ ≤ δ * (2 * D) := mul_le_mul_of_nonneg_left (hd2 0) hδ0.le
        _ = 2 * δ * D := by ring
    have h4 := mul_le_mul_of_nonneg_left hd0term (by positivity : (0 : ℝ) ≤ 4 * ((mnum : ℝ) + 1))
    have h5 := mul_le_mul_of_nonneg_right hδσ hD0.le
    have h3 : σ * D ≤ σ * ((d j : ℝ) * logHeight₁ (β j)) :=
      mul_le_mul_of_nonneg_left (hdD j) hσ0.le
    linarith only [hsumC₁, h4, h5, h3]
  -- Steps I and II produce the polynomial
  obtain ⟨Q, hQβ, hQdeg, hQindex, hQheight⟩ :=
    hD₀ d (fun j ↦ le_trans (le_max_left D₀ 1) (hdD₀ j)) β hratio hRothH
  -- Steps III to V
  simp only [htgtdef] at hQindex
  have hkey := roth_key_inequality hwA α (fun j ↦ hd1 j) hQdeg hQβ hQindex hlam0 hκ0.le hD0.le
    hblocal hdD hCα1 hCα
  have hWcast : ∑ a : ↥Sinf ⊕ ↥Sfin, ((sPlaceWeight a : ℕ) : ℝ) = (Wsum : ℝ) := by
    rw [hWdef]
    push_cast
    ring
  rw [← htwdef, hWcast] at hkey
  -- the four remaining estimates
  have hsumlog : (∑ j, Real.log ((d j : ℝ) + 1)) ≤ ((mnum : ℝ) + 1) * Real.log (D + 2) := by
    calc (∑ j : Fin (mnum + 1), Real.log ((d j : ℝ) + 1))
        ≤ ∑ _j : Fin (mnum + 1), Real.log (D + 2) := by
          refine Finset.sum_le_sum fun j _ ↦ Real.log_le_log ?_ ?_
          · positivity
          · have h1 : D / logHeight₁ (β j) ≤ D := div_le_self hD0.le (hβ1 j)
            linarith only [hdhigh j, h1]
      _ = ((mnum : ℝ) + 1) * Real.log (D + 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
          push_cast
          ring
  have hsumCα : (∑ j, (d j : ℝ) * (Real.log 4 + 2 * Real.log (Cα j)))
      ≤ ((mnum : ℝ) + 1) * (4 * rF * δ * D) := by
    calc (∑ j : Fin (mnum + 1), (d j : ℝ) * (Real.log 4 + 2 * Real.log (Cα j)))
        ≤ ∑ _j : Fin (mnum + 1), 4 * rF * δ * D := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          calc (d j : ℝ) * (Real.log 4 + 2 * Real.log (Cα j))
              ≤ (d j : ℝ) * (2 * rF * δ * logHeight₁ (β j)) :=
                mul_le_mul_of_nonneg_left (hlogCα j) (Nat.cast_nonneg _)
            _ = 2 * rF * δ * ((d j : ℝ) * logHeight₁ (β j)) := by ring
            _ ≤ 2 * rF * δ * (2 * D) :=
                mul_le_mul_of_nonneg_left (hd2 j) (by positivity)
            _ = 4 * rF * δ * D := by ring
      _ = ((mnum : ℝ) + 1) * (4 * rF * δ * D) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
          push_cast
          ring
  have hQh : Real.log Q.mulHeight ≤ ((mnum : ℝ) + 1) * (8 * δ * D) := by
    have hle : (tw : ℝ) * ∑ i, (C₁ i + Real.log 2) * (d i : ℝ)
        ≤ 2 * ((tw : ℝ) * ∑ i, C₁ i * (d i : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hC : Real.log 2 ≤ C₁ i := by
        simp only [hC₁def]
        linarith only [hHα0 i]
      have hdi : (0 : ℝ) ≤ d i := Nat.cast_nonneg _
      have h3 := mul_le_mul_of_nonneg_left hC
        (mul_nonneg (by linarith only [htw1] : (0 : ℝ) ≤ (tw : ℝ)) hdi)
      linarith only [h3]
    linarith only [hsumC₁, hle, hQheight]
  have hsumdh : (∑ j, (d j : ℝ) * logHeight₁ (β j)) ≤ ((mnum : ℝ) + 1) * D + Hβ := by
    have hterm' : ∀ j : Fin (mnum + 1),
        (d j : ℝ) * logHeight₁ (β j) ≤ D + logHeight₁ (β j) := fun j ↦ by
      have h := mul_le_mul_of_nonneg_right (hdhigh j).le (hβpos j).le
      rwa [add_mul, div_mul_cancel₀ D (hβpos j).ne', one_mul] at h
    calc (∑ j : Fin (mnum + 1), (d j : ℝ) * logHeight₁ (β j))
        ≤ ∑ j : Fin (mnum + 1), (D + logHeight₁ (β j)) := Finset.sum_le_sum fun j _ ↦ hterm' j
      _ = ((mnum : ℝ) + 1) * D + Hβ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
            Fintype.card_fin, hHβdef]
          push_cast
          ring
  -- Step V: the comparison
  have hlhs : Θ * (((mnum : ℝ) + 1) * D)
      ≤ κ * (∑ a, lam a) * ((1 / 2 - 4 * ε) * ((mnum : ℝ) + 1)) * D := by
    have hfac : (0 : ℝ) ≤ κ * ((1 / 2 - 4 * ε) * (((mnum : ℝ) + 1) * D)) :=
      mul_nonneg hκ0.le (mul_nonneg hε4.le (mul_nonneg hm1.le hD0.le))
    have h := mul_le_mul_of_nonneg_left hlamsum hfac
    calc Θ * (((mnum : ℝ) + 1) * D)
        = κ * ((1 / 2 - 4 * ε) * (((mnum : ℝ) + 1) * D)) * (1 - (SA : ℝ) / N) := by
          rw [hΘdef]; ring
      _ ≤ κ * ((1 / 2 - 4 * ε) * (((mnum : ℝ) + 1) * D)) * (∑ a, lam a) := h
      _ = κ * (∑ a, lam a) * ((1 / 2 - 4 * ε) * ((mnum : ℝ) + 1)) * D := by ring
  have hb1 := mul_le_mul_of_nonneg_left hsumlog
    (by positivity : (0 : ℝ) ≤ (tw : ℝ) + 2 * (Wsum : ℝ))
  have hb2 := mul_le_mul_of_nonneg_left hsumCα hW0
  have hδD := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδΘ hD0.le) hm1.le
  have hDlog' := mul_lt_mul_of_pos_left hDlog hm1
  have hmH : (0 : ℝ) ≤ (mnum : ℝ) * Hβ := mul_nonneg (Nat.cast_nonneg _) hHβ0
  linarith only [hlhs, hkey, hb1, hb2, hQh, hsumdh, hδD, hDlog', hmH]

/-- **The core of Roth's proof, with moving targets** (Bombieri–Gubler 6.4.5 to 6.4.10, as 6.5.2
reads them): with `δ = rothDelta κ s r [F : ℚ]`, **no chain of `rothChainLength κ s r + 1`
solutions in one approximation class, with heights growing by the ratio `rothRatio κ s r`, has
targets small against it** — `1 + ∑ v ∈ S, h(α j v) ≤ δ h(β j)` for every member `β j`, whose own
targets are `α j`. Here `s = |S|`, `r = [F : K]`, and the class is given by its vector of
exponents `λ`, with `∑ λ ≥ 1 − s / N` for `N = rothClassSize κ s`. The number `δ` is explicit
and depends on `κ`, `s`, `r` and `[F : ℚ]` alone (`NumberField.rothDelta_pos`); the smallness
condition is in absolute heights and the ratio, which reads the same in both normalizations, in
Mathlib's relative ones. -/
theorem roth_no_moving_chain (Sinf : Finset (InfinitePlace K))
    (Sfin : Finset (FinitePlace K)) (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    {κ : ℝ} (hκ : 2 < κ) :
    ∀ lam : (↥Sinf ⊕ ↥Sfin) → ℝ, (∀ a, 0 ≤ lam a) →
      1 - ((Sinf.card + Sfin.card : ℕ) : ℝ) / rothClassSize κ (Sinf.card + Sfin.card)
        ≤ ∑ a, lam a →
      ∀ (α : Fin (rothChainLength κ (Sinf.card + Sfin.card) (finrank K F) + 1) →
          AbsoluteValue K ℝ → F)
        (β : Fin (rothChainLength κ (Sinf.card + Sfin.card) (finrank K F) + 1) → K),
        (∀ j, 1 + ∑ a : ↥Sinf ⊕ ↥Sfin, absLogHeight₁ (α j (sPlaceAbsValue a))
          ≤ rothDelta κ (Sinf.card + Sfin.card) (finrank K F) (finrank ℚ F)
            * absLogHeight₁ (β j)) →
        (∀ j : Fin (rothChainLength κ (Sinf.card + Sfin.card) (finrank K F)),
          rothRatio κ (Sinf.card + Sfin.card) (finrank K F) * logHeight₁ (β j.castSucc)
            ≤ logHeight₁ (β j.succ)) →
        ¬ ∀ j a, localApprox Sinf Sfin w (α j) a (β j) ≤ mulHeight₁ (β j) ^ (-κ * lam a) := by
  obtain ⟨hε0, hε1, hε4⟩ := rothEps_spec hκ
  obtain ⟨hδ0, hδσ, hδΘ⟩ := rothDelta_spec hκ (Sinf.card + Sfin.card) (finrank K F)
    (Nat.cast_nonneg (finrank ℚ F))
  exact roth_no_moving_chain_aux Sinf Sfin w hwInf hwFin (by linarith) hε0 hε1 hε4
    (rothClassSize_spec hκ _).2.2 (rothChainLength_spec hκ _ _) hδ0 hδσ (by exact_mod_cast hδΘ)

/-- **The threshold of Roth's proof**, `L = [K : ℚ] (1 + ∑ v ∈ S, h(α v)) / δ` with
`δ = rothDelta κ |S| [F : K] [F : ℚ]`: above it, in Mathlib's relative logarithmic height, there
is no chain of solutions (`NumberField.roth_no_chain`). It is linear in the heights of the
targets, and its coefficient depends on `κ`, `|S|`, `[K : ℚ]` and `[F : ℚ]` alone. -/
noncomputable def rothThreshold (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (α : AbsoluteValue K ℝ → F) (κ : ℝ) : ℝ :=
  (totalWeight K : ℝ) * (1 + ∑ a : ↥Sinf ⊕ ↥Sfin, absLogHeight₁ (α (sPlaceAbsValue a)))
    / rothDelta κ (Sinf.card + Sfin.card) (finrank K F) (finrank ℚ F)

/-- **The core of Roth's proof** (Bombieri–Gubler 6.4.5 to 6.4.10, read as in 6.5.7): above the
height `L = rothThreshold Sinf Sfin α κ` **no `(L, M)`-independent chain of
`rothChainLength κ s r + 1` solutions lies in one approximation class**. Here `s = |S|`,
`r = [F : K]`, `M = rothRatio κ s r` and the class is given by its vector of exponents `λ`, with
`∑ λ ≥ 1 − s / N` for `N = rothClassSize κ s`; the length, the ratio and the class size depend on
`κ`, `s` and `r` alone, and `L` is linear in the heights of the targets. Heights are Mathlib's
relative ones. It is the fixed-target case of `NumberField.roth_no_moving_chain`. -/
theorem roth_no_chain (Sinf : Finset (InfinitePlace K))
    (Sfin : Finset (FinitePlace K)) (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (α : AbsoluteValue K ℝ → F) {κ : ℝ} (hκ : 2 < κ) :
    ∀ lam : (↥Sinf ⊕ ↥Sfin) → ℝ, (∀ a, 0 ≤ lam a) →
      1 - ((Sinf.card + Sfin.card : ℕ) : ℝ) / rothClassSize κ (Sinf.card + Sfin.card)
        ≤ ∑ a, lam a →
      ∀ β : Fin (rothChainLength κ (Sinf.card + Sfin.card) (finrank K F) + 1) → K,
        rothThreshold Sinf Sfin α κ ≤ logHeight₁ (β 0) →
        (∀ j : Fin (rothChainLength κ (Sinf.card + Sfin.card) (finrank K F)),
          rothRatio κ (Sinf.card + Sfin.card) (finrank K F) * logHeight₁ (β j.castSucc)
            ≤ logHeight₁ (β j.succ)) →
        ¬ ∀ j a, localApprox Sinf Sfin w α a (β j) ≤ mulHeight₁ (β j) ^ (-κ * lam a) := by
  have hδ0 := rothDelta_pos hκ (Sinf.card + Sfin.card) (finrank K F)
    (Nat.cast_nonneg (finrank ℚ F))
  have hδ := roth_no_moving_chain Sinf Sfin w hwInf hwFin hκ
  set δ := rothDelta κ (Sinf.card + Sfin.card) (finrank K F) (finrank ℚ F) with hδdef
  intro lam hlam0 hlamsum β hβL hchain
  refine hδ lam hlam0 hlamsum (fun _ ↦ α) β (fun j ↦ ?_) hchain
  rw [rothThreshold, ← hδdef] at hβL
  have hmono : Monotone fun j ↦ logHeight₁ (β j) :=
    Fin.monotone_iff_le_succ.mpr fun j ↦
      le_trans (le_mul_of_one_le_left (zero_le_logHeight₁ _) (one_le_rothRatio hκ _ _))
        (hchain j)
  have hLj : (totalWeight K : ℝ) * (1 + ∑ a : ↥Sinf ⊕ ↥Sfin, absLogHeight₁ (α (sPlaceAbsValue a)))
      / δ ≤ logHeight₁ (β j) := le_trans hβL (hmono (Fin.zero_le j))
  have htw : (0 : ℝ) < totalWeight K := by exact_mod_cast totalWeight_pos K
  have hfrK : (0 : ℝ) < (finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have habs : (totalWeight K : ℝ) * absLogHeight₁ (β j) = logHeight₁ (β j) := by
    rw [absLogHeight₁_eq_inv_mul, totalWeight_eq_finrank, logHeight₁_eq_log_mulHeight₁]
    field_simp
  rw [div_le_iff₀ hδ0, ← habs] at hLj
  change 1 + ∑ a : ↥Sinf ⊕ ↥Sfin, absLogHeight₁ (α (sPlaceAbsValue a)) ≤ δ * absLogHeight₁ (β j)
  refine le_of_mul_le_mul_left ?_ htw
  calc (totalWeight K : ℝ) * (1 + ∑ a : ↥Sinf ⊕ ↥Sfin, absLogHeight₁ (α (sPlaceAbsValue a)))
      ≤ (totalWeight K : ℝ) * absLogHeight₁ (β j) * δ := hLj
    _ = (totalWeight K : ℝ) * (δ * absLogHeight₁ (β j)) := by ring

/-! ### Roth's theorem -/

/-- **Layer 3.2: Roth's theorem** (Bombieri–Gubler, Theorem 6.4.1). -/
theorem finite_setOf_prod_min_one_le (Sinf : Finset (InfinitePlace K))
    (Sfin : Finset (FinitePlace K)) (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (α : AbsoluteValue K ℝ → F) {κ : ℝ} (hκ : 2 < κ) :
    {β : K | (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult) *
        ∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F β - α v.1)) ≤ mulHeight₁ β ^ (-κ)}.Finite := by
  by_contra hinf
  rw [Set.not_finite] at hinf
  have hκ0 : (0 : ℝ) < κ := by linarith
  -- discard the finitely many degenerate solutions
  have hbad : ({β : K | mulHeight₁ β ≤ 1}
      ∪ ⋃ a : ↥Sinf ⊕ ↥Sfin, {β : K | algebraMap K F β = α (sPlaceAbsValue a)}).Finite := by
    refine Set.Finite.union (finite_setOfPred_mulHeight₁_le (K := K) 1)
      (Set.finite_iUnion fun a ↦ ?_)
    exact Set.Subsingleton.finite fun x hx y hy ↦
      (algebraMap K F).injective ((Set.mem_ofPred_eq ▸ hx).trans (Set.mem_ofPred_eq ▸ hy).symm)
  have hXinf := hinf.sdiff hbad
  set X : Set K := {β : K | (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult) *
        ∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F β - α v.1)) ≤ mulHeight₁ β ^ (-κ)}
      \ ({β : K | mulHeight₁ β ≤ 1}
        ∪ ⋃ a : ↥Sinf ⊕ ↥Sfin, {β : K | algebraMap K F β = α (sPlaceAbsValue a)}) with hXdef
  have hXh : ∀ β ∈ X, 1 < mulHeight₁ β := fun β hβ ↦ by
    by_contra h
    exact hβ.2 (Set.mem_union_left _ (not_lt.mp h))
  have hXne : ∀ (a : ↥Sinf ⊕ ↥Sfin), ∀ β ∈ X, algebraMap K F β ≠ α (sPlaceAbsValue a) :=
    fun a β hβ h ↦ hβ.2 (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨a, h⟩))
  have hXsub : ∀ β ∈ X, (∏ a, localApprox Sinf Sfin w α a β) ≤ mulHeight₁ β ^ (-κ) := by
    intro β hβ
    rw [prod_localApprox]
    exact hβ.1
  have hfpos : ∀ a, ∀ β ∈ X, 0 < localApprox Sinf Sfin w α a β := fun a β hβ ↦
    pow_pos (lt_min one_pos ((w _).pos (sub_ne_zero.mpr (hXne a β hβ)))) _
  have hfle : ∀ a, ∀ β ∈ X, localApprox Sinf Sfin w α a β ≤ 1 :=
    fun a β _ ↦ localApprox_le_one _ _ _ _ _ _
  -- the parameters `ε` and `N`
  -- the core, fed by Step 0
  have hL := roth_no_chain Sinf Sfin w hwInf hwFin α hκ
  have hcard : Fintype.card (↥Sinf ⊕ ↥Sfin) = Sinf.card + Sfin.card := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  obtain ⟨lam, hlam0, hlamsum, b, -, hbind, hblocal⟩ :=
    exists_isHeightIndependent_forall_le_rpow (localApprox Sinf Sfin w α) hXinf hfpos hfle hκ0
      hXsub hXh (rothClassSize_spec hκ (Sinf.card + Sfin.card)).1 (rothThreshold Sinf Sfin α κ)
      (rothRatio κ (Sinf.card + Sfin.card) (finrank K F))
  rw [hcard] at hlamsum
  refine hL lam hlam0 hlamsum (fun j ↦ b j.val) (by simpa using hbind.1) (fun j ↦ ?_)
    fun j a ↦ hblocal j.val a
  simpa [Fin.val_succ, Fin.val_castSucc] using hbind.2 j.val


/-! ### Acceptance criteria -/

/-- **Conformance: the classical shape.** One infinite place and one target — Roth's theorem as it
is usually quoted, before any set of places appears. -/
example (v : InfinitePlace K) (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hw : (w v.1).LiesOver v.1) (α : AbsoluteValue K ℝ → F) {κ : ℝ} (hκ : 2 < κ) :
    {β : K | min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult
      ≤ mulHeight₁ β ^ (-κ)}.Finite := by
  have h := finite_setOf_prod_min_one_le {v} (∅ : Finset (FinitePlace K)) w
    (fun u hu ↦ by rwa [Finset.mem_singleton.mp hu])
    (fun u hu ↦ absurd hu (Finset.notMem_empty u)) α hκ
  simpa using h

omit [NumberField F] in
/-- The truncated product is at most `1`, whatever the data. -/
private theorem prod_min_one_le_one (Sinf : Finset (InfinitePlace K))
    (Sfin : Finset (FinitePlace K)) (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (α : AbsoluteValue K ℝ → F) (β : K) :
    (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult) *
      ∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F β - α v.1)) ≤ 1 := by
  have hnn : ∀ u : AbsoluteValue K ℝ, (0 : ℝ) ≤ min 1 (w u (algebraMap K F β - α u)) :=
    fun u ↦ le_min zero_le_one ((w u).nonneg _)
  have hA : (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult) ≤ 1 :=
    Finset.prod_le_one₀ (fun v _ ↦ pow_nonneg (hnn v.1) _)
      fun v _ ↦ pow_le_one₀ (hnn v.1) (min_le_left _ _)
  have hB : (∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F β - α v.1))) ≤ 1 :=
    Finset.prod_le_one₀ (fun v _ ↦ hnn v.1) fun v _ ↦ min_le_left _ _
  have hB0 : (0 : ℝ) ≤ ∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F β - α v.1)) :=
    Finset.prod_nonneg fun v _ ↦ hnn v.1
  calc (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult) *
        ∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F β - α v.1)) ≤ 1 * 1 :=
      mul_le_mul hA hB hB0 zero_le_one
    _ = 1 := one_mul 1

/-- **The theorem bounds a nonempty set, at every `κ`.** With the target `0` at every place, `0`
is a solution: its local factors all vanish and its height is `1`. So the finiteness is not
finiteness of the empty set. -/
example (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ) (κ : ℝ) :
    (0 : K) ∈ {β : K | (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F β - (fun _ ↦ 0) v.1)) ^ v.mult) *
      ∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F β - (fun _ ↦ 0) v.1))
        ≤ mulHeight₁ β ^ (-κ)} := by
  rw [Set.mem_ofPred_eq, mulHeight₁_zero, Real.one_rpow]
  exact prod_min_one_le_one Sinf Sfin w (fun _ ↦ 0) 0

/-- **Rejection test: a positive exponent is not decoration.** At `κ = 0` the right-hand side is
`1` and the truncated product is always at most `1`, so *every* element of `K` is a solution and
the set the theorem bounds is infinite. The hypothesis `2 < κ` is therefore doing work, and it is
the only hypothesis that is. -/
example (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ) (α : AbsoluteValue K ℝ → F) :
    {β : K | (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult) *
      ∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F β - α v.1))
        ≤ mulHeight₁ β ^ (-(0 : ℝ))}.Infinite := by
  have huniv : {β : K | (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult) *
      ∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F β - α v.1))
        ≤ mulHeight₁ β ^ (-(0 : ℝ))} = Set.univ := by
    refine Set.eq_univ_of_forall fun β ↦ ?_
    rw [Set.mem_ofPred_eq, neg_zero, Real.rpow_zero]
    exact prod_min_one_le_one Sinf Sfin w α β
  rw [huniv]
  exact Set.infinite_univ

end NumberField

end

end Upstream81

-- Upstream file DiophantineApproximation/RothInfinity.lean
section Upstream82
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# Roth's theorem with targets at infinity

**Layer 3.3, the general form** (Bombieri–Gubler, Remark 6.2.5). Roth's theorem as Layer 3.2
proves it carries one target `α v ∈ F` at each place of `S`. The forms the applications quote —
Ridout's theorem, the `p`-adic form, Mahler's theorem on `(p / q) ^ k` — need the point at
infinity as a target too, with the local factor

```text
Λ v β = (max 1 |β| v)⁻¹      instead of     Λ v β = min 1 |β - α v| v.
```

This file states Roth's theorem with targets in `OnePoint F` and proves it from Layer 3.2 by the
Möbius change of variable `β ↦ (β - c)⁻¹`, which sends `∞` to `0` and moves every other target
to a finite one.

## Main results

* `NumberField.finite_setOf_prod_onePointApprox_le`: Roth's theorem with targets in `OnePoint F`.
* `AbsoluteValue.onePointApprox`: the local factor at a target in `OnePoint F`.
* `AbsoluteValue.min_one_sub_onePointMobius_le`: the local content — the Möbius change of
  variable distorts each factor by a constant that does not depend on `β`.
* `AbsoluteValue.mobiusConst_coe_le`: that constant is at most `2 H ^ 2` when
  `min 1 |a - c| ≥ H⁻¹`.
* `NumberField.exists_liesOver_fun`: Layer 0.1's fibres, packaged as one function.

## Implementation notes

⚠ **The factor at `∞` is `(max 1 |β|)⁻¹`, not `min 1 |β|⁻¹`.** The two agree for `β ≠ 0`, and
the second is the reading the roadmap gives; but in Lean `(0 : ℝ)⁻¹ = 0`, so at `β = 0` the
second is `0` where the value of the factor is `1`. Written as a reciprocal of a maximum the
definition needs no case and no hypothesis, and the acceptance criteria below pin the difference.

⚠ **A single inversion does not suffice, and the base point must avoid the targets.** The map
`β ↦ β⁻¹` exchanges the targets `0` and `∞` rather than removing `∞`, so it cannot clear a mixed
configuration. The map used is `β ↦ (β - c)⁻¹` with `c ∈ K` chosen off the finitely many targets;
it sends `∞` to `0` and each finite `α v` to `(α v - c)⁻¹`, all finite. Such a `c` exists because
`K` is infinite and `S` is finite.

⚠ **The distortion at a finite target needs two cases, and they are not symmetric.** The new
factor is the old one divided by `|β - c| v |α v - c| v`, which is harmless when `β` is far from
`c`; when `β` is *close* to `c` the denominator is small, but then `β` is far from `α v` and the
old factor is bounded below by a constant. Only the second case uses that `α v ≠ c`.

⚠ **The constant is absorbed by lowering the exponent, not by sharpening the estimate.** The
change of variable multiplies the left side by a constant `C` and the height by a constant, so
what comes out is `Λ ≤ C H ^ (-κ)`, not `Λ ≤ H ^ (-κ)`. Roth's theorem is then applied at an
exponent `κ₁` strictly between `2` and `κ`, and the finitely many `β` of height below
`C ^ (κ - κ₁)⁻¹` are collected by Northcott. This is the only place in Layer 3.3 where `κ > 2`
is used with room to spare.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Remark 6.2.5.

This is part of Layer 3.3 of the `DiophantineApproximation` roadmap.
-/

section

open Height OnePoint

namespace AbsoluteValue

variable {F : Type*} [Field F] (W : AbsoluteValue F ℝ)

/-- The local approximation factor at a target in `OnePoint F`: `min 1 |β - a|` at a finite
target `a`, and `(max 1 |β|)⁻¹` at the target `∞`. -/
noncomputable def onePointApprox : OnePoint F → F → ℝ
  | ∞, β => (max 1 (W β))⁻¹
  | (a : F), β => min 1 (W (β - a))

@[simp] theorem onePointApprox_infty (β : F) :
    W.onePointApprox ∞ β = (max 1 (W β))⁻¹ := rfl

@[simp] theorem onePointApprox_coe (a β : F) :
    W.onePointApprox (a : OnePoint F) β = min 1 (W (β - a)) := rfl

theorem onePointApprox_nonneg (t : OnePoint F) (β : F) : 0 ≤ W.onePointApprox t β := by
  induction t with
  | infty => exact inv_nonneg.mpr (le_trans zero_le_one (le_max_left _ _))
  | coe a => exact le_min zero_le_one (W.nonneg _)

theorem onePointApprox_le_one (t : OnePoint F) (β : F) : W.onePointApprox t β ≤ 1 := by
  induction t with
  | infty =>
      rw [onePointApprox_infty, inv_le_one₀ (by positivity)]
      exact le_max_left _ _
  | coe a => exact min_le_left _ _

/-- The target `t` moved by the Möbius change of variable `x ↦ (x - c)⁻¹`, which sends `∞` to
`0` and every `a ≠ c` to `(a - c)⁻¹`. -/
def onePointMobius (c : F) : OnePoint F → F
  | ∞ => 0
  | (a : F) => (a - c)⁻¹

@[simp] theorem onePointMobius_infty (c : F) : onePointMobius c (∞ : OnePoint F) = 0 := rfl

@[simp] theorem onePointMobius_coe (c a : F) :
    onePointMobius c (a : OnePoint F) = (a - c)⁻¹ := rfl

/-- The distortion constant of the Möbius change of variable at one target. -/
noncomputable def mobiusConst (c : F) : OnePoint F → ℝ
  | ∞ => 1 + W c
  | (a : F) => max (2 / W (a - c) ^ 2) (2 / min 1 (W (a - c)))

@[simp] theorem mobiusConst_infty (c : F) : W.mobiusConst c (∞ : OnePoint F) = 1 + W c := rfl

@[simp] theorem mobiusConst_coe (c a : F) :
    W.mobiusConst c (a : OnePoint F) = max (2 / W (a - c) ^ 2) (2 / min 1 (W (a - c))) := rfl

/-- Truncation at `1` turns a bounded scaling into a bounded factor. -/
theorem min_one_mul_le {s x : ℝ} (hx : 0 ≤ x) :
    min 1 (s * x) ≤ max 1 s * min 1 x := by
  rcases le_or_gt 1 x with hx1 | hx1
  · rw [min_eq_left hx1, mul_one]
    exact le_trans (min_le_left _ _) (le_max_left _ _)
  · rw [min_eq_right hx1.le]
    exact le_trans (min_le_right _ _) (by nlinarith [le_max_right (1 : ℝ) s])

theorem one_le_mobiusConst {c : F} {t : OnePoint F} (ht : t ≠ (c : OnePoint F)) :
    1 ≤ W.mobiusConst c t := by
  induction t with
  | infty => simp [W.nonneg c]
  | coe a =>
      have hac : a - c ≠ 0 := sub_ne_zero.mpr fun h ↦ ht (by rw [h])
      have hD : 0 < W (a - c) := W.pos hac
      have hm : 0 < min 1 (W (a - c)) := lt_min zero_lt_one hD
      have hm1 : min 1 (W (a - c)) ≤ 1 := min_le_left _ _
      refine le_trans ?_ (le_max_right _ _)
      rw [le_div_iff₀ hm]
      linarith

/-- **A lower bound for the distance bounds the distortion constant.** If
`min 1 |a - c| ≥ H⁻¹`, then the constant at the finite target `a` is at most `2 H ^ 2`; with
Liouville's inequality at one place, `H` is a height. -/
theorem mobiusConst_coe_le {c a : F} {H : ℝ} (hH : 0 < H) (hlow : H⁻¹ ≤ min 1 (W (a - c))) :
    W.mobiusConst c a ≤ 2 * H ^ 2 := by
  rw [mobiusConst_coe]
  have hm : 0 < min 1 (W (a - c)) := lt_of_lt_of_le (inv_pos.mpr hH) hlow
  have hmD : min 1 (W (a - c)) ≤ W (a - c) := min_le_right _ _
  have hHm : 1 ≤ H * min 1 (W (a - c)) := by
    have h := mul_le_mul_of_nonneg_left hlow hH.le
    rwa [mul_inv_cancel₀ hH.ne'] at h
  have hH1 : 1 ≤ H := by nlinarith [min_le_left 1 (W (a - c))]
  have hHD : 1 ≤ H * W (a - c) := hHm.trans (mul_le_mul_of_nonneg_left hmD hH.le)
  refine max_le ?_ ?_
  · rw [div_le_iff₀ (pow_pos (hm.trans_le hmD) 2)]
    nlinarith
  · rw [div_le_iff₀ hm]
    nlinarith

/-- `min 1 x⁻¹` is `(max 1 x)⁻¹`, which is the junk-free form of the factor at the target `∞`. -/
theorem min_one_inv {x : ℝ} (hx : 0 < x) : min 1 x⁻¹ = (max 1 x)⁻¹ := by
  rcases le_or_gt 1 x with h | h
  · rw [max_eq_right h, min_eq_right (by rwa [inv_le_one₀ hx])]
  · rw [max_eq_left h.le,
      min_eq_left (by rw [le_inv_comm₀ zero_lt_one hx, inv_one]; exact h.le), inv_one]

/-- The translated value is bounded by the original one, up to `1 + |c|`. -/
theorem max_one_le_mul_max_one_sub (c β : F) :
    max 1 (W β) ≤ (1 + W c) * max 1 (W (β - c)) := by
  have h1 : (1 : ℝ) ≤ max 1 (W (β - c)) := le_max_left _ _
  have h2 : W (β - c) ≤ max 1 (W (β - c)) := le_max_right _ _
  have h3 : W β ≤ W (β - c) + W c := by
    calc W β = W (β - c + c) := by ring_nf
      _ ≤ W (β - c) + W c := W.add_le _ _
  have hc : 0 ≤ W c := W.nonneg c
  rcases le_or_gt (W β) 1 with h | h
  · rw [max_eq_left h]
    nlinarith
  · rw [max_eq_right h.le]
    nlinarith

/-- **The Möbius change of variable `x ↦ (x - c)⁻¹` distorts the local factor by a bounded
factor.** This is the whole content of allowing the target `∞`: after the change of variable
every target is finite, and the two sides of the inequality of Roth's theorem move by constants
that do not depend on `β`. -/
theorem min_one_sub_onePointMobius_le {c : F} {t : OnePoint F} (ht : t ≠ (c : OnePoint F))
    {β : F} (hβ : β ≠ c) :
    min 1 (W ((β - c)⁻¹ - onePointMobius c t)) ≤ W.mobiusConst c t * W.onePointApprox t β := by
  have hbc : β - c ≠ 0 := sub_ne_zero.mpr hβ
  have hbc0 : 0 < W (β - c) := W.pos hbc
  induction t with
  | infty =>
      rw [onePointMobius_infty, sub_zero, mobiusConst_infty, onePointApprox_infty, map_inv₀,
        min_one_inv hbc0]
      have hA : (0 : ℝ) < max 1 (W (β - c)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hB : (0 : ℝ) < max 1 (W β) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hA hB, one_mul]
      exact max_one_le_mul_max_one_sub W c β
  | coe a =>
      have hac : a - c ≠ 0 := sub_ne_zero.mpr fun h ↦ ht (by rw [h])
      have hD : 0 < W (a - c) := W.pos hac
      have hm : 0 < min 1 (W (a - c)) := lt_min zero_lt_one hD
      have hm1 : min 1 (W (a - c)) ≤ 1 := min_le_left _ _
      have hmD : min 1 (W (a - c)) ≤ W (a - c) := min_le_right _ _
      rw [onePointMobius_coe, mobiusConst_coe, onePointApprox_coe]
      have hexpr : (β - c)⁻¹ - (a - c)⁻¹ = (a - β) / ((β - c) * (a - c)) := by
        field_simp
        ring
      have hW : W ((β - c)⁻¹ - (a - c)⁻¹) = W (β - a) / (W (β - c) * W (a - c)) := by
        rw [hexpr, map_div₀, map_mul, W.map_sub a β]
      have hsum : W (a - c) ≤ W (β - a) + W (β - c) := by
        calc W (a - c) ≤ W (a - β) + W (β - c) := W.sub_le a β c
          _ = W (β - a) + W (β - c) := by rw [W.map_sub a β]
      rcases le_or_gt (W (a - c) / 2) (W (β - c)) with hcase | hcase
      · -- `β` is not close to `c`: the denominator is bounded below
        have hden : W (a - c) ^ 2 / 2 ≤ W (β - c) * W (a - c) := by nlinarith
        have hfac : (0 : ℝ) ≤ 2 / W (a - c) ^ 2 * W (β - a) :=
          mul_nonneg (div_pos two_pos (pow_pos hD 2)).le (W.nonneg _)
        have hle : W ((β - c)⁻¹ - (a - c)⁻¹) ≤ 2 / W (a - c) ^ 2 * W (β - a) := by
          rw [hW, div_le_iff₀ (mul_pos hbc0 hD)]
          have hstep : 2 / W (a - c) ^ 2 * W (β - a) * (W (a - c) ^ 2 / 2)
              ≤ 2 / W (a - c) ^ 2 * W (β - a) * (W (β - c) * W (a - c)) :=
            mul_le_mul_of_nonneg_left hden hfac
          have heq : 2 / W (a - c) ^ 2 * W (β - a) * (W (a - c) ^ 2 / 2) = W (β - a) := by
            field_simp
          linarith
        calc min 1 (W ((β - c)⁻¹ - (a - c)⁻¹))
            ≤ min 1 (2 / W (a - c) ^ 2 * W (β - a)) := min_le_min le_rfl hle
          _ ≤ max 1 (2 / W (a - c) ^ 2) * min 1 (W (β - a)) := min_one_mul_le (W.nonneg _)
          _ ≤ max (2 / W (a - c) ^ 2) (2 / min 1 (W (a - c))) * min 1 (W (β - a)) := by
              refine mul_le_mul_of_nonneg_right ?_ (le_min zero_le_one (W.nonneg _))
              refine max_le (le_trans ?_ (le_max_right _ _)) (le_max_left _ _)
              rw [le_div_iff₀ hm]
              linarith
      · -- `β` is close to `c`, hence far from `a`
        have hfar : W (a - c) / 2 < W (β - a) := by linarith
        have hlow : min 1 (W (a - c)) / 2 ≤ min 1 (W (β - a)) := by
          refine le_min (by linarith) (by linarith)
        have hC : 2 / min 1 (W (a - c))
            ≤ max (2 / W (a - c) ^ 2) (2 / min 1 (W (a - c))) := le_max_right _ _
        have hpos : (0 : ℝ) < 2 / min 1 (W (a - c)) := by positivity
        calc min 1 (W ((β - c)⁻¹ - (a - c)⁻¹)) ≤ 1 := min_le_left _ _
          _ = 2 / min 1 (W (a - c)) * (min 1 (W (a - c)) / 2) := by field_simp
          _ ≤ max (2 / W (a - c) ^ 2) (2 / min 1 (W (a - c))) * min 1 (W (β - a)) :=
              mul_le_mul hC hlow (by linarith) (le_trans hpos.le hC)

end AbsoluteValue


namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

open AbsoluteValue

/-- **One absolute value of `F` over every place of `K`, as a single function.** Roth's theorem
takes the extension `w` as a function on all absolute values of `K`, and only its values on `S`
matter; Layer 0.1 supplies one over every place, and this packages the choices. -/
theorem exists_liesOver_fun :
    ∃ w : AbsoluteValue K ℝ → AbsoluteValue F ℝ,
      (∀ v : InfinitePlace K, (w v.1).LiesOver v.1) ∧
        ∀ v : FinitePlace K, (w v.1).LiesOver v.1 := by
  classical
  have hne : Nonempty (AbsoluteValue F ℝ) := ⟨(Classical.arbitrary (InfinitePlace F)).1⟩
  have key : ∀ u : AbsoluteValue K ℝ, ∃ x : AbsoluteValue F ℝ,
      ((∃ v : InfinitePlace K, v.1 = u) ∨ ∃ v : FinitePlace K, v.1 = u) → x.LiesOver u := by
    intro u
    by_cases hu : (∃ v : InfinitePlace K, v.1 = u) ∨ ∃ v : FinitePlace K, v.1 = u
    · rcases hu with ⟨v, rfl⟩ | ⟨v, rfl⟩
      · obtain ⟨x, hx⟩ := exists_liesOver_infinitePlace (F := F) v
        exact ⟨x.1, fun _ ↦ hx⟩
      · obtain ⟨x, hx⟩ := exists_liesOver_finitePlace (F := F) v
        exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨Classical.arbitrary _, fun hc ↦ absurd hc hu⟩
  choose g hg using key
  exact ⟨g, fun v ↦ hg v.1 (Or.inl ⟨v, rfl⟩), fun v ↦ hg v.1 (Or.inr ⟨v, rfl⟩)⟩

/-- **Layer 3.3: Roth's theorem with targets in `OnePoint F`.** -/
theorem finite_setOf_prod_onePointApprox_le (Sinf : Finset (InfinitePlace K))
    (Sfin : Finset (FinitePlace K)) (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (α : AbsoluteValue K ℝ → OnePoint F) {κ : ℝ} (hκ : 2 < κ) :
    {β : K | (∏ v ∈ Sinf, (w v.1).onePointApprox (α v.1) (algebraMap K F β) ^ v.mult) *
        ∏ v ∈ Sfin, (w v.1).onePointApprox (α v.1) (algebraMap K F β)
      ≤ mulHeight₁ β ^ (-κ)}.Finite := by
  classical
  -- a base point of the Möbius change of variable that is none of the targets
  obtain ⟨c, hc⟩ : ∃ c : K, ∀ v : AbsoluteValue K ℝ,
      ((∃ u ∈ Sinf, u.1 = v) ∨ ∃ u ∈ Sfin, u.1 = v) →
      α v ≠ ((algebraMap K F c : F) : OnePoint F) := by
    set T : Set (OnePoint F) := ((fun u : InfinitePlace K ↦ α u.1) '' (Sinf : Set _))
      ∪ ((fun u : FinitePlace K ↦ α u.1) '' (Sfin : Set _)) with hTdef
    have hT : T.Finite := (Sinf.finite_toSet.image _).union (Sfin.finite_toSet.image _)
    set g : K → OnePoint F := fun x ↦ ((algebraMap K F x : F) : OnePoint F) with hgdef
    have hg : Function.Injective g := fun x y h ↦
      (algebraMap K F).injective (OnePoint.coe_injective h)
    have hpre : (g ⁻¹' T).Finite := Set.Finite.preimage hg.injOn hT
    obtain ⟨c, hcmem⟩ := hpre.infinite_compl.nonempty
    refine ⟨c, fun v hv hcon ↦ hcmem ?_⟩
    rcases hv with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · exact Or.inl ⟨u, hu, hcon⟩
    · exact Or.inr ⟨u, hu, hcon⟩
  set c' : F := algebraMap K F c with hc'def
  set α' : AbsoluteValue K ℝ → F := fun u ↦ onePointMobius c' (α u) with hα'def
  -- the constants
  set Cfun : AbsoluteValue K ℝ → ℝ := fun u ↦ (w u).mobiusConst c' (α u) with hCfundef
  set Ctot : ℝ := (∏ v ∈ Sinf, Cfun v.1 ^ v.mult) * ∏ v ∈ Sfin, Cfun v.1 with hCtotdef
  have hCfun1 : ∀ v : AbsoluteValue K ℝ,
      ((∃ u ∈ Sinf, u.1 = v) ∨ ∃ u ∈ Sfin, u.1 = v) → 1 ≤ Cfun v :=
    fun v hv ↦ one_le_mobiusConst _ (hc v hv)
  have hCtot1 : 1 ≤ Ctot := by
    refine one_le_mul_of_one_le_of_one_le ?_ ?_
    · exact Finset.one_le_prod₀ fun u hu ↦ one_le_pow₀ (hCfun1 u.1 (Or.inl ⟨u, hu, rfl⟩))
    · exact Finset.one_le_prod₀ fun u hu ↦ hCfun1 u.1 (Or.inr ⟨u, hu, rfl⟩)
  set M : ℝ := 2 ^ totalWeight K * mulHeight₁ c with hMdef
  have hM1 : 1 ≤ M := by
    refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_mulHeight₁ c)
  set κ₁ : ℝ := (κ + 2) / 2 with hκ₁def
  have hκ₁2 : 2 < κ₁ := by rw [hκ₁def]; linarith
  have hκ₁κ : κ₁ < κ := by rw [hκ₁def]; linarith
  set C₂ : ℝ := Ctot * M ^ κ with hC₂def
  have hC₂1 : 1 ≤ C₂ := by
    refine one_le_mul_of_one_le_of_one_le hCtot1 (Real.one_le_rpow hM1 (by linarith))
  set B : ℝ := C₂ ^ (κ - κ₁)⁻¹ with hBdef
  -- the two finite sets the solutions land in
  have hroth := finite_setOf_prod_min_one_le Sinf Sfin w hwInf hwFin α' hκ₁2
  have hnorth := finite_setOfPred_mulHeight₁_le (K := K) B
  refine Set.Finite.subset (((hroth.union hnorth).image fun γ : K ↦ c + γ⁻¹).union
    (Set.finite_singleton c)) ?_
  intro β hβ
  rw [Set.mem_ofPred_eq] at hβ
  by_cases hβc : β = c
  · exact Or.inr hβc
  refine Or.inl ⟨(β - c)⁻¹, ?_, ?_⟩
  swap
  · have : ((β - c)⁻¹)⁻¹ = β - c := inv_inv _
    simp only []
    rw [this]
    ring
  -- the change of variable
  have hbc : β - c ≠ 0 := sub_ne_zero.mpr hβc
  have hbc' : algebraMap K F β ≠ c' := fun h ↦ hβc ((algebraMap K F).injective h)
  set γ : K := (β - c)⁻¹ with hγdef
  have hmapγ : algebraMap K F γ = (algebraMap K F β - c')⁻¹ := by
    rw [hγdef, map_inv₀, map_sub, hc'def]
  -- the local comparison at every place of `S`
  have hstep : ∀ v : AbsoluteValue K ℝ, ((∃ u ∈ Sinf, u.1 = v) ∨ ∃ u ∈ Sfin, u.1 = v) →
      min 1 (w v (algebraMap K F γ - α' v))
        ≤ Cfun v * (w v).onePointApprox (α v) (algebraMap K F β) := by
    intro v hv
    rw [hmapγ, hα'def, hCfundef]
    exact min_one_sub_onePointMobius_le (w v) (hc v hv) hbc'
  have hnn : ∀ v : AbsoluteValue K ℝ, 0 ≤ min 1 (w v (algebraMap K F γ - α' v)) :=
    fun v ↦ le_min zero_le_one ((w v).nonneg _)
  have hA : (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F γ - α' v.1)) ^ v.mult)
      ≤ (∏ v ∈ Sinf, Cfun v.1 ^ v.mult) *
        ∏ v ∈ Sinf, (w v.1).onePointApprox (α v.1) (algebraMap K F β) ^ v.mult := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun u _ ↦ pow_nonneg (hnn u.1) _) fun u hu ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hnn u.1) (hstep u.1 (Or.inl ⟨u, hu, rfl⟩)) _
  have hBb : (∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F γ - α' v.1)))
      ≤ (∏ v ∈ Sfin, Cfun v.1) *
        ∏ v ∈ Sfin, (w v.1).onePointApprox (α v.1) (algebraMap K F β) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun u _ ↦ hnn u.1) fun u hu ↦ hstep u.1 (Or.inr ⟨u, hu, rfl⟩)
  -- the height comparison
  have hheight : mulHeight₁ γ ≤ M * mulHeight₁ β := by
    rw [hγdef, mulHeight₁_inv, hMdef]
    calc mulHeight₁ (β - c) ≤ 2 ^ totalWeight K * mulHeight₁ β * mulHeight₁ c :=
          mulHeight₁_sub_le β c
      _ = 2 ^ totalWeight K * mulHeight₁ c * mulHeight₁ β := by ring
  have hβpos : (0 : ℝ) < mulHeight₁ β := mulHeight₁_pos β
  have hγpos : (0 : ℝ) < mulHeight₁ γ := mulHeight₁_pos γ
  have hM0 : (0 : ℝ) < M := by linarith
  have hMκ : (0 : ℝ) < M ^ κ := Real.rpow_pos_of_pos hM0 κ
  have hγκ : (0 : ℝ) < mulHeight₁ γ ^ κ := Real.rpow_pos_of_pos hγpos κ
  have hβκ : (0 : ℝ) < mulHeight₁ β ^ κ := Real.rpow_pos_of_pos hβpos κ
  have hrpow : mulHeight₁ β ^ (-κ) ≤ M ^ κ * mulHeight₁ γ ^ (-κ) := by
    have h1 : mulHeight₁ γ / M ≤ mulHeight₁ β := by
      rw [div_le_iff₀ hM0]
      linarith [hheight]
    have h2 : (mulHeight₁ γ / M) ^ κ ≤ mulHeight₁ β ^ κ :=
      Real.rpow_le_rpow (by positivity) h1 (by linarith)
    rw [Real.div_rpow hγpos.le hM0.le, div_le_iff₀ hMκ] at h2
    have e1 : M ^ κ * (mulHeight₁ γ ^ κ)⁻¹ - (mulHeight₁ β ^ κ)⁻¹
        = (M ^ κ * mulHeight₁ β ^ κ - mulHeight₁ γ ^ κ)
          / (mulHeight₁ γ ^ κ * mulHeight₁ β ^ κ) := by
      field_simp
    have e2 : (0 : ℝ) ≤ (M ^ κ * mulHeight₁ β ^ κ - mulHeight₁ γ ^ κ)
        / (mulHeight₁ γ ^ κ * mulHeight₁ β ^ κ) :=
      div_nonneg (by nlinarith) (mul_nonneg hγκ.le hβκ.le)
    rw [Real.rpow_neg hβpos.le, Real.rpow_neg hγpos.le]
    linarith
  -- put the two together
  by_cases hbig : mulHeight₁ γ ≤ B
  · exact Or.inr hbig
  refine Or.inl ?_
  rw [Set.mem_ofPred_eq]
  push Not at hbig
  have hC₂le : C₂ ≤ mulHeight₁ γ ^ (κ - κ₁) := by
    have hBκ : B ^ (κ - κ₁) = C₂ := by
      rw [hBdef, Real.rpow_inv_rpow (by linarith) (by linarith)]
    rw [← hBκ]
    exact Real.rpow_le_rpow (by positivity) hbig.le (by linarith)
  calc (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F γ - α' v.1)) ^ v.mult) *
        ∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F γ - α' v.1))
      ≤ Ctot * ((∏ v ∈ Sinf, (w v.1).onePointApprox (α v.1) (algebraMap K F β) ^ v.mult) *
        ∏ v ∈ Sfin, (w v.1).onePointApprox (α v.1) (algebraMap K F β)) := by
        rw [hCtotdef]
        have h0 : (0 : ℝ) ≤ ∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F γ - α' v.1)) :=
          Finset.prod_nonneg fun u _ ↦ hnn u.1
        have h1 : (0 : ℝ) ≤ (∏ v ∈ Sinf, Cfun v.1 ^ v.mult) *
            ∏ v ∈ Sinf, (w v.1).onePointApprox (α v.1) (algebraMap K F β) ^ v.mult := by
          refine mul_nonneg (Finset.prod_nonneg fun u hu ↦ ?_) (Finset.prod_nonneg fun u _ ↦ ?_)
          · exact pow_nonneg (le_trans zero_le_one (hCfun1 u.1 (Or.inl ⟨u, hu, rfl⟩))) _
          · exact pow_nonneg ((w u.1).onePointApprox_nonneg _ _) _
        calc (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F γ - α' v.1)) ^ v.mult) *
              ∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F γ - α' v.1))
            ≤ ((∏ v ∈ Sinf, Cfun v.1 ^ v.mult) *
                ∏ v ∈ Sinf, (w v.1).onePointApprox (α v.1) (algebraMap K F β) ^ v.mult) *
              ((∏ v ∈ Sfin, Cfun v.1) *
                ∏ v ∈ Sfin, (w v.1).onePointApprox (α v.1) (algebraMap K F β)) :=
              mul_le_mul hA hBb h0 h1
          _ = _ := by ring
    _ ≤ Ctot * mulHeight₁ β ^ (-κ) := by
        refine mul_le_mul_of_nonneg_left hβ (by linarith)
    _ ≤ Ctot * (M ^ κ * mulHeight₁ γ ^ (-κ)) :=
        mul_le_mul_of_nonneg_left hrpow (by linarith)
    _ = C₂ * mulHeight₁ γ ^ (-κ) := by rw [hC₂def]; ring
    _ ≤ mulHeight₁ γ ^ (κ - κ₁) * mulHeight₁ γ ^ (-κ) :=
        mul_le_mul_of_nonneg_right hC₂le (Real.rpow_nonneg hγpos.le _)
    _ = mulHeight₁ γ ^ (-κ₁) := by
        rw [← Real.rpow_add hγpos]
        ring_nf

/-! ### Acceptance criteria -/

/-- **Conformance: Layer 3.2 is the case of finite targets.** With every target in `F`, the
statement above is Roth's theorem as Layer 3.2 proves it. -/
example (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (α : AbsoluteValue K ℝ → F) {κ : ℝ} (hκ : 2 < κ) :
    {β : K | (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult) *
      ∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F β - α v.1))
        ≤ mulHeight₁ β ^ (-κ)}.Finite := by
  have h := finite_setOf_prod_onePointApprox_le Sinf Sfin w hwInf hwFin
    (fun u ↦ ((α u : F) : OnePoint F)) hκ
  simpa using h

/-- **The factor at `∞` is junk-free at `0`, where the roadmap's reading is not.** The value of
the factor at `β = 0` is `1`; `min 1 (W 0)⁻¹` is `0`, because `(0 : ℝ)⁻¹ = 0`. -/
example (W : AbsoluteValue F ℝ) : W.onePointApprox ∞ 0 = 1 ∧ min 1 (W 0)⁻¹ = 0 := by
  constructor
  · rw [AbsoluteValue.onePointApprox_infty, map_zero, max_eq_left zero_le_one, inv_one]
  · rw [map_zero, inv_zero, min_eq_right zero_le_one]

/-- **Rejection test: `∞` is not the target `0`.** At a `β` of size `2` the factor at the target
`∞` is `1 / 2` and the factor at the target `0` is `1`, so the two targets are not
interchangeable and the `OnePoint` in the statement is not decoration. -/
example (W : AbsoluteValue F ℝ) (β : F) (hβ : W β = 2) :
    W.onePointApprox ∞ β = 1 / 2 ∧ W.onePointApprox ((0 : F) : OnePoint F) β = 1 := by
  constructor
  · rw [AbsoluteValue.onePointApprox_infty, hβ, max_eq_right one_le_two]
    norm_num
  · rw [AbsoluteValue.onePointApprox_coe, sub_zero, hβ, min_eq_left one_le_two]

end NumberField

end

end Upstream82

-- Upstream file DiophantineApproximation/ProjectiveTarget.lean
section Upstream83
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/



/-!
# The zero of a linear form, as a target on the projective line

**Layer 3.4, the local dictionary.** The Subspace Theorem in two variables and Roth's theorem
speak about the same thing in two languages. The Subspace Theorem measures a point
`x = (x 0, x 1)` of `K²` by the values `|L v i x| v` of two linear forms at each place `v`; Roth's
theorem measures the single number `β = x 1 / x 0` by its distance to a target. The dictionary is
that the linear form `a X₀ + b X₁` vanishes at one point of the projective line — at `-a / b`, or
at `∞` when `b = 0` — and that, after dividing by the local sup norm of `x`, its value is that
distance up to a constant:

```text
|a x₀ + b x₁| v / ‖x‖ v  ≍  Λ v β      with      Λ = onePointApprox (formRoot a b).
```

This file proves the one inequality of that comparison which Layer 3.4 consumes, together with
the two elementary bounds that turn a pair of linearly independent forms into a pair of numbers
bounded above and below.

## Main results

* `OnePoint.formRoot`: the zero of `a X₀ + b X₁` in `OnePoint F`.
* `AbsoluteValue.onePointApprox_formRoot_le`: the local factor at that zero is at most a constant
  times the normalized value of the form.
* `AbsoluteValue.min_one_sub_mul_max_one_le`: the elementary inequality behind it.
* `AbsoluteValue.apply_add_mul_le`: the normalized value of a form is bounded above by the sum of
  the absolute values of its coefficients.
* `AbsoluteValue.le_max_apply_add_mul`: two forms with nonzero determinant cannot both be small.

## Implementation notes

⚠ **The constant is not the naive one.** The comparison `|a + b β| / max 1 |β| ≍ min 1 |β - t|`
fails with any constant that does not see the target: at `β` far away both sides are of size `1`,
but the left one only after dividing by `max 1 |β|`, and the ratio of the two sides at
intermediate `β` is governed by `|t|`. The constant used, `(2 + 2 |t|) / |b|`, is the smallest
shape that survives both regimes, and the proof splits at `|β| = 2 + 2 |t|`.

⚠ **The lower bound is a determinant, not a norm.** Two linear forms are "independent enough" at
a place exactly when `a₀ b₁ - a₁ b₀ ≠ 0`; the bound
`|a₀ b₁ - a₁ b₀| max 1 |β| ≤ (|a₀| + |a₁| + |b₀| + |b₁|) max i |a i + b i β|` is Cramer's rule
read at one absolute value, and it is what prevents both normalized values from being small at
once. Linear independence of the *forms* is converted to `a₀ b₁ - a₁ b₀ ≠ 0` in
`DiophantineApproximation/ApproxProd.lean`, where the index type is available.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Example 7.2.7.

This is part of Layer 3.4 of the `DiophantineApproximation` roadmap.
-/

section

open OnePoint

namespace OnePoint

variable {F : Type*} [Field F]

open scoped Classical in
/-- **The zero of the linear form `a X₀ + b X₁`**, read in the chart `[x₀ : x₁] ↦ x₁ / x₀` of the
projective line: the point `-(a / b)`, and the point at infinity when `b = 0`. -/
noncomputable def formRoot (a b : F) : OnePoint F :=
  if b = 0 then ∞ else ((-(a / b) : F) : OnePoint F)

theorem formRoot_of_eq_zero (a : F) : formRoot a (0 : F) = ∞ := by
  rw [formRoot, ite_eq_left rfl]

theorem formRoot_of_ne_zero (a : F) {b : F} (hb : b ≠ 0) :
    formRoot a b = ((-(a / b) : F) : OnePoint F) := by
  rw [formRoot, ite_eq_right hb]

end OnePoint

/-- If neither of two nonnegative reals is small — their maximum is at least `D⁻¹` — then their
minimum is at most `D` times their product. This is how a lower bound on one local value of a
pair of linear forms turns the product of the Subspace Theorem into the single factor of Roth's
theorem. -/
theorem min_le_mul_of_inv_le_max {u v D : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hD : 0 < D)
    (h : D⁻¹ ≤ max u v) : min u v ≤ D * (u * v) := by
  have hmm : min u v * max u v = u * v := by
    rcases le_total u v with huv | huv
    · rw [min_eq_left huv, max_eq_right huv]
    · rw [min_eq_right huv, max_eq_left huv, mul_comm]
  have hmin : (0 : ℝ) ≤ min u v := le_min hu hv
  have hstep : min u v * D⁻¹ ≤ min u v * max u v := mul_le_mul_of_nonneg_left h hmin
  rw [hmm] at hstep
  have hmul : min u v * D⁻¹ * D ≤ u * v * D := mul_le_mul_of_nonneg_right hstep hD.le
  calc min u v = min u v * D⁻¹ * D := by field_simp
    _ ≤ u * v * D := hmul
    _ = D * (u * v) := by ring

namespace AbsoluteValue

variable {F : Type*} [Field F] (W : AbsoluteValue F ℝ)

open scoped Classical in
/-- The constant of `AbsoluteValue.onePointApprox_formRoot_le`, attached to the linear form
`a X₀ + b X₁`. -/
noncomputable def formConst (a b : F) : ℝ :=
  if b = 0 then (W a)⁻¹ else (2 + 2 * W (a / b)) / W b

theorem formConst_of_eq_zero (a : F) : W.formConst a (0 : F) = (W a)⁻¹ := by
  rw [formConst, ite_eq_left rfl]

theorem formConst_of_ne_zero (a : F) {b : F} (hb : b ≠ 0) :
    W.formConst a b = (2 + 2 * W (a / b)) / W b := by
  rw [formConst, ite_eq_right hb]

/-- The constant is positive as soon as the form is not the zero form. -/
theorem formConst_pos {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) : 0 < W.formConst a b := by
  rcases eq_or_ne b 0 with rfl | hb
  · have ha : a ≠ 0 := hab.resolve_right fun h ↦ h rfl
    rw [W.formConst_of_eq_zero]
    exact inv_pos.mpr (W.pos ha)
  · rw [W.formConst_of_ne_zero a hb]
    have : (0 : ℝ) ≤ W (a / b) := W.nonneg _
    exact div_pos (by linarith) (W.pos hb)

/-- The constant is never negative, whatever the form. -/
theorem formConst_nonneg (a b : F) : 0 ≤ W.formConst a b := by
  rcases eq_or_ne b 0 with rfl | hb
  · rw [W.formConst_of_eq_zero]
    exact inv_nonneg.mpr (W.nonneg a)
  · rw [W.formConst_of_ne_zero a hb]
    exact div_nonneg (by linarith [W.nonneg (a / b)]) (W.nonneg b)

/-- **The elementary inequality behind the comparison.** Truncating at `1` costs a factor
`2 + 2 |t|`, and no less: the two sides change places at `|β| = 2 + 2 |t|`. -/
theorem min_one_sub_mul_max_one_le (t β : F) :
    min 1 (W (β - t)) * max 1 (W β) ≤ (2 + 2 * W t) * W (β - t) := by
  have hT : (0 : ℝ) ≤ W t := W.nonneg t
  have hX : (0 : ℝ) ≤ W (β - t) := W.nonneg _
  have hB : (0 : ℝ) ≤ W β := W.nonneg β
  have hlow : W β ≤ W (β - t) + W t := by
    calc W β = W (β - t + t) := by ring_nf
      _ ≤ W (β - t) + W t := W.add_le _ _
  rcases le_or_gt (W β) (2 + 2 * W t) with hcase | hcase
  · have h1 : max 1 (W β) ≤ 2 + 2 * W t := max_le (by linarith) hcase
    have h2 : min 1 (W (β - t)) ≤ W (β - t) := min_le_right _ _
    have h3 : (0 : ℝ) ≤ min 1 (W (β - t)) := le_min zero_le_one hX
    nlinarith
  · have hXbig : 1 < W (β - t) := by linarith
    rw [min_eq_left hXbig.le, one_mul, max_eq_right (by linarith)]
    nlinarith

/-- **The comparison.** The local approximation factor at the zero of the linear form
`a X₀ + b X₁` is at most a constant times the value of the form at `(1, β)`, normalized by the
local sup norm `max 1 |β|` of that point. -/
theorem onePointApprox_formRoot_le {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) (β : F) :
    W.onePointApprox (OnePoint.formRoot a b) β
      ≤ W.formConst a b * (W (a + b * β) / max 1 (W β)) := by
  have hA : (0 : ℝ) < max 1 (W β) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rcases eq_or_ne b 0 with rfl | hb
  · have ha : a ≠ 0 := hab.resolve_right fun h ↦ h rfl
    have ha0 : W a ≠ 0 := (W.pos ha).ne'
    rw [OnePoint.formRoot_of_eq_zero, W.formConst_of_eq_zero, onePointApprox_infty, zero_mul,
      add_zero, show (W a)⁻¹ * (W a / max 1 (W β)) = (max 1 (W β))⁻¹ by field_simp]
  · have hb0 : W b ≠ 0 := (W.pos hb).ne'
    rw [OnePoint.formRoot_of_ne_zero a hb, W.formConst_of_ne_zero a hb, onePointApprox_coe]
    have hfac : a + b * β = b * (β - -(a / b)) := by field_simp; ring
    rw [hfac, map_mul, show (2 + 2 * W (a / b)) / W b * (W b * W (β - -(a / b)) / max 1 (W β))
      = (2 + 2 * W (a / b)) * W (β - -(a / b)) / max 1 (W β) by field_simp, le_div_iff₀ hA]
    have key := W.min_one_sub_mul_max_one_le (-(a / b)) β
    rw [AbsoluteValue.map_neg] at key
    exact key

/-- The normalized value of a linear form at `(1, β)` is at most the sum of the absolute values
of its coefficients. This is the bound that keeps the *other* factor of the local product of the
Subspace Theorem from being large. -/
theorem apply_add_mul_div_le (a b β : F) : W (a + b * β) / max 1 (W β) ≤ W a + W b := by
  have hA : (0 : ℝ) < max 1 (W β) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1 : (1 : ℝ) ≤ max 1 (W β) := le_max_left _ _
  have h2 : W β ≤ max 1 (W β) := le_max_right _ _
  have ha : (0 : ℝ) ≤ W a := W.nonneg a
  have hb : (0 : ℝ) ≤ W b := W.nonneg b
  rw [div_le_iff₀ hA]
  calc W (a + b * β) ≤ W a + W (b * β) := W.add_le _ _
    _ = W a + W b * W β := by rw [map_mul]
    _ ≤ (W a + W b) * max 1 (W β) := by nlinarith

/-- **Cramer's rule at one absolute value.** Two linear forms whose determinant does not vanish
cannot both take a small value at `(1, β)`: the determinant, measured against the local sup norm
of `(1, β)`, is at most the size of the coefficients times the larger of the two values. -/
theorem le_max_apply_add_mul (a₀ b₀ a₁ b₁ β : F) :
    W (a₀ * b₁ - a₁ * b₀) * max 1 (W β)
      ≤ (W a₀ + W a₁ + W b₀ + W b₁) * max (W (a₀ + b₀ * β)) (W (a₁ + b₁ * β)) := by
  set u₀ : F := a₀ + b₀ * β with hu₀
  set u₁ : F := a₁ + b₁ * β with hu₁
  set M : ℝ := max (W u₀) (W u₁) with hM
  have hM₀ : W u₀ ≤ M := le_max_left _ _
  have hM₁ : W u₁ ≤ M := le_max_right _ _
  have hMnn : (0 : ℝ) ≤ M := le_trans (W.nonneg _) hM₀
  have ha₀ : (0 : ℝ) ≤ W a₀ := W.nonneg _
  have ha₁ : (0 : ℝ) ≤ W a₁ := W.nonneg _
  have hb₀ : (0 : ℝ) ≤ W b₀ := W.nonneg _
  have hb₁ : (0 : ℝ) ≤ W b₁ := W.nonneg _
  have hd : (0 : ℝ) ≤ W (a₀ * b₁ - a₁ * b₀) := W.nonneg _
  -- the two Cramer identities
  have e₀ : a₀ * b₁ - a₁ * b₀ = b₁ * u₀ - b₀ * u₁ := by rw [hu₀, hu₁]; ring
  have e₁ : (a₀ * b₁ - a₁ * b₀) * β = a₀ * u₁ - a₁ * u₀ := by rw [hu₀, hu₁]; ring
  have h₀ : W (a₀ * b₁ - a₁ * b₀) ≤ (W b₀ + W b₁) * M := by
    calc W (a₀ * b₁ - a₁ * b₀) = W (b₁ * u₀ - b₀ * u₁) := by rw [e₀]
      _ ≤ W (b₁ * u₀) + W (b₀ * u₁) := W.sub_le_add _ _
      _ = W b₁ * W u₀ + W b₀ * W u₁ := by rw [map_mul, map_mul]
      _ ≤ (W b₀ + W b₁) * M := by nlinarith
  have h₁ : W (a₀ * b₁ - a₁ * b₀) * W β ≤ (W a₀ + W a₁) * M := by
    calc W (a₀ * b₁ - a₁ * b₀) * W β = W ((a₀ * b₁ - a₁ * b₀) * β) := (map_mul _ _ _).symm
      _ = W (a₀ * u₁ - a₁ * u₀) := by rw [e₁]
      _ ≤ W (a₀ * u₁) + W (a₁ * u₀) := W.sub_le_add _ _
      _ = W a₀ * W u₁ + W a₁ * W u₀ := by rw [map_mul, map_mul]
      _ ≤ (W a₀ + W a₁) * M := by nlinarith
  rcases le_or_gt (W β) 1 with hβ | hβ
  · rw [max_eq_left hβ, mul_one]
    nlinarith
  · rw [max_eq_right hβ.le]
    nlinarith

/-- **The local comparison, for a pair of forms.** At one absolute value, the smaller of the two
local approximation factors at the zeros of two linear forms with nonvanishing determinant is at
most a constant — depending on the forms alone — times the *product* of the two normalized values.
This is the local statement Layer 3.4 needs: it converts the product of the Subspace Theorem into
the single factor of Roth's theorem, at the cost of not knowing which of the two targets is the
relevant one. -/
theorem onePointApprox_min_le {a₀ b₀ a₁ b₁ : F} (hd : a₀ * b₁ - a₁ * b₀ ≠ 0) (β : F) :
    min (W.onePointApprox (OnePoint.formRoot a₀ b₀) β)
        (W.onePointApprox (OnePoint.formRoot a₁ b₁) β)
      ≤ (W.formConst a₀ b₀ + W.formConst a₁ b₁)
          * ((W a₀ + W a₁ + W b₀ + W b₁) / W (a₀ * b₁ - a₁ * b₀))
          * (W (a₀ + b₀ * β) / max 1 (W β) * (W (a₁ + b₁ * β) / max 1 (W β))) := by
  have hA : (0 : ℝ) < max 1 (W β) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hab₀ : a₀ ≠ 0 ∨ b₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hd (by rw [hcon.1, hcon.2]; ring)
  have hab₁ : a₁ ≠ 0 ∨ b₁ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hd (by rw [hcon.1, hcon.2]; ring)
  set u₀ : ℝ := W (a₀ + b₀ * β) / max 1 (W β) with hu₀
  set u₁ : ℝ := W (a₁ + b₁ * β) / max 1 (W β) with hu₁
  have hu₀nn : (0 : ℝ) ≤ u₀ := div_nonneg (W.nonneg _) hA.le
  have hu₁nn : (0 : ℝ) ≤ u₁ := div_nonneg (W.nonneg _) hA.le
  set C₀ : ℝ := W.formConst a₀ b₀ with hC₀
  set C₁ : ℝ := W.formConst a₁ b₁ with hC₁
  have hC₀pos : 0 < C₀ := W.formConst_pos hab₀
  have hC₁pos : 0 < C₁ := W.formConst_pos hab₁
  set Sc : ℝ := W a₀ + W a₁ + W b₀ + W b₁ with hSc
  have hScpos : 0 < Sc := by
    have h₁ : (0 : ℝ) ≤ W a₁ := W.nonneg _
    have h₂ : (0 : ℝ) ≤ W b₁ := W.nonneg _
    have h₃ : (0 : ℝ) ≤ W a₀ := W.nonneg _
    have h₄ : (0 : ℝ) ≤ W b₀ := W.nonneg _
    rcases hab₀ with h | h
    · have := W.pos h; rw [hSc]; linarith
    · have := W.pos h; rw [hSc]; linarith
  have hdpos : 0 < W (a₀ * b₁ - a₁ * b₀) := W.pos hd
  -- neither normalized value is small
  have hmax : (Sc / W (a₀ * b₁ - a₁ * b₀))⁻¹ ≤ max u₀ u₁ := by
    have key := W.le_max_apply_add_mul a₀ b₀ a₁ b₁ β
    have hdiv : max u₀ u₁ = max (W (a₀ + b₀ * β)) (W (a₁ + b₁ * β)) / max 1 (W β) := by
      rw [hu₀, hu₁, max_div_div_right hA.le]
    rw [hdiv, inv_div, le_div_iff₀ hA, div_mul_eq_mul_div, div_le_iff₀ hScpos]
    calc W (a₀ * b₁ - a₁ * b₀) * max 1 (W β)
        ≤ Sc * max (W (a₀ + b₀ * β)) (W (a₁ + b₁ * β)) := key
      _ = max (W (a₀ + b₀ * β)) (W (a₁ + b₁ * β)) * Sc := by ring
  have hminuv : min u₀ u₁ ≤ Sc / W (a₀ * b₁ - a₁ * b₀) * (u₀ * u₁) :=
    min_le_mul_of_inv_le_max hu₀nn hu₁nn (div_pos hScpos hdpos) hmax
  -- the two comparisons, and the choice of the smaller one
  have hstep₀ : W.onePointApprox (OnePoint.formRoot a₀ b₀) β ≤ C₀ * u₀ :=
    W.onePointApprox_formRoot_le hab₀ β
  have hstep₁ : W.onePointApprox (OnePoint.formRoot a₁ b₁) β ≤ C₁ * u₁ :=
    W.onePointApprox_formRoot_le hab₁ β
  have hmin : min (C₀ * u₀) (C₁ * u₁) ≤ (C₀ + C₁) * min u₀ u₁ := by
    rcases le_total u₀ u₁ with h | h
    · rw [min_eq_left h]
      exact le_trans (min_le_left _ _) (by nlinarith)
    · rw [min_eq_right h]
      exact le_trans (min_le_right _ _) (by nlinarith)
  calc min (W.onePointApprox (OnePoint.formRoot a₀ b₀) β)
        (W.onePointApprox (OnePoint.formRoot a₁ b₁) β)
      ≤ min (C₀ * u₀) (C₁ * u₁) := min_le_min hstep₀ hstep₁
    _ ≤ (C₀ + C₁) * min u₀ u₁ := hmin
    _ ≤ (C₀ + C₁) * (Sc / W (a₀ * b₁ - a₁ * b₀) * (u₀ * u₁)) := by
        exact mul_le_mul_of_nonneg_left hminuv (by linarith)
    _ = (C₀ + C₁) * (Sc / W (a₀ * b₁ - a₁ * b₀)) * (u₀ * u₁) := by ring

end AbsoluteValue

/-! ### Acceptance criteria -/

/-- **The zero of the form `a X₀` is the point at infinity.** This is the bridge to Layer 3.3:
the form that does not involve `X₁` vanishes only at `[0 : 1]`, whose image in the chart
`[x₀ : x₁] ↦ x₁ / x₀` is `∞`, and the local factor there is `(max 1 |β|)⁻¹`. -/
example {F : Type*} [Field F] (a : F) : OnePoint.formRoot a (0 : F) = ∞ :=
  OnePoint.formRoot_of_eq_zero a

/-- **The zero of the form `X₁ - t X₀` is `t`.** This is the other end of the bridge: the forms
of Roth's theorem are `X₀` and `X₁ - α v X₀`, and their zeros are `∞` and `α v`. -/
example {F : Type*} [Field F] (t : F) : OnePoint.formRoot (-t) (1 : F) = (t : OnePoint F) := by
  rw [OnePoint.formRoot_of_ne_zero _ one_ne_zero, div_one, neg_neg]

/-- **The comparison is an equality at the target `∞`.** No truncation happens there, so the
constant is exactly `|a|⁻¹`; the two branches of `formConst` are different in kind, and only the
finite one pays for the truncation. -/
example {F : Type*} [Field F] (W : AbsoluteValue F ℝ) {a : F} (ha : a ≠ 0) (β : F) :
    W.onePointApprox (OnePoint.formRoot a 0) β
      = W.formConst a 0 * (W (a + 0 * β) / max 1 (W β)) := by
  have hA : (0 : ℝ) < max 1 (W β) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ha0 : W a ≠ 0 := (W.pos ha).ne'
  rw [OnePoint.formRoot_of_eq_zero, W.formConst_of_eq_zero,
    AbsoluteValue.onePointApprox_infty, zero_mul, add_zero]
  field_simp

/-- **Sharpness: the constant of the comparison must depend on the target.** At `β = t + 1` the
truncated factor is `1` while the untruncated one is `1 / max 1 |β|`, so no constant independent
of `t` can bound the first by the second. This is why `formConst` carries `2 + 2 |t|` and not a
numeral, and it is what forces Layer 3.4 to absorb a constant by lowering the exponent. -/
example (c : ℝ) : ∃ t β : ℝ, ¬(min 1 |β - t| * max 1 |β| ≤ c * |β - t|) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max c 0)
  have hn0 : (0 : ℝ) ≤ n := le_trans (le_max_right c 0) hn.le
  have hnc : c < n := lt_of_le_of_lt (le_max_left c 0) hn
  refine ⟨(n : ℝ), (n : ℝ) + 1, ?_⟩
  rw [show ((n : ℝ) + 1 - n) = 1 by ring, abs_one, min_self,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1), max_eq_right (by linarith), one_mul,
    mul_one]
  linarith

end
end Upstream83
