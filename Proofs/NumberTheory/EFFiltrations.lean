import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Proofs.NumberTheory.EFTwists
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas
import Proofs.NumberTheory.SubspaceTheorem
import Mathlib.LinearAlgebra.Matrix.Rank
import Proofs.NumberTheory.EFAuxiliary

/-!
Adapted for Lean 4.36 from rwst/Subspace-Theorems at commit
30cdebcd87e4d990b3f08e1b3828b3bda7883c06. See Subspace-LICENSE.txt.
The original copyright and authorship are recorded at each source
boundary. The port reuses the local qualitative development, groups
imports and encloses the source files in individual Lean sections.
-/

-- Upstream file STForMathlib/LinearAlgebra/WeightFiltration.lean
section IntervalSource22
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.


/-!
# The filtration of a supermodular weight on subspaces

Let `w` be a real function on the subspaces of a finite-dimensional vector space that is
*supermodular*, `w U₁ + w U₂ ≤ w (U₁ ⊓ U₂) + w (U₁ ⊔ U₂)`, and takes finitely many values. For
subspaces `U < V` put `μ(V, U) = (w V - w U) / (dim V - dim U)`, the slope of the segment from
`P(U) = (dim U, w U)` to `P(V)` (`Submodule.weightSlope w U V`). Then:

* among the proper subspaces of `V` minimizing `μ(V, ·)` there is a least one, the
  *destabilizing subspace* of `V` (EF13 Lemma 15.2 (i));
* for this `T` and any `U < V`, `μ(V, U ⊓ T) ≤ μ(V, U)` (EF13 Lemma 15.2 (ii));
* there is a unique filtration `0 = T₀ < T₁ < ⋯ < T_r = V` whose points `P(T_l)` are the vertices
  of the upper convex hull of the `P(U)`, `U ≤ V` (EF13 Lemma 15.4). It is built downward, each
  `T_{l-1}` being the destabilizing subspace of `T_l`.

This is an adaptation of the Harder–Narasimhan filtration of G. Faltings and G. Wüstholz,
*Diophantine approximations on projective spaces*, Invent. Math. **116** (1994), 109–138, made by
J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, §15. There `w` is the weight `w_{L,c}` of a system of linear
forms with exponents, which is supermodular by EF13 Lemma 15.1.

## Main definitions

* `Submodule.IsSupermodularWeight w`: `w` is supermodular.
* `Submodule.weightSlope w U V`: the slope `μ(V, U)`.
* `Submodule.IsDestabilizing w V T`: `T` is the least proper subspace of `V` minimizing `μ(V, ·)`.
* `Submodule.IsWeightFiltration w V r T`: `T 0 = ⊥ < T 1 < ⋯ < T r = V` with strictly decreasing
  slopes, and every `P(U)`, `U ≤ V`, on or below each line through consecutive `P(T_l)`.

## Main results

* `Submodule.exists_isDestabilizing`, `Submodule.IsDestabilizing.unique`: EF13 Lemma 15.2 (i).
* `Submodule.weightSlope_inf_le`: EF13 Lemma 15.2 (ii).
* `Submodule.exists_isWeightFiltration`, `Submodule.IsWeightFiltration.unique`: EF13 Lemma 15.4.
* `Submodule.IsDestabilizing.map_eq`, `Submodule.IsWeightFiltration.map_eq`: a lattice automorphism
  of the subspaces that preserves dimensions and `w` and fixes `V` fixes the destabilizing subspace
  and the filtration. Applied to Galois conjugation this gives "defined over `K`" in EF13.

## Implementation notes

EF13 describes the filtration through the upper convex hull `C(V)` of the points `P(U)`. Here the
convex hull is not formed: the points `P(T_l)` are the vertices of the boundary of `C(V)` exactly
when the slopes `μ(T_{l+1}, T_l)` strictly decrease and every `P(U)` lies on or below each of the
lines through `P(T_l)` and `P(T_{l+1})` (the boundary is concave, so it is the minimum of these
lines). That is the definition of `IsWeightFiltration`.

EF13 takes `T` of minimal dimension among the minimizers; by Lemma 15.2 (ii) such a `T` is
contained in every minimizer, and `IsDestabilizing` records this stronger form, from which the
uniqueness is immediate.
-/



open Module

namespace Submodule

variable {k M : Type*} [DivisionRing k] [AddCommGroup M] [Module k M] [FiniteDimensional k M]

/-- A real function on subspaces is **supermodular**: `w U₁ + w U₂ ≤ w (U₁ ⊓ U₂) + w (U₁ ⊔ U₂)`
(EF13 Lemma 15.1 for the weight `w_{L,c}`). -/
def IsSupermodularWeight (w : Submodule k M → ℝ) : Prop :=
  ∀ U₁ U₂ : Submodule k M, w U₁ + w U₂ ≤ w (U₁ ⊓ U₂) + w (U₁ ⊔ U₂)

/-- **The slope** `μ(V, U) = (w V - w U) / (dim V - dim U)` of EF13 (15.6): the slope of the
segment from `(dim U, w U)` to `(dim V, w V)`. -/
noncomputable def weightSlope (w : Submodule k M → ℝ) (U V : Submodule k M) : ℝ :=
  (w V - w U) / ((finrank k V : ℝ) - finrank k U)

variable {w : Submodule k M → ℝ} {U V T : Submodule k M}

omit [FiniteDimensional k M] in
theorem IsSupermodularWeight.add {w' : Submodule k M → ℝ} (hw : IsSupermodularWeight w)
    (hw' : IsSupermodularWeight w') : IsSupermodularWeight (fun U ↦ w U + w' U) := fun U₁ U₂ ↦ by
  have := hw U₁ U₂
  have := hw' U₁ U₂
  linarith

omit [FiniteDimensional k M] in
theorem IsSupermodularWeight.sum {α : Type*} (s : Finset α) {w : α → Submodule k M → ℝ}
    (hw : ∀ a ∈ s, IsSupermodularWeight (w a)) :
    IsSupermodularWeight (fun U ↦ ∑ a ∈ s, w a U) := fun U₁ U₂ ↦ by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a ha ↦ hw a ha U₁ U₂

theorem finrank_sub_finrank_pos (h : U < V) : (0 : ℝ) < finrank k V - finrank k U :=
  sub_pos.2 (Nat.cast_lt.2 (finrank_lt_finrank_of_lt h))

theorem weightSlope_mul (h : U < V) :
    weightSlope w U V * ((finrank k V : ℝ) - finrank k U) = w V - w U :=
  div_mul_cancel₀ _ (finrank_sub_finrank_pos h).ne'

theorem le_weightSlope_iff (h : U < V) {μ : ℝ} :
    μ ≤ weightSlope w U V ↔ μ * ((finrank k V : ℝ) - finrank k U) ≤ w V - w U :=
  le_div_iff₀ (finrank_sub_finrank_pos h)

theorem lt_weightSlope_iff (h : U < V) {μ : ℝ} :
    μ < weightSlope w U V ↔ μ * ((finrank k V : ℝ) - finrank k U) < w V - w U :=
  lt_div_iff₀ (finrank_sub_finrank_pos h)

theorem weightSlope_le_iff (h : U < V) {μ : ℝ} :
    weightSlope w U V ≤ μ ↔ w V - w U ≤ μ * ((finrank k V : ℝ) - finrank k U) :=
  div_le_iff₀ (finrank_sub_finrank_pos h)

/-- **EF13 Lemma 15.2 (ii)**: if `T < V` minimizes `μ(V, ·)`, then `μ(V, U ⊓ T) ≤ μ(V, U)` for
every `U < V`. -/
theorem weightSlope_inf_le (hw : IsSupermodularWeight w) (hT : T < V)
    (hmin : ∀ U < V, weightSlope w T V ≤ weightSlope w U V) (hU : U < V) :
    weightSlope w (U ⊓ T) V ≤ weightSlope w U V := by
  have hUT : U ⊓ T < V := lt_of_le_of_lt inf_le_right hT
  have hA : ∀ W ≤ V, weightSlope w T V * ((finrank k V : ℝ) - finrank k W) ≤ w V - w W := by
    intro W hW
    rcases hW.lt_or_eq with hW | rfl
    · exact (le_weightSlope_iff hW).1 (hmin W hW)
    · simp
  have h1 := hA (U ⊔ T) (sup_le hU.le hT.le)
  have h2 := weightSlope_mul (w := w) hT
  have h3 := weightSlope_mul (w := w) hU
  have h4 := hw U T
  have h5 : (finrank k ↥(U ⊔ T) : ℝ) + finrank k ↥(U ⊓ T) = finrank k U + finrank k T := by
    exact_mod_cast finrank_sup_add_finrank_inf_eq U T
  have h6 : (finrank k ↥(U ⊓ T) : ℝ) ≤ finrank k U := Nat.cast_le.2 (finrank_mono inf_le_left)
  have h7 := hmin U hU
  have h8 := congrArg (weightSlope w T V * ·) h5
  simp only [mul_add] at h8
  rw [weightSlope_le_iff hUT]
  nlinarith [mul_nonneg (sub_nonneg.2 h7) (sub_nonneg.2 h6)]

/-- **The destabilizing subspace** `T` of `V` (EF13 Lemma 15.2 (i), and (2.21) for `V = Ωⁿ`): a
proper subspace minimizing `μ(V, ·)` and contained in every other minimizer. -/
structure IsDestabilizing (w : Submodule k M → ℝ) (V T : Submodule k M) : Prop where
  lt : T < V
  le : ∀ U < V, weightSlope w T V ≤ weightSlope w U V
  least : ∀ U < V, weightSlope w U V = weightSlope w T V → T ≤ U

/-- **EF13 Lemma 15.2 (i)**, existence: a nonzero subspace has a destabilizing subspace. -/
theorem exists_isDestabilizing (hw : IsSupermodularWeight w) (hfin : (Set.range w).Finite)
    (hV : V ≠ ⊥) : ∃ T, IsDestabilizing w V T := by
  classical
  set S := {x | ∃ U < V, weightSlope w U V = x}
  have hS : S.Finite := by
    refine (Set.Finite.image2 (fun a (b : ℕ) ↦ (w V - a) / ((finrank k V : ℝ) - b)) hfin
      (Set.finite_Iio (finrank k M + 1))).subset ?_
    rintro _ ⟨U, -, rfl⟩
    exact ⟨w U, ⟨U, rfl⟩, finrank k U, Nat.lt_succ_of_le (Submodule.finrank_le U), rfl⟩
  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hmin⟩ :=
    Set.exists_min_image S id hS ⟨_, ⊥, bot_lt_iff_ne_bot.2 hV, rfl⟩
  have hmin' : ∀ U < V, weightSlope w U₀ V ≤ weightSlope w U V := fun U hU ↦ hmin _ ⟨U, hU, rfl⟩
  have hex : ∃ d, ∃ U < V, weightSlope w U V = weightSlope w U₀ V ∧ finrank k U = d :=
    ⟨_, U₀, hU₀, rfl, rfl⟩
  obtain ⟨T, hT, hTμ, hTd⟩ := Nat.find_spec hex
  have hTmin : ∀ U < V, weightSlope w T V ≤ weightSlope w U V := fun U hU ↦
    hTμ ▸ hmin' U hU
  refine ⟨T, hT, hTmin, fun U hU hUμ ↦ ?_⟩
  have hUT : U ⊓ T < V := lt_of_le_of_lt inf_le_right hT
  have h2 : weightSlope w (U ⊓ T) V = weightSlope w U₀ V :=
    le_antisymm ((weightSlope_inf_le hw hT hTmin hU).trans (hUμ.trans hTμ).le) (hmin' _ hUT)
  have h3 : Nat.find hex ≤ finrank k ↥(U ⊓ T) := Nat.find_min' hex ⟨_, hUT, h2, rfl⟩
  have h4 : U ⊓ T = T := eq_of_le_of_finrank_le inf_le_right (hTd.trans_le h3)
  exact h4 ▸ inf_le_left

omit [FiniteDimensional k M] in
/-- **EF13 Lemma 15.2 (i)**, uniqueness. -/
theorem IsDestabilizing.unique {T' : Submodule k M} (h : IsDestabilizing w V T)
    (h' : IsDestabilizing w V T') : T = T' :=
  le_antisymm (h.least _ h'.lt (le_antisymm (h'.le _ h.lt) (h.le _ h'.lt)))
    (h'.least _ h.lt (le_antisymm (h.le _ h'.lt) (h'.le _ h.lt)))

/-- Below the destabilizing subspace `T` of `V` the slopes are steeper: `μ(V, T) < μ(T, A)` for
`A < T`. -/
theorem IsDestabilizing.weightSlope_lt (h : IsDestabilizing w V T) {A : Submodule k M}
    (hA : A < T) : weightSlope w T V < weightSlope w A T := by
  have hAV : A < V := hA.trans h.lt
  have h1 : weightSlope w T V < weightSlope w A V :=
    lt_of_le_of_ne (h.le A hAV) fun he ↦ hA.not_ge (h.least A hAV he.symm)
  rw [lt_weightSlope_iff hAV] at h1
  rw [lt_weightSlope_iff hA]
  have h2 := weightSlope_mul (w := w) h.lt
  linarith

omit [FiniteDimensional k M] in
/-- **Transport of the destabilizing subspace** along an isomorphism of the lattices of subspaces
of two spaces that preserves dimensions and carries `w` to `w'`. -/
theorem IsDestabilizing.orderIso {M' : Type*} [AddCommGroup M'] [Module k M']
    {w' : Submodule k M' → ℝ} (h : IsDestabilizing w V T)
    (e' : Submodule k M ≃o Submodule k M') (he' : ∀ U, finrank k ↥(e' U) = finrank k U)
    (hw' : ∀ U, w' (e' U) = w U) : IsDestabilizing w' (e' V) (e' T) := by
  have hs : ∀ A B, weightSlope w' (e' A) (e' B) = weightSlope w A B := fun A B ↦ by
    simp only [weightSlope, he', hw']
  refine ⟨e'.lt_iff_lt.2 h.lt, fun U hU ↦ ?_, fun U hU hUμ ↦ ?_⟩
  · rw [← e'.apply_symm_apply U] at hU ⊢
    rw [hs, hs]
    exact h.le _ (e'.lt_iff_lt.1 hU)
  · rw [← e'.apply_symm_apply U] at hU hUμ ⊢
    rw [hs, hs] at hUμ
    exact e'.monotone (h.least _ (e'.lt_iff_lt.1 hU) hUμ)

section Map

variable (e : Submodule k M ≃o Submodule k M) (he : ∀ U, finrank k ↥(e U) = finrank k U)
  (hwe : ∀ U, w (e U) = w U)
include he hwe

omit [FiniteDimensional k M] in
theorem weightSlope_orderIso (A B : Submodule k M) :
    weightSlope w (e A) (e B) = weightSlope w A B := by
  simp only [weightSlope, he, hwe]

omit [FiniteDimensional k M] in
/-- A lattice automorphism of the subspaces preserving dimensions and `w` and fixing `V` maps the
destabilizing subspace of `V` to a destabilizing subspace. -/
theorem IsDestabilizing.map (h : IsDestabilizing w V T) (hV : e V = V) :
    IsDestabilizing w V (e T) := by
  have hV' : e.symm V = V := by rw [e.symm_apply_eq, hV]
  have hs : ∀ U, weightSlope w U V = weightSlope w (e.symm U) V := fun U ↦ by
    conv_lhs => rw [← e.apply_symm_apply U, ← hV]
    exact weightSlope_orderIso e he hwe _ _
  have hlt : ∀ U < V, e.symm U < V := fun U hU ↦ hV' ▸ e.symm.lt_iff_lt.2 hU
  refine ⟨hV ▸ e.lt_iff_lt.2 h.lt, fun U hU ↦ ?_, fun U hU hUμ ↦ ?_⟩
  · rw [hs U, hs (e T), e.symm_apply_apply]
    exact h.le _ (hlt U hU)
  · rw [hs U, hs (e T), e.symm_apply_apply] at hUμ
    rw [← e.apply_symm_apply U]
    exact e.monotone (h.least _ (hlt U hU) hUμ)

omit [FiniteDimensional k M] in
/-- **The destabilizing subspace is invariant** (EF13 Lemma 15.2 (i), "defined over `K`"). -/
theorem IsDestabilizing.map_eq (h : IsDestabilizing w V T) (hV : e V = V) : e T = T :=
  (h.map e he hwe hV).unique h

end Map

/-- **The filtration of `V` with respect to `w`** (EF13 Lemma 15.4): `T 0 = ⊥ < T 1 < ⋯ < T r = V`,
the slopes `μ(T_{l+1}, T_l)` strictly decrease, and for each `l < r` every point `(dim U, w U)`,
`U ≤ V`, lies on or below the line through `(dim T_l, w T_l)` and `(dim T_{l+1}, w T_{l+1})`.
So the `(dim T_l, w T_l)` are the vertices of the upper convex hull of the points
`(dim U, w U)`. Values of `T` beyond `r` are irrelevant. -/
structure IsWeightFiltration (w : Submodule k M → ℝ) (V : Submodule k M) (r : ℕ)
    (T : ℕ → Submodule k M) : Prop where
  zero : T 0 = ⊥
  top : T r = V
  lt : ∀ l < r, T l < T (l + 1)
  slope_lt : ∀ l, l + 2 ≤ r →
    weightSlope w (T (l + 1)) (T (l + 2)) < weightSlope w (T l) (T (l + 1))
  le : ∀ l < r, ∀ U ≤ V,
    w U ≤ w (T l) + weightSlope w (T l) (T (l + 1)) * ((finrank k U : ℝ) - finrank k (T l))

namespace IsWeightFiltration

variable {r : ℕ} {T : ℕ → Submodule k M}

omit [FiniteDimensional k M] in
theorem mono (h : IsWeightFiltration w V r T) {l l' : ℕ} (hl : l ≤ l') (hl' : l' ≤ r) :
    T l ≤ T l' := by
  induction l', hl using Nat.le_induction with
  | base => exact le_rfl
  | succ l' _ ih => exact (ih (by omega)).trans (h.lt l' (by omega)).le

omit [FiniteDimensional k M] in
theorem le_top (h : IsWeightFiltration w V r T) {l : ℕ} (hl : l ≤ r) : T l ≤ V :=
  h.top ▸ h.mono hl le_rfl

omit [FiniteDimensional k M] in
theorem bot_lt (h : IsWeightFiltration w V r T) (hr : 0 < r) : ⊥ < V :=
  h.zero ▸ (h.lt 0 hr).trans_le (h.le_top hr)

omit [FiniteDimensional k M] in
theorem weightSlope_anti (h : IsWeightFiltration w V r T) {l l' : ℕ} (hl : l ≤ l')
    (hl' : l' < r) :
    weightSlope w (T l') (T (l' + 1)) ≤ weightSlope w (T l) (T (l + 1)) := by
  induction l', hl using Nat.le_induction with
  | base => exact le_rfl
  | succ l' _ ih => exact (h.slope_lt l' (by omega)).le.trans (ih (by omega))

omit [FiniteDimensional k M] in
/-- Dropping the top: `T 0 < ⋯ < T s` is the filtration of `T s`. -/
theorem restrict {s : ℕ} (h : IsWeightFiltration w V (s + 1) T) :
    IsWeightFiltration w (T s) s T where
  zero := h.zero
  top := rfl
  lt l hl := h.lt l (by omega)
  slope_lt l hl := h.slope_lt l (by omega)
  le l hl U hU := h.le l (by omega) U (hU.trans (h.le_top (by omega)))

/-- The space preceding `V` in the filtration is the destabilizing subspace of `V`. -/
theorem isDestabilizing (hw : IsSupermodularWeight w) {s : ℕ}
    (h : IsWeightFiltration w V (s + 1) T) :
    IsDestabilizing w V (T s) := by
  have hlt : T s < V := h.top ▸ h.lt s (by omega)
  have hsV : weightSlope w (T s) (T (s + 1)) = weightSlope w (T s) V := by rw [h.top]
  have hle : ∀ U < V, weightSlope w (T s) V ≤ weightSlope w U V := by
    intro U hU
    rw [le_weightSlope_iff hU]
    have h1 := h.le s (by omega) U hU.le
    rw [hsV] at h1
    have h2 := weightSlope_mul (w := w) hlt
    linarith
  -- A minimizer has dimension at least `dim T s`.
  have hdim : ∀ U < V, weightSlope w U V = weightSlope w (T s) V →
      (finrank k (T s) : ℝ) ≤ finrank k U := by
    intro U hU hUμ
    refine not_lt.1 fun hd ↦ ?_
    rcases s with _ | t
    · rw [h.zero, finrank_bot, Nat.cast_zero] at hd
      exact (Nat.cast_nonneg _).not_gt hd
    · have hσ := h.slope_lt t (by omega)
      rw [h.top] at hσ
      have h1 := h.le t (by omega) U hU.le
      have h2 := weightSlope_mul (w := w) (h.lt t (by omega))
      have h3 := weightSlope_mul (w := w) hU
      have h4 := weightSlope_mul (w := w) hlt
      rw [hUμ] at h3
      nlinarith [mul_pos (sub_pos.2 hσ) (sub_pos.2 hd)]
  refine ⟨hlt, hle, fun U hU hUμ ↦ ?_⟩
  have hUT : U ⊓ T s < V := lt_of_le_of_lt inf_le_right hlt
  have h1 : weightSlope w (U ⊓ T s) V = weightSlope w (T s) V :=
    le_antisymm ((weightSlope_inf_le hw hlt hle hU).trans hUμ.le) (hle _ hUT)
  have h2 := hdim _ hUT h1
  have h3 : U ⊓ T s = T s := eq_of_le_of_finrank_le inf_le_right (by exact_mod_cast h2)
  exact h3 ▸ inf_le_left

/-- **EF13 Lemma 15.4**, uniqueness: two filtrations of `V` have the same length and agree up
to it. -/
theorem unique (hw : IsSupermodularWeight w) {r r' : ℕ} {T T' : ℕ → Submodule k M}
    (h : IsWeightFiltration w V r T) (h' : IsWeightFiltration w V r' T') :
    r = r' ∧ ∀ l ≤ r, T l = T' l := by
  induction r generalizing V r' with
  | zero =>
    have hV : V = ⊥ := h.top.symm.trans h.zero
    obtain rfl : r' = 0 := Nat.eq_zero_of_not_pos fun hr ↦ (h'.bot_lt hr).ne' hV
    exact ⟨rfl, fun l hl ↦ by rw [Nat.le_zero.1 hl, h.zero, h'.zero]⟩
  | succ s ih =>
    obtain ⟨s', rfl⟩ : ∃ s', r' = s' + 1 :=
      Nat.exists_eq_add_one.2 (Nat.pos_of_ne_zero fun hr ↦
        (h.bot_lt s.succ_pos).ne' (h'.top.symm.trans (hr ▸ h'.zero)))
    have hTs : T s = T' s' := (h.isDestabilizing hw).unique (h'.isDestabilizing hw)
    have h'' := h'.restrict
    rw [← hTs] at h''
    obtain ⟨rfl, hl⟩ := ih h.restrict h''
    refine ⟨rfl, fun l hl' ↦ ?_⟩
    rcases hl'.lt_or_eq with hl' | rfl
    · exact hl l (by omega)
    · rw [h.top, h'.top]

omit [FiniteDimensional k M] in
/-- The filtration is mapped to a filtration by a lattice automorphism of the subspaces preserving
dimensions and `w` and fixing `V`. -/
theorem map (h : IsWeightFiltration w V r T) (e : Submodule k M ≃o Submodule k M)
    (he : ∀ U, finrank k ↥(e U) = finrank k U) (hwe : ∀ U, w (e U) = w U) (hV : e V = V) :
    IsWeightFiltration w V r (fun l ↦ e (T l)) where
  zero := by simp [h.zero]
  top := by rw [h.top, hV]
  lt l hl := e.lt_iff_lt.2 (h.lt l hl)
  slope_lt l hl := by
    simpa only [weightSlope_orderIso e he hwe] using h.slope_lt l hl
  le l hl U hU := by
    have hV' : e.symm V = V := by rw [e.symm_apply_eq, hV]
    have hU' : e.symm U ≤ V := hV' ▸ e.symm.monotone hU
    have := h.le l hl _ hU'
    rw [weightSlope_orderIso e he hwe, he, hwe]
    rwa [← hwe, ← he, e.apply_symm_apply] at this

omit [FiniteDimensional k M] in
/-- **Transport of the filtration** along an isomorphism of the lattices of subspaces of two spaces
that preserves dimensions and carries `w` to `w'`. -/
theorem orderIso {M' : Type*} [AddCommGroup M'] [Module k M'] {w' : Submodule k M' → ℝ}
    (h : IsWeightFiltration w V r T) (e' : Submodule k M ≃o Submodule k M')
    (he' : ∀ U, finrank k ↥(e' U) = finrank k U) (hw' : ∀ U, w' (e' U) = w U) :
    IsWeightFiltration w' (e' V) r (fun l ↦ e' (T l)) where
  zero := by simp [h.zero]
  top := by rw [h.top]
  lt l hl := e'.lt_iff_lt.2 (h.lt l hl)
  slope_lt l hl := by
    simpa only [weightSlope, he', hw'] using h.slope_lt l hl
  le l hl U hU := by
    have hU' : e'.symm U ≤ V := by
      rw [← e'.symm_apply_apply V]
      exact e'.symm.monotone hU
    have := h.le l hl _ hU'
    rw [← e'.apply_symm_apply U]
    simpa only [weightSlope, he', hw'] using this

/-- **The filtration is invariant** (EF13 Lemma 15.4, "defined over `K`"). -/
theorem map_eq (hw : IsSupermodularWeight w) (h : IsWeightFiltration w V r T)
    (e : Submodule k M ≃o Submodule k M) (he : ∀ U, finrank k ↥(e U) = finrank k U)
    (hwe : ∀ U, w (e U) = w U) (hV : e V = V) {l : ℕ} (hl : l ≤ r) : e (T l) = T l :=
  ((h.map e he hwe hV).unique hw h).2 l hl

end IsWeightFiltration

/-- **EF13 Lemma 15.4**, existence: every subspace has a filtration with respect to a supermodular
weight with finitely many values. -/
theorem exists_isWeightFiltration (hw : IsSupermodularWeight w) (hfin : (Set.range w).Finite)
    (V : Submodule k M) : ∃ r T, IsWeightFiltration w V r T := by
  induction hn : finrank k V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
  rcases eq_or_ne V ⊥ with rfl | hV
  · exact ⟨0, fun _ ↦ ⊥, rfl, rfl, by simp, by simp, by simp⟩
  obtain ⟨D, hD⟩ := exists_isDestabilizing hw hfin hV
  obtain ⟨r, T, hT⟩ := ih _ (hn ▸ finrank_lt_finrank_of_lt hD.lt) D rfl
  have hDr : T r = D := hT.top
  -- `μ(V, D)` is below every slope of the filtration of `D`.
  have hμ : ∀ l < r, weightSlope w D V < weightSlope w (T l) (T (l + 1)) := by
    intro l hl
    obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := Nat.exists_eq_add_one.2 (by omega)
    refine lt_of_lt_of_le ?_ (hT.weightSlope_anti (Nat.le_of_lt_succ hl) (by omega))
    rw [hDr]
    exact hD.weightSlope_lt (hDr ▸ hT.lt q (by omega))
  have hD' := weightSlope_mul (w := w) hD.lt
  have hDle : ∀ U ≤ V, w U ≤ w D + weightSlope w D V * ((finrank k U : ℝ) - finrank k D) := by
    intro U hU
    rcases hU.lt_or_eq with hU | rfl
    · have := (le_weightSlope_iff hU).1 (hD.le U hU)
      linarith
    · linarith
  obtain ⟨T', hT', hT'r⟩ : ∃ T' : ℕ → Submodule k M, (∀ l ≤ r, T' l = T l) ∧ T' (r + 1) = V :=
    ⟨fun l ↦ if l ≤ r then T l else V, fun l hl ↦ by simp [hl], by simp⟩
  refine ⟨r + 1, T', ?_, hT'r, ?_, ?_, ?_⟩
  · rw [hT' 0 (Nat.zero_le r), hT.zero]
  · intro l hl
    rcases (Nat.lt_succ_iff.1 hl).lt_or_eq with hl | rfl
    · rw [hT' l hl.le, hT' (l + 1) hl]
      exact hT.lt l hl
    · rw [hT' l le_rfl, hT'r, hDr]
      exact hD.lt
  · intro l hl
    rw [hT' l (by omega), hT' (l + 1) (by omega)]
    rcases (show l + 2 ≤ r ∨ l + 1 = r by omega) with hl | hl
    · rw [hT' (l + 2) hl]
      exact hT.slope_lt l hl
    · rw [show l + 2 = r + 1 by omega, hT'r, hl, hDr]
      exact hD.weightSlope_lt (hDr ▸ hl ▸ hT.lt l (by omega))
  · intro l hl U hU
    rcases (Nat.lt_succ_iff.1 hl).lt_or_eq with hl | rfl
    · rw [hT' l hl.le, hT' (l + 1) hl]
      set A := T l
      set σ := weightSlope w (T l) (T (l + 1))
      have hσ := hμ l hl
      have hfD := hT.le l hl D le_rfl
      -- The line through `P(T_l)`, `P(T_{l+1})` passes above `P(V)`.
      have hfV : w V ≤ w A + σ * ((finrank k V : ℝ) - finrank k A) := by
        have hDV : (finrank k D : ℝ) ≤ finrank k V := Nat.cast_le.2 (finrank_mono hD.lt.le)
        nlinarith [mul_nonneg (sub_nonneg.2 hσ.le) (sub_nonneg.2 hDV)]
      rcases hU.lt_or_eq with hU | rfl
      · have hUD : U ⊓ D < V := lt_of_le_of_lt inf_le_right hD.lt
        have hs := weightSlope_inf_le hw hD.lt hD.le hU
        have hfa := hT.le l hl (U ⊓ D) inf_le_right
        have h1 := weightSlope_mul (w := w) hUD
        have h2 := weightSlope_mul (w := w) hU
        have hax : (finrank k ↥(U ⊓ D) : ℝ) ≤ finrank k U :=
          Nat.cast_le.2 (finrank_mono inf_le_left)
        have hxn : (finrank k U : ℝ) ≤ finrank k V := Nat.cast_le.2 (finrank_mono hU.le)
        have han := finrank_sub_finrank_pos hUD
        set a : ℝ := (finrank k ↥(U ⊓ D) : ℝ)
        set x : ℝ := (finrank k U : ℝ)
        set n : ℝ := (finrank k V : ℝ)
        set s := weightSlope w (U ⊓ D) V
        -- `g y = w V - s (n - y) - (w A + σ (y - dim A))` is affine, `≤ 0` at `a` and `n`.
        have key : (n - a) * (w V - s * (n - x) - (w A + σ * (x - finrank k A))) ≤ 0 := by
          nlinarith [mul_nonneg (sub_nonneg.2 hxn) (sub_nonneg.2 hfa),
            mul_nonneg (sub_nonneg.2 hax) (sub_nonneg.2 hfV)]
        have key' : w V - s * (n - x) - (w A + σ * (x - finrank k A)) ≤ 0 :=
          nonpos_of_mul_nonpos_right key han
        nlinarith [mul_nonneg (sub_nonneg.2 hs) (sub_nonneg.2 hxn)]
      · exact hfV
    · rw [hT' l le_rfl, hT'r, hDr]
      exact hDle U hU

end Submodule

end
end IntervalSource22

-- Upstream file QuantitativeSubspace/FormSubspaceWeight.lean
section IntervalSource23
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.




/-!
# The weight of a subspace

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, (2.19)–(2.21), Lemma 7.3 (ii), (iii) and §15.

For linear forms `ℓ_1, …, ℓ_n` on a vector space `V` with `⋂ ker ℓ_i = 0` and reals `c_i`, the
weight of a subspace `U` is the least `Σ_{i ∈ I} c_i` over the sets `I` of `dim U` indices with
`(ℓ_i|_U)_{i ∈ I}` linearly independent (EF13 (2.19)). For a system of forms `L` and exponents
`c` over a number field `K`, the weight `w_{L,c}(U)` of a subspace `U ⊆ Ωⁿ` is the sum of these
over all places of `K` (EF13 (2.20)).

Ordering the indices so that `c` increases, with `U_j = ker ℓ_1 ∩ ⋯ ∩ ker ℓ_j`, the greedy choice
of `I` is optimal and

```text
w(U) = Σ_j c_j (dim (U ∩ U_{j-1}) - dim (U ∩ U_j))
     = c_1 dim U + Σ_j (c_{j+1} - c_j) dim (U ∩ U_j)          (EF13 (15.3), (15.4)).
```

The second form is a combination with nonnegative coefficients of `dim U`, which is modular, and
of the `dim (U ∩ U_j)`, which are supermodular; so `w` is supermodular (EF13 Lemma 15.1), and the
destabilizing subspace and the filtration of `STForMathlib/LinearAlgebra/WeightFiltration.lean`
exist for it. Both are invariant under Galois conjugation, which preserves dimensions and the
kernels of the forms, hence they are defined over `K` (ES02 Lemma 4.2).

## Main definitions

* `Submodule.formWeight ℓ c U`: the local weight (2.19), with `Submodule.IsFormBasis`.
* `Submodule.formChain ℓ e j`: the spaces `U_j` for an ordering `e` of the indices.
* `NumberField.galoisIso σ`: Galois conjugation of the subspaces of `Ωⁿ`.
* `NumberField.FormSystem.matrixForms A`: the rows of a matrix over `K` as forms on `Ωⁿ`.
* `NumberField.FormSystem.subspaceWeight L c U`: EF13's `w_{L,c}(U)` (2.20).

## Main results

* `Submodule.isLeast_formWeight`, `Submodule.formWeight_eq_sum`,
  `Submodule.formWeight_eq_sum_range`: EF13 (15.3), (15.4).
* `Submodule.isSupermodularWeight_formWeight`,
  `NumberField.FormSystem.isSupermodularWeight_subspaceWeight`: EF13 Lemma 15.1.
* `NumberField.FormSystem.finite_range_subspaceWeight`: `w` takes finitely many values.
* `Submodule.formWeight_orderIso`: transport of the weight along lattice isomorphisms.
* `NumberField.FormSystem.subspaceWeight_galoisIso`: Galois invariance.
* `NumberField.FormSystem.isDefinedOver_of_isDestabilizing`,
  `NumberField.FormSystem.isDefinedOver_of_isWeightFiltration`,
  `NumberField.FormSystem.exists_isDestabilizing_top`,
  `NumberField.FormSystem.exists_isWeightFiltration_top`: EF13 Lemmas 15.2 (i) and 15.4 for
  `w_{L,c}`, with the subspaces defined over `K`; the first is `T(L, c)` of (2.21).
* `NumberField.FormSystem.subspaceWeight_comp`,
  `NumberField.FormSystem.isDestabilizing_comap_comp`: EF13 Lemma 7.3 (ii), (iii).

## Implementation notes

The weight is defined by EF13's minimum (2.19) and identified with (15.4) through the greedy
basis for any increasing ordering (`Submodule.greedy`, by ranks of initial spans of the
restricted forms), with a summation by parts (`Submodule.sum_le_sum_of_card_filter_le`) for the
optimality. The weight of a place where all `c_iv = 0` is `0`, so the sum over the finite places
is a finite sum.

This is milestone Q3.2 of `QuantitativeSubspace/README.md`.
-/



open Module Finset

namespace Submodule

/-! ### The greedy basis of a sequence of forms -/

section Greedy

variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  (f : ℕ → Module.Dual k W)

/-- The span of the first `j` forms. -/
noncomputable def spanFirst (j : ℕ) : Submodule k (Module.Dual k W) := span k (f '' Set.Iio j)

omit [FiniteDimensional k W] in
theorem spanFirst_succ (j : ℕ) : spanFirst f (j + 1) = k ∙ f j ⊔ spanFirst f j := by
  rw [spanFirst, spanFirst, ← span_insert, ← Set.image_insert_eq, Set.insert_Iio]
  congr 2
  ext i
  simp

open scoped Classical in
/-- **The greedy basis** among the first `j` forms: the indices `i < j` with `f i` not in the span
of the earlier forms. -/
noncomputable def greedy (j : ℕ) : Finset ℕ := (range j).filter fun i ↦ f i ∉ spanFirst f i

omit [FiniteDimensional k W] in
open scoped Classical in
theorem greedy_succ (j : ℕ) :
    greedy f (j + 1) = if f j ∈ spanFirst f j then greedy f j else insert j (greedy f j) := by
  rw [greedy, greedy, range_add_one, filter_insert]
  split_ifs <;> rfl

omit [FiniteDimensional k W] in
theorem notMem_greedy_self (j : ℕ) : j ∉ greedy f j := by
  simp [greedy]

omit [FiniteDimensional k W] in
theorem greedy_subset_range (j : ℕ) : greedy f j ⊆ range j := by
  classical
  intro i hi
  rw [greedy, mem_filter] at hi
  exact hi.1

theorem card_greedy (j : ℕ) : #(greedy f j) = finrank k (spanFirst f j) := by
  classical
  induction j with
  | zero =>
    have : Set.Iio (0 : ℕ) = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ Nat.not_lt_zero x hx
    have h0 : greedy f 0 = ∅ := by
      ext i
      simp [greedy]
    rw [h0, card_empty, spanFirst, this, Set.image_empty, span_empty, finrank_bot]
  | succ j ih =>
    rw [greedy_succ, spanFirst_succ]
    split_ifs with h
    · rw [ih, sup_eq_right.2 ((span_singleton_le_iff_mem _ _).2 h)]
    · have h0 : f j ≠ 0 := fun h0 ↦ h (h0 ▸ zero_mem _)
      have hd : Disjoint (spanFirst f j) (k ∙ f j) := (disjoint_span_singleton' h0).2 h
      have := finrank_sup_add_finrank_inf_eq (k ∙ f j) (spanFirst f j)
      rw [inf_comm, hd.eq_bot, finrank_bot, finrank_span_singleton h0] at this
      rw [card_insert_of_notMem (notMem_greedy_self f j), ih]
      omega

omit [FiniteDimensional k W] in
theorem linearIndepOn_greedy (j : ℕ) : LinearIndepOn k f (greedy f j : Set ℕ) := by
  classical
  induction j with
  | zero => simp [greedy]
  | succ j ih =>
    rw [greedy_succ]
    split_ifs with h
    · exact ih
    · rw [coe_insert, linearIndepOn_insert (by exact_mod_cast notMem_greedy_self f j)]
      refine ⟨ih, fun hs ↦ h (span_mono ?_ hs)⟩
      refine Set.image_mono fun i hi ↦ ?_
      exact Set.mem_Iio.2 (mem_range.1 (greedy_subset_range f j hi))

omit [FiniteDimensional k W] in
theorem filter_greedy {j n : ℕ} (h : j ≤ n) : (greedy f n).filter (· < j) = greedy f j := by
  ext i
  simp only [greedy, mem_filter, mem_range]
  constructor
  · rintro ⟨⟨-, hi⟩, hij⟩
    exact ⟨hij, hi⟩
  · rintro ⟨hij, hi⟩
    exact ⟨⟨by omega, hi⟩, hij⟩

/-- Independent forms among the first `j` number at most the rank of these forms. -/
theorem card_filter_le_finrank {I : Finset ℕ} (hI : LinearIndepOn k f (I : Set ℕ)) (j : ℕ) :
    #(I.filter (· < j)) ≤ finrank k (spanFirst f j) := by
  set S := I.filter (· < j)
  have hS : LinearIndependent k (fun i : S ↦ f i) := hI.mono fun x hx ↦ (mem_filter.1 hx).1
  have h1 := linearIndependent_iff_card_eq_finrank_span.1 hS
  rw [Fintype.card_coe] at h1
  rw [h1, Set.finrank]
  refine finrank_mono (span_mono ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨i, Set.mem_Iio.2 (mem_filter.1 i.2).2, rfl⟩

/-- `dim (⋂_{i < j} ker f_i) + dim span (f_i)_{i < j} = dim W`. -/
theorem finrank_iInf_ker_add (j : ℕ) :
    finrank k ↥(⨅ (i : ℕ) (_ : i < j), LinearMap.ker (f i)) + finrank k (spanFirst f j) =
      finrank k W := by
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (spanFirst f j)
  have he : (spanFirst f j).dualCoannihilator = ⨅ (i : ℕ) (_ : i < j), LinearMap.ker (f i) := by
    refine SetLike.coe_injective ?_
    rw [spanFirst, coe_dualCoannihilator_span]
    ext x
    simp
  rw [he] at h
  omega

end Greedy

/-! ### Sums by parts -/

/-- Summation by parts. -/
theorem sum_range_mul_sub_eq (c a : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range (m + 1), c j * (a (j + 1) - a j) =
      c m * a (m + 1) - c 0 * a 0 - ∑ j ∈ range m, (c (j + 1) - c j) * a (j + 1) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    ring

/-- `∑_{i ∈ A} c_i` through the counts `#{i ∈ A : i < j}`. -/
theorem sum_eq_sum_range_mul_card {A : Finset ℕ} {n : ℕ} (hA : A ⊆ range n) (c : ℕ → ℝ) :
    ∑ i ∈ A, c i =
      ∑ j ∈ range n, c j * ((#(A.filter (· < j + 1)) : ℝ) - #(A.filter (· < j))) := by
  classical
  have h : ∀ j, (#(A.filter (· < j + 1)) : ℝ) - #(A.filter (· < j)) = if j ∈ A then 1 else 0 := by
    intro j
    have : A.filter (· < j + 1) = (A.filter (· < j)) ∪ A.filter (· = j) := by
      ext i
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hi, hij⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | h
        · exact Or.inl ⟨hi, h⟩
        · exact Or.inr ⟨hi, h⟩
      · rintro (⟨hi, h⟩ | ⟨hi, h⟩) <;> exact ⟨hi, by omega⟩
    rw [this, card_union_of_disjoint (disjoint_filter.2 fun _ _ h h' ↦ by omega),
      filter_eq' A j]
    split_ifs <;> simp
  simp only [h, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  exact ⟨fun hi ↦ ⟨mem_range.1 (hA hi), hi⟩, fun hi ↦ hi.2⟩

/-- If `I` and `J` have the same size, inside `[0, n)`, and every initial segment `[0, j)` meets
`I` in at most as many points as `J`, then `∑_J c ≤ ∑_I c` for `c` increasing on `[0, n)`. -/
theorem sum_le_sum_of_card_filter_le {I J : Finset ℕ} {n : ℕ} (hI : I ⊆ range n)
    (hJ : J ⊆ range n) (hcard : #I = #J) (hle : ∀ j, #(I.filter (· < j)) ≤ #(J.filter (· < j)))
    {c : ℕ → ℝ} (hc : ∀ j, j + 1 < n → c j ≤ c (j + 1)) :
    ∑ i ∈ J, c i ≤ ∑ i ∈ I, c i := by
  rw [sum_eq_sum_range_mul_card hI, sum_eq_sum_range_mul_card hJ]
  rcases n with _ | m
  · simp
  have hfull : ∀ A : Finset ℕ, A ⊆ range (m + 1) → A.filter (· < m + 1) = A := fun A hA ↦
    filter_true_of_mem fun i hi ↦ mem_range.1 (hA hi)
  have hI' := sum_range_mul_sub_eq c (fun j ↦ (#(I.filter (· < j)) : ℝ)) m
  have hJ' := sum_range_mul_sub_eq c (fun j ↦ (#(J.filter (· < j)) : ℝ)) m
  rw [hI', hJ']
  have h0 : ∀ A : Finset ℕ, A.filter (· < 0) = ∅ := fun A ↦ filter_false_of_mem fun i _ ↦
    Nat.not_lt_zero i
  simp only [hfull I hI, hfull J hJ, hcard, h0, card_empty, Nat.cast_zero, mul_zero, sub_zero]
  rw [sub_le_sub_iff_left]
  refine sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hle _)) ?_
  exact sub_nonneg.2 (hc j (by simpa using hj))

/-! ### The weight of a subspace with respect to a family of forms -/

section FormWeight

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [Finite ι] (ℓ : ι → Module.Dual k V) (c : ι → ℝ)

/-- `I` indexes a basis of the dual of `U` among the restrictions `ℓ_i|_U`: `#I = dim U` and the
`ℓ_i|_U`, `i ∈ I`, are linearly independent. -/
def IsFormBasis (U : Submodule k V) (I : Finset ι) : Prop :=
  #I = finrank k U ∧ LinearIndepOn k (fun i ↦ (ℓ i).domRestrict U) (I : Set ι)

/-- **The local weight** of EF13 (2.19): the least `Σ_{i ∈ I} c_i` over the `I` with
`(ℓ_i|_U)_{i ∈ I}` a basis of the dual of `U`. -/
noncomputable def formWeight (U : Submodule k V) : ℝ :=
  sInf ((fun I : Finset ι ↦ ∑ i ∈ I, c i) '' {I | IsFormBasis ℓ U I})

/-- The common kernel `U_j` of the first `j` forms in the order `e` (EF13 §15). -/
noncomputable def formChain {n : ℕ} (e : Fin n ≃ ι) (j : ℕ) : Submodule k V :=
  ⨅ (i : Fin n) (_ : (i : ℕ) < j), LinearMap.ker (ℓ (e i))

omit [FiniteDimensional k V] [Finite ι] in
/-- The indices can be ordered so that `c` increases (EF13 (15.1)). -/
theorem exists_monotone_equiv [Fintype ι] : ∃ e : Fin (Fintype.card ι) ≃ ι, Monotone (c ∘ e) :=
  ⟨(Tuple.sort (c ∘ (Fintype.equivFin ι).symm)).trans (Fintype.equivFin ι).symm,
    Tuple.monotone_sort (c ∘ (Fintype.equivFin ι).symm)⟩

omit [FiniteDimensional k V] [Finite ι] in
theorem formChain_zero {n : ℕ} (e : Fin n ≃ ι) : formChain ℓ e 0 = ⊤ := by
  simp [formChain]

omit [FiniteDimensional k V] [Finite ι] in
theorem formChain_eq_bot (hℓ : ⨅ i, LinearMap.ker (ℓ i) = ⊥) {n : ℕ} (e : Fin n ≃ ι) {j : ℕ}
    (hj : n ≤ j) : formChain ℓ e j = ⊥ := by
  rw [← hℓ, ← e.iInf_comp, formChain]
  congr 1
  ext i
  simp [show (i : ℕ) < j by omega]

/-- **EF13 (15.3), (15.4)**, as the least element: if `e` orders the indices so that `c`
increases, then `Σ_j c_{e j} (dim (U ∩ U_j) - dim (U ∩ U_{j+1}))` is the least sum over a basis,
attained by the greedy basis. -/
theorem isLeast_formWeight (hℓ : ⨅ i, LinearMap.ker (ℓ i) = ⊥) {n : ℕ} (e : Fin n ≃ ι)
    (he : Monotone (c ∘ e)) (U : Submodule k V) :
    IsLeast ((fun I : Finset ι ↦ ∑ i ∈ I, c i) '' {I | IsFormBasis ℓ U I})
      (∑ j : Fin n, c (e j) *
        ((finrank k ↥(U ⊓ formChain ℓ e j) : ℝ) - finrank k ↥(U ⊓ formChain ℓ e (j + 1)))) := by
  classical
  have := Fintype.ofFinite ι
  set F : ℕ → Module.Dual k U :=
    fun j ↦ if h : j < n then (ℓ (e ⟨j, h⟩)).domRestrict U else 0 with hF
  set C : ℕ → ℝ := fun j ↦ if h : j < n then c (e ⟨j, h⟩) else 0 with hC
  have hCm : ∀ j, j + 1 < n → C j ≤ C (j + 1) := fun j hj ↦ by
    simp only [hC, hj, show j < n by omega, dite_true]
    exact he (Fin.mk_le_mk.2 (Nat.le_succ j))
  -- The chain inside `U` and its dimensions.
  have hchain : ∀ j ≤ n,
      finrank k ↥(U ⊓ formChain ℓ e j) + finrank k (spanFirst F j) = finrank k U := by
    intro j hj
    rw [← finrank_iInf_ker_add F j]
    congr 1
    have h1 : (⨅ (i : ℕ) (_ : i < j), LinearMap.ker (F i)) =
        comap U.subtype (U ⊓ formChain ℓ e j) := by
      ext x
      simp only [mem_iInf, LinearMap.mem_ker, mem_comap, subtype_apply, mem_inf,
        SetLike.coe_mem, true_and, formChain]
      constructor
      · intro h i hi
        simpa [hF, show (i : ℕ) < n from i.2] using h i hi
      · intro h i hi
        simpa [hF, show i < n by omega] using h ⟨i, by omega⟩ hi
    rw [h1]
    exact (comapSubtypeEquivOfLe inf_le_left).finrank_eq.symm
  have hspan : finrank k (spanFirst F n) = finrank k U := by
    have := hchain n le_rfl
    rw [formChain_eq_bot ℓ hℓ e le_rfl, inf_bot_eq, finrank_bot, zero_add] at this
    exact this
  -- Finite sets of indices, transported to `ℕ`.
  set φ : ι ↪ ℕ := e.symm.toEmbedding.trans Fin.valEmbedding with hφ
  have hφn : ∀ i, φ i < n := fun i ↦ (e.symm i).2
  have hFφ : F ∘ φ = fun i ↦ (ℓ i).domRestrict U := by
    funext i
    simp [hF, hφ, (e.symm i).2]
  have hCφ : ∀ i, C (φ i) = c i := fun i ↦ by simp [hC, hφ, (e.symm i).2]
  have hbasis : ∀ I : Finset ι,
      IsFormBasis ℓ U I ↔ #(I.map φ) = finrank k U ∧ LinearIndepOn k F ↑(I.map φ) := by
    intro I
    rw [IsFormBasis, card_map, coe_map, ← hFφ]
    refine and_congr Iff.rfl ⟨LinearIndepOn.image_of_comp _ _, fun h ↦ ?_⟩
    exact h.comp_of_image φ.injective.injOn
  have hsum : ∀ I : Finset ι, ∑ i ∈ I, c i = ∑ j ∈ I.map φ, C j := fun I ↦ by
    simp [sum_map, hCφ]
  -- The greedy basis and its sum.
  set G : Finset ι := univ.filter fun i ↦ φ i ∈ greedy F n
  have hG : G.map φ = greedy F n := by
    ext j
    simp only [Finset.mem_map, mem_filter, mem_univ, true_and, G]
    refine ⟨fun ⟨i, hi, hij⟩ ↦ hij ▸ hi, fun hj ↦ ?_⟩
    have hjn := mem_range.1 (greedy_subset_range F n hj)
    exact ⟨e ⟨j, hjn⟩, by simpa [hφ] using hj, by simp [hφ]⟩
  have hval : ∑ j ∈ greedy F n, C j = ∑ j : Fin n, c (e j) *
      ((finrank k ↥(U ⊓ formChain ℓ e j) : ℝ) - finrank k ↥(U ⊓ formChain ℓ e (j + 1))) := by
    rw [sum_eq_sum_range_mul_card (greedy_subset_range F n),
      ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ ↦ ?_
    have hj := j.2
    rw [filter_greedy F (show (j : ℕ) + 1 ≤ n by omega), filter_greedy F hj.le, card_greedy,
      card_greedy]
    have h1 := hchain j hj.le
    have h2 := hchain (j + 1) (by omega)
    simp only [hC, hj, dite_true, Fin.eta]
    congr 1
    have h1' : ((finrank k ↥(U ⊓ formChain ℓ e j) : ℕ) : ℝ) + finrank k (spanFirst F j) =
        finrank k U := by exact_mod_cast h1
    have h2' : ((finrank k ↥(U ⊓ formChain ℓ e (j + 1)) : ℕ) : ℝ) +
        finrank k (spanFirst F (j + 1)) = finrank k U := by exact_mod_cast h2
    linarith
  -- Every basis has at least this sum.
  have hlow : ∀ I, IsFormBasis ℓ U I → ∑ i ∈ greedy F n, C i ≤ ∑ i ∈ I, c i := by
    intro I hI
    obtain ⟨hcard, hli⟩ := (hbasis I).1 hI
    rw [hsum]
    have hsub : I.map φ ⊆ range n := fun j hj ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
      exact mem_range.2 (hφn i)
    have hcard' : #(I.map φ) = #(greedy F n) := by rw [hcard, card_greedy, hspan]
    refine sum_le_sum_of_card_filter_le hsub (greedy_subset_range F n) hcard' (fun j ↦ ?_) hCm
    rcases le_or_gt j n with hj | hj
    · rw [filter_greedy F hj, card_greedy]
      exact card_filter_le_finrank F hli j
    · rw [filter_true_of_mem fun i hi ↦ (mem_range.1 (greedy_subset_range F n hi)).trans hj]
      exact (card_filter_le _ _).trans hcard'.le
  have hmem : ∑ i ∈ greedy F n, C i ∈
      (fun I : Finset ι ↦ ∑ i ∈ I, c i) '' {I | IsFormBasis ℓ U I} := by
    refine ⟨G, (hbasis G).2 ⟨by rw [hG, card_greedy, hspan], ?_⟩, ?_⟩
    · rw [hG]
      exact linearIndepOn_greedy F n
    change ∑ i ∈ G, c i = _
    rw [hsum, hG]
  rw [← hval]
  exact ⟨hmem, by rintro _ ⟨I, hI, rfl⟩; exact hlow I hI⟩

/-- **EF13 (15.3), (15.4)**: if `e` orders the indices so that `c` increases, then the weight is
`Σ_j c_{e j} (dim (U ∩ U_j) - dim (U ∩ U_{j+1}))`. -/
theorem formWeight_eq_sum (hℓ : ⨅ i, LinearMap.ker (ℓ i) = ⊥) {n : ℕ} (e : Fin n ≃ ι)
    (he : Monotone (c ∘ e)) (U : Submodule k V) :
    formWeight ℓ c U = ∑ j : Fin n, c (e j) *
      ((finrank k ↥(U ⊓ formChain ℓ e j) : ℝ) - finrank k ↥(U ⊓ formChain ℓ e (j + 1))) :=
  (isLeast_formWeight ℓ c hℓ e he U).csInf_eq

/-- The minimum in the definition of the weight is attained. -/
theorem formWeight_mem (hℓ : ⨅ i, LinearMap.ker (ℓ i) = ⊥) (U : Submodule k V) :
    formWeight ℓ c U ∈ (fun I : Finset ι ↦ ∑ i ∈ I, c i) '' {I | IsFormBasis ℓ U I} := by
  have := Fintype.ofFinite ι
  obtain ⟨e, he⟩ := exists_monotone_equiv c
  rw [formWeight_eq_sum ℓ c hℓ e he]
  exact (isLeast_formWeight ℓ c hℓ e he U).1

/-- With all `c_i = 0` the weight is `0`. -/
theorem formWeight_zero (hℓ : ⨅ i, LinearMap.ker (ℓ i) = ⊥) (U : Submodule k V) :
    formWeight ℓ 0 U = 0 := by
  obtain ⟨I, -, hI⟩ := formWeight_mem ℓ 0 hℓ U
  rw [← hI]
  simp

/-- The weight after summation by parts:
`c_{e 0} dim U + Σ_{j < m} (c_{e (j+1)} - c_{e j}) dim (U ∩ U_{j+1})`, for `n = m + 1` forms. -/
theorem formWeight_eq_sum_range (hℓ : ⨅ i, LinearMap.ker (ℓ i) = ⊥) {m : ℕ}
    (e : Fin (m + 1) ≃ ι) (he : Monotone (c ∘ e)) {C : ℕ → ℝ}
    (hC : ∀ j (h : j < m + 1), C j = c (e ⟨j, h⟩)) (U : Submodule k V) :
    formWeight ℓ c U = C 0 * finrank k U +
      ∑ j ∈ range m, (C (j + 1) - C j) * finrank k ↥(U ⊓ formChain ℓ e (j + 1)) := by
  rw [formWeight_eq_sum ℓ c hℓ e he]
  set g : ℕ → ℝ := fun j ↦ finrank k ↥(U ⊓ formChain ℓ e j)
  have h1 : ∑ j : Fin (m + 1), c (e j) *
      ((finrank k ↥(U ⊓ formChain ℓ e j) : ℝ) - finrank k ↥(U ⊓ formChain ℓ e (j + 1))) =
      ∑ j ∈ range (m + 1), C j * ((fun j ↦ -g j) (j + 1) - (fun j ↦ -g j) j) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [hC j j.2]
    simp only [g, Fin.eta]
    ring
  rw [h1, sum_range_mul_sub_eq C (fun j ↦ -g j) m]
  have hg0 : g 0 = finrank k U := by simp only [g]; rw [formChain_zero, inf_top_eq]
  have hgm : g (m + 1) = 0 := by simp [g, formChain_eq_bot ℓ hℓ e le_rfl]
  simp only [hg0, hgm, g]
  simp only [mul_neg, sum_neg_distrib, neg_zero, mul_zero]
  ring

omit [FiniteDimensional k V] [Finite ι] in
/-- `U ↦ dim (U ∩ X)` is supermodular. -/
theorem finrank_inf_add_finrank_inf_le [FiniteDimensional k V] (X U₁ U₂ : Submodule k V) :
    finrank k ↥(U₁ ⊓ X) + finrank k ↥(U₂ ⊓ X) ≤
      finrank k ↥(U₁ ⊓ U₂ ⊓ X) + finrank k ↥((U₁ ⊔ U₂) ⊓ X) := by
  have h := finrank_sup_add_finrank_inf_eq (U₁ ⊓ X) (U₂ ⊓ X)
  have h1 : U₁ ⊓ X ⊓ (U₂ ⊓ X) = U₁ ⊓ U₂ ⊓ X := by
    rw [inf_inf_inf_comm, inf_idem]
  have h2 : U₁ ⊓ X ⊔ U₂ ⊓ X ≤ (U₁ ⊔ U₂) ⊓ X :=
    sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)
  rw [h1] at h
  have := finrank_mono h2
  omega

/-- **EF13 Lemma 15.1**, local form: the weight is supermodular. -/
theorem isSupermodularWeight_formWeight (hℓ : ⨅ i, LinearMap.ker (ℓ i) = ⊥) :
    IsSupermodularWeight (formWeight ℓ c) := by
  intro U₁ U₂
  have := Fintype.ofFinite ι
  obtain ⟨e, he⟩ := exists_monotone_equiv c
  generalize Fintype.card ι = n at e
  rcases n with _ | m
  · simp [formWeight_eq_sum ℓ c hℓ e he]
  set C : ℕ → ℝ := fun j ↦ if h : j < m + 1 then c (e ⟨j, h⟩) else 0
  have hC : ∀ j (h : j < m + 1), C j = c (e ⟨j, h⟩) := fun j h ↦ by simp [C, Nat.le_of_lt_succ h]
  simp only [formWeight_eq_sum_range ℓ c hℓ e he hC]
  have h0 : (finrank k U₁ : ℝ) + finrank k U₂ = finrank k ↥(U₁ ⊓ U₂) + finrank k ↥(U₁ ⊔ U₂) := by
    have := finrank_sup_add_finrank_inf_eq U₁ U₂
    exact_mod_cast (by omega : finrank k U₁ + finrank k U₂ =
      finrank k ↥(U₁ ⊓ U₂) + finrank k ↥(U₁ ⊔ U₂))
  have hj : ∀ j ∈ range m,
      (C (j + 1) - C j) * finrank k ↥(U₁ ⊓ formChain ℓ e (j + 1)) +
        (C (j + 1) - C j) * finrank k ↥(U₂ ⊓ formChain ℓ e (j + 1)) ≤
      (C (j + 1) - C j) * finrank k ↥(U₁ ⊓ U₂ ⊓ formChain ℓ e (j + 1)) +
        (C (j + 1) - C j) * finrank k ↥((U₁ ⊔ U₂) ⊓ formChain ℓ e (j + 1)) := by
    intro j hj
    have hd : 0 ≤ C (j + 1) - C j := by
      have hj := mem_range.1 hj
      rw [hC j (by omega), hC (j + 1) (by omega), sub_nonneg]
      exact he (Fin.mk_le_mk.2 (Nat.le_succ j))
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hd
    exact_mod_cast finrank_inf_add_finrank_inf_le _ U₁ U₂
  have := sum_le_sum hj
  rw [sum_add_distrib, sum_add_distrib] at this
  have h0' := congrArg (C 0 * ·) h0
  simp only [mul_add] at h0'
  linarith

/-- The weight takes finitely many values. -/
theorem finite_range_formWeight (hℓ : ⨅ i, LinearMap.ker (ℓ i) = ⊥) :
    (Set.range (formWeight ℓ c)).Finite := by
  refine (Set.finite_range fun I : Finset ι ↦ ∑ i ∈ I, c i).subset ?_
  rintro _ ⟨U, rfl⟩
  obtain ⟨I, -, hI⟩ := formWeight_mem ℓ c hℓ U
  exact ⟨I, hI⟩

/-- **Transport of the weight** (EF13 Lemma 7.3 (ii), and Galois invariance): an isomorphism of
the lattices of subspaces that preserves dimensions and maps each `ker ℓ_i` to `ker ℓ'_i`
preserves the weight. -/
theorem formWeight_orderIso {V' : Type*} [AddCommGroup V'] [Module k V'] [FiniteDimensional k V']
    (ℓ' : ι → Module.Dual k V') (hℓ : ⨅ i, LinearMap.ker (ℓ i) = ⊥)
    (hℓ' : ⨅ i, LinearMap.ker (ℓ' i) = ⊥) (E : Submodule k V ≃o Submodule k V')
    (hE : ∀ W, finrank k ↥(E W) = finrank k W)
    (hker : ∀ i, E (LinearMap.ker (ℓ i)) = LinearMap.ker (ℓ' i)) (U : Submodule k V) :
    formWeight ℓ' c (E U) = formWeight ℓ c U := by
  have := Fintype.ofFinite ι
  obtain ⟨e, he⟩ := exists_monotone_equiv c
  rw [formWeight_eq_sum ℓ c hℓ e he, formWeight_eq_sum ℓ' c hℓ' e he]
  have hch : ∀ j, E (formChain ℓ e j) = formChain ℓ' e j := fun j ↦ by
    simp only [formChain, OrderIso.map_iInf, hker]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← hch, ← hch, ← E.map_inf, ← E.map_inf, hE, hE]

end FormWeight

end Submodule

namespace NumberField

open Submodule

/-! ### Galois conjugation of subspaces -/

section Galois

variable {Ω ι : Type*} [Field Ω]

/-- Coordinatewise application of a ring endomorphism of `Ω`, a semilinear map of `Ωⁿ`. -/
def galoisLin (τ : Ω →+* Ω) : (ι → Ω) →ₛₗ[τ] (ι → Ω) where
  toFun x := τ ∘ x
  map_add' _ _ := funext fun _ ↦ map_add τ _ _
  map_smul' _ _ := funext fun _ ↦ map_mul τ _ _

/-- **Galois conjugation of subspaces**: `σ(U) = {σ ∘ x : x ∈ U}`, an automorphism of the lattice
of subspaces of `Ωⁿ`. -/
def galoisIso (σ : Ω ≃+* Ω) : Submodule Ω (ι → Ω) ≃o Submodule Ω (ι → Ω) where
  toFun U := U.comap (galoisLin (σ.symm : Ω →+* Ω))
  invFun U := U.comap (galoisLin (σ : Ω →+* Ω))
  left_inv U := by
    ext x
    simp [galoisLin, Function.comp_def]
  right_inv U := by
    ext x
    simp [galoisLin, Function.comp_def]
  map_rel_iff' {U U'} := by
    refine ⟨fun h x hx ↦ ?_, fun h ↦ comap_mono h⟩
    have := h (show (σ : Ω → Ω) ∘ x ∈ U.comap (galoisLin (σ.symm : Ω →+* Ω)) by
      simpa [galoisLin, Function.comp_def] using hx)
    simpa [galoisLin, Function.comp_def] using this

theorem mem_galoisIso {σ : Ω ≃+* Ω} {U : Submodule Ω (ι → Ω)} {x : ι → Ω} :
    x ∈ galoisIso σ U ↔ (σ.symm : Ω → Ω) ∘ x ∈ U :=
  Iff.rfl

theorem comp_mem_galoisIso {σ : Ω ≃+* Ω} {U : Submodule Ω (ι → Ω)} {x : ι → Ω} :
    (σ : Ω → Ω) ∘ x ∈ galoisIso σ U ↔ x ∈ U := by
  simp [mem_galoisIso, Function.comp_def]

/-- Galois conjugation preserves dimensions. -/
theorem finrank_galoisIso (σ : Ω ≃+* Ω) (U : Submodule Ω (ι → Ω)) :
    finrank Ω ↥(galoisIso σ U) = finrank Ω U := by
  let j : U ≃+ galoisIso σ U :=
    { toFun x := ⟨(σ : Ω → Ω) ∘ x, comp_mem_galoisIso.2 x.2⟩
      invFun y := ⟨(σ.symm : Ω → Ω) ∘ y, y.2⟩
      left_inv _ := by ext; simp
      right_inv _ := by ext; simp
      map_add' _ _ := by ext; simp }
  have := rank_eq_of_equiv_equiv σ j σ.bijective fun a x ↦ by ext; simp [j]
  simp only [finrank, this]

end Galois

/-! ### The weight of a subspace -/

namespace FormSystem

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]
  (L : FormSystem K ι) (c : FormExponent K ι)
variable {Ω : Type*} [Field Ω] [Algebra K Ω]

/-- The rows of a matrix over `K` as linear forms on `Ωⁿ`. -/
noncomputable def matrixForms (A : Matrix ι ι K) (i : ι) : Module.Dual Ω (ι → Ω) :=
  (LinearMap.proj i).comp (A.map (algebraMap K Ω)).mulVecLin

omit [NumberField K] [DecidableEq ι] in
theorem matrixForms_apply (A : Matrix ι ι K) (i : ι) (x : ι → Ω) :
    matrixForms A i x = (A.map (algebraMap K Ω)).mulVec x i :=
  rfl

omit [NumberField K] in
theorem iInf_ker_matrixForms {A : Matrix ι ι K} (hA : A.det ≠ 0) :
    ⨅ i, LinearMap.ker (matrixForms (Ω := Ω) A i) = ⊥ := by
  refine eq_bot_iff.2 fun x hx ↦ ?_
  have h : (A.map (algebraMap K Ω)).mulVec x = 0 := funext fun i ↦ by
    simpa [matrixForms_apply] using (mem_iInf _).1 hx i
  have hd : (A.map (algebraMap K Ω)).det ≠ 0 := by
    have := (algebraMap K Ω).map_det A
    rw [RingHom.mapMatrix_apply] at this
    rw [← this]
    exact (map_ne_zero _).2 hA
  exact (mem_bot Ω).2 (Matrix.eq_zero_of_mulVec_eq_zero hd h)

/-- **The weight `w_{L,c}(U)`** of a subspace `U ⊆ Ωⁿ` (EF13 (2.19), (2.20)): the sum over all
places `v` of `K` of the least `Σ_{i ∈ I} c_iv` over the `I` with `(L_i^{(v)}|_U)_{i ∈ I}` a
basis of the dual of `U`. -/
noncomputable def subspaceWeight (U : Submodule Ω (ι → Ω)) : ℝ :=
  ∑ v, formWeight (matrixForms (L.arch v)) (c.arch v) U +
    ∑ᶠ v, formWeight (matrixForms (L.fin v)) (c.fin v) U

/-- The sum over the finite places runs over the places with `c_v ≠ 0`. -/
theorem subspaceWeight_eq_sum (U : Submodule Ω (ι → Ω)) :
    L.subspaceWeight c U = ∑ v, formWeight (matrixForms (L.arch v)) (c.arch v) U +
      ∑ v ∈ c.finite_setOf_fin_ne_zero.toFinset,
        formWeight (matrixForms (L.fin v)) (c.fin v) U := by
  rw [subspaceWeight, finsum_eq_sum_of_support_subset]
  intro v hv
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  intro h
  refine hv ?_
  change formWeight _ (c.fin v) U = 0
  rw [h]
  exact formWeight_zero _ (iInf_ker_matrixForms (L.fin_det_ne_zero v)) U

/-- **EF13 Lemma 15.1**: the weight is supermodular. -/
theorem isSupermodularWeight_subspaceWeight :
    IsSupermodularWeight (L.subspaceWeight (Ω := Ω) c) := by
  have h : L.subspaceWeight (Ω := Ω) c = fun U ↦
      ∑ v, formWeight (matrixForms (L.arch v)) (c.arch v) U +
        ∑ v ∈ c.finite_setOf_fin_ne_zero.toFinset,
          formWeight (matrixForms (L.fin v)) (c.fin v) U :=
    funext (L.subspaceWeight_eq_sum c)
  rw [h]
  exact (IsSupermodularWeight.sum _ fun v _ ↦ isSupermodularWeight_formWeight _ _
    (iInf_ker_matrixForms (L.arch_det_ne_zero v))).add
    (IsSupermodularWeight.sum _ fun v _ ↦ isSupermodularWeight_formWeight _ _
      (iInf_ker_matrixForms (L.fin_det_ne_zero v)))

/-- The weight takes finitely many values. -/
theorem finite_range_subspaceWeight : (Set.range (L.subspaceWeight (Ω := Ω) c)).Finite := by
  set S := c.finite_setOf_fin_ne_zero.toFinset
  set Φ : (InfinitePlace K → Finset ι) × (S → Finset ι) → ℝ := fun p ↦
    ∑ v, ∑ i ∈ p.1 v, c.arch v i + ∑ v : S, ∑ i ∈ p.2 v, c.fin v i
  refine (Set.finite_range Φ).subset ?_
  rintro _ ⟨U, rfl⟩
  have ha : ∀ v, ∃ I : Finset ι,
      ∑ i ∈ I, c.arch v i = formWeight (matrixForms (L.arch v)) (c.arch v) U := fun v ↦ by
    obtain ⟨I, -, hI⟩ :=
      formWeight_mem _ (c.arch v) (iInf_ker_matrixForms (L.arch_det_ne_zero v)) U
    exact ⟨I, hI⟩
  have hf : ∀ v : S, ∃ I : Finset ι,
      ∑ i ∈ I, c.fin v i = formWeight (matrixForms (L.fin v)) (c.fin v) U := fun v ↦ by
    obtain ⟨I, -, hI⟩ :=
      formWeight_mem _ (c.fin v) (iInf_ker_matrixForms (L.fin_det_ne_zero v)) U
    exact ⟨I, hI⟩
  choose Ia hIa using ha
  choose If hIf using hf
  refine ⟨(Ia, If), ?_⟩
  have h1 : Φ (Ia, If) = ∑ v, formWeight (matrixForms (L.arch v)) (c.arch v) U +
      ∑ v : S, formWeight (matrixForms (L.fin v)) (c.fin v) U := by
    simp only [Φ, hIa, hIf]
  rw [h1, L.subspaceWeight_eq_sum c U,
    sum_coe_sort S fun v ↦ formWeight (matrixForms (L.fin v)) (c.fin v) U]

section Galois

omit [NumberField K] [DecidableEq ι] in
/-- A `K`-automorphism of `Ω` maps the kernels of the forms to themselves. -/
theorem galoisIso_ker_matrixForms (σ : Ω ≃ₐ[K] Ω) (A : Matrix ι ι K) (i : ι) :
    galoisIso σ.toRingEquiv (LinearMap.ker (matrixForms A i)) =
      LinearMap.ker (matrixForms A i) := by
  ext x
  rw [mem_galoisIso, LinearMap.mem_ker, LinearMap.mem_ker, matrixForms_apply, matrixForms_apply]
  have : (A.map (algebraMap K Ω)).mulVec ((σ.toRingEquiv.symm : Ω → Ω) ∘ x) i =
      σ.symm ((A.map (algebraMap K Ω)).mulVec x i) := by
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  rw [this, map_eq_zero_iff _ σ.symm.injective]

/-- **Galois invariance of the weight**. -/
theorem subspaceWeight_galoisIso (σ : Ω ≃ₐ[K] Ω) (U : Submodule Ω (ι → Ω)) :
    L.subspaceWeight c (galoisIso σ.toRingEquiv U) = L.subspaceWeight c U := by
  classical
  simp only [subspaceWeight]
  congr 1
  · refine sum_congr rfl fun v _ ↦ formWeight_orderIso _ _ _
      (iInf_ker_matrixForms (L.arch_det_ne_zero v)) (iInf_ker_matrixForms (L.arch_det_ne_zero v))
      _ (finrank_galoisIso _) (galoisIso_ker_matrixForms σ _) U
  · refine finsum_congr fun v ↦ formWeight_orderIso _ _ _
      (iInf_ker_matrixForms (L.fin_det_ne_zero v)) (iInf_ker_matrixForms (L.fin_det_ne_zero v))
      _ (finrank_galoisIso _) (galoisIso_ker_matrixForms σ _) U

omit [NumberField K] [Fintype ι] [DecidableEq ι] in
/-- A subspace defined over `K` is stable under the `K`-endomorphisms of `Ω`. -/
theorem _root_.Submodule.IsDefinedOver.comp_mem {V : Submodule Ω (ι → Ω)}
    (hV : V.IsDefinedOver K) (σ : Ω →ₐ[K] Ω) {x : ι → Ω} (hx : x ∈ V) :
    (σ : Ω → Ω) ∘ x ∈ V := by
  obtain ⟨s, rfl⟩ := hV
  refine algHom_comp_mem_span σ ?_ hx
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, hy, funext fun i ↦ by simp⟩

omit [NumberField K] [Fintype ι] [DecidableEq ι] in
theorem galoisIso_eq_of_isDefinedOver {V : Submodule Ω (ι → Ω)} (hV : V.IsDefinedOver K)
    (σ : Ω ≃ₐ[K] Ω) : galoisIso σ.toRingEquiv V = V := by
  ext x
  rw [mem_galoisIso]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have := hV.comp_mem (σ : Ω →ₐ[K] Ω) hx
    simpa [Function.comp_def] using this
  · simpa using hV.comp_mem (σ.symm : Ω →ₐ[K] Ω) hx

variable [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω]

omit [Fintype ι] [DecidableEq ι] in
/-- A subspace fixed by Galois conjugation under all `K`-automorphisms is defined over `K`. -/
theorem isDefinedOver_of_galoisIso_eq [Finite ι] {T : Submodule Ω (ι → Ω)}
    (hT : ∀ σ : Ω ≃ₐ[K] Ω, galoisIso σ.toRingEquiv T = T) : T.IsDefinedOver K := by
  refine isDefinedOver_of_forall_algHom fun σ x hx ↦ ?_
  set τ := AlgEquiv.ofBijective σ (Algebra.IsAlgebraic.algHom_bijective σ)
  have : (τ.toRingEquiv : Ω → Ω) ∘ x ∈ galoisIso τ.toRingEquiv T := comp_mem_galoisIso.2 hx
  rw [hT τ] at this
  exact this

/-- **EF13 Lemma 15.2 (i)**, last part: the destabilizing subspace of a subspace defined over `K`
is defined over `K`. -/
theorem isDefinedOver_of_isDestabilizing {V T : Submodule Ω (ι → Ω)}
    (h : IsDestabilizing (L.subspaceWeight c) V T) (hV : V.IsDefinedOver K) :
    T.IsDefinedOver K :=
  isDefinedOver_of_galoisIso_eq fun σ ↦ h.map_eq _ (finrank_galoisIso _)
    (L.subspaceWeight_galoisIso c σ) (galoisIso_eq_of_isDefinedOver hV σ)

/-- **EF13 Lemma 15.4**, last part: the filtration of a subspace defined over `K` consists of
subspaces defined over `K`. -/
theorem isDefinedOver_of_isWeightFiltration {V : Submodule Ω (ι → Ω)} {r : ℕ}
    {T : ℕ → Submodule Ω (ι → Ω)} (h : IsWeightFiltration (L.subspaceWeight c) V r T)
    (hV : V.IsDefinedOver K) {l : ℕ} (hl : l ≤ r) : (T l).IsDefinedOver K :=
  isDefinedOver_of_galoisIso_eq fun σ ↦ h.map_eq (L.isSupermodularWeight_subspaceWeight c) _
    (finrank_galoisIso _) (L.subspaceWeight_galoisIso c σ) (galoisIso_eq_of_isDefinedOver hV σ) hl

end Galois

/-! ### Change of coordinates (EF13 Lemma 7.3 (ii), (iii)) -/

section Comp

variable (P : Matrix ι ι K) (hP : P.det ≠ 0)

/-- `P` as an automorphism of `Ωⁿ`. -/
noncomputable def compEquiv : (ι → Ω) ≃ₗ[Ω] (ι → Ω) :=
  (P.map (algebraMap K Ω)).toLinearEquiv' <| Matrix.invertibleOfIsUnitDet _ <| by
    have := (algebraMap K Ω).map_det P
    rw [RingHom.mapMatrix_apply] at this
    rw [← this]
    exact ((map_ne_zero _).2 hP).isUnit

omit [NumberField K] in
theorem compEquiv_apply (x : ι → Ω) : compEquiv P hP x = (P.map (algebraMap K Ω)).mulVec x :=
  rfl

omit [NumberField K] in
theorem map_ker_matrixForms_mul (A : Matrix ι ι K) (i : ι) :
    (LinearMap.ker (matrixForms (Ω := Ω) (A * P) i)).map (compEquiv P hP).toLinearMap =
      LinearMap.ker (matrixForms A i) := by
  have : matrixForms (Ω := Ω) (A * P) i = (matrixForms A i).comp (compEquiv P hP).toLinearMap := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, matrixForms_apply, compEquiv_apply,
      Matrix.map_mul, Matrix.mulVec_mulVec]
  rw [this, LinearMap.ker_comp, map_comap_eq_of_surjective (compEquiv P hP).surjective]

/-- **EF13 Lemma 7.3 (ii)**: `w_{L ∘ P, c}(U) = w_{L, c}(P U)`. -/
theorem subspaceWeight_comp (U : Submodule Ω (ι → Ω)) :
    (L.comp P hP).subspaceWeight c U =
      L.subspaceWeight c (U.map (compEquiv (Ω := Ω) P hP).toLinearMap) := by
  set E := orderIsoMapComap (compEquiv (Ω := Ω) P hP)
  have hE : ∀ W, finrank Ω ↥(E W) = finrank Ω W := fun W ↦ (compEquiv P hP).finrank_map_eq W
  simp only [subspaceWeight]
  congr 1
  · refine sum_congr rfl fun v _ ↦ (formWeight_orderIso _ _ _
      (iInf_ker_matrixForms ((L.comp P hP).arch_det_ne_zero v))
      (iInf_ker_matrixForms (L.arch_det_ne_zero v)) E hE
      (fun i ↦ map_ker_matrixForms_mul P hP _ i) U).symm
  · refine finsum_congr fun v ↦ (formWeight_orderIso _ _ _
      (iInf_ker_matrixForms ((L.comp P hP).fin_det_ne_zero v))
      (iInf_ker_matrixForms (L.fin_det_ne_zero v)) E hE
      (fun i ↦ map_ker_matrixForms_mul P hP _ i) U).symm

/-- **EF13 Lemma 7.3 (iii)**: the destabilizing subspace for `L ∘ P` is `P⁻¹ T` for the
destabilizing subspace `T` for `L`. -/
theorem isDestabilizing_comap_comp {V T : Submodule Ω (ι → Ω)}
    (h : IsDestabilizing (L.subspaceWeight c) V T) :
    IsDestabilizing ((L.comp P hP).subspaceWeight c) (V.comap (compEquiv (Ω := Ω) P hP).toLinearMap)
      (T.comap (compEquiv (Ω := Ω) P hP).toLinearMap) := by
  set E := orderIsoMapComap (compEquiv (Ω := Ω) P hP).symm
  have hE : ∀ W, finrank Ω ↥(E W) = finrank Ω W := fun W ↦ (compEquiv P hP).symm.finrank_map_eq W
  have hw : ∀ U, (L.comp P hP).subspaceWeight c (E U) = L.subspaceWeight c U := fun U ↦ by
    rw [subspaceWeight_comp]
    congr 1
    ext x
    simp [E]
  have := h.orderIso E hE hw
  simpa [E, map_equiv_eq_comap_symm] using this

end Comp

/-! ### The exceptional subspace -/

omit [NumberField K] [Fintype ι] [DecidableEq ι] in
theorem _root_.Submodule.isDefinedOver_top [Finite ι] :
    (⊤ : Submodule Ω (ι → Ω)).IsDefinedOver K := by
  classical
  refine ⟨Set.univ, eq_top_iff.2 ?_⟩
  rw [← (Pi.basisFun Ω ι).span_eq]
  refine span_mono ?_
  rintro _ ⟨i, rfl⟩
  refine ⟨Pi.single i 1, trivial, funext fun j ↦ ?_⟩
  by_cases h : j = i <;> simp [h]

/-- **The exceptional subspace `T(L, c)`** of EF13 (2.21) exists and is defined over `K` (EF13
Lemma 15.2 (i) with `V = Ωⁿ`; unique by `Submodule.IsDestabilizing.unique`). -/
theorem exists_isDestabilizing_top [Nonempty ι] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] :
    ∃ T, IsDestabilizing (L.subspaceWeight (Ω := Ω) c) ⊤ T ∧ T.IsDefinedOver K := by
  obtain ⟨T, hT⟩ := exists_isDestabilizing (L.isSupermodularWeight_subspaceWeight c)
    (L.finite_range_subspaceWeight c) (top_ne_bot (α := Submodule Ω (ι → Ω)))
  exact ⟨T, hT, L.isDefinedOver_of_isDestabilizing c hT isDefinedOver_top⟩

/-- **The filtration of `Ωⁿ` with respect to `(L, c)`** (EF13 Lemma 15.4 with `V = Ωⁿ`) exists and
consists of subspaces defined over `K`; it is unique by `Submodule.IsWeightFiltration.unique`. -/
theorem exists_isWeightFiltration_top [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] :
    ∃ r T, IsWeightFiltration (L.subspaceWeight (Ω := Ω) c) ⊤ r T ∧
      ∀ l ≤ r, (T l).IsDefinedOver K := by
  obtain ⟨r, T, hT⟩ := exists_isWeightFiltration (L.isSupermodularWeight_subspaceWeight c)
    (L.finite_range_subspaceWeight c) (⊤ : Submodule Ω (ι → Ω))
  exact ⟨r, T, hT, fun l hl ↦ L.isDefinedOver_of_isWeightFiltration c hT isDefinedOver_top hl⟩

end FormSystem

end NumberField

end
end IntervalSource23

-- Upstream file QuantitativeSubspace/FormWeightExchange.lean
section IntervalSource24
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# Exchange arguments for the weight of a subspace

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, §16 (the proof of Lemma 16.2).

The local weight `Submodule.formWeight ℓ c U` is the least `Σ_{i ∈ I} c_i` over the sets `I` with
`(ℓ_i|_U)_{i ∈ I}` a basis of the dual of `U`. This file collects the matroid facts about it that
EF13 §16 uses for the systems induced on a subspace `T` and on the quotient by `T`.

## Main results

* `Submodule.formWeight_le_sum`, `Submodule.formWeight_bot`, `Submodule.formWeight_top`: the
  weight is below every admissible sum; it is `0` on `0` and `Σ_i c_i` on the whole space.
* `Submodule.formWeight_sub_const`, `Submodule.formWeight_div_const`: shifting and scaling `c`.
* `Submodule.formWeight_comp_embedding`: if every form is a combination of forms `ℓ_{g j}` with
  `c_{g j} ≤ c_i`, then only the forms `ℓ_{g j}` matter (an exchange argument).
* `Submodule.formWeight_eq_of_mem_span`: two families that are triangular with respect to `c` in
  both directions have the same weights.
* `Submodule.formWeight_map`: the weight of the image of `U` under an injective map.
* `Submodule.formWeight_comap`: the weight of `π⁻¹(U)` for a surjection `π` with kernel `T`, when
  the forms are those of a basis of the dual of `T` together with forms vanishing on `T`
  (EF13 Lemma 16.2 (ii), locally).

This is part of milestone Q3.5 of `QuantitativeSubspace/README.md`.
-/



open Module Finset

namespace Submodule

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [Finite ι] (ℓ : ι → Module.Dual k V) (c : ι → ℝ)

omit [FiniteDimensional k V] in
theorem bddBelow_formWeightSet (U : Submodule k V) :
    BddBelow ((fun I : Finset ι ↦ ∑ i ∈ I, c i) '' {I | IsFormBasis ℓ U I}) :=
  (Set.toFinite _).bddBelow

omit [FiniteDimensional k V] in
/-- The weight is at most the sum over any basis. -/
theorem formWeight_le_sum {U : Submodule k V} {I : Finset ι} (hI : IsFormBasis ℓ U I) :
    formWeight ℓ c U ≤ ∑ i ∈ I, c i :=
  csInf_le (bddBelow_formWeightSet ℓ c U) ⟨I, hI, rfl⟩

omit [FiniteDimensional k V] [Finite ι] in
/-- The weight is at least any lower bound of the sums over the bases, if there is a basis. -/
theorem le_formWeight {U : Submodule k V} {t : ℝ} (hne : ∃ I, IsFormBasis ℓ U I)
    (h : ∀ I, IsFormBasis ℓ U I → t ≤ ∑ i ∈ I, c i) : t ≤ formWeight ℓ c U := by
  obtain ⟨I, hI⟩ := hne
  exact le_csInf ⟨_, I, hI, rfl⟩ (by rintro _ ⟨J, hJ, rfl⟩; exact h J hJ)

theorem exists_isFormBasis (hℓ : ⨅ i, LinearMap.ker (ℓ i) = ⊥) (U : Submodule k V) :
    ∃ I, IsFormBasis ℓ U I := by
  obtain ⟨I, hI, -⟩ := formWeight_mem ℓ 0 hℓ U
  exact ⟨I, hI⟩

omit [FiniteDimensional k V] in
/-- The weight of `0` is `0`. -/
theorem formWeight_bot : formWeight ℓ c ⊥ = 0 := by
  have h0 : IsFormBasis ℓ ⊥ ∅ := ⟨by simp, by simp⟩
  refine le_antisymm (by simpa using formWeight_le_sum ℓ c h0) (le_formWeight ℓ c ⟨_, h0⟩ ?_)
  intro I hI
  have : I = ∅ := card_eq_zero.1 (by rw [hI.1, finrank_bot])
  simp [this]

/-- The weight of the whole space is `Σ_i c_i` when there are `dim V` forms. -/
theorem formWeight_top [Fintype ι] (hℓ : ⨅ i, LinearMap.ker (ℓ i) = ⊥)
    (hcard : Fintype.card ι = finrank k V) : formWeight ℓ c ⊤ = ∑ i, c i := by
  obtain ⟨I, hI, hIc⟩ := formWeight_mem ℓ c hℓ ⊤
  have : I = univ := eq_univ_of_card I (by rw [hI.1, finrank_top, hcard])
  rw [← hIc, this]

/-- **Shifting `c` by a constant** shifts the weight by the constant times `dim U`. -/
theorem formWeight_sub_const (hℓ : ⨅ i, LinearMap.ker (ℓ i) = ⊥) (t : ℝ) (U : Submodule k V) :
    formWeight ℓ (fun i ↦ c i - t) U = formWeight ℓ c U - t * finrank k U := by
  have hs : ∀ I, IsFormBasis ℓ U I →
      ∑ i ∈ I, (c i - t) = ∑ i ∈ I, c i - t * finrank k U := fun I hI ↦ by
    rw [sum_sub_distrib, sum_const, hI.1, nsmul_eq_mul, mul_comm]
  obtain ⟨I, hI, hIc⟩ := formWeight_mem ℓ c hℓ U
  obtain ⟨J, hJ, hJc⟩ := formWeight_mem ℓ (fun i ↦ c i - t) hℓ U
  dsimp only at hIc hJc
  refine le_antisymm ?_ ?_
  · rw [← hIc, ← hs I hI]
    exact formWeight_le_sum _ _ hI
  · rw [← hJc, hs J hJ]
    linarith [formWeight_le_sum ℓ c hJ]

/-- **Scaling `c` by `s > 0`** scales the weight. -/
theorem formWeight_div_const (hℓ : ⨅ i, LinearMap.ker (ℓ i) = ⊥) {s : ℝ} (hs : 0 < s)
    (U : Submodule k V) : formWeight ℓ (fun i ↦ c i / s) U = formWeight ℓ c U / s := by
  obtain ⟨I, hI, hIc⟩ := formWeight_mem ℓ c hℓ U
  obtain ⟨J, hJ, hJc⟩ := formWeight_mem ℓ (fun i ↦ c i / s) hℓ U
  dsimp only at hIc hJc
  refine le_antisymm ?_ ?_
  · rw [← hIc, sum_div]
    exact formWeight_le_sum _ _ hI
  · rw [← hJc, ← sum_div]
    exact div_le_div_of_nonneg_right (formWeight_le_sum ℓ c hJ) hs.le

omit [FiniteDimensional k V] [Finite ι] in
/-- A form in the span of forms vanishing at `x` vanishes at `x`. -/
theorem apply_eq_zero_of_mem_span {S : Set (Module.Dual k V)} {f : Module.Dual k V}
    (hf : f ∈ span k S) {x : V} (hS : ∀ g ∈ S, g x = 0) : f x = 0 := by
  have : span k S ≤ LinearMap.ker (Module.Dual.eval k V x) :=
    span_le.2 fun g hg ↦ by simpa using hS g hg
  simpa using this hf

omit [FiniteDimensional k V] [Finite ι] in
/-- Span membership of forms restricts to a subspace. -/
theorem domRestrict_mem_span {S : Set ι} {f : Module.Dual k V} (hf : f ∈ span k (ℓ '' S))
    (U : Submodule k V) :
    f.domRestrict U ∈ span k ((fun i ↦ (ℓ i).domRestrict U) '' S) := by
  have := mem_map_of_mem (f := U.subtype.dualMap) hf
  rwa [← span_image, ← Set.image_comp] at this

/-- **Restriction to a subfamily** (an exchange argument): if every `ℓ_i` is a combination of
forms `ℓ_{g j}` with `c_{g j} ≤ c_i`, the weight only depends on the forms `ℓ_{g j}`. -/
theorem formWeight_comp_embedding (hℓ : ⨅ i, LinearMap.ker (ℓ i) = ⊥) {ι₀ : Type*} [Finite ι₀]
    (g : ι₀ ↪ ι) (hg : ∀ i, ℓ i ∈ span k ((ℓ ∘ g) '' {j | c (g j) ≤ c i}))
    (U : Submodule k V) : formWeight (ℓ ∘ g) (c ∘ g) U = formWeight ℓ c U := by
  classical
  have hℓ₀ : ⨅ j, LinearMap.ker ((ℓ ∘ g) j) = ⊥ := by
    refine eq_bot_iff.2 fun x hx ↦ ?_
    rw [← hℓ]
    simp only [mem_iInf, LinearMap.mem_ker, Function.comp_apply] at hx ⊢
    exact fun i ↦ apply_eq_zero_of_mem_span (hg i) (by rintro _ ⟨j, -, rfl⟩; exact hx j)
  set F : ι → Module.Dual k U := fun i ↦ (ℓ i).domRestrict U
  refine le_antisymm ?_ ?_
  · -- Every basis can be moved into the image of `g` without increasing the sum.
    have key0 : ∀ J : Finset ι, IsFormBasis ℓ U J → (∀ i ∈ J, i ∈ Set.range g) →
        formWeight (ℓ ∘ g) (c ∘ g) U ≤ ∑ i ∈ J, c i := by
      intro J hJ hsub
      set J₀ := J.preimage g g.injective.injOn
      have hJmap : J₀.map g = J := by
        ext i
        simp only [Finset.mem_map, mem_preimage, J₀]
        refine ⟨fun ⟨j, hj, hji⟩ ↦ hji ▸ hj, fun hi ↦ ?_⟩
        obtain ⟨j, rfl⟩ := hsub i hi
        exact ⟨j, hi, rfl⟩
      have hJ₀ : IsFormBasis (ℓ ∘ g) U J₀ := by
        refine ⟨by rw [← hJ.1, ← hJmap, card_map], ?_⟩
        have h := hJ.2
        rw [← hJmap, coe_map] at h
        exact h.comp_of_image g.injective.injOn
      calc formWeight (ℓ ∘ g) (c ∘ g) U ≤ ∑ j ∈ J₀, (c ∘ g) j := formWeight_le_sum _ _ hJ₀
        _ = ∑ i ∈ J, c i := by rw [← hJmap, sum_map]; rfl
    have step : ∀ J : Finset ι, IsFormBasis ℓ U J → ∀ j ∈ J, j ∉ Set.range g →
        ∃ J', IsFormBasis ℓ U J' ∧ ∑ i ∈ J', c i ≤ ∑ i ∈ J, c i ∧
          #(J'.filter (· ∉ Set.range g)) < #(J.filter (· ∉ Set.range g)) := by
      intro J hJ j hj hjg
      have hspan := domRestrict_mem_span (ℓ ∘ g) (hg j) U
      have hJ' : LinearIndepOn k F (insert j ↑(J.erase j)) := by
        rw [← coe_insert, insert_erase hj]
        exact hJ.2
      have hnot : F j ∉ span k (F '' ↑(J.erase j)) :=
        ((linearIndepOn_insert (by simp)).1 hJ').2
      obtain ⟨s, hs, hsn⟩ : ∃ s, c (g s) ≤ c j ∧ F (g s) ∉ span k (F '' ↑(J.erase j)) := by
        by_contra hall
        push Not at hall
        refine hnot (span_le.2 ?_ hspan)
        rintro _ ⟨s, hs, rfl⟩
        exact hall s hs
      have hgs : g s ∉ J.erase j := fun h ↦ hsn (subset_span ⟨g s, h, rfl⟩)
      refine ⟨insert (g s) (J.erase j), ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [card_insert_of_notMem hgs, card_erase_of_mem hj,
          Nat.sub_add_cancel (card_pos.2 ⟨j, hj⟩), hJ.1]
      · rw [coe_insert]
        exact (linearIndepOn_insert (by exact_mod_cast hgs)).2
          ⟨hJ.2.mono (coe_subset.2 (erase_subset j J)), hsn⟩
      · rw [sum_insert hgs, sum_erase_eq_sub hj]
        linarith
      · simp only [filter_insert, Set.mem_range_self, not_true_eq_false, ↓reduceIte,
          filter_erase]
        exact card_erase_lt_of_mem (mem_filter.2 ⟨hj, hjg⟩)
    have key : ∀ N (J : Finset ι), IsFormBasis ℓ U J →
        #(J.filter (· ∉ Set.range g)) = N → formWeight (ℓ ∘ g) (c ∘ g) U ≤ ∑ i ∈ J, c i := by
      intro N
      induction N using Nat.strong_induction_on with
      | _ N ih =>
        intro J hJ hN
        by_cases hsub : ∀ i ∈ J, i ∈ Set.range g
        · exact key0 J hJ hsub
        push Not at hsub
        obtain ⟨j, hj, hjg⟩ := hsub
        obtain ⟨J', hJ', hle, hlt⟩ := step J hJ j hj hjg
        exact (ih _ (hN ▸ hlt) J' hJ' rfl).trans hle
    obtain ⟨J, hJ, hJc⟩ := formWeight_mem ℓ c hℓ U
    rw [← hJc]
    exact key _ J hJ rfl
  · obtain ⟨J₀, hJ₀, hJ₀c⟩ := formWeight_mem (ℓ ∘ g) (c ∘ g) hℓ₀ U
    rw [← hJ₀c]
    have hJ : IsFormBasis ℓ U (J₀.map g) := by
      refine ⟨by rw [card_map, hJ₀.1], ?_⟩
      rw [coe_map]
      exact LinearIndepOn.image_of_comp (s := (J₀ : Set ι₀)) g F hJ₀.2
    calc formWeight ℓ c U ≤ ∑ i ∈ J₀.map g, c i := formWeight_le_sum _ _ hJ
      _ = _ := by rw [sum_map]; rfl

/-- **Triangular changes of the forms**: if each `ℓ'_i` is a combination of forms `ℓ_j` with
`c_j ≤ c_i` and vice versa, the two families have the same weights. -/
theorem formWeight_eq_of_mem_span (ℓ' : ι → Module.Dual k V) (hℓ : ⨅ i, LinearMap.ker (ℓ i) = ⊥)
    (h₁ : ∀ i, ℓ' i ∈ span k (ℓ '' {j | c j ≤ c i}))
    (h₂ : ∀ i, ℓ i ∈ span k (ℓ' '' {j | c j ≤ c i})) (U : Submodule k V) :
    formWeight ℓ' c U = formWeight ℓ c U := by
  set F : ι ⊕ ι → Module.Dual k V := Sum.elim ℓ ℓ'
  set cF : ι ⊕ ι → ℝ := Sum.elim c c
  have hF : ⨅ i, LinearMap.ker (F i) = ⊥ := by
    refine eq_bot_iff.2 fun x hx ↦ ?_
    rw [← hℓ]
    simp only [mem_iInf, LinearMap.mem_ker] at hx ⊢
    exact fun i ↦ hx (Sum.inl i)
  have hℓ' : ⨅ i, LinearMap.ker (ℓ' i) = ⊥ := by
    refine eq_bot_iff.2 fun x hx ↦ ?_
    rw [← hℓ]
    simp only [mem_iInf, LinearMap.mem_ker] at hx ⊢
    exact fun i ↦ apply_eq_zero_of_mem_span (h₂ i) (by rintro _ ⟨j, -, rfl⟩; exact hx j)
  have hinl := formWeight_comp_embedding F cF hF Function.Embedding.inl (by
    rintro (i | i)
    · exact subset_span ⟨i, le_refl (c i), rfl⟩
    · exact h₁ i) U
  have hinr := formWeight_comp_embedding F cF hF Function.Embedding.inr (by
    rintro (i | i)
    · exact h₂ i
    · exact subset_span ⟨i, le_refl (c i), rfl⟩) U
  exact hinr.trans hinl.symm

omit [FiniteDimensional k V] [Finite ι] in
/-- **The weight of an image** under an injective linear map. -/
theorem formWeight_map {V₀ : Type*} [AddCommGroup V₀] [Module k V₀] (φ : V₀ →ₗ[k] V)
    (hφ : Function.Injective φ) (U : Submodule k V₀) :
    formWeight ℓ c (U.map φ) = formWeight (fun i ↦ (ℓ i).comp φ) c U := by
  set e := Submodule.equivMapOfInjective φ hφ U
  have hfam : (fun i ↦ ((ℓ i).comp φ).domRestrict U) =
      e.toLinearMap.dualMap ∘ fun i ↦ (ℓ i).domRestrict (U.map φ) := by
    funext i
    ext x
    rfl
  have hinj : Function.Injective e.toLinearMap.dualMap :=
    LinearMap.dualMap_injective_of_surjective e.surjective
  have hiff : ∀ I, IsFormBasis ℓ (U.map φ) I ↔ IsFormBasis (fun i ↦ (ℓ i).comp φ) U I := by
    intro I
    rw [IsFormBasis, IsFormBasis, ← e.finrank_eq, hfam]
    refine and_congr Iff.rfl ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact h.map' _ (LinearMap.ker_eq_bot.2 hinj)
    · exact LinearIndependent.of_comp _ h
  simp only [formWeight, hiff]

section Comap

variable {V'' : Type*} [AddCommGroup V''] [Module k V''] [FiniteDimensional k V'']
  (π : V →ₗ[k] V'') (U : Submodule k V'')

/-- `π` from `π⁻¹(U)` onto `U`. -/
noncomputable def comapRestrict : U.comap π →ₗ[k] U := π.restrict fun _ hx ↦ hx

omit [FiniteDimensional k V] [FiniteDimensional k V''] in
theorem comapRestrict_surjective (hπ : Function.Surjective π) :
    Function.Surjective (comapRestrict π U) := fun u ↦ by
  obtain ⟨x, hx⟩ := hπ u
  exact ⟨⟨x, show π x ∈ U from hx ▸ u.2⟩, Subtype.ext hx⟩

omit [FiniteDimensional k V''] in
/-- `dim π⁻¹(U) = dim U + dim ker π`. -/
theorem finrank_comap_eq (hπ : Function.Surjective π) :
    finrank k (U.comap π) = finrank k U + finrank k (LinearMap.ker π) := by
  have h := LinearMap.finrank_range_add_finrank_ker (comapRestrict π U)
  rw [LinearMap.range_eq_top.2 (comapRestrict_surjective π U hπ), finrank_top] at h
  have hker : LinearMap.ker (comapRestrict π U) = (LinearMap.ker π).comap (U.comap π).subtype := by
    ext x
    simp [comapRestrict, LinearMap.restrict_apply, Subtype.ext_iff]
  have hle : LinearMap.ker π ≤ U.comap π := fun x hx ↦ by
    simp only [mem_comap, LinearMap.mem_ker.1 hx, zero_mem]
  rw [hker, (comapSubtypeEquivOfLe hle).finrank_eq] at h
  omega

omit [FiniteDimensional k V] [Finite ι] in
theorem _root_.LinearIndepOn.map_of_injective {M M' κ : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup M'] [Module k M'] {v : κ → M} {s : Set κ} (h : LinearIndepOn k v s)
    (f : M →ₗ[k] M') (hf : Function.Injective f) : LinearIndepOn k (f ∘ v) s :=
  LinearIndependent.map' h f (LinearMap.ker_eq_bot.2 hf)

omit [FiniteDimensional k V] [Finite ι] in
theorem _root_.LinearIndepOn.of_comp_linearMap {M M' κ : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup M'] [Module k M'] {v : κ → M} {s : Set κ} (f : M →ₗ[k] M')
    (h : LinearIndepOn k (f ∘ v) s) : LinearIndepOn k v s :=
  LinearIndependent.of_comp f h

/-- **The weight of a preimage** (EF13 Lemma 16.2 (ii), locally): let `π` be surjective with
kernel `T`, let the `ℓ_i`, `i ∈ I`, restrict to a basis of the dual of `T`, and let the other
forms be `ℓ_{g s} = h_s ∘ π`. Then `w(π⁻¹ U) = Σ_{i ∈ I} c_i + w_h(U)`. -/
theorem formWeight_comap (hℓ : ⨅ i, LinearMap.ker (ℓ i) = ⊥) (hπ : Function.Surjective π)
    (I : Finset ι)
    (hI : LinearIndepOn k (fun i ↦ (ℓ i).domRestrict (LinearMap.ker π)) I)
    (hIcard : #I = finrank k (LinearMap.ker π)) {ι'' : Type*} [Finite ι''] (g : ι'' ↪ ι)
    (hg : ∀ i, i ∉ I ↔ i ∈ Set.range g) (h : ι'' → Module.Dual k V'')
    (hh : ∀ s, ℓ (g s) = (h s).comp π) (hh0 : ⨅ s, LinearMap.ker (h s) = ⊥) :
    formWeight ℓ c (U.comap π) = ∑ i ∈ I, c i + formWeight h (c ∘ g) U := by
  classical
  set W := U.comap π
  set F : ι → Module.Dual k W := fun i ↦ (ℓ i).domRestrict W
  set hU : ι'' → Module.Dual k U := fun s ↦ (h s).domRestrict U
  set P := (comapRestrict π U).dualMap
  have hP : Function.Injective P :=
    LinearMap.dualMap_injective_of_surjective (comapRestrict_surjective π U hπ)
  have hFg : F ∘ g = P ∘ hU := by
    funext s
    ext x
    simp [F, hU, P, comapRestrict, LinearMap.restrict_apply, hh s]
  have hle : LinearMap.ker π ≤ W := fun x hx ↦ by
    simp only [W, mem_comap, LinearMap.mem_ker.1 hx, zero_mem]
  set Rk := (inclusion hle).dualMap
  have hRF : Rk ∘ F = fun i ↦ (ℓ i).domRestrict (LinearMap.ker π) := by
    funext i
    ext x
    rfl
  have hRg : ∀ s, Rk (F (g s)) = 0 := fun s ↦ by
    ext x
    simp [Rk, F, hh s, LinearMap.mem_ker.1 x.2]
  have hIW : LinearIndepOn k F I := LinearIndepOn.of_comp_linearMap Rk (hRF ▸ hI)
  have hdim := finrank_comap_eq π U hπ
  have hdisjI : ∀ s, g s ∉ I := fun s ↦ (hg (g s)).2 ⟨s, rfl⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨J'', hJ'', hJc⟩ := formWeight_mem h (c ∘ g) hh0 U
    dsimp only at hJc
    have hd : Disjoint I (J''.map g) := disjoint_left.2 fun i hi hi' ↦ by
      obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hi'
      exact hdisjI s hi
    have hJ''W : LinearIndepOn k F (g '' J'') := by
      refine LinearIndepOn.image_of_comp g F ?_
      rw [hFg]
      exact LinearIndepOn.map_of_injective hJ''.2 P hP
    have hspan : Disjoint (span k (F '' I)) (span k (F '' (g '' J''))) := by
      refine disjoint_def.2 fun x hx hx' ↦ ?_
      have h0 : Rk x = 0 := by
        have : span k (F '' (g '' J'')) ≤ LinearMap.ker Rk :=
          span_le.2 (by rintro _ ⟨_, ⟨s, -, rfl⟩, rfl⟩; exact hRg s)
        exact this hx'
      obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination k).1 hx
      rw [Finsupp.apply_linearCombination, hRF] at h0
      rw [linearIndepOn_iff.1 hI l hl h0, map_zero]
    have hJ : IsFormBasis ℓ W (I ∪ J''.map g) := by
      refine ⟨?_, ?_⟩
      · rw [card_union_of_disjoint hd, card_map, hJ''.1, hIcard, hdim]
        ring
      · rw [coe_union, coe_map]
        exact hIW.union hJ''W hspan
    calc formWeight ℓ c W ≤ ∑ i ∈ I ∪ J''.map g, c i := formWeight_le_sum _ _ hJ
      _ = _ := by rw [sum_union hd, sum_map, ← hJc]; rfl
  · obtain ⟨J, hJ, hJc⟩ := formWeight_mem ℓ c hℓ W
    dsimp only at hJc
    rw [← hJc]
    set J'' := J.preimage g g.injective.injOn
    set JI := J.filter (· ∈ I)
    have hsplit : J = JI ∪ J''.map g := by
      ext i
      simp only [mem_union, mem_filter, Finset.mem_map, mem_preimage, JI, J'']
      constructor
      · intro hi
        by_cases hiI : i ∈ I
        · exact Or.inl ⟨hi, hiI⟩
        · obtain ⟨s, rfl⟩ := (hg i).1 hiI
          exact Or.inr ⟨s, hi, rfl⟩
      · rintro (⟨hi, -⟩ | ⟨s, hs, rfl⟩) <;> assumption
    have hd : Disjoint JI (J''.map g) := disjoint_left.2 fun i hi hi' ↦ by
      obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hi'
      exact hdisjI s (mem_filter.1 hi).2
    have hJ''ind : LinearIndepOn k hU J'' := by
      refine LinearIndepOn.of_comp_linearMap P ?_
      rw [← hFg]
      refine (hJ.2.mono ?_).comp_of_image g.injective.injOn
      rintro _ ⟨s, hs, rfl⟩
      exact mem_preimage.1 hs
    have hcard'' : #J'' ≤ finrank k U := by
      have := LinearIndependent.fintype_card_le_finrank hJ''ind
      simpa only [coe_sort_coe, Fintype.card_coe, Subspace.dual_finrank_eq] using this
    have hcardI : #JI ≤ #I := card_le_card fun i hi ↦ (mem_filter.1 hi).2
    have htot : #JI + #J'' = #I + finrank k U := by
      have := hJ.1
      rw [hsplit, card_union_of_disjoint hd, card_map, hdim, ← hIcard] at this
      omega
    have hJI : JI = I := eq_of_subset_of_card_le (fun i hi ↦ (mem_filter.1 hi).2) (by omega)
    have hJ''b : IsFormBasis h U J'' := ⟨by omega, hJ''ind⟩
    calc ∑ i ∈ I, c i + formWeight h (c ∘ g) U ≤ ∑ i ∈ I, c i + ∑ s ∈ J'', (c ∘ g) s :=
          (add_le_add_iff_left _).2 (formWeight_le_sum _ _ hJ''b)
      _ = ∑ i ∈ J, c i := by rw [hsplit, sum_union hd, sum_map, hJI]; rfl

end Comap

end Submodule

end
end IntervalSource24

-- Upstream file QuantitativeSubspace/FormInducedSystem.lean
section IntervalSource25
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.



/-!
# The systems induced on a subspace and on a quotient

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, §16, (16.4)–(16.10), Lemmas 16.2, 16.3.

Let `T ⊆ Ωⁿ` be a subspace of dimension `k` defined over `K`. EF13 chooses `φ' : Ω^k → Ωⁿ` with
image `T` and `φ'' : Ωⁿ → Ω^{n-k}` with kernel `T`, both over `K`, and builds from a system
`(L, c)` a system `(L', c')` on `Ω^k` (the forms `L_i^{(v)} ∘ φ'`, `i ∈ I_v(T)`) and a system
`(L'', c'')` on `Ω^{n-k}` (the forms `L_i^{(v)} - Σ_{j ∈ I_v(T), j < i} α_ijv L_j^{(v)}`,
`i ∉ I_v(T)`, which vanish on `T`, read through `φ''`). Then

* `w_{L',c'}(U) = w_{L,c}(φ' U)` and `w_{L'',c''}(U) = w_{L,c}(φ''⁻¹ U) - w_{L,c}(T)`
  (Lemma 16.2);
* `H_{L',c',Q}(x) ≍ H_{L,c,Q}(φ' x)` and `H_{L'',c'',Q}(φ'' x) ≪ H_{L,c,Q}(x)` for `Q ≥ 1`
  (Lemma 16.3).

## Main definitions

* `NumberField.Splitting K n k m`: an invertible `n × (k + m)` matrix over `K`, giving
  `φ' = Splitting.incl` (its first `k` columns) and `φ'' = Splitting.proj` (the last `m` rows of
  the inverse).
* `Matrix.selectRows M c`: `k` rows of an `n × k` matrix of rank `k` forming an invertible
  matrix with the least `Σ c`; this is EF13's `I_v(T)` (a basis of least weight, so that every
  other row is a combination of selected rows of smaller or equal `c`).
* `NumberField.FormSystem.restrictSystem`, `NumberField.FormExponent.restrictExp`: `(L', c')`.
* `NumberField.FormSystem.quotSystem`, `NumberField.FormExponent.quotExp`: `(L'', c'')`.

## Main results

* `Matrix.le_of_mul_inv_ne_zero`: the exchange property of `selectRows`.
* `NumberField.FormSystem.subspaceWeight_restrictSystem`,
  `NumberField.FormSystem.subspaceWeight_quotSystem`: EF13 Lemma 16.2.
* `NumberField.FormSystem.absMulHeight_restrictSystem_le`,
  `NumberField.FormSystem.absMulHeight_le_restrictSystem`,
  `NumberField.FormSystem.absMulHeight_quotSystem_le`: EF13 Lemma 16.3.

## Implementation notes

EF13 orders the forms at each place so that `c` increases (15.1) and takes for `I_v(T)` the
greedy indices. Here `I_v(T)` is any set of `k` rows of `L^{(v)} φ'` forming an invertible matrix
with the least `Σ c`. The exchange property (`Matrix.le_of_mul_inv_ne_zero`) replaces the order:
row `i` is `Σ_s α_is (row σ(s))` with `α_is ≠ 0 → c_{σ s} ≤ c_i`, by Cramer's rule and the
minimality. The weights are then compared through `Submodule.formWeight_comp_embedding` and
`Submodule.formWeight_comap`, and the heights through one comparison lemma for systems related
by matrices `M_v` with `L₂^{(v)} Φ₂ = M_v L₁^{(v)} Φ₁` (`absMulHeight_le_of_mul_eq`).

This is part of milestone Q3.5 of `QuantitativeSubspace/README.md`.
-/



open Module Finset Matrix

namespace Matrix

variable {K : Type*} [Field K] {n k : ℕ}

/-- A matrix with independent columns has an invertible square submatrix of full size. -/
theorem exists_submatrix_det_ne_zero (M : Matrix (Fin n) (Fin k) K)
    (hM : Function.Injective M.mulVec) : ∃ σ : Fin k ↪ Fin n, (M.submatrix σ id).det ≠ 0 := by
  classical
  have hrank : M.rank = k := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hM, Module.finrank_fin_fun]
  have htop : Submodule.span K (Set.range M.row) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← rank_eq_finrank_span_row, hrank, Module.finrank_fin_fun]
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent K (Set.range M.row)
  have : Finite b := hli.finite
  have : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = k := by
    have h := (linearIndependent_iff_card_eq_finrank_span (b := (Subtype.val : b → _))).1 hli
    rw [Set.finrank, Subtype.range_coe, hspan, htop, finrank_top, Module.finrank_fin_fun] at h
    exact h
  choose f hf using fun x : b ↦ hb x.2
  have hfinj : Function.Injective f := fun x y hxy ↦ Subtype.ext <| by
    rw [← hf x, ← hf y, hxy]
  set e := Fintype.equivFinOfCardEq hcard
  refine ⟨e.symm.toEmbedding.trans ⟨f, hfinj⟩, ?_⟩
  have hrows : (M.submatrix (e.symm.toEmbedding.trans ⟨f, hfinj⟩) id).row =
      Subtype.val ∘ e.symm := by
    funext s
    exact hf (e.symm s)
  have hli' : LinearIndependent K (M.submatrix (e.symm.toEmbedding.trans ⟨f, hfinj⟩) id).row := by
    rw [hrows]
    exact hli.comp _ e.symm.injective
  exact (isUnit_iff_isUnit_det _).1 (linearIndependent_row_iff_isUnit.1 hli') |>.ne_zero

open Classical in
/-- **A basis of least weight among the rows**: `k` rows of `M` forming an invertible matrix with
the least `Σ c` (EF13's `I_v(T)`), or `σ₀` if there are none. -/
noncomputable def selectRows (M : Matrix (Fin n) (Fin k) K) (c : Fin n → ℝ)
    (σ₀ : Fin k ↪ Fin n) : Fin k ↪ Fin n :=
  if h : ∃ σ : Fin k ↪ Fin n, (M.submatrix σ id).det ≠ 0 then
    (exists_min_image (univ.filter fun σ : Fin k ↪ Fin n ↦ (M.submatrix σ id).det ≠ 0)
      (fun σ ↦ ∑ s, c (σ s)) (by obtain ⟨σ, hσ⟩ := h; exact ⟨σ, by simpa using hσ⟩)).choose
  else σ₀

variable (M : Matrix (Fin n) (Fin k) K) (c : Fin n → ℝ) (σ₀ : Fin k ↪ Fin n)

theorem selectRows_det_ne_zero (h : ∃ σ : Fin k ↪ Fin n, (M.submatrix σ id).det ≠ 0) :
    (M.submatrix (selectRows M c σ₀) id).det ≠ 0 := by
  classical
  rw [selectRows, dite_eq_left_of_eq_true (eq_true h)]
  have := (exists_min_image (univ.filter fun σ : Fin k ↪ Fin n ↦ (M.submatrix σ id).det ≠ 0)
    (fun σ ↦ ∑ s, c (σ s)) (by obtain ⟨σ, hσ⟩ := h; exact ⟨σ, by simpa using hσ⟩)).choose_spec.1
  simpa using this

theorem sum_selectRows_le (h : ∃ σ : Fin k ↪ Fin n, (M.submatrix σ id).det ≠ 0)
    (τ : Fin k ↪ Fin n) (hτ : (M.submatrix τ id).det ≠ 0) :
    ∑ s, c (selectRows M c σ₀ s) ≤ ∑ s, c (τ s) := by
  classical
  rw [selectRows, dite_eq_left_of_eq_true (eq_true h)]
  exact (exists_min_image (univ.filter fun σ : Fin k ↪ Fin n ↦ (M.submatrix σ id).det ≠ 0)
    (fun σ ↦ ∑ s, c (σ s)) (by obtain ⟨σ, hσ⟩ := h; exact ⟨σ, by simpa using hσ⟩)).choose_spec.2
    τ (by simpa using hτ)

/-- **The exchange property** of a basis of least weight among the rows: in
`row i = Σ_s α_is (row σ(s))`, `α = M (M_σ)⁻¹`, only rows with `c_{σ s} ≤ c_i` occur. -/
theorem le_of_mul_inv_ne_zero {σ : Fin k ↪ Fin n} (hσ : (M.submatrix σ id).det ≠ 0)
    (hmin : ∀ τ : Fin k ↪ Fin n, (M.submatrix τ id).det ≠ 0 → ∑ s, c (σ s) ≤ ∑ s, c (τ s))
    {i : Fin n} {s : Fin k} (h : (M * (M.submatrix σ id)⁻¹) i s ≠ 0) : c (σ s) ≤ c i := by
  classical
  set Mσ := M.submatrix σ id
  set α := M * Mσ⁻¹
  have hM : M = α * Mσ := by
    rw [nonsing_inv_mul_cancel_right _ _ (Ne.isUnit hσ)]
  have hrow : M i = ∑ t, α i t • Mσ t := by
    funext j
    conv_lhs => rw [hM]
    simp [Matrix.mul_apply, Finset.sum_apply]
  have hdet : (Mσ.updateRow s (M i)).det = α i s * Mσ.det := by
    rw [hrow, det_updateRow_sum, smul_eq_mul]
  have hdet0 : (Mσ.updateRow s (M i)).det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero h hσ
  by_cases hi : i ∈ Set.range σ
  · obtain ⟨s', rfl⟩ := hi
    by_cases hss : s' = s
    · rw [hss]
    · exfalso
      refine hdet0 (det_zero_of_row_eq (Ne.symm hss) ?_)
      rw [updateRow_self, updateRow_ne hss]
      rfl
  · have hinj : Function.Injective (Function.update σ s i) := by
      intro x y hxy
      by_cases hx : x = s <;> by_cases hy : y = s
      · rw [hx, hy]
      · simp only [hx, Function.update_self, Function.update_of_ne hy] at hxy
        exact (hi ⟨y, hxy.symm⟩).elim
      · simp only [hy, Function.update_self, Function.update_of_ne hx] at hxy
        exact (hi ⟨x, hxy⟩).elim
      · simp only [Function.update_of_ne hx, Function.update_of_ne hy] at hxy
        exact σ.injective hxy
    set τ : Fin k ↪ Fin n := ⟨Function.update σ s i, hinj⟩
    have hτ : M.submatrix τ id = Mσ.updateRow s (M i) := by
      ext t j
      by_cases ht : t = s
      · subst ht
        simp [τ]
      · simp [τ, ht, Mσ]
    have := hmin τ (hτ ▸ hdet0)
    have hsum : ∑ t, c (τ t) = c i + ∑ t ∈ univ \ {s}, c (σ t) := by
      change ∑ t, (c ∘ Function.update σ s i) t = _
      rw [Function.comp_update, sum_update_of_mem (mem_univ s)]
      rfl
    have hsum' : ∑ t, c (σ t) = c (σ s) + ∑ t ∈ univ \ {s}, c (σ t) := by
      rw [← sum_sdiff (singleton_subset_iff.2 (mem_univ s)), sum_singleton, add_comm]
    linarith

end Matrix

namespace NumberField

/-- **A splitting of `Kⁿ`**: an invertible `n × (k + m)` matrix `P` over `K` with inverse `Q`.
Its first `k` columns `φ'` span a subspace `T` of `Ωⁿ`, and the last `m` rows `φ''` of `Q` cut
it out. -/
structure Splitting (K : Type*) [Field K] (n k m : ℕ) where
  /-- The matrix. -/
  P : Matrix (Fin n) (Fin k ⊕ Fin m) K
  /-- Its inverse. -/
  Q : Matrix (Fin k ⊕ Fin m) (Fin n) K
  P_mul_Q : P * Q = 1
  Q_mul_P : Q * P = 1
  card_eq : k + m = n

namespace Splitting

variable {K : Type*} [Field K] {n k m : ℕ} (S : Splitting K n k m)

/-- `φ'`: the first `k` columns. -/
def incl : Matrix (Fin n) (Fin k) K := S.P.submatrix id Sum.inl

/-- The last `m` columns. -/
def compl : Matrix (Fin n) (Fin m) K := S.P.submatrix id Sum.inr

/-- The first `k` rows of the inverse. -/
def coproj : Matrix (Fin k) (Fin n) K := S.Q.submatrix Sum.inl id

/-- `φ''`: the last `m` rows of the inverse. -/
def proj : Matrix (Fin m) (Fin n) K := S.Q.submatrix Sum.inr id

theorem coproj_mul_incl : S.coproj * S.incl = 1 := by
  ext i j
  have := congrFun (congrFun S.Q_mul_P (Sum.inl i)) (Sum.inl j)
  simpa [Matrix.mul_apply, Matrix.one_apply, coproj, incl] using this

theorem proj_mul_incl : S.proj * S.incl = 0 := by
  ext i j
  have := congrFun (congrFun S.Q_mul_P (Sum.inr i)) (Sum.inl j)
  simpa [Matrix.mul_apply, Matrix.one_apply, proj, incl] using this

theorem proj_mul_compl : S.proj * S.compl = 1 := by
  ext i j
  have := congrFun (congrFun S.Q_mul_P (Sum.inr i)) (Sum.inr j)
  simpa [Matrix.mul_apply, Matrix.one_apply, proj, compl] using this

theorem incl_mul_coproj_add : S.incl * S.coproj + S.compl * S.proj = 1 := by
  ext i j
  have := congrFun (congrFun S.P_mul_Q i) j
  simpa [Matrix.mul_apply, Fintype.sum_sum_type, incl, coproj, compl, proj] using this

/-! ### The construction at one place -/

/-- A default choice of `k` rows. -/
def defaultEmb : Fin k ↪ Fin n := Fin.castLEEmb (by have := S.card_eq; omega)

variable (A : Matrix (Fin n) (Fin n) K) (c : Fin n → ℝ)

/-- `I_v(T)`: the rows of `A φ'` selected by `Matrix.selectRows`. -/
noncomputable def sel : Fin k ↪ Fin n := (A * S.incl).selectRows c S.defaultEmb

/-- `L'^{(v)}`: the selected rows of `A φ'`. -/
noncomputable def restrictMat : Matrix (Fin k) (Fin k) K := (A * S.incl).submatrix (S.sel A c) id

/-- The coefficients `α`: row `i` of `A φ'` is `Σ_s α_is (row s of L'^{(v)})`. -/
noncomputable def coeffMat : Matrix (Fin n) (Fin k) K := (A * S.incl) * (S.restrictMat A c)⁻¹

/-- The rows not selected. -/
noncomputable def complSet : Finset (Fin n) := univ.filter (· ∉ Set.range (S.sel A c))

theorem card_complSet : #(S.complSet A c) = m := by
  classical
  have h := card_filter_add_card_filter_not (s := univ) (· ∈ Set.range (S.sel A c))
  have h1 : #(univ.filter (· ∈ Set.range (S.sel A c))) = k := by
    rw [show univ.filter (· ∈ Set.range (S.sel A c)) = univ.map (S.sel A c) by
      ext i; simp, card_map, card_univ, Fintype.card_fin]
  rw [h1, card_univ, Fintype.card_fin] at h
  have := S.card_eq
  simp only [complSet]
  omega

/-- The indices `i ∉ I_v(T)`, in increasing order. -/
noncomputable def compSel : Fin m ↪ Fin n :=
  ((S.complSet A c).orderEmbOfFin (S.card_complSet A c)).toEmbedding

theorem range_compSel : Set.range (S.compSel A c) = (Set.range (S.sel A c))ᶜ := by
  rw [compSel, RelEmbedding.coe_toEmbedding, range_orderEmbOfFin]
  ext i
  simp [complSet]

theorem sel_ne_compSel (s : Fin k) (t : Fin m) : S.sel A c s ≠ S.compSel A c t := by
  intro h
  have : S.compSel A c t ∈ Set.range (S.compSel A c) := ⟨t, rfl⟩
  rw [range_compSel] at this
  exact this ⟨s, h⟩

/-- The indices `Fin k ⊕ Fin m ≃ Fin n`: selected rows first. -/
noncomputable def selEquiv : Fin k ⊕ Fin m ≃ Fin n :=
  Equiv.ofBijective (Sum.elim (S.sel A c) (S.compSel A c)) <| by
    refine ⟨(S.sel A c).injective.sumElim (S.compSel A c).injective (S.sel_ne_compSel A c),
      fun i ↦ ?_⟩
    by_cases hi : i ∈ Set.range (S.sel A c)
    · obtain ⟨s, rfl⟩ := hi
      exact ⟨Sum.inl s, rfl⟩
    · obtain ⟨t, rfl⟩ : i ∈ Set.range (S.compSel A c) := by rw [range_compSel]; exact hi
      exact ⟨Sum.inr t, rfl⟩

@[simp] theorem selEquiv_inl (s : Fin k) : S.selEquiv A c (Sum.inl s) = S.sel A c s := rfl

@[simp] theorem selEquiv_inr (t : Fin m) : S.selEquiv A c (Sum.inr t) = S.compSel A c t := rfl

/-- `L''^{(v)}`: the forms `L_i - Σ_s α_is L_{σ s}`, `i ∉ I_v(T)`, which vanish on `T`, read on
`Ωⁿ / T` through `φ''`. -/
noncomputable def quotMat : Matrix (Fin m) (Fin m) K :=
  (A * S.compl).submatrix (S.compSel A c) id -
    (S.coeffMat A c).submatrix (S.compSel A c) id * (A * S.compl).submatrix (S.sel A c) id

variable {A}

theorem mulVec_inj (hA : A.det ≠ 0) : Function.Injective (A * S.incl).mulVec := by
  intro x y hxy
  have hA' : Function.Injective A.mulVec := Matrix.mulVec_injective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hA))
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hxy
  have h := congrArg S.coproj.mulVec (hA' hxy)
  simpa [Matrix.mulVec_mulVec, coproj_mul_incl] using h

theorem exists_det_ne_zero (hA : A.det ≠ 0) :
    ∃ σ : Fin k ↪ Fin n, ((A * S.incl).submatrix σ id).det ≠ 0 :=
  Matrix.exists_submatrix_det_ne_zero _ (S.mulVec_inj hA)

theorem restrictMat_det_ne_zero (hA : A.det ≠ 0) : (S.restrictMat A c).det ≠ 0 :=
  Matrix.selectRows_det_ne_zero _ c _ (S.exists_det_ne_zero hA)

theorem mul_incl_eq (hA : A.det ≠ 0) : A * S.incl = S.coeffMat A c * S.restrictMat A c := by
  rw [coeffMat, Matrix.nonsing_inv_mul_cancel_right _ _
    (Ne.isUnit (S.restrictMat_det_ne_zero c hA))]

/-- **The exchange property**: `α_is ≠ 0` only if `c_{σ s} ≤ c_i`. -/
theorem le_of_coeffMat_ne_zero (hA : A.det ≠ 0) {i : Fin n} {s : Fin k}
    (h : S.coeffMat A c i s ≠ 0) : c (S.sel A c s) ≤ c i :=
  Matrix.le_of_mul_inv_ne_zero _ c (S.restrictMat_det_ne_zero c hA)
    (fun τ hτ ↦ Matrix.sum_selectRows_le _ c _ (S.exists_det_ne_zero hA) τ hτ) h

theorem submatrix_mul_left {l l' o p : Type*} [Fintype o] (M : Matrix l o K) (N : Matrix o p K)
    (f : l' → l) : (M * N).submatrix f id = M.submatrix f id * N := by
  ext
  rfl

/-- `L'' φ'' = (L_i - Σ_s α_is L_{σ s})_{i ∉ I_v(T)}`. -/
theorem quotMat_mul_proj (hA : A.det ≠ 0) :
    S.quotMat A c * S.proj = A.submatrix (S.compSel A c) id -
      (S.coeffMat A c).submatrix (S.compSel A c) id * A.submatrix (S.sel A c) id := by
  have hA1 : A = A * S.incl * S.coproj + A * S.compl * S.proj := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, incl_mul_coproj_add,
      Matrix.mul_one]
  have hsub : ∀ {p : ℕ} (f : Fin p → Fin n), A.submatrix f id =
      (A * S.incl).submatrix f id * S.coproj + (A * S.compl).submatrix f id * S.proj := by
    intro p f
    conv_lhs => rw [hA1]
    ext i j
    rfl
  have hτ : (A * S.incl).submatrix (S.compSel A c) id =
      (S.coeffMat A c).submatrix (S.compSel A c) id * S.restrictMat A c := by
    rw [S.mul_incl_eq c hA, submatrix_mul_left]
  rw [hsub, hsub, hτ, quotMat]
  change _ = _ * S.restrictMat A c * S.coproj + _ - _ * (S.restrictMat A c * S.coproj + _)
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

theorem quotMat_det_ne_zero (hA : A.det ≠ 0) : (S.quotMat A c).det ≠ 0 := by
  classical
  set e := S.selEquiv A c
  set R := S.restrictMat A c
  have hR := S.restrictMat_det_ne_zero c hA
  let : Invertible R := Matrix.invertibleOfIsUnitDet _ (Ne.isUnit hR)
  set B := (A * S.P).submatrix e id
  have hB : B = Matrix.fromBlocks R ((A * S.compl).submatrix (S.sel A c) id)
      ((A * S.incl).submatrix (S.compSel A c) id) ((A * S.compl).submatrix (S.compSel A c) id) := by
    ext (i | i) (j | j) <;> rfl
  have hPdet : (S.P.submatrix e id).det ≠ 0 := by
    have h : S.P.submatrix e id * S.Q.submatrix id e = 1 := by
      have h' := Matrix.submatrix_mul_equiv S.P S.Q e (Equiv.refl _) e
      simp only [Equiv.coe_refl] at h'
      rw [h', S.P_mul_Q, Matrix.submatrix_one_equiv]
    intro h0
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hBdet : B.det ≠ 0 := by
    have : B = A.submatrix e e * S.P.submatrix e id := by
      rw [Matrix.submatrix_mul_equiv]
    rw [this, Matrix.det_mul, Matrix.det_submatrix_equiv_self]
    exact mul_ne_zero hA hPdet
  have hC : (A * S.incl).submatrix (S.compSel A c) id * ⅟R =
      (S.coeffMat A c).submatrix (S.compSel A c) id := by
    rw [S.mul_incl_eq c hA, submatrix_mul_left, Matrix.invOf_eq_nonsing_inv, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (Ne.isUnit hR), Matrix.mul_one]
  rw [hB, Matrix.det_fromBlocks₁₁, hC] at hBdet
  exact right_ne_zero_of_mul hBdet

/-! ### The maps over `Ω` -/

variable (Ω : Type*) [Field Ω] [Algebra K Ω]

/-- `φ' : Ω^k → Ωⁿ`. -/
noncomputable def inclLin : (Fin k → Ω) →ₗ[Ω] (Fin n → Ω) :=
  (S.incl.map (algebraMap K Ω)).mulVecLin

/-- `φ'' : Ωⁿ → Ω^m`. -/
noncomputable def projLin : (Fin n → Ω) →ₗ[Ω] (Fin m → Ω) :=
  (S.proj.map (algebraMap K Ω)).mulVecLin

theorem inclLin_apply (x : Fin k → Ω) : S.inclLin Ω x = S.incl.map (algebraMap K Ω) *ᵥ x := rfl

theorem projLin_apply (x : Fin n → Ω) : S.projLin Ω x = S.proj.map (algebraMap K Ω) *ᵥ x := rfl

theorem coproj_inclLin (x : Fin k → Ω) : S.coproj.map (algebraMap K Ω) *ᵥ S.inclLin Ω x = x := by
  rw [inclLin_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul, coproj_mul_incl, Matrix.map_one _
    (map_zero _) (map_one _), Matrix.one_mulVec]

theorem inclLin_injective : Function.Injective (S.inclLin Ω) := fun x y h ↦ by
  rw [← S.coproj_inclLin Ω x, h, S.coproj_inclLin]

theorem projLin_compl (x : Fin m → Ω) : S.projLin Ω (S.compl.map (algebraMap K Ω) *ᵥ x) = x := by
  rw [projLin_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul, proj_mul_compl, Matrix.map_one _
    (map_zero _) (map_one _), Matrix.one_mulVec]

theorem projLin_surjective : Function.Surjective (S.projLin Ω) := fun x ↦ ⟨_, S.projLin_compl Ω x⟩

theorem eq_inclLin_add (x : Fin n → Ω) : x = S.inclLin Ω (S.coproj.map (algebraMap K Ω) *ᵥ x) +
    S.compl.map (algebraMap K Ω) *ᵥ S.projLin Ω x := by
  rw [inclLin_apply, projLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec,
    ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _), incl_mul_coproj_add,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

/-- `T = φ'(Ω^k) = ker φ''`. -/
theorem ker_projLin : LinearMap.ker (S.projLin Ω) = LinearMap.range (S.inclLin Ω) := by
  ext x
  constructor
  · intro hx
    rw [LinearMap.mem_ker] at hx
    refine ⟨S.coproj.map (algebraMap K Ω) *ᵥ x, ?_⟩
    conv_rhs => rw [S.eq_inclLin_add Ω x, hx, Matrix.mulVec_zero, add_zero]
  · rintro ⟨y, rfl⟩
    rw [LinearMap.mem_ker, projLin_apply, inclLin_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul,
      proj_mul_incl, Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec]

theorem finrank_ker_projLin : finrank Ω (LinearMap.ker (S.projLin Ω)) = k := by
  rw [ker_projLin, LinearMap.finrank_range_of_inj (S.inclLin_injective Ω), Module.finrank_fin_fun]

end Splitting

/-! ### Rows of a matrix as forms -/

/-- The rows of a (rectangular) matrix over `K` as linear forms on `Ω^κ`. -/
noncomputable def rowForms {K : Type*} [Field K] {ι κ : Type*} [Fintype κ] {Ω : Type*} [Field Ω]
    [Algebra K Ω] (M : Matrix ι κ K) (i : ι) : Module.Dual Ω (κ → Ω) :=
  (LinearMap.proj i).comp (M.map (algebraMap K Ω)).mulVecLin

theorem rowForms_apply {K : Type*} [Field K] {ι κ : Type*} [Fintype κ] {Ω : Type*} [Field Ω]
    [Algebra K Ω] (M : Matrix ι κ K) (i : ι) (x : κ → Ω) :
    rowForms (Ω := Ω) M i x = (M.map (algebraMap K Ω) *ᵥ x) i := rfl

/-- A combination with coefficients supported on `S` lies in the span of the image of `S`. -/
theorem mem_span_of_eq_sum {R M ι : Type*} [Field R] [AddCommGroup M] [Module R M] [Fintype ι]
    {f : M} {g : ι → M} {a : ι → R} {S : Set ι} (hf : f = ∑ i, a i • g i)
    (ha : ∀ i, a i ≠ 0 → i ∈ S) : f ∈ Submodule.span R (g '' S) := by
  rw [hf]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hi : a i = 0
  · rw [hi, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ha i hi, rfl⟩)

/-! ### The local weights (EF13 Lemma 16.2, at one place) -/

namespace Splitting

variable {K : Type*} [Field K] {n k m : ℕ} (S : Splitting K n k m) {A : Matrix (Fin n) (Fin n) K}
  (c : Fin n → ℝ) {Ω : Type*} [Field Ω] [Algebra K Ω]

theorem rowForms_eq_sum (hA : A.det ≠ 0) (i : Fin n) :
    rowForms (Ω := Ω) (A * S.incl) i =
      ∑ s, algebraMap K Ω (S.coeffMat A c i s) • rowForms (S.restrictMat A c) s := by
  refine LinearMap.ext fun x ↦ ?_
  rw [rowForms_apply, S.mul_incl_eq c hA, Matrix.map_mul, ← Matrix.mulVec_mulVec]
  simp [rowForms_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Algebra.smul_def]

/-- **EF13 Lemma 16.2 (i), locally**: `w_{L'^{(v)}, c'}(U) = w_{L^{(v)}, c}(φ' U)`. -/
theorem formWeight_restrictMat (hA : A.det ≠ 0) (U : Submodule Ω (Fin k → Ω)) :
    Submodule.formWeight (FormSystem.matrixForms (S.restrictMat A c)) (c ∘ S.sel A c) U =
      Submodule.formWeight (FormSystem.matrixForms A) c (U.map (S.inclLin Ω)) := by
  rw [Submodule.formWeight_map _ _ _ (S.inclLin_injective Ω)]
  have hcomp : (fun i ↦ (FormSystem.matrixForms (Ω := Ω) A i).comp (S.inclLin Ω)) =
      rowForms (A * S.incl) := by
    funext i
    refine LinearMap.ext fun x ↦ ?_
    simp [FormSystem.matrixForms_apply, rowForms_apply, Splitting.inclLin_apply, Matrix.map_mul,
      Matrix.mulVec_mulVec]
  have hsel : rowForms (Ω := Ω) (A * S.incl) ∘ S.sel A c =
      FormSystem.matrixForms (S.restrictMat A c) := by
    funext s
    rfl
  rw [hcomp, ← hsel]
  refine Submodule.formWeight_comp_embedding _ _ ?_ _ (fun i ↦ ?_) U
  · refine eq_bot_iff.2 fun x hx ↦ ?_
    rw [← FormSystem.iInf_ker_matrixForms (S.restrictMat_det_ne_zero c hA)]
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢
    exact fun s ↦ hx (S.sel A c s)
  · rw [Function.comp_def]
    exact mem_span_of_eq_sum (S.rowForms_eq_sum c hA i) fun s hs ↦
      S.le_of_coeffMat_ne_zero c hA fun h ↦ hs (by rw [h, map_zero])

omit S in
theorem linearIndependent_matrixForms {B : Matrix (Fin k) (Fin k) K} (hB : B.det ≠ 0) :
    LinearIndependent Ω (FormSystem.matrixForms (Ω := Ω) B) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hB' : IsUnit (B.map (algebraMap K Ω)) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have := (algebraMap K Ω).map_det B
    rw [RingHom.mapMatrix_apply] at this
    rw [← this]
    exact ((map_ne_zero _).2 hB).isUnit
  have hv : g ᵥ* B.map (algebraMap K Ω) = 0 := by
    funext j
    have := LinearMap.congr_fun hg (Pi.single j 1)
    simpa [FormSystem.matrixForms_apply, Matrix.mulVec, dotProduct, Matrix.vecMul,
      Pi.single_apply, mul_comm] using this
  have hinj := Matrix.vecMul_injective_iff_isUnit.2 hB'
  have := hinj (hv.trans (Matrix.zero_vecMul _).symm)
  exact fun s ↦ congrFun this s

/-- `L''^{(v)} φ''` as forms: `L_{τ t} - Σ_s α_{τ t, s} L_{σ s}`. -/
theorem matrixForms_quotMat_comp (hA : A.det ≠ 0) (t : Fin m) :
    (FormSystem.matrixForms (Ω := Ω) (S.quotMat A c) t).comp (S.projLin Ω) =
      FormSystem.matrixForms A (S.compSel A c t) - ∑ s, algebraMap K Ω
        (S.coeffMat A c (S.compSel A c t) s) • FormSystem.matrixForms A (S.sel A c s) := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, FormSystem.matrixForms_apply, projLin_apply, Matrix.mulVec_mulVec,
    ← Matrix.map_mul, S.quotMat_mul_proj c hA]
  simp only [FormSystem.matrixForms_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Matrix.sub_apply, Matrix.submatrix_apply, Matrix.mul_apply, LinearMap.sub_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, Algebra.smul_def, map_sub,
    map_sum, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, id,
    mul_assoc,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [Finset.sum_comm]

/-- **EF13 Lemma 16.2 (ii), locally**:
`w_{L^{(v)}, c}(φ''⁻¹ U) = Σ_{i ∈ I_v(T)} c_i + w_{L''^{(v)}, c''}(U)`. -/
theorem formWeight_quotMat (hA : A.det ≠ 0) (U : Submodule Ω (Fin m → Ω)) :
    Submodule.formWeight (FormSystem.matrixForms A) c (U.comap (S.projLin Ω)) =
      ∑ s, c (S.sel A c s) +
        Submodule.formWeight (FormSystem.matrixForms (S.quotMat A c)) (c ∘ S.compSel A c) U := by
  classical
  set e := S.selEquiv A c
  set ℓ : Fin n → Module.Dual Ω (Fin n → Ω) := FormSystem.matrixForms A
  set F : Fin k ⊕ Fin m → Module.Dual Ω (Fin n → Ω) := Sum.elim (fun s ↦ ℓ (S.sel A c s))
    fun t ↦ (FormSystem.matrixForms (S.quotMat A c) t).comp (S.projLin Ω)
  have hℓ : ⨅ i, LinearMap.ker (ℓ i) = ⊥ := FormSystem.iInf_ker_matrixForms hA
  have hℓe : ⨅ y, LinearMap.ker ((ℓ ∘ e) y) = ⊥ := by
    refine eq_bot_iff.2 fun x hx ↦ ?_
    rw [← hℓ]
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, Function.comp_apply] at hx ⊢
    exact fun i ↦ by simpa using hx (e.symm i)
  have hsum : ∀ t, ∑ s, algebraMap K Ω (S.coeffMat A c (S.compSel A c t) s) • ℓ (S.sel A c s) ∈
      Submodule.span Ω ((ℓ ∘ e) '' {z | (c ∘ e) z ≤ (c ∘ e) (Sum.inr t)}) := fun t ↦ by
    refine Submodule.span_mono ?_ (mem_span_of_eq_sum (S := {s | c (S.sel A c s) ≤
      c (S.compSel A c t)}) (g := fun s ↦ (ℓ ∘ e) (Sum.inl s)) rfl fun s hs ↦
        S.le_of_coeffMat_ne_zero c hA fun h ↦ hs (by rw [h, map_zero]))
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨Sum.inl s, hs, rfl⟩
  have hsum' : ∀ t, ∑ s, algebraMap K Ω (S.coeffMat A c (S.compSel A c t) s) • ℓ (S.sel A c s) ∈
      Submodule.span Ω (F '' {z | (c ∘ e) z ≤ (c ∘ e) (Sum.inr t)}) := fun t ↦ by
    refine Submodule.span_mono ?_ (mem_span_of_eq_sum (S := {s | c (S.sel A c s) ≤
      c (S.compSel A c t)}) (g := fun s ↦ F (Sum.inl s)) rfl fun s hs ↦
        S.le_of_coeffMat_ne_zero c hA fun h ↦ hs (by rw [h, map_zero]))
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨Sum.inl s, hs, rfl⟩
  have h₁ : ∀ y, F y ∈ Submodule.span Ω ((ℓ ∘ e) '' {z | (c ∘ e) z ≤ (c ∘ e) y}) := by
    rintro (s | t)
    · exact Submodule.subset_span ⟨Sum.inl s, le_refl ((c ∘ e) (Sum.inl s)), rfl⟩
    · change (FormSystem.matrixForms (S.quotMat A c) t).comp (S.projLin Ω) ∈ _
      rw [S.matrixForms_quotMat_comp c hA]
      exact Submodule.sub_mem _
        (Submodule.subset_span ⟨Sum.inr t, le_refl ((c ∘ e) (Sum.inr t)), rfl⟩) (hsum t)
  have h₂ : ∀ y, (ℓ ∘ e) y ∈ Submodule.span Ω (F '' {z | (c ∘ e) z ≤ (c ∘ e) y}) := by
    rintro (s | t)
    · exact Submodule.subset_span ⟨Sum.inl s, le_refl ((c ∘ e) (Sum.inl s)), rfl⟩
    · have : (ℓ ∘ e) (Sum.inr t) = F (Sum.inr t) + ∑ s, algebraMap K Ω
          (S.coeffMat A c (S.compSel A c t) s) • ℓ (S.sel A c s) := by
        change ℓ (S.compSel A c t) = (FormSystem.matrixForms (S.quotMat A c) t).comp
          (S.projLin Ω) + _
        rw [S.matrixForms_quotMat_comp c hA, sub_add_cancel]
      rw [this]
      exact Submodule.add_mem _
        (Submodule.subset_span ⟨Sum.inr t, le_refl ((c ∘ e) (Sum.inr t)), rfl⟩) (hsum' t)
  have hF : ⨅ y, LinearMap.ker (F y) = ⊥ := by
    refine eq_bot_iff.2 fun x hx ↦ ?_
    rw [← hℓe]
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢
    exact fun y ↦ Submodule.apply_eq_zero_of_mem_span (h₂ y) (by rintro _ ⟨z, -, rfl⟩; exact hx z)
  -- The selected forms restrict to a basis of the dual of `T`.
  set ψ : (Fin k → Ω) →ₗ[Ω] LinearMap.ker (S.projLin Ω) := (S.inclLin Ω).codRestrict _
    fun y ↦ by rw [ker_projLin]; exact ⟨y, rfl⟩
  have hψ : ∀ s, ψ.dualMap ((F (Sum.inl s)).domRestrict (LinearMap.ker (S.projLin Ω))) =
      FormSystem.matrixForms (S.restrictMat A c) s := fun s ↦ by
    refine LinearMap.ext fun y ↦ ?_
    simp [ψ, F, ℓ, FormSystem.matrixForms_apply, inclLin_apply, Matrix.mulVec_mulVec,
      ← Matrix.map_mul]
    rfl
  have hI : LinearIndepOn Ω (fun y ↦ (F y).domRestrict (LinearMap.ker (S.projLin Ω)))
      ↑(univ.map (Function.Embedding.inl : Fin k ↪ Fin k ⊕ Fin m)) := by
    rw [coe_map, coe_univ]
    refine LinearIndepOn.image_of_comp Sum.inl _ (linearIndepOn_univ_iff.2 ?_)
    refine LinearIndependent.of_comp ψ.dualMap ?_
    have : ψ.dualMap ∘ ((fun y ↦ (F y).domRestrict (LinearMap.ker (S.projLin Ω))) ∘ Sum.inl) =
        FormSystem.matrixForms (S.restrictMat A c) := funext hψ
    rw [this]
    exact linearIndependent_matrixForms (S.restrictMat_det_ne_zero c hA)
  have hcomap := Submodule.formWeight_comap F (c ∘ e) (S.projLin Ω) U hF (S.projLin_surjective Ω)
    (univ.map Function.Embedding.inl) hI (by rw [card_map, card_univ, Fintype.card_fin,
      finrank_ker_projLin]) Function.Embedding.inr
    (by rintro (s | t) <;> simp) (FormSystem.matrixForms (S.quotMat A c)) (fun t ↦ rfl)
    (FormSystem.iInf_ker_matrixForms (S.quotMat_det_ne_zero c hA))
  have h1 := (Submodule.formWeight_comp_embedding ℓ c hℓ e.toEmbedding
    (fun i ↦ Submodule.subset_span ⟨e.symm i, by simp, by simp⟩) (U.comap (S.projLin Ω))).symm
  have h2 := Submodule.formWeight_eq_of_mem_span (ℓ ∘ e) (c ∘ e) F hℓe h₁ h₂
    (U.comap (S.projLin Ω))
  rw [h1]
  change Submodule.formWeight (ℓ ∘ e) (c ∘ e) _ = _
  rw [← h2, hcomap, sum_map]
  rfl

theorem formWeight_quotMat_ker (hA : A.det ≠ 0) :
    Submodule.formWeight (FormSystem.matrixForms A) c (LinearMap.ker (S.projLin Ω)) =
      ∑ s, c (S.sel A c s) := by
  have := S.formWeight_quotMat c hA (⊥ : Submodule Ω (Fin m → Ω))
  rwa [Submodule.comap_bot, Submodule.formWeight_bot, add_zero] at this

end Splitting

namespace Splitting

variable {K : Type*} [Field K] {n k m : ℕ} (S : Splitting K n k m)

/-- The rows `σ` of the identity matrix. -/
def selMat {p : ℕ} (σ : Fin p ↪ Fin n) : Matrix (Fin p) (Fin n) K :=
  (1 : Matrix (Fin n) (Fin n) K).submatrix σ id

theorem selMat_mul {p : ℕ} (σ : Fin p ↪ Fin n) {κ : Type*} (M : Matrix (Fin n) κ K) :
    selMat σ * M = M.submatrix σ id := by
  rw [selMat, ← submatrix_mul_left, Matrix.one_mul]

theorem le_of_selMat_ne_zero {p : ℕ} {σ : Fin p ↪ Fin n} {s : Fin p} {i : Fin n}
    (h : selMat (K := K) σ s i ≠ 0) : σ s = i := by
  by_contra hne
  exact h (Matrix.one_apply_ne hne)

variable (A : Matrix (Fin n) (Fin n) K) (c : Fin n → ℝ)

/-- The matrix `M` with `L'' φ'' = M L`: rows `e_{τ t} - Σ_s α_{τ t, s} e_{σ s}`. -/
noncomputable def quotCoeff : Matrix (Fin m) (Fin n) K :=
  selMat (S.compSel A c) - (S.coeffMat A c).submatrix (S.compSel A c) id * selMat (S.sel A c)

variable {A}

theorem quotCoeff_mul (hA : A.det ≠ 0) : S.quotCoeff A c * A = S.quotMat A c * S.proj := by
  rw [S.quotMat_mul_proj c hA, quotCoeff, Matrix.sub_mul, Matrix.mul_assoc, selMat_mul,
    selMat_mul]

theorem le_of_quotCoeff_ne_zero (hA : A.det ≠ 0) {t : Fin m} {i : Fin n}
    (h : S.quotCoeff A c t i ≠ 0) : c i ≤ c (S.compSel A c t) := by
  classical
  by_cases hi : i = S.compSel A c t
  · rw [hi]
  have h0 : selMat (K := K) (S.compSel A c) t i = 0 := by
    exact Matrix.one_apply_ne (Ne.symm hi)
  rw [quotCoeff, Matrix.sub_apply, h0, zero_sub, neg_ne_zero, Matrix.mul_apply] at h
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hσ := le_of_selMat_ne_zero (right_ne_zero_of_mul hs)
  rw [← hσ]
  exact S.le_of_coeffMat_ne_zero c hA (left_ne_zero_of_mul hs)

end Splitting

namespace Splitting

variable {K : Type*} [Field K] {n : ℕ} {Ω : Type*} [Field Ω] [Algebra K Ω]

theorem _root_.Module.Basis.sumExtend_inl {V ι : Type*} [AddCommGroup V] [Module K V]
    {v : ι → V} (hs : LinearIndependent K v) (i : ι) : Basis.sumExtend hs (Sum.inl i) = v i := by
  simp only [Basis.sumExtend, Basis.extend, Basis.reindex_apply, Basis.mk_apply]
  rfl

/-- **A splitting adapted to a subspace defined over `K`**: `φ'(Ω^k) = T`, `k = dim T`. -/
theorem exists_range_inclLin {T : Submodule Ω (Fin n → Ω)} (hT : T.IsDefinedOver K) :
    ∃ S : Splitting K n (finrank Ω T) (n - finrank Ω T), LinearMap.range (S.inclLin Ω) = T := by
  classical
  set k := finrank Ω T
  obtain ⟨s, hs⟩ := hT
  set ι : (Fin n → K) → Fin n → Ω := fun y ↦ algebraMap K Ω ∘ y
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent Ω (ι '' s)
  have : Finite b := hli.finite
  have : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = k := by
    have h := (linearIndependent_iff_card_eq_finrank_span (b := (Subtype.val : b → _))).1 hli
    rw [Set.finrank, Subtype.range_coe, hspan, hs] at h
    exact h
  choose g hgs hg using fun x : b ↦ hb x.2
  set e := Fintype.equivFinOfCardEq hcard
  set u : Fin k → Fin n → K := fun i ↦ g (e.symm i)
  have hιu : ι ∘ u = Subtype.val ∘ e.symm := funext fun i ↦ hg (e.symm i)
  have hliΩ : LinearIndependent Ω (ι ∘ u) := by
    rw [hιu]
    exact hli.comp _ e.symm.injective
  have hu : LinearIndependent K u := by
    rw [Fintype.linearIndependent_iff] at hliΩ ⊢
    intro a ha i
    have h0 : ∑ i, algebraMap K Ω (a i) • (ι ∘ u) i = 0 := by
      funext j
      have := congrFun ha j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, ι,
        Pi.zero_apply, ← map_mul, ← map_sum, this, map_zero]
    exact (map_eq_zero_iff _ (algebraMap K Ω).injective).1 (hliΩ _ h0 i)
  set bas := Basis.sumExtend hu
  have : Fintype (Basis.sumExtendIndex hu) := by
    have : Finite (Fin k ⊕ Basis.sumExtendIndex hu) := Module.Finite.finite_basis bas
    have : Finite (Basis.sumExtendIndex hu) :=
      Finite.of_injective (Sum.inr (α := Fin k)) Sum.inr_injective
    exact Fintype.ofFinite _
  have hkn : k ≤ n := by
    have := Submodule.finrank_le T
    rwa [Module.finrank_fin_fun] at this
  have hX : Fintype.card (Basis.sumExtendIndex hu) = n - k := by
    have := Module.finrank_eq_card_basis bas
    rw [Module.finrank_fin_fun, Fintype.card_sum, Fintype.card_fin] at this
    omega
  set bas' := bas.reindex (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFinOfCardEq hX))
  have hinl : ∀ i, bas' (Sum.inl i) = u i := fun i ↦ by
    simp [bas', Basis.reindex_apply, bas, Basis.sumExtend_inl]
  set P := (Pi.basisFun K (Fin n)).toMatrix bas'
  set Q := bas'.toMatrix (Pi.basisFun K (Fin n))
  let S : Splitting K n k (n - k) :=
    { P := P, Q := Q,
      P_mul_Q := Basis.toMatrix_mul_toMatrix_flip _ _,
      Q_mul_P := Basis.toMatrix_mul_toMatrix_flip _ _,
      card_eq := by omega }
  refine ⟨S, ?_⟩
  have hincl : ∀ y : Fin k → Ω, S.inclLin Ω y = ∑ i, y i • (ι ∘ u) i := fun y ↦ by
    funext j
    simp [S, inclLin_apply, incl, P, Matrix.mulVec, dotProduct, Basis.toMatrix_apply, hinl, ι,
      Finset.sum_apply, mul_comm]
  ext x
  rw [LinearMap.mem_range, ← hs, ← hspan]
  have : b = Set.range (ι ∘ u) := by
    rw [hιu, Set.range_comp, Set.range_eq_univ.2 e.symm.surjective, Set.image_univ,
      Subtype.range_coe]
  rw [this, Submodule.mem_span_range_iff_exists_fun]
  simp only [hincl]
end Splitting

/-! ### The induced systems -/

namespace FormSystem

variable {K : Type*} [Field K] [NumberField K] {n k m : ℕ} (S : Splitting K n k m)
  (L : FormSystem K (Fin n)) (c : FormExponent K (Fin n))

/-- The pairs `(L^{(v)}, c_v)` at the finite places are finitely many. -/
theorem finite_range_fin_exp : (Set.range fun v : FinitePlace K ↦ (L.fin v, c.fin v)).Finite := by
  refine (L.finite_range_fin.prod ((c.finite_setOf_fin_ne_zero.image c.fin).insert 0)).subset ?_
  rintro _ ⟨v, rfl⟩
  refine Set.mk_mem_prod ⟨v, rfl⟩ ?_
  by_cases h : c.fin v = 0
  · exact Or.inl h
  · exact Or.inr ⟨v, h, rfl⟩

/-- **The system `L'` induced on `T`** (EF13 (16.4)): at each place the forms
`L_i^{(v)} ∘ φ'`, `i ∈ I_v(T)`. -/
noncomputable def restrictSystem : FormSystem K (Fin k) where
  arch v := S.restrictMat (L.arch v) (c.arch v)
  arch_det_ne_zero v := S.restrictMat_det_ne_zero _ (L.arch_det_ne_zero v)
  fin v := S.restrictMat (L.fin v) (c.fin v)
  fin_det_ne_zero v := S.restrictMat_det_ne_zero _ (L.fin_det_ne_zero v)
  finite_range_fin := ((L.finite_range_fin_exp c).image fun p ↦ S.restrictMat p.1 p.2).subset <| by
    rintro _ ⟨v, rfl⟩
    exact ⟨_, ⟨v, rfl⟩, rfl⟩

/-- **The exponents `c'` induced on `T`** (EF13 (16.4)): `c_iv`, `i ∈ I_v(T)`. -/
noncomputable def restrictExp : FormExponent K (Fin k) where
  arch v := c.arch v ∘ S.sel (L.arch v) (c.arch v)
  fin v := c.fin v ∘ S.sel (L.fin v) (c.fin v)
  finite_setOf_fin_ne_zero := c.finite_setOf_fin_ne_zero.subset fun v hv h ↦ hv <| by
    funext s
    simp [h]

/-- **The system `L''` induced on `Ωⁿ / T`** (EF13 (16.5), (16.6)): at each place the forms
`L_i^{(v)} - Σ_{j ∈ I_v(T)} α_ijv L_j^{(v)}`, `i ∉ I_v(T)`, read through `φ''`. -/
noncomputable def quotSystem : FormSystem K (Fin m) where
  arch v := S.quotMat (L.arch v) (c.arch v)
  arch_det_ne_zero v := S.quotMat_det_ne_zero _ (L.arch_det_ne_zero v)
  fin v := S.quotMat (L.fin v) (c.fin v)
  fin_det_ne_zero v := S.quotMat_det_ne_zero _ (L.fin_det_ne_zero v)
  finite_range_fin := ((L.finite_range_fin_exp c).image fun p ↦ S.quotMat p.1 p.2).subset <| by
    rintro _ ⟨v, rfl⟩
    exact ⟨_, ⟨v, rfl⟩, rfl⟩

/-- **The exponents `c''` induced on `Ωⁿ / T`** (EF13 (16.6)): `c_iv`, `i ∉ I_v(T)`. -/
noncomputable def quotExp : FormExponent K (Fin m) where
  arch v := c.arch v ∘ S.compSel (L.arch v) (c.arch v)
  fin v := c.fin v ∘ S.compSel (L.fin v) (c.fin v)
  finite_setOf_fin_ne_zero := c.finite_setOf_fin_ne_zero.subset fun v hv h ↦ hv <| by
    funext s
    simp [h]

variable {Ω : Type*} [Field Ω] [Algebra K Ω]

/-- The weight as a finite sum over any set of finite places containing those with `c_v ≠ 0`. -/
theorem subspaceWeight_eq_sum_of_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : FormSystem K ι) (c : FormExponent K ι) (s : Finset (FinitePlace K))
    (hs : ∀ v, c.fin v ≠ 0 → v ∈ s) (U : Submodule Ω (ι → Ω)) :
    L.subspaceWeight c U = ∑ v, Submodule.formWeight (matrixForms (L.arch v)) (c.arch v) U +
      ∑ v ∈ s, Submodule.formWeight (matrixForms (L.fin v)) (c.fin v) U := by
  rw [subspaceWeight, finsum_eq_sum_of_support_subset]
  intro v hv
  refine hs v fun h ↦ hv ?_
  change Submodule.formWeight _ (c.fin v) U = 0
  rw [h]
  exact Submodule.formWeight_zero _ (iInf_ker_matrixForms (L.fin_det_ne_zero v)) U

/-- **EF13 Lemma 16.2 (i)**: `w_{L',c'}(U) = w_{L,c}(φ' U)`. -/
theorem subspaceWeight_restrictSystem (U : Submodule Ω (Fin k → Ω)) :
    (L.restrictSystem S c).subspaceWeight (L.restrictExp S c) U =
      L.subspaceWeight c (U.map (S.inclLin Ω)) := by
  simp only [subspaceWeight]
  congr 1
  · exact sum_congr rfl fun v _ ↦ S.formWeight_restrictMat _ (L.arch_det_ne_zero v) U
  · exact finsum_congr fun v ↦ S.formWeight_restrictMat _ (L.fin_det_ne_zero v) U

/-- **EF13 Lemma 16.2 (ii)**: `w_{L'',c''}(U) = w_{L,c}(φ''⁻¹ U) - w_{L,c}(T)`. -/
theorem subspaceWeight_quotSystem (U : Submodule Ω (Fin m → Ω)) :
    (L.quotSystem S c).subspaceWeight (L.quotExp S c) U =
      L.subspaceWeight c (U.comap (S.projLin Ω)) -
        L.subspaceWeight c (LinearMap.ker (S.projLin Ω)) := by
  set s := c.finite_setOf_fin_ne_zero.toFinset
  have hs : ∀ v, c.fin v ≠ 0 → v ∈ s := fun v hv ↦ by simpa [s] using hv
  have hs' : ∀ v, (L.quotExp S c).fin v ≠ 0 → v ∈ s := fun v hv ↦ hs v fun h ↦ hv <| by
    funext t
    simp [quotExp, h]
  rw [subspaceWeight_eq_sum_of_subset _ _ s hs', subspaceWeight_eq_sum_of_subset _ _ s hs,
    subspaceWeight_eq_sum_of_subset _ _ s hs]
  have ha : ∀ v, Submodule.formWeight (matrixForms ((L.quotSystem S c).arch v))
      ((L.quotExp S c).arch v) U =
      Submodule.formWeight (matrixForms (L.arch v)) (c.arch v) (U.comap (S.projLin Ω)) -
        Submodule.formWeight (matrixForms (L.arch v)) (c.arch v) (LinearMap.ker (S.projLin Ω)) :=
    fun v ↦ by
      rw [S.formWeight_quotMat _ (L.arch_det_ne_zero v), S.formWeight_quotMat_ker _
        (L.arch_det_ne_zero v), add_sub_cancel_left]
      rfl
  have hf : ∀ v, Submodule.formWeight (matrixForms ((L.quotSystem S c).fin v))
      ((L.quotExp S c).fin v) U =
      Submodule.formWeight (matrixForms (L.fin v)) (c.fin v) (U.comap (S.projLin Ω)) -
        Submodule.formWeight (matrixForms (L.fin v)) (c.fin v) (LinearMap.ker (S.projLin Ω)) :=
    fun v ↦ by
      rw [S.formWeight_quotMat _ (L.fin_det_ne_zero v), S.formWeight_quotMat_ker _
        (L.fin_det_ne_zero v), add_sub_cancel_left]
      rfl
  simp only [ha, hf, sum_sub_distrib]
  ring

/-! ### Comparing twisted heights through matrices -/

section Compare

variable {ι₀ ι₁ ι₂ : Type*} [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
  [DecidableEq ι₂] {L₁ : FormSystem K ι₁} {a₁ : FormWeight K ι₁} {L₂ : FormSystem K ι₂}
  {a₂ : FormWeight K ι₂} {Φ₁ : Matrix ι₁ ι₀ K} {Φ₂ : Matrix ι₂ ι₀ K}
  {Ma : InfinitePlace K → Matrix ι₂ ι₁ K} {Mf : FinitePlace K → Matrix ι₂ ι₁ K}
  {B : InfinitePlace K → ℝ} {B' : FinitePlace K → ℝ}
  (harch : ∀ v, L₂.arch v * Φ₂ = Ma v * (L₁.arch v * Φ₁))
  (hfin : ∀ v, L₂.fin v * Φ₂ = Mf v * (L₁.fin v * Φ₁))
  (harch_le : ∀ v i j, Ma v i j ≠ 0 → a₁.arch v j ≤ a₂.arch v i)
  (hfin_le : ∀ v i j, Mf v i j ≠ 0 → a₁.fin v j ≤ a₂.fin v i)
  (hB : ∀ v, 0 < B v) (hB' : ∀ v, 0 < B' v) (hMa : ∀ v i j, v (Ma v i j) ≤ B v)
  (hMf : ∀ v i j, v (Mf v i j) ≤ B' v) (hB'f : B'.HasFiniteMulSupport)
variable {E : Type*} [Field E] [NumberField E] [Algebra K E]

omit [NumberField E] in
include harch harch_le hB hMa in
theorem archFactor_le_of_mul_eq (w : InfinitePlace E) (x : ι₀ → E) :
    L₂.archFactor a₂ w (Φ₂.map (algebraMap K E) *ᵥ x) ≤
      Fintype.card ι₁ * B (w.comap (algebraMap K E)) *
        L₁.archFactor a₁ w (Φ₁.map (algebraMap K E) *ᵥ x) := by
  set v := w.comap (algebraMap K E)
  set y := (L₁.arch v).map (algebraMap K E) *ᵥ (Φ₁.map (algebraMap K E) *ᵥ x)
  have hy : (L₂.arch v).map (algebraMap K E) *ᵥ (Φ₂.map (algebraMap K E) *ᵥ x) =
      (Ma v).map (algebraMap K E) *ᵥ y := by
    simp only [y, Matrix.mulVec_mulVec, ← Matrix.map_mul, harch v]
  have hF := L₁.archFactor_nonneg a₁ w (Φ₁.map (algebraMap K E) *ᵥ x)
  have hyj : ∀ j, w (y j) ≤ a₁.arch v j * L₁.archFactor a₁ w (Φ₁.map (algebraMap K E) *ᵥ x) :=
    fun j ↦ by
      rw [← div_le_iff₀' (a₁.arch_pos v j)]
      exact Finite.le_ciSup_of_le (f := fun j ↦ w (y j) / a₁.arch v j) j le_rfl
  refine Real.iSup_le (fun i ↦ ?_) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB v).le) hF)
  change w (((L₂.arch v).map (algebraMap K E) *ᵥ (Φ₂.map (algebraMap K E) *ᵥ x)) i) /
    a₂.arch v i ≤ _
  rw [hy, div_le_iff₀ (a₂.arch_pos v i)]
  calc w (((Ma v).map (algebraMap K E) *ᵥ y) i)
      ≤ ∑ j, w ((Ma v).map (algebraMap K E) i j) * w (y j) := by
        simp only [Matrix.mulVec, dotProduct, ← map_mul]
        exact AbsoluteValue.sum_le _ _ _
    _ ≤ ∑ _j : ι₁, B v * (L₁.archFactor a₁ w (Φ₁.map (algebraMap K E) *ᵥ x) * a₂.arch v i) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Matrix.map_apply, ← InfinitePlace.comap_apply]
        by_cases hM : Ma v i j = 0
        · rw [hM, map_zero, zero_mul]
          exact mul_nonneg (hB v).le (mul_nonneg hF (a₂.arch_pos v i).le)
        · refine mul_le_mul (hMa v i j) ((hyj j).trans ?_) (apply_nonneg _ _) (hB v).le
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (harch_le v i j hM) hF
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

include hfin hfin_le hB' hMf in
theorem finFactor_le_of_mul_eq (w : FinitePlace E) (x : ι₀ → E) :
    L₂.finFactor a₂ w (Φ₂.map (algebraMap K E) *ᵥ x) ≤
      B' (w.under K) ^ w.localDegree K * L₁.finFactor a₁ w (Φ₁.map (algebraMap K E) *ᵥ x) := by
  set v := w.under K
  set e := w.localDegree K
  set y := (L₁.fin v).map (algebraMap K E) *ᵥ (Φ₁.map (algebraMap K E) *ᵥ x)
  have hy : (L₂.fin v).map (algebraMap K E) *ᵥ (Φ₂.map (algebraMap K E) *ᵥ x) =
      (Mf v).map (algebraMap K E) *ᵥ y := by
    simp only [y, Matrix.mulVec_mulVec, ← Matrix.map_mul, hfin v]
  have hF := L₁.finFactor_nonneg a₁ w (Φ₁.map (algebraMap K E) *ᵥ x)
  have hyj : ∀ j, w (y j) ≤ a₁.fin v j ^ e * L₁.finFactor a₁ w (Φ₁.map (algebraMap K E) *ᵥ x) :=
    fun j ↦ by
      rw [← div_le_iff₀' (pow_pos (a₁.fin_pos v j) e)]
      exact Finite.le_ciSup_of_le (f := fun j ↦ w (y j) / a₁.fin v j ^ e) j le_rfl
  have hna : IsNonarchimedean (w ·) := FinitePlace.add_le w
  refine Real.iSup_le (fun i ↦ ?_) (mul_nonneg (pow_nonneg (hB' v).le _) hF)
  change w (((L₂.fin v).map (algebraMap K E) *ᵥ (Φ₂.map (algebraMap K E) *ᵥ x)) i) /
    a₂.fin v i ^ e ≤ _
  rw [hy, div_le_iff₀ (pow_pos (a₂.fin_pos v i) e)]
  have hterm : ∀ j, w ((Mf v).map (algebraMap K E) i j * y j) ≤
      B' v ^ e * L₁.finFactor a₁ w (Φ₁.map (algebraMap K E) *ᵥ x) * a₂.fin v i ^ e := fun j ↦ by
    rw [map_mul, Matrix.map_apply, FinitePlace.apply_algebraMap w v]
    by_cases hM : Mf v i j = 0
    · rw [hM, map_zero, zero_pow (FinitePlace.localDegree_pos w).ne', zero_mul]
      exact mul_nonneg (mul_nonneg (pow_nonneg (hB' v).le _) hF) (pow_nonneg (a₂.fin_pos v i).le _)
    · rw [mul_assoc]
      refine mul_le_mul (pow_le_pow_left₀ (apply_nonneg _ _) (hMf v i j) _) ((hyj j).trans ?_)
        (apply_nonneg _ _) (pow_nonneg (hB' v).le _)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (a₁.fin_pos v j).le (hfin_le v i j hM) _) hF
  rcases isEmpty_or_nonempty ι₁ with hι | hι
  · simp only [Matrix.mulVec, dotProduct, Finset.univ_eq_empty, Finset.sum_empty, map_zero]
    exact mul_nonneg (mul_nonneg (pow_nonneg (hB' v).le _) hF) (pow_nonneg (a₂.fin_pos v i).le _)
  obtain ⟨j, -, hj⟩ := hna.finset_image_add_of_nonempty
    (fun j ↦ (Mf v).map (algebraMap K E) i j * y j) Finset.univ_nonempty
  exact hj.trans (hterm j)

private theorem prod_places_le {F : Type*} [Field F] [NumberField F] {f g : InfinitePlace F → ℝ}
    {f' g' : FinitePlace F → ℝ}
    (hf : ∀ v, 0 ≤ f v) (hf' : ∀ v, 0 ≤ f' v) (hfs : f'.HasFiniteMulSupport)
    (hgs : g'.HasFiniteMulSupport) (h : ∀ v, f v ≤ g v) (h' : ∀ v, f' v ≤ g' v) :
    (∏ v, f v ^ v.mult) * ∏ᶠ v, f' v ≤ (∏ v, g v ^ v.mult) * ∏ᶠ v, g' v :=
  mul_le_mul (Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (hf v) _)
      fun v _ ↦ pow_le_pow_left₀ (hf v) (h v) _)
    (Twist.finprod_le_finprod_of_nonneg hfs hgs hf' h')
    (finprod_nonneg hf') (Finset.prod_nonneg fun v _ ↦ pow_nonneg ((hf v).trans (h v)) _)

include harch hfin harch_le hfin_le hB hB' hMa hMf hB'f in
/-- **Comparing twisted heights**, relative to `E`: if `L₂^{(v)} Φ₂ = M_v L₁^{(v)} Φ₁` with
`M_v` supported where the weights increase, then
`H₂(Φ₂ x) ≤ |ι₁|^{[E:ℚ]} (∏_v B_v^{mult v} ∏_v B'_v)^{[E:K]} H₁(Φ₁ x)`, `B`, `B'` bounds for the
entries of `M`. -/
theorem mulHeight_le_of_mul_eq (x : ι₀ → E) :
    L₂.mulHeight a₂ (Φ₂.map (algebraMap K E) *ᵥ x) ≤
      (Fintype.card ι₁ : ℝ) ^ finrank ℚ E * ((∏ v, B v ^ v.mult) * ∏ᶠ v, B' v) ^ finrank K E *
        L₁.mulHeight a₁ (Φ₁.map (algebraMap K E) *ᵥ x) := by
  have hR : 0 < (∏ v, B v ^ v.mult) * ∏ᶠ v, B' v :=
    mul_pos (Finset.prod_pos fun v _ ↦ pow_pos (hB v) _)
      (by rw [finprod_eq_prod _ hB'f]; exact Finset.prod_pos fun v _ ↦ hB' v)
  by_cases h₂ : Φ₂.map (algebraMap K E) *ᵥ x = 0
  · rw [h₂, mulHeight_zero]
    exact mul_nonneg (by positivity) (L₁.mulHeight_nonneg a₁ _)
  have h₁ : Φ₁.map (algebraMap K E) *ᵥ x ≠ 0 := by
    intro h
    obtain ⟨v₀⟩ : Nonempty (InfinitePlace K) := inferInstance
    refine mulVec_ne_zero_of_det_ne_zero (L₂.arch_det_ne_zero v₀) h₂ ?_
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, harch v₀, Matrix.map_mul, Matrix.map_mul,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hF₂ := L₂.hasFiniteMulSupport_finFactor a₂ h₂
  have hF₁ := L₁.hasFiniteMulSupport_finFactor a₁ h₁
  have hFB : (fun w : FinitePlace E ↦ B' (w.under K) ^ w.localDegree K).HasFiniteMulSupport :=
    FinitePlace.hasFiniteMulSupport_comp_under hB'f _
  calc L₂.mulHeight a₂ (Φ₂.map (algebraMap K E) *ᵥ x)
      ≤ (∏ w : InfinitePlace E, ((Fintype.card ι₁ : ℝ) * B (w.comap (algebraMap K E)) *
            L₁.archFactor a₁ w (Φ₁.map (algebraMap K E) *ᵥ x)) ^ w.mult) *
        ∏ᶠ w : FinitePlace E, B' (w.under K) ^ w.localDegree K *
            L₁.finFactor a₁ w (Φ₁.map (algebraMap K E) *ᵥ x) :=
        prod_places_le (fun _ ↦ L₂.archFactor_nonneg a₂ _ _) (fun _ ↦ L₂.finFactor_nonneg a₂ _ _)
          hF₂ ((hFB.union hF₁).subset (Function.mulSupport_mul _ _))
          (fun w ↦ archFactor_le_of_mul_eq harch harch_le hB hMa w x)
          fun w ↦ finFactor_le_of_mul_eq hfin hfin_le hB' hMf w x
    _ = _ := by
        have h1 : ∏ w : InfinitePlace E, (Fintype.card ι₁ : ℝ) ^ w.mult =
            (Fintype.card ι₁ : ℝ) ^ finrank ℚ E := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
        have h2 : ∏ w : InfinitePlace E, B (w.comap (algebraMap K E)) ^ w.mult =
            (∏ v, B v ^ v.mult) ^ finrank K E :=
          prod_infinitePlace_pow_mult_eq _ (fun w ↦ B (w.comap (algebraMap K E))) fun _ ↦ rfl
        have h3 : ∏ᶠ w : FinitePlace E, B' (w.under K) ^ w.localDegree K =
            (∏ᶠ v, B' v) ^ finrank K E :=
          FinitePlace.finprod_under_pow_localDegree _ hB'f
        simp only [mul_pow, Finset.prod_mul_distrib]
        rw [finprod_mul_distrib hFB hF₁, h1, h2, h3, mulHeight]
        ring

include harch hfin harch_le hfin_le hB hB' hMa hMf hB'f in
/-- **Comparing absolute twisted heights**: `H₂(Φ₂ x) ≤ |ι₁| (∏_v B_v^{mult v} ∏_v B'_v)^{1/[K:ℚ]}
H₁(Φ₁ x)`. -/
theorem absMulHeight_le_of_mul_eq {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (x : ι₀ → Ω) :
    L₂.absMulHeight a₂ (Φ₂.map (algebraMap K Ω) *ᵥ x) ≤
      Fintype.card ι₁ * ((∏ v, B v ^ v.mult) * ∏ᶠ v, B' v) ^ ((finrank ℚ K : ℝ))⁻¹ *
        L₁.absMulHeight a₁ (Φ₁.map (algebraMap K Ω) *ᵥ x) := by
  have := Twist.numberField_adjoin_range (K := K) x
  set F := IntermediateField.adjoin K (Set.range x)
  have : Module.Finite K F := Module.Finite.of_restrictScalars_finite ℚ K _
  set y : ι₀ → F := fun i ↦ ⟨x i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  have hR : 0 < (∏ v, B v ^ v.mult) * ∏ᶠ v, B' v :=
    mul_pos (Finset.prod_pos fun v _ ↦ pow_pos (hB v) _)
      (by rw [finprod_eq_prod _ hB'f]; exact Finset.prod_pos fun v _ ↦ hB' v)
  have hval₁ : Φ₁.map (algebraMap K Ω) *ᵥ x = F.val ∘ (Φ₁.map (algebraMap K F) *ᵥ y) := by
    funext i
    simp [Matrix.mulVec, dotProduct, y]
  have hval₂ : Φ₂.map (algebraMap K Ω) *ᵥ x = F.val ∘ (Φ₂.map (algebraMap K F) *ᵥ y) := by
    funext i
    simp [Matrix.mulVec, dotProduct, y]
  rw [hval₁, hval₂, absMulHeight_algHom, absMulHeight_algHom]
  have hn : (0 : ℝ) ≤ Fintype.card ι₁ := Nat.cast_nonneg _
  have hdF : finrank ℚ F ≠ 0 := Module.finrank_pos.ne'
  have h := mulHeight_le_of_mul_eq harch hfin harch_le hfin_le hB hB' hMa hMf hB'f (E := F) y
  have h' := Real.rpow_le_rpow (L₂.mulHeight_nonneg a₂ _) h
    (inv_nonneg.mpr (Nat.cast_nonneg (finrank ℚ F)))
  rwa [Real.mul_rpow (by positivity) (L₁.mulHeight_nonneg a₁ _),
    Real.mul_rpow (pow_nonneg hn _) (pow_nonneg hR.le _), Real.pow_rpow_inv_natCast hn hdF,
    rpow_finrank_inv hR] at h'

omit [DecidableEq ι₁] [DecidableEq ι₂] in
/-- `∏_{i,j} max 1 v(M_v i j)` is `1` at all but finitely many places when the `M_v` are
finitely many. -/
theorem hasFiniteMulSupport_prod_max (Mf : FinitePlace K → Matrix ι₂ ι₁ K)
    (hM : (Set.range Mf).Finite) :
    (fun v : FinitePlace K ↦ ∏ i, ∏ j, max 1 (v (Mf v i j))).HasFiniteMulSupport := by
  classical
  have hfin : ∀ N : Matrix ι₂ ι₁ K, ∀ i j, {v : FinitePlace K | 1 < v (N i j)}.Finite := by
    intro N i j
    by_cases hN : N i j = 0
    · exact Set.finite_empty.subset fun v hv ↦ by
        simp only [Set.mem_ofPred_eq, hN, map_zero] at hv
        linarith
    · exact (FinitePlace.hasFiniteMulSupport hN).subset fun v hv ↦ by
        simp only [Set.mem_ofPred_eq] at hv
        exact hv.ne'
  refine (hM.biUnion fun N _ ↦ Set.finite_iUnion fun i ↦ Set.finite_iUnion fun j ↦
    hfin N i j).subset fun v hv ↦ ?_
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_one_of_prod_ne_one hv
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_one_of_prod_ne_one hi
  have : 1 < v (Mf v i j) := by
    by_contra h
    exact hj (max_eq_left (not_lt.1 h))
  exact Set.mem_biUnion ⟨v, rfl⟩ (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, this⟩⟩)

omit [DecidableEq ι₁] [DecidableEq ι₂] in
private theorem single_le_prod_of_one_le {κ : Type*} [Fintype κ] {f : κ → ℝ}
    (hf : ∀ i, 1 ≤ f i) (a : κ) : f a ≤ ∏ i, f i := by
  classical
  rw [← Finset.mul_prod_erase _ f (Finset.mem_univ a)]
  exact le_mul_of_one_le_right (zero_le_one.trans (hf a)) (Finset.one_le_prod₀ fun i _ ↦ hf i)

omit [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] in
/-- The exponents `Q ^ c` increase with `c` for `Q ≥ 1`. -/
theorem weight_arch_le {c₁ : FormExponent K ι₁} {c₂ : FormExponent K ι₂} {Q : ℝ} (hQ : 1 ≤ Q)
    {v : InfinitePlace K} {i : ι₂} {j : ι₁} (h : c₁.arch v j ≤ c₂.arch v i) :
    (c₁.weight (zero_lt_one.trans_le hQ)).arch v j ≤
      (c₂.weight (zero_lt_one.trans_le hQ)).arch v i :=
  Real.rpow_le_rpow_of_exponent_le hQ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

omit [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] in
theorem weight_fin_le {c₁ : FormExponent K ι₁} {c₂ : FormExponent K ι₂} {Q : ℝ} (hQ : 1 ≤ Q)
    {v : FinitePlace K} {i : ι₂} {j : ι₁} (h : c₁.fin v j ≤ c₂.fin v i) :
    (c₁.weight (zero_lt_one.trans_le hQ)).fin v j ≤
      (c₂.weight (zero_lt_one.trans_le hQ)).fin v i :=
  Real.rpow_le_rpow_of_exponent_le hQ (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

/-- **Comparing the heights `H_{L,c,Q}`**: if `L₂^{(v)} Φ₂ = M_v L₁^{(v)} Φ₁` with `M_v`
supported where `c₁ ≤ c₂`, and the `M_v` at the finite places are finitely many, then
`H_{L₂,c₂,Q}(Φ₂ x) ≤ C H_{L₁,c₁,Q}(Φ₁ x)` for all `Q ≥ 1`, with `C` independent of `Q`. -/
theorem exists_absMulHeight_weight_le {c₁ : FormExponent K ι₁} {c₂ : FormExponent K ι₂}
    (harch : ∀ v, L₂.arch v * Φ₂ = Ma v * (L₁.arch v * Φ₁))
    (hfin : ∀ v, L₂.fin v * Φ₂ = Mf v * (L₁.fin v * Φ₁))
    (harch_le : ∀ v i j, Ma v i j ≠ 0 → c₁.arch v j ≤ c₂.arch v i)
    (hfin_le : ∀ v i j, Mf v i j ≠ 0 → c₁.fin v j ≤ c₂.fin v i) (hM : (Set.range Mf).Finite)
    {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] :
    ∃ C, 0 < C ∧ ∀ Q (hQ : 1 ≤ Q) (x : ι₀ → Ω),
      L₂.absMulHeight (c₂.weight (zero_lt_one.trans_le hQ)) (Φ₂.map (algebraMap K Ω) *ᵥ x) ≤
        C * L₁.absMulHeight (c₁.weight (zero_lt_one.trans_le hQ))
          (Φ₁.map (algebraMap K Ω) *ᵥ x) := by
  set B : InfinitePlace K → ℝ := fun v ↦ ∏ i, ∏ j, max 1 (v (Ma v i j))
  set B' : FinitePlace K → ℝ := fun v ↦ ∏ i, ∏ j, max 1 (v (Mf v i j))
  have hle : ∀ (f : ι₂ → ι₁ → K) (g : K → ℝ) i j,
      g (f i j) ≤ ∏ i, ∏ j, max 1 (g (f i j)) := by
    intro f g i j
    refine (le_max_right 1 _).trans ?_
    refine (single_le_prod_of_one_le (f := fun i ↦ ∏ j, max 1 (g (f i j)))
      (fun i ↦ Finset.one_le_prod₀ fun j _ ↦ le_max_left _ _) i).trans' ?_
    exact single_le_prod_of_one_le (f := fun j ↦ max 1 (g (f i j))) (fun j ↦ le_max_left _ _) j
  have hpos : ∀ (f : ι₂ → ι₁ → K) (g : K → ℝ), 0 < ∏ i, ∏ j, max 1 (g (f i j)) :=
    fun f g ↦ Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦
      zero_lt_one.trans_le (le_max_left _ _)
  have hB'f : B'.HasFiniteMulSupport := hasFiniteMulSupport_prod_max Mf hM
  have hR : 0 < (∏ v, B v ^ v.mult) * ∏ᶠ v, B' v :=
    mul_pos (Finset.prod_pos fun v _ ↦ pow_pos (hpos _ _) _)
      (by rw [finprod_eq_prod _ hB'f]; exact Finset.prod_pos fun v _ ↦ hpos _ _)
  refine ⟨(Fintype.card ι₁ + 1) * ((∏ v, B v ^ v.mult) * ∏ᶠ v, B' v) ^ ((finrank ℚ K : ℝ))⁻¹,
    mul_pos (Nat.cast_add_one_pos _) (Real.rpow_pos_of_pos hR _), fun Q hQ x ↦ ?_⟩
  refine (absMulHeight_le_of_mul_eq harch hfin (fun v i j h ↦ weight_arch_le hQ (harch_le v i j h))
    (fun v i j h ↦ weight_fin_le hQ (hfin_le v i j h)) (fun v ↦ hpos _ _) (fun v ↦ hpos _ _)
    (fun v i j ↦ hle (Ma v) (fun a ↦ v a) i j) (fun v i j ↦ hle (Mf v) (fun a ↦ v a) i j) hB'f
    x).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.rpow_pos_of_pos hR _).le) (L₁.absMulHeight_nonneg _ _)

end Compare

/-! ### EF13 Lemma 16.3 -/

section Lemma163

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

theorem finite_range_comp_fin_exp {β : Type*} (f : Matrix (Fin n) (Fin n) K → (Fin n → ℝ) → β) :
    (Set.range fun v : FinitePlace K ↦ f (L.fin v) (c.fin v)).Finite :=
  ((L.finite_range_fin_exp c).image fun p ↦ f p.1 p.2).subset <| by
    rintro _ ⟨v, rfl⟩
    exact ⟨_, ⟨v, rfl⟩, rfl⟩

/-- **EF13 Lemma 16.3 (i)**, first half: `H_{L',c',Q}(y) ≪ H_{L,c,Q}(φ' y)` for `Q ≥ 1`. -/
theorem exists_absMulHeight_restrictSystem_le :
    ∃ C, 0 < C ∧ ∀ Q (hQ : 1 ≤ Q) (y : Fin k → Ω),
      (L.restrictSystem S c).absMulHeight ((L.restrictExp S c).weight (zero_lt_one.trans_le hQ))
        y ≤ C * L.absMulHeight (c.weight (zero_lt_one.trans_le hQ)) (S.inclLin Ω y) := by
  obtain ⟨C, hC, h⟩ := exists_absMulHeight_weight_le (L₂ := L.restrictSystem S c)
    (L₁ := L) (Φ₂ := 1) (Φ₁ := S.incl) (c₂ := L.restrictExp S c) (c₁ := c)
    (Ma := fun v ↦ Splitting.selMat (S.sel (L.arch v) (c.arch v)))
    (Mf := fun v ↦ Splitting.selMat (S.sel (L.fin v) (c.fin v)))
    (fun v ↦ by rw [Matrix.mul_one, Splitting.selMat_mul]; rfl)
    (fun v ↦ by rw [Matrix.mul_one, Splitting.selMat_mul]; rfl)
    (fun v i j hij ↦ by rw [← Splitting.le_of_selMat_ne_zero hij]; rfl)
    (fun v i j hij ↦ by rw [← Splitting.le_of_selMat_ne_zero hij]; rfl)
    (L.finite_range_comp_fin_exp c fun A c ↦ Splitting.selMat (S.sel A c)) (Ω := Ω)
  refine ⟨C, hC, fun Q hQ y ↦ ?_⟩
  have := h Q hQ y
  rwa [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec] at this

/-- **EF13 Lemma 16.3 (i)**, second half: `H_{L,c,Q}(φ' y) ≪ H_{L',c',Q}(y)` for `Q ≥ 1`. -/
theorem exists_absMulHeight_le_restrictSystem :
    ∃ C, 0 < C ∧ ∀ Q (hQ : 1 ≤ Q) (y : Fin k → Ω),
      L.absMulHeight (c.weight (zero_lt_one.trans_le hQ)) (S.inclLin Ω y) ≤
        C * (L.restrictSystem S c).absMulHeight
          ((L.restrictExp S c).weight (zero_lt_one.trans_le hQ)) y := by
  obtain ⟨C, hC, h⟩ := exists_absMulHeight_weight_le (L₂ := L) (L₁ := L.restrictSystem S c)
    (Φ₂ := S.incl) (Φ₁ := 1) (c₂ := c) (c₁ := L.restrictExp S c)
    (Ma := fun v ↦ S.coeffMat (L.arch v) (c.arch v))
    (Mf := fun v ↦ S.coeffMat (L.fin v) (c.fin v))
    (fun v ↦ by rw [Matrix.mul_one]; exact S.mul_incl_eq _ (L.arch_det_ne_zero v))
    (fun v ↦ by rw [Matrix.mul_one]; exact S.mul_incl_eq _ (L.fin_det_ne_zero v))
    (fun v i j hij ↦ S.le_of_coeffMat_ne_zero _ (L.arch_det_ne_zero v) hij)
    (fun v i j hij ↦ S.le_of_coeffMat_ne_zero _ (L.fin_det_ne_zero v) hij)
    (L.finite_range_comp_fin_exp c fun A c ↦ S.coeffMat A c) (Ω := Ω)
  refine ⟨C, hC, fun Q hQ y ↦ ?_⟩
  have := h Q hQ y
  rwa [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec] at this

/-- **EF13 Lemma 16.3 (ii)**: `H_{L'',c'',Q}(φ'' x) ≪ H_{L,c,Q}(x)` for `Q ≥ 1`. -/
theorem exists_absMulHeight_quotSystem_le :
    ∃ C, 0 < C ∧ ∀ Q (hQ : 1 ≤ Q) (x : Fin n → Ω),
      (L.quotSystem S c).absMulHeight ((L.quotExp S c).weight (zero_lt_one.trans_le hQ))
        (S.projLin Ω x) ≤ C * L.absMulHeight (c.weight (zero_lt_one.trans_le hQ)) x := by
  obtain ⟨C, hC, h⟩ := exists_absMulHeight_weight_le (L₂ := L.quotSystem S c) (L₁ := L)
    (Φ₂ := S.proj) (Φ₁ := 1) (c₂ := L.quotExp S c) (c₁ := c)
    (Ma := fun v ↦ S.quotCoeff (L.arch v) (c.arch v))
    (Mf := fun v ↦ S.quotCoeff (L.fin v) (c.fin v))
    (fun v ↦ by rw [Matrix.mul_one]; exact (S.quotCoeff_mul _ (L.arch_det_ne_zero v)).symm)
    (fun v ↦ by rw [Matrix.mul_one]; exact (S.quotCoeff_mul _ (L.fin_det_ne_zero v)).symm)
    (fun v i j hij ↦ S.le_of_quotCoeff_ne_zero _ (L.arch_det_ne_zero v) hij)
    (fun v i j hij ↦ S.le_of_quotCoeff_ne_zero _ (L.fin_det_ne_zero v) hij)
    (L.finite_range_comp_fin_exp c fun A c ↦ S.quotCoeff A c) (Ω := Ω)
  refine ⟨C, hC, fun Q hQ x ↦ ?_⟩
  have := h Q hQ x
  rwa [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec] at this

end Lemma163

end FormSystem

end NumberField

end
end IntervalSource25

-- Upstream file QuantitativeSubspace/FormSemistable.lean
section IntervalSource26
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# The semistable case of the limit of the successive infima

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, Lemma 16.4 and the reductions of §8 it uses
(Lemmas 7.2, 7.3 and the remark after 7.3).

EF13 Lemma 16.4: if `μ(Ωⁿ, U) ≥ μ(Ωⁿ, 0)` for every proper subspace `U` (16.11), then for every
`δ > 0` and `Q` large, `H_{L,c,Q}(x) ≥ Q^{-μ(Ωⁿ, 0) - δ}` for all `x ≠ 0`. EF13 reduces this to
Theorem 8.1 by normalizing `(L, c)`: shift the exponents at each place to sum `0` (8.3), divide
them so that `Σ_v max_i c_iv ≤ 1` (8.4), and change coordinates so that `L^{(v₀)}` is the identity
at a finite place `v₀` with `c_{v₀} = 0` (8.8). Then (16.11) becomes `w(U) ≤ 0` (8.9).

Theorem 8.1 is proved in EF13 §§9–14, which is milestone Q4.1 of
`QuantitativeSubspace/README.md`. Its qualitative content is the hypothesis
`NumberField.SemistableGap` here: under (8.1)–(8.9), `H_{L,c,Q}(x) > Q^{-δ}` for all `x ≠ 0` once
`Q` is large.

## Main definitions

* `NumberField.SemistableGap K Ω`: the qualitative EF13 Theorem 8.1.
* `NumberField.FormExponent.center`, `NumberField.FormExponent.divConst`: the normalizations
  (8.3), (8.4).

## Main results

* `NumberField.FinitePlace.infinite`: a number field has infinitely many finite places.
* `NumberField.FormSystem.subspaceWeight_top`: `w(Ωⁿ) = Σ_v Σ_i c_iv`.
* `NumberField.FormSystem.subspaceWeight_center`, `NumberField.FormSystem.subspaceWeight_divConst`:
  the weight under the normalizations (EF13 Lemma 7.2 (ii)).
* `NumberField.FormSystem.exists_lt_absMulHeight_of_semistable`: EF13 Lemma 16.4, the lower
  bound, from `NumberField.SemistableGap`.

This is part of milestone Q3.5 of `QuantitativeSubspace/README.md`.
-/



open Module Finset Matrix

namespace NumberField

/-! ### Infinitely many finite places -/

namespace FinitePlace

variable {K : Type*} [Field K] [NumberField K]

/-- Some finite place divides `p > 1`, by the product formula. -/
theorem exists_apply_natCast_lt_one {p : ℕ} (hp : 1 < p) : ∃ v : FinitePlace K, v p < 1 := by
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h := prod_abs_eq_one hp0
  have harch : ∏ w : InfinitePlace K, w (p : K) ^ w.mult = (p : ℝ) ^ finrank ℚ K := by
    simp [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  by_contra hall
  push Not at hall
  have hsupp := FinitePlace.hasFiniteMulSupport hp0
  have h1 : 1 ≤ ∏ᶠ w : FinitePlace K, w (p : K) := by
    rw [finprod_eq_prod _ hsupp]
    exact Finset.one_le_prod₀ fun w _ ↦ hall w
  have h2 : (1 : ℝ) < (p : ℝ) ^ finrank ℚ K :=
    one_lt_pow₀ (by exact_mod_cast hp) Module.finrank_pos.ne'
  rw [harch] at h
  nlinarith

/-- A number field has infinitely many finite places: distinct primes are divisible by distinct
places. -/
instance infinite : Infinite (FinitePlace K) := by
  have : Infinite {p : ℕ // p.Prime} := Nat.infinite_setOfPred_prime.to_subtype
  choose f hf using fun p : {p : ℕ // p.Prime} ↦ exists_apply_natCast_lt_one (K := K) p.2.one_lt
  refine Infinite.of_injective f fun p q hpq ↦ Subtype.ext ?_
  by_contra hne
  have hcop : Nat.Coprime p q := (Nat.coprime_primes p.2 q.2).2 hne
  have hbez := Nat.gcd_eq_gcd_ab p q
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  set v := f p
  have hv : v (q : K) < 1 := hpq ▸ hf q
  have h1 : v (((p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q : ℤ) : K) < 1 := by
    have hnv : IsNonarchimedean v.1 := fun a b ↦ FinitePlace.add_le v a b
    push_cast
    refine (hnv _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul]
      calc v.1 (p : K) * v.1 (Nat.gcdA p q : K) ≤ v.1 (p : K) * 1 :=
            mul_le_mul_of_nonneg_left (apply_intCast_le_one v _) (apply_nonneg _ _)
        _ < 1 := by rw [mul_one]; exact hf p
    · rw [map_mul]
      calc v.1 (q : K) * v.1 (Nat.gcdB p q : K) ≤ v.1 (q : K) * 1 :=
            mul_le_mul_of_nonneg_left (apply_intCast_le_one v _) (apply_nonneg _ _)
        _ < 1 := by rw [mul_one]; exact hv
  rw [← hbez, Int.cast_one, map_one] at h1
  exact lt_irrefl _ h1

end FinitePlace

/-! ### Normalizing the exponents -/

namespace FormExponent

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} (c : FormExponent K ι)

/-- The finite places where `c` does not vanish. -/
noncomputable def finSupport : Finset (FinitePlace K) := c.finite_setOf_fin_ne_zero.toFinset

theorem mem_finSupport {v : FinitePlace K} (h : c.fin v ≠ 0) : v ∈ c.finSupport := by
  simpa [finSupport] using h

/-- A sum over the finite places of a function of `c_v` vanishing at `0`. -/
theorem finsum_eq_sum (g : (ι → ℝ) → ℝ) (hg : g 0 = 0) {s : Finset (FinitePlace K)}
    (hs : ∀ v, c.fin v ≠ 0 → v ∈ s) : ∑ᶠ v, g (c.fin v) = ∑ v ∈ s, g (c.fin v) := by
  refine finsum_eq_sum_of_support_subset _ fun v hv ↦ hs v fun h ↦ hv ?_
  simp [h, hg]

/-- **The exponents centered at each place** (EF13 (8.3)): `c_iv - (Σ_j c_jv) / n`. -/
noncomputable def center [Fintype ι] : FormExponent K ι where
  arch v i := c.arch v i - (∑ j, c.arch v j) / Fintype.card ι
  fin v i := c.fin v i - (∑ j, c.fin v j) / Fintype.card ι
  finite_setOf_fin_ne_zero := c.finite_setOf_fin_ne_zero.subset fun v hv h ↦ hv <| by
    funext i
    simp [h]

/-- **The exponents divided by `s`** (EF13 (8.4)). -/
noncomputable def divConst (s : ℝ) : FormExponent K ι where
  arch v i := c.arch v i / s
  fin v i := c.fin v i / s
  finite_setOf_fin_ne_zero := c.finite_setOf_fin_ne_zero.subset fun v hv h ↦ hv <| by
    funext i
    simp [h]

theorem sum_center_arch [Fintype ι] [Nonempty ι] (v : InfinitePlace K) :
    ∑ i, c.center.arch v i = 0 := by
  have : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [center, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem sum_center_fin [Fintype ι] [Nonempty ι] (v : FinitePlace K) :
    ∑ i, c.center.fin v i = 0 := by
  have : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [center, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem center_fin_eq_zero [Fintype ι] {v : FinitePlace K} (h : c.fin v = 0) :
    c.center.fin v = 0 := by
  funext i
  simp [center, h]

theorem divConst_fin_eq_zero {s : ℝ} {v : FinitePlace K} (h : c.fin v = 0) :
    (c.divConst s).fin v = 0 := by
  funext i
  simp [divConst, h]

/-- `(Q^s)^{c/s} = Q^c`. -/
theorem weight_divConst {s : ℝ} (hs : 0 < s) {Q : ℝ} (hQ : 0 < Q) :
    (c.divConst s).weight (Real.rpow_pos_of_pos hQ s) = c.weight hQ := by
  simp only [weight, divConst]
  congr 1 <;> funext v i <;> rw [← Real.rpow_mul hQ.le] <;> congr 1 <;> field_simp

/-- `Σ_v max_i (c_iv / s) = (Σ_v max_i c_iv) / s`. -/
theorem sum_iSup_divConst [Nonempty ι] {s : ℝ} (hs : 0 < s) :
    (∑ v, ⨆ i, (c.divConst s).arch v i) + ∑ᶠ v, ⨆ i, (c.divConst s).fin v i =
      ((∑ v, ⨆ i, c.arch v i) + ∑ᶠ v, ⨆ i, c.fin v i) / s := by
  have hdiv : ∀ f : ι → ℝ, ⨆ i, f i / s = (⨆ i, f i) / s := fun f ↦ by
    simp only [div_eq_mul_inv]
    exact (Real.iSup_mul_of_nonneg (inv_nonneg.2 hs.le) f).symm
  have hs' : ∀ v, (c.divConst s).fin v ≠ 0 → v ∈ c.finSupport := fun v hv ↦
    c.mem_finSupport fun h ↦ hv (c.divConst_fin_eq_zero h)
  rw [(c.divConst s).finsum_eq_sum (fun f ↦ ⨆ i, f i) (by simp) hs',
    c.finsum_eq_sum (fun f ↦ ⨆ i, f i) (by simp) fun v hv ↦ c.mem_finSupport hv]
  simp only [divConst, hdiv, add_div, sum_div]

theorem sum_divConst [Fintype ι] {s : ℝ} : (c.divConst s).sum = c.sum / s := by
  have hs' : ∀ v, (c.divConst s).fin v ≠ 0 → v ∈ c.finSupport := fun v hv ↦
    c.mem_finSupport fun h ↦ hv (c.divConst_fin_eq_zero h)
  rw [sum, sum, (c.divConst s).finsum_eq_sum (fun f ↦ ∑ i, f i) (by simp) hs',
    c.finsum_eq_sum (fun f ↦ ∑ i, f i) (by simp) fun v hv ↦ c.mem_finSupport hv]
  simp only [divConst, ← sum_div, add_div]

theorem weight_congr {Q Q' : ℝ} (h : Q = Q') (hQ : 0 < Q) (hQ' : 0 < Q') :
    c.weight hQ = c.weight hQ' := by
  subst h
  rfl

end FormExponent

namespace FormSystem

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (L : FormSystem K (Fin n))
  (c : FormExponent K (Fin n)) {Ω : Type*} [Field Ω] [Algebra K Ω]

/-- **The weight of the whole space** is `Σ_v Σ_i c_iv`. -/
theorem subspaceWeight_top : L.subspaceWeight (Ω := Ω) c ⊤ = c.sum := by
  rw [subspaceWeight_eq_sum_of_subset L c c.finSupport (fun v hv ↦ c.mem_finSupport hv),
    FormExponent.sum, c.finsum_eq_sum (fun f ↦ ∑ i, f i) (by simp)
      (fun v hv ↦ c.mem_finSupport hv)]
  have hcard : Fintype.card (Fin n) = finrank Ω (Fin n → Ω) := by simp
  congr 1
  · exact sum_congr rfl fun v _ ↦
      Submodule.formWeight_top _ _ (iInf_ker_matrixForms (L.arch_det_ne_zero v)) hcard
  · exact sum_congr rfl fun v _ ↦
      Submodule.formWeight_top _ _ (iInf_ker_matrixForms (L.fin_det_ne_zero v)) hcard

theorem subspaceWeight_bot : L.subspaceWeight (Ω := Ω) c ⊥ = 0 := by
  simp [subspaceWeight, Submodule.formWeight_bot]

/-- **EF13 Lemma 7.2 (ii)** for the centered exponents:
`w_{L,c'}(U) = w_{L,c}(U) - dim U · α / n`, `α = Σ_v Σ_i c_iv`. -/
theorem subspaceWeight_center (U : Submodule Ω (Fin n → Ω)) :
    L.subspaceWeight c.center U = L.subspaceWeight c U - finrank Ω U * (c.sum / n) := by
  have hs' : ∀ v, c.center.fin v ≠ 0 → v ∈ c.finSupport := fun v hv ↦
    c.mem_finSupport fun h ↦ hv (c.center_fin_eq_zero h)
  rw [subspaceWeight_eq_sum_of_subset L c.center c.finSupport hs',
    subspaceWeight_eq_sum_of_subset L c c.finSupport (fun v hv ↦ c.mem_finSupport hv),
    FormExponent.sum, c.finsum_eq_sum (fun f ↦ ∑ i, f i) (by simp)
      (fun v hv ↦ c.mem_finSupport hv)]
  have ha : ∀ v, Submodule.formWeight (matrixForms (Ω := Ω) (L.arch v)) (c.center.arch v) U =
      Submodule.formWeight (matrixForms (L.arch v)) (c.arch v) U -
        (∑ j, c.arch v j) / n * finrank Ω U := fun v ↦ by
    have := Submodule.formWeight_sub_const (matrixForms (Ω := Ω) (L.arch v)) (c.arch v)
      (iInf_ker_matrixForms (L.arch_det_ne_zero v)) ((∑ j, c.arch v j) / n) U
    simpa [FormExponent.center] using this
  have hf : ∀ v, Submodule.formWeight (matrixForms (Ω := Ω) (L.fin v)) (c.center.fin v) U =
      Submodule.formWeight (matrixForms (L.fin v)) (c.fin v) U -
        (∑ j, c.fin v j) / n * finrank Ω U := fun v ↦ by
    have := Submodule.formWeight_sub_const (matrixForms (Ω := Ω) (L.fin v)) (c.fin v)
      (iInf_ker_matrixForms (L.fin_det_ne_zero v)) ((∑ j, c.fin v j) / n) U
    simpa [FormExponent.center] using this
  rw [sum_congr rfl fun v _ ↦ ha v, sum_congr rfl fun v _ ↦ hf v, sum_sub_distrib,
    sum_sub_distrib, ← sum_mul, ← sum_mul, ← sum_div, ← sum_div]
  ring

/-- **EF13 Lemma 7.2 (ii)** for the divided exponents: `w_{L,c/s}(U) = w_{L,c}(U) / s`. -/
theorem subspaceWeight_divConst {s : ℝ} (hs : 0 < s) (U : Submodule Ω (Fin n → Ω)) :
    L.subspaceWeight (c.divConst s) U = L.subspaceWeight c U / s := by
  have hs' : ∀ v, (c.divConst s).fin v ≠ 0 → v ∈ c.finSupport := fun v hv ↦
    c.mem_finSupport fun h ↦ hv (c.divConst_fin_eq_zero h)
  rw [subspaceWeight_eq_sum_of_subset L (c.divConst s) c.finSupport hs',
    subspaceWeight_eq_sum_of_subset L c c.finSupport (fun v hv ↦ c.mem_finSupport hv)]
  have ha : ∀ v, Submodule.formWeight (matrixForms (Ω := Ω) (L.arch v)) ((c.divConst s).arch v)
      U = Submodule.formWeight (matrixForms (L.arch v)) (c.arch v) U / s := fun v ↦ by
    have := Submodule.formWeight_div_const (matrixForms (Ω := Ω) (L.arch v)) (c.arch v)
      (iInf_ker_matrixForms (L.arch_det_ne_zero v)) hs U
    simpa [FormExponent.divConst] using this
  have hf : ∀ v, Submodule.formWeight (matrixForms (Ω := Ω) (L.fin v)) ((c.divConst s).fin v)
      U = Submodule.formWeight (matrixForms (L.fin v)) (c.fin v) U / s := fun v ↦ by
    have := Submodule.formWeight_div_const (matrixForms (Ω := Ω) (L.fin v)) (c.fin v)
      (iInf_ker_matrixForms (L.fin_det_ne_zero v)) hs U
    simpa [FormExponent.divConst] using this
  rw [sum_congr rfl fun v _ ↦ ha v, sum_congr rfl fun v _ ↦ hf v, ← sum_div, ← sum_div, add_div]

variable [Algebra.IsAlgebraic K Ω]

/-- **EF13 Lemma 7.2 (i)** for the centered exponents: `H_{L,c',Q} = Q^{α/n} H_{L,c,Q}`. -/
theorem absMulHeight_center {Q : ℝ} (hQ : 0 < Q) (x : Fin n → Ω) :
    L.absMulHeight (c.center.weight hQ) x = Q ^ (c.sum / n) * L.absMulHeight (c.weight hQ) x := by
  have hθ : (Function.support fun v : FinitePlace K ↦ (∑ j, c.fin v j) / n).Finite :=
    c.finite_setOf_fin_ne_zero.subset fun v hv h ↦ hv (by simp [h])
  rw [L.absMulHeight_weight_of_sub hθ (c := c) (d := c.center)
    (θa := fun v ↦ (∑ j, c.arch v j) / n) (fun v i ↦ by simp [FormExponent.center])
    (fun v i ↦ by simp [FormExponent.center]) hQ x]
  congr 2
  rw [FormExponent.sum, c.finsum_eq_sum (fun f ↦ ∑ i, f i) (by simp)
      (fun v hv ↦ c.mem_finSupport hv),
    c.finsum_eq_sum (fun f ↦ (∑ i, f i) / n) (by simp) (fun v hv ↦ c.mem_finSupport hv),
    add_div, sum_div, sum_div]

end FormSystem

/-! ### EF13 Lemma 16.4 -/

/-- `Q^{-δ} < κ` for `Q` large. -/
theorem exists_rpow_neg_lt {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) :
    ∃ Q₀, ∀ Q, Q₀ ≤ Q → Q ^ (-δ) < κ :=
  Filter.eventually_atTop.1 ((tendsto_rpow_neg_atTop hδ).eventually (gt_mem_nhds hκ))

/-- **The qualitative content of EF13 Theorem 8.1** (proved in Q4.1): if `n ≥ 2` and `(L, c)`
satisfies (8.3) `Σ_i c_iv = 0`, (8.4) `Σ_v max_i c_iv ≤ 1`, (8.8) `L^{(v₀)} = (X_1, …, X_n)` and
`c_{v₀} = 0` at a finite place `v₀`, and (8.9) `w(U) ≤ 0` for every proper subspace `U`, then for
every `0 < δ ≤ 1` there are no nonzero points with `H_{L,c,Q}(x) ≤ Q^{-δ}` once `Q` is large. EF13
(8.10)–(8.11) bound the exceptional `Q` by finitely many intervals `[Q_h, Q_h^{ω₂})`. -/
def SemistableGap (K : Type*) [Field K] [NumberField K] (Ω : Type*) [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] : Prop :=
  ∀ (n : ℕ) (L : FormSystem K (Fin n)) (c : FormExponent K (Fin n)), 2 ≤ n →
    (∀ v, ∑ i, c.arch v i = 0) → (∀ v, ∑ i, c.fin v i = 0) →
    (∑ v, ⨆ i, c.arch v i) + ∑ᶠ v, ⨆ i, c.fin v i ≤ 1 →
    (∃ v₀ : FinitePlace K, L.fin v₀ = 1 ∧ c.fin v₀ = 0) →
    (∀ U : Submodule Ω (Fin n → Ω), U ≠ ⊤ → L.subspaceWeight c U ≤ 0) →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ Q₀ : ℝ, ∀ (Q : ℝ) (hQ : 1 ≤ Q), Q₀ ≤ Q →
      ∀ x : Fin n → Ω, x ≠ 0 → Q ^ (-δ) < L.absMulHeight (c.weight (zero_lt_one.trans_le hQ)) x

namespace FormSystem

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (L : FormSystem K (Fin n))
  (c : FormExponent K (Fin n)) {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

omit [Algebra.IsAlgebraic K Ω] in
/-- `μ(Ωⁿ, 0) = α / n`. -/
theorem weightSlope_bot_top :
    Submodule.weightSlope (L.subspaceWeight (Ω := Ω) c) ⊥ ⊤ = c.sum / n := by
  rw [Submodule.weightSlope, subspaceWeight_top, subspaceWeight_bot, finrank_top, finrank_bot,
    Module.finrank_fin_fun]
  simp

/-- **EF13 Lemma 16.4**, the lower bound, from the qualitative Theorem 8.1: if
`μ(Ωⁿ, U) ≥ μ(Ωⁿ, 0)` for every proper `U` (16.11), then for `δ > 0` and `Q` large,
`H_{L,c,Q}(x) > Q^{-μ(Ωⁿ, 0) - δ}` for every `x ≠ 0`. -/
theorem exists_lt_absMulHeight_of_semistable (hgap : SemistableGap K Ω) (hn : 0 < n)
    (h16 : ∀ U : Submodule Ω (Fin n → Ω), U < ⊤ →
      Submodule.weightSlope (L.subspaceWeight (Ω := Ω) c) ⊥ ⊤ ≤
        Submodule.weightSlope (L.subspaceWeight c) U ⊤)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q₀, ∀ (Q : ℝ) (hQ : 1 ≤ Q), Q₀ ≤ Q → ∀ x : Fin n → Ω, x ≠ 0 →
      Q ^ (-(c.sum / n) - δ) < L.absMulHeight (c.weight (zero_lt_one.trans_le hQ)) x := by
  set μ := c.sum / n
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
  · -- One variable: EF13 Lemma 7.1, with `θ = α`.
    set κ := (Fintype.card (Fin 1) : ℝ)⁻¹ *
      L.absFormHeight ^ (-((L.forms.card.choose (Fintype.card (Fin 1)) : ℕ) : ℝ))
    have hκ : 0 < κ := mul_pos (by simp)
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le (Real.one_le_rpow L.one_le_mulFormHeight
        (by positivity))) _)
    have hθ : (∑ v, ⨆ i, c.arch v i) + ∑ᶠ v, ⨆ i, c.fin v i = c.sum := by
      simp [FormExponent.sum, ciSup_unique]
    obtain ⟨Q₀, hQ₀⟩ := exists_rpow_neg_lt hκ hδ
    refine ⟨Q₀, fun Q hQ hQ₀Q x hx ↦ ?_⟩
    have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
    have h := L.le_absMulHeight_weight c hQ hx
    rw [hθ] at h
    calc Q ^ (-μ - δ) = Q ^ (-δ) * Q ^ (-c.sum) := by
          rw [← Real.rpow_add hQ0]
          simp [μ]
          ring_nf
      _ < κ * Q ^ (-c.sum) := mul_lt_mul_of_pos_right (hQ₀ Q hQ₀Q) (Real.rpow_pos_of_pos hQ0 _)
      _ ≤ _ := h
  -- Normalize: center the exponents (8.3), divide them (8.4), and move to `v₀` (8.8).
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set c₁ := c.center
  set θ := (∑ v, ⨆ i, c₁.arch v i) + ∑ᶠ v, ⨆ i, c₁.fin v i
  set s := max θ 1
  have hs : 0 < s := zero_lt_one.trans_le (le_max_right _ _)
  set c₂ := c₁.divConst s
  obtain ⟨v₀, hv₀⟩ := c.finite_setOf_fin_ne_zero.infinite_compl.nonempty
  have hv₀ : c.fin v₀ = 0 := by simpa using hv₀
  set A := L.fin v₀
  have hA : A.det ≠ 0 := L.fin_det_ne_zero v₀
  set P := A⁻¹
  have hP : P.det ≠ 0 := (Matrix.isUnit_nonsing_inv_det A (Ne.isUnit hA)).ne_zero
  set L₃ := L.comp P hP
  have hL₃ : L₃.fin v₀ = 1 := Matrix.mul_nonsing_inv A (Ne.isUnit hA)
  have hc₂v₀ : c₂.fin v₀ = 0 := c₁.divConst_fin_eq_zero (c.center_fin_eq_zero hv₀)
  have harch : ∀ v, ∑ i, c₂.arch v i = 0 := fun v ↦ by
    simp only [c₂, FormExponent.divConst, ← sum_div, c.sum_center_arch v, zero_div, c₁]
  have hfin : ∀ v, ∑ i, c₂.fin v i = 0 := fun v ↦ by
    simp only [c₂, FormExponent.divConst, ← sum_div, c.sum_center_fin v, zero_div, c₁]
  have hmax : (∑ v, ⨆ i, c₂.arch v i) + ∑ᶠ v, ⨆ i, c₂.fin v i ≤ 1 := by
    rw [c₁.sum_iSup_divConst hs, div_le_one hs]
    exact le_max_left _ _
  have hμ := L.weightSlope_bot_top c (Ω := Ω)
  have hw : ∀ U : Submodule Ω (Fin n → Ω), U ≠ ⊤ → L₃.subspaceWeight c₂ U ≤ 0 := by
    intro U hU
    set V := U.map (compEquiv (Ω := Ω) P hP).toLinearMap
    have hfr : finrank Ω V = finrank Ω U := (compEquiv P hP).finrank_map_eq U
    have hUlt : finrank Ω U < n := by
      have := Submodule.finrank_lt hU
      simpa using this
    have hV : V < ⊤ := Submodule.lt_top_of_finrank_lt_finrank (by
      rw [hfr, Module.finrank_fin_fun]
      exact hUlt)
    have h1 := (Submodule.le_weightSlope_iff hV).1 (hμ ▸ h16 V hV)
    rw [finrank_top, Module.finrank_fin_fun, subspaceWeight_top] at h1
    rw [subspaceWeight_comp, L.subspaceWeight_divConst c₁ hs, L.subspaceWeight_center c]
    refine div_nonpos_of_nonpos_of_nonneg ?_ hs.le
    have hsum : c.sum = n * μ := by simp only [μ]; field_simp
    rw [hsum, mul_div_cancel_left₀ _ hn0] at h1
    change L.subspaceWeight c V - (finrank Ω V : ℝ) * μ ≤ 0
    linarith
  obtain ⟨Q₀, hQ₀⟩ := hgap n L₃ c₂ hn2 harch hfin hmax ⟨v₀, hL₃, hc₂v₀⟩ hw (min (δ / s) 1)
    (lt_min (div_pos hδ hs) one_pos) (min_le_right _ _)
  refine ⟨(max Q₀ 1) ^ s⁻¹, fun Q hQ hQQ x hx ↦ ?_⟩
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hQs : 1 ≤ Q ^ s := Real.one_le_rpow hQ hs.le
  have hQ₀s : Q₀ ≤ Q ^ s := by
    refine (le_max_left Q₀ 1).trans ?_
    rw [← Real.rpow_inv_rpow (zero_le_one.trans (le_max_right Q₀ 1)) hs.ne']
    exact Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans (le_max_right Q₀ 1)) _) hQQ hs.le
  set y := A.map (algebraMap K Ω) *ᵥ x
  have hy : y ≠ 0 := mulVec_ne_zero_of_det_ne_zero hA hx
  have h := hQ₀ (Q ^ s) hQs hQ₀s y hy
  have hPy : P.map (algebraMap K Ω) *ᵥ y = x := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.nonsing_inv_mul A (Ne.isUnit hA),
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  have hw2 : c₂.weight (zero_lt_one.trans_le hQs) = c₁.weight hQ0 :=
    (c₂.weight_congr rfl _ _).trans (c₁.weight_divConst hs hQ0)
  rw [absMulHeight_comp, hPy, hw2, L.absMulHeight_center c hQ0] at h
  have h3 : Q ^ (-δ) ≤ (Q ^ s) ^ (-min (δ / s) 1) := by
    rw [← Real.rpow_mul hQ0.le]
    refine Real.rpow_le_rpow_of_exponent_le hQ ?_
    have : s * min (δ / s) 1 ≤ δ := by
      calc s * min (δ / s) 1 ≤ s * (δ / s) := mul_le_mul_of_nonneg_left (min_le_left _ _) hs.le
        _ = δ := by field_simp
    linarith
  have hμpos : 0 < Q ^ (-μ) := Real.rpow_pos_of_pos hQ0 _
  have hμμ : Q ^ μ * Q ^ (-μ) = 1 := by rw [← Real.rpow_add hQ0]; simp
  calc Q ^ (-μ - δ) = Q ^ (-δ) * Q ^ (-μ) := by rw [← Real.rpow_add hQ0]; ring_nf
    _ < Q ^ μ * L.absMulHeight (c.weight hQ0) x * Q ^ (-μ) :=
        mul_lt_mul_of_pos_right (h3.trans_lt h) hμpos
    _ = L.absMulHeight (c.weight (zero_lt_one.trans_le hQ)) x := by
        rw [mul_comm (Q ^ μ), mul_assoc, hμμ, mul_one]

end FormSystem

end NumberField

end
end IntervalSource26

-- Upstream file QuantitativeSubspace/FormInfimaLimit.lean
section IntervalSource27
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# The successive infima of a twisted height as `Q → ∞`

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, Theorem 16.1.

Let `0 = T_0 < T_1 < ⋯ < T_r = Ωⁿ` be the filtration of `(L, c)` (EF13 Lemma 15.4), `d_l = dim T_l`
and `μ_l = μ(T_l, T_{l-1})`. EF13 Theorem 16.1: for every `δ > 0` and `Q` large,

```text
Q^{-μ_l - δ} ≤ λ_i(Q) ≤ Q^{-μ_l + δ}   (d_{l-1} < i ≤ d_l),     (16.2)
T_{d_l}(Q) = T_l.                                                (16.3)
```

The proof is EF13's induction on the length of the filtration, done here as an induction on `n`:
the system `(L', c')` induced on `T_{r-1}` carries the filtration `T_0 < ⋯ < T_{r-1}`
(Lemma 16.2 (i)), and the system `(L'', c'')` on `Ωⁿ / T_{r-1}` is semistable (Lemma 16.2 (ii)),
so EF13 Lemma 16.4 bounds `H_{L,c,Q}` from below off `T_{r-1}` (Lemma 16.3 (ii)). The last
infimum is bounded above through Minkowski's theorem (EF13 Prop. 9.2), applied to `L` and, for
the lower bound of the product of the first `d_{r-1}` infima, to `L'`.

Lemma 16.4 rests on EF13 Theorem 8.1 (Q4.1). It enters as the hypothesis
`NumberField.SemistableGap K Ω`.

## Main definitions

* `NumberField.FormSystem.qHeight L c Q`: `H_{L,c,max(Q,1)}`, a height for every real `Q`.

## Main results

* `NumberField.FormSystem.eventually_successiveInf`: EF13 Theorem 16.1.

## Implementation notes

The induction proves, for every `δ > 0` and eventually in `Q`, three statements about the
filtration: the upper bounds `λ_i ≤ Q^{-μ_l + δ}` for `i ≤ d_l`, the lower bounds
`λ_i ≥ Q^{-μ_l - δ}` for `i > d_{l-1}`, and the stability `T(λ) = T_l` for
`Q^{-μ_l + δ} ≤ λ ≤ Q^{-μ_{l+1} - δ}`. The last statement replaces (16.16): it transfers through
`φ'` up to the constants of Lemma 16.3 (i), and gives (16.3) at the end.

This is milestone Q3.5 of `QuantitativeSubspace/README.md`.
-/



open Module Finset Matrix Filter Submodule

namespace Submodule.IsWeightFiltration

variable {k M M' : Type*} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup M']
  [Module k M'] {w : Submodule k M → ℝ} {w' : Submodule k M' → ℝ} {V : Submodule k M} {r : ℕ}
  {T : ℕ → Submodule k M}

/-- **Transport of a filtration** to the source of an injective map onto `V`. -/
theorem comap_of_injective (h : IsWeightFiltration w V r T) (φ : M' →ₗ[k] M)
    (hφ : Function.Injective φ) (hV : LinearMap.range φ = V) (hw : ∀ U, w' U = w (U.map φ)) :
    IsWeightFiltration w' ⊤ r fun l ↦ (T l).comap φ := by
  have hmap : ∀ l ≤ r, ((T l).comap φ).map φ = T l := fun l hl ↦ by
    rw [map_comap_eq, hV, inf_eq_right.2 (h.le_top hl)]
  have hfr : ∀ U : Submodule k M', finrank k (U.map φ) = finrank k U := fun U ↦
    (Submodule.equivMapOfInjective φ hφ U).finrank_eq.symm
  have hs : ∀ l l', l ≤ r → l' ≤ r → weightSlope w' ((T l).comap φ) ((T l').comap φ) =
      weightSlope w (T l) (T l') := fun l l' hl hl' ↦ by
    simp only [weightSlope, hw, ← hfr ((T l).comap φ), ← hfr ((T l').comap φ)]
    rw [hmap l hl, hmap l' hl']
  refine ⟨?_, ?_, fun l hl ↦ ?_, fun l hl ↦ ?_, fun l hl U _ ↦ ?_⟩
  · rw [h.zero, comap_bot, LinearMap.ker_eq_bot.2 hφ]
  · refine eq_top_iff.2 fun x _ ↦ ?_
    rw [mem_comap, h.top, ← hV]
    exact LinearMap.mem_range_self φ x
  · refine lt_of_le_of_ne (comap_mono (h.lt l hl).le) fun he ↦ (h.lt l hl).ne ?_
    simpa [hmap l hl.le, hmap (l + 1) hl] using congrArg (Submodule.map φ) he
  · rw [hs _ _ (by omega) (by omega), hs _ _ (by omega) (by omega)]
    exact h.slope_lt l hl
  · rw [hs _ _ hl.le (by omega), hw U, hw ((T l).comap φ), ← hfr U, ← hfr ((T l).comap φ),
      hmap l hl.le]
    exact h.le l hl _ (by rw [← hV]; exact LinearMap.map_le_range)

end Submodule.IsWeightFiltration

namespace NumberField

/-! ### Successive infima under injective maps -/

section Infima

variable {Ω : Type*} [Field Ω] {k n : ℕ}

theorem heightSpace_mono_of_le {h₁ h₂ : (Fin n → Ω) → ℝ} (hle : ∀ x, h₂ x ≤ h₁ x) (lam : ℝ) :
    heightSpace Ω h₁ lam ≤ heightSpace Ω h₂ lam :=
  span_mono fun x (hx : h₁ x ≤ lam) ↦ (hle x).trans hx

/-- Points of height below `θ` off `W` give `T(λ) ≤ W` for `λ < θ`. -/
theorem heightSpace_le_of_forall_notMem {h : (Fin n → Ω) → ℝ} {W : Submodule Ω (Fin n → Ω)}
    {θ : ℝ} (hW : ∀ x ∉ W, θ ≤ h x) {lam : ℝ} (hlam : lam < θ) : heightSpace Ω h lam ≤ W :=
  span_le.2 fun x (hx : h x ≤ lam) ↦ by
    by_contra hxW
    exact (hlam.trans_le (hW x hxW)).not_ge hx

/-- **`λ_i ≥ θ` for `i > dim W`** if every point off `W` has height at least `θ`. -/
theorem le_heightInf_of_forall_notMem {h : (Fin n → Ω) → ℝ} {W : Submodule Ω (Fin n → Ω)}
    {θ : ℝ} (hW : ∀ x ∉ W, θ ≤ h x) {i : ℕ} (hi : finrank Ω W < i) (hin : i ≤ n) :
    θ ≤ heightInf Ω h i := by
  by_contra hlt
  push Not at hlt
  obtain ⟨mu, h₁, h₂⟩ := exists_between hlt
  have := le_finrank_heightSpace (h := h) (by simpa using hin) h₁
  have h3 := Submodule.finrank_mono (heightSpace_le_of_forall_notMem hW h₂)
  omega

variable (φ : (Fin k → Ω) →ₗ[Ω] (Fin n → Ω))

/-- `h₁ ∘ φ ≤ C h₂` gives `λ_i(h₁) ≤ C λ_i(h₂)` for an injective `φ`. -/
theorem heightInf_le_mul_of_comp (hφ : Function.Injective φ) {h₁ : (Fin n → Ω) → ℝ}
    {h₂ : (Fin k → Ω) → ℝ} {C : ℝ} (hC : 0 < C) (hle : ∀ y, h₁ (φ y) ≤ C * h₂ y) {i : ℕ}
    (hi : i ≤ k) : heightInf Ω h₁ i ≤ C * heightInf Ω h₂ i := by
  rw [← div_le_iff₀' hC]
  refine le_of_forall_gt_imp_ge_of_dense fun mu hmu ↦ ?_
  obtain ⟨y, hy, hyle⟩ := exists_linearIndependent_of_heightInf_lt (h := h₂) (by simpa using hi)
    hmu
  rw [div_le_iff₀' hC]
  exact heightInf_le_of_linearIndependent (hy.map' φ (LinearMap.ker_eq_bot.2 hφ))
    (mul_nonneg hC.le ((heightInf_nonneg _).trans hmu.le))
    fun j ↦ (hle (y j)).trans (mul_le_mul_of_nonneg_left (hyle j) hC.le)

/-- `λ_i(h') ≤ C λ_i(h)` for `h' ≤ C h ∘ φ`, `φ` injective onto `W`, if `λ_i(h)` is below a bound
`θ` for the heights off `W`. -/
theorem heightInf_le_mul_of_lt {W : Submodule Ω (Fin n → Ω)}
    (hW : LinearMap.range φ = W) {h : (Fin n → Ω) → ℝ} {h' : (Fin k → Ω) → ℝ} {C θ : ℝ}
    (hC : 0 < C) (hle : ∀ y, h' y ≤ C * h (φ y)) (hθ : ∀ x ∉ W, θ ≤ h x) {i : ℕ}
    (hin : i ≤ n) (hlt : heightInf Ω h i < θ) : heightInf Ω h' i ≤ C * heightInf Ω h i := by
  have key : ∀ mu, heightInf Ω h i < mu → mu < θ → heightInf Ω h' i ≤ C * mu := by
    intro mu h₁ h₂
    obtain ⟨x, hx, hxle⟩ := exists_linearIndependent_of_heightInf_lt (h := h) (by simpa using hin)
      h₁
    have hmem : ∀ j, x j ∈ LinearMap.range φ := fun j ↦ by
      rw [hW]
      by_contra hj
      exact ((h₂.trans_le (hθ _ hj)).trans_le (hxle j)).false
    choose y hy using hmem
    have hy' : φ ∘ y = x := funext hy
    have hyli : LinearIndependent Ω y := LinearIndependent.of_comp φ (hy' ▸ hx)
    refine heightInf_le_of_linearIndependent hyli (mul_nonneg hC.le
      ((heightInf_nonneg _).trans h₁.le)) fun j ↦ (hle (y j)).trans ?_
    rw [hy j]
    exact mul_le_mul_of_nonneg_left (hxle j) hC.le
  by_contra hcon
  push Not at hcon
  obtain ⟨mu, h₁, h₂⟩ := exists_between (lt_min hlt ((lt_div_iff₀' hC).2 hcon))
  have := key mu h₁ (h₂.trans_le (min_le_left _ _))
  have h3 := (lt_div_iff₀' hC).1 (h₂.trans_le (min_le_right _ _))
  linarith

/-- `T_h(λ) ≤ φ(T_{h'}(C λ))` for `h' ≤ C h ∘ φ`, `φ` onto `W`, if `λ` is below a bound for the
heights off `W`. -/
theorem heightSpace_le_map {W : Submodule Ω (Fin n → Ω)} (hW : LinearMap.range φ = W)
    {h : (Fin n → Ω) → ℝ} {h' : (Fin k → Ω) → ℝ} {C θ : ℝ} (hC : 0 < C)
    (hle : ∀ y, h' y ≤ C * h (φ y)) (hθ : ∀ x ∉ W, θ ≤ h x) {lam : ℝ} (hlam : lam < θ) :
    heightSpace Ω h lam ≤ (heightSpace Ω h' (C * lam)).map φ := by
  refine span_le.2 fun x (hx : h x ≤ lam) ↦ ?_
  have hxW : x ∈ LinearMap.range φ := by
    rw [hW]
    by_contra hj
    exact ((hlam.trans_le (hθ _ hj)).trans_le hx).false
  obtain ⟨y, rfl⟩ := hxW
  exact ⟨y, mem_heightSpace ((hle y).trans (mul_le_mul_of_nonneg_left hx hC.le)), rfl⟩

/-- `φ(T_{h'}(λ)) ≤ T_h(C λ)` for `h ∘ φ ≤ C h'`. -/
theorem map_heightSpace_le {h : (Fin n → Ω) → ℝ} {h' : (Fin k → Ω) → ℝ} {C : ℝ} (hC : 0 < C)
    (hle : ∀ y, h (φ y) ≤ C * h' y) (lam : ℝ) :
    (heightSpace Ω h' lam).map φ ≤ heightSpace Ω h (C * lam) := by
  rw [heightSpace, map_span, span_le]
  rintro _ ⟨y, hy, rfl⟩
  exact mem_heightSpace ((hle y).trans (mul_le_mul_of_nonneg_left hy hC.le))

omit φ in
theorem heightInf_zero (h : (Fin n → Ω) → ℝ) : heightInf Ω h 0 = 0 := by
  simp only [heightInf, zero_le, and_true]
  exact csInf_Ici

omit φ in
/-- `T(λ) = Ωⁿ` beyond the last infimum. -/
theorem heightSpace_eq_top {h : (Fin n → Ω) → ℝ} {lam : ℝ} (hlt : heightInf Ω h n < lam) :
    heightSpace Ω h lam = ⊤ := by
  refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
  have := le_finrank_heightSpace (h := h) (by simp) hlt
  simpa using this

end Infima

/-! ### Eventual inequalities -/

/-- `C Q^a ≤ Q^b` for `Q` large, if `a < b`. -/
theorem eventually_mul_rpow_le (C : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ Q : ℝ in atTop, C * Q ^ a ≤ Q ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.2 hab)).eventually_ge_atTop C,
    eventually_gt_atTop 0] with Q hQ hQ0
  calc C * Q ^ a ≤ Q ^ (b - a) * Q ^ a :=
        mul_le_mul_of_nonneg_right hQ (Real.rpow_pos_of_pos hQ0 _).le
    _ = Q ^ b := by rw [← Real.rpow_add hQ0]; ring_nf

/-- The top infimum from a lower bound for the others (pure arithmetic): if
`λ P ≤ C₀ Q^{-α}`, `P ≥ D Q^{-β} θ^N`, `θ = Q^{-μ-ε} / C₃` and `α - β = (N + 1) μ`, then
`λ ≤ (C₀ C₃^N / D) Q^{-μ + N ε}`. -/
theorem le_of_mul_le_of_le {lam P C₀ D C₃ Q α β μ ε : ℝ} {N : ℕ} (hQ : 0 < Q) (hD : 0 < D)
    (hC₃ : 0 < C₃) (hlam : 0 ≤ lam) (h1 : P * lam ≤ C₀ * Q ^ (-α))
    (h2 : D * Q ^ (-β) * (Q ^ (-μ - ε) / C₃) ^ N ≤ P) (hαβ : α - β = (N + 1) * μ) :
    lam ≤ C₀ * C₃ ^ N / D * Q ^ (-μ + N * ε) := by
  have hθ : (Q ^ (-μ - ε) / C₃) ^ N = Q ^ (-(N * (μ + ε))) / C₃ ^ N := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
    ring_nf
  rw [hθ] at h2
  have hpos : 0 < D * Q ^ (-β) * (Q ^ (-(N * (μ + ε))) / C₃ ^ N) := by positivity
  have h3 : D * Q ^ (-β) * (Q ^ (-(N * (μ + ε))) / C₃ ^ N) * lam ≤ C₀ * Q ^ (-α) :=
    (mul_le_mul_of_nonneg_right h2 hlam).trans h1
  rw [← le_div_iff₀' hpos] at h3
  refine h3.trans (le_of_eq ?_)
  have hexp : Q ^ (-μ + N * ε) = Q ^ (-α) / (Q ^ (-β) * Q ^ (-(N * (μ + ε)))) := by
    rw [← Real.rpow_add hQ, ← Real.rpow_sub hQ]
    congr 1
    linear_combination hαβ
  rw [hexp]
  field_simp

namespace FormSystem

variable {K : Type*} [Field K] [NumberField K] {Ω : Type*} [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω]

/-- **`H_{L,c,Q}` for every real `Q`**, with `Q` replaced by `max Q 1`. -/
noncomputable def qHeight {ι : Type*} [Fintype ι] [DecidableEq ι] (L : FormSystem K ι)
    (c : FormExponent K ι) (Q : ℝ) (x : ι → Ω) : ℝ :=
  L.absMulHeight (c.weight (zero_lt_one.trans_le (le_max_right Q 1))) x

theorem qHeight_of_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] (L : FormSystem K ι)
    (c : FormExponent K ι) {Q : ℝ} (hQ : 1 ≤ Q) :
    L.qHeight (Ω := Ω) c Q = L.absMulHeight (c.weight (zero_lt_one.trans_le hQ)) := by
  funext x
  rw [qHeight, c.weight_congr (max_eq_left hQ)]

/-- **EF13 Prop. 9.2, upper bound**, for `qHeight`: `(λ₁ ⋯ λ_m) λ_{m+1} ≤ C₀ Q^{-α}`. -/
theorem prod_heightInf_le [IsAlgClosed Ω] {m : ℕ} (L : FormSystem K (Fin (m + 1)))
    (c : FormExponent K (Fin (m + 1))) {Q : ℝ} (hQ : 1 ≤ Q) :
    (∏ i ∈ range m, heightInf Ω (L.qHeight c Q) (i + 1)) * heightInf Ω (L.qHeight c Q) (m + 1) ≤
      √2 ^ ((m + 1) * m) * (L.absDet * Q ^ (-c.sum)) := by
  have h := L.prod_successiveInf_weight_le (Ω := Ω) (Nat.succ_pos m) c (zero_lt_one.trans_le hQ)
  rw [Fin.prod_univ_castSucc] at h
  simp only [successiveInf, Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel] at h
  rw [qHeight_of_one_le L c hQ, ← Fin.prod_univ_eq_prod_range (fun i ↦ heightInf Ω
    (L.absMulHeight (c.weight (zero_lt_one.trans_le hQ))) (i + 1)) m]
  exact h

theorem prod_heightInf_le' [IsAlgClosed Ω] {n m : ℕ} (hn : n = m + 1) (L : FormSystem K (Fin n))
    (c : FormExponent K (Fin n)) {Q : ℝ} (hQ : 1 ≤ Q) :
    (∏ i ∈ range m, heightInf Ω (L.qHeight c Q) (i + 1)) * heightInf Ω (L.qHeight c Q) n ≤
      √2 ^ (n * m) * L.absDet * Q ^ (-c.sum) := by
  subst hn
  rw [mul_assoc]
  exact prod_heightInf_le L c hQ

/-- **EF13 Prop. 9.2, lower bound**, for `qHeight`: `λ₁ ⋯ λ_k ≥ B Q^{-α}`. -/
theorem exists_le_prod_heightInf [IsAlgClosed Ω] {k : ℕ} (L : FormSystem K (Fin k))
    (c : FormExponent K (Fin k)) :
    ∃ B, 0 < B ∧ ∀ (Q : ℝ), 1 ≤ Q →
      B * Q ^ (-c.sum) ≤ ∏ i ∈ range k, heightInf Ω (L.qHeight c Q) (i + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, one_pos, fun Q _ ↦ ?_⟩
    simp [FormExponent.sum]
  refine ⟨(√k ^ k)⁻¹ * L.absDet, mul_pos (inv_pos.2 (pow_pos (Real.sqrt_pos.2
    (Nat.cast_pos.2 hk)) _)) L.absDet_pos, fun Q hQ ↦ ?_⟩
  have h := L.le_prod_successiveInf_weight (Ω := Ω) hk c (zero_lt_one.trans_le hQ)
  rw [qHeight_of_one_le L c hQ, ← Fin.prod_univ_eq_prod_range (fun i ↦ heightInf Ω
    (L.absMulHeight (c.weight (zero_lt_one.trans_le hQ))) (i + 1)) k, mul_assoc]
  exact h

variable {n : ℕ} (L : FormSystem K (Fin n)) (c : FormExponent K (Fin n))

/-- The bounds of EF13 Theorem 16.1 for the filtration `T` of length `r`, at `δ` and `Q`:
the upper bounds `λ_i ≤ Q^{-μ_l + δ}` (`i ≤ d_{l+1}`), the lower bounds `λ_i ≥ Q^{-μ_l - δ}`
(`i > d_l`), and `T(λ) = T_{l+1}` for `Q^{-μ_l + δ} ≤ λ ≤ Q^{-μ_{l+1} - δ}`, with
`μ_l = μ(T_{l+1}, T_l)` (`l < r`, indexing from `0`). -/
structure InfimaBounds (r : ℕ) (T : ℕ → Submodule Ω (Fin n → Ω)) (δ Q : ℝ) : Prop where
  upper : ∀ l < r, ∀ i ≤ finrank Ω (T (l + 1)), heightInf Ω (L.qHeight c Q) i ≤
    Q ^ (-weightSlope (L.subspaceWeight c) (T l) (T (l + 1)) + δ)
  lower : ∀ l < r, ∀ i, finrank Ω (T l) < i → i ≤ n →
    Q ^ (-weightSlope (L.subspaceWeight c) (T l) (T (l + 1)) - δ) ≤
      heightInf Ω (L.qHeight c Q) i
  space : ∀ l < r, ∀ lam, Q ^ (-weightSlope (L.subspaceWeight c) (T l) (T (l + 1)) + δ) ≤ lam →
    (l + 1 < r → lam ≤ Q ^ (-weightSlope (L.subspaceWeight c) (T (l + 1)) (T (l + 2)) - δ)) →
    heightSpace Ω (L.qHeight c Q) lam = T (l + 1)

omit [Algebra.IsAlgebraic K Ω] in
/-- `μ_{L''}(Ω^m, U) = μ_L(Ωⁿ, φ''⁻¹ U)`: EF13 Lemma 16.2 (ii) for slopes. -/
theorem weightSlope_quotSystem {k m : ℕ} (S : Splitting K n k m) (U : Submodule Ω (Fin m → Ω)) :
    weightSlope ((L.quotSystem S c).subspaceWeight (L.quotExp S c)) U ⊤ =
      weightSlope (L.subspaceWeight c) (U.comap (S.projLin Ω)) ⊤ := by
  have hdim := Submodule.finrank_comap_eq (S.projLin Ω) U (S.projLin_surjective Ω)
  rw [S.finrank_ker_projLin] at hdim
  have hn : n = k + m := S.card_eq.symm
  simp only [weightSlope, subspaceWeight_quotSystem, finrank_top, Module.finrank_fin_fun, hdim]
  rw [Submodule.comap_top]
  congr 1
  · ring
  · rw [hn]
    push_cast
    ring

/-- **The induction of EF13 Theorem 16.1**: the bounds `InfimaBounds` hold for every `δ > 0`
once `Q` is large. -/
theorem eventually_infimaBounds [IsAlgClosed Ω] (hgap : SemistableGap K Ω) :
    ∀ (n : ℕ) (L : FormSystem K (Fin n)) (c : FormExponent K (Fin n)) (r : ℕ)
      (T : ℕ → Submodule Ω (Fin n → Ω)), IsWeightFiltration (L.subspaceWeight c) ⊤ r T →
      ∀ δ, 0 < δ → ∀ᶠ Q in atTop, L.InfimaBounds c r T δ Q := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L c r T hT δ hδ
  set w := L.subspaceWeight (Ω := Ω) c
  have hw : IsSupermodularWeight w := L.isSupermodularWeight_subspaceWeight c
  rcases r with _ | s
  · exact Eventually.of_forall fun Q ↦ ⟨fun l hl ↦ absurd hl (Nat.not_lt_zero _),
      fun l hl ↦ absurd hl (Nat.not_lt_zero _), fun l hl ↦ absurd hl (Nat.not_lt_zero _)⟩
  set μ : ℕ → ℝ := fun l ↦ weightSlope w (T l) (T (l + 1))
  have hTs : IsDestabilizing w ⊤ (T s) := hT.isDestabilizing hw
  have hTsK : (T s).IsDefinedOver K :=
    L.isDefinedOver_of_isWeightFiltration c hT isDefinedOver_top (Nat.le_succ s)
  set k := finrank Ω (T s)
  have hkn : k < n := by
    have := Submodule.finrank_lt_finrank_of_lt hTs.lt
    simpa using this
  obtain ⟨S, hS⟩ := Splitting.exists_range_inclLin hTsK
  set φ := S.inclLin Ω
  set π := S.projLin Ω
  have hφ : Function.Injective φ := S.inclLin_injective Ω
  have hker : LinearMap.ker π = T s := by rw [S.ker_projLin, hS]
  have hTop : T (s + 1) = ⊤ := hT.top
  -- The system on `T_s` and its filtration.
  have hw' : ∀ U, (L.restrictSystem S c).subspaceWeight (L.restrictExp S c) U = w (U.map φ) :=
    L.subspaceWeight_restrictSystem S c
  have hT' := hT.restrict.comap_of_injective φ hφ hS hw'
  have hmapT : ∀ l ≤ s, ((T l).comap φ).map φ = T l := fun l hl ↦ by
    rw [map_comap_eq, hS, inf_eq_right.2 (hT.mono hl (Nat.le_succ s))]
  have hdim : ∀ l ≤ s, finrank Ω ((T l).comap φ) = finrank Ω (T l) := fun l hl ↦ by
    conv_rhs => rw [← hmapT l hl]
    exact (Submodule.equivMapOfInjective φ hφ _).finrank_eq
  have hslope' : ∀ l < s, weightSlope ((L.restrictSystem S c).subspaceWeight (L.restrictExp S c))
      ((T l).comap φ) ((T (l + 1)).comap φ) = μ l := fun l hl ↦ by
    simp only [weightSlope, hw', hmapT l hl.le, hmapT (l + 1) hl, hdim l hl.le, hdim (l + 1) hl, μ]
  have hIH := ih k hkn (L.restrictSystem S c) (L.restrictExp S c) s _ hT'
  -- The system on `Ωⁿ / T_s` is semistable, of slope `μ_s`.
  have hm : 0 < n - k := by omega
  have h16 : ∀ U : Submodule Ω (Fin (n - k) → Ω), U < ⊤ →
      weightSlope ((L.quotSystem S c).subspaceWeight (Ω := Ω) (L.quotExp S c)) ⊥ ⊤ ≤
        weightSlope ((L.quotSystem S c).subspaceWeight (L.quotExp S c)) U ⊤ := by
    intro U hU
    rw [L.weightSlope_quotSystem c S, L.weightSlope_quotSystem c S, Submodule.comap_bot, hker]
    refine hTs.le _ (lt_top_iff_ne_top.2 fun h ↦ hU.ne ?_)
    rw [← Submodule.map_comap_eq_of_surjective (S.projLin_surjective Ω) U, h, Submodule.map_top,
      LinearMap.range_eq_top.2 (S.projLin_surjective Ω)]
  have hμs'' : (L.quotExp S c).sum / ((n - k : ℕ) : ℝ) = μ s := by
    rw [← weightSlope_bot_top (L.quotSystem S c) (L.quotExp S c) (Ω := Ω),
      L.weightSlope_quotSystem c S, Submodule.comap_bot, hker]
    simp only [μ, hTop]
    rfl
  -- Lemma 16.3, and Prop. 9.2 for the system on `T_s`.
  obtain ⟨C₁, hC₁, hH₁⟩ := L.exists_absMulHeight_restrictSystem_le S c (Ω := Ω)
  obtain ⟨C₂, hC₂, hH₂⟩ := L.exists_absMulHeight_le_restrictSystem S c (Ω := Ω)
  obtain ⟨C₃, hC₃, hH₃⟩ := L.exists_absMulHeight_quotSystem_le S c (Ω := Ω)
  obtain ⟨B₀, hB₀, hprod'⟩ :=
    exists_le_prod_heightInf (Ω := Ω) (L.restrictSystem S c) (L.restrictExp S c)
  have hc'sum : (L.restrictExp S c).sum = w (T s) := by
    rw [← subspaceWeight_top (L.restrictSystem S c) (L.restrictExp S c) (Ω := Ω), hw' ⊤,
      Submodule.map_top, hS]
  have hcsum : c.sum = w ⊤ := (subspaceWeight_top L c).symm
  have hμs : c.sum - w (T s) = (n - k : ℝ) * μ s := by
    have := weightSlope_mul (w := w) hTs.lt
    rw [finrank_top, Module.finrank_fin_fun] at this
    simp only [μ, hTop]
    rw [hcsum, ← this]
    ring
  have hanti : ∀ l ≤ s, μ s ≤ μ l := fun l hl ↦ hT.weightSlope_anti hl (Nat.lt_succ_self s)
  -- The choice of `δ'`.
  set gap : ℝ := if s = 0 then 1 else μ (s - 1) - μ s
  have hgap0 : 0 < gap := by
    by_cases hs0 : s = 0
    · simp [gap, hs0]
    · have := hT.slope_lt (s - 1) (by omega)
      rw [show s - 1 + 1 = s by omega, show s - 1 + 2 = s + 1 by omega] at this
      simp only [gap, hs0, ↓reduceIte, μ, show s - 1 + 1 = s by omega]
      linarith
  set δ' := min (δ / (2 * (n + 1))) (gap / 4)
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hδ' : 0 < δ' := lt_min (div_pos hδ (by positivity)) (by positivity)
  have hnδ' : (n : ℝ) * δ' < δ / 2 := by
    calc (n : ℝ) * δ' ≤ n * (δ / (2 * (n + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)
      _ < δ / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have hδ'δ : δ' < δ / 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith
  have hδ'gap : δ' ≤ gap / 4 := min_le_right _ _
  obtain ⟨Q₁₆, hQ₁₆⟩ := exists_lt_absMulHeight_of_semistable (L.quotSystem S c) (L.quotExp S c)
    hgap hm h16 hδ'
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, n = m₀ + 1 := ⟨n - 1, by omega⟩
  have hkm₀ : k ≤ m₀ := by omega
  set N := m₀ - k
  set C₀ := √2 ^ (n * m₀) * L.absDet
  set D := B₀ * C₁⁻¹ ^ k
  have hD : 0 < D := by positivity
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have hαβ : c.sum - w (T s) = (N + 1) * μ s := by
    rw [hμs]
    have : (n : ℝ) - k = N + 1 := by
      simp only [N]
      rw [Nat.cast_sub hkm₀, hm₀]
      push_cast
      ring
    rw [this]
  -- The eventual inequalities in `Q`.
  have e1 : ∀ᶠ Q : ℝ in atTop, (C₃ + 1) * Q ^ (-μ s - δ) ≤ Q ^ (-μ s - δ') :=
    eventually_mul_rpow_le _ (by linarith)
  have e2 : ∀ᶠ Q : ℝ in atTop, ∀ l ∈ range s, C₂ * Q ^ (-μ l + δ') ≤ Q ^ (-μ l + δ) :=
    (eventually_all_finset _).2 fun l _ ↦ eventually_mul_rpow_le _ (by linarith)
  have e3 : ∀ᶠ Q : ℝ in atTop, ∀ l ∈ range s, C₁ * Q ^ (-μ l - δ) ≤ Q ^ (-μ l - δ') :=
    (eventually_all_finset _).2 fun l _ ↦ eventually_mul_rpow_le _ (by linarith)
  have e3' : ∀ᶠ Q : ℝ in atTop, ∀ l ∈ range s,
      C₁ * Q ^ (-μ (l + 1) - δ) ≤ Q ^ (-μ (l + 1) - δ') :=
    (eventually_all_finset _).2 fun l _ ↦ eventually_mul_rpow_le _ (by linarith)
  have e3'' : ∀ᶠ Q : ℝ in atTop, ∀ l ∈ range s,
      C₂⁻¹ * Q ^ (-μ (l + 1) - δ) ≤ Q ^ (-μ (l + 1) - δ') :=
    (eventually_all_finset _).2 fun l _ ↦ eventually_mul_rpow_le _ (by linarith)
  have e5 : ∀ᶠ Q : ℝ in atTop, ∀ l ∈ range s, C₁⁻¹ * Q ^ (-μ l + δ') ≤ Q ^ (-μ l + δ) :=
    (eventually_all_finset _).2 fun l _ ↦ eventually_mul_rpow_le _ (by linarith)
  have e4 : ∀ᶠ Q : ℝ in atTop, s ≠ 0 →
      (C₂ * C₃ + 1) * Q ^ (-μ (s - 1) + δ') ≤ Q ^ (-μ s - δ') := by
    by_cases hs0 : s = 0
    · exact Eventually.of_forall fun Q h ↦ absurd hs0 h
    · have hg : gap = μ (s - 1) - μ s := by simp [gap, hs0]
      filter_upwards [eventually_mul_rpow_le (C₂ * C₃ + 1)
        (show -μ (s - 1) + δ' < -μ s - δ' by linarith)] with Q hQ _ using hQ
  have e6 : ∀ᶠ Q : ℝ in atTop, C₀ * C₃ ^ N / D * Q ^ (-μ s + N * δ') ≤ Q ^ (-μ s + δ / 2) :=
    eventually_mul_rpow_le _ (by nlinarith)
  filter_upwards [hIH δ' hδ', eventually_ge_atTop (max Q₁₆ 1), eventually_gt_atTop 1, e1, e2,
    e3, e3', e3'', e4, e5, e6] with Q hIB hQ₀ hQ1 he1 he2 he3 he3' he3'' he4 he5 he6
  have hQ : 1 ≤ Q := hQ1.le
  have hQ0 : 0 < Q := zero_lt_one.trans hQ1
  set H := L.qHeight (Ω := Ω) c Q
  set H' := (L.restrictSystem S c).qHeight (Ω := Ω) (L.restrictExp S c) Q
  have hH₁' : ∀ y, H' y ≤ C₁ * H (φ y) := fun y ↦ by
    simp only [H, H', qHeight_of_one_le _ _ hQ]
    exact hH₁ Q hQ y
  have hH₂' : ∀ y, H (φ y) ≤ C₂ * H' y := fun y ↦ by
    simp only [H, H', qHeight_of_one_le _ _ hQ]
    exact hH₂ Q hQ y
  -- (16.13): heights off `T_s` are at least `θ`.
  set θ := Q ^ (-μ s - δ') / C₃
  have hθpos : 0 < θ := div_pos (Real.rpow_pos_of_pos hQ0 _) hC₃
  have hθ : ∀ x ∉ T s, θ ≤ H x := by
    intro x hx
    have hπx : π x ≠ 0 := fun h ↦ hx (hker ▸ LinearMap.mem_ker.2 h)
    have h1 := hQ₁₆ Q hQ ((le_max_left _ _).trans hQ₀) (π x) hπx
    rw [hμs''] at h1
    have h2 := hH₃ Q hQ x
    simp only [H, qHeight_of_one_le _ _ hQ]
    rw [div_le_iff₀ hC₃]
    linarith
  have hlowtop : ∀ i, k < i → i ≤ n → θ ≤ heightInf Ω H i := fun i hi hin ↦
    le_heightInf_of_forall_notMem hθ hi hin
  have hupk : ∀ i ≤ k, heightInf Ω H i ≤ C₂ * heightInf Ω H' i := fun i hi ↦
    heightInf_le_mul_of_comp φ hφ hC₂ hH₂' hi
  have hlamk : heightInf Ω H k < θ := by
    rcases Nat.eq_zero_or_pos s with hs0 | hs0
    · have : k = 0 := by simp [k, hs0, hT.zero]
      rw [this, heightInf_zero]
      exact hθpos
    · have h1 := hIB.upper (s - 1) (by omega) k (by
        rw [show s - 1 + 1 = s by omega, hdim s le_rfl])
      rw [hslope' (s - 1) (by omega)] at h1
      have h2 := he4 (by omega)
      have hpos := Real.rpow_pos_of_pos hQ0 (-μ (s - 1) + δ')
      calc heightInf Ω H k ≤ C₂ * heightInf Ω H' k := hupk k le_rfl
        _ ≤ C₂ * Q ^ (-μ (s - 1) + δ') := mul_le_mul_of_nonneg_left h1 hC₂.le
        _ < θ := by
          rw [lt_div_iff₀ hC₃]
          nlinarith
  have hlamlt : ∀ i ≤ k, heightInf Ω H i < θ := fun i hi ↦
    (heightInf_mono hi (by simpa using hkn.le)).trans_lt hlamk
  have hlowk : ∀ i ≤ k, heightInf Ω H' i ≤ C₁ * heightInf Ω H i := fun i hi ↦
    heightInf_le_mul_of_lt φ hS hC₁ hH₁' hθ (hi.trans hkn.le) (hlamlt i hi)
  -- The top infimum, through Prop. 9.2 for `L` and `L'`.
  have htop : heightInf Ω H n ≤ Q ^ (-μ s + δ / 2) := by
    have h1 := prod_heightInf_le' (Ω := Ω) hm₀ L c hQ
    have h2 : D * Q ^ (-w (T s)) * θ ^ N ≤ ∏ i ∈ range m₀, heightInf Ω H (i + 1) := by
      rw [← prod_range_mul_prod_Ico _ hkm₀]
      refine mul_le_mul ?_ ?_ (pow_nonneg hθpos.le _)
        (prod_nonneg fun i _ ↦ heightInf_nonneg _)
      · calc D * Q ^ (-w (T s)) = C₁⁻¹ ^ k * (B₀ * Q ^ (-(L.restrictExp S c).sum)) := by
              rw [hc'sum]
              ring
          _ ≤ C₁⁻¹ ^ k * ∏ i ∈ range k, heightInf Ω H' (i + 1) :=
              mul_le_mul_of_nonneg_left (hprod' Q hQ) (by positivity)
          _ = ∏ i ∈ range k, (C₁⁻¹ * heightInf Ω H' (i + 1)) := by
              rw [prod_mul_distrib, prod_const, card_range]
          _ ≤ ∏ i ∈ range k, heightInf Ω H (i + 1) :=
              Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (inv_nonneg.2 hC₁.le) (heightInf_nonneg _))
                fun i hi ↦ by
                  rw [inv_mul_le_iff₀ hC₁]
                  exact hlowk (i + 1) (by simp at hi; omega)
      · calc θ ^ N = ∏ i ∈ Ico k m₀, θ := by rw [prod_const, Nat.card_Ico]
          _ ≤ ∏ i ∈ Ico k m₀, heightInf Ω H (i + 1) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ hθpos.le) fun i hi ↦ by
                rw [mem_Ico] at hi
                exact hlowtop (i + 1) (by omega) (by omega)
    have h3 := le_of_mul_le_of_le hQ0 hD hC₃ (heightInf_nonneg _) h1 h2 hαβ
    exact h3.trans he6
  have hθs : Q ^ (-μ s - δ) < θ := by
    have hpos := Real.rpow_pos_of_pos hQ0 (-μ s - δ)
    rw [lt_div_iff₀ hC₃]
    nlinarith
  have hslope2 : ∀ l, l + 1 < s → weightSlope ((L.restrictSystem S c).subspaceWeight
      (L.restrictExp S c)) ((T (l + 1)).comap φ) ((T (l + 2)).comap φ) = μ (l + 1) :=
    fun l hl ↦ hslope' (l + 1) hl
  refine ⟨fun l hl i hi ↦ ?_, fun l hl i hi hin ↦ ?_, fun l hl lam hlam hlam' ↦ ?_⟩
  · -- The upper bounds.
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
    · have hik : i ≤ k := hi.trans (Submodule.finrank_mono (hT.mono (Nat.succ_le_of_lt hl)
        (Nat.le_succ s)))
      have h1 := hIB.upper l hl i (by rw [hdim (l + 1) hl]; exact hi)
      rw [hslope' l hl] at h1
      calc heightInf Ω H i ≤ C₂ * heightInf Ω H' i := hupk i hik
        _ ≤ C₂ * Q ^ (-μ l + δ') := mul_le_mul_of_nonneg_left h1 hC₂.le
        _ ≤ Q ^ (-μ l + δ) := he2 l (mem_range.2 hl)
    · have hin : i ≤ n := by
        rw [hTop, finrank_top, Module.finrank_fin_fun] at hi
        exact hi
      calc heightInf Ω H i ≤ heightInf Ω H n := heightInf_mono hin (by simp)
        _ ≤ Q ^ (-μ l + δ / 2) := htop
        _ ≤ Q ^ (-μ l + δ) := Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
  · -- The lower bounds.
    by_cases hik : i ≤ k
    · have hlk : l < s := by
        by_contra h
        have : l = s := by omega
        subst this
        exact absurd hi (not_lt.2 hik)
      have h1 := hIB.lower l hlk i (by rw [hdim l hlk.le]; exact hi) hik
      rw [hslope' l hlk] at h1
      have h2 := hlowk i hik
      calc Q ^ (-μ l - δ) ≤ C₁⁻¹ * Q ^ (-μ l - δ') := by
            rw [le_inv_mul_iff₀ hC₁]
            exact he3 l (mem_range.2 hlk)
        _ ≤ C₁⁻¹ * heightInf Ω H' i := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hC₁.le)
        _ ≤ heightInf Ω H i := by
            rw [inv_mul_le_iff₀ hC₁]
            exact h2
    · push Not at hik
      have hls := hanti l (by omega)
      calc Q ^ (-μ l - δ) ≤ Q ^ (-μ s - δ) :=
            Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
        _ ≤ θ := hθs.le
        _ ≤ heightInf Ω H i := hlowtop i hik hin
  · -- The spaces `T(λ)`.
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
    · have hlam2 := hlam' (by omega)
      have hls := hanti (l + 1) (by omega)
      have hlamθ : lam < θ := lt_of_le_of_lt (hlam2.trans
        (Real.rpow_le_rpow_of_exponent_le hQ (by linarith))) hθs
      have hlamQ : C₂ * Q ^ (-μ l + δ') ≤ lam := (he2 l (mem_range.2 hl)).trans hlam
      have hA := hIB.space l hl (C₁ * lam) (by
          rw [hslope' l hl, ← inv_mul_le_iff₀ hC₁]
          exact (he5 l (mem_range.2 hl)).trans hlam)
        (fun hl1 ↦ by
          rw [hslope2 l hl1]
          exact (mul_le_mul_of_nonneg_left hlam2 hC₁.le).trans (he3' l (mem_range.2 hl)))
      have hB := hIB.space l hl (lam / C₂) (by
          rw [hslope' l hl, le_div_iff₀ hC₂, mul_comm]
          exact hlamQ)
        (fun hl1 ↦ by
          rw [hslope2 l hl1, div_eq_inv_mul]
          exact (mul_le_mul_of_nonneg_left hlam2 (inv_nonneg.2 hC₂.le)).trans
            (he3'' l (mem_range.2 hl)))
      refine le_antisymm ?_ ?_
      · calc heightSpace Ω H lam ≤ (heightSpace Ω H' (C₁ * lam)).map φ :=
              heightSpace_le_map φ hS hC₁ hH₁' hθ hlamθ
          _ = T (l + 1) := by rw [hA, hmapT (l + 1) hl]
      · calc T (l + 1) = (heightSpace Ω H' (lam / C₂)).map φ := by rw [hB, hmapT (l + 1) hl]
          _ ≤ heightSpace Ω H (C₂ * (lam / C₂)) := map_heightSpace_le φ hC₂ hH₂' _
          _ = heightSpace Ω H lam := by rw [mul_div_cancel₀ _ hC₂.ne']
    · rw [hTop]
      refine heightSpace_eq_top (htop.trans_lt (lt_of_lt_of_le ?_ hlam))
      exact Real.rpow_lt_rpow_of_exponent_lt hQ1 (by linarith)

theorem InfimaBounds.mono {r : ℕ} {T : ℕ → Submodule Ω (Fin n → Ω)} {δ δ' Q : ℝ} (hQ : 1 ≤ Q)
    (h : L.InfimaBounds c r T δ Q) (hδ : δ ≤ δ') (l : ℕ) (hl : l < r) (i : ℕ)
    (hi₁ : finrank Ω (T l) < i) (hi₂ : i ≤ finrank Ω (T (l + 1))) (hin : i ≤ n) :
    Q ^ (-weightSlope (L.subspaceWeight c) (T l) (T (l + 1)) - δ') ≤
        heightInf Ω (L.qHeight c Q) i ∧
      heightInf Ω (L.qHeight c Q) i ≤
        Q ^ (-weightSlope (L.subspaceWeight c) (T l) (T (l + 1)) + δ') :=
  ⟨(Real.rpow_le_rpow_of_exponent_le hQ (by linarith)).trans (h.lower l hl i hi₁ hin),
    (h.upper l hl i hi₂).trans (Real.rpow_le_rpow_of_exponent_le hQ (by linarith))⟩

/-- `T_n = Ωⁿ`. -/
theorem heightFlag_eq_top (h : (Fin n → Ω) → ℝ) : heightFlag Ω h n = ⊤ :=
  eq_top_iff.2 (le_iInf₂ fun _ hlam ↦ (heightSpace_eq_top hlam).ge)

/-- **EF13 Theorem 16.1**: let `0 = T_0 < ⋯ < T_r = Ωⁿ` be the filtration of `(L, c)`,
`d_l = dim T_l` and `μ_l = μ(T_{l+1}, T_l)` (indexing from `0`). For every `δ > 0` there is `Q₀`
such that for `Q ≥ Q₀`, `Q^{-μ_l - δ} ≤ λ_i(Q) ≤ Q^{-μ_l + δ}` for `d_l < i ≤ d_{l+1}` (16.2) and
`T_{d_{l+1}}(Q) = T_{l+1}` (16.3). The hypothesis `SemistableGap K Ω` is the qualitative EF13
Theorem 8.1. -/
theorem eventually_successiveInf [IsAlgClosed Ω] (hgap : SemistableGap K Ω) {r : ℕ}
    {T : ℕ → Submodule Ω (Fin n → Ω)} (hT : IsWeightFiltration (L.subspaceWeight c) ⊤ r T)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q₀, ∀ (Q : ℝ) (hQ : 1 ≤ Q), Q₀ ≤ Q → ∀ l < r,
      (∀ i, finrank Ω (T l) < i → i ≤ finrank Ω (T (l + 1)) →
        Q ^ (-weightSlope (L.subspaceWeight c) (T l) (T (l + 1)) - δ) ≤
            L.successiveInf (c.weight (zero_lt_one.trans_le hQ)) Ω i ∧
          L.successiveInf (c.weight (zero_lt_one.trans_le hQ)) Ω i ≤
            Q ^ (-weightSlope (L.subspaceWeight c) (T l) (T (l + 1)) + δ)) ∧
      L.infFlag (c.weight (zero_lt_one.trans_le hQ)) Ω (finrank Ω (T (l + 1))) = T (l + 1) := by
  set μ : ℕ → ℝ := fun l ↦ weightSlope (L.subspaceWeight c) (T l) (T (l + 1))
  have key : ∀ l ∈ range r, ∀ᶠ Q : ℝ in atTop,
      (∀ i, finrank Ω (T l) < i → i ≤ finrank Ω (T (l + 1)) →
        Q ^ (-μ l - δ) ≤ heightInf Ω (L.qHeight c Q) i ∧
          heightInf Ω (L.qHeight c Q) i ≤ Q ^ (-μ l + δ)) ∧
      heightFlag Ω (L.qHeight c Q) (finrank Ω (T (l + 1))) = T (l + 1) := by
    intro l hl
    rw [mem_range] at hl
    by_cases hl1 : l + 1 < r
    · have hgap' : 0 < μ l - μ (l + 1) := by
        have := hT.slope_lt l (by omega)
        simp only [μ]
        linarith
      set δ₀ := min δ ((μ l - μ (l + 1)) / 4)
      have hδ₀ : 0 < δ₀ := lt_min hδ (by linarith)
      have hδ₀δ : δ₀ ≤ δ := min_le_left _ _
      have hδ₀g : δ₀ ≤ (μ l - μ (l + 1)) / 4 := min_le_right _ _
      filter_upwards [eventually_infimaBounds hgap n L c r T hT δ₀ hδ₀, eventually_gt_atTop 1]
        with Q hIB hQ1
      have hQ : 1 ≤ Q := hQ1.le
      have hdn : finrank Ω (T (l + 1)) ≤ n := by
        have := Submodule.finrank_le (T (l + 1))
        simpa using this
      refine ⟨fun i hi₁ hi₂ ↦ hIB.mono L c hQ hδ₀δ l hl i hi₁ hi₂ (hi₂.trans hdn), ?_⟩
      set lam := Q ^ (-(μ l + μ (l + 1)) / 2)
      have h₁ : Q ^ (-μ l + δ₀) < lam := Real.rpow_lt_rpow_of_exponent_lt hQ1 (by linarith)
      have h₂ : lam < Q ^ (-μ (l + 1) - δ₀) := Real.rpow_lt_rpow_of_exponent_lt hQ1 (by linarith)
      have hd : finrank Ω (T (l + 1)) < n := by
        have := Submodule.finrank_lt_finrank_of_lt ((hT.lt (l + 1) hl1).trans_le
          (hT.le_top (by omega)))
        simpa using this
      rw [← heightSpace_eq_heightFlag (by simpa using hd)
        ((hIB.upper l hl _ le_rfl).trans_lt h₁) (h₂.trans_le (hIB.lower (l + 1) hl1 _
          (Nat.lt_succ_self _) (by omega)))]
      exact hIB.space l hl lam h₁.le fun _ ↦ h₂.le
    · have hlr : l + 1 = r := by omega
      filter_upwards [eventually_infimaBounds hgap n L c r T hT δ hδ, eventually_gt_atTop 1]
        with Q hIB hQ1
      have hQ : 1 ≤ Q := hQ1.le
      have hdn : finrank Ω (T (l + 1)) = n := by
        rw [hlr, hT.top, finrank_top, Module.finrank_fin_fun]
      refine ⟨fun i hi₁ hi₂ ↦ hIB.mono L c hQ le_rfl l hl i hi₁ hi₂ (hi₂.trans hdn.le), ?_⟩
      rw [hdn, heightFlag_eq_top, hlr, hT.top]
  obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.1 ((eventually_all_finset _).2 key)
  refine ⟨Q₀, fun Q hQ hQQ l hl ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hQ₀ Q hQQ l (mem_range.2 hl)
  rw [qHeight_of_one_le L c hQ] at h₁ h₂
  exact ⟨h₁, h₂⟩

end FormSystem

end NumberField

end
end IntervalSource27
