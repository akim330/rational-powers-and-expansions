import Proofs.NumberTheory.EFAuxiliary
import Proofs.NumberTheory.EFQuotient
import Proofs.NumberTheory.EFIndex
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.Complex.ExponentialBounds
import Proofs.NumberTheory.EFFiltrations

/-!
Adapted for Lean 4.36 from rwst/Subspace-Theorems at commit
30cdebcd87e4d990b3f08e1b3828b3bda7883c06. See Subspace-LICENSE.txt.
The original copyright and authorship are recorded at each source
boundary. The port reuses the local qualitative development, groups
imports and encloses the source files in individual Lean sections.
-/

-- Upstream file QuantitativeSubspace/FormIntervalTheorem.lean
section IntervalSource114
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






/-!
# EF13 Theorem 8.1 (§14)

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, §14.

This file assembles the proof of EF13 Theorem 8.1 from the wedge points (§11,
`QuantitativeSubspace.FormWedgePoints`), the auxiliary polynomial (Prop. 13.6), the non-vanishing
result (Prop. 12.1, `QuantitativeSubspace.FormNonVanishing`) and the local bounds with the product
formula (`QuantitativeSubspace.FormEvalBound`).

* Transport of the bounds of the wedge points from their field `E_h` to a number field `F ⊇ E_h`
  containing all of them: `FormSystem.apply_mulVec_le_arch_of_le`,
  `FormSystem.apply_mulVec_le_fin_of_le`, and `FinitePlace.apply_inclusion_le` of
  `QuantitativeSubspace.FormDavenport`.
* The bounds for the integer combinations of the grid (14.7): `apply_mulVec_sum_le`,
  `apply_mulVec_sum_le_of_isNonarchimedean`.
* The hyperplane `M_h = 0` of Prop. 12.1: `Submodule.mem_extendPi_of_sum_eq_zero`.

This is milestone Q4.1d of `QuantitativeSubspace/README.md`.
-/



open Finset Module Matrix Real

/-! ### Integer combinations -/

section Combination

variable {F : Type*} [Field F]

/-- An absolute value of an integer is at most its absolute value. -/
theorem AbsoluteValue.apply_intCast_le_natAbs (w : AbsoluteValue F ℝ) (z : ℤ) :
    w (z : F) ≤ z.natAbs := by
  have hn : ∀ n : ℕ, w (n : F) ≤ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      push_cast
      calc w ((k : F) + 1) ≤ w (k : F) + w 1 := w.add_le _ _
        _ ≤ k + 1 := by rw [w.map_one]; linarith
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · rw [Int.cast_natCast, Int.natAbs_natCast]
    exact hn n
  · rw [Int.cast_neg, Int.cast_natCast, AbsoluteValue.map_neg, Int.natAbs_neg,
      Int.natAbs_natCast]
    exact hn n

/-- A sum at a nonarchimedean absolute value is bounded by a bound for its terms. -/
theorem AbsoluteValue.apply_sum_le_of_isNonarchimedean {w : AbsoluteValue F ℝ}
    (hw : IsNonarchimedean w) {α : Type*} (s : Finset α) (f : α → F) {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ i ∈ s, w (f i) ≤ b) : w (∑ i ∈ s, f i) ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (hw _ _).trans (max_le (hf a (mem_insert_self a s))
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi)))

variable {σ ι' : Type*} [Fintype σ] [Fintype ι']

/-- **The grid (14.7) at an absolute value**: if `w((A u_l)_s) ≤ b` and `|z_l| ≤ B`, then
`w((A Σ_l z_l u_l)_s) ≤ #ι' B b`. -/
theorem apply_mulVec_sum_le (w : AbsoluteValue F ℝ) (A : Matrix σ σ F) (z : ι' → ℤ)
    (u : ι' → σ → F) (s : σ) {b B : ℝ} (hb : ∀ l, w ((A *ᵥ u l) s) ≤ b)
    (hz : ∀ l, ((z l).natAbs : ℝ) ≤ B) :
    w ((A *ᵥ ∑ l, (z l : F) • u l) s) ≤ Fintype.card ι' * B * b := by
  rw [mulVec_sum, Finset.sum_apply]
  calc w (∑ l, (A *ᵥ (z l : F) • u l) s) ≤ ∑ l, w ((A *ᵥ (z l : F) • u l) s) := w.sum_le _ _
    _ ≤ ∑ _l : ι', B * b := sum_le_sum fun l _ ↦ by
        rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul]
        exact mul_le_mul ((w.apply_intCast_le_natAbs _).trans (hz l)) (hb l) (w.nonneg _)
          ((Nat.cast_nonneg _).trans (hz l))
    _ = Fintype.card ι' * B * b := by rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]

/-- **The grid (14.7) at a nonarchimedean absolute value**: the integers do not count. -/
theorem apply_mulVec_sum_le_of_isNonarchimedean {w : AbsoluteValue F ℝ} (hw : IsNonarchimedean w)
    (hw1 : ∀ z : ℤ, w (z : F) ≤ 1) (A : Matrix σ σ F) (z : ι' → ℤ) (u : ι' → σ → F) (s : σ)
    {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ l, w ((A *ᵥ u l) s) ≤ b) :
    w ((A *ᵥ ∑ l, (z l : F) • u l) s) ≤ b := by
  rw [mulVec_sum, Finset.sum_apply]
  refine AbsoluteValue.apply_sum_le_of_isNonarchimedean hw _ _ hb0 fun l _ ↦ ?_
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul]
  exact (mul_le_mul (hw1 _) (hb l) (w.nonneg _) zero_le_one).trans_eq (one_mul b)

end Combination

/-! ### The hyperplane of Prop. 12.1 -/

namespace Submodule

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {Ω : Type*} [Field Ω] [Algebra K Ω]

/-- If `W ⊆ Kⁿ` is the hyperplane `Σ_i M_i x_i = 0`, its extension to `Ωⁿ` is the hyperplane
`Σ_i M_i x_i = 0` of `Ωⁿ`. -/
theorem mem_extendPi_of_sum_eq_zero {W : Submodule K (ι → K)} {M : ι → K} (hM : M ≠ 0)
    (hW : ∀ x, x ∈ W ↔ ∑ i, M i * x i = 0) (hdim : finrank K W + 1 = Fintype.card ι)
    {x : ι → Ω} (hx : ∑ i, algebraMap K Ω (M i) * x i = 0) : x ∈ W.extendPi Ω := by
  classical
  set f : (ι → Ω) →ₗ[Ω] Ω :=
    ∑ i, algebraMap K Ω (M i) • (LinearMap.proj i : (ι → Ω) →ₗ[Ω] Ω) with hf_def
  have hf : ∀ y, f y = ∑ i, algebraMap K Ω (M i) * y i := fun y ↦ by
    rw [hf_def, LinearMap.sum_apply]
    rfl
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hM
  have hsurj : Function.Surjective f := fun t ↦
    ⟨Pi.single i₀ ((algebraMap K Ω (M i₀))⁻¹ * t), by
      rw [hf, sum_eq_single i₀ (fun i _ hi ↦ by simp [hi]) (by simp)]
      simp [mul_inv_cancel_left₀ ((map_ne_zero _).mpr hi₀)]⟩
  have hker : finrank Ω (LinearMap.ker f) + 1 = Fintype.card ι := by
    have := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card] at this
    omega
  have hle : W.extendPi Ω ≤ LinearMap.ker f := by
    refine span_le.mpr ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hf]
    have h0 := (hW y).mp hy
    have := congrArg (algebraMap K Ω) h0
    simpa [extendLin, map_sum] using this
  have heq : W.extendPi Ω = LinearMap.ker f :=
    eq_of_le_of_finrank_eq hle (by rw [finrank_extendPi]; omega)
  rw [heq, LinearMap.mem_ker, hf]
  exact hx

end Submodule

/-! ### Transport to a larger number field -/

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {Ω : Type*} [Field Ω] [Algebra K Ω]
  {E F : IntermediateField K Ω} [NumberField E] [NumberField F]

namespace FormSystem

variable {σ : Type*} [Fintype σ] [DecidableEq σ] (L : FormSystem K σ) (a : FormWeight K σ)

omit [NumberField E] [NumberField F] in
/-- An archimedean local factor `≤ 1` over `E` bounds the coordinates over `F ⊇ E`:
`‖L_s^{(v)}(x)‖_w ≤ a_{sv}`. -/
theorem apply_mulVec_le_arch_of_le (hEF : E ≤ F) {x : σ → E}
    (hx : ∀ w : InfinitePlace E, L.archFactor a w x ≤ 1) (w : InfinitePlace F) (s : σ) :
    w (((L.arch (w.comap (algebraMap K F))).map (algebraMap K F) *ᵥ
      (IntermediateField.inclusion hEF ∘ x)) s) ≤ a.arch (w.comap (algebraMap K F)) s := by
  let : Algebra E F := (IntermediateField.inclusion hEF).toAlgebra
  have : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have h1 : L.archFactor a w (algebraMap E F ∘ x) ≤ 1 := by
    rw [L.archFactor_algebraMap a w x]
    exact hx _
  have h2 := (le_ciSup (Finite.bddAbove_range _) s).trans h1
  rwa [div_le_one (a.arch_pos _ s)] at h2

/-- A nonarchimedean local factor `≤ 1` over `E` off `v₀` bounds the coordinates over `F ⊇ E`:
`‖L_s^{(v)}(x)‖_w ≤ a_{sv}^{e_w}`. -/
theorem apply_mulVec_le_fin_of_le (hEF : E ≤ F) {v₀ : FinitePlace K} {x : σ → E}
    (hx : ∀ w : FinitePlace E, w.under K ≠ v₀ → L.finFactor a w x ≤ 1) (w : FinitePlace F)
    (hw : w.under K ≠ v₀) (s : σ) :
    w (((L.fin (w.under K)).map (algebraMap K F) *ᵥ (IntermediateField.inclusion hEF ∘ x)) s) ≤
      a.fin (w.under K) s ^ w.localDegree K := by
  let : Algebra E F := (IntermediateField.inclusion hEF).toAlgebra
  have : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have h1 : L.finFactor a w (algebraMap E F ∘ x) ≤ 1 := by
    rw [L.finFactor_algebraMap a w x]
    exact pow_le_one₀ (L.finFactor_nonneg a _ x)
      (hx _ (by rwa [FinitePlace.under_under]))
  have h2 := (le_ciSup (Finite.bddAbove_range _) s).trans h1
  rwa [div_le_one (pow_pos (a.fin_pos _ s) _)] at h2

end FormSystem

/-- The matrices `L^{(v)}` have rows among the forms: `#matSet ≤ #forms ^ n`. -/
theorem FormSystem.card_matSet_le {ι : Type*} [Fintype ι] [LinearOrder ι] (L : FormSystem K ι) :
    #L.matSet ≤ #L.forms ^ Fintype.card ι := by
  classical
  have hsub : L.matSet ⊆ Fintype.piFinset fun _ : ι ↦ L.forms := fun B hB ↦
    Fintype.mem_piFinset.mpr fun i ↦ L.mem_forms_of_mem_matSet hB i
  have hcard : #(Fintype.piFinset fun _ : ι ↦ L.forms) = #L.forms ^ Fintype.card ι := by
    rw [Fintype.card_piFinset, prod_const, card_univ]
  exact (card_le_card hsub).trans hcard.le

end NumberField

/-! ### The degrees `r_h` (EF13 (14.8)) -/

/-- **EF13 (14.8).** For `1 < Q_0 ≤ ⋯ ≤ Q_{m-1}` (in the sense of `log`) and `0 < ε`, there
are `Λ ≥ max(1, D₀) log Q_0` and positive integers `r_h`, decreasing in `h`, with
`Λ ≤ r_h log Q_h ≤ (1 + ε) Λ` and `r_h ≤ 2 Λ / log Q_0`. -/
theorem exists_blockDegrees {m : ℕ} (hm : 0 < m) {Q : Fin m → ℝ} (hQ : ∀ h, 1 < Q h)
    (hmono : Monotone fun h ↦ Real.log (Q h)) {ε : ℝ} (hε : 0 < ε) (D₀ : ℝ) :
    ∃ (Λ : ℝ) (r : Fin m → ℕ), max 1 D₀ * Real.log (Q ⟨0, hm⟩) ≤ Λ ∧ (∀ h, 0 < r h) ∧
      Antitone r ∧ (∀ h, Λ ≤ r h * Real.log (Q h) ∧ r h * Real.log (Q h) ≤ (1 + ε) * Λ) ∧
      ∀ h, (r h : ℝ) ≤ 2 * Λ / Real.log (Q ⟨0, hm⟩) := by
  set h₀ : Fin m := ⟨0, hm⟩
  set h₁ : Fin m := ⟨m - 1, by omega⟩
  have hlog : ∀ h, 0 < Real.log (Q h) := fun h ↦ Real.log_pos (hQ h)
  have hle₀ : ∀ h, Real.log (Q h₀) ≤ Real.log (Q h) := fun h ↦
    hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
  have hle₁ : ∀ h, Real.log (Q h) ≤ Real.log (Q h₁) := fun h ↦
    hmono (Fin.le_iff_val_le_val.mpr (by simp [h₁]; omega))
  set Λ := max (Real.log (Q h₁) / ε) (max 1 D₀ * Real.log (Q h₀)) with hΛ
  have hΛ1 : max 1 D₀ * Real.log (Q h₀) ≤ Λ := le_max_right _ _
  have hΛ0 : Real.log (Q h₀) ≤ Λ :=
    (le_mul_of_one_le_left (hlog h₀).le (le_max_left _ _)).trans hΛ1
  have hΛpos : 0 < Λ := (hlog h₀).trans_le hΛ0
  have hΛε : ∀ h, Real.log (Q h) ≤ ε * Λ := fun h ↦ by
    have : Real.log (Q h₁) / ε ≤ Λ := le_max_left _ _
    rw [div_le_iff₀ hε] at this
    linarith [hle₁ h]
  set r : Fin m → ℕ := fun h ↦ ⌈Λ / Real.log (Q h)⌉₊ with hr
  have hrge : ∀ h, Λ / Real.log (Q h) ≤ r h := fun h ↦ Nat.le_ceil _
  have hrlt : ∀ h, (r h : ℝ) < Λ / Real.log (Q h) + 1 := fun h ↦
    Nat.ceil_lt_add_one (div_pos hΛpos (hlog h)).le
  refine ⟨Λ, r, hΛ1, fun h ↦ Nat.ceil_pos.mpr (div_pos hΛpos (hlog h)), fun i j hij ↦ ?_,
    fun h ↦ ⟨?_, ?_⟩, fun h ↦ ?_⟩
  · exact Nat.ceil_mono (div_le_div_of_nonneg_left hΛpos.le (hlog i) (hmono hij))
  · have := mul_le_mul_of_nonneg_right (hrge h) (hlog h).le
    rwa [div_mul_cancel₀ _ (hlog h).ne'] at this
  · have := mul_lt_mul_of_pos_right (hrlt h) (hlog h)
    rw [add_mul, div_mul_cancel₀ _ (hlog h).ne', one_mul] at this
    linarith [hΛε h]
  · have h1 : Λ / Real.log (Q h) ≤ Λ / Real.log (Q h₀) :=
      div_le_div_of_nonneg_left hΛpos.le (hlog h₀) (hle₀ h)
    have h2 : 1 ≤ Λ / Real.log (Q h₀) := (one_le_div (hlog h₀)).mpr hΛ0
    have := hrlt h
    rw [mul_div_assoc]
    linarith

/-- The ratio condition of Prop. 12.1 from (14.8) and `log Q_j ≥ (4m/ε) log Q_i`. -/
theorem div_lt_div_of_blockDegrees {Λ ε m qi qj ri rj : ℝ} (hε1 : ε ≤ 1)
    (hqi : 0 < qi) (hrj : 0 < rj) (hΛ : 0 < Λ) (h1 : rj * qj ≤ (1 + ε) * Λ)
    (h2 : 4 * m / ε * qi ≤ qj) (h3 : Λ ≤ ri * qi) : m / ε < ri / rj := by
  rw [lt_div_iff₀ hrj]
  have h5 : m / ε * rj * qi ≤ 1 / 4 * (rj * qj) := by
    have := mul_le_mul_of_nonneg_left h2 hrj.le
    have e : m / ε * rj * qi = 1 / 4 * (rj * (4 * m / ε * qi)) := by ring
    rw [e]
    linarith
  have h6 : m / ε * rj * qi < ri * qi := by
    have : 1 / 4 * (rj * qj) ≤ 1 / 4 * ((1 + ε) * Λ) := by linarith
    have : 1 / 4 * ((1 + ε) * Λ) < Λ := by nlinarith
    linarith
  exact lt_of_mul_lt_mul_right h6 hqi.le

/-- The hyperplane `M = 0` of `Ω^σ` is spanned by the points `u_J`, `J ∈ S`, if `W ⊆ K^N` is
`M = 0` and its extension is spanned by the `u_J` read through `σ ≃ Fin N`. -/
theorem Submodule.mem_span_image_of_sum_eq_zero {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {σ ι' : Type*} [Fintype σ] {W : Submodule K (Fin (Fintype.card σ) → K)}
    {M : Fin (Fintype.card σ) → K} (hM0 : M ≠ 0) (hMW : ∀ x, x ∈ W ↔ ∑ i, M i * x i = 0)
    (hWdim : finrank K W + 1 = Fintype.card σ) (u : ι' → σ → Ω) (S : Set ι')
    (hWspan : W.extendPi Ω = span Ω ((fun J ↦ u J ∘ (Fintype.equivFin σ).symm) '' S))
    {x0 : σ → Ω} (hx0 : ∑ s, algebraMap K Ω (M (Fintype.equivFin σ s)) * x0 s = 0) :
    x0 ∈ span Ω (u '' S) := by
  set eσ := Fintype.equivFin σ
  set x1 : Fin (Fintype.card σ) → Ω := x0 ∘ eσ.symm
  have hx1 : ∑ i, algebraMap K Ω (M i) * x1 i = 0 := by
    rw [← hx0, ← Equiv.sum_comp eσ]
    simp [x1]
  have hmem := mem_extendPi_of_sum_eq_zero hM0 hMW (by rw [Fintype.card_fin]; exact hWdim) hx1
  rw [hWspan] at hmem
  have := apply_mem_span_image_of_mem_span (LinearMap.funLeft Ω Ω eσ) hmem
  have hx : LinearMap.funLeft Ω Ω eσ x1 = x0 := by
    funext s
    simp [x1, LinearMap.funLeft_apply]
  have hset : LinearMap.funLeft Ω Ω eσ '' ((fun J ↦ u J ∘ eσ.symm) '' S) = u '' S := by
    rw [Set.image_image]
    refine Set.image_congr fun J _ ↦ ?_
    funext s
    simp [LinearMap.funLeft_apply]
  rwa [hx, hset] at this

/-- The arithmetic of the height condition (12.4) of Prop. 12.1 in §14: with
`Σ r ≤ 2mΛ/log Q_0`, `r_h ≤ 2Λ/log Q_0`, `r_h log Q_h ≥ Λ`, `h(P) ≤ ½ D + Y Σ r`,
`D ≤ Λ / log Q_0` and `h(M_h) ≥ d δ/(3R) log Q_h - d/2 log N`. -/
theorem lt_mul_logHeight_aux {N' μ m d δ R Λ L₀ S hp D Y rh qh lM lN : ℝ} (hN' : 0 ≤ N')
    (hμ : 0 ≤ μ) (hm : 0 ≤ m) (hd : 0 ≤ d) (hδR : 0 ≤ δ / (3 * R)) (hΛ : 0 < Λ) (hL₀ : 0 < L₀)
    (hY : 0 ≤ Y) (hlN : 0 ≤ lN) (hS : S ≤ m * (2 * Λ / L₀)) (hP : hp ≤ 1 / 2 * D + Y * S)
    (hD : D ≤ Λ / L₀) (hrh : rh ≤ 2 * Λ / L₀) (hrq : Λ ≤ rh * qh) (hrh0 : 0 ≤ rh)
    (hlM : d * (δ / (3 * R)) * qh - d / 2 * lN ≤ lM)
    (hΘ : d * lN + N' * μ * (20 * m ^ 3 * d + m / 2 + 2 * m ^ 2 * Y) < L₀ * (d * δ / (3 * R))) :
    N' * μ * (10 * m ^ 2 * d * S + m * hp) < rh * lM := by
  set t := Λ / L₀ with ht
  have ht0 : 0 < t := div_pos hΛ hL₀
  have hS' : S ≤ 2 * m * t := by
    rw [ht]
    linarith [show m * (2 * Λ / L₀) = 2 * m * (Λ / L₀) by ring]
  have hrh' : rh ≤ 2 * t := by rw [ht]; linarith [show 2 * Λ / L₀ = 2 * (Λ / L₀) by ring]
  have hL : 10 * m ^ 2 * d * S + m * hp ≤ t * (20 * m ^ 3 * d + m / 2 + 2 * m ^ 2 * Y) := by
    have h1 : 10 * m ^ 2 * d * S ≤ 10 * m ^ 2 * d * (2 * m * t) :=
      mul_le_mul_of_nonneg_left hS' (by positivity)
    have h2 : Y * S ≤ Y * (2 * m * t) := mul_le_mul_of_nonneg_left hS' hY
    have h3 : m * hp ≤ m * (1 / 2 * t + Y * (2 * m * t)) :=
      mul_le_mul_of_nonneg_left (by linarith) hm
    nlinarith
  have hLHS : N' * μ * (10 * m ^ 2 * d * S + m * hp) ≤
      t * (N' * μ * (20 * m ^ 3 * d + m / 2 + 2 * m ^ 2 * Y)) := by
    have := mul_le_mul_of_nonneg_left hL (mul_nonneg hN' hμ)
    linarith [show N' * μ * (t * (20 * m ^ 3 * d + m / 2 + 2 * m ^ 2 * Y)) =
      t * (N' * μ * (20 * m ^ 3 * d + m / 2 + 2 * m ^ 2 * Y)) by ring]
  have hRHS : Λ * (d * (δ / (3 * R))) - t * (d * lN) ≤ rh * lM := by
    have h1 : rh * (d * (δ / (3 * R)) * qh - d / 2 * lN) ≤ rh * lM :=
      mul_le_mul_of_nonneg_left hlM hrh0
    have h2 : Λ * (d * (δ / (3 * R))) ≤ rh * qh * (d * (δ / (3 * R))) :=
      mul_le_mul_of_nonneg_right hrq (mul_nonneg hd hδR)
    have h3 : rh * (d / 2 * lN) ≤ 2 * t * (d / 2 * lN) :=
      mul_le_mul_of_nonneg_right hrh' (by positivity)
    nlinarith
  have hkey : t * (N' * μ * (20 * m ^ 3 * d + m / 2 + 2 * m ^ 2 * Y)) <
      Λ * (d * (δ / (3 * R))) - t * (d * lN) := by
    have := mul_lt_mul_of_pos_left hΘ ht0
    have e : t * (L₀ * (d * δ / (3 * R))) = Λ * (d * (δ / (3 * R))) := by
      rw [ht]
      field_simp
    nlinarith
  linarith

/-- The logarithms of (14.14)–(14.17): from `1 ≤ A_P C^d e^{dΛW}` (the product formula),
`A_P ≤ (s₀ 2^S N^S)^d H(P) H(y)^S` (Prop. 13.6 (iv)), `s₀ ≤ 2^{NS}`, `C = 2^{NS} G^S`,
`log H(P) ≤ ½ D + Y S` and `log H(y) ≤ Y₂`. -/
theorem neg_le_of_one_le_evalBound_aux {Ap s₀ G HP Hy D Y Y₂ Λ W : ℝ} {N S d : ℕ}
    (hN : 1 ≤ N) (hs₀ : 0 < s₀) (hs₀N : s₀ ≤ 2 ^ (N * S)) (hG : 1 ≤ G) (hHP : 0 < HP)
    (hHy : 0 < Hy) (h1 : 1 ≤ Ap * (2 ^ (N * S) * G ^ S) ^ d * Real.exp (d * Λ * W))
    (h2 : Ap ≤ (s₀ * 2 ^ S * N ^ S) ^ d * HP * Hy ^ S)
    (hP : Real.log HP ≤ 1 / 2 * D + Y * S) (hy : Real.log Hy ≤ Y₂) :
    -(d * Λ * W) ≤ 1 / 2 * D + S * (Y + Y₂ + d * (2 * N * Real.log 2 + Real.log 2 +
      Real.log N + Real.log G)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hG0 : 0 < G := zero_lt_one.trans_le hG
  set B := (s₀ * 2 ^ S * N ^ S) ^ d * HP * Hy ^ S with hB
  set C := (2 ^ (N * S) * G ^ S : ℝ) ^ d with hC
  have hB0 : 0 < B := by positivity
  have hC0 : 0 < C := by positivity
  have h3 : 1 ≤ B * C * Real.exp (d * Λ * W) := h1.trans (by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hC0.le) (Real.exp_pos _).le)
  have h4 := Real.log_nonneg h3
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hB0.ne' hC0.ne',
    Real.log_exp, hB, hC, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_pow] at h4
  have h5 : Real.log s₀ ≤ (N * S : ℕ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log hs₀ (by exact_mod_cast hs₀N)
  have h6 : (S : ℝ) * Real.log Hy ≤ S * Y₂ := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h7 := mul_le_mul_of_nonneg_left h5 hd0
  push_cast at h4 h7
  nlinarith

/-- The final contradiction of §14 from the logarithmic inequality and `hΘ₂`. -/
theorem false_of_le_aux {Λ L₀ D S Z X m : ℝ} (hΛ : 0 < Λ) (hL₀ : 0 < L₀) (hZ : 0 ≤ Z)
    (hS : S ≤ m * (2 * Λ / L₀)) (hD : D ≤ Λ / L₀) (hle : Λ * X ≤ 1 / 2 * D + S * Z)
    (hΘ : 1 / 2 + 2 * m * Z < L₀ * X) : False := by
  set t := Λ / L₀ with ht
  have ht0 : 0 < t := div_pos hΛ hL₀
  have h1 : S * Z ≤ m * (2 * Λ / L₀) * Z := mul_le_mul_of_nonneg_right hS hZ
  have h2 : m * (2 * Λ / L₀) * Z = t * (2 * m * Z) := by rw [ht]; ring
  have h3 := mul_lt_mul_of_pos_left hΘ ht0
  have h4 : t * (L₀ * X) = Λ * X := by rw [ht]; field_simp
  nlinarith

/-! ### The chain (EF13 §14) -/

namespace NumberField.FormSystem

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {Ω : Type*} [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω] (L : FormSystem K (Fin n)) (c : FormExponent K (Fin n))

open MvPolynomial

/-- **EF13 §14 for exponents depending on the block: no chain of exceptional `Q`.** Let every
`(L, c_h)` satisfy (8.3), (8.4), (8.8) at the same `v₀`, (8.9), let `c_{h,iv} ≤ γ_v` with
`γ_v ≥ 0`, `γ_{v₀} = 0` and `Σ_v γ_v ≤ 1`, and let the auxiliary polynomial of Prop. 13.6 exist
for these exponents (`hAux`, with (i) at the bounds `γ_v`). Let `Q_0, …, Q_{m-1}` share the gap of
Lemma 9.4 at the same `0 < k < n`, `Q_h` for `c_h`, with `log Q_{h+1} ≥ (4m/ε) log Q_h`, the size
conditions of `exists_wedgePoints`, and `Q_0` so large that Prop. 12.1 applies (`hΘ₁`) and the
product formula fails (`hΘ₂`). Then this is impossible. Here `N = C(n, n-k)`, `Y` is the
coefficient of `Σ r` in Prop. 13.6 (iii), `Y₂` bounds the height of `invTuple`, `G` bounds the
grid (14.7) and `Z` collects the logarithms of (14.14)–(14.16). -/
theorem false_of_chain_family {v₀ : FinitePlace K} (hL₀ : L.fin v₀ = 1) (hn : 2 ≤ n) {R : ℕ}
    (hR : #L.forms ≤ R) (hnR : n ≤ R) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1) {m : ℕ}
    (hm1 : 1 ≤ m) (cs : Fin m → FormExponent K (Fin n))
    (hLs : ∀ h, L.IsNormalSemistable (cs h) Ω) (hc₀ : ∀ h, (cs h).fin v₀ = 0)
    {γ : InfinitePlace K ⊕ FinitePlace K → ℝ} (hγc : ∀ h v i, (cs h).vec v i ≤ γ v)
    (hγ0 : ∀ v, 0 ≤ γ v) (hγs : (Function.support fun v : FinitePlace K ↦ γ (.inr v)).Finite)
    (hγ : (∑ v, γ (.inl v)) + ∑ᶠ v, γ (.inr v) ≤ 1) (hγ₀ : γ (.inr v₀) = 0)
    (k : Fin n) (hk : 0 < (k : ℕ))
    (hAux : ∀ r : Fin m → ℕ, (∀ h, r h ≠ 0) → ∀ e : Fin m → Set.powersetCard (Fin n) (n - k) → ℝ,
      (∀ h s, |e h s| ≤ Fintype.card (Fin n)) → (∀ h, ∑ s, e h s ≤ -δ / Fintype.card (Fin n)) →
      ∃ P : MvPolynomial (Fin m × Set.powersetCard (Fin n) (n - k)) K, P ≠ 0 ∧
        IsMultiHomogeneous r P ∧
        (∀ v (I J : Fin m × Set.powersetCard (Fin n) (n - k) →₀ ℕ),
          blockAvg r I 1 ≤ 2 * Fintype.card (Fin m) * ε →
          4 * Fintype.card (Fin m) * Fintype.card (Fin n) * ε * γ v <
            blockAvg r J (fun h s ↦ ((cs h).exteriorPower (n - k)).vec v s) →
          (blockSubst ((L.mat v).compound (n - k))⁻¹ (hasseDeriv I P)).coeff J = 0) ∧
        (∀ I J : Fin m × Set.powersetCard (Fin n) (n - k) →₀ ℕ,
          blockAvg r I 1 ≤ 2 * Fintype.card (Fin m) * ε →
          -(Fintype.card (Fin m) * δ / (Fintype.card (Fin n) *
            Fintype.card (Set.powersetCard (Fin n) (n - k)))) +
            4 * Fintype.card (Fin m) * Fintype.card (Fin n) * ε < blockAvg r J e →
          (hasseDeriv I P).coeff J = 0) ∧
        P.logHeight ≤ 2⁻¹ * Real.log |(NumberField.discr K : ℝ)|
          + ((finrank ℚ K : ℝ) / 2 * Fintype.card (Set.powersetCard (Fin n) (n - k))
              + finrank ℚ K * Real.log (Fintype.card (Set.powersetCard (Fin n) (n - k)))
              + finrank ℚ K * Real.log (n - k : ℕ).factorial
              + 2 * (n - k : ℕ) * #L.matSet * Real.log L.mulFormHeight) * ∑ h, (r h : ℝ))
    {Q : Fin m → ℝ} (hQ : ∀ h, 1 < Q h)
    (hω : ∀ i j : Fin m, (i : ℕ) + 1 = j → 4 * m / ε * Real.log (Q i) ≤ Real.log (Q j))
    (hgap : ∀ h, L.successiveInf ((cs h).weight (zero_lt_one.trans (hQ h))) Ω k ≤
      Q h ^ (-(δ / (n - 1))) *
        L.successiveInf ((cs h).weight (zero_lt_one.trans (hQ h))) Ω (k + 1))
    (hQ₁ : ∀ h, n * L.absFormHeight ^ ((L.forms.card.choose n : ℕ) : ℝ) ≤
      Q h ^ (1 / (3 * n) : ℝ))
    (hQ₂ : ∀ h, √2 ^ (n * (n - 1)) * L.absDet ≤ Q h ^ (1 / 6 : ℝ))
    (hQ₃ : ∀ h, (3 : ℝ) ^ (n ^ 3) ≤ Q h ^ (1 / 2 : ℝ))
    (hQ₄ : ∀ h, (3 ^ (n ^ 3) * (√2 ^ (n * (n - 1)) * L.absFormHeight)) ^ (2 ^ n) ≤
      Q h ^ (δ / (n * (n - 1))))
    (hbig : ∀ h, (2 ^ (3 * n ^ 2) * L.absFormHeight) ^ (3 * n * R ^ n) ≤ Q h ^ δ)
    {N d Y Y₂ G Z : ℝ} (hN : N = Fintype.card (Set.powersetCard (Fin n) (n - k)))
    (hd : d = finrank ℚ K)
    (hY : Y = d / 2 * N + d * Real.log N + d * Real.log (n - k : ℕ).factorial +
      2 * (n - k : ℕ) * #L.matSet * Real.log L.mulFormHeight)
    (hY₂ : Y₂ = d * Real.log (n - k : ℕ).factorial +
      2 * (n - k : ℕ) * #L.matSet * Real.log L.mulFormHeight)
    (hG : G = (N - 1) * ((N - 1) / ε + 1))
    (hZ : Z = Y + Y₂ + d * (2 * N * Real.log 2 + Real.log 2 + Real.log N + Real.log G))
    (hΘ₁ : d * Real.log N + (N - 1) * (m / ε) ^ m * (20 * m ^ 3 * d + m / 2 + 2 * m ^ 2 * Y) <
      Real.log (Q ⟨0, hm1⟩) * (d * δ / (3 * R ^ n)))
    (hΘ₂ : 1 / 2 + 2 * m * Z < Real.log (Q ⟨0, hm1⟩) * (d * m * (δ / (n * N) - 10 * n * ε))) :
    False := by
  classical
  subst hN hd hY hY₂ hG hZ
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := hm1
  have hp1 : 1 ≤ n - (k : ℕ) := by have := k.2; omega
  have hpn : n - (k : ℕ) < n := by omega
  have hNσ : Fintype.card (Set.powersetCard (Fin n) (n - k)) = n.choose (n - k) := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hN2 : 2 ≤ Fintype.card (Set.powersetCard (Fin n) (n - k)) :=
    hNσ ▸ Nat.two_le_choose (by omega) (by omega)
  -- `log Q_h` is increasing
  have hlogpos : ∀ h, 0 < Real.log (Q h) := fun h ↦ Real.log_pos (hQ h)
  have hω1 : 1 ≤ 4 * m / ε := by
    rw [le_div_iff₀ hε]
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    linarith
  have hstep : ∀ i j : Fin m, (i : ℕ) + 1 = j → Real.log (Q i) ≤ Real.log (Q j) :=
    fun i j hij ↦ (le_mul_of_one_le_left (hlogpos i).le hω1).trans (hω i j hij)
  have hmono' : ∀ t : ℕ, ∀ i j : Fin m, (j : ℕ) = i + t → Real.log (Q i) ≤ Real.log (Q j) := by
    intro t
    induction t with
    | zero =>
      intro i j hij
      rw [show i = j from Fin.ext (by omega)]
    | succ t ih =>
      intro i j hij
      have hj' : (i : ℕ) + t < m := by omega
      exact (ih i ⟨i + t, hj'⟩ rfl).trans (hstep _ _ (by simp only; omega))
  have hmono : Monotone fun h ↦ Real.log (Q h) := fun i j hij ↦
    hmono' (j - i) i j (by have := Fin.le_iff_val_le_val.mp hij; omega)
  -- the wedge points (§11) for every `Q_h`
  have hW := fun h ↦ L.exists_wedgePoints (cs h) (hLs h) hL₀ (hc₀ h) hn hR hnR (hQ h) hδ k hk
    (hgap h)
    (hQ₁ h) (hQ₂ h) (hQ₃ h) (hQ₄ h) (hbig h)
  choose E hE e x he hes harch hfin hv0 hli W hWspan hWdim hWH using hW
  -- the compositum `F`
  have hfd : ∀ h, FiniteDimensional K (E h) := fun h ↦
    have := hE h
    Module.Finite.of_restrictScalars_finite ℚ K (E h)
  set F : IntermediateField K Ω := ⨆ h, E h with hF
  have : FiniteDimensional K F := IntermediateField.finiteDimensional_iSup_of_finite
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : NumberField F := { to_finiteDimensional := Module.Finite.trans K _ }
  have hEF : ∀ h, E h ≤ F := fun h ↦ le_iSup E h
  -- the normal vectors of the `W_h`
  have hMex := fun h ↦ Submodule.exists_normal_logHeight_le (W := W h)
    (by rw [Fintype.card_fin]; exact hWdim h)
  choose M hM0 hMW hMh using hMex
  set eσ := Fintype.equivFin (Set.powersetCard (Fin n) (n - k))
  set M' : Fin m → Set.powersetCard (Fin n) (n - k) → K := fun h s ↦ M h (eσ s) with hM'
  -- the degrees (14.8)
  obtain ⟨Λ, r, hΛ0, hr, hanti, ht, hrle⟩ :=
    exists_blockDegrees hm0 hQ hmono hε (Real.log |(NumberField.discr K : ℝ)|)
  -- Prop. 13.6
  have hc0 : ∀ h v, ∑ i, (cs h).vec v i = 0 := by
    rintro h (v | v)
    exacts [(hLs h).sum_arch v, (hLs h).sum_fin v]
  obtain ⟨P, hP0, hPh, hPi, hPii, hPht⟩ := hAux r (fun h ↦ (hr h).ne') e (by simpa using he)
    (by simpa using hes)
  -- Prop. 12.1
  set N' := Fintype.card (Set.powersetCard (Fin n) (n - k)) - 1 with hN'
  have hcard : Fintype.card (Set.powersetCard (Fin n) (n - k)) = N' + 1 := by omega
  have hN'1 : 1 ≤ N' := by omega
  have hcardne : Fintype.card {J : Set.powersetCard (Fin n) (n - k) // J ≠ topSet k} = N' := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  set enum : Fin N' ≃ {J : Set.powersetCard (Fin n) (n - k) // J ≠ topSet k} :=
    (Fintype.equivFinOfCardEq hcardne).symm
  set y : Fin m → Fin N' → Set.powersetCard (Fin n) (n - k) → Ω :=
    fun h l s ↦ (x h (enum l) s : Ω) with hy_def
  have hΛpos : 0 < Λ := lt_of_lt_of_le (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (hlogpos ⟨0, hm0⟩)) hΛ0
  have hratio : ∀ i j : Fin m, (i : ℕ) + 1 = j → (m : ℝ) / ε < r i / r j := fun i j hij ↦
    div_lt_div_of_blockDegrees hε1 (hlogpos i) (by exact_mod_cast hr j) hΛpos (ht j).2
      (hω i j hij) (ht i).1
  have hM'0 : ∀ h, M' h ≠ 0 := fun h hM ↦ hM0 h <| funext fun i ↦ by
    simpa [hM'] using congrFun hM (eσ.symm i)
  have hyspan : ∀ (h : Fin m) (x0 : Set.powersetCard (Fin n) (n - k) → Ω),
      ∑ s, algebraMap K Ω (M' h s) * x0 s = 0 → x0 ∈ Submodule.span Ω (Set.range (y h)) := by
    intro h x0 hx0
    have hrange : Set.range (y h) =
        (fun J s ↦ (x h J s : Ω)) '' {J | J ≠ topSet k} := by
      ext v
      simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨l, rfl⟩
        exact ⟨(enum l).1, (enum l).2, rfl⟩
      · rintro ⟨J, hJ, rfl⟩
        exact ⟨enum.symm ⟨J, hJ⟩, by simp [y]⟩
    rw [hrange]
    exact Submodule.mem_span_image_of_sum_eq_zero (hM0 h) (hMW h) (hWdim h) _ _
      (hWspan h) hx0
  have hheight : ∀ h, ((N' : ℕ) : ℝ) * max 1 ((m : ℝ) / ε) ^ m *
      (10 * m ^ 2 * finrank ℚ K * (∑ i, r i : ℕ) + m * P.logHeight) <
        r h * Height.logHeight (M' h) := by
    intro h
    have hL₀ := hlogpos ⟨0, hm0⟩
    have hd1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast Module.finrank_pos
    have hlM : (finrank ℚ K : ℝ) * (δ / (3 * R ^ n)) * Real.log (Q h) - finrank ℚ K / 2 *
        Real.log (Fintype.card (Set.powersetCard (Fin n) (n - k))) ≤
          Height.logHeight (M' h) := by
      rw [show M' h = M h ∘ eσ from rfl, Height.logHeight_comp_equiv]
      have h1 := hMh h
      rw [Fintype.card_fin] at h1
      have hH := (W h).arakelovMulHeight_pos
      have h2 := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans (hQ h)) _) (hWH h)
      rw [Real.log_rpow (zero_lt_one.trans (hQ h)), Real.log_rpow hH] at h2
      have h3 : (finrank ℚ K : ℝ) * (δ / (3 * R ^ n) * Real.log (Q h)) ≤
          (W h).arakelovLogHeight := by
        rw [Submodule.arakelovLogHeight_eq_log_arakelovMulHeight]
        have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ finrank ℚ K)
        rwa [mul_inv_cancel_left₀ (by positivity : (finrank ℚ K : ℝ) ≠ 0)] at this
      linarith
    have hmax : max 1 ((m : ℝ) / ε) = m / ε := max_eq_right (by
      rw [le_div_iff₀ hε]
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      linarith)
    have hN'R : ((N' : ℕ) : ℝ) = Fintype.card (Set.powersetCard (Fin n) (n - k)) - 1 := by
      rw [hN', Nat.cast_sub (by omega), Nat.cast_one]
    have hY0 : 0 ≤ (finrank ℚ K : ℝ) / 2 * Fintype.card (Set.powersetCard (Fin n) (n - k)) +
        finrank ℚ K * Real.log (Fintype.card (Set.powersetCard (Fin n) (n - k))) +
        finrank ℚ K * Real.log (n - k : ℕ).factorial +
        2 * (n - k : ℕ) * #L.matSet * Real.log L.mulFormHeight := by
      have ha := Real.log_nonneg (show (1 : ℝ) ≤ Fintype.card (Set.powersetCard (Fin n) (n - k))
        by exact_mod_cast (show 1 ≤ 2 by norm_num).trans hN2)
      have hb := Real.log_nonneg (show (1 : ℝ) ≤ (n - k : ℕ).factorial by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
      have hc := Real.log_nonneg L.one_le_mulFormHeight
      have h0 : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
      refine add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg (div_nonneg h0 zero_le_two) (Nat.cast_nonneg _)) (mul_nonneg h0 ha))
        (mul_nonneg h0 hb)) (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)) hc)
    have hD : Real.log |(NumberField.discr K : ℝ)| ≤ Λ / Real.log (Q ⟨0, hm0⟩) := by
      rw [le_div_iff₀ hL₀]
      exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hL₀.le).trans hΛ0
    have hS : ((∑ i, r i : ℕ) : ℝ) ≤ m * (2 * Λ / Real.log (Q ⟨0, hm0⟩)) := by
      push_cast
      calc ∑ i, (r i : ℝ) ≤ ∑ _i : Fin m, 2 * Λ / Real.log (Q ⟨0, hm0⟩) :=
            sum_le_sum fun i _ ↦ hrle i
        _ = m * (2 * Λ / Real.log (Q ⟨0, hm0⟩)) := by simp
    have hPht' : P.logHeight ≤ 1 / 2 * Real.log |(NumberField.discr K : ℝ)| +
        ((finrank ℚ K : ℝ) / 2 * Fintype.card (Set.powersetCard (Fin n) (n - k)) +
          finrank ℚ K * Real.log (Fintype.card (Set.powersetCard (Fin n) (n - k))) +
          finrank ℚ K * Real.log (n - k : ℕ).factorial +
          2 * (n - k : ℕ) * #L.matSet * Real.log L.mulFormHeight) * ((∑ i, r i : ℕ) : ℝ) := by
      have e : ((∑ i, r i : ℕ) : ℝ) = ∑ i, (r i : ℝ) := by push_cast; rfl
      rw [e, one_div]
      exact hPht
    rw [hmax]
    refine lt_mul_logHeight_aux (Nat.cast_nonneg _) (by positivity) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (by positivity) (lt_of_lt_of_le (mul_pos one_pos hL₀)
        ((mul_le_mul_of_nonneg_right (le_max_left _ _) hL₀.le).trans hΛ0)) hL₀ hY0
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 by norm_num).trans hN2)) hS hPht' hD
      (hrle h) (ht h).1 (Nat.cast_nonneg _) hlM ?_
    rw [hN'R]
    exact hΘ₁
  obtain ⟨z, hz, I, hI, hne⟩ := MvPolynomial.exists_eval_hasseDeriv_ne_zero_of_logHeight
    (E := Ω) hm1 hN'1 hcard hr hanti hε hratio hP0 hPh hM'0 hheight hyspan
  -- the points `x_h = Σ_l z_{hl} ĥ_{hl}` in `F` (EF13 (14.7))
  have hN'R : ((N' : ℕ) : ℝ) = Fintype.card (Set.powersetCard (Fin n) (n - k)) - 1 := by
    rw [hN', Nat.cast_sub (by omega), Nat.cast_one]
  set u : Fin m → Fin N' → Set.powersetCard (Fin n) (n - k) → F :=
    fun h l s ↦ IntermediateField.inclusion (hEF h) (x h (enum l) s) with hu
  set yF : Fin m → Set.powersetCard (Fin n) (n - k) → F :=
    fun h ↦ ∑ l, ((z h l : ℤ) : F) • u h l with hyF
  have hneF : eval (fun t ↦ yF t.1 t.2) (map (algebraMap K F) (hasseDeriv I P)) ≠ 0 := by
    intro h0
    apply hne
    have key : algebraMap F Ω (eval (fun t ↦ yF t.1 t.2) (map (algebraMap K F) (hasseDeriv I P)))
        = eval (fun t ↦ ∑ l, (z t.1 l : Ω) * y t.1 l t.2)
          (hasseDeriv I (P.map (algebraMap K Ω))) := by
      rw [← map_hasseDeriv, eval_map, eval_map, eval₂_comp_left,
        ← IsScalarTower.algebraMap_eq]
      congr 1
      funext t
      simp [yF, u, y, Finset.sum_apply]
    rw [← key, h0, map_zero]
  -- the local bounds (14.15)
  have hG1 : (1 : ℝ) ≤ (Fintype.card (Set.powersetCard (Fin n) (n - k)) - 1) *
      ((Fintype.card (Set.powersetCard (Fin n) (n - k)) - 1) / ε + 1) := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Set.powersetCard (Fin n) (n - k)) - 1 := by
      rw [← hN'R]; exact_mod_cast hN'1
    have h2 : (0 : ℝ) ≤ (Fintype.card (Set.powersetCard (Fin n) (n - k)) - 1) / ε :=
      div_nonneg (by linarith) hε.le
    nlinarith
  have harch' : ∀ h (w : InfinitePlace F) s,
      w ((((L.arch (w.comap (algebraMap K F))).compound (n - k)).map (algebraMap K F) *ᵥ
        yF h) s) ≤ (Fintype.card (Set.powersetCard (Fin n) (n - k)) - 1) *
          ((Fintype.card (Set.powersetCard (Fin n) (n - k)) - 1) / ε + 1) *
          Q h ^ (((cs h).exteriorPower (n - k)).arch (w.comap (algebraMap K F)) s *
            finrank ℚ K / (w.comap (algebraMap K F)).mult) := by
    intro h w s
    have hb : ∀ l, w ((((L.arch (w.comap (algebraMap K F))).compound (n - k)).map
        (algebraMap K F) *ᵥ u h l) s) ≤ (((cs h).exteriorPower (n - k)).weight
          (zero_lt_one.trans (hQ h))).arch (w.comap (algebraMap K F)) s := fun l ↦ by
      rw [FormExponent.weight_exteriorPower]
      exact FormSystem.apply_mulVec_le_arch_of_le (L.exteriorPower (n - k)) _ (hEF h)
        (harch h (enum l) (enum l).2) w s
    have := apply_mulVec_sum_le w.1 _ (z h) (u h) s hb (fun l ↦ hz h l)
    rw [Fintype.card_fin, hN'R] at this
    exact this
  have hfin' : ∀ h (w : FinitePlace F), w.under K ≠ v₀ → ∀ s,
      w ((((L.fin (w.under K)).compound (n - k)).map (algebraMap K F) *ᵥ yF h) s) ≤
        (Q h ^ (((cs h).exteriorPower (n - k)).fin (w.under K) s * finrank ℚ K)) ^
          w.localDegree K := by
    intro h w hw s
    have hb : ∀ l, w ((((L.fin (w.under K)).compound (n - k)).map
        (algebraMap K F) *ᵥ u h l) s) ≤ (((cs h).exteriorPower (n - k)).weight
          (zero_lt_one.trans (hQ h))).fin (w.under K) s ^ w.localDegree K := fun l ↦ by
      rw [FormExponent.weight_exteriorPower]
      exact FormSystem.apply_mulVec_le_fin_of_le (L.exteriorPower (n - k)) _ (hEF h)
        (hfin h (enum l) (enum l).2) w hw s
    exact apply_mulVec_sum_le_of_isNonarchimedean (fun a b ↦ FinitePlace.add_le w a b)
      (FinitePlace.apply_intCast_le_one w) _ (z h) (u h) s
      (pow_nonneg (Real.rpow_nonneg (zero_lt_one.trans (hQ h)).le _) _) hb
  have hv₀' : ∀ h (w : FinitePlace F), w.under K = v₀ → ∀ s,
      w (yF h s) ≤ (Q h ^ (e h s * finrank ℚ K)) ^ w.localDegree K := by
    intro h w hw s
    have hb : ∀ l, w ((1 *ᵥ u h l) s) ≤ (Q h ^ (e h s * finrank ℚ K)) ^ w.localDegree K :=
      fun l ↦ by
        rw [one_mulVec, Real.rpow_mul_natCast (zero_lt_one.trans (hQ h)).le]
        exact FinitePlace.apply_inclusion_le (hEF h) w _ fun u' hu' ↦
          hv0 h (enum l) (enum l).2 s u' (hu'.trans hw)
    have := apply_mulVec_sum_le_of_isNonarchimedean (fun a b ↦ FinitePlace.add_le w a b)
      (FinitePlace.apply_intCast_le_one w) 1 (z h) (u h) s
      (pow_nonneg (Real.rpow_nonneg (zero_lt_one.trans (hQ h)).le _) _) hb
    rwa [one_mulVec] at this
  -- the product formula and Prop. 13.6 (iv)
  have hI' : blockAvg r I 1 ≤ 2 * Fintype.card (Fin m) * ε := by
    simpa [blockAvg] using hI
  have h1 := one_le_evalBound (L := L) (F := F) hp1 (by simpa using hpn) hc0 hγc hγ0 hγs hγ
    hL₀ hγ₀ hr hPh I (fun h ↦ zero_lt_one.trans (hQ h))
    (hΛpos.le) hε.le hG1 ht e (by simpa using he) (fun v J hJ ↦ hPi v I J hI' hJ)
    (fun J hJ ↦ hPii I J hI' hJ) yF harch' hfin' hv₀' hneF
  have h2 := L.prod_iSup_coeff_blockSubst_hasseDeriv_le (by simp) hPh hP0 I
  -- the logarithms
  have hlQ₀ := hlogpos ⟨0, hm0⟩
  have hD : Real.log |(NumberField.discr K : ℝ)| ≤ Λ / Real.log (Q ⟨0, hm0⟩) := by
    rw [le_div_iff₀ hlQ₀]
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hlQ₀.le).trans hΛ0
  have hS : ((∑ i, r i : ℕ) : ℝ) ≤ m * (2 * Λ / Real.log (Q ⟨0, hm0⟩)) := by
    push_cast
    calc ∑ i, (r i : ℝ) ≤ ∑ _i : Fin m, 2 * Λ / Real.log (Q ⟨0, hm0⟩) :=
          sum_le_sum fun i _ ↦ hrle i
      _ = m * (2 * Λ / Real.log (Q ⟨0, hm0⟩)) := by simp
  have hs₀ : (0 : ℝ) < #P.support := by
    exact_mod_cast Finset.card_pos.mpr (support_nonempty.mpr hP0)
  have hPh' : Real.log P.mulHeight ≤ 1 / 2 * Real.log |(NumberField.discr K : ℝ)| +
      ((finrank ℚ K : ℝ) / 2 * Fintype.card (Set.powersetCard (Fin n) (n - k)) +
        finrank ℚ K * Real.log (Fintype.card (Set.powersetCard (Fin n) (n - k))) +
        finrank ℚ K * Real.log (n - k : ℕ).factorial +
        2 * (n - k : ℕ) * #L.matSet * Real.log L.mulFormHeight) * ((∑ i, r i : ℕ) : ℝ) := by
    have e : ((∑ i, r i : ℕ) : ℝ) = ∑ i, (r i : ℝ) := by push_cast; rfl
    rw [e, one_div]
    exact hPht
  have hy : Real.log (Height.mulHeight (L.invTuple (n - k))) ≤
      finrank ℚ K * Real.log (n - k : ℕ).factorial +
        2 * (n - k : ℕ) * #L.matSet * Real.log L.mulFormHeight := by
    have h := L.mulHeight_invTuple_le (L.one_mem_forms hL₀) (n - k)
    refine (Real.log_le_log (Height.mulHeight_pos _) h).trans_eq ?_
    have := L.one_le_mulFormHeight
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have h3 := neg_le_of_one_le_evalBound_aux (by omega) hs₀
    (card_support_le_of_isMultiHomogeneous hPh fun _ ↦ le_rfl) hG1 P.mulHeight_pos
    (Height.mulHeight_pos _) h1 h2 hPh' hy
  have hZ0 : 0 ≤ ((finrank ℚ K : ℝ) / 2 * Fintype.card (Set.powersetCard (Fin n) (n - k)) +
        finrank ℚ K * Real.log (Fintype.card (Set.powersetCard (Fin n) (n - k))) +
        finrank ℚ K * Real.log (n - k : ℕ).factorial +
        2 * (n - k : ℕ) * #L.matSet * Real.log L.mulFormHeight) +
      (finrank ℚ K * Real.log (n - k : ℕ).factorial +
        2 * (n - k : ℕ) * #L.matSet * Real.log L.mulFormHeight) +
      finrank ℚ K * (2 * Fintype.card (Set.powersetCard (Fin n) (n - k)) * Real.log 2 +
        Real.log 2 + Real.log (Fintype.card (Set.powersetCard (Fin n) (n - k))) +
        Real.log ((Fintype.card (Set.powersetCard (Fin n) (n - k)) - 1) *
          ((Fintype.card (Set.powersetCard (Fin n) (n - k)) - 1) / ε + 1))) := by
    have ha := Real.log_nonneg (show (1 : ℝ) ≤ Fintype.card (Set.powersetCard (Fin n) (n - k))
      by exact_mod_cast (show 1 ≤ 2 by norm_num).trans hN2)
    have hb := Real.log_nonneg (show (1 : ℝ) ≤ (n - k : ℕ).factorial by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hc := Real.log_nonneg L.one_le_mulFormHeight
    have hg := Real.log_nonneg hG1
    have h2' := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have h0 : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
    have hN0 : (0 : ℝ) ≤ Fintype.card (Set.powersetCard (Fin n) (n - k)) := Nat.cast_nonneg _
    have hmat : (0 : ℝ) ≤ 2 * (n - k : ℕ) * #L.matSet :=
      mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have t1 := mul_nonneg h0 ha
    have t2 := mul_nonneg h0 hb
    have t3 := mul_nonneg hmat hc
    have t4 := mul_nonneg (div_nonneg h0 zero_le_two) hN0
    have t5 := mul_nonneg (mul_nonneg zero_le_two hN0) h2'
    have t6 := mul_nonneg h0 (add_nonneg (add_nonneg (add_nonneg t5 h2') ha) hg)
    linarith
  refine false_of_le_aux hΛpos hlQ₀ hZ0 hS hD ?_ hΘ₂
  simp only [Fintype.card_fin] at h3
  linarith [show -(↑(finrank ℚ K) * Λ * (↑m * (10 * ↑n * ε - δ / (↑n *
      ↑(Fintype.card (Set.powersetCard (Fin n) (n - k))))))) = Λ * (↑(finrank ℚ K) * ↑m *
        (δ / (↑n * ↑(Fintype.card (Set.powersetCard (Fin n) (n - k)))) - 10 * ↑n * ε)) by ring]

/-- **EF13 §14: no chain of exceptional `Q`.** Let `(L, c)` satisfy (8.3), (8.4), (8.8) at `v₀`,
(8.9), and let `Q_0, …, Q_{m-1}` share the gap of Lemma 9.4 at the same `0 < k < n`, with
`log Q_{h+1} ≥ (4m/ε) log Q_h`, the size conditions of `exists_wedgePoints`, and `Q_0` so large
that Prop. 12.1 applies (`hΘ₁`) and the product formula fails (`hΘ₂`). Then this is impossible.
Here `N = C(n, n-k)`, `Y` is the coefficient of `Σ r` in Prop. 13.6 (iii), `Y₂` bounds the height
of `invTuple`, `G` bounds the grid (14.7) and `Z` collects the logarithms of (14.14)–(14.16). -/
theorem false_of_chain (hLs : L.IsNormalSemistable c Ω) {v₀ : FinitePlace K}
    (hL₀ : L.fin v₀ = 1) (hc₀ : c.fin v₀ = 0) (hn : 2 ≤ n) {R : ℕ} (hR : #L.forms ≤ R)
    (hnR : n ≤ R) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1) {m : ℕ} (hm1 : 1 ≤ m)
    (hm : 2 * (#L.matSet * (n / ε + 2) ^ n + 1) ≤ Real.exp (m * ε ^ 2 / 2))
    (k : Fin n) (hk : 0 < (k : ℕ)) {Q : Fin m → ℝ} (hQ : ∀ h, 1 < Q h)
    (hω : ∀ i j : Fin m, (i : ℕ) + 1 = j → 4 * m / ε * Real.log (Q i) ≤ Real.log (Q j))
    (hgap : ∀ h, L.successiveInf (c.weight (zero_lt_one.trans (hQ h))) Ω k ≤
      Q h ^ (-(δ / (n - 1))) * L.successiveInf (c.weight (zero_lt_one.trans (hQ h))) Ω (k + 1))
    (hQ₁ : ∀ h, n * L.absFormHeight ^ ((L.forms.card.choose n : ℕ) : ℝ) ≤
      Q h ^ (1 / (3 * n) : ℝ))
    (hQ₂ : ∀ h, √2 ^ (n * (n - 1)) * L.absDet ≤ Q h ^ (1 / 6 : ℝ))
    (hQ₃ : ∀ h, (3 : ℝ) ^ (n ^ 3) ≤ Q h ^ (1 / 2 : ℝ))
    (hQ₄ : ∀ h, (3 ^ (n ^ 3) * (√2 ^ (n * (n - 1)) * L.absFormHeight)) ^ (2 ^ n) ≤
      Q h ^ (δ / (n * (n - 1))))
    (hbig : ∀ h, (2 ^ (3 * n ^ 2) * L.absFormHeight) ^ (3 * n * R ^ n) ≤ Q h ^ δ)
    {N d Y Y₂ G Z : ℝ} (hN : N = Fintype.card (Set.powersetCard (Fin n) (n - k)))
    (hd : d = finrank ℚ K)
    (hY : Y = d / 2 * N + d * Real.log N + d * Real.log (n - k : ℕ).factorial +
      2 * (n - k : ℕ) * #L.matSet * Real.log L.mulFormHeight)
    (hY₂ : Y₂ = d * Real.log (n - k : ℕ).factorial +
      2 * (n - k : ℕ) * #L.matSet * Real.log L.mulFormHeight)
    (hG : G = (N - 1) * ((N - 1) / ε + 1))
    (hZ : Z = Y + Y₂ + d * (2 * N * Real.log 2 + Real.log 2 + Real.log N + Real.log G))
    (hΘ₁ : d * Real.log N + (N - 1) * (m / ε) ^ m * (20 * m ^ 3 * d + m / 2 + 2 * m ^ 2 * Y) <
      Real.log (Q ⟨0, hm1⟩) * (d * δ / (3 * R ^ n)))
    (hΘ₂ : 1 / 2 + 2 * m * Z < Real.log (Q ⟨0, hm1⟩) * (d * m * (δ / (n * N) - 10 * n * ε))) :
    False := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hc0 : ∀ v, ∑ i, c.vec v i = 0 := by
    rintro (v | v)
    exacts [hLs.sum_arch v, hLs.sum_fin v]
  refine L.false_of_chain_family hL₀ hn hR hnR hδ hε hε1 hm1 (fun _ ↦ c) (fun _ ↦ hLs)
    (fun _ ↦ hc₀) (γ := fun v ↦ ⨆ i, c.vec v i)
    (fun _ _ i ↦ le_ciSup (Finite.bddAbove_range _) i)
    (fun v ↦ FormExponent.iSup_vec_nonneg (hc0 v)) ?_ hLs.sum_iSup_le
    (by simp [FormExponent.vec, hc₀])
    k hk (fun r hr e he hes ↦ L.exists_auxiliaryPolynomial_hasseDeriv (κ := Fin m) hL₀ hc0
      (by omega) (by simpa using (show n - (k : ℕ) < n by omega)) hr hε (by simpa using hm) e he
      hes) hQ hω hgap hQ₁ hQ₂ hQ₃ hQ₄ hbig hN hd hY hY₂ hG hZ hΘ₁ hΘ₂
  refine c.finite_setOf_fin_ne_zero.subset fun v hv ↦ ?_
  by_contra hcon
  exact hv (by simp [FormExponent.vec, show c.fin v = 0 from not_not.mp hcon])

end NumberField.FormSystem

end
end IntervalSource114

-- Upstream file QuantitativeSubspace/FormSemistableGap.lean
section IntervalSource115
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.


/-!
# EF13 Theorem 8.1 and the semistable gap

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, Theorem 8.1.

* `Real.exists_cover_of_not_chain`: a set of reals `> 1` without an `ω`-chain of length `M`
  (`log q_{i+1} ≥ ω log q_i`) lies in `M - 1` intervals `[a, a^{2ω}]`.
* `Real.exists_subchain`: the pigeonhole step, a chain of length `K m + 1` coloured by `K`
  colours has a monochromatic subchain of length `m + 1`.
* The size conditions on `Q` of §§9–13 and the two thresholds of §14 from `log Q ≥ log C₂`:
  `FormSystem.sqrt_pow_le_absDet_mul`, …, `FormSystem.thetaOne_lt`, `FormSystem.thetaTwo_lt`.
* The parameters `gapEps` (`ε`), `gapBlocks` (`m`), `gapRatio` (`ω = 4m/ε`), `gapIntervals`
  (`(n - 1)(m - 1)`) and `gapThreshold` (`log C₂`, linear in `log H_L`).
* **Theorem 8.1**: `FormSystem.exists_intervals`.
* `NumberField.semistableGap`: `SemistableGap K Ω` for `K : Type` and `Ω` algebraically closed,
  the hypothesis of Thm 16.1 (Q3.5), Prop. 17.5 (Q3.6) and Lemmas 18.1–18.4 (Q3.7), which all
  assume `IsAlgClosed Ω`; pass `semistableGap K Ω`.

## Implementation notes

The constants are this file's, not EF13's: `ε = δ/(40 n² 2ⁿ)` (EF13: `δ/(11 n² 2^{n-1})`),
`m` from the explicit count of Prop. 13.6, intervals `[a, a^{2ω}]` with `ω = 4m/ε` (EF13:
`[Q_h, Q_h^{ω₂})`, `ω₂ = m₂^{5/2}`), and `C₂ = exp(gapThreshold)`. The exponent `2ω` instead of
`ω` comes from the covering: the infimum of the exceptional set need not be exceptional.

This is milestone Q4.1d of `QuantitativeSubspace/README.md`.
-/



open Finset Module Real

namespace Real

/-- An `ω`-chain of length `M` in `S`: `q_0, …, q_{M-1} ∈ S` with `ω log q_i ≤ log q_{i+1}`. -/
def IsLogChain (S : Set ℝ) (ω : ℝ) {M : ℕ} (q : Fin M → ℝ) : Prop :=
  (∀ i, q i ∈ S) ∧ ∀ i j : Fin M, (i : ℕ) + 1 = j → ω * Real.log (q i) ≤ Real.log (q j)

/-- **The covering of EF13 (8.10).** A set `S` of reals `> 1`, bounded below away from `1`, with
no `ω`-chain of length `M ≥ 1` lies in `M - 1` intervals `[a_i, a_i^{2ω}]`, `a_i > 1`. -/
theorem exists_cover_of_not_chain {ω : ℝ} (hω : 0 ≤ ω) {T : ℝ} (hT : 1 < T) :
    ∀ (M : ℕ) (S : Set ℝ), (∀ q ∈ S, T ≤ q) →
      (∀ q : Fin (M + 1) → ℝ, ¬ IsLogChain S ω q) →
      ∃ a : Fin M → ℝ, (∀ i, 1 < a i) ∧ ∀ q ∈ S, ∃ i, a i ≤ q ∧ q ≤ a i ^ (2 * ω) := by
  intro M
  induction M with
  | zero =>
    intro S _ hS
    refine ⟨Fin.elim0, fun i ↦ i.elim0, fun q hq ↦ ?_⟩
    exact absurd ⟨fun _ ↦ hq, fun i j hij ↦ by omega⟩ (hS fun _ ↦ q)
  | succ M ih =>
    intro S hST hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ ↦ T, fun _ ↦ hT, fun q hq ↦ hq.elim⟩
    have hbdd : BddBelow S := ⟨T, hST⟩
    set q₀ := sInf S
    have hq₀T : T ≤ q₀ := le_csInf hne hST
    have hq₀ : 1 < q₀ := hT.trans_le hq₀T
    -- a point `s₀ ∈ S` with `s₀ < q₀²`
    obtain ⟨s₀, hs₀S, hs₀⟩ := exists_lt_of_csInf_lt hne
      (show q₀ < q₀ ^ 2 by nlinarith)
    have hs₀1 : 1 < s₀ := hT.trans_le (hST s₀ hs₀S)
    set S' := {q ∈ S | ω * Real.log s₀ ≤ Real.log q}
    have hS' : ∀ q : Fin (M + 1) → ℝ, ¬ IsLogChain S' ω q := by
      intro q hq
      refine hS (Fin.cons s₀ q) ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · refine Fin.cases hs₀S (fun i ↦ (hq.1 i).1) i
      · obtain ⟨j, rfl⟩ : ∃ j' : Fin (M + 1), j = j'.succ :=
          ⟨j.pred (by intro h; rw [h] at hij; simp at hij), by simp⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
        · have : j = 0 := Fin.ext (by simp at hij; omega)
          subst this
          simpa using (hq.1 0).2
        · simpa using hq.2 i j (by simpa using hij)
    obtain ⟨a, ha1, ha⟩ := ih S' (fun q hq ↦ hST q hq.1) hS'
    refine ⟨Fin.cons q₀ a, fun i ↦ Fin.cases hq₀ ha1 i, fun q hq ↦ ?_⟩
    by_cases hq' : ω * Real.log s₀ ≤ Real.log q
    · obtain ⟨i, hi⟩ := ha q ⟨hq, hq'⟩
      exact ⟨i.succ, by simpa using hi⟩
    · refine ⟨0, by simpa using csInf_le hbdd hq, ?_⟩
      simp only [Fin.cons_zero]
      have hq1 : 0 < q := zero_lt_one.trans (hT.trans_le (hST q hq))
      rw [← Real.log_le_log_iff hq1 (Real.rpow_pos_of_pos (zero_lt_one.trans hq₀) _),
        Real.log_rpow (zero_lt_one.trans hq₀)]
      have h1 : Real.log s₀ ≤ 2 * Real.log q₀ := by
        rw [← Real.log_rpow (zero_lt_one.trans hq₀)]
        exact Real.log_le_log (zero_lt_one.trans hs₀1) (by exact_mod_cast hs₀.le)
      nlinarith [mul_le_mul_of_nonneg_left h1 hω]

/-- Along an `ω`-chain of reals `> 1` with `ω ≥ 1`, `ω log q_i ≤ log q_j` for all `i < j`. -/
theorem IsLogChain.mul_log_le {S : Set ℝ} {ω : ℝ} (hω1 : 1 ≤ ω) (hS1 : ∀ q ∈ S, 1 < q) {M : ℕ}
    {q : Fin M → ℝ} (hq : IsLogChain S ω q) {i j : Fin M} (hij : i < j) :
    ω * Real.log (q i) ≤ Real.log (q j) := by
  have key : ∀ t : ℕ, ∀ j : Fin M, (j : ℕ) = i + t + 1 →
      ω * Real.log (q i) ≤ Real.log (q j) := by
    intro t
    induction t with
    | zero => exact fun j hj ↦ hq.2 i j (by omega)
    | succ t ih =>
      intro j hj
      have hj' : (i : ℕ) + t + 1 < M := by omega
      set j' : Fin M := ⟨i + t + 1, hj'⟩
      have h1 := ih j' rfl
      have h2 : 0 ≤ Real.log (q j') := (Real.log_pos (hS1 _ (hq.1 j'))).le
      have h3 := hq.2 j' j (by simp [j']; omega)
      nlinarith
  exact key (j - i - 1) j (by have := Fin.lt_def.mp hij; omega)

/-- **Pigeonhole for chains.** An `ω`-chain of length `K m + 1` coloured by at most `K` colours
has a monochromatic `ω`-subchain of length `m + 1`. -/
theorem exists_subchain {S : Set ℝ} {ω : ℝ} (hω1 : 1 ≤ ω) (hS1 : ∀ q ∈ S, 1 < q) {K m : ℕ}
    {q : Fin (K * m + 1) → ℝ} (hq : IsLogChain S ω q) (col : Fin (K * m + 1) → ℕ)
    (t : Finset ℕ) (hcol : ∀ i, col i ∈ t) (ht : #t ≤ K) :
    ∃ c ∈ t, ∃ g : Fin (m + 1) → Fin (K * m + 1), (∀ a, col (g a) = c) ∧
      IsLogChain S ω (q ∘ g) := by
  classical
  obtain ⟨c, hc, hcard⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (univ : Finset (Fin (K * m + 1)))) (fun i _ ↦ hcol i)
    (show #t * m < #(univ : Finset (Fin (K * m + 1))) by
      rw [card_univ, Fintype.card_fin]
      have := Nat.mul_le_mul_right m ht
      omega)
  set Fc := {x ∈ (univ : Finset (Fin (K * m + 1))) | col x = c}
  set e := Fc.orderEmbOfFin rfl
  set g : Fin (m + 1) → Fin (K * m + 1) := fun a ↦ e (Fin.castLE hcard a)
  refine ⟨c, hc, g, fun a ↦ ?_, fun a ↦ hq.1 _, fun a b hab ↦ ?_⟩
  · have := Fc.orderEmbOfFin_mem rfl (Fin.castLE hcard a)
    exact (mem_filter.mp this).2
  · refine hq.mul_log_le hω1 hS1 (e.strictMono ?_)
    rw [Fin.lt_def]
    simp only [Fin.val_castLE]
    omega

end Real

/-! ### The size conditions on `Q` -/

namespace NumberField.FormSystem

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (L : FormSystem K (Fin n))

theorem one_le_absFormHeight : 1 ≤ L.absFormHeight :=
  Real.one_le_rpow L.one_le_mulFormHeight (by positivity)

theorem log_mulFormHeight :
    Real.log L.mulFormHeight = finrank ℚ K * Real.log L.absFormHeight := by
  have hd : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [absFormHeight, Real.log_rpow (zero_lt_one.trans_le L.one_le_mulFormHeight),
    mul_inv_cancel_left₀ hd]

/-- `X ≤ Q^a` from `log X ≤ a log Q`. -/
private theorem le_rpow_of_log_le {X a Q : ℝ} (hX : 0 < X) (hQ : 0 < Q)
    (h : Real.log X ≤ a * Real.log Q) : X ≤ Q ^ a := by
  rwa [← Real.log_le_log_iff hX (Real.rpow_pos_of_pos hQ _), Real.log_rpow hQ]

private theorem log_le_self' {x : ℝ} (hx : 0 < x) : Real.log x ≤ x := by
  have := Real.log_le_sub_one_of_pos hx
  linarith

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

variable {L} {R : ℕ}

/-- `C(r, n) ≤ Rⁿ` for `r ≤ R`. -/
private theorem choose_le_pow {R : ℕ} (hR : #L.forms ≤ R) :
    ((L.forms.card.choose n : ℕ) : ℝ) ≤ (R : ℝ) ^ n := by
  exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hR n)

/-- Lemma 9.4's `√n^n ≤ Δ_L Q^δ`, from `(n² + Rⁿ log H_L)/δ ≤ log Q`. -/
theorem sqrt_pow_le_absDet_mul (hn : 1 ≤ n) {R : ℕ} (hR : #L.forms ≤ R) {δ Q : ℝ} (hδ : 0 < δ)
    (hQ : 1 < Q) (h : (n ^ 2 + R ^ n * Real.log L.absFormHeight) / δ ≤ Real.log Q) :
    √n ^ n ≤ L.absDet * Q ^ δ := by
  have hQ0 : 0 < Q := zero_lt_one.trans hQ
  have hH := L.one_le_absFormHeight
  have hℓ := Real.log_nonneg hH
  have hΔ := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans_le hH) _)
    L.absFormHeight_rpow_le_absDet
  rw [Real.log_rpow (zero_lt_one.trans_le hH), Fintype.card_fin] at hΔ
  have hC := choose_le_pow (L := L) hR
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.log_le_log_iff (by positivity) (mul_pos L.absDet_pos (Real.rpow_pos_of_pos hQ0 _)),
    Real.log_mul L.absDet_pos.ne' (Real.rpow_pos_of_pos hQ0 _).ne', Real.log_rpow hQ0,
    Real.log_pow, Real.log_sqrt hn0.le]
  have h1 : Real.log n / 2 ≤ n := by linarith [log_le_self' hn0]
  have h2 := (div_le_iff₀ hδ).mp h
  have h3 : (n : ℝ) * (Real.log n / 2) ≤ n * n := mul_le_mul_of_nonneg_left h1 hn0.le
  have h4 : ((L.forms.card.choose n : ℕ) : ℝ) * Real.log L.absFormHeight ≤
      (R : ℝ) ^ n * Real.log L.absFormHeight := mul_le_mul_of_nonneg_right hC hℓ
  nlinarith

/-- (9.x) `n H_L^{C(r,n)} ≤ Q^{1/3n}`, from `3n² + 3n Rⁿ log H_L ≤ log Q`. -/
theorem mul_rpow_le_rpow_one_div (hn : 1 ≤ n) {R : ℕ} (hR : #L.forms ≤ R) {Q : ℝ} (hQ : 1 < Q)
    (h : 3 * n ^ 2 + 3 * n * R ^ n * Real.log L.absFormHeight ≤ Real.log Q) :
    n * L.absFormHeight ^ ((L.forms.card.choose n : ℕ) : ℝ) ≤ Q ^ (1 / (3 * n) : ℝ) := by
  have hQ0 : 0 < Q := zero_lt_one.trans hQ
  have hH := L.one_le_absFormHeight
  have hℓ := Real.log_nonneg hH
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine le_rpow_of_log_le (by positivity) hQ0 ?_
  rw [Real.log_mul hn0.ne' (Real.rpow_pos_of_pos (zero_lt_one.trans_le hH) _).ne',
    Real.log_rpow (zero_lt_one.trans_le hH)]
  have h4 : ((L.forms.card.choose n : ℕ) : ℝ) * Real.log L.absFormHeight ≤
      (R : ℝ) ^ n * Real.log L.absFormHeight := mul_le_mul_of_nonneg_right (choose_le_pow hR) hℓ
  have h5 := log_le_self' hn0
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  nlinarith

/-- `√2^{n(n-1)} Δ_L ≤ Q^{1/6}`, from `3n² + 6 log H_L ≤ log Q`. -/
theorem sqrt_two_pow_mul_absDet_le {Q : ℝ} (hQ : 1 < Q)
    (h : 3 * n ^ 2 + 6 * Real.log L.absFormHeight ≤ Real.log Q) :
    √2 ^ (n * (n - 1)) * L.absDet ≤ Q ^ (1 / 6 : ℝ) := by
  have hQ0 : 0 < Q := zero_lt_one.trans hQ
  refine le_rpow_of_log_le (mul_pos (by positivity) L.absDet_pos) hQ0 ?_
  rw [Real.log_mul (by positivity) L.absDet_pos.ne', Real.log_pow,
    Real.log_sqrt zero_le_two]
  have h1 := Real.log_le_log L.absDet_pos L.absDet_le_absFormHeight
  have h2 : ((n * (n - 1) : ℕ) : ℝ) ≤ n ^ 2 := by
    exact_mod_cast (Nat.mul_le_mul_left n (Nat.sub_le n 1)).trans_eq (sq n).symm
  have h3 := log_two_le_one
  have h4 : ((n * (n - 1) : ℕ) : ℝ) * (Real.log 2 / 2) ≤ n ^ 2 * (1 / 2) :=
    mul_le_mul h2 (by linarith) (by positivity [Real.log_nonneg one_le_two]) (by positivity)
  nlinarith

/-- `3^{n³} ≤ Q^{1/2}`, from `4n³ ≤ log Q`. -/
theorem three_pow_le_rpow {Q : ℝ} (hQ : 1 < Q) (h : 4 * n ^ 3 ≤ Real.log Q) :
    (3 : ℝ) ^ (n ^ 3) ≤ Q ^ (1 / 2 : ℝ) := by
  refine le_rpow_of_log_le (by positivity) (zero_lt_one.trans hQ) ?_
  rw [Real.log_pow]
  have h1 : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
  have h2 : ((n ^ 3 : ℕ) : ℝ) * Real.log 3 ≤ n ^ 3 * 2 := by
    push_cast
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith

/-- (11.21)'s condition `(3^{n³} 2^{n(n-1)/2} H_L)^{2ⁿ} ≤ Q^{δ/n(n-1)}`, from
`n² 2ⁿ (3n³ + log H_L)/δ ≤ log Q`. -/
theorem pow_le_rpow_of_eleven (hn : 2 ≤ n) {δ Q : ℝ} (hδ : 0 < δ) (hQ : 1 < Q)
    (h : n ^ 2 * 2 ^ n * (3 * n ^ 3 + Real.log L.absFormHeight) / δ ≤ Real.log Q) :
    (3 ^ (n ^ 3) * (√2 ^ (n * (n - 1)) * L.absFormHeight)) ^ (2 ^ n) ≤
      Q ^ (δ / (n * (n - 1))) := by
  have hQ0 : 0 < Q := zero_lt_one.trans hQ
  have hH := L.one_le_absFormHeight
  have hℓ := Real.log_nonneg hH
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnn : (0 : ℝ) < n * (n - 1) := by nlinarith
  refine le_rpow_of_log_le (by positivity) hQ0 ?_
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_sqrt zero_le_two, div_mul_eq_mul_div, le_div_iff₀ hnn]
  have h1 : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
  have h2 := log_two_le_one
  have hl2 := Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
  have h3 : ((n * (n - 1) : ℕ) : ℝ) ≤ n ^ 2 := by
    exact_mod_cast (Nat.mul_le_mul_left n (Nat.sub_le n 1)).trans_eq (sq n).symm
  have h4 : ((n ^ 3 : ℕ) : ℝ) * Real.log 3 ≤ 2 * n ^ 3 := by
    push_cast
    nlinarith [show (0 : ℝ) ≤ n ^ 3 by positivity]
  have h5 : ((n * (n - 1) : ℕ) : ℝ) * (Real.log 2 / 2) ≤ n ^ 3 := by
    have : (n : ℝ) ^ 2 ≤ n ^ 3 := by nlinarith
    nlinarith [show (0 : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) by positivity]
  have hin : ((n ^ 3 : ℕ) : ℝ) * Real.log 3 + (((n * (n - 1) : ℕ) : ℝ) * (Real.log 2 / 2) +
      Real.log L.absFormHeight) ≤ 3 * n ^ 3 + Real.log L.absFormHeight := by linarith
  have h6 := (div_le_iff₀ hδ).mp h
  have h7 : (n : ℝ) * (n - 1) ≤ n ^ 2 := by nlinarith
  have h8 : (0 : ℝ) ≤ 3 * n ^ 3 + Real.log L.absFormHeight := by positivity
  have h9 : ((2 ^ n : ℕ) : ℝ) = 2 ^ n := by push_cast; ring
  rw [h9]
  calc (2 : ℝ) ^ n * (((n ^ 3 : ℕ) : ℝ) * Real.log 3 + (((n * (n - 1) : ℕ) : ℝ) *
        (Real.log 2 / 2) + Real.log L.absFormHeight)) * (n * (n - 1))
      ≤ 2 ^ n * (3 * n ^ 3 + Real.log L.absFormHeight) * n ^ 2 := by
        gcongr
    _ = n ^ 2 * 2 ^ n * (3 * n ^ 3 + Real.log L.absFormHeight) := by ring
    _ ≤ Real.log Q * δ := h6
    _ = δ * Real.log Q := by ring

/-- Lemma 10.3's condition `(2^{3n²} H_L)^{3n Rⁿ} ≤ Q^δ`, from
`3n Rⁿ (3n² + log H_L)/δ ≤ log Q`. -/
theorem pow_le_rpow_of_ten {R : ℕ} {δ Q : ℝ} (hδ : 0 < δ) (hQ : 1 < Q)
    (h : 3 * n * R ^ n * (3 * n ^ 2 + Real.log L.absFormHeight) / δ ≤ Real.log Q) :
    (2 ^ (3 * n ^ 2) * L.absFormHeight) ^ (3 * n * R ^ n) ≤ Q ^ δ := by
  have hQ0 : 0 < Q := zero_lt_one.trans hQ
  have hH := L.one_le_absFormHeight
  have hℓ := Real.log_nonneg hH
  refine le_rpow_of_log_le (by positivity) hQ0 ?_
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h2 := log_two_le_one
  have h6 := (div_le_iff₀ hδ).mp h
  have h3 : ((3 * n ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ 3 * n ^ 2 := by
    push_cast
    nlinarith [show (0 : ℝ) ≤ n ^ 2 by positivity]
  have h4 : ((3 * n * R ^ n : ℕ) : ℝ) = 3 * n * R ^ n := by push_cast; ring
  rw [h4]
  calc (3 * n * R ^ n : ℝ) * (((3 * n ^ 2 : ℕ) : ℝ) * Real.log 2 + Real.log L.absFormHeight)
      ≤ 3 * n * R ^ n * (3 * n ^ 2 + Real.log L.absFormHeight) := by gcongr
    _ ≤ Real.log Q * δ := h6
    _ = δ * Real.log Q := by ring

/-- The common bounds behind `hΘ₁`, `hΘ₂`: for `1 ≤ p < n`, `N = C(n, p)`, `#matSet ≤ Rⁿ`. -/
private theorem coeff_bounds (hR : #L.forms ≤ R) {p : ℕ} (hp : 1 ≤ p) (hpn : p < n) :
    (1 : ℝ) ≤ Fintype.card (Set.powersetCard (Fin n) p) ∧
      (Fintype.card (Set.powersetCard (Fin n) p) : ℝ) ≤ 2 ^ n ∧
      Real.log (p.factorial : ℕ) ≤ n ^ 2 ∧ (2 * p * #L.matSet : ℝ) ≤ 2 * n * R ^ n := by
  have hNσ : Fintype.card (Set.powersetCard (Fin n) p) = n.choose p := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hNσ]
    exact_mod_cast Nat.choose_pos hpn.le
  · rw [hNσ]
    exact_mod_cast Nat.choose_le_two_pow n p
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hpn
    have h1 : (p.factorial : ℝ) ≤ (n : ℝ) ^ n := by
      exact_mod_cast (Nat.factorial_le_pow p).trans
        ((Nat.pow_le_pow_left hpn.le p).trans (Nat.pow_le_pow_right (by omega) hpn.le))
    calc Real.log (p.factorial : ℕ) ≤ Real.log ((n : ℝ) ^ n) :=
          Real.log_le_log (by exact_mod_cast Nat.factorial_pos p) h1
      _ = n * Real.log n := by rw [Real.log_pow]
      _ ≤ n * n := mul_le_mul_of_nonneg_left (log_le_self' hn0) hn0.le
      _ = n ^ 2 := by ring
  · have h1 : #L.matSet ≤ R ^ n :=
      (L.card_matSet_le.trans_eq (by rw [Fintype.card_fin])).trans (Nat.pow_le_pow_left hR n)
    have h2 : (p : ℝ) ≤ n := by exact_mod_cast hpn.le
    have h3 : (#L.matSet : ℝ) ≤ (R : ℝ) ^ n := by exact_mod_cast h1
    have : (2 * p : ℝ) ≤ 2 * n := by linarith
    calc (2 * p * #L.matSet : ℝ) ≤ 2 * n * R ^ n :=
          mul_le_mul this h3 (Nat.cast_nonneg _) (by positivity)

/-- The coefficient `Y` of Prop. 13.6 (iii) is at most `[K:ℚ] (2·2ⁿ + n² + 2n Rⁿ log H_L)`. -/
private theorem Y_le (hR : #L.forms ≤ R) {p : ℕ} (hp : 1 ≤ p) (hpn : p < n) :
    (finrank ℚ K : ℝ) / 2 * Fintype.card (Set.powersetCard (Fin n) p) +
        finrank ℚ K * Real.log (Fintype.card (Set.powersetCard (Fin n) p)) +
        finrank ℚ K * Real.log (p.factorial : ℕ) +
        2 * p * #L.matSet * Real.log L.mulFormHeight ≤
      finrank ℚ K * (2 * 2 ^ n + n ^ 2 + 2 * n * R ^ n * Real.log L.absFormHeight) := by
  obtain ⟨hN1, hN, hfac, hmat⟩ := coeff_bounds hR hp hpn
  have hℓ := Real.log_nonneg L.one_le_absFormHeight
  have hd : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  have hlN := log_le_self' (zero_lt_one.trans_le hN1)
  rw [log_mulFormHeight]
  have h1 : (2 * p * #L.matSet : ℝ) * (finrank ℚ K * Real.log L.absFormHeight) ≤
      2 * n * R ^ n * (finrank ℚ K * Real.log L.absFormHeight) :=
    mul_le_mul_of_nonneg_right hmat (mul_nonneg hd hℓ)
  have h2 : (finrank ℚ K : ℝ) * Real.log (Fintype.card (Set.powersetCard (Fin n) p)) ≤
      finrank ℚ K * 2 ^ n := mul_le_mul_of_nonneg_left (hlN.trans hN) hd
  have h3 : (finrank ℚ K : ℝ) * Real.log (p.factorial : ℕ) ≤ finrank ℚ K * n ^ 2 :=
    mul_le_mul_of_nonneg_left hfac hd
  have h4 : (finrank ℚ K : ℝ) / 2 * Fintype.card (Set.powersetCard (Fin n) p) ≤
      finrank ℚ K * 2 ^ n := by nlinarith
  nlinarith

/-- The constant term of the threshold for Prop. 12.1 (`hΘ₁`). -/
noncomputable def thetaOneA (n m : ℕ) (ε : ℝ) : ℝ :=
  2 ^ n + 2 ^ n * (m / ε) ^ m * (20 * m ^ 3 + m + 2 * m ^ 2 * (2 * 2 ^ n + n ^ 2))

/-- The coefficient of `log H_L` in the threshold for Prop. 12.1 (`hΘ₁`). -/
noncomputable def thetaOneB (n m R : ℕ) (ε : ℝ) : ℝ :=
  2 ^ n * (m / ε) ^ m * (2 * m ^ 2 * (2 * n * R ^ n))

/-- `hΘ₁` of `false_of_chain` from `(3Rⁿ/δ)(A + B log H_L + 1) ≤ log Q_0`. -/
theorem thetaOne_lt (hR : #L.forms ≤ R) (hR1 : 1 ≤ R) {p : ℕ} (hp : 1 ≤ p) (hpn : p < n)
    {m : ℕ} {ε δ Q : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (h : 3 * R ^ n / δ * (thetaOneA n m ε + thetaOneB n m R ε * Real.log L.absFormHeight + 1) ≤
      Real.log Q) :
    (finrank ℚ K : ℝ) * Real.log (Fintype.card (Set.powersetCard (Fin n) p)) +
      ((Fintype.card (Set.powersetCard (Fin n) p) : ℝ) - 1) * (m / ε) ^ m *
        (20 * m ^ 3 * finrank ℚ K + m / 2 + 2 * m ^ 2 *
          ((finrank ℚ K : ℝ) / 2 * Fintype.card (Set.powersetCard (Fin n) p) +
            finrank ℚ K * Real.log (Fintype.card (Set.powersetCard (Fin n) p)) +
            finrank ℚ K * Real.log (p.factorial : ℕ) +
            2 * p * #L.matSet * Real.log L.mulFormHeight)) <
      Real.log Q * (finrank ℚ K * δ / (3 * R ^ n)) := by
  obtain ⟨hN1, hN, -, -⟩ := coeff_bounds hR hp hpn
  have hY := Y_le hR hp hpn
  have hℓ := Real.log_nonneg L.one_le_absFormHeight
  have hd : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hR0 : (0 : ℝ) < (R : ℝ) ^ n := by positivity
  have hμ : (0 : ℝ) ≤ (m / ε) ^ m := by positivity
  set d : ℝ := (finrank ℚ K : ℝ)
  set N : ℝ := (Fintype.card (Set.powersetCard (Fin n) p) : ℝ)
  set ℓ := Real.log L.absFormHeight
  set μ := ((m : ℝ) / ε) ^ m
  set Yb := 2 * 2 ^ n + (n : ℝ) ^ 2 + 2 * n * R ^ n * ℓ
  have hYb : 0 ≤ Yb := by positivity
  have hlN : Real.log N ≤ 2 ^ n := (log_le_self' (zero_lt_one.trans_le hN1)).trans hN
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have e1 : (m : ℝ) / 2 ≤ m * d := by nlinarith
  have hinner : 20 * m ^ 3 * d + m / 2 + 2 * m ^ 2 *
      (d / 2 * N + d * Real.log N + d * Real.log (p.factorial : ℕ) +
        2 * p * #L.matSet * Real.log L.mulFormHeight) ≤
      d * (20 * m ^ 3 + m + 2 * m ^ 2 * Yb) := by
    have := mul_le_mul_of_nonneg_left hY (by positivity : (0 : ℝ) ≤ 2 * m ^ 2)
    nlinarith
  have hinner0 : 0 ≤ d * (20 * m ^ 3 + m + 2 * m ^ 2 * Yb) := by positivity
  have hLHS : d * Real.log N + (N - 1) * μ * (20 * m ^ 3 * d + m / 2 + 2 * m ^ 2 *
      (d / 2 * N + d * Real.log N + d * Real.log (p.factorial : ℕ) +
        2 * p * #L.matSet * Real.log L.mulFormHeight)) ≤
      d * (thetaOneA n m ε + thetaOneB n m R ε * ℓ) := by
    have h1 : d * Real.log N ≤ d * 2 ^ n := mul_le_mul_of_nonneg_left hlN (by linarith)
    have h2 : (N - 1) * μ ≤ 2 ^ n * μ := mul_le_mul_of_nonneg_right (by linarith) hμ
    have h3 : (N - 1) * μ * (20 * m ^ 3 * d + m / 2 + 2 * m ^ 2 *
        (d / 2 * N + d * Real.log N + d * Real.log (p.factorial : ℕ) +
          2 * p * #L.matSet * Real.log L.mulFormHeight)) ≤
        2 ^ n * μ * (d * (20 * m ^ 3 + m + 2 * m ^ 2 * Yb)) :=
      (mul_le_mul_of_nonneg_left hinner (mul_nonneg (by linarith) hμ)).trans
        (mul_le_mul_of_nonneg_right h2 hinner0)
    have e : d * (thetaOneA n m ε + thetaOneB n m R ε * ℓ) =
        d * 2 ^ n + 2 ^ n * μ * (d * (20 * m ^ 3 + m + 2 * m ^ 2 * Yb)) := by
      simp only [thetaOneA, thetaOneB, Yb, μ]
      ring
    linarith
  have hRHS : d * (thetaOneA n m ε + thetaOneB n m R ε * ℓ + 1) ≤
      Real.log Q * (d * δ / (3 * R ^ n)) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at h
    have := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ d)
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith
  nlinarith

/-- The constant term of the threshold for the product formula (`hΘ₂`). -/
noncomputable def thetaTwoA (n : ℕ) (ε : ℝ) : ℝ :=
  5 * 2 ^ n + 2 * n ^ 2 + 1 + 2 ^ n * (2 ^ n / ε + 1)

/-- The coefficient of `log H_L` in the threshold for the product formula (`hΘ₂`). -/
noncomputable def thetaTwoB (n R : ℕ) : ℝ := 4 * n * R ^ n

/-- `hΘ₂` of `false_of_chain` from `(2n 2ⁿ/δ)(1 + 2A + 2B log H_L) ≤ log Q_0`, with
`40 n² 2ⁿ ε ≤ δ`. -/
theorem thetaTwo_lt (hR : #L.forms ≤ R) {p : ℕ} (hp : 1 ≤ p) (hpn : p < n) {m : ℕ}
    (hm1 : 1 ≤ m) {ε δ Q : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hεδ : 40 * n ^ 2 * 2 ^ n * ε ≤ δ)
    (h : 2 * n * 2 ^ n / δ * (1 + 2 * thetaTwoA n ε + 2 * thetaTwoB n R *
      Real.log L.absFormHeight) ≤ Real.log Q) :
    1 / 2 + 2 * m * (((finrank ℚ K : ℝ) / 2 * Fintype.card (Set.powersetCard (Fin n) p) +
        finrank ℚ K * Real.log (Fintype.card (Set.powersetCard (Fin n) p)) +
        finrank ℚ K * Real.log (p.factorial : ℕ) +
        2 * p * #L.matSet * Real.log L.mulFormHeight) +
      (finrank ℚ K * Real.log (p.factorial : ℕ) +
        2 * p * #L.matSet * Real.log L.mulFormHeight) +
      finrank ℚ K * (2 * Fintype.card (Set.powersetCard (Fin n) p) * Real.log 2 +
        Real.log 2 + Real.log (Fintype.card (Set.powersetCard (Fin n) p)) +
        Real.log ((Fintype.card (Set.powersetCard (Fin n) p) - 1) *
          ((Fintype.card (Set.powersetCard (Fin n) p) - 1) / ε + 1)))) <
      Real.log Q * (finrank ℚ K * m *
        (δ / (n * Fintype.card (Set.powersetCard (Fin n) p)) - 10 * n * ε)) := by
  obtain ⟨hN1, hN, hfac, hmat⟩ := coeff_bounds hR hp hpn
  have hY := Y_le hR hp hpn
  have hℓ := Real.log_nonneg L.one_le_absFormHeight
  have hd : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hpn
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  rw [log_mulFormHeight] at hY ⊢
  set d : ℝ := (finrank ℚ K : ℝ)
  set N : ℝ := (Fintype.card (Set.powersetCard (Fin n) p) : ℝ)
  set ℓ := Real.log L.absFormHeight
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  -- `Z ≤ d (A + B ℓ)`
  have hY₂ : d * Real.log (p.factorial : ℕ) + 2 * p * #L.matSet * (d * ℓ) ≤
      d * (n ^ 2 + 2 * n * R ^ n * ℓ) := by
    have h1 := mul_le_mul_of_nonneg_left hfac (by linarith : (0 : ℝ) ≤ d)
    have h2 := mul_le_mul_of_nonneg_right hmat (mul_nonneg (by linarith : (0 : ℝ) ≤ d) hℓ)
    nlinarith
  have hl2 := log_two_le_one
  have hlN : Real.log N ≤ 2 ^ n := (log_le_self' (zero_lt_one.trans_le hN1)).trans hN
  have hG0 : 0 ≤ (N - 1) * ((N - 1) / ε + 1) :=
    mul_nonneg (by linarith) (by have : 0 ≤ (N - 1) / ε := div_nonneg (by linarith) hε.le
                                 linarith)
  have hG : Real.log ((N - 1) * ((N - 1) / ε + 1)) ≤ 2 ^ n * (2 ^ n / ε + 1) := by
    refine (Real.log_le_self hG0).trans (mul_le_mul (by linarith) ?_ (by
      have : 0 ≤ (N - 1) / ε := div_nonneg (by linarith) hε.le
      linarith) h2n.le)
    have : (N - 1) / ε ≤ 2 ^ n / ε := div_le_div_of_nonneg_right (by linarith) hε.le
    linarith
  have hlog2N : 2 * N * Real.log 2 ≤ 2 * 2 ^ n := by
    have := mul_le_mul hN hl2 (Real.log_nonneg one_le_two) h2n.le
    linarith
  have hZ : (d / 2 * N + d * Real.log N + d * Real.log (p.factorial : ℕ) +
        2 * p * #L.matSet * (d * ℓ)) + (d * Real.log (p.factorial : ℕ) +
        2 * p * #L.matSet * (d * ℓ)) + d * (2 * N * Real.log 2 + Real.log 2 + Real.log N +
        Real.log ((N - 1) * ((N - 1) / ε + 1))) ≤ d * (thetaTwoA n ε + thetaTwoB n R * ℓ) := by
    have h3 : 2 * N * Real.log 2 + Real.log 2 + Real.log N +
        Real.log ((N - 1) * ((N - 1) / ε + 1)) ≤
          2 * 2 ^ n + 1 + 2 ^ n + 2 ^ n * (2 ^ n / ε + 1) := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ d)
    have e : d * (thetaTwoA n ε + thetaTwoB n R * ℓ) = d * (2 * 2 ^ n + n ^ 2 +
        2 * n * R ^ n * ℓ) + d * (n ^ 2 + 2 * n * R ^ n * ℓ) +
        d * (2 * 2 ^ n + 1 + 2 ^ n + 2 ^ n * (2 ^ n / ε + 1)) := by
      simp only [thetaTwoA, thetaTwoB]
      ring
    linarith
  -- `β ≥ δ / (2 n 2ⁿ)`
  have hβ : δ / (2 * n * 2 ^ n) ≤ δ / (n * N) - 10 * n * ε := by
    have h1 : δ / (n * 2 ^ n) ≤ δ / (n * N) :=
      div_le_div_of_nonneg_left hδ.le (by positivity) (mul_le_mul_of_nonneg_left hN hn0.le)
    have h2 : 10 * n * ε ≤ δ / (4 * n * 2 ^ n) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have e1 : δ / (n * 2 ^ n) = δ / (2 * n * 2 ^ n) + δ / (4 * n * 2 ^ n) +
        δ / (4 * n * 2 ^ n) := by
      field_simp
      ring
    have h5 : 0 ≤ δ / (4 * n * 2 ^ n) := by positivity
    linarith
  -- assemble
  have hTA : 0 ≤ thetaTwoA n ε := by unfold thetaTwoA; positivity
  have hTB : 0 ≤ thetaTwoB n R := by unfold thetaTwoB; positivity
  set T := 1 + 2 * thetaTwoA n ε + 2 * thetaTwoB n R * ℓ with hT_def
  have hδ2 : 0 < δ / (2 * n * 2 ^ n) := by positivity
  have hT : T ≤ Real.log Q * (δ / (2 * n * 2 ^ n)) := by
    have h1 := mul_le_mul_of_nonneg_right h hδ2.le
    have e : 2 * n * 2 ^ n / δ * T * (δ / (2 * n * 2 ^ n)) = T := by field_simp
    linarith
  have hT1 : 1 ≤ T := by
    have : 0 ≤ 2 * thetaTwoB n R * ℓ := by positivity
    linarith
  have hlogQ : 0 ≤ Real.log Q := by
    by_contra hneg
    have : Real.log Q * (δ / (2 * n * 2 ^ n)) < 0 :=
      mul_neg_of_neg_of_pos (not_le.mp hneg) hδ2
    linarith
  have hT2 : T ≤ Real.log Q * (δ / (n * N) - 10 * n * ε) :=
    hT.trans (mul_le_mul_of_nonneg_left hβ hlogQ)
  have hdm : (1 : ℝ) ≤ d * m := by nlinarith
  have hmZ := mul_le_mul_of_nonneg_left hZ (by positivity : (0 : ℝ) ≤ 2 * m)
  have h5 : 1 / 2 + 2 * m * (d * (thetaTwoA n ε + thetaTwoB n R * ℓ)) < d * m * T := by
    have e : d * m * T = d * m + d * m * (2 * thetaTwoA n ε + 2 * thetaTwoB n R * ℓ) := by
      rw [hT_def]; ring
    have e2 : 2 * m * (d * (thetaTwoA n ε + thetaTwoB n R * ℓ)) =
        d * m * (2 * thetaTwoA n ε + 2 * thetaTwoB n R * ℓ) := by ring
    linarith
  have h6 : d * m * T ≤ Real.log Q * (d * m * (δ / (n * N) - 10 * n * ε)) := by
    have := mul_le_mul_of_nonneg_left hT2 (by linarith : (0 : ℝ) ≤ d * m)
    linarith [show d * m * (Real.log Q * (δ / (n * N) - 10 * n * ε)) =
      Real.log Q * (d * m * (δ / (n * N) - 10 * n * ε)) by ring]
  linarith

/-! ### The parameters of Theorem 8.1 -/

/-- EF13's `ε` of (14.1), here `δ / (40 n² 2ⁿ)`. -/
noncomputable def gapEps (n : ℕ) (δ : ℝ) : ℝ := δ / (40 * n ^ 2 * 2 ^ n)

/-- One less than the number `m` of blocks of the auxiliary polynomial: Prop. 13.6 needs
`2 (Rⁿ (n/ε + 2)ⁿ + 1) ≤ e^{mε²/2}`. -/
noncomputable def gapChain (n R : ℕ) (δ : ℝ) : ℕ :=
  ⌈2 / gapEps n δ ^ 2 * Real.log (2 * ((R : ℝ) ^ n * (n / gapEps n δ + 2) ^ n + 1))⌉₊

/-- The number `m` of blocks of the auxiliary polynomial (EF13 (14.1)). -/
noncomputable def gapBlocks (n R : ℕ) (δ : ℝ) : ℕ := gapChain n R δ + 1

/-- The ratio `ω = 4m/ε` of consecutive `log Q_h` in the chain (EF13 (14.4)). -/
noncomputable def gapRatio (n R : ℕ) (δ : ℝ) : ℝ := 4 * (gapBlocks n R δ : ℝ) / gapEps n δ

/-- The number of exceptional intervals in Theorem 8.1: `(n - 1)(m - 1)`. -/
noncomputable def gapIntervals (n R : ℕ) (δ : ℝ) : ℕ := (n - 1) * gapChain n R δ

/-- **The threshold `log C₂`** of Theorem 8.1, a function of `n`, `R`, `δ` and `ℓ = log H_L`. -/
noncomputable def gapThreshold (n R : ℕ) (δ ℓ : ℝ) : ℝ :=
  (n ^ 2 + R ^ n * ℓ) / δ + (3 * n ^ 2 + 3 * n * R ^ n * ℓ) + (3 * n ^ 2 + 6 * ℓ) +
    4 * n ^ 3 + n ^ 2 * 2 ^ n * (3 * n ^ 3 + ℓ) / δ +
    3 * n * R ^ n * (3 * n ^ 2 + ℓ) / δ +
    3 * R ^ n / δ * (thetaOneA n (gapBlocks n R δ) (gapEps n δ) +
      thetaOneB n (gapBlocks n R δ) R (gapEps n δ) * ℓ + 1) +
    2 * n * 2 ^ n / δ * (1 + 2 * thetaTwoA n (gapEps n δ) + 2 * thetaTwoB n R * ℓ)

theorem gapEps_pos {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) : 0 < gapEps n δ := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold gapEps; positivity

theorem gapEps_le_one {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ1 : δ ≤ 1) : gapEps n δ ≤ 1 := by
  unfold gapEps
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  have h3 : (1 : ℝ) ≤ 40 * n ^ 2 * 2 ^ n := by nlinarith
  rw [div_le_one (by linarith)]
  linarith

theorem mul_gapEps {n : ℕ} (hn : 1 ≤ n) (δ : ℝ) : 40 * n ^ 2 * 2 ^ n * gapEps n δ = δ := by
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold gapEps
  field_simp

/-- Prop. 13.6's condition on `m = gapBlocks` for `#matSet ≤ Rⁿ`. -/
theorem two_mul_le_exp_gapBlocks {n R : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) {s : ℕ}
    (hs : s ≤ R ^ n) :
    2 * (s * (n / gapEps n δ + 2) ^ n + 1) ≤
      Real.exp (gapBlocks n R δ * gapEps n δ ^ 2 / 2) := by
  have hε := gapEps_pos hn hδ
  set ε := gapEps n δ
  set X := 2 * ((R : ℝ) ^ n * (n / ε + 2) ^ n + 1)
  have hX : 0 < X := by positivity
  have h1 : 2 * (s * (n / ε + 2) ^ n + 1) ≤ X := by
    have : (s : ℝ) ≤ (R : ℝ) ^ n := by exact_mod_cast hs
    have : (s : ℝ) * (n / ε + 2) ^ n ≤ (R : ℝ) ^ n * (n / ε + 2) ^ n :=
      mul_le_mul_of_nonneg_right this (by positivity)
    linarith
  refine h1.trans ?_
  rw [← Real.exp_log hX, Real.exp_le_exp]
  have h2 : 2 / ε ^ 2 * Real.log X ≤ gapChain n R δ := Nat.le_ceil _
  have h3 : (gapChain n R δ : ℝ) ≤ gapBlocks n R δ := by
    unfold gapBlocks; push_cast; linarith
  have h4 := h2.trans h3
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h4
  nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ X by
    have : (0 : ℝ) ≤ (R : ℝ) ^ n * (n / ε + 2) ^ n := by positivity
    linarith)]

/-- The eight terms of `gapThreshold` are each at most `gapThreshold`. -/
theorem terms_le_gapThreshold {n R : ℕ} {δ ℓ : ℝ} (hn : 1 ≤ n) (hδ : 0 < δ) (hℓ : 0 ≤ ℓ) :
    (n ^ 2 + R ^ n * ℓ) / δ ≤ gapThreshold n R δ ℓ ∧
    3 * n ^ 2 + 3 * n * R ^ n * ℓ ≤ gapThreshold n R δ ℓ ∧
    3 * n ^ 2 + 6 * ℓ ≤ gapThreshold n R δ ℓ ∧ 4 * n ^ 3 ≤ gapThreshold n R δ ℓ ∧
    n ^ 2 * 2 ^ n * (3 * n ^ 3 + ℓ) / δ ≤ gapThreshold n R δ ℓ ∧
    3 * n * R ^ n * (3 * n ^ 2 + ℓ) / δ ≤ gapThreshold n R δ ℓ ∧
    3 * R ^ n / δ * (thetaOneA n (gapBlocks n R δ) (gapEps n δ) +
      thetaOneB n (gapBlocks n R δ) R (gapEps n δ) * ℓ + 1) ≤ gapThreshold n R δ ℓ ∧
    2 * n * 2 ^ n / δ * (1 + 2 * thetaTwoA n (gapEps n δ) + 2 * thetaTwoB n R * ℓ) ≤
      gapThreshold n R δ ℓ := by
  have hε := gapEps_pos hn hδ
  have t1 : 0 ≤ (n ^ 2 + R ^ n * ℓ : ℝ) / δ := by positivity
  have t2 : 0 ≤ (3 * n ^ 2 + 3 * n * R ^ n * ℓ : ℝ) := by positivity
  have t3 : 0 ≤ (3 * n ^ 2 + 6 * ℓ : ℝ) := by positivity
  have t4 : 0 ≤ (4 * n ^ 3 : ℝ) := by positivity
  have t5 : 0 ≤ (n ^ 2 * 2 ^ n * (3 * n ^ 3 + ℓ) : ℝ) / δ := by positivity
  have t6 : 0 ≤ (3 * n * R ^ n * (3 * n ^ 2 + ℓ) : ℝ) / δ := by positivity
  have t7 : 0 ≤ 3 * (R : ℝ) ^ n / δ * (thetaOneA n (gapBlocks n R δ) (gapEps n δ) +
      thetaOneB n (gapBlocks n R δ) R (gapEps n δ) * ℓ + 1) := by
    unfold thetaOneA thetaOneB; positivity
  have t8 : 0 ≤ 2 * (n : ℝ) * 2 ^ n / δ * (1 + 2 * thetaTwoA n (gapEps n δ) +
      2 * thetaTwoB n R * ℓ) := by
    unfold thetaTwoA thetaTwoB; positivity
  unfold gapThreshold
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end NumberField.FormSystem

/-! ### EF13 Theorem 8.1 -/

namespace NumberField.FormSystem

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {Ω : Type*} [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω] (L : FormSystem K (Fin n)) (c : FormExponent K (Fin n))

/-- **EF13 Theorem 8.1.** Let `(L, c)` satisfy (8.3), (8.4), (8.8), (8.9) (`IsNormalSemistable`),
`n ≥ 2`, with at most `R ≥ n` distinct forms, and `0 < δ ≤ 1`. Then the `Q ≥ C₂`,
`log C₂ = gapThreshold n R δ (log H_L)`, with a nonzero point of height `≤ Q^{-δ}`
(`λ_1(Q) ≤ Q^{-δ}`) lie in `gapIntervals n R δ = (n - 1)(m - 1)` intervals `[a, a^{2ω}]`,
`ω = gapRatio n R δ = 4m/ε`. EF13 have `m₂` intervals `[Q_h, Q_h^{ω₂})` with their own constants. -/
theorem exists_intervals (hLs : L.IsNormalSemistable c Ω) (hn : 2 ≤ n) {R : ℕ}
    (hR : #L.forms ≤ R) (hnR : n ≤ R) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ a : Fin (gapIntervals n R δ) → ℝ, (∀ i, 1 < a i) ∧ ∀ (Q : ℝ) (hQ : 1 < Q),
      Real.exp (gapThreshold n R δ (Real.log L.absFormHeight)) ≤ Q →
      L.successiveInf (c.weight (zero_lt_one.trans hQ)) Ω 1 ≤ Q ^ (-δ) →
      ∃ i, a i ≤ Q ∧ Q ≤ a i ^ (2 * gapRatio n R δ) := by
  classical
  obtain ⟨v₀, hL₀, hc₀⟩ := hLs.exists_v₀
  have hn1 : 1 ≤ n := by omega
  have hε := gapEps_pos hn1 hδ
  have hε1 := gapEps_le_one hn1 hδ1
  have hεδ := mul_gapEps hn1 δ
  have hℓ := Real.log_nonneg L.one_le_absFormHeight
  set Θ := gapThreshold n R δ (Real.log L.absFormHeight) with hΘ
  obtain ⟨T1, T2, T3, T4, T5, T6, T7, T8⟩ := terms_le_gapThreshold (R := R) hn1 hδ hℓ
  have hΘpos : 0 < Θ := lt_of_lt_of_le (by positivity) T4
  set S : Set ℝ := {Q | ∃ hQ : 1 < Q, Real.exp Θ ≤ Q ∧
    L.successiveInf (c.weight (zero_lt_one.trans hQ)) Ω 1 ≤ Q ^ (-δ)} with hS
  have hS1 : ∀ q ∈ S, 1 < q := fun q ⟨hq, _⟩ ↦ hq
  have hlogS : ∀ q ∈ S, Θ ≤ Real.log q := fun q ⟨hq, hqT, _⟩ ↦
    (Real.le_log_iff_exp_le (zero_lt_one.trans hq)).mpr hqT
  have hm1 : 1 ≤ gapBlocks n R δ := by unfold gapBlocks; omega
  have hω1 : 1 ≤ gapRatio n R δ := by
    unfold gapRatio
    rw [le_div_iff₀ hε]
    have : (1 : ℝ) ≤ gapBlocks n R δ := by exact_mod_cast hm1
    linarith
  have hnochain : ∀ q : Fin ((n - 1) * gapChain n R δ + 1) → ℝ,
      ¬ Real.IsLogChain S (gapRatio n R δ) q := by
    intro q hq
    have hk : ∀ i, ∃ k, 0 < k ∧ k < n ∧
        L.successiveInf (c.weight (zero_lt_one.trans (hS1 _ (hq.1 i)))) Ω k ≤
          q i ^ (-(δ / (n - 1))) *
            L.successiveInf (c.weight (zero_lt_one.trans (hS1 _ (hq.1 i)))) Ω (k + 1) := by
      intro i
      obtain ⟨hQi, -, h1i⟩ := hq.1 i
      exact L.exists_successiveInf_le (Ω := Ω) c hn hLs.sum_eq_zero hQi.le h1i
        (sqrt_pow_le_absDet_mul hn1 hR hδ hQi (T1.trans (hlogS _ (hq.1 i))))
    choose col hcol0 hcoln hcolgap using hk
    obtain ⟨k₀, hk₀, g, hg, hq'⟩ := Real.exists_subchain hω1 hS1 hq col (Finset.Ioo 0 n)
      (fun i ↦ Finset.mem_Ioo.2 ⟨hcol0 i, hcoln i⟩) (by simp)
    obtain ⟨hk0, hkn⟩ := Finset.mem_Ioo.1 hk₀
    have hQg : ∀ a, 1 < q (g a) := fun a ↦ hS1 _ (hq.1 (g a))
    have hlg : ∀ a, Θ ≤ Real.log (q (g a)) := fun a ↦ hlogS _ (hq.1 (g a))
    have hmat : #L.matSet ≤ R ^ n :=
      (L.card_matSet_le.trans_eq (by rw [Fintype.card_fin])).trans (Nat.pow_le_pow_left hR n)
    refine L.false_of_chain c hLs hL₀ hc₀ hn hR hnR hδ hε hε1 (m := gapBlocks n R δ) hm1
      (two_mul_le_exp_gapBlocks hn1 hδ hmat) ⟨k₀, hkn⟩ hk0 (Q := q ∘ g) (fun a ↦ hQg a)
      (fun i j hij ↦ hq'.2 i j hij) (fun a ↦ ?_)
      (fun a ↦ mul_rpow_le_rpow_one_div hn1 hR (hQg a) (T2.trans (hlg a)))
      (fun a ↦ sqrt_two_pow_mul_absDet_le (hQg a) (T3.trans (hlg a)))
      (fun a ↦ three_pow_le_rpow (hQg a) (T4.trans (hlg a)))
      (fun a ↦ pow_le_rpow_of_eleven hn hδ (hQg a) (T5.trans (hlg a)))
      (fun a ↦ pow_le_rpow_of_ten hδ (hQg a) (T6.trans (hlg a)))
      rfl rfl rfl rfl rfl rfl ?_ ?_
    · have := hcolgap (g a)
      rw [hg a] at this
      exact this
    · exact thetaOne_lt hR (by omega) (p := n - k₀) (by omega) (by omega) hε hδ
        (T7.trans (hlg _))
    · exact thetaTwo_lt hR (p := n - k₀) (by omega) (by omega) hm1 hε hδ hεδ.le
        (T8.trans (hlg _))
  obtain ⟨a, ha1, ha⟩ := Real.exists_cover_of_not_chain (by linarith)
    (Real.one_lt_exp_iff.mpr hΘpos)
    ((n - 1) * gapChain n R δ) S (fun q ⟨_, hqT, _⟩ ↦ hqT) hnochain
  exact ⟨a, ha1, fun Q hQ hQT h1 ↦ ha Q ⟨hQ, hQT, h1⟩⟩

/-- **EF13 Theorem 8.1 for a set of exponents.** Let `𝒞` be a set of exponents `c` such that every
`(L, c)` satisfies (8.3), (8.4), (8.8) at the same `v₀`, (8.9), with `c_{iv} ≤ γ_v`, `γ_v ≥ 0`,
`γ_{v₀} = 0` and `Σ_v γ_v ≤ 1`, all vanishing outside a set `S₁` of at most `Rⁿ` places. Then the
`Q ≥ C₂` for which some `c ∈ 𝒞` has a nonzero point of height `≤ Q^{-δ}` lie in the same
`gapIntervals n R δ` intervals `[a, a^{2ω}]` as in `exists_intervals`: the number of intervals
does not depend on `#𝒞`. -/
theorem exists_intervals_family (𝒞 : Set (FormExponent K (Fin n)))
    (hLs : ∀ c ∈ 𝒞, L.IsNormalSemistable c Ω) {v₀ : FinitePlace K} (hL₀ : L.fin v₀ = 1)
    (hc₀ : ∀ c ∈ 𝒞, c.fin v₀ = 0) {γ : InfinitePlace K ⊕ FinitePlace K → ℝ}
    (hγc : ∀ c ∈ 𝒞, ∀ v i, c.vec v i ≤ γ v) (hγ0 : ∀ v, 0 ≤ γ v)
    (hγs : (Function.support fun v : FinitePlace K ↦ γ (.inr v)).Finite)
    (hγ : (∑ v, γ (.inl v)) + ∑ᶠ v, γ (.inr v) ≤ 1) (hγ₀ : γ (.inr v₀) = 0)
    (S₁ : Finset (InfinitePlace K ⊕ FinitePlace K)) (hS₁ : ∀ c ∈ 𝒞, ∀ v ∉ S₁, c.vec v = 0)
    (hn : 2 ≤ n) {R : ℕ} (hR : #L.forms ≤ R) (hnR : n ≤ R) (hS₁R : #S₁ ≤ R ^ n) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ a : Fin (gapIntervals n R δ) → ℝ, (∀ i, 1 < a i) ∧ ∀ c ∈ 𝒞, ∀ (Q : ℝ) (hQ : 1 < Q),
      Real.exp (gapThreshold n R δ (Real.log L.absFormHeight)) ≤ Q →
      L.successiveInf (c.weight (zero_lt_one.trans hQ)) Ω 1 ≤ Q ^ (-δ) →
      ∃ i, a i ≤ Q ∧ Q ≤ a i ^ (2 * gapRatio n R δ) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hε := gapEps_pos hn1 hδ
  have hε1 := gapEps_le_one hn1 hδ1
  have hεδ := mul_gapEps hn1 δ
  have hℓ := Real.log_nonneg L.one_le_absFormHeight
  set Θ := gapThreshold n R δ (Real.log L.absFormHeight) with hΘ
  obtain ⟨T1, T2, T3, T4, T5, T6, T7, T8⟩ := terms_le_gapThreshold (R := R) hn1 hδ hℓ
  have hΘpos : 0 < Θ := lt_of_lt_of_le (by positivity) T4
  set S : Set ℝ := {Q | ∃ hQ : 1 < Q, Real.exp Θ ≤ Q ∧
    ∃ c ∈ 𝒞, L.successiveInf (c.weight (zero_lt_one.trans hQ)) Ω 1 ≤ Q ^ (-δ)} with hS
  have hS1 : ∀ q ∈ S, 1 < q := fun q ⟨hq, _⟩ ↦ hq
  have hlogS : ∀ q ∈ S, Θ ≤ Real.log q := fun q ⟨hq, hqT, _⟩ ↦
    (Real.le_log_iff_exp_le (zero_lt_one.trans hq)).mpr hqT
  have hm1 : 1 ≤ gapBlocks n R δ := by unfold gapBlocks; omega
  have hω1 : 1 ≤ gapRatio n R δ := by
    unfold gapRatio
    rw [le_div_iff₀ hε]
    have : (1 : ℝ) ≤ gapBlocks n R δ := by exact_mod_cast hm1
    linarith
  -- Prop. 13.6's condition at the places of `S₁`
  have hm : 2 * (#S₁ + 1 : ℝ) ≤ Real.exp (gapBlocks n R δ * gapEps n δ ^ 2 / 2) := by
    refine le_trans ?_ (two_mul_le_exp_gapBlocks hn1 hδ hS₁R)
    have h0 : (0 : ℝ) ≤ n / gapEps n δ := by positivity
    have : (1 : ℝ) ≤ (n / gapEps n δ + 2) ^ n := one_le_pow₀ (by linarith)
    nlinarith [Nat.cast_nonneg (α := ℝ) #S₁]
  have hnochain : ∀ q : Fin ((n - 1) * gapChain n R δ + 1) → ℝ,
      ¬ Real.IsLogChain S (gapRatio n R δ) q := by
    intro q hq
    have hk : ∀ i, ∃ c ∈ 𝒞, ∃ k, 0 < k ∧ k < n ∧
        L.successiveInf (c.weight (zero_lt_one.trans (hS1 _ (hq.1 i)))) Ω k ≤
          q i ^ (-(δ / (n - 1))) *
            L.successiveInf (c.weight (zero_lt_one.trans (hS1 _ (hq.1 i)))) Ω (k + 1) := by
      intro i
      obtain ⟨hQi, -, c, hc, h1i⟩ := hq.1 i
      exact ⟨c, hc, L.exists_successiveInf_le (Ω := Ω) c hn (hLs c hc).sum_eq_zero hQi.le h1i
        (sqrt_pow_le_absDet_mul hn1 hR hδ hQi (T1.trans (hlogS _ (hq.1 i))))⟩
    choose cc hcc col hcol0 hcoln hcolgap using hk
    obtain ⟨k₀, hk₀, g, hg, hq'⟩ := Real.exists_subchain hω1 hS1 hq col (Finset.Ioo 0 n)
      (fun i ↦ Finset.mem_Ioo.2 ⟨hcol0 i, hcoln i⟩) (by simp)
    obtain ⟨hk0, hkn⟩ := Finset.mem_Ioo.1 hk₀
    have hQg : ∀ a, 1 < q (g a) := fun a ↦ hS1 _ (hq.1 (g a))
    have hlg : ∀ a, Θ ≤ Real.log (q (g a)) := fun a ↦ hlogS _ (hq.1 (g a))
    set cs : Fin (gapBlocks n R δ) → FormExponent K (Fin n) := fun a ↦ cc (g a) with hcs
    have hcs𝒞 : ∀ a, cs a ∈ 𝒞 := fun a ↦ hcc (g a)
    have hc0 : ∀ a v, ∑ i, (cs a).vec v i = 0 := by
      rintro a (v | v)
      exacts [(hLs _ (hcs𝒞 a)).sum_arch v, (hLs _ (hcs𝒞 a)).sum_fin v]
    refine L.false_of_chain_family hL₀ hn hR hnR hδ hε hε1 hm1 cs (fun a ↦ hLs _ (hcs𝒞 a))
      (fun a ↦ hc₀ _ (hcs𝒞 a)) (fun a ↦ hγc _ (hcs𝒞 a)) hγ0 hγs hγ hγ₀ ⟨k₀, hkn⟩ hk0
      (fun r hr e he hes ↦ L.exists_auxiliaryPolynomial_hasseDeriv_of_places hL₀ hc0
        (by simp only; omega) (by simpa using (show n - k₀ < n by omega)) hr
        (fun a ↦ hγc _ (hcs𝒞 a)) hγ0 S₁ (fun a ↦ hS₁ _ (hcs𝒞 a)) hε.le (by simpa using hm) e he
        hes)
      (Q := q ∘ g) (fun a ↦ hQg a) (fun i j hij ↦ hq'.2 i j hij) (fun a ↦ ?_)
      (fun a ↦ mul_rpow_le_rpow_one_div hn1 hR (hQg a) (T2.trans (hlg a)))
      (fun a ↦ sqrt_two_pow_mul_absDet_le (hQg a) (T3.trans (hlg a)))
      (fun a ↦ three_pow_le_rpow (hQg a) (T4.trans (hlg a)))
      (fun a ↦ pow_le_rpow_of_eleven hn hδ (hQg a) (T5.trans (hlg a)))
      (fun a ↦ pow_le_rpow_of_ten hδ (hQg a) (T6.trans (hlg a)))
      rfl rfl rfl rfl rfl rfl ?_ ?_
    · have := hcolgap (g a)
      rw [hg a] at this
      exact this
    · exact thetaOne_lt hR (by omega) (p := n - k₀) (by omega) (by omega) hε hδ
        (T7.trans (hlg _))
    · exact thetaTwo_lt hR (p := n - k₀) (by omega) (by omega) hm1 hε hδ hεδ.le
        (T8.trans (hlg _))
  obtain ⟨a, ha1, ha⟩ := Real.exists_cover_of_not_chain (by linarith)
    (Real.one_lt_exp_iff.mpr hΘpos)
    ((n - 1) * gapChain n R δ) S (fun q ⟨_, hqT, _⟩ ↦ hqT) hnochain
  exact ⟨a, ha1, fun c hc Q hQ hQT h1 ↦ ha Q ⟨hQ, hQT, c, hc, h1⟩⟩


omit [IsAlgClosed Ω] in
/-- A nonzero point of height `≤ λ` gives `λ_1 ≤ λ`. -/
theorem successiveInf_one_le_of_absMulHeight_le (a : FormWeight K (Fin n)) {x : Fin n → Ω}
    (hx : x ≠ 0) {lam : ℝ} (h0 : 0 ≤ lam) (hxl : L.absMulHeight a x ≤ lam) :
    L.successiveInf a Ω 1 ≤ lam := by
  refine heightInf_le h0 ?_
  have hmem : x ∈ heightSpace Ω (L.absMulHeight a) lam := Submodule.subset_span hxl
  have := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem x _).mpr hmem)
  rwa [finrank_span_singleton hx] at this

variable (K Ω) in
/-- **The semistable gap**: EF13 Theorem 8.1, qualitatively. This discharges the hypothesis
`SemistableGap K Ω` of Thm 16.1 (Q3.5), Prop. 17.5 (Q3.6) and Lemmas 18.1–18.4 (Q3.7). -/
theorem _root_.NumberField.semistableGap : SemistableGap K Ω := by
  intro n L c hn hsa hsf hsup hv₀ hU δ hδ hδ1
  have hLs : L.IsNormalSemistable c Ω := ⟨hsa, hsf, hsup, hv₀, hU⟩
  obtain ⟨a, ha1, ha⟩ :=
    L.exists_intervals c hLs hn (le_max_right n #L.forms) (le_max_left n #L.forms) hδ hδ1
  have hpos : ∀ i, 0 ≤ a i ^ (2 * gapRatio n (max n #L.forms) δ) := fun i ↦
    Real.rpow_nonneg (zero_le_one.trans (ha1 i).le) _
  refine ⟨Real.exp (gapThreshold n (max n #L.forms) δ (Real.log L.absFormHeight)) +
    ∑ i, a i ^ (2 * gapRatio n (max n #L.forms) δ) + 1, fun Q hQ hQ₀ x hx ↦ ?_⟩
  by_contra hle
  rw [not_lt] at hle
  have hsum : 0 ≤ ∑ i, a i ^ (2 * gapRatio n (max n #L.forms) δ) :=
    Finset.sum_nonneg fun i _ ↦ hpos i
  have hexp := Real.exp_pos (gapThreshold n (max n #L.forms) δ (Real.log L.absFormHeight))
  have hQ1 : 1 < Q := by linarith
  have h1 := L.successiveInf_one_le_of_absMulHeight_le (c.weight (zero_lt_one.trans hQ1)) hx
    (Real.rpow_nonneg (zero_le_one.trans hQ) _) hle
  obtain ⟨i, -, hi⟩ := ha Q hQ1 (by linarith) h1
  have := Finset.single_le_sum (fun j _ ↦ hpos j) (Finset.mem_univ i)
  linarith

end NumberField.FormSystem

end
end IntervalSource115

-- Upstream file QuantitativeSubspace/FormIntervalResult.lean
section IntervalSource116
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.


/-!
# The interval result

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, Prop. 18.5 and Theorem 2.3.

Let `T = T(L, c)` be the destabilizing subspace (EF13 (2.21)), `k = dim T`, `m = n - k`. Q3.5's
quotient system `L''` on `Ωⁿ / T`, with the normalized exponents `d` of EF13 (18.12)
(`quotNormExp`), satisfies (8.3), (8.4) and (8.9) (Q3.7). A point `x ∉ T` with
`H_{L,c,Q}(x) ≤ Δ_L^{1/n} Q^{-δ}` gives the nonzero point `φ'' x` with
`H_{L'',d,Q'}(φ'' x) ≤ Q'^{-δ/2n}`, `Q' = Q^{n/m}` (Prop. 18.5). For `m ≥ 2`, Theorem 8.1 for
`(L'', d)` puts `Q'` into finitely many intervals; for `m = 1`, `d = 0` and the height on the
quotient is bounded below (EF13 Lemma 7.1), so `Q` is small. Finally the intervals and the range
between `C₀ = max(H_L^{1/R}, n^{1/δ})` and the threshold are cut into intervals `[b, b^{ω₀})`,
`ω₀ = δ⁻¹ log 3R`.

## Main results

* `NumberField.FormSystem.mulRatioProd_minorSet_rpow_le_of_isDestabilizing`,
  `absFormHeight_quotSystem_le_of_isDestabilizing`: EF13 Lemmas 18.1 and 18.4 for `T(L, c)`,
  including `T = 0`.
* `NumberField.FormSystem.absMulHeight_quotNormExp_le_rpow`: EF13 Prop. 18.5.
* `NumberField.FormSystem.isNormalSemistable_comp`, `exists_intervals_of_fin_eq_zero`: (8.8) is
  no restriction (EF13 Lemma 7.3), so Theorem 8.1 needs only `d_{v₀} = 0` at one finite place.
* `NumberField.FormSystem.false_of_card_eq_one`: the case `n - k = 1`.
* `NumberField.FormSystem.exists_intervals_of_isDestabilizing`: EF13 (18.23).
* `Real.exists_cut`: an interval `[a, a^θ]` is covered by `⌊log θ / log ω⌋ + 1` intervals
  `[b, b^ω)`.
* `NumberField.FormSystem.exists_intervals_cover`: **EF13 Theorem 2.3**.

## Implementation notes

* Hypotheses: `Σ_v Σ_i c_iv = 0` instead of EF13's (2.8) at every place, and (2.9).
* Prop. 18.5 has `Q'^{-δ/2n}` instead of EF13's `Q'^{-99δ/100n}`; Theorem 8.1 is applied with
  `δ / 2n` and `Rⁿ` forms (EF13: `99δ/100n` and `n Rⁿ`, Q3.7 gives `R^{k+1}`).
* EF13 (18.20) `Σ_v θ_v < 0` is used as `≤ 0`, which holds also for `T = 0`.
* The count `intervalCount n R δ` and the threshold `quotThreshold n R δ (log H_L)` are explicit
  but are not EF13's `m₀` and `C₂'`. The count takes the largest over the possible `n - k` of
  the cut intervals of Theorem 8.1, and bounds `log C / log C₀` by `intervalBound n R δ`, using
  `log C₀ ≥ log 2 / δ` and `log C₀ ≥ log H_L / R`.

This is milestone Q4.1e of `QuantitativeSubspace/README.md`.
-/



open Finset Module Matrix

namespace NumberField.FormSystem

variable {K : Type} [Field K] [NumberField K] {n k m : ℕ} (L : FormSystem K (Fin n))
  (c : FormExponent K (Fin n))

/-! ### Lemmas 18.1 and 18.4 for the destabilizing subspace -/

section Destabilizing

/-- For `k = 0` the only minor is the empty determinant `1`. -/
theorem minorSet_of_isEmpty (G : Matrix (Fin n) (Fin 0) K) : L.minorSet G = {1} := by
  ext x
  simp only [minorSet, mem_filter, mem_image, mem_singleton]
  constructor
  · rintro ⟨⟨B, -, rfl⟩, -⟩
    exact Matrix.det_isEmpty
  · rintro rfl
    exact ⟨⟨fun i ↦ i.elim0, Fintype.mem_piFinset.2 fun i ↦ i.elim0, Matrix.det_isEmpty⟩,
      one_ne_zero⟩

theorem mulRatioProd_one : mulRatioProd ({1} : Finset K) = 1 := by
  simp [mulRatioProd, localRatio]

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]
  (S : Splitting K n k m)

/-- **EF13 Lemma 18.1** for the destabilizing subspace `T = T(L, c)`, including `T = 0`. -/
theorem mulRatioProd_minorSet_rpow_le_of_isDestabilizing {T : Submodule Ω (Fin n → Ω)}
    (hT : Submodule.IsDestabilizing (L.subspaceWeight c) ⊤ T)
    (hST : (Submodule.span K (Set.range S.incl.col)).extendPi Ω = T) :
    mulRatioProd (L.minorSet S.incl) ^ ((finrank ℚ K : ℝ))⁻¹ ≤
      (2 * L.absFormHeight) ^ ((4 * #L.forms) ^ n) := by
  obtain ⟨r, F, hF, -⟩ := L.exists_isWeightFiltration_top c (Ω := Ω)
  have hw := L.isSupermodularWeight_subspaceWeight c (Ω := Ω)
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := by
    refine Nat.exists_eq_add_one.2 (Nat.pos_of_ne_zero fun hr ↦ ?_)
    have h0 := hF.zero
    rw [← hr, hF.top] at h0
    exact (bot_le.trans_lt hT.lt).ne' h0
  have hTF : T = F s := hT.unique (hF.isDestabilizing hw)
  have hH : 1 ≤ 2 * L.absFormHeight := by
    have := Real.one_le_rpow L.one_le_mulFormHeight
      (by positivity : (0 : ℝ) ≤ ((finrank ℚ K : ℝ))⁻¹)
    rw [← absFormHeight] at this
    linarith
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hk : k = 0 := by
      have h := congrArg (fun U : Submodule Ω (Fin n → Ω) ↦ finrank Ω U)
        (hST.trans (hTF.trans hF.zero))
      rwa [Submodule.finrank_extendPi, finrank_span_eq_card (linearIndependent_incl S),
        Fintype.card_fin, finrank_bot] at h
    subst hk
    rw [minorSet_of_isEmpty, mulRatioProd_one, Real.one_rpow]
    exact one_le_pow₀ hH
  · exact L.mulRatioProd_minorSet_rpow_le (semistableGap K Ω) c hF hs (by omega)
      (linearIndependent_incl S) (hST.trans hTF)

/-- **EF13 Lemma 18.4** for the destabilizing subspace: `H_{L''} ≤ (2 H_L)^{(8R)ⁿ}`. -/
theorem absFormHeight_quotSystem_le_of_isDestabilizing {T : Submodule Ω (Fin n → Ω)}
    (hT : Submodule.IsDestabilizing (L.subspaceWeight c) ⊤ T)
    (hST : (Submodule.span K (Set.range S.incl.col)).extendPi Ω = T) (hm : 0 < m) :
    (L.quotSystem S c).absFormHeight ≤ (2 * L.absFormHeight) ^ ((8 * #L.forms) ^ n) :=
  L.absFormHeight_quotSystem_le_of_ratio S c (by have := S.card_eq; omega)
    (L.mulRatioProd_minorSet_rpow_le_of_isDestabilizing c S hT hST)

/-- **EF13 (18.5)** for the destabilizing subspace:
`H_{L'',c'',Q}(φ'' x) ≤ n (2 H_L)^{(4R)ⁿ} H_{L,c,Q}(x)`. -/
theorem absMulHeight_quotSystem_le_of_isDestabilizing {T : Submodule Ω (Fin n → Ω)}
    (hT : Submodule.IsDestabilizing (L.subspaceWeight c) ⊤ T)
    (hST : (Submodule.span K (Set.range S.incl.col)).extendPi Ω = T) {Q : ℝ} (hQ : 1 ≤ Q)
    (x : Fin n → Ω) :
    (L.quotSystem S c).absMulHeight ((L.quotExp S c).weight (zero_lt_one.trans_le hQ))
        (S.projLin Ω x) ≤
      n * (2 * L.absFormHeight) ^ ((4 * #L.forms) ^ n) *
        L.absMulHeight (c.weight (zero_lt_one.trans_le hQ)) x := by
  refine (L.absMulHeight_quotSystem_le S c hQ x).trans ?_
  gcongr
  · exact L.absMulHeight_nonneg _ _
  · exact L.mulRatioProd_minorSet_rpow_le_of_isDestabilizing c S hT hST

end Destabilizing

/-! ### EF13 Prop. 18.5 -/

section Prop185

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]
  (S : Splitting K n k m)

omit [NumberField K] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω] in
/-- `T = ker φ''` when `T` is spanned by the columns of `φ'`. -/
theorem ker_projLin_eq {T : Submodule Ω (Fin n → Ω)}
    (hST : (Submodule.span K (Set.range S.incl.col)).extendPi Ω = T) :
    LinearMap.ker (S.projLin Ω) = T := by
  rw [S.ker_projLin, range_inclLin_eq_extendPi, hST]

/-- **The key estimate of EF13 Prop. 18.5**: with `Q' = Q^{n/m}`, `m = n - dim T`,
`H_{L'',d,Q'}(φ'' x) ≤ n (2 H_L)^{(4R)ⁿ} H_{L,c,Q}(x)` for the normalized exponents `d` of
(18.12), when `Σ_v Σ_i c_iv = 0` (EF13 (2.8)). The factor `Q^{Σ_v θ_v}` of EF13 is at most `1`
because `w(T) ≥ 0` (EF13 (18.20), with `≤` in place of `<`). -/
theorem absMulHeight_quotNormExp_le (hc : c.sum = 0) {T : Submodule Ω (Fin n → Ω)}
    (hT : Submodule.IsDestabilizing (L.subspaceWeight c) ⊤ T)
    (hST : (Submodule.span K (Set.range S.incl.col)).extendPi Ω = T) (hm : 0 < m) {Q : ℝ}
    (hQ : 1 ≤ Q) (x : Fin n → Ω) :
    (L.quotSystem S c).absMulHeight ((L.quotNormExp S c).weight
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le hQ) ((n : ℝ) / m))) (S.projLin Ω x) ≤
      n * (2 * L.absFormHeight) ^ ((4 * #L.forms) ^ n) *
        L.absMulHeight (c.weight (zero_lt_one.trans_le hQ)) x := by
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (by have := S.card_eq; omega)
  set w := L.subspaceWeight (Ω := Ω) c
  rw [quotNormExp, FormExponent.weight_divConst _ (div_pos hn' hm') hQ0,
    absMulHeight_center _ _ hQ0]
  have hsum : (L.quotExp S c).sum = w ⊤ - w T := by
    rw [← subspaceWeight_top (L.quotSystem S c) (L.quotExp S c) (Ω := Ω),
      subspaceWeight_quotSystem, Submodule.comap_top, ker_projLin_eq S hST]
  have htop : w ⊤ = 0 := (subspaceWeight_top L c).trans hc
  -- `w(T) ≥ 0`, since `μ(T, Ωⁿ) ≤ μ(0, Ωⁿ) = 0`
  have hwT : 0 ≤ w T := by
    have h := hT.le ⊥ (bot_le.trans_lt hT.lt)
    have h0 : Submodule.weightSlope w ⊥ ⊤ = 0 := by
      have hbot : w ⊥ = 0 := subspaceWeight_bot L c
      rw [Submodule.weightSlope, htop, hbot, sub_zero, zero_div]
    rw [h0, Submodule.weightSlope_le_iff hT.lt, zero_mul, htop] at h
    linarith
  have hQθ : Q ^ ((L.quotExp S c).sum / m) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hQ (div_nonpos_of_nonpos_of_nonneg
      (by rw [hsum, htop]; linarith) (Nat.cast_nonneg _))
  refine le_trans ?_ (L.absMulHeight_quotSystem_le_of_isDestabilizing c S hT hST hQ x)
  calc _ ≤ 1 * (L.quotSystem S c).absMulHeight ((L.quotExp S c).weight hQ0) (S.projLin Ω x) := by
        gcongr
        exact (L.quotSystem S c).absMulHeight_nonneg _ _
    _ = _ := one_mul _

end Prop185

/-! ### Theorem 8.1 without the normalization (8.8) -/

section Normalize

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] (L' : FormSystem K (Fin m))
  (d : FormExponent K (Fin m))

theorem det_inv_fin_ne_zero (v₀ : FinitePlace K) : ((L'.fin v₀)⁻¹).det ≠ 0 :=
  (Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 (L'.fin_det_ne_zero v₀))).ne_zero

omit [Algebra.IsAlgebraic K Ω] in
/-- **EF13 (8.8) is no restriction**: composing with `(L^{(v₀)})⁻¹` at a finite place `v₀` with
`d_{v₀} = 0` puts `X_1, …, X_m` at `v₀` (EF13 Lemma 7.3). -/
theorem isNormalSemistable_comp (hsa : ∀ v, ∑ i, d.arch v i = 0)
    (hsf : ∀ v, ∑ i, d.fin v i = 0) (hsup : (∑ v, ⨆ i, d.arch v i) + ∑ᶠ v, ⨆ i, d.fin v i ≤ 1)
    {v₀ : FinitePlace K} (hv₀ : d.fin v₀ = 0)
    (hU : ∀ U : Submodule Ω (Fin m → Ω), U ≠ ⊤ → L'.subspaceWeight d U ≤ 0) :
    (L'.comp _ (L'.det_inv_fin_ne_zero v₀)).IsNormalSemistable d Ω where
  sum_arch := hsa
  sum_fin := hsf
  sum_iSup_le := hsup
  exists_v₀ := ⟨v₀, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (L'.fin_det_ne_zero v₀)), hv₀⟩
  subspaceWeight_le U hU' := by
    rw [subspaceWeight_comp]
    refine hU _ fun h ↦ hU' ?_
    have := congrArg (Submodule.comap (compEquiv (Ω := Ω) _
      (L'.det_inv_fin_ne_zero v₀)).toLinearMap) h
    rwa [Submodule.comap_map_eq_of_injective (LinearEquiv.injective _), Submodule.comap_top]
      at this

theorem card_forms_comp_le (P : Matrix (Fin m) (Fin m) K) (hP : P.det ≠ 0) :
    #(L'.comp P hP).forms ≤ #L'.forms := by
  classical
  refine (card_le_card fun f hf ↦ ?_).trans (card_image_le (f := fun g ↦ Matrix.vecMul g P))
  obtain ⟨g, hg, rfl⟩ := L'.exists_of_mem_forms_comp P hP hf
  exact mem_image_of_mem _ hg

theorem absFormHeight_comp_le (P : Matrix (Fin m) (Fin m) K) (hP : P.det ≠ 0) :
    (L'.comp P hP).absFormHeight ≤ L'.absFormHeight :=
  Real.rpow_le_rpow ((L'.comp P hP).one_le_mulFormHeight.trans' zero_le_one)
    (L'.mulFormHeight_comp_le P hP) (by positivity)

end Normalize

end NumberField.FormSystem

/-! ### Cutting intervals -/

namespace Real

/-- The number `⌊log θ / log ω⌋ + 1` of intervals `[b, b^ω)` that cover an interval `[a, a^θ]`. -/
noncomputable def cutCount (θ ω : ℝ) : ℕ := ⌊Real.log θ / Real.log ω⌋₊ + 1

theorem cutCount_mono {θ θ' ω : ℝ} (hθ : 0 < θ) (hθθ' : θ ≤ θ') (hω : 1 < ω) :
    cutCount θ ω ≤ cutCount θ' ω := by
  unfold cutCount
  gcongr
  exact (Real.log_pos hω).le

/-- **Cutting an interval** (EF13, end of §18): `[a, a^θ]` is covered by the intervals
`[a^{ω^j}, a^{ω^{j+1}})`, `j < cutCount θ ω`. -/
theorem exists_cut {a θ ω Q : ℝ} (ha : 1 < a) (hω : 1 < ω) (h1 : a ≤ Q) (h2 : Q ≤ a ^ θ) :
    ∃ j < cutCount θ ω, a ^ (ω ^ j) ≤ Q ∧ Q < (a ^ (ω ^ j)) ^ ω := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hla : 0 < Real.log a := Real.log_pos ha
  have hlω : 0 < Real.log ω := Real.log_pos hω
  have hQ0 : 0 < Q := ha0.trans_le h1
  set t := Real.log Q / Real.log a
  have hat : a ^ t = Q := by
    rw [Real.rpow_def_of_pos ha0, mul_div_cancel₀ _ hla.ne', Real.exp_log hQ0]
  have ht1 : 1 ≤ t := (one_le_div hla).2 (Real.log_le_log ha0 h1)
  have htθ : t ≤ θ := by
    rw [← hat] at h2
    exact (Real.rpow_le_rpow_left_iff ha).1 h2
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  set j := ⌊Real.log t / Real.log ω⌋₊
  have hlt : 0 ≤ Real.log t / Real.log ω := div_nonneg (Real.log_nonneg ht1) hlω.le
  have hj1 : (j : ℝ) * Real.log ω ≤ Real.log t :=
    (le_div_iff₀ hlω).1 (Nat.floor_le hlt)
  have hj2 : Real.log t < (j + 1) * Real.log ω :=
    (div_lt_iff₀ hlω).1 (Nat.lt_floor_add_one _)
  have hωj : ω ^ j ≤ t := by
    rw [← Real.exp_log ht0, ← Real.exp_log (pow_pos (zero_lt_one.trans hω) j), Real.log_pow]
    exact Real.exp_le_exp.2 hj1
  have hωj1 : t < ω ^ (j + 1) := by
    rw [← Real.exp_log ht0, ← Real.exp_log (pow_pos (zero_lt_one.trans hω) (j + 1)),
      Real.log_pow]
    push_cast
    exact Real.exp_lt_exp.2 hj2
  refine ⟨j, Nat.lt_succ_of_le (Nat.floor_le_floor ?_), ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (Real.log_le_log ht0 htθ) hlω.le
  · rw [← hat]
    exact Real.rpow_le_rpow_of_exponent_le ha.le hωj
  · rw [← hat, ← Real.rpow_mul ha0.le, ← pow_succ]
    exact Real.rpow_lt_rpow_of_exponent_lt ha hωj1

end Real

namespace NumberField.FormSystem

/-! ### Theorem 8.1 for the normalized quotient -/

/-- The threshold of Theorem 8.1 grows with `log H_L`. -/
theorem gapThreshold_mono {n R : ℕ} {δ ℓ ℓ' : ℝ} (hn : 1 ≤ n)
    (hδ : 0 < δ) (hℓ : ℓ ≤ ℓ') : gapThreshold n R δ ℓ ≤ gapThreshold n R δ ℓ' := by
  have hε := gapEps_pos hn hδ
  unfold gapThreshold thetaOneB thetaTwoB
  gcongr

section Transfer

variable {K : Type} [Field K] [NumberField K] {m : ℕ} {Ω : Type*} [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω] (L' : FormSystem K (Fin m)) (d : FormExponent K (Fin m))

/-- **EF13 Theorem 8.1 without (8.8)**: (8.3), (8.4), (8.9) and `d_{v₀} = 0` at one finite place
suffice, by `isNormalSemistable_comp`. The hypothesis `λ_1(Q) ≤ Q^{-δ}` is replaced by a nonzero
point of height `≤ Q^{-δ}`. -/
theorem exists_intervals_of_fin_eq_zero (hm : 2 ≤ m) {R : ℕ} (hR : #L'.forms ≤ R) (hmR : m ≤ R)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsa : ∀ v, ∑ i, d.arch v i = 0)
    (hsf : ∀ v, ∑ i, d.fin v i = 0) (hsup : (∑ v, ⨆ i, d.arch v i) + ∑ᶠ v, ⨆ i, d.fin v i ≤ 1)
    {v₀ : FinitePlace K} (hv₀ : d.fin v₀ = 0)
    (hU : ∀ U : Submodule Ω (Fin m → Ω), U ≠ ⊤ → L'.subspaceWeight d U ≤ 0) :
    ∃ a : Fin (gapIntervals m R δ) → ℝ, (∀ i, 1 < a i) ∧ ∀ (Q : ℝ) (hQ : 1 < Q),
      Real.exp (gapThreshold m R δ (Real.log L'.absFormHeight)) ≤ Q →
      ∀ y : Fin m → Ω, y ≠ 0 → L'.absMulHeight (d.weight (zero_lt_one.trans hQ)) y ≤ Q ^ (-δ) →
      ∃ i, a i ≤ Q ∧ Q ≤ a i ^ (2 * gapRatio m R δ) := by
  set P := (L'.fin v₀)⁻¹
  have hP := L'.det_inv_fin_ne_zero v₀
  have hu : IsUnit (L'.fin v₀).det := isUnit_iff_ne_zero.2 (L'.fin_det_ne_zero v₀)
  set L₀ := L'.comp P hP
  obtain ⟨a, ha1, ha⟩ := L₀.exists_intervals d (L'.isNormalSemistable_comp d hsa hsf hsup hv₀ hU)
    hm ((L'.card_forms_comp_le P hP).trans hR) hmR hδ hδ1
  refine ⟨a, ha1, fun Q hQ hthr y hy hyQ ↦ ha Q hQ (le_trans ?_ hthr) ?_⟩
  · exact Real.exp_le_exp.2 (gapThreshold_mono (by omega) hδ (Real.log_le_log
      (zero_lt_one.trans_le L₀.one_le_absFormHeight) (L'.absFormHeight_comp_le P hP)))
  · set z := (L'.fin v₀).map (algebraMap K Ω) *ᵥ y
    have hPz : P.map (algebraMap K Ω) *ᵥ z = y := by
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hu,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
    have hz : z ≠ 0 := fun h ↦ hy (by rw [← hPz, h, Matrix.mulVec_zero])
    refine L₀.successiveInf_one_le_of_absMulHeight_le _ hz
      (Real.rpow_nonneg (zero_lt_one.trans hQ).le _) ?_
    rwa [absMulHeight_comp, hPz]

end Transfer

/-! ### The threshold -/

/-- **The threshold `log C`** of the interval result before cutting, a function of `n`, `R`, `δ`
and `ℓ = log H_L`: it covers Theorem 8.1 for every quotient `(L'', d)` (`n - k` variables,
`Rⁿ` forms, `δ / 2n`, `H_{L''} ≤ (2 H_L)^{(8R)ⁿ}`), the constant of Prop. 18.5 and the case
`n - k = 1`. -/
noncomputable def quotThreshold (n R : ℕ) (δ ℓ : ℝ) : ℝ :=
  (∑ p ∈ Icc 1 n, gapThreshold p (R ^ n) (δ / (2 * n)) ((8 * R) ^ n * (Real.log 2 + ℓ))) +
    2 * n / δ * (Real.log n + (4 * R) ^ n * (Real.log 2 + ℓ) + ℓ) +
    2 * n / δ * ((8 * R) ^ n * R ^ n * (Real.log 2 + ℓ)) + 1

theorem gapThreshold_nonneg {n R : ℕ} {δ ℓ : ℝ} (hn : 1 ≤ n) (hδ : 0 < δ) (hℓ : 0 ≤ ℓ) :
    0 ≤ gapThreshold n R δ ℓ :=
  le_trans (by positivity) (terms_le_gapThreshold (R := R) hn hδ hℓ).1

theorem terms_le_quotThreshold {n R p : ℕ} {δ ℓ : ℝ} (hp : 1 ≤ p) (hpn : p ≤ n) (hδ : 0 < δ)
    (hℓ : 0 ≤ ℓ) :
    gapThreshold p (R ^ n) (δ / (2 * n)) ((8 * R) ^ n * (Real.log 2 + ℓ)) ≤
        quotThreshold n R δ ℓ ∧
      2 * n / δ * (Real.log n + (4 * R) ^ n * (Real.log 2 + ℓ) + ℓ) ≤ quotThreshold n R δ ℓ ∧
      2 * n / δ * ((8 * R) ^ n * R ^ n * (Real.log 2 + ℓ)) < quotThreshold n R δ ℓ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hδ' : 0 < δ / (2 * n) := by positivity
  have hl2 : 0 ≤ Real.log 2 + ℓ := by have := Real.log_nonneg one_le_two; linarith
  have hln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hg : ∀ q ∈ Icc 1 n,
      0 ≤ gapThreshold q (R ^ n) (δ / (2 * n)) ((8 * R) ^ n * (Real.log 2 + ℓ)) :=
    fun q hq ↦ gapThreshold_nonneg (mem_Icc.1 hq).1 hδ' (by positivity)
  have h1 := single_le_sum hg (mem_Icc.2 ⟨hp, hpn⟩)
  have h2 := sum_nonneg hg
  have t2 : 0 ≤ 2 * n / δ * (Real.log n + (4 * R) ^ n * (Real.log 2 + ℓ) + ℓ) := by positivity
  have t3 : 0 ≤ 2 * n / δ * ((8 * R) ^ n * R ^ n * (Real.log 2 + ℓ)) := by positivity
  unfold quotThreshold
  refine ⟨by linarith, by linarith, by linarith⟩

theorem quotThreshold_mono {n R : ℕ} {δ ℓ ℓ' : ℝ} (hn : 1 ≤ n) (hδ : 0 < δ) (hℓ : ℓ ≤ ℓ') :
    quotThreshold n R δ ℓ ≤ quotThreshold n R δ ℓ' := by
  have : (0 : ℝ) < n := Nat.cast_pos.2 hn
  unfold quotThreshold
  gcongr with p hp
  · exact gapThreshold_mono (mem_Icc.1 hp).1 (by positivity) (by gcongr)

/-- The threshold is affine in `ℓ = log H_L`. -/
theorem quotThreshold_eq (n R : ℕ) (δ ℓ : ℝ) :
    quotThreshold n R δ ℓ =
      quotThreshold n R δ 0 + ℓ * (quotThreshold n R δ 1 - quotThreshold n R δ 0) := by
  have hg : ∀ (p : ℕ) (x : ℝ), gapThreshold p (R ^ n) (δ / (2 * n)) x =
      gapThreshold p (R ^ n) (δ / (2 * n)) 0 +
        x * (gapThreshold p (R ^ n) (δ / (2 * n)) 1 - gapThreshold p (R ^ n) (δ / (2 * n)) 0) :=
    fun p x ↦ by unfold gapThreshold; ring
  simp only [quotThreshold]
  rw [sum_congr rfl fun p _ ↦ hg p ((8 * R) ^ n * (Real.log 2 + ℓ)),
    sum_congr rfl fun p _ ↦ hg p ((8 * R) ^ n * (Real.log 2 + 0)),
    sum_congr rfl fun p _ ↦ hg p ((8 * R) ^ n * (Real.log 2 + 1)), sum_add_distrib,
    sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  ring

theorem quotThreshold_pos {n R : ℕ} {δ ℓ : ℝ} (hn : 1 ≤ n) (hδ : 0 < δ) (hℓ : 0 ≤ ℓ) :
    0 < quotThreshold n R δ ℓ := by
  have hl2 : 0 ≤ Real.log 2 + ℓ := by have := Real.log_nonneg one_le_two; linarith
  exact lt_of_le_of_lt (by positivity) (terms_le_quotThreshold (R := R) le_rfl hn hδ hℓ).2.2

/-- **The exponent `ω₀ = δ⁻¹ log 3R`** of Theorem 2.3. -/
noncomputable def cutRatio (R : ℕ) (δ : ℝ) : ℝ := Real.log (3 * R) / δ

theorem one_lt_cutRatio {R : ℕ} (hR : 2 ≤ R) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 < cutRatio R δ := by
  have h6 : (6 : ℝ) ≤ 3 * R := by
    have : (2 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have h1 : 1 < Real.log (3 * R) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_d9]
  rw [cutRatio, lt_div_iff₀ hδ]
  linarith

/-- A bound for `log C / log C₀`, `log C = quotThreshold n R δ (log H_L)` the threshold and
`C₀ = max(H_L^{1/R}, n^{1/δ})`: `log C₀ ≥ log 2 / δ` and `log C₀ ≥ log H_L / R`. -/
noncomputable def intervalBound (n R : ℕ) (δ : ℝ) : ℝ :=
  quotThreshold n R δ 0 * δ / Real.log 2 + R * (quotThreshold n R δ 1 - quotThreshold n R δ 0)

/-- **The number of intervals** in Theorem 2.3: `[C₀, C)` and the intervals `[a, a^{2ω}]` of
Theorem 8.1 for the quotient, all cut into intervals `[b, b^{ω₀})`. Only the quotient by `T`
occurs, of dimension `p = n - dim T`, so the count takes the largest over `1 ≤ p ≤ n`. -/
noncomputable def intervalCount (n R : ℕ) (δ : ℝ) : ℕ :=
  Real.cutCount (intervalBound n R δ) (cutRatio R δ) +
    (Icc 1 n).sup fun p ↦ gapIntervals p (R ^ n) (δ / (2 * n)) *
      Real.cutCount (2 * gapRatio p (R ^ n) (δ / (2 * n))) (cutRatio R δ)

/-! ### EF13 (18.23): the reduction to Theorem 8.1 -/

section Reduction

variable {K : Type} [Field K] [NumberField K] {n k m : ℕ} {Ω : Type*} [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω] (L : FormSystem K (Fin n))
  (c : FormExponent K (Fin n)) (S : Splitting K n k m)

omit [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω] in
theorem sum_quotNormExp_arch (hm : 0 < m) (v : InfinitePlace K) :
    ∑ t, (L.quotNormExp S c).arch v t = 0 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  simp only [quotNormExp, FormExponent.divConst, ← sum_div, FormExponent.sum_center_arch,
    zero_div]

omit [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω] in
theorem sum_quotNormExp_fin (hm : 0 < m) (v : FinitePlace K) :
    ∑ t, (L.quotNormExp S c).fin v t = 0 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  simp only [quotNormExp, FormExponent.divConst, ← sum_div, FormExponent.sum_center_fin,
    zero_div]

omit [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω] in
theorem quotNormExp_fin_eq_zero {v : FinitePlace K} (hv : c.fin v = 0) :
    (L.quotNormExp S c).fin v = 0 := by
  funext t
  simp [quotNormExp_fin, hv]

/-- **EF13 Prop. 18.5**: if `H_{L,c,Q}(x) ≤ Δ_L^{1/n} Q^{-δ}` and `Q` is large, then
`H_{L'',d,Q'}(φ'' x) ≤ Q'^{-δ/2n}`, `Q' = Q^{n/m}` (EF13: `Q'^{-99δ/100n}`). -/
theorem absMulHeight_quotNormExp_le_rpow (hc : c.sum = 0) {T : Submodule Ω (Fin n → Ω)}
    (hT : Submodule.IsDestabilizing (L.subspaceWeight c) ⊤ T)
    (hST : (Submodule.span K (Set.range S.incl.col)).extendPi Ω = T) (hm : 0 < m) {R : ℕ}
    (hR : #L.forms ≤ R) {δ : ℝ} (hδ : 0 < δ) {Q : ℝ} (hQ : 1 ≤ Q)
    (hthr : 2 * n / δ * (Real.log n + (4 * R) ^ n * (Real.log 2 + Real.log L.absFormHeight) +
      Real.log L.absFormHeight) ≤ Real.log Q) {x : Fin n → Ω}
    (hx : L.absMulHeight (c.weight (zero_lt_one.trans_le hQ)) x ≤
      L.absDet ^ ((n : ℝ)⁻¹) * Q ^ (-δ)) :
    (L.quotSystem S c).absMulHeight ((L.quotNormExp S c).weight
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le hQ) ((n : ℝ) / m))) (S.projLin Ω x) ≤
      (Q ^ ((n : ℝ) / m)) ^ (-(δ / (2 * n))) := by
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hkm := S.card_eq
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hmn : (m : ℝ) ≤ n := Nat.cast_le.2 (by omega)
  have hH : 1 ≤ L.absFormHeight := L.one_le_absFormHeight
  set ℓ := Real.log L.absFormHeight
  have hℓ : 0 ≤ ℓ := Real.log_nonneg hH
  have hΔ : 0 < L.absDet := L.absDet_pos
  set A := (n : ℝ) * (2 * L.absFormHeight) ^ ((4 * #L.forms) ^ n)
  have hA : 0 < A := by positivity
  set B := A * L.absDet ^ ((n : ℝ)⁻¹)
  have hB : 0 < B := by positivity
  have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg hQ
  set Q' := Q ^ ((n : ℝ) / m)
  have hQ'0 : 0 < Q' := by positivity
  have hQQ' : Real.log Q ≤ Real.log Q' := by
    rw [Real.log_rpow hQ0]
    exact le_mul_of_one_le_left hlogQ ((one_le_div (by linarith)).2 hmn)
  have h2H : Real.log (2 * L.absFormHeight) = Real.log 2 + ℓ :=
    Real.log_mul two_ne_zero (by positivity)
  have hl2 : 0 ≤ Real.log 2 + ℓ := by rw [← h2H]; exact Real.log_nonneg (by linarith)
  have hlogB : Real.log B ≤ Real.log n + (4 * R) ^ n * (Real.log 2 + ℓ) + ℓ := by
    rw [Real.log_mul hA.ne' (by positivity), Real.log_mul hn.ne' (by positivity), Real.log_pow,
      Real.log_rpow hΔ, h2H]
    have h1 : (((4 * #L.forms) ^ n : ℕ) : ℝ) ≤ (4 * R) ^ n := by
      exact_mod_cast Nat.pow_le_pow_left (by omega) n
    have h2 : (n : ℝ)⁻¹ * Real.log L.absDet ≤ ℓ := by
      have h3 := Real.log_le_log hΔ L.absDet_le_absFormHeight
      have h4 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have h5 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 hl2]
  have hX : Real.log n + (4 * R) ^ n * (Real.log 2 + ℓ) + ℓ ≤ δ / (2 * n) * Real.log Q := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at hthr
    linarith
  have hBQ : B ≤ Q' ^ (δ / (2 * n)) := by
    rw [Real.rpow_def_of_pos hQ'0, ← Real.exp_log hB]
    refine Real.exp_le_exp.2 ?_
    have : δ / (2 * n) * Real.log Q ≤ δ / (2 * n) * Real.log Q' := by gcongr
    linarith
  have hQd : Q ^ (-δ) ≤ Q' ^ (-(δ / n)) := by
    rw [← Real.rpow_mul hQ0.le]
    refine Real.rpow_le_rpow_of_exponent_le hQ ?_
    have : (n : ℝ) / m * (-(δ / n)) = -(δ / m) := by field_simp
    rw [this, neg_le_neg_iff]
    exact div_le_self hδ.le hm'
  calc _ ≤ A * L.absMulHeight (c.weight hQ0) x :=
        L.absMulHeight_quotNormExp_le c S hc hT hST hm hQ x
    _ ≤ A * (L.absDet ^ ((n : ℝ)⁻¹) * Q ^ (-δ)) := by gcongr
    _ = B * Q ^ (-δ) := by ring
    _ ≤ Q' ^ (δ / (2 * n)) * Q' ^ (-(δ / n)) := by gcongr
    _ = Q' ^ (-(δ / (2 * n))) := by
      rw [← Real.rpow_add hQ'0]
      congr 1
      field_simp
      ring

/-- `log H_{L''} ≤ (8R)ⁿ log (2 H_L)` (EF13 Lemma 18.4). -/
theorem log_absFormHeight_quotSystem_le {T : Submodule Ω (Fin n → Ω)}
    (hT : Submodule.IsDestabilizing (L.subspaceWeight c) ⊤ T)
    (hST : (Submodule.span K (Set.range S.incl.col)).extendPi Ω = T) (hm : 0 < m) {R : ℕ}
    (hR : #L.forms ≤ R) :
    Real.log (L.quotSystem S c).absFormHeight ≤
      (8 * R) ^ n * (Real.log 2 + Real.log L.absFormHeight) := by
  have hH : 1 ≤ L.absFormHeight := L.one_le_absFormHeight
  have h2H : 1 ≤ 2 * L.absFormHeight := by linarith
  have h := (L.absFormHeight_quotSystem_le_of_isDestabilizing c S hT hST hm).trans
    (pow_le_pow_right₀ h2H (Nat.pow_le_pow_left (by omega : 8 * #L.forms ≤ 8 * R) n))
  refine (Real.log_le_log (zero_lt_one.trans_le (L.quotSystem S c).one_le_absFormHeight) h).trans
    (le_of_eq ?_)
  rw [Real.log_pow, Real.log_mul two_ne_zero (by positivity)]
  push_cast
  ring

/-- **The case `n - k = 1`** (EF13, proof of Theorem 2.3): then `d = 0`, so the heights on the
quotient are bounded below independently of `Q'` (EF13 Lemma 7.1), and a point of height
`≤ Q'^{-δ/2n}` forces `Q'` to be small. -/
theorem false_of_card_eq_one (S : Splitting K n k 1) {T : Submodule Ω (Fin n → Ω)}
    (hT : Submodule.IsDestabilizing (L.subspaceWeight c) ⊤ T)
    (hST : (Submodule.span K (Set.range S.incl.col)).extendPi Ω = T) {R : ℕ}
    (hR : #L.forms ≤ R) {δ : ℝ} (hδ : 0 < δ) {Q : ℝ} (hQ : 1 ≤ Q)
    (hthr : 2 * n / δ * ((8 * R) ^ n * R ^ n * (Real.log 2 + Real.log L.absFormHeight)) <
      Real.log Q) {y : Fin 1 → Ω} (hy : y ≠ 0)
    (hyQ : (L.quotSystem S c).absMulHeight ((L.quotNormExp S c).weight
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le hQ) ((n : ℝ) / (1 : ℕ)))) y ≤
      (Q ^ ((n : ℝ) / (1 : ℕ))) ^ (-(δ / (2 * n)))) : False := by
  have hkm := S.card_eq
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  set L'' := L.quotSystem S c
  set d := L.quotNormExp S c
  set Q' := Q ^ ((n : ℝ) / (1 : ℕ))
  have hQ' : 1 ≤ Q' := Real.one_le_rpow hQ (by positivity)
  have hQ'0 : 0 < Q' := zero_lt_one.trans_le hQ'
  have hda : ∀ v t, d.arch v t = 0 := fun v t ↦ by
    rw [quotNormExp_arch, Fin.sum_univ_one, Subsingleton.elim t 0]
    simp
  have hdf : ∀ v t, d.fin v t = 0 := fun v t ↦ by
    rw [quotNormExp_fin, Fin.sum_univ_one, Subsingleton.elim t 0]
    simp
  have hlow := L''.le_absMulHeight_weight d hQ' hy (Ω := Ω)
  simp only [hda, hdf, ciSup_const, sum_const_zero, finsum_zero, add_zero, neg_zero,
    Real.rpow_zero, mul_one, Fintype.card_fin, Nat.choose_one_right, Nat.cast_one, inv_one,
    one_mul] at hlow
  have h := hlow.trans hyQ
  -- take logarithms: `δ/2n log Q' ≤ r log H_{L''}`
  have hH'' : 1 ≤ L''.absFormHeight := L''.one_le_absFormHeight
  have hH''0 : 0 < L''.absFormHeight := zero_lt_one.trans_le hH''
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_rpow hH''0, Real.log_rpow hQ'0] at hlog
  have hlH := L.log_absFormHeight_quotSystem_le c S hT hST one_pos hR
  have hlH0 : 0 ≤ Real.log L''.absFormHeight := Real.log_nonneg hH''
  have hr : ((#L''.forms : ℕ) : ℝ) ≤ (R : ℝ) ^ n := by
    have h1 := L.card_forms_quotSystem_le S c
    have h2 : #L.forms ^ (k + 1) ≤ R ^ n :=
      (Nat.pow_le_pow_left hR _).trans (Nat.pow_le_pow_right (by have := L.le_card_forms; omega)
        (by omega))
    exact_mod_cast h1.trans h2
  have hQQ' : Real.log Q ≤ Real.log Q' := by
    rw [Real.log_rpow hQ0, Nat.cast_one, div_one]
    exact le_mul_of_one_le_left (Real.log_nonneg hQ) (by exact_mod_cast (show 1 ≤ n by omega))
  have hkey : δ / (2 * n) * Real.log Q' ≤ (R : ℝ) ^ n * ((8 * R) ^ n *
      (Real.log 2 + Real.log L.absFormHeight)) := by
    calc δ / (2 * n) * Real.log Q' ≤ (#L''.forms : ℝ) * Real.log L''.absFormHeight := by
          linarith
      _ ≤ (R : ℝ) ^ n * ((8 * R) ^ n * (Real.log 2 + Real.log L.absFormHeight)) := by
          gcongr
  have hthr' : (8 * R) ^ n * R ^ n * (Real.log 2 + Real.log L.absFormHeight) <
      δ / (2 * n) * Real.log Q := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hδ] at hthr
    linarith
  have : δ / (2 * n) * Real.log Q ≤ δ / (2 * n) * Real.log Q' := by gcongr
  nlinarith

/-- **EF13 (18.23)** for a splitting adapted to the destabilizing subspace `T`: the `Q` above the
threshold with a point `x ∉ T`, `H_{L,c,Q}(x) ≤ Δ_L^{1/n} Q^{-δ}`, lie in the intervals
`[a, a^{2ω}]` of Theorem 8.1 for `(L'', d)` with `n - k` variables, `Rⁿ` forms and `δ / 2n`,
rescaled by `Q = Q'^{(n-k)/n}`. -/
theorem exists_intervals_of_splitting (hc : c.sum = 0)
    (hsup : (∑ v, ⨆ i, c.arch v i) + ∑ᶠ v, ⨆ i, c.fin v i ≤ 1) {R : ℕ} (hR : #L.forms ≤ R)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {T : Submodule Ω (Fin n → Ω)}
    (hT : Submodule.IsDestabilizing (L.subspaceWeight c) ⊤ T)
    (hST : (Submodule.span K (Set.range S.incl.col)).extendPi Ω = T) (hm : 0 < m) :
    ∃ a : Fin (gapIntervals m (R ^ n) (δ / (2 * n))) → ℝ, (∀ i, 1 < a i) ∧
      ∀ (Q : ℝ) (hQ : 1 ≤ Q), Real.exp (quotThreshold n R δ (Real.log L.absFormHeight)) ≤ Q →
      ∀ x : Fin n → Ω, x ∉ T → L.absMulHeight (c.weight (zero_lt_one.trans_le hQ)) x ≤
        L.absDet ^ ((n : ℝ)⁻¹) * Q ^ (-δ) →
      ∃ i, a i ≤ Q ∧ Q ≤ a i ^ (2 * gapRatio m (R ^ n) (δ / (2 * n))) := by
  have hkm := S.card_eq
  have hnR := L.le_card_forms.trans hR
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hℓ : 0 ≤ Real.log L.absFormHeight := Real.log_nonneg L.one_le_absFormHeight
  have hterms := terms_le_quotThreshold (R := R) hm (by omega : m ≤ n) hδ hℓ
  have hlog : ∀ Q, Real.exp (quotThreshold n R δ (Real.log L.absFormHeight)) ≤ Q →
      quotThreshold n R δ (Real.log L.absFormHeight) ≤ Real.log Q := fun Q hQ ↦
    (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hQ)).2 hQ
  have hproj : ∀ x ∉ T, S.projLin Ω x ≠ 0 := fun x hx h ↦
    hx (by rw [← ker_projLin_eq S hST]; exact h)
  -- the height on the quotient (EF13 Prop. 18.5)
  have key : ∀ (Q : ℝ) (hQ : 1 ≤ Q), Real.exp (quotThreshold n R δ (Real.log L.absFormHeight)) ≤ Q →
      ∀ x : Fin n → Ω, L.absMulHeight (c.weight (zero_lt_one.trans_le hQ)) x ≤
        L.absDet ^ ((n : ℝ)⁻¹) * Q ^ (-δ) →
      (L.quotSystem S c).absMulHeight ((L.quotNormExp S c).weight
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le hQ) ((n : ℝ) / m))) (S.projLin Ω x) ≤
      (Q ^ ((n : ℝ) / m)) ^ (-(δ / (2 * n))) := fun Q hQ hthr x hx ↦
    L.absMulHeight_quotNormExp_le_rpow c S hc hT hST hm hR hδ hQ
      (hterms.2.1.trans (hlog Q hthr)) hx
  rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm2
  · refine ⟨fun _ ↦ 2, fun _ ↦ one_lt_two, fun Q hQ hthr x hx hxQ ↦ ?_⟩
    exact (L.false_of_card_eq_one c S hT hST hR hδ hQ (hterms.2.2.trans_le (hlog Q hthr))
      (hproj x hx) (key Q hQ hthr x hxQ)).elim
  -- `m ≥ 2`: Theorem 8.1 for `(L'', d)`
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : FinitePlace K, c.fin v₀ = 0 := by
    obtain ⟨v, hv⟩ := c.finite_setOf_fin_ne_zero.infinite_compl.nonempty
    exact ⟨v, not_not.1 hv⟩
  have hR'' : #(L.quotSystem S c).forms ≤ R ^ n :=
    (L.card_forms_quotSystem_le S c).trans ((Nat.pow_le_pow_left hR _).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have hmR'' : m ≤ R ^ n := (by omega : m ≤ R).trans (Nat.le_self_pow (by omega) R)
  have hδ' : 0 < δ / (2 * n) := by positivity
  have hδ'1 : δ / (2 * n) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
  have hsup' : (∑ v, ⨆ t, (L.quotNormExp S c).arch v t) +
      ∑ᶠ v, ⨆ t, (L.quotNormExp S c).fin v t ≤ 1 := by
    have := L.sum_iSup_quotNormExp_le S c hm
    rw [hc, zero_div, sub_zero] at this
    exact this.trans hsup
  have hT' : Submodule.IsDestabilizing (L.subspaceWeight c) ⊤ (LinearMap.ker (S.projLin Ω)) := by
    rwa [ker_projLin_eq S hST]
  obtain ⟨a, ha1, ha⟩ := (L.quotSystem S c).exists_intervals_of_fin_eq_zero (L.quotNormExp S c)
    hm2 hR'' hmR'' hδ' hδ'1 (L.sum_quotNormExp_arch c S hm) (L.sum_quotNormExp_fin c S hm)
    hsup' (L.quotNormExp_fin_eq_zero c S hv₀)
    (fun U hU ↦ L.subspaceWeight_quotNormExp_nonpos S c hm hT' hU)
  have hmn : (0 : ℝ) < (m : ℝ) / n := by
    have : (0 : ℝ) < m := Nat.cast_pos.2 hm
    positivity
  refine ⟨fun i ↦ a i ^ ((m : ℝ) / n), fun i ↦ Real.one_lt_rpow (ha1 i) hmn,
    fun Q hQ hthr x hx hxQ ↦ ?_⟩
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hlQ := hlog Q hthr
  have hQ1 : 1 < Q := by
    rw [← Real.exp_zero]
    have hl2 : 0 ≤ Real.log 2 + Real.log L.absFormHeight := by
      have := Real.log_nonneg one_le_two; linarith
    exact (Real.exp_lt_exp.2 (lt_of_le_of_lt (by positivity) hterms.2.2)).trans_le hthr
  set Q' := Q ^ ((n : ℝ) / m)
  have hQ' : 1 < Q' := Real.one_lt_rpow hQ1 (by positivity)
  have hQQ' : Real.log Q ≤ Real.log Q' := by
    rw [Real.log_rpow hQ0]
    refine le_mul_of_one_le_left (Real.log_nonneg hQ) ((one_le_div (Nat.cast_pos.2 hm)).2 ?_)
    exact_mod_cast (show m ≤ n by omega)
  have hQ'Q : Q' ^ ((m : ℝ) / n) = Q := by
    rw [← Real.rpow_mul hQ0.le, div_mul_div_cancel₀ (Nat.cast_pos.2 hm).ne', div_self hn.ne',
      Real.rpow_one]
  obtain ⟨i, h1, h2⟩ := ha Q' hQ' (by
      rw [← Real.exp_log (zero_lt_one.trans hQ')]
      refine Real.exp_le_exp.2 (le_trans ?_ (hterms.1.trans (hlQ.trans hQQ')))
      exact gapThreshold_mono (by omega) hδ'
        (L.log_absFormHeight_quotSystem_le c S hT hST hm hR))
    (S.projLin Ω x) (hproj x hx) (key Q hQ hthr x hxQ)
  refine ⟨i, ?_, ?_⟩
  · rw [← hQ'Q]
    exact Real.rpow_le_rpow (zero_lt_one.trans (ha1 i)).le h1 hmn.le
  · rw [← hQ'Q, ← Real.rpow_mul (zero_lt_one.trans (ha1 i)).le, mul_comm,
      Real.rpow_mul (zero_lt_one.trans (ha1 i)).le]
    exact Real.rpow_le_rpow (zero_lt_one.trans hQ').le h2 hmn.le

/-- **EF13 (18.23)**: for the destabilizing subspace `T = T(L, c)` of dimension `k`, the `Q` above
the threshold with a point `x ∉ T`, `H_{L,c,Q}(x) ≤ Δ_L^{1/n} Q^{-δ}`, lie in
`gapIntervals (n - k) Rⁿ (δ / 2n)` intervals `[a, a^{2ω}]`, `ω = gapRatio (n - k) Rⁿ (δ / 2n)`. -/
theorem exists_intervals_of_isDestabilizing (hc : c.sum = 0)
    (hsup : (∑ v, ⨆ i, c.arch v i) + ∑ᶠ v, ⨆ i, c.fin v i ≤ 1) {R : ℕ} (hR : #L.forms ≤ R)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {T : Submodule Ω (Fin n → Ω)}
    (hT : Submodule.IsDestabilizing (L.subspaceWeight c) ⊤ T) :
    ∃ a : Fin (gapIntervals (n - finrank Ω T) (R ^ n) (δ / (2 * n))) → ℝ, (∀ i, 1 < a i) ∧
      ∀ (Q : ℝ) (hQ : 1 ≤ Q), Real.exp (quotThreshold n R δ (Real.log L.absFormHeight)) ≤ Q →
      ∀ x : Fin n → Ω, x ∉ T → L.absMulHeight (c.weight (zero_lt_one.trans_le hQ)) x ≤
        L.absDet ^ ((n : ℝ)⁻¹) * Q ^ (-δ) →
      ∃ i, a i ≤ Q ∧ Q ≤ a i ^ (2 * gapRatio (n - finrank Ω T) (R ^ n) (δ / (2 * n))) := by
  obtain ⟨S, hS⟩ := Splitting.exists_range_inclLin
    (L.isDefinedOver_of_isDestabilizing c hT Submodule.isDefinedOver_top)
  have hm : 0 < n - finrank Ω T := by
    have := Submodule.finrank_lt hT.lt.ne
    rw [Module.finrank_fin_fun] at this
    omega
  exact L.exists_intervals_of_splitting c S hc hsup hR hδ hδ1 hT
    ((range_inclLin_eq_extendPi S).symm.trans hS) hm

/-- **The cutting step of EF13 Theorem 2.3**: if the `Q ≥ C`,
`log C = quotThreshold n R δ (log H_L)`, with a property `P` lie in the intervals `[a, a^{2ω}]`
of Theorem 8.1 for a quotient of dimension `1 ≤ m ≤ n` (`m` variables, `Rⁿ` forms and `δ / 2n`),
then the `Q ≥ C₀ = max(H_L^{1/R}, n^{1/δ})` with `P` lie in at most `intervalCount n R δ`
intervals `[b, b^{ω₀})`, `b ≥ C₀`. -/
theorem exists_cover_of_intervals (hn : 2 ≤ n) {R : ℕ} (hR : #L.forms ≤ R) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (P : ∀ Q : ℝ, 1 ≤ Q → Prop)
    (a : Fin (gapIntervals m (R ^ n) (δ / (2 * n))) → ℝ) (ha1 : ∀ i, 1 < a i)
    (ha : ∀ (Q : ℝ) (hQ : 1 ≤ Q), Real.exp (quotThreshold n R δ (Real.log L.absFormHeight)) ≤ Q →
      P Q hQ → ∃ i, a i ≤ Q ∧ Q ≤ a i ^ (2 * gapRatio m (R ^ n) (δ / (2 * n)))) :
    ∃ s : Finset ℝ, #s ≤ intervalCount n R δ ∧
      (∀ b ∈ s, max (L.absFormHeight ^ ((R : ℝ)⁻¹)) ((n : ℝ) ^ δ⁻¹) ≤ b) ∧
      ∀ (Q : ℝ) (hQ : 1 ≤ Q), max (L.absFormHeight ^ ((R : ℝ)⁻¹)) ((n : ℝ) ^ δ⁻¹) ≤ Q →
      P Q hQ → ∃ b ∈ s, b ≤ Q ∧ Q < b ^ cutRatio R δ := by
  classical
  have hnR := L.le_card_forms.trans hR
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 (by omega)
  have hH : 1 ≤ L.absFormHeight := L.one_le_absFormHeight
  set ℓ := Real.log L.absFormHeight
  have hℓ : 0 ≤ ℓ := Real.log_nonneg hH
  set C₀ := max (L.absFormHeight ^ ((R : ℝ)⁻¹)) ((n : ℝ) ^ δ⁻¹)
  set ω₀ := cutRatio R δ
  have hω₀ : 1 < ω₀ := one_lt_cutRatio (by omega) hδ hδ1
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hC₀ : 1 < C₀ := lt_max_of_lt_right (Real.one_lt_rpow hn1 (inv_pos.2 hδ))
  have hC₀0 : 0 < C₀ := zero_lt_one.trans hC₀
  -- `log C₀ ≥ log 2 / δ` and `log C₀ ≥ ℓ / R`
  have hlC₀n : Real.log 2 / δ ≤ Real.log C₀ := by
    calc Real.log 2 / δ ≤ Real.log n / δ := by
          gcongr
          exact_mod_cast (show 2 ≤ n from hn)
      _ = Real.log ((n : ℝ) ^ δ⁻¹) := by rw [Real.log_rpow (by linarith), div_eq_inv_mul]
      _ ≤ Real.log C₀ := Real.log_le_log (by positivity) (le_max_right _ _)
  have hlC₀H : ℓ / R ≤ Real.log C₀ := by
    calc ℓ / R = Real.log (L.absFormHeight ^ ((R : ℝ)⁻¹)) := by
          rw [Real.log_rpow (by linarith), div_eq_inv_mul]
      _ ≤ Real.log C₀ := Real.log_le_log (by positivity) (le_max_left _ _)
  have hl2 : 0 < Real.log 2 / δ := div_pos (Real.log_pos one_lt_two) hδ
  have hlC₀ : 0 < Real.log C₀ := hl2.trans_le hlC₀n
  set N₀ := Real.cutCount (intervalBound n R δ) ω₀
  set N₁ := Real.cutCount (2 * gapRatio m (R ^ n) (δ / (2 * n))) ω₀
  set s := ((range N₀).image fun j ↦ C₀ ^ (ω₀ ^ j)) ∪
    ((univ ×ˢ range N₁).image fun p : Fin (gapIntervals m (R ^ n) (δ / (2 * n))) × ℕ ↦
      max (a p.1 ^ (ω₀ ^ p.2)) C₀)
  refine ⟨s, ?_, ?_, ?_⟩
  · refine (card_union_le _ _).trans (add_le_add (card_image_le.trans (card_range _).le) ?_)
    refine card_image_le.trans ?_
    rw [card_product, card_range, card_univ, Fintype.card_fin]
    exact le_sup (f := fun p ↦ gapIntervals p (R ^ n) (δ / (2 * n)) *
      Real.cutCount (2 * gapRatio p (R ^ n) (δ / (2 * n))) ω₀) (mem_Icc.2 ⟨hm, hmn⟩)
  · intro b hb
    rcases mem_union.1 hb with h | h
    · obtain ⟨j, -, rfl⟩ := mem_image.1 h
      exact Real.self_le_rpow_of_one_le hC₀.le (one_le_pow₀ hω₀.le)
    · obtain ⟨p, -, rfl⟩ := mem_image.1 h
      exact le_max_right _ _
  intro Q hQ hC₀Q hPQ
  set Θ := quotThreshold n R δ ℓ
  by_cases hΘ : Real.exp Θ ≤ Q
  · obtain ⟨i, h1, h2⟩ := ha Q hQ hΘ hPQ
    obtain ⟨j, hj, h3, h4⟩ := Real.exists_cut (ha1 i) hω₀ h1 h2
    refine ⟨max (a i ^ (ω₀ ^ j)) C₀, mem_union_right _ (mem_image.2 ⟨(i, j),
      mem_product.2 ⟨mem_univ _, mem_range.2 hj⟩, rfl⟩), max_le h3 hC₀Q, h4.trans_le ?_⟩
    exact Real.rpow_le_rpow (Real.rpow_nonneg (zero_lt_one.trans (ha1 i)).le _)
      (le_max_left _ _) (by linarith)
  · rw [not_le] at hΘ
    have hΘ0 : 0 < Θ := quotThreshold_pos (by omega) hδ hℓ
    have hQθ : Q ≤ C₀ ^ (Θ / Real.log C₀) := by
      rw [Real.rpow_def_of_pos hC₀0, mul_div_cancel₀ _ hlC₀.ne']
      exact hΘ.le
    obtain ⟨j, hj, h3, h4⟩ := Real.exists_cut hC₀ hω₀ hC₀Q hQθ
    refine ⟨C₀ ^ (ω₀ ^ j), mem_union_left _ (mem_image.2 ⟨j, mem_range.2 (hj.trans_le ?_), rfl⟩),
      h3, h4⟩
    refine Real.cutCount_mono (div_pos hΘ0 hlC₀) ?_ hω₀
    -- `log C / log C₀ ≤ intervalBound n R δ`
    have hA : 0 ≤ quotThreshold n R δ 0 := (quotThreshold_pos (by omega) hδ le_rfl).le
    have hB : 0 ≤ quotThreshold n R δ 1 - quotThreshold n R δ 0 :=
      sub_nonneg.2 (quotThreshold_mono (by omega) hδ zero_le_one)
    have h1 : quotThreshold n R δ 0 / Real.log C₀ ≤ quotThreshold n R δ 0 * δ / Real.log 2 :=
      calc quotThreshold n R δ 0 / Real.log C₀ ≤ quotThreshold n R δ 0 / (Real.log 2 / δ) :=
            div_le_div_of_nonneg_left hA hl2 hlC₀n
        _ = quotThreshold n R δ 0 * δ / Real.log 2 := by
            rw [div_div_eq_mul_div]
    have h2 : ℓ / Real.log C₀ ≤ R := by
      rw [div_le_iff₀ hlC₀]
      rw [div_le_iff₀ hR0] at hlC₀H
      linarith
    have h3 : Θ / Real.log C₀ = quotThreshold n R δ 0 / Real.log C₀ +
        ℓ / Real.log C₀ * (quotThreshold n R δ 1 - quotThreshold n R δ 0) := by
      rw [show Θ = _ from quotThreshold_eq n R δ ℓ]
      field_simp
    rw [h3, intervalBound]
    gcongr

/-- **EF13 Theorem 2.3**: let `n ≥ 2`, `(L, c)` with `Σ_v Σ_i c_iv = 0` (2.8) and
`Σ_v max_i c_iv ≤ 1` (2.9), at most `R` distinct forms, `0 < δ ≤ 1`, and `T = T(L, c)` the
destabilizing subspace (2.21). Then there is a set of at most `intervalCount n R δ` reals
`b ≥ C₀ = max(H_L^{1/R}, n^{1/δ})` such that every `Q ≥ C₀` with a point `x ∉ T`,
`H_{L,c,Q}(x) ≤ Δ_L^{1/n} Q^{-δ}` (2.24), lies in one of the intervals `[b, b^{ω₀})`,
`ω₀ = δ⁻¹ log 3R` (2.25). The count is not EF13's `m₀`. -/
theorem exists_intervals_cover (hn : 2 ≤ n) (hc : c.sum = 0)
    (hsup : (∑ v, ⨆ i, c.arch v i) + ∑ᶠ v, ⨆ i, c.fin v i ≤ 1) {R : ℕ} (hR : #L.forms ≤ R)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {T : Submodule Ω (Fin n → Ω)}
    (hT : Submodule.IsDestabilizing (L.subspaceWeight c) ⊤ T) :
    ∃ s : Finset ℝ, #s ≤ intervalCount n R δ ∧
      (∀ b ∈ s, max (L.absFormHeight ^ ((R : ℝ)⁻¹)) ((n : ℝ) ^ δ⁻¹) ≤ b) ∧
      ∀ (Q : ℝ) (hQ : 1 ≤ Q), max (L.absFormHeight ^ ((R : ℝ)⁻¹)) ((n : ℝ) ^ δ⁻¹) ≤ Q →
      ∀ x : Fin n → Ω, x ∉ T → L.absMulHeight (c.weight (zero_lt_one.trans_le hQ)) x ≤
        L.absDet ^ ((n : ℝ)⁻¹) * Q ^ (-δ) →
      ∃ b ∈ s, b ≤ Q ∧ Q < b ^ cutRatio R δ := by
  have hm : 0 < n - finrank Ω T := by
    have := Submodule.finrank_lt hT.lt.ne
    rw [Module.finrank_fin_fun] at this
    omega
  obtain ⟨a, ha1, ha⟩ := L.exists_intervals_of_isDestabilizing c hc hsup hR hδ hδ1 hT
  obtain ⟨s, hs, hsge, hsQ⟩ := L.exists_cover_of_intervals hn hR hδ hδ1 hm (by omega)
    (fun Q hQ ↦ ∃ x : Fin n → Ω, x ∉ T ∧ L.absMulHeight (c.weight (zero_lt_one.trans_le hQ)) x ≤
      L.absDet ^ ((n : ℝ)⁻¹) * Q ^ (-δ)) a ha1 fun Q hQ hΘ ⟨x, hx, hxQ⟩ ↦ ha Q hQ hΘ x hx hxQ
  exact ⟨s, hs, hsge, fun Q hQ hC₀Q x hx hxQ ↦ hsQ Q hQ hC₀Q ⟨x, hx, hxQ⟩⟩

end Reduction

end NumberField.FormSystem

end
end IntervalSource116

-- Upstream file QuantitativeSubspace/FormWeightType.lean
section IntervalSource117
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# Weight types and the destabilizing subspaces of a set of exponents

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, (2.19)–(2.21) and Lemma 15.2.
R. Stephan, *The Evertse–Ferretti interval result for a set of weights, and the exponent `1/2` in
three complexity bounds* (2026), Lemma 3.2.

The weight `w_{L,c}(U)` of (2.19), (2.20) at a place `v` is the least `Σ_{i ∈ I} c_iv` over the
index sets `I` for which the restrictions `L_i^{(v)}|_U`, `i ∈ I`, form a basis of the dual of `U`.
If all exponents of a set `𝒞` vanish outside a finite set `S₁` of places, then `w_{L,c}(U)` depends
only on `c` and on the **weight type** of `U`: its dimension and these index sets at the places of
`S₁`. Two subspaces of the same type have the same slope for every `c ∈ 𝒞`, so by the uniqueness of
the destabilizing subspace (EF13 Lemma 15.2 (i)) the subspaces `T(L, c)` of (2.21), `c ∈ 𝒞`, are
determined by their types. There are at most `(n + 1) (2^{2ⁿ})^{#S₁}` of them, however large `𝒞`
is.

* `NumberField.FormSystem.weightType`: the type of a subspace.
* `NumberField.FormSystem.subspaceWeight_eq_of_weightType_eq`: the weight depends only on the type.
* `NumberField.FormSystem.eq_of_isDestabilizing_of_weightType_eq`: `T(L, c₁) = T(L, c₂)` when the
  two have the same type.
* `NumberField.FormSystem.exists_finset_isDestabilizing`: all `T(L, c)`, `c ∈ 𝒞`, lie in one finite
  set of at most `(n + 1) (2^{2ⁿ})^{#S₁}` subspaces.
-/



open Finset Module

namespace NumberField.FormSystem

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (L : FormSystem K (Fin n))
  {Ω : Type*} [Field Ω] [Algebra K Ω] (S₁ : Finset (InfinitePlace K ⊕ FinitePlace K))

open scoped Classical in
/-- **The weight type** of a subspace `U ⊆ Ωⁿ` on the places of `S₁`: its dimension and, at every
`v ∈ S₁`, the index sets `I` with `(L_i^{(v)}|_U)_{i ∈ I}` a basis of the dual of `U`. -/
noncomputable def weightType (U : Submodule Ω (Fin n → Ω)) :
    ℕ × (S₁ → Finset (Finset (Fin n))) :=
  (finrank Ω U, fun v ↦ univ.filter fun I ↦ Submodule.IsFormBasis (matrixForms (L.mat v.1)) U I)

omit [NumberField K] in
/-- The local weight depends only on the index sets of the bases. -/
theorem formWeight_congr {A : Matrix (Fin n) (Fin n) K} (c : Fin n → ℝ)
    {U U' : Submodule Ω (Fin n → Ω)}
    (h : {I | Submodule.IsFormBasis (matrixForms A) U I} =
      {I | Submodule.IsFormBasis (matrixForms A) U' I}) :
    Submodule.formWeight (matrixForms A) c U = Submodule.formWeight (matrixForms A) c U' := by
  unfold Submodule.formWeight
  rw [h]

variable {L S₁}

/-- **The weight depends only on the type**: if `c` vanishes outside `S₁` and `U`, `U'` have the
same weight type, then `w_{L,c}(U) = w_{L,c}(U')`. -/
theorem subspaceWeight_eq_of_weightType_eq {c : FormExponent K (Fin n)}
    (hc : ∀ v ∉ S₁, c.vec v = 0) {U U' : Submodule Ω (Fin n → Ω)}
    (h : L.weightType S₁ U = L.weightType S₁ U') :
    L.subspaceWeight c U = L.subspaceWeight c U' := by
  classical
  have key : ∀ v, Submodule.formWeight (matrixForms (L.mat v)) (c.vec v) U =
      Submodule.formWeight (matrixForms (L.mat v)) (c.vec v) U' := by
    intro v
    by_cases hv : v ∈ S₁
    · refine formWeight_congr _ (Set.ext fun I ↦ ?_)
      have := Finset.ext_iff.1 (congrFun (congrArg Prod.snd h) ⟨v, hv⟩) I
      simpa [weightType] using this
    · have hker := iInf_ker_matrixForms (Ω := Ω)
        (det_ne_zero_of_mem_matSet (L.mat_mem_matSet v))
      rw [hc v hv, Submodule.formWeight_zero _ hker, Submodule.formWeight_zero _ hker]
  unfold subspaceWeight
  congr 1
  · exact sum_congr rfl fun v _ ↦ key (.inl v)
  · exact finsum_congr fun v ↦ key (.inr v)

/-- **EF13 Lemma 15.2 (i) for two exponents**: if `c₁`, `c₂` vanish outside `S₁` and their
destabilizing subspaces `T₁ = T(L, c₁)`, `T₂ = T(L, c₂)` have the same weight type, then
`T₁ = T₂`. Both have the same slope for `c₁` and for `c₂`, so each contains the other. -/
theorem eq_of_isDestabilizing_of_weightType_eq {c₁ c₂ : FormExponent K (Fin n)}
    (hc₁ : ∀ v ∉ S₁, c₁.vec v = 0) (hc₂ : ∀ v ∉ S₁, c₂.vec v = 0)
    {T₁ T₂ : Submodule Ω (Fin n → Ω)}
    (hT₁ : Submodule.IsDestabilizing (L.subspaceWeight c₁) ⊤ T₁)
    (hT₂ : Submodule.IsDestabilizing (L.subspaceWeight c₂) ⊤ T₂)
    (h : L.weightType S₁ T₁ = L.weightType S₁ T₂) : T₁ = T₂ := by
  have hd : finrank Ω T₁ = finrank Ω T₂ := congrArg Prod.fst h
  have hs : ∀ c : FormExponent K (Fin n), (∀ v ∉ S₁, c.vec v = 0) →
      Submodule.weightSlope (L.subspaceWeight c) T₂ ⊤ =
        Submodule.weightSlope (L.subspaceWeight c) T₁ ⊤ := by
    intro c hc
    unfold Submodule.weightSlope
    rw [subspaceWeight_eq_of_weightType_eq hc h, hd]
  exact le_antisymm (hT₁.least T₂ hT₂.lt (hs c₁ hc₁)) (hT₂.least T₁ hT₁.lt (hs c₂ hc₂).symm)

/-- **The destabilizing subspaces of a set of exponents**: if every `c ∈ 𝒞` vanishes outside `S₁`,
then all `T(L, c)`, `c ∈ 𝒞`, lie in one finite set of at most `(n + 1) (2^{2ⁿ})^{#S₁}` subspaces,
independently of `𝒞`. -/
theorem exists_finset_isDestabilizing (𝒞 : Set (FormExponent K (Fin n)))
    (h𝒞 : ∀ c ∈ 𝒞, ∀ v ∉ S₁, c.vec v = 0) :
    ∃ 𝒯 : Finset (Submodule Ω (Fin n → Ω)), #𝒯 ≤ (n + 1) * (2 ^ 2 ^ n) ^ #S₁ ∧
      ∀ c ∈ 𝒞, ∀ T, Submodule.IsDestabilizing (L.subspaceWeight c) ⊤ T → T ∈ 𝒯 := by
  classical
  set 𝒮 : Set (Submodule Ω (Fin n → Ω)) :=
    {T | ∃ c ∈ 𝒞, Submodule.IsDestabilizing (L.subspaceWeight c) ⊤ T} with h𝒮
  have hinj : Set.InjOn (L.weightType S₁) 𝒮 := by
    rintro T₁ ⟨c₁, hc₁, hT₁⟩ T₂ ⟨c₂, hc₂, hT₂⟩ h
    exact eq_of_isDestabilizing_of_weightType_eq (h𝒞 c₁ hc₁) (h𝒞 c₂ hc₂) hT₁ hT₂ h
  set B : Finset (ℕ × (S₁ → Finset (Finset (Fin n)))) := range (n + 1) ×ˢ univ with hB
  have hsub : L.weightType S₁ '' 𝒮 ⊆ (B : Set _) := by
    rintro _ ⟨T, -, rfl⟩
    refine mem_coe.2 (mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le ?_), mem_univ _⟩)
    change finrank Ω T ≤ n
    simpa using Submodule.finrank_le T
  have hfin : 𝒮.Finite := Set.Finite.of_finite_image (B.finite_toSet.subset hsub) hinj
  refine ⟨hfin.toFinset, ?_, fun c hc T hT ↦ hfin.mem_toFinset.2 ⟨c, hc, hT⟩⟩
  have hcard : #B = (n + 1) * (2 ^ 2 ^ n) ^ #S₁ := by
    simp [hB, card_product, Fintype.card_finset]
  rw [← hcard, ← Set.ncard_eq_toFinset_card _ hfin, ← hinj.ncard_image,
    ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hsub B.finite_toSet

end NumberField.FormSystem

end
end IntervalSource117

-- Upstream file QuantitativeSubspace/FormIntervalFamily.lean
section IntervalSource118
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# The interval result for a set of exponents

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, Theorem 2.3, §18.
R. Stephan, *The Evertse–Ferretti interval result for a set of weights, and the exponent `1/2` in
three complexity bounds* (2026), Theorem 2.1 and §3.

EF13 Theorem 2.3 is stated for one tuple of exponents `c`. Here the forms `L` are fixed and `c`
runs through a set `𝒞` of exponents, all vanishing outside a finite set `S₁` of places, with
`Σ_i c_iv = 0` at every place and a common bound `c_iv ≤ γ_v`, `Σ_v γ_v ≤ 1`. The Roth machinery
of §§13–14 takes its exponents block by block (`FormSystem.false_of_chain_family`), so Theorem 8.1
holds for all of `𝒞` with the same intervals (`FormSystem.exists_intervals_family`). The reduction
of §18 needs one quotient system for all exponents at once: it depends on `c` only through
`T = T(L, c)` and the rows `I_v(T)` selected at the places of `S₁`. Grouping `𝒞` by these, with
at most `(n + 1) (2^{2ⁿ})^{#S₁}` subspaces `T` (`FormSystem.exists_finset_isDestabilizing`) and
at most `(nⁿ)^{#S₁}` selections for each, gives the interval result for all of `𝒞` with a number
of intervals independent of `#𝒞`.

## Main results

* `NumberField.FormSystem.quotSystem_congr`: the quotient system depends on `c` only through the
  selected rows.
* `NumberField.FormSystem.quotNormExp_vec_le`, `quotNormExp_vec_eq_zero`: the normalized exponents
  on the quotient are bounded by `max_i c_iv` and vanish where `c` does.
* `NumberField.FormSystem.exists_intervals_of_fin_eq_zero_family`: Theorem 8.1 for a set of
  exponents without (8.8).
* `NumberField.FormSystem.exists_intervals_of_splitting_family`: EF13 (18.23) for a set of
  exponents with one quotient system.
* `NumberField.FormSystem.exists_intervals_cover_of_isDestabilizing_family`: Theorem 2.3 for a set
  of exponents with the same destabilizing subspace.
* `NumberField.FormSystem.exists_intervals_cover_family`: **EF13 Theorem 2.3 for a set of
  exponents**.
-/



open Finset Module Matrix

namespace NumberField.FormSystem

variable {K : Type} [Field K] [NumberField K] {n k m : ℕ}

/-! ### The quotient system and the selected rows -/

section Congr

variable (S : Splitting K n k m) (A : Matrix (Fin n) (Fin n) K) {c c' : Fin n → ℝ}

omit [NumberField K] in
theorem _root_.NumberField.Splitting.compSel_congr (h : S.sel A c = S.sel A c') :
    S.compSel A c = S.compSel A c' := by
  have : S.complSet A c = S.complSet A c' := by simp only [Splitting.complSet, h]
  simp only [Splitting.compSel, this]

omit [NumberField K] in
/-- `L''^{(v)}` depends on the exponents only through the selected rows `I_v(T)`. -/
theorem _root_.NumberField.Splitting.quotMat_congr (h : S.sel A c = S.sel A c') :
    S.quotMat A c = S.quotMat A c' := by
  unfold Splitting.quotMat Splitting.coeffMat Splitting.restrictMat
  rw [h, S.compSel_congr A h]

variable (L : FormSystem K (Fin n)) {c c' : FormExponent K (Fin n)}

/-- **The quotient system depends on the exponents only through the selected rows**: if `c` and
`c'` select the same rows `I_v(T)` at every place, then `L''` is the same for both. -/
theorem quotSystem_congr (h : ∀ v, S.sel (L.mat v) (c.vec v) = S.sel (L.mat v) (c'.vec v)) :
    L.quotSystem S c = L.quotSystem S c' := by
  have ha : ∀ v, S.quotMat (L.arch v) (c.arch v) = S.quotMat (L.arch v) (c'.arch v) :=
    fun v ↦ S.quotMat_congr _ (h (.inl v))
  have hf : ∀ v, S.quotMat (L.fin v) (c.fin v) = S.quotMat (L.fin v) (c'.fin v) :=
    fun v ↦ S.quotMat_congr _ (h (.inr v))
  simp only [quotSystem, ha, hf]

/-- With `Σ_i c_iv = 0`, the normalized exponents `d_tv` on the quotient are at most `max_i c_iv`
(EF13 (18.14) at one place). -/
theorem quotNormExp_vec_le (c : FormExponent K (Fin n)) (hm : 0 < m)
    {v : InfinitePlace K ⊕ FinitePlace K} (h0 : ∑ i, c.vec v i = 0) (t : Fin m) :
    (L.quotNormExp S c).vec v t ≤ ⨆ i, c.vec v i := by
  rcases v with v | v
  · change (L.quotNormExp S c).arch v t ≤ ⨆ i, c.arch v i
    have h0' : ∑ i, c.arch v i = 0 := h0
    have := le_iSup_sub_mean _ _ _ hm S.card_eq (sum_selEquiv S (L.arch v) (c.arch v)) t
    rw [h0', zero_div, sub_zero] at this
    rw [quotNormExp_arch]
    exact this
  · change (L.quotNormExp S c).fin v t ≤ ⨆ i, c.fin v i
    have h0' : ∑ i, c.fin v i = 0 := h0
    have := le_iSup_sub_mean _ _ _ hm S.card_eq (sum_selEquiv S (L.fin v) (c.fin v)) t
    rw [h0', zero_div, sub_zero] at this
    rw [quotNormExp_fin]
    exact this

/-- The normalized exponents on the quotient vanish where `c` does. -/
theorem quotNormExp_vec_eq_zero (c : FormExponent K (Fin n))
    {v : InfinitePlace K ⊕ FinitePlace K} (h : c.vec v = 0) : (L.quotNormExp S c).vec v = 0 := by
  funext t
  rcases v with v | v
  · have h' : c.arch v = 0 := h
    change (L.quotNormExp S c).arch v t = 0
    simp [quotNormExp_arch, h']
  · have h' : c.fin v = 0 := h
    change (L.quotNormExp S c).fin v t = 0
    simp [quotNormExp_fin, h']

end Congr

/-! ### Theorem 8.1 for a set of exponents without (8.8) -/

section Transfer

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]
  (L' : FormSystem K (Fin m))

/-- **EF13 Theorem 8.1 for a set of exponents, without (8.8)**: (8.3), (8.4), (8.9) and
`d_{v₀} = 0` at a common finite place `v₀` suffice. The hypothesis `λ_1(Q) ≤ Q^{-δ}` is replaced
by a nonzero point of height `≤ Q^{-δ}`. -/
theorem exists_intervals_of_fin_eq_zero_family (𝒟 : Set (FormExponent K (Fin m))) (hm : 2 ≤ m)
    {R : ℕ} (hR : #L'.forms ≤ R) (hmR : m ≤ R) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsa : ∀ d ∈ 𝒟, ∀ v, ∑ i, d.arch v i = 0) (hsf : ∀ d ∈ 𝒟, ∀ v, ∑ i, d.fin v i = 0)
    (hsup : ∀ d ∈ 𝒟, (∑ v, ⨆ i, d.arch v i) + ∑ᶠ v, ⨆ i, d.fin v i ≤ 1)
    {v₀ : FinitePlace K} (hv₀ : ∀ d ∈ 𝒟, d.fin v₀ = 0)
    (hU : ∀ d ∈ 𝒟, ∀ U : Submodule Ω (Fin m → Ω), U ≠ ⊤ → L'.subspaceWeight d U ≤ 0)
    {γ : InfinitePlace K ⊕ FinitePlace K → ℝ} (hγc : ∀ d ∈ 𝒟, ∀ v i, d.vec v i ≤ γ v)
    (hγ0 : ∀ v, 0 ≤ γ v) (hγs : (Function.support fun v : FinitePlace K ↦ γ (.inr v)).Finite)
    (hγ : (∑ v, γ (.inl v)) + ∑ᶠ v, γ (.inr v) ≤ 1) (hγ₀ : γ (.inr v₀) = 0)
    (S₁ : Finset (InfinitePlace K ⊕ FinitePlace K)) (hS₁ : ∀ d ∈ 𝒟, ∀ v ∉ S₁, d.vec v = 0)
    (hS₁R : #S₁ ≤ R ^ m) :
    ∃ a : Fin (gapIntervals m R δ) → ℝ, (∀ i, 1 < a i) ∧ ∀ d ∈ 𝒟, ∀ (Q : ℝ) (hQ : 1 < Q),
      Real.exp (gapThreshold m R δ (Real.log L'.absFormHeight)) ≤ Q →
      ∀ y : Fin m → Ω, y ≠ 0 → L'.absMulHeight (d.weight (zero_lt_one.trans hQ)) y ≤ Q ^ (-δ) →
      ∃ i, a i ≤ Q ∧ Q ≤ a i ^ (2 * gapRatio m R δ) := by
  set P := (L'.fin v₀)⁻¹
  have hP := L'.det_inv_fin_ne_zero v₀
  have hu : IsUnit (L'.fin v₀).det := isUnit_iff_ne_zero.2 (L'.fin_det_ne_zero v₀)
  set L₀ := L'.comp P hP
  obtain ⟨a, ha1, ha⟩ := L₀.exists_intervals_family 𝒟
    (fun d hd ↦ L'.isNormalSemistable_comp d (hsa d hd) (hsf d hd) (hsup d hd) (hv₀ d hd)
      (hU d hd)) (v₀ := v₀) (Matrix.mul_nonsing_inv _ hu) hv₀ hγc hγ0 hγs hγ hγ₀ S₁ hS₁ hm
    ((L'.card_forms_comp_le P hP).trans hR) hmR hS₁R hδ hδ1
  refine ⟨a, ha1, fun d hd Q hQ hthr y hy hyQ ↦ ha d hd Q hQ (le_trans ?_ hthr) ?_⟩
  · exact Real.exp_le_exp.2 (gapThreshold_mono (by omega) hδ (Real.log_le_log
      (zero_lt_one.trans_le L₀.one_le_absFormHeight) (L'.absFormHeight_comp_le P hP)))
  · set z := (L'.fin v₀).map (algebraMap K Ω) *ᵥ y
    have hPz : P.map (algebraMap K Ω) *ᵥ z = y := by
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hu,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
    have hz : z ≠ 0 := fun h ↦ hy (by rw [← hPz, h, Matrix.mulVec_zero])
    refine L₀.successiveInf_one_le_of_absMulHeight_le _ hz
      (Real.rpow_nonneg (zero_lt_one.trans hQ).le _) ?_
    rwa [absMulHeight_comp, hPz]

end Transfer

/-! ### The reduction for a set of exponents -/

section Reduction

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]
  (L : FormSystem K (Fin n))

/-- **EF13 (18.23) for a set of exponents with one quotient system**: let every `c ∈ 𝒞` have
`Σ_i c_iv = 0` at every place and (2.9), `c_iv ≤ γ_v` with `Σ_v γ_v ≤ 1`, and vanish outside `S₁`,
`#S₁ ≤ Rⁿ`, and let `T` be the destabilizing subspace and `L''` the quotient system for every
`c ∈ 𝒞`. Then the `Q` above the threshold with a point `x ∉ T`,
`H_{L,c,Q}(x) ≤ Δ_L^{1/n} Q^{-δ}` for some `c ∈ 𝒞`, lie in the same intervals as for one exponent
(`exists_intervals_of_splitting`). -/
theorem exists_intervals_of_splitting_family (S : Splitting K n k m)
    (𝒞 : Set (FormExponent K (Fin n))) (hc0 : ∀ c ∈ 𝒞, ∀ v, ∑ i, c.vec v i = 0)
    (hsup : ∀ c ∈ 𝒞, (∑ v, ⨆ i, c.arch v i) + ∑ᶠ v, ⨆ i, c.fin v i ≤ 1)
    {γ : InfinitePlace K ⊕ FinitePlace K → ℝ} (hγc : ∀ c ∈ 𝒞, ∀ v i, c.vec v i ≤ γ v)
    (hγ0 : ∀ v, 0 ≤ γ v) (hγ : (∑ v, γ (.inl v)) + ∑ᶠ v, γ (.inr v) ≤ 1)
    (S₁ : Finset (InfinitePlace K ⊕ FinitePlace K)) (hS₁ : ∀ c ∈ 𝒞, ∀ v ∉ S₁, c.vec v = 0)
    (hγS : ∀ v ∉ S₁, γ v = 0) {R : ℕ} (hR : #L.forms ≤ R) (hS₁R : #S₁ ≤ R ^ n)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {T : Submodule Ω (Fin n → Ω)}
    (hT : ∀ c ∈ 𝒞, Submodule.IsDestabilizing (L.subspaceWeight c) ⊤ T)
    (hST : (Submodule.span K (Set.range S.incl.col)).extendPi Ω = T) (hm : 0 < m)
    (L'' : FormSystem K (Fin m)) (hsys : ∀ c ∈ 𝒞, L.quotSystem S c = L'') :
    ∃ a : Fin (gapIntervals m (R ^ n) (δ / (2 * n))) → ℝ, (∀ i, 1 < a i) ∧ ∀ c ∈ 𝒞,
      ∀ (Q : ℝ) (hQ : 1 ≤ Q), Real.exp (quotThreshold n R δ (Real.log L.absFormHeight)) ≤ Q →
      ∀ x : Fin n → Ω, x ∉ T → L.absMulHeight (c.weight (zero_lt_one.trans_le hQ)) x ≤
        L.absDet ^ ((n : ℝ)⁻¹) * Q ^ (-δ) →
      ∃ i, a i ≤ Q ∧ Q ≤ a i ^ (2 * gapRatio m (R ^ n) (δ / (2 * n))) := by
  classical
  have hkm := S.card_eq
  have hnR := L.le_card_forms.trans hR
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hℓ : 0 ≤ Real.log L.absFormHeight := Real.log_nonneg L.one_le_absFormHeight
  have hterms := terms_le_quotThreshold (R := R) hm (by omega : m ≤ n) hδ hℓ
  have hlog : ∀ Q, Real.exp (quotThreshold n R δ (Real.log L.absFormHeight)) ≤ Q →
      quotThreshold n R δ (Real.log L.absFormHeight) ≤ Real.log Q := fun Q hQ ↦
    (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hQ)).2 hQ
  have hproj : ∀ x ∉ T, S.projLin Ω x ≠ 0 := fun x hx h ↦
    hx (by rw [← ker_projLin_eq S hST]; exact h)
  have hcsum : ∀ c ∈ 𝒞, c.sum = 0 := fun c hc ↦ by
    have ha : ∀ v, ∑ i, c.arch v i = 0 := fun v ↦ hc0 c hc (.inl v)
    have hf : ∀ v, ∑ i, c.fin v i = 0 := fun v ↦ hc0 c hc (.inr v)
    simp [FormExponent.sum, ha, hf]
  -- the height on the quotient (EF13 Prop. 18.5)
  have key : ∀ c ∈ 𝒞, ∀ (Q : ℝ) (hQ : 1 ≤ Q),
      Real.exp (quotThreshold n R δ (Real.log L.absFormHeight)) ≤ Q →
      ∀ x : Fin n → Ω, L.absMulHeight (c.weight (zero_lt_one.trans_le hQ)) x ≤
        L.absDet ^ ((n : ℝ)⁻¹) * Q ^ (-δ) →
      (L.quotSystem S c).absMulHeight ((L.quotNormExp S c).weight
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le hQ) ((n : ℝ) / m))) (S.projLin Ω x) ≤
      (Q ^ ((n : ℝ) / m)) ^ (-(δ / (2 * n))) := fun c hc Q hQ hthr x hx ↦
    L.absMulHeight_quotNormExp_le_rpow c S (hcsum c hc) (hT c hc) hST hm hR hδ hQ
      (hterms.2.1.trans (hlog Q hthr)) hx
  rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm2
  · refine ⟨fun _ ↦ 2, fun _ ↦ one_lt_two, fun c hc Q hQ hthr x hx hxQ ↦ ?_⟩
    exact (L.false_of_card_eq_one c S (hT c hc) hST hR hδ hQ
      (hterms.2.2.trans_le (hlog Q hthr)) (hproj x hx) (key c hc Q hQ hthr x hxQ)).elim
  rcases 𝒞.eq_empty_or_nonempty with rfl | ⟨c₁, hc₁⟩
  · exact ⟨fun _ ↦ 2, fun _ ↦ one_lt_two, fun c hc ↦ hc.elim⟩
  -- `m ≥ 2`: Theorem 8.1 for `L''` and the normalized exponents `d` of all `c ∈ 𝒞`
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : FinitePlace K, (.inr v₀ : InfinitePlace K ⊕ FinitePlace K) ∉ S₁ :=
    (Set.Finite.preimage Sum.inr_injective.injOn S₁.finite_toSet).infinite_compl.nonempty
  have hγs : (Function.support fun v : FinitePlace K ↦ γ (.inr v)).Finite :=
    (Set.Finite.preimage Sum.inr_injective.injOn S₁.finite_toSet).subset fun v hv ↦
      not_not.1 fun h ↦ hv (hγS _ h)
  have hR'' : #L''.forms ≤ R ^ n := by
    rw [← hsys c₁ hc₁]
    exact (L.card_forms_quotSystem_le S c₁).trans ((Nat.pow_le_pow_left hR _).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have hmR'' : m ≤ R ^ n := (by omega : m ≤ R).trans (Nat.le_self_pow (by omega) R)
  have hδ' : 0 < δ / (2 * n) := by positivity
  have hδ'1 : δ / (2 * n) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
  have hS₁R' : #S₁ ≤ (R ^ n) ^ m := hS₁R.trans (Nat.le_self_pow (by omega) _)
  obtain ⟨a, ha1, ha⟩ := L''.exists_intervals_of_fin_eq_zero_family
    ((fun c ↦ L.quotNormExp S c) '' 𝒞) hm2 hR'' hmR'' hδ' hδ'1
    (by rintro _ ⟨c, -, rfl⟩; exact L.sum_quotNormExp_arch c S hm)
    (by rintro _ ⟨c, -, rfl⟩; exact L.sum_quotNormExp_fin c S hm)
    (by
      rintro _ ⟨c, hc, rfl⟩
      have := L.sum_iSup_quotNormExp_le S c hm
      rw [hcsum c hc, zero_div, sub_zero] at this
      exact this.trans (hsup c hc))
    (v₀ := v₀) (by rintro _ ⟨c, hc, rfl⟩; exact L.quotNormExp_fin_eq_zero c S (hS₁ c hc _ hv₀))
    (by
      rintro _ ⟨c, hc, rfl⟩ U hU
      rw [← hsys c hc]
      exact L.subspaceWeight_quotNormExp_nonpos S c hm (by rw [ker_projLin_eq S hST]; exact hT c hc)
        hU)
    (γ := γ)
    (by
      rintro _ ⟨c, hc, rfl⟩ v t
      exact (quotNormExp_vec_le S L c hm (hc0 c hc v) t).trans (ciSup_le (hγc c hc v)))
    hγ0 hγs hγ (hγS _ hv₀) S₁
    (by rintro _ ⟨c, hc, rfl⟩ v hv; exact quotNormExp_vec_eq_zero S L c (hS₁ c hc v hv)) hS₁R'
  have hmn : (0 : ℝ) < (m : ℝ) / n := by
    have : (0 : ℝ) < m := Nat.cast_pos.2 hm
    positivity
  refine ⟨fun i ↦ a i ^ ((m : ℝ) / n), fun i ↦ Real.one_lt_rpow (ha1 i) hmn,
    fun c hc Q hQ hthr x hx hxQ ↦ ?_⟩
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hlQ := hlog Q hthr
  have hQ1 : 1 < Q := by
    rw [← Real.exp_zero]
    have hl2 : 0 ≤ Real.log 2 + Real.log L.absFormHeight := by
      have := Real.log_nonneg one_le_two; linarith
    exact (Real.exp_lt_exp.2 (lt_of_le_of_lt (by positivity) hterms.2.2)).trans_le hthr
  set Q' := Q ^ ((n : ℝ) / m)
  have hQ' : 1 < Q' := Real.one_lt_rpow hQ1 (by positivity)
  have hQQ' : Real.log Q ≤ Real.log Q' := by
    rw [Real.log_rpow hQ0]
    refine le_mul_of_one_le_left (Real.log_nonneg hQ) ((one_le_div (Nat.cast_pos.2 hm)).2 ?_)
    exact_mod_cast (show m ≤ n by omega)
  have hQ'Q : Q' ^ ((m : ℝ) / n) = Q := by
    rw [← Real.rpow_mul hQ0.le, div_mul_div_cancel₀ (Nat.cast_pos.2 hm).ne', div_self hn.ne',
      Real.rpow_one]
  have hH'' := L.log_absFormHeight_quotSystem_le c S (hT c hc) hST hm hR
  rw [hsys c hc] at hH''
  have hkey := key c hc Q hQ hthr x hxQ
  rw [hsys c hc] at hkey
  obtain ⟨i, h1, h2⟩ := ha _ ⟨c, hc, rfl⟩ Q' hQ' (by
      rw [← Real.exp_log (zero_lt_one.trans hQ')]
      refine Real.exp_le_exp.2 (le_trans ?_ (hterms.1.trans (hlQ.trans hQQ')))
      exact gapThreshold_mono (by omega) hδ' hH'')
    (S.projLin Ω x) (hproj x hx) hkey
  refine ⟨i, ?_, ?_⟩
  · rw [← hQ'Q]
    exact Real.rpow_le_rpow (zero_lt_one.trans (ha1 i)).le h1 hmn.le
  · rw [← hQ'Q, ← Real.rpow_mul (zero_lt_one.trans (ha1 i)).le, mul_comm,
      Real.rpow_mul (zero_lt_one.trans (ha1 i)).le]
    exact Real.rpow_le_rpow (zero_lt_one.trans hQ').le h2 hmn.le

/-- **EF13 Theorem 2.3 for a set of exponents with one destabilizing subspace `T`**: grouping `𝒞`
by the rows selected at the places of `S₁`, the `Q ≥ C₀` with a point `x ∉ T`,
`H_{L,c,Q}(x) ≤ Δ_L^{1/n} Q^{-δ}` for some `c ∈ 𝒞`, lie in at most
`(nⁿ)^{#S₁} intervalCount n R δ` intervals `[b, b^{ω₀})`. -/
theorem exists_intervals_cover_of_isDestabilizing_family (hn : 2 ≤ n)
    (𝒞 : Set (FormExponent K (Fin n))) (hc0 : ∀ c ∈ 𝒞, ∀ v, ∑ i, c.vec v i = 0)
    (hsup : ∀ c ∈ 𝒞, (∑ v, ⨆ i, c.arch v i) + ∑ᶠ v, ⨆ i, c.fin v i ≤ 1)
    {γ : InfinitePlace K ⊕ FinitePlace K → ℝ} (hγc : ∀ c ∈ 𝒞, ∀ v i, c.vec v i ≤ γ v)
    (hγ0 : ∀ v, 0 ≤ γ v) (hγ : (∑ v, γ (.inl v)) + ∑ᶠ v, γ (.inr v) ≤ 1)
    (S₁ : Finset (InfinitePlace K ⊕ FinitePlace K)) (hS₁ : ∀ c ∈ 𝒞, ∀ v ∉ S₁, c.vec v = 0)
    (hγS : ∀ v ∉ S₁, γ v = 0) {R : ℕ} (hR : #L.forms ≤ R) (hS₁R : #S₁ ≤ R ^ n)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {T : Submodule Ω (Fin n → Ω)}
    (hT : ∀ c ∈ 𝒞, Submodule.IsDestabilizing (L.subspaceWeight c) ⊤ T) :
    ∃ s : Finset ℝ, #s ≤ (n ^ n) ^ #S₁ * intervalCount n R δ ∧
      (∀ b ∈ s, max (L.absFormHeight ^ ((R : ℝ)⁻¹)) ((n : ℝ) ^ δ⁻¹) ≤ b) ∧
      ∀ c ∈ 𝒞, ∀ (Q : ℝ) (hQ : 1 ≤ Q), max (L.absFormHeight ^ ((R : ℝ)⁻¹)) ((n : ℝ) ^ δ⁻¹) ≤ Q →
      ∀ x : Fin n → Ω, x ∉ T → L.absMulHeight (c.weight (zero_lt_one.trans_le hQ)) x ≤
        L.absDet ^ ((n : ℝ)⁻¹) * Q ^ (-δ) →
      ∃ b ∈ s, b ≤ Q ∧ Q < b ^ cutRatio R δ := by
  classical
  rcases 𝒞.eq_empty_or_nonempty with rfl | ⟨c₁, hc₁⟩
  · exact ⟨∅, by simp, by simp, fun c hc ↦ hc.elim⟩
  obtain ⟨S, hS⟩ := Splitting.exists_range_inclLin
    (L.isDefinedOver_of_isDestabilizing c₁ (hT c₁ hc₁) Submodule.isDefinedOver_top)
  have hST := (range_inclLin_eq_extendPi S).symm.trans hS
  have hm : 0 < n - finrank Ω T := by
    have := Submodule.finrank_lt (hT c₁ hc₁).lt.ne
    rw [Module.finrank_fin_fun] at this
    omega
  set key : FormExponent K (Fin n) → S₁ → (Fin (finrank Ω T) ↪ Fin n) :=
    fun c v ↦ S.sel (L.mat v.1) (c.vec v.1) with hkey
  have hσ : ∀ σ : S₁ → (Fin (finrank Ω T) ↪ Fin n), ∃ s : Finset ℝ,
      #s ≤ intervalCount n R δ ∧
      (∀ b ∈ s, max (L.absFormHeight ^ ((R : ℝ)⁻¹)) ((n : ℝ) ^ δ⁻¹) ≤ b) ∧
      ∀ c ∈ 𝒞, key c = σ → ∀ (Q : ℝ) (hQ : 1 ≤ Q),
        max (L.absFormHeight ^ ((R : ℝ)⁻¹)) ((n : ℝ) ^ δ⁻¹) ≤ Q →
        ∀ x : Fin n → Ω, x ∉ T → L.absMulHeight (c.weight (zero_lt_one.trans_le hQ)) x ≤
          L.absDet ^ ((n : ℝ)⁻¹) * Q ^ (-δ) →
        ∃ b ∈ s, b ≤ Q ∧ Q < b ^ cutRatio R δ := by
    intro σ
    set 𝒞σ : Set (FormExponent K (Fin n)) := {c | c ∈ 𝒞 ∧ key c = σ} with h𝒞σ
    rcases 𝒞σ.eq_empty_or_nonempty with h | ⟨c₀, hc₀, hc₀σ⟩
    · refine ⟨∅, by simp, by simp, fun c hc hcσ ↦ ?_⟩
      have : c ∈ 𝒞σ := ⟨hc, hcσ⟩
      rw [h] at this
      exact this.elim
    have hsys : ∀ c ∈ 𝒞σ, L.quotSystem S c = L.quotSystem S c₀ := by
      rintro c ⟨hc, hcσ⟩
      refine quotSystem_congr S L fun v ↦ ?_
      by_cases hv : v ∈ S₁
      · exact (congrFun hcσ ⟨v, hv⟩).trans (congrFun hc₀σ ⟨v, hv⟩).symm
      · rw [hS₁ c hc v hv, hS₁ c₀ hc₀ v hv]
    obtain ⟨a, ha1, ha⟩ := L.exists_intervals_of_splitting_family S 𝒞σ (fun c hc ↦ hc0 c hc.1)
      (fun c hc ↦ hsup c hc.1) (fun c hc ↦ hγc c hc.1) hγ0 hγ S₁ (fun c hc ↦ hS₁ c hc.1) hγS hR
      hS₁R hδ hδ1 (fun c hc ↦ hT c hc.1) hST hm _ hsys
    obtain ⟨s, hs, hsge, hsQ⟩ := L.exists_cover_of_intervals hn hR hδ hδ1 hm (by omega)
      (fun Q hQ ↦ ∃ c ∈ 𝒞σ, ∃ x : Fin n → Ω, x ∉ T ∧
        L.absMulHeight (c.weight (zero_lt_one.trans_le hQ)) x ≤ L.absDet ^ ((n : ℝ)⁻¹) * Q ^ (-δ))
      a ha1 fun Q hQ hΘ ⟨c, hc, x, hx, hxQ⟩ ↦ ha c hc Q hQ hΘ x hx hxQ
    exact ⟨s, hs, hsge, fun c hc hcσ Q hQ hC₀Q x hx hxQ ↦
      hsQ Q hQ hC₀Q ⟨c, ⟨hc, hcσ⟩, x, hx, hxQ⟩⟩
  choose s hs hsge hsQ using hσ
  have hTn : finrank Ω T ≤ n := (Submodule.finrank_le T).trans_eq (Module.finrank_fin_fun Ω)
  refine ⟨univ.biUnion s, ?_, ?_, fun c hc Q hQ hC₀Q x hx hxQ ↦ ?_⟩
  · calc #(univ.biUnion s) ≤ ∑ σ, #(s σ) := card_biUnion_le
      _ ≤ ∑ _σ : S₁ → (Fin (finrank Ω T) ↪ Fin n), intervalCount n R δ :=
          sum_le_sum fun σ _ ↦ hs σ
      _ = Fintype.card (S₁ → (Fin (finrank Ω T) ↪ Fin n)) * intervalCount n R δ := by
          rw [sum_const, card_univ, smul_eq_mul]
      _ ≤ (n ^ n) ^ #S₁ * intervalCount n R δ := by
          refine Nat.mul_le_mul_right _ ?_
          rw [Fintype.card_fun, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
            Fintype.card_coe]
          exact Nat.pow_le_pow_left ((Nat.descFactorial_le_pow _ _).trans
            (Nat.pow_le_pow_right (by omega) hTn)) _
  · intro b hb
    obtain ⟨σ, -, hb⟩ := mem_biUnion.1 hb
    exact hsge σ b hb
  · obtain ⟨b, hb, h⟩ := hsQ (key c) c hc rfl Q hQ hC₀Q x hx hxQ
    exact ⟨b, mem_biUnion.2 ⟨key c, mem_univ _, hb⟩, h⟩

/-- **EF13 Theorem 2.3 for a set of exponents.** Let `n ≥ 2`, `L` with at most `R` distinct forms,
and `𝒞` a set of exponents `c` with `Σ_i c_iv = 0` at every place and (2.9), with a common bound
`c_iv ≤ γ_v`, `Σ_v γ_v ≤ 1`, all vanishing outside a set `S₁` of at most `Rⁿ` places. Then there
are at most `J = (n + 1) (2^{2ⁿ})^{#S₁}` proper subspaces `T` and at most
`J (nⁿ)^{#S₁} intervalCount n R δ` reals `b ≥ C₀ = max(H_L^{1/R}, n^{1/δ})` such that for every
`c ∈ 𝒞` the destabilizing subspace `T(L, c)` is one of the `T`, and every `Q ≥ C₀` with a point
`x ∉ T(L, c)`, `H_{L,c,Q}(x) ≤ Δ_L^{1/n} Q^{-δ}`, lies in one of the intervals `[b, b^{ω₀})`,
`ω₀ = δ⁻¹ log 3R`. Neither count depends on `𝒞`. -/
theorem exists_intervals_cover_family (hn : 2 ≤ n) (𝒞 : Set (FormExponent K (Fin n)))
    (hc0 : ∀ c ∈ 𝒞, ∀ v, ∑ i, c.vec v i = 0)
    (hsup : ∀ c ∈ 𝒞, (∑ v, ⨆ i, c.arch v i) + ∑ᶠ v, ⨆ i, c.fin v i ≤ 1)
    {γ : InfinitePlace K ⊕ FinitePlace K → ℝ} (hγc : ∀ c ∈ 𝒞, ∀ v i, c.vec v i ≤ γ v)
    (hγ0 : ∀ v, 0 ≤ γ v) (hγ : (∑ v, γ (.inl v)) + ∑ᶠ v, γ (.inr v) ≤ 1)
    (S₁ : Finset (InfinitePlace K ⊕ FinitePlace K)) (hS₁ : ∀ c ∈ 𝒞, ∀ v ∉ S₁, c.vec v = 0)
    (hγS : ∀ v ∉ S₁, γ v = 0) {R : ℕ} (hR : #L.forms ≤ R) (hS₁R : #S₁ ≤ R ^ n)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ 𝒯 : Finset (Submodule Ω (Fin n → Ω)), #𝒯 ≤ (n + 1) * (2 ^ 2 ^ n) ^ #S₁ ∧
      (∀ T ∈ 𝒯, T ≠ ⊤) ∧ ∃ s : Finset ℝ,
        #s ≤ (n + 1) * (2 ^ 2 ^ n) ^ #S₁ * ((n ^ n) ^ #S₁ * intervalCount n R δ) ∧
        (∀ b ∈ s, max (L.absFormHeight ^ ((R : ℝ)⁻¹)) ((n : ℝ) ^ δ⁻¹) ≤ b) ∧
        ∀ c ∈ 𝒞, ∃ T ∈ 𝒯, Submodule.IsDestabilizing (L.subspaceWeight c) ⊤ T ∧
          ∀ (Q : ℝ) (hQ : 1 ≤ Q), max (L.absFormHeight ^ ((R : ℝ)⁻¹)) ((n : ℝ) ^ δ⁻¹) ≤ Q →
          ∀ x : Fin n → Ω, x ∉ T → L.absMulHeight (c.weight (zero_lt_one.trans_le hQ)) x ≤
            L.absDet ^ ((n : ℝ)⁻¹) * Q ^ (-δ) →
          ∃ b ∈ s, b ≤ Q ∧ Q < b ^ cutRatio R δ := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨𝒯, h𝒯, h𝒯mem⟩ := exists_finset_isDestabilizing (L := L) (Ω := Ω) (S₁ := S₁) 𝒞 hS₁
  have hT : ∀ T : Submodule Ω (Fin n → Ω), ∃ s : Finset ℝ,
      #s ≤ (n ^ n) ^ #S₁ * intervalCount n R δ ∧
      (∀ b ∈ s, max (L.absFormHeight ^ ((R : ℝ)⁻¹)) ((n : ℝ) ^ δ⁻¹) ≤ b) ∧
      ∀ c ∈ 𝒞, Submodule.IsDestabilizing (L.subspaceWeight c) ⊤ T → ∀ (Q : ℝ) (hQ : 1 ≤ Q),
        max (L.absFormHeight ^ ((R : ℝ)⁻¹)) ((n : ℝ) ^ δ⁻¹) ≤ Q →
        ∀ x : Fin n → Ω, x ∉ T → L.absMulHeight (c.weight (zero_lt_one.trans_le hQ)) x ≤
          L.absDet ^ ((n : ℝ)⁻¹) * Q ^ (-δ) →
        ∃ b ∈ s, b ≤ Q ∧ Q < b ^ cutRatio R δ := by
    intro T
    obtain ⟨s, hs, hsge, hsQ⟩ := L.exists_intervals_cover_of_isDestabilizing_family hn
      {c | c ∈ 𝒞 ∧ Submodule.IsDestabilizing (L.subspaceWeight c) ⊤ T}
      (fun c hc ↦ hc0 c hc.1) (fun c hc ↦ hsup c hc.1) (fun c hc ↦ hγc c hc.1) hγ0 hγ S₁
      (fun c hc ↦ hS₁ c hc.1) hγS hR hS₁R hδ hδ1 (fun c hc ↦ hc.2)
    exact ⟨s, hs, hsge, fun c hc hcT ↦ hsQ c ⟨hc, hcT⟩⟩
  choose s hs hsge hsQ using hT
  refine ⟨𝒯.filter (· ≠ ⊤), (card_filter_le _ _).trans h𝒯, fun T hT ↦ (mem_filter.1 hT).2,
    𝒯.biUnion s, ?_, ?_, fun c hc ↦ ?_⟩
  · calc #(𝒯.biUnion s) ≤ ∑ T ∈ 𝒯, #(s T) := card_biUnion_le
      _ ≤ ∑ _T ∈ 𝒯, (n ^ n) ^ #S₁ * intervalCount n R δ := sum_le_sum fun T _ ↦ hs T
      _ = #𝒯 * ((n ^ n) ^ #S₁ * intervalCount n R δ) := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ h𝒯
  · intro b hb
    obtain ⟨T, -, hb⟩ := mem_biUnion.1 hb
    exact hsge T b hb
  · obtain ⟨T, hTd, -⟩ := L.exists_isDestabilizing_top (Ω := Ω) c
    refine ⟨T, mem_filter.2 ⟨h𝒯mem c hc T hTd, hTd.lt.ne⟩, hTd, fun Q hQ hC₀Q x hx hxQ ↦ ?_⟩
    obtain ⟨b, hb, h⟩ := hsQ T c hc hTd Q hQ hC₀Q x hx hxQ
    exact ⟨b, mem_biUnion.2 ⟨T, h𝒯mem c hc T hTd, hb⟩, h⟩

end Reduction

end NumberField.FormSystem

end
end IntervalSource118
