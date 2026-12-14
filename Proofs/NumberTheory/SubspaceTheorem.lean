import Proofs.NumberTheory.SubspaceWedges
import Proofs.NumberTheory.SubspaceSpecialization

/-!
Standalone adaptation for Lean 4.36.0 of selected proofs from
rwst/Subspace-Theorems at e345643c2531c6902c38d316c3490f5b55b182cc.
Original authors and licenses are indicated at each source boundary.
Changes include regrouping imports and delimiting module scopes.
-/

-- Upstream file DiophantineApproximation/SubspaceAuxiliary.lean
section Upstream121
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/








/-!
# The multihomogeneous auxiliary polynomial

Step I of the proof of the Subspace Theorem builds one polynomial in `m` blocks of `n + 1`
variables that vanishes, to high order in every block, along every one of the finitely many
systems of linear forms in play. This file is that construction: Bombieri–Gubler's (7.5.14) and
Lemma 7.5.15.

The space of candidates is the multihomogeneous polynomials of a fixed multidegree `d : κ → ℕ`,
whose monomials are `MvPolynomial.multiMons d` (`DiophantineApproximation.MultiHomogeneous`). For
one invertible matrix `A` the polynomial read in the coordinates `A · X h` is
`MvPolynomial.blockSubst A⁻¹ P`, and the expansion coefficients of the Hasse derivatives that
Lemma 7.5.15 is about are the coefficients of `blockSubst A⁻¹ (hasseDeriv I P)`.

Three things have to be supplied. *That enough coefficients may be killed*: the monomials whose
exponent of one variable is far below its mean `∑ h, d h / (n + 1)` are exponentially few
(`DiophantineApproximation.MonomialDeviation`), so the conditions are at most half as many as the
unknowns and Siegel's lemma applies. *That the height stays linear in `∑ h, d h`*: the height of
the condition matrix and of a substituted Hasse derivative are controlled here from the local
factors, the only inputs being the number of monomials, the number of variables in a block, and
one reference tuple collecting the entries of all the matrices. *That killing those coefficients
kills the others*: the vanishing propagates from order `0` to order `I` by the chain rule, which
is `MvPolynomial.coeff_blockSubst_hasseDeriv_eq_zero`.

## Main results

* `Height.mulHeight_le_pow_mul_mul_pow` and `Height.mulHeight_le_pow_mul_pow`: **transport from
  local factors to the height** — a tuple whose local factor is at most `C` times a product of a
  local factor of `z` and a `D`-th power of one of `y` at the archimedean absolute values, and at
  most that product at the nonarchimedean ones, has height at most
  `C ^ totalWeight K * H z * H y ^ D`.
* `MvPolynomial.iSup_coeff_blockSubst_le` and
  `MvPolynomial.iSup_coeff_blockSubst_le_of_isNonarchimedean`: **the local factor of a substituted
  polynomial**, with `#support · (#ι · ‖A‖_v) ^ D` at an archimedean absolute value and
  `‖A‖_v ^ D` at a nonarchimedean one (Gauss's lemma).
* `MvPolynomial.mulHeight_blockSubst_hasseDeriv_le` and its logarithmic form
  `MvPolynomial.logHeight_blockSubst_hasseDeriv_le`: **the height of a substituted Hasse
  derivative**.
* `MvPolynomial.mulHeight_matrix_blockSubst_monomial_le`: **the height of the condition matrix**,
  which does not depend on the number of rows or columns.
* `MvPolynomial.mulHeight_eq_mulHeight_coeff_multiMons` and
  `MvPolynomial.absMulHeight_coeff_multiMons`: the dictionary between the vector Siegel's lemma
  produces and the polynomial the milestone is about.
* `MvPolynomial.exists_ne_zero_isMultiHomogeneous_coeff_blockSubst_eq_zero`: **Siegel's lemma in
  the multihomogeneous setting** — at most half as many linear conditions as monomials give a
  nonzero multihomogeneous solution of logarithmic height `O (∑ h, d h)`;
  `…_of_exponent`: at most `q / (q + 1)` as many conditions, at `q` times the degree part of the
  height.
* `MvPolynomial.exists_ne_zero_isMultiHomogeneous_forall_coeff_blockSubst_hasseDeriv_eq_zero`:
  **the milestone**, Lemma 7.5.15.
* `exists_ne_zero_isMultiHomogeneous_hasseDeriv_eq_zero_of_layerRate`:
  the same under the weaker condition `log ((q + 1) / q · |F|) < |κ| · layerRate n η`, the
  variance form of the Chernoff bound (four times the book's rate at `n = 1` for small `η`) with
  Siegel's lemma at the exponent `q` (the book's `q = 1` gives `log (2 |F|)`).

## Implementation notes

⚠ **The chain rule is the whole content of the vanishing statement.** The expansion coefficient
`a(L v; J; I)` is *not* `binom (J + I) I · a(L v; J + I; 0)`: Bombieri–Gubler differentiate in the
original coordinates and expand in the transformed ones, so a coefficient of `∂_I P` is a
combination, over all orders with the same block degrees, of coefficients of `P` read in the
transformed coordinates. `MvPolynomial.coeff_blockSubst_hasseDeriv_eq_zero` proves exactly what is
needed by induction on the order and never names that combination. It needs characteristic zero,
because `hasseDeriv_comp` produces a positive integer factor that has to be inverted.

⚠ **The conditions imposed are at order `0` only, and they are indexed by the monomial.** For each
form, that is each row `i` of some `A v` up to equality, and each monomial `N` of multidegree `d`
with `∑ h, N (h, i) / d h ≤ m/(n+1) − m η`, the condition is `(blockSubst (A v)⁻¹ P).coeff N = 0`.
That
this implies the vanishing at every order `I` with `∑ h, (∑ i, I (h, i)) / d h ≤ m η` and every
`J` with `∑ h, J (h, i) / d h ≤ m/(n+1) − 2 m η` is exactly where the factor `2` in the book's
`2 m η` is spent: `N = J + I'` moves the threshold by at most `m η`.

⚠ **The conditions are counted by forms, not by places** (Evertse–Schlickewei's construction from
the distinct forms). Whether all monomials of `P` read in the coordinates `A v` have large
exponent along the row `i` depends on that row alone: another system with the same form in row
`i'` differs by a substitution whose row `i'` is a unit vector
(`MvPolynomial.blockSubst_coeff_mem_of_row`). So one family of conditions per distinct form `F`
suffices, and the count is `2 #F` where Bombieri–Gubler have `2 (n + 1) |S|`.

⚠ **The upper half of the book's interval is free.** A Hasse derivative of a multihomogeneous
polynomial is multihomogeneous (`MvPolynomial.IsMultiHomogeneous.hasseDeriv`), so a nonzero
coefficient has `∑ i, ∑ h, J (h, i) / d h = m − ∑ h, (∑ i, I (h, i)) / d h`. If one exponent
exceeds `m/(n+1) + 2 n m η`, the remaining `n` of them average below `m/(n+1) − 2 m η`, and the
lower half applies to one of those. This is why `n ≥ 1` is needed a second time.

⚠ **The hypothesis on `m` is strict here.** Bombieri–Gubler ask
`m ≥ 4 log (2 (n+1) |S|) / ((n+1)(n+2) η²)` (here `4 log (2 #F) / ((n+1)(n+2) η²)`), which
leaves no room for the error term `(η (n+1)(n+2)/2)² / (2(n+1)) · ∑ h, 1/d h` of the Chernoff
bound; that term is positive for every `d` and tends to `0` only as `d → ∞`. The strict
inequality creates a positive slack, and `D₀` is chosen to make the error term smaller than it.
Replacing `2 #F` by `4 #F` and keeping `≥` would do the same.

⚠ **`C₂` and `C₃` are allowed to depend on `m`, `S` and `η`.** The book claims they depend only on
`K` and the forms. That is true — the `m`-dependence sits in `log #multiMons d`, which is
`O (log d)` and could be absorbed into `D₀` — but Layer 5.6 fixes `m` before it uses `C₂`, so
nothing downstream needs the stronger form, and the crude bound
`log #multiMons d ≤ #ι · ∑ h, d h` keeps the proof linear.

⚠ **Mathlib's finiteness of the nonarchimedean local factors is private.** `Height.mulHeight` is
built from a `finprod` over the nonarchimedean absolute values, and the fact that the local factors
of a nonzero tuple differ from `1` at only finitely many of them is proved in Mathlib as a
`private lemma`. It is reproved here as `Height.hasFiniteMulSupport_iSup`; `fun_prop` cannot be
used for it across the module boundary, because it would have to name the private lemma.

⚠ **Only the `≤` direction of the height transport is available.** Mathlib's
`Finsupp.mulHeight_le_of_forall_iSup_le` needs *equality* of the local factors at the
nonarchimedean absolute values. The archimedean product and the nonarchimedean `finprod` are
therefore compared separately here (`finprod_le_finprod₀`, `finprod_pow`, `finprod_mul_distrib`).

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
(7.5.14), Lemma 7.5.15 and (7.20)–(7.25).

[Ste26] R. Stephan, *Line counts and a census for the exceptions to `‖(3/2)^n‖ ≥ (3/4)^n`, with an
application to Waring's problem*, preprint (2026), doi:10.13140/RG.2.2.15019.20008,
§7.3, items (e)–(g) and (12): the form count, Siegel's lemma at the exponent `q` (`ν` there) and the
variance form of the Chernoff bound.

This is Layer 5.2 of the `DiophantineApproximation` roadmap.
-/

section

open Finset Height AdmissibleAbsValues Real

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι ρ : Type*} [Finite ι] [Finite ρ]

/-- The local factors of a nonzero tuple differ from `1` at only finitely many nonarchimedean
absolute values. Mathlib proves this, but privately. -/
theorem hasFiniteMulSupport_iSup {x : ι → K} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := K) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  have hsub : Function.mulSupport (fun v : nonarchAbsVal (K := K) ↦ ⨆ i, v.val (x i))
      ⊆ ⋃ i ∈ {i : ι | x i ≠ 0},
        (fun v : nonarchAbsVal (K := K) ↦ v.val (x i)) ⁻¹' {y | y ≠ 1} := by
    intro v hv
    by_contra hc
    refine hv ?_
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_exists] at hc
    have hall : ∀ i, v.val (x i) ≤ 1 := by
      intro i
      rcases eq_or_ne (x i) 0 with h | h
      · rw [h, map_zero]; exact zero_le_one
      · exact le_of_eq (not_not.mp (fun hne ↦ hc i h hne))
    have h1 : v.val (x i₀) = 1 := not_not.mp (fun hne ↦ hc i₀ hi₀ hne)
    refine le_antisymm (Real.iSup_le hall zero_le_one) ?_
    rw [← h1]
    exact Finite.le_ciSup_of_le i₀ le_rfl
  exact Set.Finite.subset
    (Set.Finite.biUnion (Set.toFinite _) fun i hi ↦ AdmissibleAbsValues.hasFiniteMulSupport hi)
    hsub

/-- **Transport from local factors to the height.** A tuple whose local factor is at most `C`
times the local factor of `z` and the `D`-th power of that of `y` at every archimedean absolute
value, and at most that product at every nonarchimedean one, has height at most
`C ^ totalWeight K * H(z) * H(y) ^ D`. -/
theorem mulHeight_le_pow_mul_mul_pow {τ : Type*} [Finite τ] {x : ι → K} {z : τ → K} {y : ρ → K}
    {C : ℝ} {D : ℕ} (hC : 1 ≤ C) (hz : z ≠ 0) (hy : y ≠ 0)
    (harch : ∀ v ∈ archAbsVal (K := K),
      (⨆ i, v (x i)) ≤ C * ((⨆ t, v (z t)) * (⨆ r, v (y r)) ^ D))
    (hnon : ∀ v ∈ nonarchAbsVal (K := K),
      (⨆ i, v (x i)) ≤ (⨆ t, v (z t)) * (⨆ r, v (y r)) ^ D) :
    mulHeight x ≤ C ^ totalWeight K * (mulHeight z * mulHeight y ^ D) := by
  have hCtw : (1 : ℝ) ≤ C ^ totalWeight K := one_le_pow₀ hC
  have hyD : (1 : ℝ) ≤ mulHeight y ^ D := one_le_pow₀ (one_le_mulHeight y)
  have hz1 : (1 : ℝ) ≤ mulHeight z := one_le_mulHeight z
  rcases eq_or_ne x 0 with rfl | hx
  · rw [mulHeight_zero]
    calc (1 : ℝ) = 1 * (1 * 1) := by ring
      _ ≤ C ^ totalWeight K * (mulHeight z * mulHeight y ^ D) := by gcongr
  rw [mulHeight_eq hx, mulHeight_eq hy, mulHeight_eq hz, mul_pow]
  set az : Multiset ℝ := archAbsVal.map fun v : AbsoluteValue K ℝ ↦ ⨆ t, v (z t) with hazdef
  set ay : Multiset ℝ := archAbsVal.map fun v : AbsoluteValue K ℝ ↦ ⨆ r, v (y r) with haydef
  have hnnz : (0 : ℝ) ≤ az.prod := by
    refine Multiset.prod_nonneg fun a ha ↦ ?_
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp ha
    exact Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hnny : (0 : ℝ) ≤ ay.prod := by
    refine Multiset.prod_nonneg fun a ha ↦ ?_
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp ha
    exact Real.iSup_nonneg fun _ ↦ v.nonneg _
  have harch' : (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod
      ≤ C ^ totalWeight K * (az.prod * ay.prod ^ D) := by
    calc (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod
        ≤ (archAbsVal.map fun v : AbsoluteValue K ℝ ↦
            C * ((⨆ t, v (z t)) * (⨆ r, v (y r)) ^ D)).prod :=
          Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ ↦ Real.iSup_nonneg fun _ ↦ v.nonneg _) harch
      _ = (archAbsVal.map fun _ : AbsoluteValue K ℝ ↦ C).prod
            * (archAbsVal.map fun v : AbsoluteValue K ℝ ↦
                (⨆ t, v (z t)) * (⨆ r, v (y r)) ^ D).prod := Multiset.prod_map_mul
      _ = C ^ totalWeight K * (az.prod * (archAbsVal.map fun v : AbsoluteValue K ℝ ↦
                (⨆ r, v (y r)) ^ D).prod) := by
          rw [Multiset.map_const', Multiset.prod_replicate, Multiset.prod_map_mul, hazdef]
          rfl
      _ = C ^ totalWeight K * (az.prod * ay.prod ^ D) := by
          rw [haydef, ← Multiset.prod_map_pow]
  have hnon' : ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (x i)
      ≤ (∏ᶠ v : nonarchAbsVal (K := K), ⨆ t, v.val (z t))
        * (∏ᶠ v : nonarchAbsVal (K := K), ⨆ r, v.val (y r)) ^ D := by
    have hfy : Function.HasFiniteMulSupport
        (fun v : nonarchAbsVal (K := K) ↦ ⨆ r, v.val (y r)) := hasFiniteMulSupport_iSup hy
    have hfz : Function.HasFiniteMulSupport
        (fun v : nonarchAbsVal (K := K) ↦ ⨆ t, v.val (z t)) := hasFiniteMulSupport_iSup hz
    have hfx : Function.HasFiniteMulSupport
        (fun v : nonarchAbsVal (K := K) ↦ ⨆ i, v.val (x i)) := hasFiniteMulSupport_iSup hx
    have hfyD : Function.HasFiniteMulSupport
        (fun v : nonarchAbsVal (K := K) ↦ (⨆ r, v.val (y r)) ^ D) :=
      Set.Finite.subset hfy fun v hv ↦ by
        simp only [Function.mem_mulSupport] at hv ⊢
        exact fun hc ↦ hv (by rw [hc, one_pow])
    have hfzy : Function.HasFiniteMulSupport
        (fun v : nonarchAbsVal (K := K) ↦ (⨆ t, v.val (z t)) * (⨆ r, v.val (y r)) ^ D) :=
      Set.Finite.subset (Set.Finite.union hfz hfyD) (Function.mulSupport_mul _ _)
    rw [finprod_pow hfy D, ← finprod_mul_distrib hfz hfyD]
    exact finprod_le_finprod₀ hfx (fun v ↦ Real.iSup_nonneg fun _ ↦ v.val.nonneg _)
      hfzy fun v ↦ hnon v.val v.prop
  have hnn1 : (0 : ℝ) ≤ ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (x i) :=
    finprod_nonneg fun v ↦ Real.iSup_nonneg fun _ ↦ v.val.nonneg _
  have hnnfz : (0 : ℝ) ≤ ∏ᶠ v : nonarchAbsVal (K := K), ⨆ t, v.val (z t) :=
    finprod_nonneg fun v ↦ Real.iSup_nonneg fun _ ↦ v.val.nonneg _
  have hnnfy : (0 : ℝ) ≤ ∏ᶠ v : nonarchAbsVal (K := K), ⨆ r, v.val (y r) :=
    finprod_nonneg fun v ↦ Real.iSup_nonneg fun _ ↦ v.val.nonneg _
  calc (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod
        * ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (x i)
      ≤ (C ^ totalWeight K * (az.prod * ay.prod ^ D))
          * ((∏ᶠ v : nonarchAbsVal (K := K), ⨆ t, v.val (z t))
            * (∏ᶠ v : nonarchAbsVal (K := K), ⨆ r, v.val (y r)) ^ D) := by
        refine mul_le_mul harch' hnon' hnn1 ?_
        have : (0 : ℝ) ≤ C ^ totalWeight K := by positivity
        positivity
    _ = C ^ totalWeight K * ((az.prod * ∏ᶠ v : nonarchAbsVal (K := K), ⨆ t, v.val (z t))
          * (ay.prod ^ D * (∏ᶠ v : nonarchAbsVal (K := K), ⨆ r, v.val (y r)) ^ D)) := by ring

/-- **Transport from local factors to the height, with a power.** -/
theorem mulHeight_le_pow_mul_pow {x : ι → K} {y : ρ → K} {C : ℝ} {D : ℕ}
    (hC : 1 ≤ C) (hy : y ≠ 0)
    (harch : ∀ v ∈ archAbsVal (K := K), (⨆ i, v (x i)) ≤ C * (⨆ r, v (y r)) ^ D)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), (⨆ i, v (x i)) ≤ (⨆ r, v (y r)) ^ D) :
    mulHeight x ≤ C ^ totalWeight K * mulHeight y ^ D := by
  have hone : ∀ v : AbsoluteValue K ℝ, (⨆ _ : Unit, v ((1 : Unit → K) ())) = 1 := by
    intro v
    rw [ciSup_unique]
    simp
  have hz : (1 : Unit → K) ≠ 0 := by
    intro hc
    exact one_ne_zero (congrFun hc ())
  have := mulHeight_le_pow_mul_mul_pow (x := x) (z := (1 : Unit → K)) (y := y) hC hz hy
    (fun v hv ↦ by rw [hone v, one_mul]; exact harch v hv)
    (fun v hv ↦ by rw [hone v, one_mul]; exact hnon v hv)
  rwa [mulHeight_one, one_mul] at this

end Height

namespace MvPolynomial

variable {K : Type*} [Field K] {κ ι : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- A substituted variable has at most `#ι` monomials. -/
theorem card_support_blockSubst_X_le (A : Matrix ι ι K) (h : κ) (j : ι) :
    #(blockSubst A (X ((h, j) : κ × ι))).support ≤ Fintype.card ι := by
  classical
  have hsub : (blockSubst A (X ((h, j) : κ × ι))).support
      ⊆ Finset.univ.image fun l : ι ↦ Finsupp.single ((h, l) : κ × ι) 1 := by
    rw [blockSubst_X]
    refine (MvPolynomial.support_sum).trans (Finset.biUnion_subset.mpr fun l _ ↦ ?_)
    rw [C_mul_X_eq_monomial]
    refine (MvPolynomial.support_monomial_subset).trans ?_
    simp only [Finset.singleton_subset_iff, Finset.mem_image]
    exact ⟨l, Finset.mem_univ l, rfl⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (le_of_eq Finset.card_univ))

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem coeff_blockSubst_X_apply (A : Matrix ι ι K) (h : κ) (j : ι) (m : κ × ι →₀ ℕ) :
    (blockSubst A (X ((h, j) : κ × ι))).coeff m
      = ∑ l, A j l * ((X ((h, l) : κ × ι) : MvPolynomial (κ × ι) K)).coeff m := by
  rw [blockSubst_X, MvPolynomial.coeff_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [coeff_C_mul]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- **The local factor of a substituted variable** is at most the largest local factor of the
matrix, or `1`. -/
theorem iSup_coeff_blockSubst_X_le (v : AbsoluteValue K ℝ) (A : Matrix ι ι K) (h : κ) (j : ι) :
    (⨆ m : κ × ι →₀ ℕ, v ((blockSubst A (X ((h, j) : κ × ι))).coeff m))
      ≤ (⨆ p : ι × ι, v (A p.1 p.2)) ⊔ 1 := by
  classical
  have hbd : ∀ p : ι × ι, v (A p.1 p.2) ≤ (⨆ p : ι × ι, v (A p.1 p.2)) ⊔ 1 := fun p ↦
    le_sup_of_le_left
      (le_ciSup (f := fun q : ι × ι ↦ v (A q.1 q.2)) (Finite.bddAbove_range _) p)
  refine Real.iSup_le (fun m ↦ ?_) (le_sup_of_le_right zero_le_one)
  rw [coeff_blockSubst_X_apply]
  by_cases hm : ∃ l : ι, m = Finsupp.single ((h, l) : κ × ι) 1
  · obtain ⟨l₀, rfl⟩ := hm
    rw [Finset.sum_eq_single l₀]
    · simp only [coeff_X, ↓reduceIte, mul_one]
      exact hbd (j, l₀)
    · intro l _ hl
      have hne : Finsupp.single ((h, l) : κ × ι) 1 ≠ Finsupp.single ((h, l₀) : κ × ι) 1 := by
        intro hc
        exact hl (Prod.ext_iff.mp
          (Finsupp.single_left_injective (b := (1 : ℕ)) one_ne_zero hc)).2
      rw [coeff_X, ite_eq_right hne, mul_zero]
    · intro hl; exact absurd (Finset.mem_univ l₀) hl
  · rw [Finset.sum_eq_zero, map_zero]
    · exact le_sup_of_le_right zero_le_one
    · intro l _
      have hne : Finsupp.single ((h, l) : κ × ι) 1 ≠ m := fun hc ↦ hm ⟨l, hc.symm⟩
      rw [coeff_X, ite_eq_right hne, mul_zero]

omit [DecidableEq ι] [DecidableEq κ] in
/-- **The local factor of a monomial in the substituted variables**, with a multiplicativity
constant `c` supplied by the caller: `#ι` at an archimedean absolute value, `1` at a
nonarchimedean one. -/
theorem iSup_coeff_blockSubst_monomial_le_of (v : AbsoluteValue K ℝ) (A : Matrix ι ι K)
    {c : ℝ} (hc : 1 ≤ c)
    (hmul : ∀ (p : MvPolynomial (κ × ι) K) (t : κ × ι),
      (⨆ m : κ × ι →₀ ℕ, v ((p * blockSubst A (X t)).coeff m))
        ≤ c * ((⨆ m : κ × ι →₀ ℕ, v (p.coeff m))
            * ⨆ m : κ × ι →₀ ℕ, v ((blockSubst A (X t)).coeff m))) :
    ∀ (N : ℕ) (ν : κ × ι →₀ ℕ), ∑ t, ν t = N →
      (⨆ J : κ × ι →₀ ℕ, v ((blockSubst A (monomial ν (1 : K))).coeff J))
        ≤ (c * ((⨆ p : ι × ι, v (A p.1 p.2)) ⊔ 1)) ^ N := by
  have hB : (1 : ℝ) ≤ (⨆ p : ι × ι, v (A p.1 p.2)) ⊔ 1 := le_sup_right
  intro N
  induction N with
  | zero =>
      intro ν hν
      have hν0 : ν = 0 := by
        ext t
        have := Finset.sum_eq_zero_iff.mp hν t (Finset.mem_univ t)
        simpa using this
      subst hν0
      rw [show (monomial (0 : κ × ι →₀ ℕ) (1 : K)) = 1 by simp, map_one, iSup_coeff_one, pow_zero]
  | succ N ih =>
      intro ν hν
      have hν0 : ν ≠ 0 := by
        rintro rfl
        simp at hν
      obtain ⟨t, ht⟩ := Finsupp.support_nonempty_iff.mpr hν0
      obtain ⟨h₀, j₀⟩ := t
      set ν' : κ × ι →₀ ℕ := ν - Finsupp.single ((h₀, j₀) : κ × ι) 1 with hν'def
      have hνs : 1 ≤ ν (h₀, j₀) := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ht)
      have hνeq : ν' + Finsupp.single ((h₀, j₀) : κ × ι) 1 = ν := by
        ext u
        rcases eq_or_ne u ((h₀, j₀) : κ × ι) with rfl | hu
        · simp only [hν'def, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · simp [hν'def, Ne.symm hu]
      have hsingle : ∑ u : κ × ι, (Finsupp.single ((h₀, j₀) : κ × ι) 1) u = 1 := by
        rw [Finset.sum_eq_single ((h₀, j₀) : κ × ι)]
        · simp
        · intro u _ hu
          simp [Ne.symm hu]
        · intro hu; exact absurd (Finset.mem_univ ((h₀, j₀) : κ × ι)) hu
      have hν'sum : ∑ u, ν' u = N := by
        have := congrArg (fun f : κ × ι →₀ ℕ ↦ ∑ u, f u) hνeq
        simp only [Finsupp.add_apply, Finset.sum_add_distrib, hsingle] at this
        omega
      have hfac : blockSubst A (monomial ν (1 : K))
          = blockSubst A (monomial ν' (1 : K)) * blockSubst A (X ((h₀, j₀) : κ × ι)) := by
        rw [← map_mul, ← hνeq, monomial_add_single, pow_one]
      have hX := iSup_coeff_blockSubst_X_le v A h₀ j₀
      have hnnX : (0 : ℝ) ≤ ⨆ m : κ × ι →₀ ℕ, v ((blockSubst A (X ((h₀, j₀) : κ × ι))).coeff m) :=
        Real.iSup_nonneg fun _ ↦ v.nonneg _
      calc (⨆ J : κ × ι →₀ ℕ, v ((blockSubst A (monomial ν (1 : K))).coeff J))
          ≤ c * ((⨆ m : κ × ι →₀ ℕ, v ((blockSubst A (monomial ν' (1 : K))).coeff m))
              * ⨆ m : κ × ι →₀ ℕ, v ((blockSubst A (X ((h₀, j₀) : κ × ι))).coeff m)) := by
            rw [hfac]; exact hmul _ _
        _ ≤ c * ((c * ((⨆ p : ι × ι, v (A p.1 p.2)) ⊔ 1)) ^ N
              * ((⨆ p : ι × ι, v (A p.1 p.2)) ⊔ 1)) := by
            gcongr
            exact ih ν' hν'sum
        _ = (c * ((⨆ p : ι × ι, v (A p.1 p.2)) ⊔ 1)) ^ (N + 1) := by ring

/-! ### The local factor of a substituted polynomial -/

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem blockSubst_eq_sum (M : Matrix ι ι K) (R : MvPolynomial (κ × ι) K) :
    blockSubst M R
      = ∑ ν ∈ R.support, C (R.coeff ν) * blockSubst M (monomial ν (1 : K)) := by
  conv_lhs => rw [R.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have h1 : blockSubst M (monomial ν (R.coeff ν))
      = blockSubst M (C (R.coeff ν) * monomial ν (1 : K)) := by
    rw [C_mul_monomial, mul_one]
  rw [h1, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem iSup_coeff_C_mul_le (v : AbsoluteValue K ℝ) (a : K) (Q : MvPolynomial (κ × ι) K) :
    (⨆ m : κ × ι →₀ ℕ, v ((C a * Q).coeff m)) ≤ v a * ⨆ m : κ × ι →₀ ℕ, v (Q.coeff m) := by
  refine Real.iSup_le (fun m ↦ ?_)
    (mul_nonneg (v.nonneg a) (Real.iSup_nonneg fun _ ↦ v.nonneg _))
  rw [coeff_C_mul, map_mul]
  exact mul_le_mul_of_nonneg_left
    (le_ciSup (Finsupp.bddAbove_range_apply Q.coeff v) m) (v.nonneg a)

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Multiplying by a substituted variable multiplies the local factor by at most `#ι`. -/
theorem iSup_coeff_mul_blockSubst_X_le (v : AbsoluteValue K ℝ) (A : Matrix ι ι K)
    (p : MvPolynomial (κ × ι) K) (t : κ × ι) :
    (⨆ m : κ × ι →₀ ℕ, v ((p * blockSubst A (X t)).coeff m))
      ≤ (Fintype.card ι : ℝ) * ((⨆ m : κ × ι →₀ ℕ, v (p.coeff m))
          * ⨆ m : κ × ι →₀ ℕ, v ((blockSubst A (X t)).coeff m)) := by
  obtain ⟨h, j⟩ := t
  refine (iSup_coeff_mul_le_card_support v p _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _)
    (Real.iSup_nonneg fun _ ↦ v.nonneg _))
  exact_mod_cast (min_le_right _ _).trans (card_support_blockSubst_X_le A h j)

omit [DecidableEq ι] [DecidableEq κ] in
/-- **The local factor of a substituted monomial of degree `D`**, archimedean form. -/
theorem iSup_coeff_blockSubst_monomial_le [Nonempty ι] (v : AbsoluteValue K ℝ)
    (A : Matrix ι ι K) {ν : κ × ι →₀ ℕ} {D : ℕ} (hν : ∑ t, ν t = D) :
    (⨆ J : κ × ι →₀ ℕ, v ((blockSubst A (monomial ν (1 : K))).coeff J))
      ≤ ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (A p.1 p.2)) ⊔ 1)) ^ D := by
  have hcard : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  exact iSup_coeff_blockSubst_monomial_le_of v A hcard
    (iSup_coeff_mul_blockSubst_X_le (κ := κ) v A) D ν hν

omit [DecidableEq ι] [DecidableEq κ] in
/-- **The local factor of a substituted monomial of degree `D`**, nonarchimedean form: the
number of variables drops out. -/
theorem iSup_coeff_blockSubst_monomial_le_of_isNonarchimedean {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (A : Matrix ι ι K) {ν : κ × ι →₀ ℕ} {D : ℕ} (hν : ∑ t, ν t = D) :
    (⨆ J : κ × ι →₀ ℕ, v ((blockSubst A (monomial ν (1 : K))).coeff J))
      ≤ ((⨆ p : ι × ι, v (A p.1 p.2)) ⊔ 1) ^ D := by
  have h := iSup_coeff_blockSubst_monomial_le_of v A le_rfl
    (fun p t ↦ by rw [one_mul, MvPolynomial.iSup_coeff_mul hv]) D ν hν
  rwa [one_mul] at h

omit [DecidableEq ι] [DecidableEq κ] in
/-- **The local factor of a substituted polynomial**, archimedean form: the number of monomials,
the number of variables in a block raised to the degree, and the largest entry of the matrix. -/
theorem iSup_coeff_blockSubst_le [Nonempty ι] (v : AbsoluteValue K ℝ) (M : Matrix ι ι K)
    {R : MvPolynomial (κ × ι) K} {D : ℕ} (hR : ∀ ν ∈ R.support, ∑ t, ν t ≤ D) :
    (⨆ m : κ × ι →₀ ℕ, v ((blockSubst M R).coeff m))
      ≤ (#R.support : ℝ) * ((⨆ m : κ × ι →₀ ℕ, v (R.coeff m))
        * ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1)) ^ D) := by
  have hcard : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hB1 : (1 : ℝ) ≤ (⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1 := le_sup_right
  have hB : (1 : ℝ) ≤ (Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1) := by
    nlinarith
  have hmul := iSup_coeff_mul_blockSubst_X_le (κ := κ) v M
  have hmono : ∀ ν ∈ R.support,
      (⨆ m : κ × ι →₀ ℕ, v ((C (R.coeff ν) * blockSubst M (monomial ν (1 : K))).coeff m))
        ≤ (⨆ m : κ × ι →₀ ℕ, v (R.coeff m))
          * ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1)) ^ D := by
    intro ν hν
    refine (iSup_coeff_C_mul_le v _ _).trans ?_
    refine mul_le_mul (le_ciSup (Finsupp.bddAbove_range_apply R.coeff v) ν) ?_
      (Real.iSup_nonneg fun _ ↦ v.nonneg _) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
    exact (iSup_coeff_blockSubst_monomial_le_of v M hcard hmul (∑ t, ν t) ν rfl).trans
      (pow_le_pow_right₀ hB (hR ν hν))
  rw [blockSubst_eq_sum]
  exact iSup_coeff_sum_le R.support _
    (mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (pow_nonneg (by linarith) D)) hmono

omit [DecidableEq ι] [DecidableEq κ] in
/-- **The local factor of a substituted polynomial**, nonarchimedean form: neither the number of
monomials nor the number of variables appears. -/
theorem iSup_coeff_blockSubst_le_of_isNonarchimedean {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (M : Matrix ι ι K)
    {R : MvPolynomial (κ × ι) K} {D : ℕ} (hR : ∀ ν ∈ R.support, ∑ t, ν t ≤ D) :
    (⨆ m : κ × ι →₀ ℕ, v ((blockSubst M R).coeff m))
      ≤ (⨆ m : κ × ι →₀ ℕ, v (R.coeff m)) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1) ^ D := by
  have hB1 : (1 : ℝ) ≤ (⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1 := le_sup_right
  have hmul : ∀ (p : MvPolynomial (κ × ι) K) (t : κ × ι),
      (⨆ m : κ × ι →₀ ℕ, v ((p * blockSubst M (X t)).coeff m))
        ≤ 1 * ((⨆ m : κ × ι →₀ ℕ, v (p.coeff m))
            * ⨆ m : κ × ι →₀ ℕ, v ((blockSubst M (X t)).coeff m)) := by
    intro p t
    rw [one_mul, MvPolynomial.iSup_coeff_mul hv]
  have hmono : ∀ ν ∈ R.support,
      (⨆ m : κ × ι →₀ ℕ, v ((C (R.coeff ν) * blockSubst M (monomial ν (1 : K))).coeff m))
        ≤ (⨆ m : κ × ι →₀ ℕ, v (R.coeff m)) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1) ^ D := by
    intro ν hν
    refine (iSup_coeff_C_mul_le v _ _).trans ?_
    refine mul_le_mul (le_ciSup (Finsupp.bddAbove_range_apply R.coeff v) ν) ?_
      (Real.iSup_nonneg fun _ ↦ v.nonneg _) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
    have hmon := iSup_coeff_blockSubst_monomial_le_of v M le_rfl hmul (∑ t, ν t) ν rfl
    rw [one_mul] at hmon
    exact hmon.trans (pow_le_pow_right₀ hB1 (hR ν hν))
  rw [blockSubst_eq_sum]
  exact iSup_coeff_sum_le_of_isNonarchimedean hv R.support _
    (mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (pow_nonneg (by linarith) D)) hmono

/-! ### From local factors to the height of a polynomial -/

section Heights

variable [AdmissibleAbsValues K] {ρ : Type*} [Finite ρ]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- **The height of a polynomial from a comparison of local factors.** -/
theorem mulHeight_le_pow_mul_mul_pow {σ : Type*} {P Q : MvPolynomial σ K} {y : ρ → K}
    {C : ℝ} {D : ℕ} (hC : 1 ≤ C) (hQ : Q ≠ 0) (hy : y ≠ 0)
    (harch : ∀ w ∈ archAbsVal (K := K), (⨆ m : σ →₀ ℕ, w (P.coeff m))
      ≤ C * ((⨆ m : σ →₀ ℕ, w (Q.coeff m)) * (⨆ r, w (y r)) ^ D))
    (hnon : ∀ w ∈ nonarchAbsVal (K := K), (⨆ m : σ →₀ ℕ, w (P.coeff m))
      ≤ (⨆ m : σ →₀ ℕ, w (Q.coeff m)) * (⨆ r, w (y r)) ^ D) :
    P.mulHeight ≤ C ^ Height.totalWeight K * (Q.mulHeight * Height.mulHeight y ^ D) := by
  have hPeq : P.mulHeight
      = Height.mulHeight fun i : P.support ↦ P.coeff (i : σ →₀ ℕ) :=
    Finsupp.mulHeight_eq_mulHeight_subtype P.coeff (le_of_eq rfl)
  have hQeq : Q.mulHeight
      = Height.mulHeight fun i : Q.support ↦ Q.coeff (i : σ →₀ ℕ) :=
    Finsupp.mulHeight_eq_mulHeight_subtype Q.coeff (le_of_eq rfl)
  have hQ0 : (fun i : Q.support ↦ Q.coeff (i : σ →₀ ℕ)) ≠ 0 := by
    obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.mpr
      (show Q.coeff ≠ 0 from fun hc ↦ hQ (MvPolynomial.ext _ _ fun m ↦ by
        rw [show Q.coeff m = (Q.coeff : (σ →₀ ℕ) →₀ K) m from rfl, hc]; simp))
    exact Function.ne_iff.mpr ⟨⟨m, hm⟩, Finsupp.mem_support_iff.mp hm⟩
  have hPs : ∀ w : AbsoluteValue K ℝ, (⨆ m : σ →₀ ℕ, w (P.coeff m))
      = ⨆ i : P.support, w (P.coeff (i : σ →₀ ℕ)) :=
    fun w ↦ Finsupp.iSup_apply_eq_iSup_support P.coeff w
  have hQs : ∀ w : AbsoluteValue K ℝ, (⨆ m : σ →₀ ℕ, w (Q.coeff m))
      = ⨆ i : Q.support, w (Q.coeff (i : σ →₀ ℕ)) :=
    fun w ↦ Finsupp.iSup_apply_eq_iSup_support Q.coeff w
  rw [hPeq, hQeq]
  refine Height.mulHeight_le_pow_mul_mul_pow hC hQ0 hy (fun w hw ↦ ?_) fun w hw ↦ ?_
  · rw [← hPs w, ← hQs w]
    exact harch w hw
  · rw [← hPs w, ← hQs w]
    exact hnon w hw

omit [DecidableEq ι] [DecidableEq κ] in
/-- **The height of a substituted polynomial.** The tuple `y` is a reference tuple dominating
the entries of `M` and `1` at every absolute value; in the application it collects the entries
of a whole family of matrices, so that a single height carries the family. -/
theorem mulHeight_blockSubst_le [Nonempty ι] (M : Matrix ι ι K) {y : ρ → K} (hy : y ≠ 0)
    (hMy : ∀ w : AbsoluteValue K ℝ, (⨆ p : ι × ι, w (M p.1 p.2)) ⊔ 1 ≤ ⨆ r, w (y r))
    {R : MvPolynomial (κ × ι) K} {D : ℕ} (hR0 : R ≠ 0)
    (hR : ∀ ν ∈ R.support, ∑ t, ν t ≤ D) :
    (blockSubst M R).mulHeight
      ≤ ((#R.support : ℝ) * (Fintype.card ι : ℝ) ^ D) ^ Height.totalWeight K
        * (R.mulHeight * Height.mulHeight y ^ D) := by
  have hc1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcD : (1 : ℝ) ≤ (Fintype.card ι : ℝ) ^ D := one_le_pow₀ hc1
  have hs1 : (1 : ℝ) ≤ (#R.support : ℝ) := by
    have h : 0 < #R.support := Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr fun hc ↦ hR0 (MvPolynomial.support_eq_empty.mp hc))
    exact_mod_cast h
  refine mulHeight_le_pow_mul_mul_pow (by nlinarith) hR0 hy (fun w _ ↦ ?_) fun w hw ↦ ?_
  · have hB1 : (1 : ℝ) ≤ (⨆ p : ι × ι, w (M p.1 p.2)) ⊔ 1 := le_sup_right
    have hQ0 : (0 : ℝ) ≤ ⨆ m : κ × ι →₀ ℕ, w (R.coeff m) := Real.iSup_nonneg fun _ ↦ w.nonneg _
    have hpow : ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, w (M p.1 p.2)) ⊔ 1)) ^ D
        ≤ (Fintype.card ι : ℝ) ^ D * (⨆ r, w (y r)) ^ D := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (hMy w) D) (by positivity)
    calc (⨆ m : κ × ι →₀ ℕ, w ((blockSubst M R).coeff m))
        ≤ (#R.support : ℝ) * ((⨆ m : κ × ι →₀ ℕ, w (R.coeff m))
            * ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, w (M p.1 p.2)) ⊔ 1)) ^ D) :=
          iSup_coeff_blockSubst_le w M hR
      _ ≤ (#R.support : ℝ) * ((⨆ m : κ × ι →₀ ℕ, w (R.coeff m))
            * ((Fintype.card ι : ℝ) ^ D * (⨆ r, w (y r)) ^ D)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hQ0) (by linarith)
      _ = (#R.support : ℝ) * (Fintype.card ι : ℝ) ^ D
            * ((⨆ m : κ × ι →₀ ℕ, w (R.coeff m)) * (⨆ r, w (y r)) ^ D) := by ring
  · have hB1 : (1 : ℝ) ≤ (⨆ p : ι × ι, w (M p.1 p.2)) ⊔ 1 := le_sup_right
    have hQ0 : (0 : ℝ) ≤ ⨆ m : κ × ι →₀ ℕ, w (R.coeff m) := Real.iSup_nonneg fun _ ↦ w.nonneg _
    refine (iSup_coeff_blockSubst_le_of_isNonarchimedean (isNonarchimedean w hw) M hR).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (hMy w) D) hQ0

omit [DecidableEq ι] [DecidableEq κ] in
/-- **The height of a substituted Hasse derivative**, which is where Layer 5.2's constant `C₃`
comes from: differentiating costs a factor `2 ^ D` at the archimedean absolute values and
nothing at the nonarchimedean ones. -/
theorem mulHeight_blockSubst_hasseDeriv_le [Nonempty ι] (M : Matrix ι ι K) (I : κ × ι →₀ ℕ)
    {y : ρ → K} (hy : y ≠ 0)
    (hMy : ∀ w : AbsoluteValue K ℝ, (⨆ p : ι × ι, w (M p.1 p.2)) ⊔ 1 ≤ ⨆ r, w (y r))
    {P : MvPolynomial (κ × ι) K} {D : ℕ} (hP0 : P ≠ 0)
    (hP : ∀ ν ∈ P.support, ∑ t, ν t ≤ D) :
    (blockSubst M (hasseDeriv I P)).mulHeight
      ≤ ((#P.support : ℝ) * 2 ^ D * (Fintype.card ι : ℝ) ^ D) ^ Height.totalWeight K
        * (P.mulHeight * Height.mulHeight y ^ D) := by
  have hmaps : ∀ ν ∈ (hasseDeriv I P).support, ν + I ∈ P.support := by
    intro ν hν
    rw [MvPolynomial.mem_support_iff] at hν ⊢
    intro hc
    rw [hasseDeriv_coeff, hc, mul_zero] at hν
    exact hν rfl
  have hsupp : #(hasseDeriv I P).support ≤ #P.support :=
    Finset.card_le_card_of_injOn (· + I)
      (fun ν hν ↦ Finset.mem_coe.mpr (hmaps ν (Finset.mem_coe.mp hν)))
      fun a _ b _ h ↦ add_right_cancel h
  have hdeg : ∀ ν ∈ (hasseDeriv I P).support, ∑ t, ν t ≤ D := by
    intro ν hν
    have h := hP _ (hmaps ν hν)
    have hle : ∑ t, ν t ≤ ∑ t, (ν + I) t :=
      Finset.sum_le_sum fun t _ ↦ by simp
    omega
  have htot : P.totalDegree ≤ D := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun m hm ↦ ?_
    rw [show (m.sum fun _ k ↦ k) = ∑ t, m t from Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    exact hP m hm
  have hc1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcD : (1 : ℝ) ≤ (Fintype.card ι : ℝ) ^ D := one_le_pow₀ hc1
  have h2D : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ one_le_two
  have hs1 : (1 : ℝ) ≤ (#P.support : ℝ) := by
    have h : 0 < #P.support := Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr fun hc ↦ hP0 (MvPolynomial.support_eq_empty.mp hc))
    exact_mod_cast h
  have hsuppR : (#(hasseDeriv I P).support : ℝ) ≤ (#P.support : ℝ) := by exact_mod_cast hsupp
  have hA : (1 : ℝ) ≤ (#P.support : ℝ) * 2 ^ D := by nlinarith
  have hC : (1 : ℝ) ≤ (#P.support : ℝ) * 2 ^ D * (Fintype.card ι : ℝ) ^ D := by nlinarith
  refine mulHeight_le_pow_mul_mul_pow hC hP0 hy (fun w _ ↦ ?_) fun w hw ↦ ?_
  · have hB1 : (1 : ℝ) ≤ (⨆ p : ι × ι, w (M p.1 p.2)) ⊔ 1 := le_sup_right
    have hPn : (0 : ℝ) ≤ ⨆ m : κ × ι →₀ ℕ, w (P.coeff m) := Real.iSup_nonneg fun _ ↦ w.nonneg _
    have hQ : (⨆ m : κ × ι →₀ ℕ, w ((hasseDeriv I P).coeff m))
        ≤ (2 : ℝ) ^ D * ⨆ m : κ × ι →₀ ℕ, w (P.coeff m) :=
      (iSup_coeff_hasseDeriv_le w I P).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two htot) hPn)
    have hpow : ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, w (M p.1 p.2)) ⊔ 1)) ^ D
        ≤ (Fintype.card ι : ℝ) ^ D * (⨆ r, w (y r)) ^ D := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (hMy w) D) (by positivity)
    calc (⨆ m : κ × ι →₀ ℕ, w ((blockSubst M (hasseDeriv I P)).coeff m))
        ≤ (#(hasseDeriv I P).support : ℝ)
            * ((⨆ m : κ × ι →₀ ℕ, w ((hasseDeriv I P).coeff m))
              * ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, w (M p.1 p.2)) ⊔ 1)) ^ D) :=
          iSup_coeff_blockSubst_le w M hdeg
      _ ≤ (#P.support : ℝ) * (((2 : ℝ) ^ D * ⨆ m : κ × ι →₀ ℕ, w (P.coeff m))
            * ((Fintype.card ι : ℝ) ^ D * (⨆ r, w (y r)) ^ D)) :=
          mul_le_mul hsuppR (mul_le_mul hQ hpow
              (pow_nonneg (mul_nonneg (by linarith) (by linarith)) D)
              (mul_nonneg (by positivity) hPn))
            (mul_nonneg (Real.iSup_nonneg fun _ ↦ w.nonneg _)
              (pow_nonneg (mul_nonneg (by linarith) (by linarith)) D)) (by linarith)
      _ = (#P.support : ℝ) * 2 ^ D * (Fintype.card ι : ℝ) ^ D
            * ((⨆ m : κ × ι →₀ ℕ, w (P.coeff m)) * (⨆ r, w (y r)) ^ D) := by ring
  · have hB1 : (1 : ℝ) ≤ (⨆ p : ι × ι, w (M p.1 p.2)) ⊔ 1 := le_sup_right
    have hPn : (0 : ℝ) ≤ ⨆ m : κ × ι →₀ ℕ, w (P.coeff m) := Real.iSup_nonneg fun _ ↦ w.nonneg _
    have hnv := isNonarchimedean w hw
    refine (iSup_coeff_blockSubst_le_of_isNonarchimedean hnv M hdeg).trans ?_
    exact mul_le_mul (iSup_coeff_hasseDeriv_le_of_isNonarchimedean hnv I P)
      (pow_le_pow_left₀ (by linarith) (hMy w) D) (pow_nonneg (by linarith) D) hPn

omit [DecidableEq ι] [DecidableEq κ] in
/-- **The logarithmic form of `MvPolynomial.mulHeight_blockSubst_hasseDeriv_le`**, which is the
shape Layer 5.2's constant `C₃` is read off from. -/
theorem logHeight_blockSubst_hasseDeriv_le [Nonempty ι] (M : Matrix ι ι K) (I : κ × ι →₀ ℕ)
    {y : ρ → K} (hy : y ≠ 0)
    (hMy : ∀ w : AbsoluteValue K ℝ, (⨆ p : ι × ι, w (M p.1 p.2)) ⊔ 1 ≤ ⨆ r, w (y r))
    {P : MvPolynomial (κ × ι) K} {D : ℕ} (hP0 : P ≠ 0)
    (hP : ∀ ν ∈ P.support, ∑ t, ν t ≤ D) :
    (blockSubst M (hasseDeriv I P)).logHeight
      ≤ (Height.totalWeight K : ℝ) * (Real.log (#P.support)
          + (D : ℝ) * Real.log 2 + (D : ℝ) * Real.log (Fintype.card ι))
        + P.logHeight + (D : ℝ) * Real.log (Height.mulHeight y) := by
  have hsp0 : (0 : ℝ) < (#P.support : ℝ) := by
    have h : 0 < #P.support := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
      fun hc ↦ hP0 (MvPolynomial.support_eq_empty.mp hc))
    exact_mod_cast h
  have hcι0 : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hHy0 : (0 : ℝ) < Height.mulHeight y :=
    lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight y)
  have hPh0 : (0 : ℝ) < P.mulHeight := MvPolynomial.mulHeight_pos P
  rw [MvPolynomial.logHeight_eq_log_mulHeight, MvPolynomial.logHeight_eq_log_mulHeight]
  refine le_trans (Real.log_le_log (MvPolynomial.mulHeight_pos _)
    (mulHeight_blockSubst_hasseDeriv_le M I hy hMy hP0 hP)) (le_of_eq ?_)
  rw [Real.log_mul (ne_of_gt (pow_pos (mul_pos (mul_pos hsp0 (by positivity))
        (pow_pos hcι0 D)) _)) (ne_of_gt (mul_pos hPh0 (pow_pos hHy0 D))),
    Real.log_pow,
    Real.log_mul (ne_of_gt (mul_pos hsp0 (by positivity))) (ne_of_gt (pow_pos hcι0 D)),
    Real.log_mul (ne_of_gt hsp0) (by positivity),
    Real.log_pow, Real.log_pow,
    Real.log_mul (ne_of_gt hPh0) (ne_of_gt (pow_pos hHy0 D)), Real.log_pow]
  ring

omit [DecidableEq ι] [DecidableEq κ] in
/-- **The height of the condition matrix of Layer 5.2.** Its entries are the coefficients of the
monomials of multidegree `d` after substitution, one row for each condition; the number of rows
and columns does not enter, because a coefficient of a substituted monomial is a sum of products
of at most `D` entries of the matrix. -/
theorem mulHeight_matrix_blockSubst_monomial_le [Nonempty ι] {α β : Type*} [Finite α] [Finite β]
    (Mat : α → Matrix ι ι K) (N : α → (κ × ι →₀ ℕ)) (c : β → (κ × ι →₀ ℕ)) {D : ℕ}
    (hc : ∀ b, ∑ t, c b t = D) {y : ρ → K} (hy : y ≠ 0)
    (hMy : ∀ (a : α) (w : AbsoluteValue K ℝ),
      (⨆ p : ι × ι, w (Mat a p.1 p.2)) ⊔ 1 ≤ ⨆ r, w (y r)) :
    Height.mulHeight (fun q : α × β ↦
        (blockSubst (Mat q.1) (monomial (c q.2) (1 : K))).coeff (N q.1))
      ≤ ((Fintype.card ι : ℝ) ^ D) ^ Height.totalWeight K * Height.mulHeight y ^ D := by
  have hc1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcD : (1 : ℝ) ≤ (Fintype.card ι : ℝ) ^ D := one_le_pow₀ hc1
  have hentry : ∀ (w : AbsoluteValue K ℝ) (q : α × β),
      w ((blockSubst (Mat q.1) (monomial (c q.2) (1 : K))).coeff (N q.1))
        ≤ ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, w (Mat q.1 p.1 p.2)) ⊔ 1)) ^ D := by
    intro w q
    exact (le_ciSup (Finsupp.bddAbove_range_apply
      (blockSubst (Mat q.1) (monomial (c q.2) (1 : K))).coeff w) (N q.1)).trans
        (iSup_coeff_blockSubst_monomial_le w (Mat q.1) (hc q.2))
  refine Height.mulHeight_le_pow_mul_pow hcD hy (fun w _ ↦ ?_) fun w hw ↦ ?_
  · refine Real.iSup_le (fun q ↦ (hentry w q).trans ?_)
      (mul_nonneg (by positivity) (pow_nonneg (Real.iSup_nonneg fun _ ↦ w.nonneg _) D))
    have hB1 : (1 : ℝ) ≤ (⨆ p : ι × ι, w (Mat q.1 p.1 p.2)) ⊔ 1 := le_sup_right
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (hMy q.1 w) D) (by positivity)
  · refine Real.iSup_le (fun q ↦ ?_) (pow_nonneg (Real.iSup_nonneg fun _ ↦ w.nonneg _) D)
    have hB1 : (1 : ℝ) ≤ (⨆ p : ι × ι, w (Mat q.1 p.1 p.2)) ⊔ 1 := le_sup_right
    refine le_trans ((le_ciSup (Finsupp.bddAbove_range_apply
      (blockSubst (Mat q.1) (monomial (c q.2) (1 : K))).coeff w) (N q.1)).trans
        (iSup_coeff_blockSubst_monomial_le_of_isNonarchimedean (isNonarchimedean w hw)
          (Mat q.1) (hc q.2))) ?_
    exact pow_le_pow_left₀ (by linarith) (hMy q.1 w) D

end Heights

/-! ### The coefficient vector on the monomials of a fixed multidegree -/

section Dictionary

variable [AdmissibleAbsValues K] {d : κ → ℕ}

/-- **The height of a multihomogeneous polynomial is the height of its coefficient vector** on
the monomials of multidegree `d`. This is the translation Layer 5.2 makes between the vector
Siegel's lemma produces and the polynomial the milestone is about. -/
theorem mulHeight_eq_mulHeight_coeff_multiMons {P : MvPolynomial (κ × ι) K}
    (hP : IsMultiHomogeneous d P) :
    P.mulHeight
      = Height.mulHeight fun ν : (multiMons (ι := ι) d) ↦ P.coeff (ν : κ × ι →₀ ℕ) :=
  Finsupp.mulHeight_eq_mulHeight_subtype P.coeff fun _ hν ↦
    mem_multiMons.mpr fun h ↦ hP (Finsupp.mem_support_iff.mp hν) h

omit [AdmissibleAbsValues K] in
/-- **A crude bound on the logarithm of the number of monomials of multidegree `d`.** It is
`O (log d)`, but all that Layer 5.2 needs is that it is a constant times `∑ h, d h`. -/
theorem log_card_multiMons_le (d : κ → ℕ) :
    Real.log (#(multiMons (ι := ι) d)) ≤ (Fintype.card ι : ℝ) * ∑ h, (d h : ℝ) := by
  have hprod : Real.log (∏ t : κ × ι, ((d t.1 : ℝ) + 1))
      ≤ (Fintype.card ι : ℝ) * ∑ h, (d h : ℝ) := by
    rw [Real.log_prod (fun t _ ↦ by positivity)]
    have hterm : ∀ t : κ × ι, Real.log ((d t.1 : ℝ) + 1) ≤ (d t.1 : ℝ) := fun t ↦ by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < (d t.1 : ℝ) + 1 by positivity)
      linarith
    refine (Finset.sum_le_sum fun t _ ↦ hterm t).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp [Finset.sum_const, Finset.card_univ]
  have hcast : ((∏ t : κ × ι, (d t.1 + 1) : ℕ) : ℝ) = ∏ t : κ × ι, ((d t.1 : ℝ) + 1) := by
    push_cast
    rfl
  rcases Nat.eq_zero_or_pos (#(multiMons (ι := ι) d)) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    refine le_trans ?_ hprod
    rw [← hcast]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))
  · refine le_trans (Real.log_le_log (by exact_mod_cast hpos) ?_) hprod
    rw [← hcast]
    exact_mod_cast card_multiMons_le d

end Dictionary

section Absolute

variable [NumberField K] {d : κ → ℕ}

/-- The absolute form of `MvPolynomial.mulHeight_eq_mulHeight_coeff_multiMons`. -/
theorem absMulHeight_coeff_multiMons {P : MvPolynomial (κ × ι) K}
    (hP : IsMultiHomogeneous d P) :
    NumberField.absMulHeight (fun ν : (multiMons (ι := ι) d) ↦ P.coeff (ν : κ × ι →₀ ℕ))
      = P.mulHeight ^ ((Module.finrank ℚ K : ℝ))⁻¹ := by
  rw [NumberField.absMulHeight_eq, mulHeight_eq_mulHeight_coeff_multiMons hP]

end Absolute

/-! ### Siegel's lemma for the multihomogeneous auxiliary polynomial -/

section Siegel

variable [NumberField K] {ρ : Type*} [Finite ρ] {d : κ → ℕ}

/-- **Siegel's lemma in the multihomogeneous setting, at the exponent `q`.** Given finitely many
conditions, each of them the vanishing of one coefficient of the polynomial read in one system of
coordinates, and at most the fraction `q / (q + 1)` as many conditions as monomials of
multidegree `d`, there is a nonzero multihomogeneous polynomial of multidegree `d` satisfying all
of them, of logarithmic height `log |D_K| / 2` plus `q` times a constant times `∑ h, d h`. The
exponent `q = 1` is the usual "at most half as many conditions as unknowns" ([Ste26], item (f)).
-/
theorem exists_ne_zero_isMultiHomogeneous_coeff_blockSubst_eq_zero_of_exponent [Nonempty ι]
    {Row : Type*} [Fintype Row] (Mat : Row → Matrix ι ι K) (Nrow : Row → (κ × ι →₀ ℕ))
    {y : ρ → K} (hy : y ≠ 0)
    (hMy : ∀ (r : Row) (w : AbsoluteValue K ℝ),
      (⨆ p : ι × ι, w (Mat r p.1 p.2)) ⊔ 1 ≤ ⨆ s, w (y s))
    {q : ℝ} (hq : 0 < q)
    (hrow : (q + 1) * (Fintype.card Row : ℝ) ≤ q * #(multiMons (ι := ι) d)) :
    ∃ P : MvPolynomial (κ × ι) K, P ≠ 0 ∧ IsMultiHomogeneous d P ∧
      (∀ r : Row, (blockSubst (Mat r) P).coeff (Nrow r) = 0) ∧
      P.logHeight ≤ 2⁻¹ * Real.log |(NumberField.discr K : ℝ)|
        + q * ((Module.finrank ℚ K : ℝ) / 2 * Fintype.card ι
            + Height.totalWeight K * Real.log (Fintype.card ι)
            + Real.log (Height.mulHeight y)) * ∑ h, (d h : ℝ) := by
  classical
  let _ : LinearOrder (multiMons (ι := ι) d) := linearOrderOfSTO WellOrderingRel
  set D : ℕ := ∑ h, d h with hDdef
  set MM : ℕ := Fintype.card (multiMons (ι := ι) d) with hMMdef
  have hMMcard : MM = #(multiMons (ι := ι) d) := Fintype.card_coe _
  have hMMpos : 0 < MM := by
    rw [hMMcard]
    exact Finset.card_pos.mpr (multiMons_nonempty d)
  have hcols : ∀ b : (multiMons (ι := ι) d), ∑ t, (b : κ × ι →₀ ℕ) t = D := by
    intro b
    rw [hDdef, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun h _ ↦ mem_multiMons.mp b.2 h
  obtain ⟨Nr, e⟩ : Σ' Nr : ℕ, Fin Nr ≃ Row := ⟨_, (Fintype.equivFin _).symm⟩
  have hNr : Nr = Fintype.card Row := by simpa using Fintype.card_congr e
  set Acond : Matrix (Fin Nr) (multiMons (ι := ι) d) K :=
    (fun i c ↦ (blockSubst (Mat (e i)) (monomial (c : κ × ι →₀ ℕ) (1 : K))).coeff (Nrow (e i)))
    with hAcond
  have hrankNr : Acond.rank ≤ Nr := by simpa using Acond.rank_le_card_height
  have hrankR : (Acond.rank : ℝ) ≤ (Fintype.card Row : ℝ) := by
    rw [← hNr]; exact_mod_cast hrankNr
  have hMM0 : (0 : ℝ) < (MM : ℝ) := by exact_mod_cast hMMpos
  have hMM2 : (q + 1) * (Acond.rank : ℝ) ≤ q * (MM : ℝ) := by
    rw [hMMcard]; nlinarith
  have hfeas : Acond.rank < Fintype.card (multiMons (ι := ι) d) := by
    have h : (Acond.rank : ℝ) < (MM : ℝ) := by nlinarith
    exact_mod_cast h
  obtain ⟨x, hx0, hxker, -, hxle⟩ :=
    NumberField.exists_ne_zero_mem_ker_absMulHeight_le Acond hfeas
  set P : MvPolynomial (κ × ι) K := ofMulti d x with hPdef
  have hPmulti : IsMultiHomogeneous d P := isMultiHomogeneous_ofMulti x
  refine ⟨P, fun hc ↦ hx0 ((ofMulti_eq_zero_iff x).mp hc), hPmulti, fun r ↦ ?_, ?_⟩
  · have hsum : ∑ c : (multiMons (ι := ι) d), Acond (e.symm r) c * x c = 0 := by
      rw [← Matrix.mulVec_apply_eq_sum, hxker]
      rfl
    rw [hPdef, coeff_blockSubst_ofMulti, ← hsum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hAcond]
    simp only [Equiv.apply_symm_apply]
    ring
  · -- the height bound
    set dK : ℝ := (Module.finrank ℚ K : ℝ) with hdKdef
    have hdK0 : (0 : ℝ) < dK := by
      rw [hdKdef]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
    have hdisc1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
      have h : (1 : ℤ) ≤ |NumberField.discr K| :=
        Int.one_le_abs (NumberField.discr_ne_zero (K := K))
      calc (1 : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
        _ ≤ ((|NumberField.discr K| : ℤ) : ℝ) := by exact_mod_cast h
        _ = |(NumberField.discr K : ℝ)| := by push_cast; rfl
    have hdisc0 : (0 : ℝ) < |(NumberField.discr K : ℝ)| := by linarith
    have hcι1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    have hHy1 : (1 : ℝ) ≤ Height.mulHeight y := Height.one_le_mulHeight y
    have hHA1 : (1 : ℝ) ≤ Acond.mulHeight := Height.one_le_mulHeight _
    -- the height of the condition matrix
    have hAle : Acond.mulHeight
        ≤ ((Fintype.card ι : ℝ) ^ D) ^ Height.totalWeight K * Height.mulHeight y ^ D := by
      have heq : Acond.mulHeight
          = Height.mulHeight (fun q : Fin Nr × (multiMons (ι := ι) d) ↦
              (blockSubst (Mat (e q.1)) (monomial (q.2 : κ × ι →₀ ℕ) (1 : K))).coeff
                (Nrow (e q.1))) := rfl
      rw [heq]
      exact mulHeight_matrix_blockSubst_monomial_le (β := (multiMons (ι := ι) d))
        (fun i ↦ Mat (e i)) (fun i ↦ Nrow (e i))
        (fun c ↦ (c : κ × ι →₀ ℕ)) hcols hy fun i w ↦ hMy (e i) w
    have hlogA : Real.log Acond.mulHeight
        ≤ Height.totalWeight K * ((D : ℝ) * Real.log (Fintype.card ι))
          + (D : ℝ) * Real.log (Height.mulHeight y) := by
      refine (Real.log_le_log (by linarith) hAle).trans ?_
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_pow]
    -- Siegel's bound
    have hxeq : (fun ν : (multiMons (ι := ι) d) ↦ P.coeff (ν : κ × ι →₀ ℕ)) = x :=
      -- The unqualified name here would resolve to polynomial evaluation.
      _root_.funext fun ν => coeff_ofMulti x ν
    have habs : NumberField.absMulHeight x = P.mulHeight ^ (dK)⁻¹ := by
      rw [← hxeq, hdKdef]
      exact absMulHeight_coeff_multiMons hPmulti
    have hB1 : (1 : ℝ) ≤ Real.sqrt (MM : ℝ) * Acond.mulHeight ^ (dK)⁻¹ := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (MM : ℝ) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hMMpos)
      have h2 : (1 : ℝ) ≤ Acond.mulHeight ^ (dK)⁻¹ := by
        have h := Real.rpow_le_rpow_of_exponent_le hHA1
          (show (0 : ℝ) ≤ (dK)⁻¹ by positivity)
        rwa [Real.rpow_zero] at h
      nlinarith
    have hrankMM : (Acond.rank : ℝ) < (MM : ℝ) := by nlinarith
    have hexp : (Acond.rank : ℝ) / ((MM : ℝ) - Acond.rank) ≤ q := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hpow : (Real.sqrt (MM : ℝ) * Acond.mulHeight ^ (dK)⁻¹)
          ^ ((Acond.rank : ℝ) / ((MM : ℝ) - Acond.rank))
        ≤ (Real.sqrt (MM : ℝ) * Acond.mulHeight ^ (dK)⁻¹) ^ q :=
      Real.rpow_le_rpow_of_exponent_le hB1 hexp
    have hfinal : P.mulHeight ^ (dK)⁻¹
        ≤ |(NumberField.discr K : ℝ)| ^ (2 * dK : ℝ)⁻¹
          * (Real.sqrt (MM : ℝ) * Acond.mulHeight ^ (dK)⁻¹) ^ q := by
      rw [← habs]
      refine hxle.trans ?_
      rw [hMMdef]
      exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (abs_nonneg _) _)
    -- take logarithms
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (MvPolynomial.mulHeight_pos P) _) hfinal
    rw [Real.log_rpow (MvPolynomial.mulHeight_pos P),
      Real.log_mul (Real.rpow_pos_of_pos hdisc0 _).ne' (by positivity),
      Real.log_rpow hdisc0, Real.log_rpow (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt (le_of_lt hMM0), Real.log_rpow (by linarith)] at hlog
    have hlogMM : Real.log (MM : ℝ) ≤ (Fintype.card ι : ℝ) * (D : ℝ) := by
      have h : Real.log ((#(multiMons (ι := ι) d) : ℕ) : ℝ)
          ≤ (Fintype.card ι : ℝ) * ∑ h, (d h : ℝ) := log_card_multiMons_le d
      rw [hMMcard, hDdef]
      push_cast
      exact h
    have hDsum : (D : ℝ) = ∑ h, (d h : ℝ) := by rw [hDdef]; push_cast; ring
    rw [MvPolynomial.logHeight_eq_log_mulHeight, ← hDsum]
    have hlogMM0 : (0 : ℝ) ≤ Real.log (MM : ℝ) := Real.log_nonneg (by exact_mod_cast hMMpos)
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hdK0)
    rw [← mul_assoc, mul_inv_cancel₀ hdK0.ne', one_mul] at hmul
    have hexpand : dK * ((2 * dK : ℝ)⁻¹ * Real.log |(NumberField.discr K : ℝ)|
          + q * (Real.log (MM : ℝ) / 2 + (dK)⁻¹ * Real.log Acond.mulHeight))
        = 2⁻¹ * Real.log |(NumberField.discr K : ℝ)|
          + q * (dK / 2 * Real.log (MM : ℝ) + Real.log Acond.mulHeight) := by
      field_simp
    rw [hexpand] at hmul
    have h1 : dK / 2 * Real.log (MM : ℝ) ≤ dK / 2 * ((Fintype.card ι : ℝ) * (D : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogMM (by positivity)
    have h2 : q * (dK / 2 * Real.log (MM : ℝ) + Real.log Acond.mulHeight)
        ≤ q * (dK / 2 * ((Fintype.card ι : ℝ) * (D : ℝ))
          + (Height.totalWeight K * ((D : ℝ) * Real.log (Fintype.card ι))
            + (D : ℝ) * Real.log (Height.mulHeight y))) :=
      mul_le_mul_of_nonneg_left (by linarith) hq.le
    nlinarith [hmul, h2]

/-- **Siegel's lemma in the multihomogeneous setting.** Given finitely many conditions, each of
them the vanishing of one coefficient of the polynomial read in one system of coordinates, and
at most half as many conditions as monomials of multidegree `d`, there is a nonzero
multihomogeneous polynomial of multidegree `d` satisfying all of them, of logarithmic height a
constant times `∑ h, d h`. This is
`exists_ne_zero_isMultiHomogeneous_coeff_blockSubst_eq_zero_of_exponent` at `q = 1`. -/
theorem exists_ne_zero_isMultiHomogeneous_coeff_blockSubst_eq_zero [Nonempty ι]
    {Row : Type*} [Fintype Row] (Mat : Row → Matrix ι ι K) (Nrow : Row → (κ × ι →₀ ℕ))
    {y : ρ → K} (hy : y ≠ 0)
    (hMy : ∀ (r : Row) (w : AbsoluteValue K ℝ),
      (⨆ p : ι × ι, w (Mat r p.1 p.2)) ⊔ 1 ≤ ⨆ s, w (y s))
    (hrow : 2 * (Fintype.card Row : ℝ) ≤ #(multiMons (ι := ι) d)) :
    ∃ P : MvPolynomial (κ × ι) K, P ≠ 0 ∧ IsMultiHomogeneous d P ∧
      (∀ r : Row, (blockSubst (Mat r) P).coeff (Nrow r) = 0) ∧
      P.logHeight ≤ 2⁻¹ * Real.log |(NumberField.discr K : ℝ)|
        + ((Module.finrank ℚ K : ℝ) / 2 * Fintype.card ι
            + Height.totalWeight K * Real.log (Fintype.card ι)
            + Real.log (Height.mulHeight y)) * ∑ h, (d h : ℝ) := by
  obtain ⟨P, hP0, hP, hc, hh⟩ :=
    exists_ne_zero_isMultiHomogeneous_coeff_blockSubst_eq_zero_of_exponent Mat Nrow hy hMy
      one_pos (by linarith)
  exact ⟨P, hP0, hP, hc, by linarith⟩

end Siegel

/-! ### Counting the monomials the auxiliary polynomial must omit -/

section Counting

/-- **The Chernoff bound of `Finset.card_le_of_subset_eta`, read on `multiMons`.** -/
theorem card_le_of_subset_multiMons {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    (i₀ : ι) {d : κ → ℕ} (hd : ∀ h, 1 ≤ d h) {η : ℝ} (hη : 0 ≤ η)
    (E : Finset (κ × ι →₀ ℕ)) (hE : E ⊆ multiMons d)
    (hEθ : ∀ N ∈ E, ∑ h, (N (h, i₀) : ℝ) / (d h : ℝ)
      ≤ Fintype.card κ / ((n : ℝ) + 1) - Fintype.card κ * η) :
    (#E : ℝ) ≤ #(multiMons (ι := ι) d) *
      Real.exp (-(((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * Fintype.card κ / 4)
        + (η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ 2 / (2 * ((n : ℝ) + 1))
          * ∑ h, ((d h : ℝ))⁻¹) := by
  have hval : ∀ (J : κ → ι →₀ ℕ) (h : κ),
      (blockSplit.symm J : κ × ι →₀ ℕ) (h, i₀) = J h i₀ := by
    intro J h
    rw [← blockSplit_apply, Equiv.apply_symm_apply]
  rw [show #E = #(E.map (blockSplit (κ := κ) (ι := ι)).toEmbedding) from (Finset.card_map _).symm,
    card_multiMons]
  refine Finset.card_le_of_subset_eta hn hcard i₀ d hd hη _ (fun J hJ ↦ ?_) fun J hJ ↦ ?_
  · rw [Finset.mem_map_equiv] at hJ
    have h := mem_multiMons_iff_blockSplit_mem.mp (hE hJ)
    rwa [Equiv.apply_symm_apply] at h
  · rw [Finset.mem_map_equiv] at hJ
    have h := hEθ _ hJ
    rwa [Finset.sum_congr rfl fun t _ ↦ by rw [hval J t]] at h

/-- **The Chernoff bound of `Finset.card_le_of_subset_layerRate`, read on `multiMons`.** -/
theorem card_le_of_subset_multiMons_layerRate {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card ι = n + 1)
    (i₀ : ι) {d : κ → ℕ} (hd : ∀ h, 1 ≤ d h) {η : ℝ} (hη : 0 ≤ η)
    (E : Finset (κ × ι →₀ ℕ)) (hE : E ⊆ multiMons d)
    (hEθ : ∀ N ∈ E, ∑ h, (N (h, i₀) : ℝ) / (d h : ℝ)
      ≤ Fintype.card κ / ((n : ℝ) + 1) - Fintype.card κ * η) :
    (#E : ℝ) ≤ #(multiMons (ι := ι) d) *
      Real.exp (-(Fintype.card κ * Finset.layerRate n η)
        + Finset.layerError n η * ∑ h, ((d h : ℝ))⁻¹) := by
  have hval : ∀ (J : κ → ι →₀ ℕ) (h : κ),
      (blockSplit.symm J : κ × ι →₀ ℕ) (h, i₀) = J h i₀ := by
    intro J h
    rw [← blockSplit_apply, Equiv.apply_symm_apply]
  rw [show #E = #(E.map (blockSplit (κ := κ) (ι := ι)).toEmbedding) from (Finset.card_map _).symm,
    card_multiMons]
  refine Finset.card_le_of_subset_layerRate hn hcard i₀ d hd hη _ (fun J hJ ↦ ?_) fun J hJ ↦ ?_
  · rw [Finset.mem_map_equiv] at hJ
    have h := mem_multiMons_iff_blockSplit_mem.mp (hE hJ)
    rwa [Equiv.apply_symm_apply] at h
  · rw [Finset.mem_map_equiv] at hJ
    have h := hEθ _ hJ
    rwa [Finset.sum_congr rfl fun t _ ↦ by rw [hval J t]] at h

omit [DecidableEq κ] in
/-- Taking every block degree large enough makes the error term of the Chernoff bound as small
as required. This is the only place `d` has to be large in Layer 5.2. -/
theorem exists_forall_sum_inv_le {c θ : ℝ} (hc : 0 ≤ c) (hθ : 0 < θ) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ d : κ → ℕ, (∀ h, D₀ ≤ d h) → c * ∑ h, ((d h : ℝ))⁻¹ ≤ θ := by
  refine ⟨⌈c * Fintype.card κ / θ⌉₊ + 1, Nat.le_add_left 1 _, fun d hd ↦ ?_⟩
  have hD₀0 : (0 : ℝ) < ((⌈c * Fintype.card κ / θ⌉₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos _
  have hinv : ∑ h, ((d h : ℝ))⁻¹
      ≤ (Fintype.card κ : ℝ) * (((⌈c * Fintype.card κ / θ⌉₊ + 1 : ℕ) : ℝ))⁻¹ := by
    calc ∑ h, ((d h : ℝ))⁻¹
        ≤ ∑ _h : κ, (((⌈c * Fintype.card κ / θ⌉₊ + 1 : ℕ) : ℝ))⁻¹ :=
          Finset.sum_le_sum fun h _ ↦ inv_anti₀ hD₀0 (by exact_mod_cast hd h)
      _ = (Fintype.card κ : ℝ) * (((⌈c * Fintype.card κ / θ⌉₊ + 1 : ℕ) : ℝ))⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hceil : c * Fintype.card κ / θ ≤ ((⌈c * Fintype.card κ / θ⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil (c * Fintype.card κ / θ)]
  rw [div_le_iff₀ hθ] at hceil
  calc c * ∑ h, ((d h : ℝ))⁻¹
      ≤ c * ((Fintype.card κ : ℝ) * (((⌈c * Fintype.card κ / θ⌉₊ + 1 : ℕ) : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_left hinv hc
    _ = (c * Fintype.card κ) * (((⌈c * Fintype.card κ / θ⌉₊ + 1 : ℕ) : ℝ))⁻¹ := by ring
    _ ≤ θ := by
        rw [mul_inv_le_iff₀ hD₀0]
        linarith

end Counting

/-! ### The milestone -/

section Milestone

variable [NumberField K]

omit [DecidableEq κ] in
/-- **Layer 5.2 — the multihomogeneous auxiliary polynomial** (Bombieri–Gubler, Lemma 7.5.15).
For every multidegree `d` with all entries large enough there is a nonzero multihomogeneous
polynomial `P` of multidegree `d` of logarithmic height at most `C₂ ∑ h, d h`, such that every
Hasse derivative of `P` read in any of the coordinate systems `A v` again has logarithmic height
at most `C₃ ∑ h, d h`, and such that the coefficient of the monomial `J` in that derivative
vanishes whenever the order `I` is small and one of the exponents of `J` is far from its mean
`∑ h, d h / (n + 1)`. The number of blocks is measured against the number of distinct forms: `F`
indexes rows `rep f` of the matrices, every row of every `A v` being one of them, and the
condition is `log ((q + 1) / q · |F|) < |κ| · layerRate n η`, the rate of
`Finset.card_le_of_subset_layerRate` (the variance form of the book's Chernoff bound). The
exponent `q > 0` is Siegel's: the conditions are at most `q / (q + 1)` of the unknowns, and the
height constant `C₂` carries `q` on its degree part. The book's choice is `q = 1`. At `n = 1`
the condition is (12) of [Ste26], items (e)–(g). -/
theorem exists_ne_zero_isMultiHomogeneous_hasseDeriv_eq_zero_of_layerRate
    [Nonempty ι] [Nonempty κ] {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    {S : Type*} [Finite S] [Nonempty S] (A : S → Matrix ι ι K) (hA : ∀ v, IsUnit (A v).det)
    {F : Type*} [Fintype F] (rep : F → S × ι) (hrep : ∀ v i, ∃ f, A (rep f).1 (rep f).2 = A v i)
    {η q : ℝ} (hη : 0 < η) (hq : 0 < q)
    (hm : Real.log ((q + 1) / q * Fintype.card F) < Fintype.card κ * Finset.layerRate n η) :
    ∃ C₂ C₃ : ℝ, C₂ = 2⁻¹ * Real.log |(NumberField.discr K : ℝ)|
        + q * ((Module.finrank ℚ K : ℝ) / 2 * Fintype.card ι
          + Height.totalWeight K * Real.log (Fintype.card ι)
          + Real.log (Height.mulHeight
              (Sum.elim (fun p : S × ι × ι ↦ ((A p.1)⁻¹) p.2.1 p.2.2) (fun _ : Unit ↦ (1 : K))))) ∧
      ∃ D₀ : ℕ, ∀ d : κ → ℕ, (∀ h, D₀ ≤ d h) →
      ∃ P : MvPolynomial (κ × ι) K, P ≠ 0 ∧ IsMultiHomogeneous d P ∧
        P.logHeight ≤ C₂ * ∑ h, (d h : ℝ) ∧
        (∀ (v : S) (I : κ × ι →₀ ℕ),
          (blockSubst (A v)⁻¹ (hasseDeriv I P)).logHeight ≤ C₃ * ∑ h, (d h : ℝ)) ∧
        ∀ (v : S) (I J : κ × ι →₀ ℕ),
          ∑ h, (∑ i, (I (h, i) : ℝ)) / (d h : ℝ) ≤ Fintype.card κ * η →
          (∃ i, ∑ h, (J (h, i) : ℝ) / (d h : ℝ)
                ≤ Fintype.card κ / ((n : ℝ) + 1) - 2 * Fintype.card κ * η ∨
              Fintype.card κ / ((n : ℝ) + 1) + 2 * (n : ℝ) * Fintype.card κ * η
                ≤ ∑ h, (J (h, i) : ℝ) / (d h : ℝ)) →
          (blockSubst (A v)⁻¹ (hasseDeriv I P)).coeff J = 0 := by
  classical
  have := Fintype.ofFinite S
  -- a reference tuple collecting the entries of all the matrices `(A v)⁻¹` and `1`
  set y : (S × ι × ι) ⊕ Unit → K :=
    Sum.elim (fun p : S × ι × ι ↦ ((A p.1)⁻¹) p.2.1 p.2.2) (fun _ : Unit ↦ 1) with hydef
  have hy0 : y ≠ 0 := fun hc ↦ one_ne_zero (congrFun hc (Sum.inr ()))
  have hMy : ∀ (v : S) (w : AbsoluteValue K ℝ),
      (⨆ p : ι × ι, w (((A v)⁻¹) p.1 p.2)) ⊔ 1 ≤ ⨆ s, w (y s) := by
    intro v w
    set z : (S × ι × ι) ⊕ Unit → K :=
      Sum.elim (fun p : S × ι × ι ↦ ((A p.1)⁻¹) p.2.1 p.2.2) (fun _ : Unit ↦ 1) with hz
    have hb : ∀ s, w (z s) ≤ ⨆ s', w (z s') :=
      fun s ↦ le_ciSup (f := fun s' ↦ w (z s')) (Finite.bddAbove_range _) s
    have hone : w (z (Sum.inr ())) = 1 := by rw [hz]; simp
    have hval : ∀ p : ι × ι, w (z (Sum.inl (v, p))) = w (((A v)⁻¹) p.1 p.2) := by
      intro p
      rw [hz]
      simp
    have h1 : (1 : ℝ) ≤ ⨆ s', w (z s') := by
      rw [← hone]
      exact hb (Sum.inr ())
    refine sup_le (Real.iSup_le (fun p ↦ ?_) (by linarith)) h1
    rw [← hval p]
    exact hb (Sum.inl (v, p))
  have hcι1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hHy1 : (1 : ℝ) ≤ Height.mulHeight y := Height.one_le_mulHeight y
  have hdisc0 : (0 : ℝ) ≤ Real.log |(NumberField.discr K : ℝ)| := by
    refine Real.log_nonneg ?_
    have h : (1 : ℤ) ≤ |NumberField.discr K| :=
      Int.one_le_abs (NumberField.discr_ne_zero (K := K))
    calc (1 : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
      _ ≤ ((|NumberField.discr K| : ℤ) : ℝ) := by exact_mod_cast h
      _ = |(NumberField.discr K : ℝ)| := by push_cast; rfl
  -- the degree threshold
  obtain ⟨D₀, hD₀1, hD₀⟩ := exists_forall_sum_inv_le (κ := κ)
    (c := Finset.layerError n η)
    (θ := Fintype.card κ * Finset.layerRate n η - Real.log ((q + 1) / q * Fintype.card F))
    (le_max_of_le_left (by positivity)) (by linarith)
  refine ⟨2⁻¹ * Real.log |(NumberField.discr K : ℝ)|
      + q * ((Module.finrank ℚ K : ℝ) / 2 * Fintype.card ι
          + Height.totalWeight K * Real.log (Fintype.card ι)
          + Real.log (Height.mulHeight y)),
    Height.totalWeight K * ((Fintype.card ι : ℝ) + Real.log 2 + Real.log (Fintype.card ι))
      + (2⁻¹ * Real.log |(NumberField.discr K : ℝ)|
        + q * ((Module.finrank ℚ K : ℝ) / 2 * Fintype.card ι
            + Height.totalWeight K * Real.log (Fintype.card ι)
            + Real.log (Height.mulHeight y)))
      + Real.log (Height.mulHeight y), rfl, D₀, fun d hd ↦ ?_⟩
  have hd1 : ∀ h, 1 ≤ d h := fun h ↦ le_trans hD₀1 (hd h)
  have hdpos : ∀ h, (0 : ℝ) < (d h : ℝ) := fun h ↦ by exact_mod_cast hd1 h
  have hDcast : ((∑ h, d h : ℕ) : ℝ) = ∑ h, (d h : ℝ) := by push_cast; ring
  have hD1 : (1 : ℝ) ≤ ∑ h, (d h : ℝ) := by
    obtain ⟨h₀⟩ := ‹Nonempty κ›
    calc (1 : ℝ) ≤ (d h₀ : ℝ) := by exact_mod_cast hd1 h₀
      _ ≤ ∑ h, (d h : ℝ) := Finset.single_le_sum (fun h _ ↦ (hdpos h).le) (Finset.mem_univ h₀)
  -- the monomials that must be omitted, one set for each coordinate
  obtain ⟨Bad, hBad⟩ : ∃ Bad : ι → Finset (κ × ι →₀ ℕ), ∀ (i₀ : ι) (N : κ × ι →₀ ℕ),
      N ∈ Bad i₀ ↔ (N ∈ multiMons d ∧ ∑ h, (N (h, i₀) : ℝ) / (d h : ℝ)
        ≤ Fintype.card κ / ((n : ℝ) + 1) - Fintype.card κ * η) :=
    ⟨fun i₀ ↦ {N ∈ multiMons d | ∑ h, (N (h, i₀) : ℝ) / (d h : ℝ)
      ≤ Fintype.card κ / ((n : ℝ) + 1) - Fintype.card κ * η}, fun i₀ N ↦ Finset.mem_filter⟩
  have : Nonempty F := by
    obtain ⟨v⟩ := ‹Nonempty S›
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨(hrep v i).choose⟩
  have hcS0 : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcιn : (Fintype.card ι : ℝ) = (n : ℝ) + 1 := by rw [hcard]; push_cast; ring
  have hbad : ∀ i₀ : ι, (#(Bad i₀) : ℝ)
      ≤ #(multiMons (ι := ι) d) * ((q + 1) / q * (Fintype.card F : ℝ))⁻¹ := by
    intro i₀
    refine (card_le_of_subset_multiMons_layerRate hn hcard i₀ hd1 hη.le _
      (fun N hN ↦ ((hBad i₀ N).mp hN).1) (fun N hN ↦ ((hBad i₀ N).mp hN).2)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hexp : -(Fintype.card κ * Finset.layerRate n η)
        + Finset.layerError n η * ∑ h, ((d h : ℝ))⁻¹
        ≤ -Real.log ((q + 1) / q * (Fintype.card F : ℝ)) := by
      linarith [hD₀ d hd]
    calc Real.exp (-(Fintype.card κ * Finset.layerRate n η)
            + Finset.layerError n η * ∑ h, ((d h : ℝ))⁻¹)
        ≤ Real.exp (-Real.log ((q + 1) / q * (Fintype.card F : ℝ))) := Real.exp_le_exp.mpr hexp
      _ = ((q + 1) / q * (Fintype.card F : ℝ))⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
  -- there are at most `q / (q + 1)` as many conditions as monomials, one family for each form
  have hcount : (q + 1) * (Fintype.card (Σ f : F, ↥(Bad (rep f).2)) : ℝ)
      ≤ q * #(multiMons (ι := ι) d) := by
    have hcardsig : (Fintype.card (Σ f : F, ↥(Bad (rep f).2)) : ℝ)
        = ∑ f : F, (#(Bad (rep f).2) : ℝ) := by
      rw [Fintype.card_sigma]
      push_cast
      exact Finset.sum_congr rfl fun f _ ↦ by rw [Fintype.card_coe]
    have hle : ∑ f : F, (#(Bad (rep f).2) : ℝ)
        ≤ (Fintype.card F : ℝ) * (#(multiMons (ι := ι) d)
          * ((q + 1) / q * (Fintype.card F : ℝ))⁻¹) := by
      calc ∑ f : F, (#(Bad (rep f).2) : ℝ)
          ≤ ∑ _f : F, (#(multiMons (ι := ι) d) : ℝ) * ((q + 1) / q * (Fintype.card F : ℝ))⁻¹ :=
            Finset.sum_le_sum fun f _ ↦ hbad (rep f).2
        _ = (Fintype.card F : ℝ) * (#(multiMons (ι := ι) d)
            * ((q + 1) / q * (Fintype.card F : ℝ))⁻¹) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hcardsig]
    have heq : (q + 1) * ((Fintype.card F : ℝ) * (#(multiMons (ι := ι) d)
        * ((q + 1) / q * (Fintype.card F : ℝ))⁻¹)) = q * (#(multiMons (ι := ι) d) : ℝ) := by
      field_simp
    linarith [mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ q + 1)]
  -- Siegel's lemma
  obtain ⟨P, hP0, hPmulti, hPcond, hPht⟩ :=
    exists_ne_zero_isMultiHomogeneous_coeff_blockSubst_eq_zero_of_exponent (d := d)
      (Row := Σ f : F, ↥(Bad (rep f).2))
      (fun r ↦ (A (rep r.1).1)⁻¹) (fun r ↦ (r.2 : κ × ι →₀ ℕ)) hy0 (fun r w ↦ hMy (rep r.1).1 w)
      hq hcount
  have hPsub : P.support ⊆ multiMons d := fun ν hν ↦
    mem_multiMons.mpr fun h ↦ hPmulti (MvPolynomial.mem_support_iff.mp hν) h
  have hPsupp : ∀ ν ∈ P.support, ∑ t, ν t ≤ ∑ h, d h := fun ν hν ↦
    le_of_eq (hPmulti.sum_eq (MvPolynomial.mem_support_iff.mp hν))
  have hsp0 : (0 : ℝ) < (#P.support : ℝ) := by
    have h : 0 < #P.support := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
      fun hc ↦ hP0 (MvPolynomial.support_eq_empty.mp hc))
    exact_mod_cast h
  have hlogsp : Real.log (#P.support : ℝ) ≤ (Fintype.card ι : ℝ) * ∑ h, (d h : ℝ) := by
    have hcardle : ((#P.support : ℕ) : ℝ) ≤ ((#(multiMons (ι := ι) d) : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_le_card hPsub
    exact le_trans (Real.log_le_log hsp0 hcardle) (log_card_multiMons_le d)
  -- the height of `P`
  have hheight : P.logHeight ≤ (2⁻¹ * Real.log |(NumberField.discr K : ℝ)|
      + q * ((Module.finrank ℚ K : ℝ) / 2 * Fintype.card ι
          + Height.totalWeight K * Real.log (Fintype.card ι)
          + Real.log (Height.mulHeight y))) * ∑ h, (d h : ℝ) := by
    nlinarith [hPht, hdisc0, hD1]
  -- the conditions at a form hold in every system it belongs to
  have hvan : ∀ (v : S) (i₀ : ι) (N : κ × ι →₀ ℕ), N ∈ multiMons d →
      ∑ h, (N (h, i₀) : ℝ) / (d h : ℝ) ≤ Fintype.card κ / ((n : ℝ) + 1) - Fintype.card κ * η →
      (blockSubst (A v)⁻¹ P).coeff N = 0 := by
    intro v i₀ N _ hNle
    obtain ⟨f, hf⟩ := hrep v i₀
    set θ : ℝ := Fintype.card κ / ((n : ℝ) + 1) - Fintype.card κ * η with hθ
    set U : Set (κ → ℕ) := {e | θ < ∑ h, (e h : ℝ) / (d h : ℝ)} with hUdef
    have hU : IsUpperSet U := by
      intro a b hab ha
      simp only [hUdef, Set.mem_ofPred_eq] at ha ⊢
      refine lt_of_lt_of_le ha (Finset.sum_le_sum fun h _ ↦ ?_)
      exact div_le_div_of_nonneg_right (by exact_mod_cast hab h) (Nat.cast_nonneg _)
    have hQ : ∀ J, (blockSubst (A (rep f).1)⁻¹ P).coeff J ≠ 0 →
        (fun h ↦ J (h, (rep f).2)) ∈ U := by
      intro J hJ
      by_contra hle
      simp only [hUdef, Set.mem_ofPred_eq, not_lt] at hle
      have hJm : J ∈ multiMons d :=
        mem_multiMons.mpr fun h ↦ (hPmulti.blockSubst ((A (rep f).1)⁻¹)) hJ h
      exact hJ (hPcond ⟨f, ⟨J, (hBad (rep f).2 J).mpr ⟨hJm, hle⟩⟩⟩)
    have hC : ∀ j, (A (rep f).1 * (A v)⁻¹) (rep f).2 j = (1 : Matrix ι ι K) i₀ j := by
      intro j
      rw [← Matrix.mul_nonsing_inv _ (hA v), Matrix.mul_apply, Matrix.mul_apply, hf]
    have hcomp : blockSubst (A (rep f).1 * (A v)⁻¹) (blockSubst (A (rep f).1)⁻¹ P)
        = blockSubst (A v)⁻¹ P := by
      rw [blockSubst_comp, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hA (rep f).1),
        Matrix.one_mul]
    by_contra hne
    have h := blockSubst_coeff_mem_of_row hC hU hQ N (by rwa [hcomp])
    simp only [hUdef, Set.mem_ofPred_eq] at h
    linarith
  -- the vanishing in the low case
  have hlow : ∀ (v : S) (I J : κ × ι →₀ ℕ) (i₀ : ι),
      ∑ h, (∑ i, (I (h, i) : ℝ)) / (d h : ℝ) ≤ Fintype.card κ * η →
      ∑ h, (J (h, i₀) : ℝ) / (d h : ℝ)
        ≤ Fintype.card κ / ((n : ℝ) + 1) - 2 * Fintype.card κ * η →
      (blockSubst (A v)⁻¹ (hasseDeriv I P)).coeff J = 0 := by
    intro v I J i₀ hI hJ
    have hQ : blockSubst (A v) (blockSubst ((A v)⁻¹) P) = P :=
      blockSubst_blockSubst (Matrix.nonsing_inv_mul _ (hA v)) P
    have hcond : ∀ I' : κ × ι →₀ ℕ, (∀ h, ∑ i, I' (h, i) = ∑ i, I (h, i)) →
        (blockSubst ((A v)⁻¹) P).coeff (J + I') = 0 := by
      intro I' hI'
      by_cases hmem : J + I' ∈ multiMons d
      · refine hvan v i₀ (J + I') hmem ?_
        have hsplit : ∀ h : κ, ((J + I') (h, i₀) : ℝ) / (d h : ℝ)
            = (J (h, i₀) : ℝ) / (d h : ℝ) + (I' (h, i₀) : ℝ) / (d h : ℝ) := by
          intro h
          rw [Finsupp.add_apply]
          push_cast
          ring
        have hI'le : ∀ h : κ, (I' (h, i₀) : ℝ) / (d h : ℝ)
            ≤ (∑ i, (I (h, i) : ℝ)) / (d h : ℝ) := by
          intro h
          refine div_le_div_of_nonneg_right ?_ (hdpos h).le
          have h1 : (I' (h, i₀) : ℝ) ≤ ∑ i, (I' (h, i) : ℝ) :=
            Finset.single_le_sum (f := fun i ↦ (I' (h, i) : ℝ))
              (fun i _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i₀)
          have h2 : ∑ i, (I' (h, i) : ℝ) = ∑ i, (I (h, i) : ℝ) := by
            have h5 : ((∑ i, I' (h, i) : ℕ) : ℝ) = ((∑ i, I (h, i) : ℕ) : ℝ) := by
              exact_mod_cast congrArg (fun k : ℕ ↦ (k : ℝ)) (hI' h)
            push_cast at h5
            exact h5
          linarith
        have h3 : ∑ h, (I' (h, i₀) : ℝ) / (d h : ℝ) ≤ Fintype.card κ * η :=
          le_trans (Finset.sum_le_sum fun h _ ↦ hI'le h) hI
        rw [Finset.sum_congr rfl fun h _ ↦ hsplit h, Finset.sum_add_distrib]
        linarith
      · by_contra hne
        exact hmem (mem_multiMons.mpr fun h ↦ (hPmulti.blockSubst ((A v)⁻¹)) hne h)
    have h := coeff_blockSubst_hasseDeriv_eq_zero (A := A v) (M := (A v)⁻¹)
      (Matrix.mul_nonsing_inv _ (hA v)) (∑ t, I t) I rfl (blockSubst ((A v)⁻¹) P) J hcond
    rwa [hQ] at h
  refine ⟨P, hP0, hPmulti, hheight, fun v I ↦ ?_, fun v I J hI hJ ↦ ?_⟩
  · -- the height of a substituted Hasse derivative
    have hb := logHeight_blockSubst_hasseDeriv_le ((A v)⁻¹) I hy0 (hMy v) hP0
      (D := ∑ h, d h) hPsupp
    rw [hDcast] at hb
    have htw0 : (0 : ℝ) ≤ (Height.totalWeight K : ℝ) := Nat.cast_nonneg _
    linarith [hb, hheight, mul_le_mul_of_nonneg_left hlogsp htw0]
  · -- the vanishing
    obtain ⟨i₀, hi₀ | hi₀⟩ := hJ
    · exact hlow v I J i₀ hI hi₀
    · by_contra hne
      have hHne : hasseDeriv I P ≠ 0 := by
        intro hc
        rw [hc, map_zero] at hne
        exact hne (by simp)
      obtain ⟨ν₀, hν₀⟩ := Finset.nonempty_iff_ne_empty.mpr
        (fun hc ↦ hHne (MvPolynomial.support_eq_empty.mp hc))
      have hIle : ∀ h, ∑ i, I (h, i) ≤ d h := by
        intro h
        have := hPmulti.coeff_hasseDeriv (MvPolynomial.mem_support_iff.mp hν₀) h
        omega
      have hJdeg : ∀ h, ∑ i, (J (h, i) : ℝ) = (d h : ℝ) - ∑ i, (I (h, i) : ℝ) := by
        intro h
        have h1 : ∑ i, J (h, i) = d h - ∑ i, I (h, i) :=
          (hPmulti.hasseDeriv I).blockSubst ((A v)⁻¹) hne h
        have h4 : ((∑ i, J (h, i) : ℕ) : ℝ) = ((d h - ∑ i, I (h, i) : ℕ) : ℝ) := by
          exact_mod_cast congrArg (fun k : ℕ ↦ (k : ℝ)) h1
        rw [Nat.cast_sub (hIle h)] at h4
        push_cast at h4 ⊢
        linarith
      have hsumJ : ∑ i, ∑ h, (J (h, i) : ℝ) / (d h : ℝ)
          = (Fintype.card κ : ℝ) - ∑ h, (∑ i, (I (h, i) : ℝ)) / (d h : ℝ) := by
        rw [Finset.sum_comm]
        have hterm : ∀ h : κ, ∑ i, (J (h, i) : ℝ) / (d h : ℝ)
            = 1 - (∑ i, (I (h, i) : ℝ)) / (d h : ℝ) := by
          intro h
          rw [← Finset.sum_div, hJdeg h, sub_div, div_self (hdpos h).ne']
        rw [Finset.sum_congr rfl fun h _ ↦ hterm h, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_one]
      have hI0 : 0 ≤ ∑ h, (∑ i, (I (h, i) : ℝ)) / (d h : ℝ) :=
        Finset.sum_nonneg fun h _ ↦ div_nonneg (Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _)
          (hdpos h).le
      have hcarde : #(Finset.univ.erase i₀) = n := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, hcard]
        omega
      have hne0 : (Finset.univ.erase i₀).Nonempty := by
        rw [← Finset.card_pos, hcarde]
        omega
      have hsplit : ∑ i ∈ Finset.univ.erase i₀, ∑ h, (J (h, i) : ℝ) / (d h : ℝ)
          = (∑ i, ∑ h, (J (h, i) : ℝ) / (d h : ℝ)) - ∑ h, (J (h, i₀) : ℝ) / (d h : ℝ) := by
        rw [eq_sub_iff_add_eq, Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
      have hbound : ∑ i ∈ Finset.univ.erase i₀, ∑ h, (J (h, i) : ℝ) / (d h : ℝ)
          ≤ ∑ _i ∈ Finset.univ.erase i₀,
            ((Fintype.card κ : ℝ) / ((n : ℝ) + 1) - 2 * Fintype.card κ * η) := by
        rw [Finset.sum_const, hcarde, nsmul_eq_mul, hsplit, hsumJ]
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hexp : (n : ℝ) * ((Fintype.card κ : ℝ) / ((n : ℝ) + 1) - 2 * Fintype.card κ * η)
            = (Fintype.card κ : ℝ) - (Fintype.card κ : ℝ) / ((n : ℝ) + 1)
              - 2 * (n : ℝ) * Fintype.card κ * η := by
          field_simp
          ring
        rw [hexp]
        linarith
      obtain ⟨i₁, hi₁, hle⟩ := Finset.exists_le_of_sum_le hne0 hbound
      exact hne (hlow v I J i₁ hI hle)

omit [DecidableEq κ] in
/-- **Layer 5.2 at the book's condition** `4 log (2 |F|) < (n + 1)(n + 2) η² |κ|`
(Bombieri–Gubler, Lemma 7.5.15), from
`exists_ne_zero_isMultiHomogeneous_hasseDeriv_eq_zero_of_layerRate`. -/
theorem exists_ne_zero_isMultiHomogeneous_forall_coeff_blockSubst_hasseDeriv_eq_zero
    [Nonempty ι] [Nonempty κ] {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    {S : Type*} [Finite S] [Nonempty S] (A : S → Matrix ι ι K) (hA : ∀ v, IsUnit (A v).det)
    {F : Type*} [Fintype F] (rep : F → S × ι) (hrep : ∀ v i, ∃ f, A (rep f).1 (rep f).2 = A v i)
    {η : ℝ} (hη : 0 < η)
    (hm : 4 * Real.log (2 * Fintype.card F)
      < ((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * Fintype.card κ) :
    ∃ C₂ C₃ : ℝ, C₂ = 2⁻¹ * Real.log |(NumberField.discr K : ℝ)|
        + ((Module.finrank ℚ K : ℝ) / 2 * Fintype.card ι
          + Height.totalWeight K * Real.log (Fintype.card ι)
          + Real.log (Height.mulHeight
              (Sum.elim (fun p : S × ι × ι ↦ ((A p.1)⁻¹) p.2.1 p.2.2) (fun _ : Unit ↦ (1 : K))))) ∧
      ∃ D₀ : ℕ, ∀ d : κ → ℕ, (∀ h, D₀ ≤ d h) →
      ∃ P : MvPolynomial (κ × ι) K, P ≠ 0 ∧ IsMultiHomogeneous d P ∧
        P.logHeight ≤ C₂ * ∑ h, (d h : ℝ) ∧
        (∀ (v : S) (I : κ × ι →₀ ℕ),
          (blockSubst (A v)⁻¹ (hasseDeriv I P)).logHeight ≤ C₃ * ∑ h, (d h : ℝ)) ∧
        ∀ (v : S) (I J : κ × ι →₀ ℕ),
          ∑ h, (∑ i, (I (h, i) : ℝ)) / (d h : ℝ) ≤ Fintype.card κ * η →
          (∃ i, ∑ h, (J (h, i) : ℝ) / (d h : ℝ)
                ≤ Fintype.card κ / ((n : ℝ) + 1) - 2 * Fintype.card κ * η ∨
              Fintype.card κ / ((n : ℝ) + 1) + 2 * (n : ℝ) * Fintype.card κ * η
                ≤ ∑ h, (J (h, i) : ℝ) / (d h : ℝ)) →
          (blockSubst (A v)⁻¹ (hasseDeriv I P)).coeff J = 0 :=
  by
  have hm' : Real.log ((1 + 1) / 1 * Fintype.card F) < Fintype.card κ * Finset.layerRate n η := by
    have := mul_le_mul_of_nonneg_left (Finset.le_layerRate n η)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card κ))
    norm_num
    linarith
  simpa using exists_ne_zero_isMultiHomogeneous_hasseDeriv_eq_zero_of_layerRate hn hcard
    A hA rep hrep hη one_pos hm'

end Milestone

/-! ### Acceptance criteria -/

section Acceptance

/-- **Acceptance test: the substitution composes contravariantly.** This is why the expansion
coefficients of Lemma 7.5.15 are read through `(A v)⁻¹` and not through `A v`. -/
example {F : Type*} [Field F] {α β : Type*} [Fintype β] [DecidableEq β] (A : Matrix β β F)
    (hA : IsUnit A.det) (P : MvPolynomial (α × β) F) : blockSubst A (blockSubst A⁻¹ P) = P :=
  blockSubst_blockSubst (Matrix.nonsing_inv_mul _ hA) P

/-- **Acceptance test: at order `0` the milestone's vanishing is a statement about the
coefficients of `P` itself**, read in the transformed coordinates. -/
example {F : Type*} [Field F] {α β : Type*} [Fintype β] [DecidableEq β] (A : Matrix β β F)
    (P : MvPolynomial (α × β) F) :
    blockSubst A⁻¹ (hasseDeriv 0 P) = blockSubst A⁻¹ P := by
  rw [hasseDeriv_zero_apply]

/-- **Rejection test: a Hasse derivative loses degree in a block only up to the order in that
block.** The multidegree of `hasseDeriv I P` is `d h − ∑ i, I (h, i)`, not `d h − ∑ t, I t`, which
is what makes the identity `∑ i, ∑ h, J (h, i) / d h = m − ∑ h, (∑ i, I (h, i)) / d h` of the
upper half of Lemma 7.5.15 come out. -/
example {F : Type*} [Field F] [CharZero F] :
    hasseDeriv (Finsupp.single ((0, 0) : Fin 1 × Fin 2) 1)
        (X ((0, 0) : Fin 1 × Fin 2) * X ((0, 1) : Fin 1 × Fin 2) : MvPolynomial (Fin 1 × Fin 2) F)
      = X ((0, 1) : Fin 1 × Fin 2) := by
  rw [hasseDeriv_single_one, Derivation.leibniz]
  simp

end Acceptance

end MvPolynomial

end
end Upstream121

-- Upstream file DiophantineApproximation/SubspaceValueBound.lean
section Upstream122
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






/-!
# The value of the auxiliary polynomial at the small point

Step VI of Bombieri–Gubler's proof of Theorem 7.5.13 bounds, at every place of `K`, the value at
the small point `X` of the derivative `T` produced by Layer 5.5, and multiplies the bounds by the
product formula. This file is the local half: the bound at one absolute value.

At a place of `S` the bound is read in the coordinates of the forms. Writing `A` for the matrix
of the forms at that place and `M` for its inverse, the value is

```text
T(X) = ∑ J, (blockSubst M T).coeff J * ∏ (h, j), L_j (x h) ^ J (h, j),
```

and each factor `L_j (x h)` is bounded by the inequalities defining the approximation domain,
`|L_j (x h)|_v ≤ Z * Q h ^ c j`. What makes the product small is the vanishing pattern of Layer
5.2, which the estimate sees as one linear bound `∑ j, c j * ρ j ≤ G` on the ratios
`ρ j = ∑ h, J (h, j) / d h` of every surviving `J`. With `d h * log (Q h)` pinned to `D` up to
`log (Q h)`, the exponent of the product is

```text
D * G + (∑ h, log (Q h)) * ∑ j, |c j|.
```

Bombieri–Gubler read the pattern as "every `ρ j` lies within `Δ` of a common value `mean`", which
gives `G = mean * ∑ j, c j + Δ * ∑ j, |c j|` (`MvPolynomial.sum_mul_le_of_abs_sub_le`),

and summing that over the places of `S` with their weights turns `∑ j, c j` into the weight of
the system of exponents, which is negative. That is the whole of the book's chain of estimates in
7.5.26, and everything else in it is a constant times `∑ h, d h`.

## Main results

* `MvPolynomial.apply_eval_le_of_forall_support`: the value of a polynomial at a point, with a
  bound valid on the support, and its nonarchimedean companion.
* `MvPolynomial.eval_blockSubst` and `MvPolynomial.eval_eq_eval_blockSubst`: evaluating a
  substituted polynomial is evaluating it at the transformed point — the expansion of a value in
  the coordinates of the forms.
* `MvPolynomial.abs_sum_mul_sub_le`: `∑ h, J h * q h` is `D` times `∑ h, J h / d h` up to
  `∑ h, q h`, in both directions, which is what lets an exponent of either sign be estimated.
* `MvPolynomial.sum_mul_le_of_abs_sub_le`: the two-sided pattern of the book as a linear bound.
* `MvPolynomial.prod_pow_apply_le`: **the monomial of the expansion**, bounded by
  `Z ^ (∑ h, d h)` times the exponential of the displayed expression.
* `MvPolynomial.apply_eval_le_expansion` and
  `MvPolynomial.apply_eval_le_expansion_of_isNonarchimedean`: **the value at the small point at a
  place of `S`**, archimedean and nonarchimedean.
* `MvPolynomial.apply_eval_hasseDeriv_le_place`,
  `MvPolynomial.apply_eval_hasseDeriv_le_place_of_isNonarchimedean` and
  `MvPolynomial.apply_eval_hasseDeriv_le_of_isNonarchimedean`: the same for the Hasse derivative
  of a multihomogeneous polynomial, read against the local factor of the polynomial itself, at a
  place of `S` and at a place outside it.

## Implementation notes

⚠ **The pattern is used as one linear bound per place.** Layer 5.2 states its conclusion as
"the coefficient vanishes unless every `∑ h, J (h, i) / d h` lies in an interval around
`m / (n + 1)`". Only `∑ j, c j * ρ j ≤ G` enters here. The book bounds it through the width of
the interval alone; the caller may also use that `∑ j, ρ j` is pinned by the multidegree, which
is worth a constant factor in `η` (`NumberField.PenultimateMinimum.sum_mul_le_of_pattern`).

⚠ **The multidegree is what bounds `∑ p, J p`.** The grid constant `Z` is raised to the total
degree of the surviving monomial, and that is at most `∑ h, d h` because the polynomial is
multihomogeneous — not because each exponent is at most `d h`, which would give a factor
`card ι` too many.

⚠ **`D` is never assumed to be an integer, and `d h` is never assumed to be `⌈D / q h⌉`.** The
two inequalities `D ≤ d h * q h ≤ D + q h` are all that the estimate uses, and they are what the
caller has to arrange.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
7.5.26.

[Ste26] R. Stephan, *Line counts and a census for the exceptions to `‖(3/2)^n‖ ≥ (3/4)^n`, with an
application to Waring's problem*, preprint (2026), doi:10.13140/RG.2.2.15019.20008,
§7.3, item (c): the pattern as one linear bound per place.

This is part of Layer 5.6 of the `DiophantineApproximation` roadmap.
-/

section

open Finset

noncomputable section

namespace MvPolynomial


section Support

variable {σ K : Type*} [Fintype σ] [Field K]

/-- **The value at a point, with a bound valid on the support.** -/
theorem apply_eval_le_of_forall_support (v : AbsoluteValue K ℝ) {P : MvPolynomial σ K}
    (x : σ → K) {G N : ℝ} (hG : 0 ≤ G)
    (hsupp : ∀ ν ∈ P.support, ∏ j, v (x j) ^ ν j ≤ G) (hN : (#P.support : ℝ) ≤ N) :
    v (eval x P) ≤ N * (⨆ ν, v (P.coeff ν)) * G := by
  have hiSup : ∀ ν : σ →₀ ℕ, v (P.coeff ν) ≤ ⨆ μ, v (P.coeff μ) :=
    fun ν ↦ le_ciSup (Finsupp.bddAbove_range_apply P.coeff v) ν
  have hnn : (0 : ℝ) ≤ (⨆ ν, v (P.coeff ν)) * G :=
    mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) hG
  rw [eval_eq', mul_assoc]
  calc v (∑ ν ∈ P.support, P.coeff ν * ∏ j, x j ^ ν j)
      ≤ ∑ ν ∈ P.support, v (P.coeff ν * ∏ j, x j ^ ν j) := v.sum_le _ _
    _ ≤ ∑ _ν ∈ P.support, (⨆ μ, v (P.coeff μ)) * G := by
        refine Finset.sum_le_sum fun ν hν ↦ ?_
        rw [map_mul, map_prod]
        simp only [map_pow]
        exact mul_le_mul (hiSup ν) (hsupp ν hν)
          (Finset.prod_nonneg fun j _ ↦ by positivity)
          (Real.iSup_nonneg fun _ ↦ v.nonneg _)
    _ = (#P.support : ℝ) * ((⨆ μ, v (P.coeff μ)) * G) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * ((⨆ μ, v (P.coeff μ)) * G) := mul_le_mul_of_nonneg_right hN hnn

/-- **The same at a nonarchimedean absolute value**, with no cardinality factor. -/
theorem apply_eval_le_of_forall_support_of_isNonarchimedean {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) {P : MvPolynomial σ K} (x : σ → K) {G : ℝ} (hG : 0 ≤ G)
    (hsupp : ∀ ν ∈ P.support, ∏ j, v (x j) ^ ν j ≤ G) :
    v (eval x P) ≤ (⨆ ν, v (P.coeff ν)) * G := by
  have hiSup : ∀ ν : σ →₀ ℕ, v (P.coeff ν) ≤ ⨆ μ, v (P.coeff μ) :=
    fun ν ↦ le_ciSup (Finsupp.bddAbove_range_apply P.coeff v) ν
  have hnn : (0 : ℝ) ≤ (⨆ ν, v (P.coeff ν)) * G :=
    mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) hG
  rcases eq_or_ne P 0 with rfl | hP0
  · rw [map_zero, AbsoluteValue.map_zero]
    exact hnn
  rw [eval_eq']
  obtain ⟨ν, hν, hle⟩ :=
    hv.finset_image_add_of_nonempty (fun ν ↦ P.coeff ν * ∏ j, x j ^ ν j)
      (support_nonempty.mpr hP0)
  refine le_trans hle ?_
  rw [map_mul, map_prod]
  simp only [map_pow]
  exact mul_le_mul (hiSup ν) (hsupp ν hν) (Finset.prod_nonneg fun j _ ↦ by positivity)
    (Real.iSup_nonneg fun _ ↦ v.nonneg _)

end Support

section Eval

variable {κ ι R : Type*} [CommRing R] [Fintype ι]

/-- **Evaluating a block-substituted polynomial is evaluating it at the transformed point.** -/
theorem eval_blockSubst (A : Matrix ι ι R) (x : κ × ι → R) (P : MvPolynomial (κ × ι) R) :
    eval x (blockSubst A P) = eval (fun p : κ × ι ↦ ∑ i, A p.2 i * x (p.1, i)) P := by
  have h : ((aeval x : MvPolynomial (κ × ι) R →ₐ[R] R).comp (blockSubst A))
      = aeval (fun p : κ × ι ↦ ∑ i, A p.2 i * x (p.1, i)) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, j⟩ := p
    rw [AlgHom.comp_apply, blockSubst_X, map_sum, aeval_X]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, aeval_C, aeval_X]; simp
  have h2 := congrArg (fun f ↦ f P) h
  simpa [aeval_eq_eval] using h2

variable [DecidableEq ι]

/-- **The expansion of a value in the coordinates of the forms.** -/
theorem eval_eq_eval_blockSubst {A M : Matrix ι ι R} (hMA : M * A = 1) (x : κ × ι → R)
    (P : MvPolynomial (κ × ι) R) :
    eval x P = eval (fun p : κ × ι ↦ ∑ i, A p.2 i * x (p.1, i)) (blockSubst M P) := by
  conv_lhs => rw [← blockSubst_blockSubst hMA P]
  rw [eval_blockSubst]

end Eval



section Pattern

variable {K κ ι : Type*} [Field K] [Fintype κ] [Fintype ι]

/-- One coordinate of the exponent: the weighted sum `∑ h, J (h, j) * q h` is `D` times the
ratio `∑ h, J (h, j) / d h`, up to `∑ h, q h`. -/
theorem abs_sum_mul_sub_le {q : κ → ℝ} (hq : ∀ h, 0 < q h) {d : κ → ℕ} (hd : ∀ h, 0 < d h)
    {D : ℝ} (hdq : ∀ h, D ≤ (d h : ℝ) * q h)
    (hdq' : ∀ h, ((d h : ℝ)) * q h ≤ D + q h) {J : κ → ℕ} (hJ : ∀ h, J h ≤ d h) (a : ℝ) :
    a * ∑ h, (J h : ℝ) * q h
      ≤ a * (D * ∑ h, (J h : ℝ) / (d h : ℝ)) + |a| * ∑ h, q h := by
  have hdpos : ∀ h, (0 : ℝ) < (d h : ℝ) := fun h ↦ by exact_mod_cast hd h
  have hratio0 : ∀ h, (0 : ℝ) ≤ (J h : ℝ) / (d h : ℝ) := fun h ↦
    div_nonneg (Nat.cast_nonneg _) (hdpos h).le
  have hratio1 : ∀ h, (J h : ℝ) / (d h : ℝ) ≤ 1 := fun h ↦
    (div_le_one (hdpos h)).mpr (by exact_mod_cast hJ h)
  have hsplit : ∀ h, ((J h : ℝ) / (d h : ℝ)) * ((d h : ℝ) * q h) = (J h : ℝ) * q h := fun h ↦ by
    have hr : ((J h : ℝ) / (d h : ℝ)) * ((d h : ℝ) * q h)
        = (J h : ℝ) * q h * ((d h : ℝ) / (d h : ℝ)) := by ring
    rw [hr, div_self (hdpos h).ne', mul_one]
  have hlow : D * ∑ h, (J h : ℝ) / (d h : ℝ) ≤ ∑ h, (J h : ℝ) * q h := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    rw [← hsplit h, mul_comm D]
    exact mul_le_mul_of_nonneg_left (hdq h) (hratio0 h)
  have hhigh : ∑ h, (J h : ℝ) * q h ≤ D * ∑ h, (J h : ℝ) / (d h : ℝ) + ∑ h, q h := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    rw [← hsplit h]
    calc ((J h : ℝ) / (d h : ℝ)) * ((d h : ℝ) * q h)
        ≤ ((J h : ℝ) / (d h : ℝ)) * (D + q h) :=
          mul_le_mul_of_nonneg_left (hdq' h) (hratio0 h)
      _ = D * ((J h : ℝ) / (d h : ℝ)) + ((J h : ℝ) / (d h : ℝ)) * q h := by ring
      _ ≤ D * ((J h : ℝ) / (d h : ℝ)) + q h := by
          nlinarith [mul_le_mul_of_nonneg_right (hratio1 h) (hq h).le]
  have hqsum : (0 : ℝ) ≤ ∑ h, q h := Finset.sum_nonneg fun h _ ↦ (hq h).le
  rcases le_or_gt 0 a with ha | ha
  · rw [abs_of_nonneg ha]
    nlinarith [mul_le_mul_of_nonneg_left hhigh ha]
  · rw [abs_of_neg ha]
    nlinarith [mul_le_mul_of_nonpos_left hlow ha.le]

/-- **The two-sided pattern as a linear bound**: if every `ρ j` lies within `Δ` of `mean`, then
`∑ j, c j * ρ j ≤ mean * ∑ j, c j + Δ * ∑ j, |c j|`. This is how Bombieri–Gubler read Layer 5.2's
pattern; a caller who knows more about the `ρ j` (their sum, say) can do better. -/
theorem sum_mul_le_of_abs_sub_le {c ρ : ι → ℝ} {Δ mean : ℝ} (h : ∀ j, |ρ j - mean| ≤ Δ) :
    ∑ j, c j * ρ j ≤ mean * ∑ j, c j + Δ * ∑ j, |c j| := by
  have hj : ∀ j, c j * ρ j ≤ c j * mean + |c j| * Δ := by
    intro j
    have hd1 : c j * (ρ j - mean) ≤ |c j| * Δ := by
      calc c j * (ρ j - mean) ≤ |c j * (ρ j - mean)| := le_abs_self _
        _ = |c j| * |ρ j - mean| := abs_mul _ _
        _ ≤ |c j| * Δ := mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)
    nlinarith [hd1]
  calc ∑ j, c j * ρ j ≤ ∑ j, (c j * mean + |c j| * Δ) := Finset.sum_le_sum fun j _ ↦ hj j
    _ = mean * ∑ j, c j + Δ * ∑ j, |c j| := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        ring

/-- **The monomial of the expansion at a point of the domains.** -/
theorem prod_pow_apply_le (v : AbsoluteValue K ℝ) {Z : ℝ} (hZ : 1 ≤ Z)
    {c : ι → ℝ} {q : κ → ℝ} (hq : ∀ h, 0 < q h) {d : κ → ℕ} (hd : ∀ h, 0 < d h)
    {D : ℝ} (hD : 0 ≤ D) (hdq : ∀ h, D ≤ (d h : ℝ) * q h)
    (hdq' : ∀ h, ((d h : ℝ)) * q h ≤ D + q h)
    {w : κ × ι → K} (hw : ∀ p : κ × ι, v (w p) ≤ Z * Real.exp (c p.2 * q p.1))
    {J : κ × ι →₀ ℕ} (hJ : ∀ h, ∑ j, J (h, j) ≤ d h)
    {G : ℝ} (hJc : ∑ j, c j * ∑ h, (J (h, j) : ℝ) / (d h : ℝ) ≤ G) :
    ∏ p, v (w p) ^ J p
      ≤ Z ^ (∑ h, d h) * Real.exp (D * G + (∑ h, q h) * ∑ j, |c j|) := by
  have hZ0 : (0 : ℝ) < Z := lt_of_lt_of_le zero_lt_one hZ
  have h1 : ∏ p, v (w p) ^ J p ≤ ∏ p : κ × ι, (Z * Real.exp (c p.2 * q p.1)) ^ J p :=
    Finset.prod_le_prod₀ (fun p _ ↦ pow_nonneg (v.nonneg _) _)
      (fun p _ ↦ pow_le_pow_left₀ (v.nonneg _) (hw p) _)
  have h2 : ∏ p : κ × ι, (Z * Real.exp (c p.2 * q p.1)) ^ J p
      = Z ^ (∑ p : κ × ι, J p) * Real.exp (∑ p : κ × ι, c p.2 * q p.1 * (J p : ℝ)) := by
    rw [Finset.prod_congr rfl (fun p (_ : p ∈ (univ : Finset (κ × ι))) ↦ mul_pow Z _ (J p)),
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Real.exp_sum]
    refine congrArg (fun r ↦ Z ^ (∑ p : κ × ι, J p) * r) (Finset.prod_congr rfl fun p _ ↦ ?_)
    rw [← Real.exp_nat_mul]
    ring_nf
  have h3 : ∑ p : κ × ι, (J p) ≤ ∑ h, d h := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun h _ ↦ hJ h
  have h5 : ∑ p : κ × ι, c p.2 * q p.1 * (J p : ℝ)
      = ∑ j, c j * ∑ h, (J (h, j) : ℝ) * q h := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ ↦ by ring
  have hterm : ∀ j, c j * ∑ h, (J (h, j) : ℝ) * q h
      ≤ c j * (D * ∑ h, (J (h, j) : ℝ) / (d h : ℝ)) + |c j| * ∑ h, q h := fun j ↦
    abs_sum_mul_sub_le hq hd hdq hdq' (J := fun h ↦ J (h, j))
      (fun h ↦ le_trans (Finset.single_le_sum (f := fun j' ↦ J (h, j'))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)) (hJ h)) (c j)
  have h6 : ∑ j, c j * ∑ h, (J (h, j) : ℝ) * q h
      ≤ D * G + (∑ h, q h) * ∑ j, |c j| := by
    calc ∑ j, c j * ∑ h, (J (h, j) : ℝ) * q h
        ≤ ∑ j, (c j * (D * ∑ h, (J (h, j) : ℝ) / (d h : ℝ)) + |c j| * ∑ h, q h) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = D * ∑ j, c j * (∑ h, (J (h, j) : ℝ) / (d h : ℝ)) + (∑ h, q h) * ∑ j, |c j| := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun j _ ↦ by ring
          · exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ D * G + (∑ h, q h) * ∑ j, |c j| := by
          have hsum := mul_le_mul_of_nonneg_left hJc hD
          linarith
  refine le_trans h1 (le_trans (le_of_eq h2) ?_)
  refine mul_le_mul (pow_le_pow_right₀ hZ h3) ?_ (Real.exp_nonneg _)
    (pow_nonneg hZ0.le _)
  rw [Real.exp_le_exp, h5]
  exact h6

end Pattern


/-! ### The expansion in the coordinates of the forms -/

section Expansion

variable {K κ ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Nonempty ι]

omit [DecidableEq κ] in
/-- **The value at the small point, expanded in the coordinates of the forms.** -/
theorem apply_eval_le_expansion (v : AbsoluteValue K ℝ) {A M : Matrix ι ι K} (hMA : M * A = 1)
    {T : MvPolynomial (κ × ι) K} {X : κ × ι → K}
    {Z : ℝ} (hZ : 1 ≤ Z) {c : ι → ℝ} {q : κ → ℝ} (hq : ∀ h, 0 < q h)
    {d : κ → ℕ} (hd : ∀ h, 0 < d h) {D : ℝ} (hD : 0 ≤ D)
    (hdq : ∀ h, D ≤ (d h : ℝ) * q h) (hdq' : ∀ h, ((d h : ℝ)) * q h ≤ D + q h)
    (hX : ∀ (h : κ) (j : ι), v (∑ i, A j i * X (h, i)) ≤ Z * Real.exp (c j * q h))
    {G : ℝ}
    (hJdeg : ∀ J ∈ (blockSubst M T).support, ∀ h, ∑ j, J (h, j) ≤ d h)
    (hJc : ∀ J ∈ (blockSubst M T).support,
      ∑ j, c j * ∑ h, (J (h, j) : ℝ) / (d h : ℝ) ≤ G)
    (hTsupp : ∀ ν ∈ T.support, ∑ t, ν t ≤ ∑ h, d h)
    {N : ℝ} (hN : (#(blockSubst M T).support : ℝ) ≤ N) :
    v (eval X T)
      ≤ N * ((#T.support : ℝ) * ((⨆ ν, v (T.coeff ν))
          * ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1)) ^ (∑ h, d h)))
        * (Z ^ (∑ h, d h) * Real.exp (D * G + (∑ h, q h) * ∑ j, |c j|)) := by
  have hZ0 : (0 : ℝ) < Z := lt_of_lt_of_le zero_lt_one hZ
  set w : κ × ι → K := fun p ↦ ∑ i, A p.2 i * X (p.1, i) with hwdef
  set Gb : ℝ := Z ^ (∑ h, d h) * Real.exp (D * G + (∑ h, q h) * ∑ j, |c j|) with hGdef
  have hG0 : 0 ≤ Gb := by
    rw [hGdef]
    positivity
  have hsupp : ∀ J ∈ (blockSubst M T).support, ∏ p, v (w p) ^ J p ≤ Gb := by
    intro J hJ
    exact prod_pow_apply_le v hZ hq hd hD hdq hdq' (fun p ↦ hX p.1 p.2) (hJdeg J hJ) (hJc J hJ)
  have hmain := apply_eval_le_of_forall_support v (P := blockSubst M T) w hG0 hsupp hN
  rw [eval_eq_eval_blockSubst hMA X T]
  refine le_trans hmain ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (le_trans (by positivity) hN))
    hG0
  exact iSup_coeff_blockSubst_le v M hTsupp

omit [DecidableEq κ] [Nonempty ι] in
/-- **The value at the small point, at a nonarchimedean absolute value of `S`.** -/
theorem apply_eval_le_expansion_of_isNonarchimedean {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) {A M : Matrix ι ι K} (hMA : M * A = 1)
    {T : MvPolynomial (κ × ι) K} {X : κ × ι → K}
    {Z : ℝ} (hZ : 1 ≤ Z) {c : ι → ℝ} {q : κ → ℝ} (hq : ∀ h, 0 < q h)
    {d : κ → ℕ} (hd : ∀ h, 0 < d h) {D : ℝ} (hD : 0 ≤ D)
    (hdq : ∀ h, D ≤ (d h : ℝ) * q h) (hdq' : ∀ h, ((d h : ℝ)) * q h ≤ D + q h)
    (hX : ∀ (h : κ) (j : ι), v (∑ i, A j i * X (h, i)) ≤ Z * Real.exp (c j * q h))
    {G : ℝ}
    (hJdeg : ∀ J ∈ (blockSubst M T).support, ∀ h, ∑ j, J (h, j) ≤ d h)
    (hJc : ∀ J ∈ (blockSubst M T).support,
      ∑ j, c j * ∑ h, (J (h, j) : ℝ) / (d h : ℝ) ≤ G)
    (hTsupp : ∀ ν ∈ T.support, ∑ t, ν t ≤ ∑ h, d h) :
    v (eval X T)
      ≤ (⨆ ν, v (T.coeff ν)) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1) ^ (∑ h, d h)
        * (Z ^ (∑ h, d h) * Real.exp (D * G + (∑ h, q h) * ∑ j, |c j|)) := by
  have hZ0 : (0 : ℝ) < Z := lt_of_lt_of_le zero_lt_one hZ
  set w : κ × ι → K := fun p ↦ ∑ i, A p.2 i * X (p.1, i) with hwdef
  set Gb : ℝ := Z ^ (∑ h, d h) * Real.exp (D * G + (∑ h, q h) * ∑ j, |c j|) with hGdef
  have hG0 : 0 ≤ Gb := by
    rw [hGdef]
    positivity
  have hsupp : ∀ J ∈ (blockSubst M T).support, ∏ p, v (w p) ^ J p ≤ Gb := by
    intro J hJ
    exact prod_pow_apply_le v hZ hq hd hD hdq hdq' (fun p ↦ hX p.1 p.2) (hJdeg J hJ) (hJc J hJ)
  have hmain :=
    apply_eval_le_of_forall_support_of_isNonarchimedean hv (P := blockSubst M T) w hG0 hsupp
  rw [eval_eq_eval_blockSubst hMA X T]
  refine le_trans hmain ?_
  exact mul_le_mul_of_nonneg_right (iSup_coeff_blockSubst_le_of_isNonarchimedean hv M hTsupp) hG0

end Expansion

/-! ### The value of the derivative at the small point -/

section Place

variable {K : Type*} [Field K] {κ ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] [Nonempty ι]

omit [DecidableEq ι] [DecidableEq κ] [Nonempty ι] in
/-- The total degree of a multihomogeneous polynomial is the sum of the block degrees. -/
theorem IsMultiHomogeneous.totalDegree_le {d : κ → ℕ} {P : MvPolynomial (κ × ι) K}
    (hP : IsMultiHomogeneous d P) : P.totalDegree ≤ ∑ h, d h := by
  refine Finset.sup_le fun ν hν ↦ ?_
  rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
  exact le_of_eq (Finset.sum_congr rfl fun h _ ↦ hP (mem_support_iff.mp hν) h)

omit [DecidableEq ι] [DecidableEq κ] [Nonempty ι] in
/-- A multihomogeneous polynomial has partial degrees at most the block degrees. -/
theorem IsMultiHomogeneous.card_support_le {d : κ → ℕ} {P : MvPolynomial (κ × ι) K}
    (hP : IsMultiHomogeneous d P) : #P.support ≤ ∏ p : κ × ι, (d p.1 + 1) :=
  MvPolynomial.card_support_le fun p ↦ hP.degreeOf_le p.1 p.2

variable {ρ : Type*} [Fintype ρ] [Nonempty ρ]

omit [DecidableEq κ] in
/-- **The value of the derivative at the small point, at an absolute value of `S`.** -/
theorem apply_eval_hasseDeriv_le_place (v : AbsoluteValue K ℝ) {A M : Matrix ι ι K}
    (hMA : M * A = 1) {d : κ → ℕ} (hd : ∀ h, 0 < d h) {P : MvPolynomial (κ × ι) K}
    (hP : IsMultiHomogeneous d P) (I : κ × ι →₀ ℕ) {X : κ × ι → K}
    {Pb : ℝ} (hPb : 1 ≤ Pb) (hW : (⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1 ≤ Pb)
    {cc : ι → ℝ} {q : κ → ℝ} (hq : ∀ h, 0 < q h) {D : ℝ} (hD : 0 ≤ D)
    (hdq : ∀ h, D ≤ (d h : ℝ) * q h) (hdq' : ∀ h, ((d h : ℝ)) * q h ≤ D + q h)
    (hX : ∀ (h : κ) (j : ι), v (∑ i, A j i * X (h, i))
      ≤ (Fintype.card ρ : ℝ) * Pb * Real.exp (cc j * q h))
    {G : ℝ}
    (hJc : ∀ J ∈ (blockSubst M (hasseDeriv I P)).support,
      ∑ j, cc j * ∑ h, (J (h, j) : ℝ) / (d h : ℝ) ≤ G) :
    v (eval X (hasseDeriv I P))
      ≤ ((∏ p : κ × ι, ((d p.1 : ℝ) + 1)) ^ 2
          * (2 * Fintype.card ι * Fintype.card ρ : ℝ) ^ (∑ h, d h))
        * (⨆ ν, v (P.coeff ν))
        * (Pb ^ (2 * ∑ h, d h)
          * Real.exp (D * G + (∑ h, q h) * ∑ j, |cc j|)) := by
  classical
  set Dsum := ∑ h, d h with hDsum
  set T := hasseDeriv I P with hTdef
  set Nbox : ℝ := ∏ p : κ × ι, ((d p.1 : ℝ) + 1) with hNbox
  have hPb0 : (0 : ℝ) < Pb := lt_of_lt_of_le zero_lt_one hPb
  have hcardι : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hT : IsMultiHomogeneous (fun h ↦ d h - ∑ i, I (h, i)) T := hP.hasseDeriv I
  have hTle : ∀ h, d h - ∑ i, I (h, i) ≤ d h := fun h ↦ Nat.sub_le _ _
  have hTsupp : ∀ ν ∈ T.support, ∑ t, ν t ≤ Dsum := by
    intro ν hν
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun h _ ↦
      le_trans (le_of_eq (hT (mem_support_iff.mp hν) h)) (hTle h)
  have hJdeg : ∀ J ∈ (blockSubst M T).support, ∀ h, ∑ j, J (h, j) ≤ d h := by
    intro J hJ h
    exact le_trans (le_of_eq ((hT.blockSubst M) (mem_support_iff.mp hJ) h)) (hTle h)
  have hNbox0 : (1 : ℝ) ≤ Nbox := by
    rw [hNbox]
    refine Finset.one_le_prod₀ fun p _ ↦ ?_
    have : (0 : ℝ) ≤ (d p.1 : ℝ) := Nat.cast_nonneg _
    linarith
  have hnat : ∀ Pq : MvPolynomial (κ × ι) K,
      IsMultiHomogeneous (fun h ↦ d h - ∑ i, I (h, i)) Pq → (#Pq.support : ℝ) ≤ Nbox := by
    intro Pq hPq
    have h0 : #Pq.support ≤ ∏ p : κ × ι, (d p.1 + 1) :=
      le_trans hPq.card_support_le (Finset.prod_le_prod fun p _ ↦ by omega)
    have h1 : (#Pq.support : ℝ) ≤ ((∏ p : κ × ι, (d p.1 + 1) : ℕ) : ℝ) := by exact_mod_cast h0
    refine le_trans h1 (le_of_eq ?_)
    rw [hNbox, Nat.cast_prod]
    exact Finset.prod_congr rfl fun p _ ↦ by push_cast; ring
  have hN : (#(blockSubst M T).support : ℝ) ≤ Nbox := hnat _ (hT.blockSubst M)
  have hNT : (#T.support : ℝ) ≤ Nbox := hnat _ hT
  have hcardρ : (1 : ℝ) ≤ (Fintype.card ρ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hZ : (1 : ℝ) ≤ (Fintype.card ρ : ℝ) * Pb := by nlinarith
  have hmain := apply_eval_le_expansion v hMA hZ hq hd hD hdq hdq' hX hJdeg hJc hTsupp hN
  refine le_trans hmain ?_
  set S : ℝ := ⨆ ν, v (P.coeff ν) with hS
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun _ ↦ v.nonneg _
  set gain : ℝ := Real.exp (D * G + (∑ h, q h) * ∑ j, |cc j|)
    with hgain
  have hgain0 : 0 ≤ gain := Real.exp_nonneg _
  have hW0 : (0 : ℝ) ≤ (⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1 := le_trans zero_le_one le_sup_right
  have hSupT : (⨆ ν, v (T.coeff ν)) ≤ 2 ^ Dsum * S := by
    refine le_trans (iSup_coeff_hasseDeriv_le v I P) ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hP.totalDegree_le) hS0
  have hcard0 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := by positivity
  have hc1 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1) :=
    mul_nonneg hcard0 hW0
  have hpow : ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1)) ^ Dsum
      ≤ ((Fintype.card ι : ℝ) * Pb) ^ Dsum :=
    pow_le_pow_left₀ hc1 (mul_le_mul_of_nonneg_left hW hcard0) _
  have hbc : (⨆ ν, v (T.coeff ν))
        * ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1)) ^ Dsum
      ≤ (2 ^ Dsum * S) * ((Fintype.card ι : ℝ) * Pb) ^ Dsum :=
    mul_le_mul hSupT hpow (pow_nonneg hc1 _) (by positivity)
  have habc : (#T.support : ℝ)
        * ((⨆ ν, v (T.coeff ν))
          * ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1)) ^ Dsum)
      ≤ Nbox * ((2 ^ Dsum * S) * ((Fintype.card ι : ℝ) * Pb) ^ Dsum) :=
    mul_le_mul hNT hbc
      (mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (pow_nonneg hc1 _))
      (le_trans zero_le_one hNbox0)
  have hstep : Nbox * ((#T.support : ℝ) * ((⨆ ν, v (T.coeff ν))
        * ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1)) ^ Dsum))
      * (((Fintype.card ρ : ℝ) * Pb) ^ Dsum * gain)
      ≤ Nbox * (Nbox * ((2 ^ Dsum * S) * ((Fintype.card ι : ℝ) * Pb) ^ Dsum))
        * (((Fintype.card ρ : ℝ) * Pb) ^ Dsum * gain) := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habc ?_) ?_
    · linarith
    · positivity
  refine le_trans hstep (le_of_eq ?_)
  rw [mul_pow ((Fintype.card ι : ℝ)) Pb, mul_pow ((Fintype.card ρ : ℝ)) Pb,
    mul_pow (2 * (Fintype.card ι : ℝ)) ((Fintype.card ρ : ℝ)),
    mul_pow (2 : ℝ) ((Fintype.card ι : ℝ)), Nat.two_mul, pow_add]
  ring

omit [DecidableEq κ] [Nonempty ι] [Nonempty ρ] in
/-- **The value of the derivative at the small point, at a nonarchimedean absolute value of
`S`.** -/
theorem apply_eval_hasseDeriv_le_place_of_isNonarchimedean {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) {A M : Matrix ι ι K}
    (hMA : M * A = 1) {d : κ → ℕ} (hd : ∀ h, 0 < d h) {P : MvPolynomial (κ × ι) K}
    (hP : IsMultiHomogeneous d P) (I : κ × ι →₀ ℕ) {X : κ × ι → K}
    {Pb : ℝ} (hPb : 1 ≤ Pb) (hW : (⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1 ≤ Pb)
    {cc : ι → ℝ} {q : κ → ℝ} (hq : ∀ h, 0 < q h) {D : ℝ} (hD : 0 ≤ D)
    (hdq : ∀ h, D ≤ (d h : ℝ) * q h) (hdq' : ∀ h, ((d h : ℝ)) * q h ≤ D + q h)
    (hX : ∀ (h : κ) (j : ι), v (∑ i, A j i * X (h, i)) ≤ Pb * Real.exp (cc j * q h))
    {G : ℝ}
    (hJc : ∀ J ∈ (blockSubst M (hasseDeriv I P)).support,
      ∑ j, cc j * ∑ h, (J (h, j) : ℝ) / (d h : ℝ) ≤ G) :
    v (eval X (hasseDeriv I P))
      ≤ (⨆ ν, v (P.coeff ν))
        * (Pb ^ (2 * ∑ h, d h)
          * Real.exp (D * G + (∑ h, q h) * ∑ j, |cc j|)) := by
  classical
  set Dsum := ∑ h, d h with hDsum
  set T := hasseDeriv I P with hTdef
  have hPb0 : (0 : ℝ) < Pb := lt_of_lt_of_le zero_lt_one hPb
  have hT : IsMultiHomogeneous (fun h ↦ d h - ∑ i, I (h, i)) T := hP.hasseDeriv I
  have hTle : ∀ h, d h - ∑ i, I (h, i) ≤ d h := fun h ↦ Nat.sub_le _ _
  have hTsupp : ∀ ν ∈ T.support, ∑ t, ν t ≤ Dsum := by
    intro ν hν
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun h _ ↦
      le_trans (le_of_eq (hT (mem_support_iff.mp hν) h)) (hTle h)
  have hJdeg : ∀ J ∈ (blockSubst M T).support, ∀ h, ∑ j, J (h, j) ≤ d h := by
    intro J hJ h
    exact le_trans (le_of_eq ((hT.blockSubst M) (mem_support_iff.mp hJ) h)) (hTle h)
  have hmain := apply_eval_le_expansion_of_isNonarchimedean hv hMA hPb hq hd hD hdq hdq' hX
    hJdeg hJc hTsupp
  refine le_trans hmain ?_
  set S : ℝ := ⨆ ν, v (P.coeff ν) with hS
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun _ ↦ v.nonneg _
  set gain : ℝ := Real.exp (D * G + (∑ h, q h) * ∑ j, |cc j|)
    with hgain
  have hgain0 : 0 ≤ gain := Real.exp_nonneg _
  have hW0 : (0 : ℝ) ≤ (⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1 := le_trans zero_le_one le_sup_right
  have hSupT : (⨆ ν, v (T.coeff ν)) ≤ S := iSup_coeff_hasseDeriv_le_of_isNonarchimedean hv I P
  have hpow : ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1) ^ Dsum ≤ Pb ^ Dsum :=
    pow_le_pow_left₀ hW0 hW _
  have hstep : (⨆ ν, v (T.coeff ν)) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1) ^ Dsum
      * (Pb ^ Dsum * gain) ≤ S * Pb ^ Dsum * (Pb ^ Dsum * gain) := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul hSupT hpow (pow_nonneg hW0 _) hS0) ?_
    positivity
  refine le_trans hstep (le_of_eq ?_)
  rw [Nat.two_mul, pow_add]
  ring

omit [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty ρ] in
/-- **The value of the derivative at the small point, at a place outside `S`**, where the point
is integral. -/
theorem apply_eval_hasseDeriv_le_of_isNonarchimedean {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) {d : κ → ℕ} {P : MvPolynomial (κ × ι) K}
    (hP : IsMultiHomogeneous d P) (I : κ × ι →₀ ℕ) {X : κ × ι → K}
    {Pb : ℝ} (hPb : 1 ≤ Pb) (hXle : ∀ p, v (X p) ≤ Pb) :
    v (eval X (hasseDeriv I P)) ≤ (⨆ ν, v (P.coeff ν)) * Pb ^ (2 * ∑ h, d h) := by
  classical
  set Dsum := ∑ h, d h with hDsum
  set T := hasseDeriv I P with hTdef
  have hPb0 : (0 : ℝ) < Pb := lt_of_lt_of_le zero_lt_one hPb
  have hT : IsMultiHomogeneous (fun h ↦ d h - ∑ i, I (h, i)) T := hP.hasseDeriv I
  have hTle : ∀ h, d h - ∑ i, I (h, i) ≤ d h := fun h ↦ Nat.sub_le _ _
  have hTsupp : ∀ ν ∈ T.support, ∑ t, ν t ≤ Dsum := by
    intro ν hν
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun h _ ↦
      le_trans (le_of_eq (hT (mem_support_iff.mp hν) h)) (hTle h)
  have hsupp : ∀ ν ∈ T.support, ∏ p, v (X p) ^ ν p ≤ Pb ^ Dsum := by
    intro ν hν
    calc ∏ p, v (X p) ^ ν p ≤ ∏ p : κ × ι, Pb ^ ν p :=
          Finset.prod_le_prod₀ (fun p _ ↦ pow_nonneg (v.nonneg _) _)
            (fun p _ ↦ pow_le_pow_left₀ (v.nonneg _) (hXle p) _)
      _ = Pb ^ (∑ p : κ × ι, ν p) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ Pb ^ Dsum := pow_le_pow_right₀ hPb (hTsupp ν hν)
  have hmain := apply_eval_le_of_forall_support_of_isNonarchimedean hv (P := T) X
    (pow_nonneg hPb0.le _) hsupp
  refine le_trans hmain ?_
  set S : ℝ := ⨆ ν, v (P.coeff ν) with hS
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hSupT : (⨆ ν, v (T.coeff ν)) ≤ S := iSup_coeff_hasseDeriv_le_of_isNonarchimedean hv I P
  calc (⨆ ν, v (T.coeff ν)) * Pb ^ Dsum ≤ S * Pb ^ Dsum :=
        mul_le_mul_of_nonneg_right hSupT (pow_nonneg hPb0.le _)
    _ ≤ S * Pb ^ (2 * Dsum) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hPb (by omega)) hS0



end Place

end MvPolynomial

end

end

end Upstream122

-- Upstream file DiophantineApproximation/SubspaceKeyInequality.lean
section Upstream123
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# Step VI: the product formula against the local bounds

This file carries out Bombieri–Gubler's 7.5.26, the last step of the proof of Theorem 7.5.13.
The data are a multihomogeneous auxiliary polynomial `P` of multidegree `d` (Layer 5.2), a Hasse
derivative `∂_I P` that does not vanish at the point

```text
X (h, i) = ∑ l, z h l * y h l i,        |z h l| ≤ B,   y h l ∈ Π(Q h)
```

(Layer 5.5), and the vanishing pattern of Layer 5.2, which says that the coefficients of
`∂_I P` in the coordinates of the forms at a place of `S` survive only at orders `J` with
`∑ h, J (h, j) / d h` within `Δ` of a common value. Multiplying the local bounds of
`DiophantineApproximation/SubspaceValueBound.lean` by the product formula gives

```text
0 ≤ tw · log C + h(P) + 2 |d| · H(β) + D · (mean · w(c) + Δ · w(|c|)) + (∑ h, log (Q h)) · w(|c|),
```

where `w(c)` is the weight of the system of exponents and `w(|c|)` the weight of its absolute
values. The first three terms are `O(|d|)` and `O(∑ h, log (d h + 1))`; the fourth carries the
negative weight, which is what produces the contradiction once `D` is large.

## Main definitions

* `NumberField.formMatrix`: the matrix of a system of linear forms, whose rows are the values of
  the forms at the standard basis.
* `NumberField.sPlace`: the places of `S`, as one index type — every infinite place and the
  chosen finite ones.
* `NumberField.refFamily`: **the reference family charged by the product formula**: the entries of
  the inverse matrices of the systems of forms at the places of `S`, and the integers of the grid.
* `NumberField.approxAbsWeight`: the weight of the *absolute values* of a system of exponents.
* `NumberField.rowDev`, `NumberField.approxDevWeight`: **the deviation of a row of exponents**,
  `2 (#ι · max c - ∑ c) + max (-max c) 0`, and its weight over the places of `S`: what Layer 5.2's
  pattern costs once the sum of the ratios is pinned by the multidegree. It is at most
  Bombieri–Gubler's `2 (#ι - 1) ∑ |c|` (`NumberField.rowDev_le`, `NumberField.approxDevWeight_le`).

## Main results

* `Height.le_prod_max_one` and `Height.iSup_sup_one_le_prod_max_one`: a member, or the largest
  member, of a finite family is at most the product of the truncated local factors.
* `AbsoluteValue.apply_dual_sum_smul_le` and its nonarchimedean companion: the value of a form at
  a small integral combination.
* `NumberField.sum_formMatrix_mul`: the matrix of a system of forms computes the forms.
* `NumberField.subspace_key_inequality_of_sum_le`: **Step VI** with the pattern as one linear
  bound `∑ j, c v j * ρ j ≤ G v` per place, `D · w(G)` in place of `D · (mean · w(c) + Δ · w(|c|))`.
* `NumberField.subspace_key_inequality`: **Step VI**, the displayed inequality.

## Implementation notes

⚠ **The reference family is what keeps the constants global.** The local bound at a place of `S`
contains the largest entry of the inverse matrix there, and the local bound at every place
contains the size of the grid integers. Neither product over `S` alone is a height, so both are
charged through the `β` slot of `NumberField.one_le_of_forall_apply_le`, whose conclusion is a
product over *all* places. The exponent is `2 |d|` and not `|d|` because the two factors are
bounded by the same product.

⚠ **`S` contains every archimedean place, and that is used.** Away from `S` the bound has no
constant at all, and the point is integral there only because the coordinates of the `y h l` are;
at an archimedean place outside `S` neither would hold. This is the book's standing hypothesis on
`S`, and here it is the choice `Sinf = univ`.

⚠ **The weight of the absolute values is a second invariant of the system.** The book absorbs it
into its `O(m η D)` and `O(log (1/η) D / log Q₁)`; it is kept explicit here because it is what
the caller has to make small against `ε`, by choosing `η`, and because it is the only place where
the *size* of the exponents — as opposed to their sum — enters the proof.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
7.5.26.

[Ste26] R. Stephan, *Line counts and a census for the exceptions to `‖(3/2)^n‖ ≥ (3/4)^n`, with an
application to Waring's problem*, preprint (2026), doi:10.13140/RG.2.2.15019.20008,
§7.3, item (c): the pattern read per place, with the deviation weight `approxDevWeight`.

This is part of Layer 5.6 of the `DiophantineApproximation` roadmap.
-/

section

open Finset Module

noncomputable section

namespace Height

variable {K : Type*} [Field K]

/-- Every member of a finite family is at most the product of the truncated local factors. -/
theorem one_le_prod_max_one' {Θ : Type*} (v : AbsoluteValue K ℝ) (β : Θ → K)
    (s : Finset Θ) : (1 : ℝ) ≤ ∏ θ' ∈ s, max (v (β θ')) 1 := by
  calc (1 : ℝ) = ∏ _θ' ∈ s, (1 : ℝ) := Finset.prod_const_one.symm
    _ ≤ ∏ θ' ∈ s, max (v (β θ')) 1 :=
        Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_max_right _ _)

theorem le_prod_max_one {Θ : Type*} [Fintype Θ] (v : AbsoluteValue K ℝ) (β : Θ → K) (θ : Θ) :
    max (v (β θ)) 1 ≤ ∏ θ', max (v (β θ')) 1 := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ θ)]
  exact le_mul_of_one_le_right (le_trans zero_le_one (le_max_right _ _))
    (one_le_prod_max_one' v β _)

/-- One factor at a time: the local factor of a member is at most the product. -/
theorem apply_le_prod_max_one {Θ : Type*} [Fintype Θ] (v : AbsoluteValue K ℝ) (β : Θ → K)
    (θ : Θ) : v (β θ) ≤ ∏ θ', max (v (β θ')) 1 :=
  le_trans (le_max_left _ _) (le_prod_max_one v β θ)

/-- The product of the truncated local factors is at least `1`. -/
theorem one_le_prod_max_one {Θ : Type*} [Fintype Θ] (v : AbsoluteValue K ℝ) (β : Θ → K) :
    (1 : ℝ) ≤ ∏ θ', max (v (β θ')) 1 :=
  one_le_prod_max_one' v β _

/-- The largest local factor of a family indexed by a subfamily of `β`. -/
theorem iSup_sup_one_le_prod_max_one {Θ σ : Type*} [Fintype Θ]
    (v : AbsoluteValue K ℝ) (β : Θ → K) (g : σ → Θ) (x : σ → K) (hx : ∀ s, x s = β (g s)) :
    (⨆ s, v (x s)) ⊔ 1 ≤ ∏ θ', max (v (β θ')) 1 := by
  refine sup_le (Real.iSup_le (fun s ↦ ?_) (le_trans zero_le_one (one_le_prod_max_one v β)))
    (one_le_prod_max_one v β)
  rw [hx s]
  exact apply_le_prod_max_one v β (g s)

end Height

namespace AbsoluteValue

variable {K : Type*} [Field K] {ι : Type*}

/-- **The value of a form at a small combination of points of the domain.** -/
theorem apply_dual_sum_smul_le {ρ : Type*} [Fintype ρ] (v : AbsoluteValue K ℝ)
    (l : Module.Dual K (ι → K)) (y : ρ → ι → K) (z : ρ → K) {Zb G : ℝ}
    (hZb : 0 ≤ Zb) (hz : ∀ r, v (z r) ≤ Zb) (hy : ∀ r, v (l (y r)) ≤ G) :
    v (l (∑ r, z r • y r)) ≤ (Fintype.card ρ : ℝ) * (Zb * G) := by
  rw [map_sum]
  refine le_trans (v.sum_le _ _) ?_
  calc ∑ r, v (l (z r • y r)) ≤ ∑ _r : ρ, Zb * G := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [map_smul, smul_eq_mul, map_mul]
        exact mul_le_mul (hz r) (hy r) (v.nonneg _) hZb
    _ = (Fintype.card ρ : ℝ) * (Zb * G) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

/-- **The same at a nonarchimedean absolute value**, with no cardinality factor. -/
theorem apply_dual_sum_smul_le_of_isNonarchimedean {ρ : Type*} [Fintype ρ]
    {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (l : Module.Dual K (ι → K)) (y : ρ → ι → K) (z : ρ → K) {Zb G : ℝ}
    (hZb : 0 ≤ Zb) (hG : 0 ≤ G) (hz : ∀ r, v (z r) ≤ Zb) (hy : ∀ r, v (l (y r)) ≤ G) :
    v (l (∑ r, z r • y r)) ≤ Zb * G := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · rw [Finset.univ_eq_empty, Finset.sum_empty, map_zero, AbsoluteValue.map_zero]
    exact mul_nonneg hZb hG
  rw [map_sum]
  obtain ⟨r, _, hle⟩ :=
    hv.finset_image_add_of_nonempty (fun r ↦ l (z r • y r)) Finset.univ_nonempty
  refine le_trans hle ?_
  rw [map_smul, smul_eq_mul, map_mul]
  exact mul_le_mul (hz r) (hy r) (v.nonneg _) hZb

end AbsoluteValue

namespace NumberField

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The matrix of a system of linear forms**: its `(j, i)` entry is the value of the `j`-th
form at the `i`-th standard basis vector. -/
def formMatrix (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (v : AbsoluteValue K ℝ) :
    Matrix ι ι K := LinearMap.toMatrix' (LinearMap.pi (L v))

theorem formMatrix_apply (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (v : AbsoluteValue K ℝ)
    (j i : ι) : formMatrix L v j i = L v j (Pi.single i 1) :=
  LinearMap.toMatrix'_pi_apply _ _ _

/-- **The matrix of a system of forms computes the forms.** -/
theorem sum_formMatrix_mul (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (v : AbsoluteValue K ℝ) (j : ι) (x : ι → K) :
    ∑ i, formMatrix L v j i * x i = L v j x := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : ι → K) := by
    funext i'
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, smul_eq_mul, formMatrix_apply, mul_comm]

/-- **The matrix of an independent system of forms is invertible.** -/
theorem isUnit_det_formMatrix {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {v : AbsoluteValue K ℝ} (hL : LinearIndependent K (L v)) :
    IsUnit (formMatrix L v).det := by
  rw [formMatrix, LinearMap.det_toMatrix']
  exact isUnit_iff_ne_zero.mpr (LinearMap.det_pi_ne_zero hL)

theorem inv_mul_formMatrix {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {v : AbsoluteValue K ℝ} (hL : LinearIndependent K (L v)) :
    (formMatrix L v)⁻¹ * formMatrix L v = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_formMatrix hL)

variable [NumberField K]

/-- **The weight of the absolute values of a system of exponents.** -/
def approxAbsWeight (Sfin : Finset (FinitePlace K)) (c : AbsoluteValue K ℝ → ι → ℝ) : ℝ :=
  ∑ v : InfinitePlace K, (v.mult : ℝ) * ∑ i, |c v.1 i| + ∑ v ∈ Sfin, ∑ i, |c v.1 i|

omit [DecidableEq ι] in
theorem approxAbsWeight_nonneg (Sfin : Finset (FinitePlace K))
    (c : AbsoluteValue K ℝ → ι → ℝ) : 0 ≤ approxAbsWeight Sfin c := by
  refine add_nonneg (Finset.sum_nonneg fun v _ ↦ ?_) (Finset.sum_nonneg fun v _ ↦ ?_)
  · exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  · exact Finset.sum_nonneg fun i _ ↦ abs_nonneg _

/-- **The deviation of a row of exponents**, `2 (#ι · max c - ∑ c) + max (-max c) 0`. At a place
with exponents `c` it is what Layer 5.2's pattern costs against the mean `(m + 1) / #ι · ∑ c`, per
unit of `(m + 1) η`, once the sum of the ratios is pinned by the multidegree
(`NumberField.PenultimateMinimum.sum_mul_le_of_pattern`). It is at most Bombieri–Gubler's charge
`2 (#ι - 1) ∑ |c|` (`NumberField.rowDev_le`). See [Ste26], item (c). -/
def rowDev (c : ι → ℝ) : ℝ :=
  2 * (Fintype.card ι * (⨆ i, c i) - ∑ i, c i) + max (-⨆ i, c i) 0

omit [DecidableEq ι] in
/-- **The deviation is at most Bombieri–Gubler's charge** `2 n ∑ |c|`, `#ι = n + 1`. -/
theorem rowDev_le [Nonempty ι] {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    (c : ι → ℝ) : rowDev c ≤ 2 * n * ∑ i, |c i| := by
  classical
  obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := c)
  have hsum := Finset.add_sum_erase Finset.univ c (Finset.mem_univ k)
  have habs := Finset.add_sum_erase Finset.univ (fun i ↦ |c i|) (Finset.mem_univ k)
  have hneg : ∑ i ∈ Finset.univ.erase k, -c i ≤ ∑ i ∈ Finset.univ.erase k, |c i| :=
    Finset.sum_le_sum fun i _ ↦ neg_le_abs _
  have h0 : 0 ≤ ∑ i ∈ Finset.univ.erase k, |c i| :=
    Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  rw [Finset.sum_neg_distrib] at hneg
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 ≤ ((n : ℝ) - 1) * ∑ i ∈ Finset.univ.erase k, |c i| :=
    mul_nonneg (by linarith) h0
  rw [rowDev, ← hk, hcard, ← hsum, ← habs]
  push_cast
  rcases le_total 0 (c k) with h | h
  · rw [max_eq_right (by linarith), abs_of_nonneg h]
    nlinarith
  · rw [max_eq_left (by linarith), abs_of_nonpos h]
    nlinarith

omit [DecidableEq ι] in
/-- The deviation is positively homogeneous. -/
theorem rowDev_const_mul (c : ι → ℝ) {k : ℝ} (hk : 0 ≤ k) :
    rowDev (fun i ↦ k * c i) = k * rowDev c := by
  rw [rowDev, rowDev, ← Real.mul_iSup_of_nonneg hk, ← Finset.mul_sum]
  have h : max (-(k * ⨆ i, c i)) 0 = k * max (-⨆ i, c i) 0 := by
    rw [mul_max_of_nonneg _ _ hk, mul_zero, mul_neg]
  rw [h]
  ring

/-- **The weight of the deviations of a system of exponents**, `∑_v mult v · rowDev (c v)` over
the places of `S`: the deviation weight of [Ste26], item (c), the second argument of the minimum
in (11) there. -/
def approxDevWeight (Sfin : Finset (FinitePlace K)) (c : AbsoluteValue K ℝ → ι → ℝ) : ℝ :=
  ∑ v : InfinitePlace K, (v.mult : ℝ) * rowDev (c v.1) + ∑ v ∈ Sfin, rowDev (c v.1)

omit [DecidableEq ι] in
/-- **The weight of the deviations is at most Bombieri–Gubler's** `2 n w(|c|)`. -/
theorem approxDevWeight_le [Nonempty ι] {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    (Sfin : Finset (FinitePlace K)) (c : AbsoluteValue K ℝ → ι → ℝ) :
    approxDevWeight Sfin c ≤ 2 * n * approxAbsWeight Sfin c := by
  rw [approxDevWeight, approxAbsWeight, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun v _ ↦ ?_)
    (Finset.sum_le_sum fun v _ ↦ rowDev_le hn hcard _)
  calc (v.mult : ℝ) * rowDev (c v.1) ≤ (v.mult : ℝ) * (2 * n * ∑ i, |c v.1 i|) :=
        mul_le_mul_of_nonneg_left (rowDev_le hn hcard _) (Nat.cast_nonneg _)
    _ = 2 * n * ((v.mult : ℝ) * ∑ i, |c v.1 i|) := by ring


/-- The places of `S`: every infinite place and the chosen finite ones. -/
def sPlace (Sfin : Finset (FinitePlace K)) :
    InfinitePlace K ⊕ ↥Sfin → AbsoluteValue K ℝ :=
  Sum.elim (fun w ↦ w.1) fun w ↦ (w : FinitePlace K).1

/-- **The reference family charged by the product formula**: the entries of the inverse matrices
of the systems of forms at the places of `S`, and the integers of the grid. -/
def refFamily (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (Sfin : Finset (FinitePlace K))
    (B : ℕ) :
    ((InfinitePlace K ⊕ ↥Sfin) × ι × ι) ⊕ ↥(Finset.Icc (-(B : ℤ)) (B : ℤ)) → K :=
  Sum.elim (fun t ↦ (formMatrix L (sPlace Sfin t.1))⁻¹ t.2.1 t.2.2) fun k ↦ ((k : ℤ) : K)

section Point

variable {ρ : Type*} [Fintype ρ]

omit [Fintype ι] [DecidableEq ι] [NumberField K] in
/-- The point of the product, block by block, is a small combination of the given family. -/
theorem funext_point (z : ρ → ℤ) (y : ρ → ι → K) :
    (fun i ↦ ∑ l, (z l : K) * y l i) = ∑ l, (z l : K) • y l := by
  funext i
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ ↦ rfl

omit [NumberField K] in
/-- **The value of a form of `S` at the small point**, archimedean form. -/
theorem apply_form_point_le (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (v : AbsoluteValue K ℝ) {cc : ι → ℝ} {Q : ℝ} (hQ : 0 < Q)
    {y : ρ → ι → K} {z : ρ → ℤ} {Pb : ℝ} (hPb : 1 ≤ Pb)
    (hzPb : ∀ l, v ((z l : K)) ≤ Pb)
    (hyQ : ∀ (l : ρ) (j : ι), v (L v j (y l)) ≤ Q ^ cc j) (j : ι) :
    v (∑ i, formMatrix L v j i * (∑ l, (z l : K) * y l i))
      ≤ (Fintype.card ρ : ℝ) * Pb * Real.exp (cc j * Real.log Q) := by
  rw [sum_formMatrix_mul, funext_point]
  have hexp : Q ^ cc j = Real.exp (cc j * Real.log Q) := by
    rw [Real.rpow_def_of_pos hQ, mul_comm]
  rw [mul_assoc]
  refine le_trans (AbsoluteValue.apply_dual_sum_smul_le v (L v j) y (fun l ↦ ((z l : K)))
    (le_trans zero_le_one hPb) hzPb fun l ↦ hyQ l j) ?_
  rw [hexp]

omit [NumberField K] in
/-- **The value of a form of `S` at the small point**, nonarchimedean form. -/
theorem apply_form_point_le_of_isNonarchimedean (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) {cc : ι → ℝ} {Q : ℝ} (hQ : 0 < Q)
    {y : ρ → ι → K} {z : ρ → ℤ} {Pb : ℝ} (hPb : 1 ≤ Pb)
    (hzPb : ∀ l, v ((z l : K)) ≤ Pb)
    (hyQ : ∀ (l : ρ) (j : ι), v (L v j (y l)) ≤ Q ^ cc j) (j : ι) :
    v (∑ i, formMatrix L v j i * (∑ l, (z l : K) * y l i))
      ≤ Pb * Real.exp (cc j * Real.log Q) := by
  rw [sum_formMatrix_mul, funext_point]
  have hexp : Q ^ cc j = Real.exp (cc j * Real.log Q) := by
    rw [Real.rpow_def_of_pos hQ, mul_comm]
  refine le_trans (AbsoluteValue.apply_dual_sum_smul_le_of_isNonarchimedean hv (L v j) y
    (fun l ↦ ((z l : K))) (le_trans zero_le_one hPb) (Real.rpow_nonneg hQ.le _) hzPb
    fun l ↦ hyQ l j) ?_
  rw [hexp]

omit [Fintype ι] [DecidableEq ι] [NumberField K] in
/-- **The coordinates of the small point are integral away from `S`.** -/
theorem apply_point_le_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {y : ρ → ι → K} {z : ρ → ℤ} {Pb : ℝ} (hPb : 1 ≤ Pb)
    (hzPb : ∀ l, v ((z l : K)) ≤ Pb) (hyv : ∀ (l : ρ) (i : ι), v (y l i) ≤ 1) (i : ι) :
    v (∑ l, (z l : K) * y l i) ≤ Pb := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · rw [Finset.univ_eq_empty, Finset.sum_empty, AbsoluteValue.map_zero]
    exact le_trans zero_le_one hPb
  obtain ⟨l, _, hle⟩ :=
    hv.finset_image_add_of_nonempty (fun l ↦ (z l : K) * y l i) Finset.univ_nonempty
  refine le_trans hle ?_
  rw [map_mul]
  calc v ((z l : K)) * v (y l i) ≤ Pb * 1 :=
        mul_le_mul (hzPb l) (hyv l i) (v.nonneg _) (le_trans zero_le_one hPb)
    _ = Pb := mul_one Pb

end Point


/-! ### The key inequality -/

section KeyInequality

open MvPolynomial Height

variable {κ ρ : Type*} [Fintype κ] [Fintype ρ] [Nonempty ρ] [Nonempty ι]

/-- **Step VI of the proof of Theorem 7.5.13, with the pattern as a linear bound per place**: if
every surviving coefficient `J` of `∂_I P` in the coordinates of the forms at a place `v` of `S`
has `∑ j, c v j * ∑ h, J (h, j) / d h ≤ G v`, the product formula against the local bounds gives
`0 ≤ tw · log C + h(P) + 2 |d| · H(β) + D · w(G) + (∑ h, log (Q h)) · w(|c|)`, where `w(G)` is the
weight of `G` over the places of `S`. Bombieri–Gubler's two-sided reading of the pattern is
`NumberField.subspace_key_inequality`; the per-place reading is [Ste26], item (c). -/
theorem subspace_key_inequality_of_sum_le
    {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {cf : AbsoluteValue K ℝ → ι → ℝ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1))
    {Q : κ → ℝ} (hQ : ∀ h, 1 < Q h)
    {y : κ → ρ → ι → K} (hy : ∀ h l, y h l ∈ approxDomain Sfin L cf (Q h))
    {B : ℕ} {z : κ → ρ → ℤ} (hz : ∀ h l, (z h l).natAbs ≤ B)
    {d : κ → ℕ} (hd : ∀ h, 0 < d h) {D : ℝ} (hD : 0 ≤ D)
    (hdq : ∀ h, D ≤ (d h : ℝ) * Real.log (Q h))
    (hdq' : ∀ h, (d h : ℝ) * Real.log (Q h) ≤ D + Real.log (Q h))
    {P : MvPolynomial (κ × ι) K} (hP0 : P ≠ 0) (hP : IsMultiHomogeneous d P)
    {I : κ × ι →₀ ℕ}
    (hne : eval (fun p : κ × ι ↦ ∑ l, (z p.1 l : K) * y p.1 l p.2) (hasseDeriv I P) ≠ 0)
    (G : AbsoluteValue K ℝ → ℝ)
    (hpat : ∀ (a : InfinitePlace K ⊕ ↥Sfin) (J : κ × ι →₀ ℕ),
      (blockSubst (formMatrix L (sPlace Sfin a))⁻¹ (hasseDeriv I P)).coeff J ≠ 0 →
      ∑ j, cf (sPlace Sfin a) j * ∑ h, (J (h, j) : ℝ) / (d h : ℝ) ≤ G (sPlace Sfin a)) :
    0 ≤ (Height.totalWeight K : ℝ)
        * Real.log ((∏ p : κ × ι, ((d p.1 : ℝ) + 1)) ^ 2
          * (2 * Fintype.card ι * Fintype.card ρ : ℝ) ^ (∑ h, d h))
      + P.logHeight
      + 2 * ((∑ h, d h : ℕ) : ℝ) * ∑ θ, Real.log (Height.mulHeight₁ (refFamily L Sfin B θ))
      + D * (∑ v : InfinitePlace K, (v.mult : ℝ) * G v.1 + ∑ v ∈ Sfin, G v.1)
      + (∑ h, Real.log (Q h)) * approxAbsWeight Sfin cf := by
  classical
  set Dsum := ∑ h, d h with hDsum
  set X : κ × ι → K := fun p ↦ ∑ l, (z p.1 l : K) * y p.1 l p.2 with hXdef
  set dd : κ × ι → ℕ := fun p ↦ d p.1 with hdd
  have hdeg : ∀ p, P.degreeOf p ≤ dd p := fun p ↦ hP.degreeOf_le p.1 p.2
  set xc : (∀ p : κ × ι, Fin (dd p + 1)) → K := fun bx ↦ P.coeff (boxMonomial dd bx) with hxcdef
  set β := refFamily L Sfin B with hβdef
  set Pb : AbsoluteValue K ℝ → ℝ := fun v ↦ ∏ θ, max (v (β θ)) 1 with hPbdef
  set q : κ → ℝ := fun h ↦ Real.log (Q h) with hqdef
  set gain : AbsoluteValue K ℝ → ℝ := fun v ↦
    Real.exp (D * G v + (∑ h, q h) * ∑ j, |cf v j|)
    with hgaindef
  set C : ℝ := (∏ p : κ × ι, ((d p.1 : ℝ) + 1)) ^ 2
      * (2 * Fintype.card ι * Fintype.card ρ : ℝ) ^ Dsum with hCdef
  -- basic positivity
  have hq : ∀ h, 0 < q h := fun h ↦ Real.log_pos (hQ h)
  have hQ0 : ∀ h, 0 < Q h := fun h ↦ lt_trans zero_lt_one (hQ h)
  have hPb1 : ∀ v, (1 : ℝ) ≤ Pb v := fun v ↦ one_le_prod_max_one v β
  have hC1 : (1 : ℝ) ≤ C := by
    refine one_le_mul_of_one_le_of_one_le ?_ ?_
    · refine one_le_pow₀ (Finset.one_le_prod₀ fun p _ ↦ ?_)
      have : (0 : ℝ) ≤ (d p.1 : ℝ) := Nat.cast_nonneg _
      linarith
    · refine one_le_pow₀ ?_
      have h1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
      have h2 : (1 : ℝ) ≤ (Fintype.card ρ : ℝ) := by exact_mod_cast Fintype.card_pos
      nlinarith
  -- the grid integers and the matrix entries lie in the reference family
  have hzmem : ∀ (h : κ) (l : ρ) (v : AbsoluteValue K ℝ), v ((z h l : K)) ≤ Pb v := by
    intro h l v
    have hmem : z h l ∈ Finset.Icc (-(B : ℤ)) (B : ℤ) := by
      rw [Finset.mem_Icc]
      have := hz h l
      omega
    exact apply_le_prod_max_one v β (Sum.inr ⟨z h l, hmem⟩)
  have hWmem : ∀ (a : InfinitePlace K ⊕ ↥Sfin) (v : AbsoluteValue K ℝ),
      (⨆ p : ι × ι, v ((formMatrix L (sPlace Sfin a))⁻¹ p.1 p.2)) ⊔ 1 ≤ Pb v := by
    intro a v
    exact iSup_sup_one_le_prod_max_one v β (fun p : ι × ι ↦ Sum.inl (a, p.1, p.2))
      (fun p ↦ (formMatrix L (sPlace Sfin a))⁻¹ p.1 p.2) fun p ↦ rfl
  -- the coefficient vector
  have hiSup : ∀ v : AbsoluteValue K ℝ, (⨆ bx, v (xc bx)) = ⨆ ν, v (P.coeff ν) :=
    fun v ↦ iSup_coeff_boxMonomial v hdeg
  have hxc0 : xc ≠ 0 := by
    obtain ⟨ν, hν⟩ := support_nonempty.mpr hP0
    obtain ⟨bx, hbx⟩ := mem_range_boxMonomial_of_mem_support hdeg hν
    refine Function.ne_iff.mpr ⟨bx, ?_⟩
    change P.coeff (boxMonomial dd bx) ≠ (0 : K)
    rw [hbx]
    exact mem_support_iff.mp hν
  -- the pattern at a place of `S`
  have hJc : ∀ (a : InfinitePlace K ⊕ ↥Sfin),
      ∀ J ∈ (blockSubst (formMatrix L (sPlace Sfin a))⁻¹ (hasseDeriv I P)).support,
        ∑ j, cf (sPlace Sfin a) j * ∑ h, (J (h, j) : ℝ) / (d h : ℝ) ≤ G (sPlace Sfin a) :=
    fun a J hJ ↦ hpat a J (mem_support_iff.mp hJ)
  set t : FinitePlace K → ℝ := fun v ↦ if v ∈ Sfin then gain v.1 else 1 with htdef
  have hprodpow : ∀ v : AbsoluteValue K ℝ,
      (∏ θ, max (v (β θ)) 1 ^ (2 * Dsum)) = Pb v ^ (2 * Dsum) := fun v ↦ by
    rw [hPbdef, ← Finset.prod_pow]
  -- the bound at an infinite place
  have hinf : ∀ w : InfinitePlace K,
      w (eval X (hasseDeriv I P))
        ≤ C * (⨆ bx, w.1 (xc bx)) * (∏ θ, max (w.1 (β θ)) 1 ^ (2 * Dsum)) * gain w.1 := by
    intro w
    have hMA : ((formMatrix L w.1)⁻¹) * formMatrix L w.1 = 1 := inv_mul_formMatrix (hLinf w)
    have hXb : ∀ (h : κ) (j : ι), w.1 (∑ i, formMatrix L w.1 j i * X (h, i))
        ≤ (Fintype.card ρ : ℝ) * Pb w.1 * Real.exp (cf w.1 j * q h) :=
      fun h j ↦ apply_form_point_le L w.1 (hQ0 h) (hPb1 w.1) (fun l ↦ hzmem h l w.1)
        (fun l j' ↦ (hy h l).1 w j') j
    have hbound := apply_eval_hasseDeriv_le_place (ρ := ρ) w.1 hMA hd hP I (hPb1 w.1)
      (hWmem (Sum.inl w) w.1) hq hD hdq hdq' hXb (hJc (Sum.inl w))
    rw [hprodpow, hiSup w.1, mul_assoc]
    exact hbound
  -- the bound at a finite place
  have hfin : ∀ v : FinitePlace K,
      v (eval X (hasseDeriv I P))
        ≤ (⨆ bx, v.1 (xc bx)) * (∏ θ, max (v.1 (β θ)) 1 ^ (2 * Dsum)) * t v := by
    intro v
    have hna : IsNonarchimedean (v.1 : K → ℝ) := fun a b ↦ v.add_le a b
    by_cases hv : v ∈ Sfin
    · have hMA : ((formMatrix L v.1)⁻¹) * formMatrix L v.1 = 1 :=
        inv_mul_formMatrix (hLfin v hv)
      have hXb : ∀ (h : κ) (j : ι), v.1 (∑ i, formMatrix L v.1 j i * X (h, i))
          ≤ Pb v.1 * Real.exp (cf v.1 j * q h) :=
        fun h j ↦ apply_form_point_le_of_isNonarchimedean L hna (hQ0 h) (hPb1 v.1)
          (fun l ↦ hzmem h l v.1) (fun l j' ↦ (hy h l).2.1 v hv j') j
      have hbound := apply_eval_hasseDeriv_le_place_of_isNonarchimedean hna hMA hd hP I
        (hPb1 v.1) (hWmem (Sum.inr ⟨v, hv⟩) v.1) hq hD hdq hdq' hXb (hJc (Sum.inr ⟨v, hv⟩))
      have htv : t v = gain v.1 := by rw [htdef]; simp only [hv, ite_true]
      rw [hprodpow, hiSup v.1, htv, mul_assoc]
      exact hbound
    · have hXle : ∀ p : κ × ι, v.1 (X p) ≤ Pb v.1 := fun p ↦
        apply_point_le_of_isNonarchimedean hna (hPb1 v.1) (fun l ↦ hzmem p.1 l v.1)
          (fun l i ↦ (hy p.1 l).2.2 v hv i) p.2
      have hbound := apply_eval_hasseDeriv_le_of_isNonarchimedean hna hP I
        (hPb1 v.1) hXle
      have htv : t v = 1 := by rw [htdef]; simp only [hv, ite_false]
      rw [hprodpow, hiSup v.1, htv, mul_one]
      exact hbound
  -- the product formula
  have hmain := one_le_of_forall_apply_le (Sinf := (Finset.univ : Finset (InfinitePlace K)))
    (Sfin := Sfin) hne hxc0 β (fun _ ↦ 2 * Dsum) hC1 (s := fun w : InfinitePlace K ↦ gain w.1)
    (t := t) (fun w ↦ Real.exp_nonneg _) (fun w hw ↦ absurd (Finset.mem_univ w) hw)
    (fun v hv ↦ by rw [htdef]; simp only [hv, ite_false]) hinf hfin
  -- take logarithms
  have hgpos : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) < gain v := fun v ↦ by
    rw [hgaindef]; exact Real.exp_pos _
  have htpos : ∀ v ∈ Sfin, (0 : ℝ) < t v := fun v hv ↦ by
    rw [htdef]; simp only [hv, ite_true]; exact hgpos v.1
  have hpos1 : (0 : ℝ) < C ^ Height.totalWeight K := by positivity
  have hpos2 : (0 : ℝ) < Height.mulHeight xc :=
    lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight xc)
  have hpos3 : (0 : ℝ) < ∏ θ, Height.mulHeight₁ (β θ) ^ (2 * Dsum) :=
    Finset.prod_pos fun θ _ ↦
      pow_pos (lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight₁ _)) _
  have hpos4 : (0 : ℝ) < (∏ w : InfinitePlace K, gain w.1 ^ w.mult) * ∏ v ∈ Sfin, t v :=
    mul_pos (Finset.prod_pos fun w _ ↦ pow_pos (hgpos w.1) _)
      (Finset.prod_pos fun v hv ↦ htpos v hv)
  have hlog := Real.log_nonneg hmain
  rw [Real.log_mul (by positivity) hpos4.ne', Real.log_mul (by positivity) hpos3.ne',
    Real.log_mul hpos1.ne' hpos2.ne'] at hlog
  -- the four logarithms
  have hL1 : Real.log (C ^ Height.totalWeight K) = (Height.totalWeight K : ℝ) * Real.log C :=
    Real.log_pow _ _
  have hL2 : Real.log (Height.mulHeight xc) = P.logHeight := by
    rw [MvPolynomial.logHeight_eq_log_mulHeight, MvPolynomial.mulHeight_eq_mulHeight_coeff_box P
      hdeg]
  have hL3 : Real.log (∏ θ, Height.mulHeight₁ (β θ) ^ (2 * Dsum))
      = 2 * (Dsum : ℝ) * ∑ θ, Real.log (Height.mulHeight₁ (β θ)) := by
    rw [Real.log_prod fun θ _ ↦
      (pow_pos (lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight₁ _)) _).ne']
    have hterm : ∀ θ, Real.log (Height.mulHeight₁ (β θ) ^ (2 * Dsum))
        = 2 * (Dsum : ℝ) * Real.log (Height.mulHeight₁ (β θ)) := by
      intro θ
      rw [Real.log_pow]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun θ _ ↦ hterm θ, ← Finset.mul_sum]
  have e1 : ∀ v : AbsoluteValue K ℝ, Real.log (gain v)
      = D * G v + (∑ h, q h) * ∑ j, |cf v j| := by
    intro v
    simp only [hgaindef, Real.log_exp]
  have hL4 : Real.log ((∏ w : InfinitePlace K, gain w.1 ^ w.mult) * ∏ v ∈ Sfin, t v)
      = D * (∑ v : InfinitePlace K, (v.mult : ℝ) * G v.1 + ∑ v ∈ Sfin, G v.1)
        + (∑ h, q h) * approxAbsWeight Sfin cf := by
    rw [Real.log_mul (Finset.prod_pos fun w _ ↦ pow_pos (hgpos w.1) _).ne'
        (Finset.prod_pos fun v hv ↦ htpos v hv).ne',
      Real.log_prod fun w _ ↦ (pow_pos (hgpos w.1) _).ne',
      Real.log_prod fun v hv ↦ (htpos v hv).ne']
    have e2 : ∑ w : InfinitePlace K, Real.log (gain w.1 ^ w.mult)
        = D * (∑ w : InfinitePlace K, (w.mult : ℝ) * G w.1)
          + (∑ h, q h) * ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, |cf w.1 j| := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Real.log_pow, e1]
      ring
    have e3 : ∑ v ∈ Sfin, Real.log (t v)
        = D * (∑ v ∈ Sfin, G v.1) + (∑ h, q h) * ∑ v ∈ Sfin, ∑ j, |cf v.1 j| := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have htv : t v = gain v.1 := by rw [htdef]; simp only [hv, ite_true]
      rw [htv, e1]
    rw [e2, e3, approxAbsWeight]
    ring
  rw [hL1, hL2, hL3, hL4] at hlog
  linarith

/-- **Step VI of the proof of Theorem 7.5.13: the product formula against the local bounds.**
Bombieri–Gubler's reading of the pattern: every surviving `J` has `∑ h, J (h, j) / d h` within
`Δ` of `mean` for every `j`. -/
theorem subspace_key_inequality
    {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {cf : AbsoluteValue K ℝ → ι → ℝ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1))
    {Q : κ → ℝ} (hQ : ∀ h, 1 < Q h)
    {y : κ → ρ → ι → K} (hy : ∀ h l, y h l ∈ approxDomain Sfin L cf (Q h))
    {B : ℕ} {z : κ → ρ → ℤ} (hz : ∀ h l, (z h l).natAbs ≤ B)
    {d : κ → ℕ} (hd : ∀ h, 0 < d h) {D : ℝ} (hD : 0 ≤ D)
    (hdq : ∀ h, D ≤ (d h : ℝ) * Real.log (Q h))
    (hdq' : ∀ h, (d h : ℝ) * Real.log (Q h) ≤ D + Real.log (Q h))
    {P : MvPolynomial (κ × ι) K} (hP0 : P ≠ 0) (hP : IsMultiHomogeneous d P)
    {I : κ × ι →₀ ℕ}
    (hne : eval (fun p : κ × ι ↦ ∑ l, (z p.1 l : K) * y p.1 l p.2) (hasseDeriv I P) ≠ 0)
    {Δ mean : ℝ}
    (hpat : ∀ (a : InfinitePlace K ⊕ ↥Sfin) (J : κ × ι →₀ ℕ),
      (blockSubst (formMatrix L (sPlace Sfin a))⁻¹ (hasseDeriv I P)).coeff J ≠ 0 →
      ∀ j, |(∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - mean| ≤ Δ) :
    0 ≤ (Height.totalWeight K : ℝ)
        * Real.log ((∏ p : κ × ι, ((d p.1 : ℝ) + 1)) ^ 2
          * (2 * Fintype.card ι * Fintype.card ρ : ℝ) ^ (∑ h, d h))
      + P.logHeight
      + 2 * ((∑ h, d h : ℕ) : ℝ) * ∑ θ, Real.log (Height.mulHeight₁ (refFamily L Sfin B θ))
      + D * (mean * approxWeight Sfin cf + Δ * approxAbsWeight Sfin cf)
      + (∑ h, Real.log (Q h)) * approxAbsWeight Sfin cf := by
  have h := subspace_key_inequality_of_sum_le hLinf hLfin hQ hy hz hd hD hdq hdq' hP0 hP hne
    (fun v ↦ mean * ∑ j, cf v j + Δ * ∑ j, |cf v j|)
    fun a J hJ ↦ MvPolynomial.sum_mul_le_of_abs_sub_le (hpat a J hJ)
  have e : ∑ v : InfinitePlace K, (v.mult : ℝ) * (mean * ∑ j, cf v.1 j + Δ * ∑ j, |cf v.1 j|)
      + ∑ v ∈ Sfin, (mean * ∑ j, cf v.1 j + Δ * ∑ j, |cf v.1 j|)
      = mean * approxWeight Sfin cf + Δ * approxAbsWeight Sfin cf := by
    have h1 : ∀ v : InfinitePlace K,
        (v.mult : ℝ) * (mean * ∑ j, cf v.1 j + Δ * ∑ j, |cf v.1 j|)
          = mean * ((v.mult : ℝ) * ∑ j, cf v.1 j) + Δ * ((v.mult : ℝ) * ∑ j, |cf v.1 j|) :=
      fun v ↦ by ring
    simp only [approxWeight, approxAbsWeight, h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rwa [e] at h



end KeyInequality

end NumberField

end

end

end Upstream123

-- Upstream file DiophantineApproximation/PenultimateMinimum.lean
section Upstream124
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/









/-!
# The penultimate-minimum theorem

This file is Bombieri–Gubler's Theorem 7.5.13, Steps IV and VI: for forms `L v i` linearly
independent at every place of `S` — every infinite place together with a finite set `Sfin` — and
exponents `c v i` of negative weight, the spans

```text
V(Q) = span K (approxDomain Sfin L c Q)
```

of the approximation domains of rank `n` form a **finite** set of subspaces of `Kⁿ⁺¹`.

The argument is by contradiction, and it is where every layer of the Subspace machinery meets.
Suppose the spans of rank `n` are unbounded in the level. Layer 5.4 makes all but finitely many
of them have height at least a positive multiple of `log Q`, so there is a chain of levels
`Q 0, …, Q m` whose logarithms grow at the rate `2 σ⁻¹` and whose spans all have large height.
Take multidegrees `d h ≈ D / log (Q h)`, which then decrease at the rate `σ`, and let `P` be the
multihomogeneous auxiliary polynomial of Layer 5.2 at that multidegree. Layer 5.3 — the
generalized Roth lemma — turns the height hypothesis into a small index of `P` along the forms
`M h` cutting out the `V(Q h)`; `DiophantineApproximation/FormIndexSubspace.lean` turns that into
a derivative `∂_I P` of small weighted order that does not vanish identically on
`V(Q 0) × ⋯ × V(Q m)`; Layer 5.5 replaces it by a derivative `∂_{I'} P` that does not vanish at
an explicit point `X` of small height in that product. Step VI, which is
`DiophantineApproximation/SubspaceKeyInequality.lean`, bounds `∂_{I'} P (X)` above at every place
of `S` and below by the product formula. Letting `D → ∞` against a fixed `m` gives the
contradiction.

## Main definitions

* `NumberField.subspaceEta`, `NumberField.subspaceChainLength` and `NumberField.subspaceRatio`:
  the `η`, `m` and `σ` of Steps IV and VI, as functions of `n`, a form count `s`, `ε` and a bound
  `A` on the weight of the absolute values of the exponents.
* `NumberField.formCount`: the number of distinct forms at the places of `S`, at most `#ι |S|`
  (`NumberField.formCount_le`). The chain length is taken at any `s` with
  `formCount ≤ (n + 1) s`, since Layer 5.2 imposes its conditions per form.
* `NumberField.RothParams` and `NumberField.SubspaceRoth`: the generalized Roth lemma as an input
  of Steps IV and VI, through its ratio `σ` and its height cost. Bombieri–Gubler's Lemma 7.5.19 is
  `NumberField.SubspaceRoth.bombieriGubler`, with `σ = subspaceRatio`.

## Main results

* `NumberField.exists_forall_not_chain`: **Steps IV and VI**, the whole contradiction. There is
  `Qlow` such that no `m + 1` levels with `log (Q h) ≥ Qlow`, growing at the rate `2 σ⁻¹`, can all
  have rank `n` and height at least `ε log (Q h) / (4 |S|) - C₅`. Here `m` is the explicit
  `subspaceChainLength` at the form count `s` and `σ` is the ratio of the Roth lemma used.
* `NumberField.exists_forall_not_chain_of_budget`: the same from the one inequality the final
  comparison uses, weight over `n + 1` plus the deviation error `2 n η AW` at most
  `-ε / (4 (n + 1))`; `A` is then only a parameter of the chain, the Roth lemma and the
  threshold. `NumberField.budget_of_weight_le` derives it from Bombieri–Gubler's two bounds,
  which leave half of the budget unused.
* `NumberField.exists_forall_not_chain_of_rothLemmaAt`: the same **at explicit parameters**: the
  chain length `m`, the `η` of the auxiliary polynomial and a generalized Roth lemma at them
  (`NumberField.RothLemmaAt`) are the caller's, subject only to Layer 5.2's condition
  `log ((q + 1) / q · f) < (m + 1) · layerRate n η` for `f` at least the number of distinct
  forms and Siegel's exponent `q ≥ 1`, and to the budget with this `η`; the margin `ε` is then
  free of `η` ([Ste26], (11), (12) and items (c)–(g)). `Finset.layerRate` is the variance
  form of the Chernoff bound, at least the book's `(n + 1) (n + 2) η² / 4`. Steps IV and VI's own
  choices satisfy both (`NumberField.subspaceChainLength_spec`, `Finset.lt_mul_layerRate`,
  `NumberField.SubspaceRoth.rothLemmaAt`).
* `NumberField.exists_forall_mem_interval_approxSpan`: **the interval result**. Above a level,
  the levels at which `V(Q)` has rank `n` and is not exceptional have `log Q` in at most `m`
  intervals `[t, 4 σ⁻¹ t)`, with the `m` and `σ` of Steps IV and VI, outside a set `𝒲` of at
  most one exceptional subspace. `NumberField.exists_forall_mem_interval_approxSpan_of_budget` is
  the same from the budget, and `NumberField.exists_forall_mem_interval_approxSpan_of_rothLemmaAt`
  at explicit parameters, above `NumberField.penultimateThresholdAt`.
* `NumberField.exists_forall_approxSpan_mem`: beyond a level, `V(Q)` lies in the finite set of
  exceptional subspaces of Layer 5.4, read off the interval result.
* `NumberField.finite_setOf_approxSpan`: **the milestone**, Theorem 7.5.13.
* `NumberField.logHeight_approxSpan_le`: the upper half of Lemma 7.5.21 without its hypothesis
  that the level be large, which is what covers a bounded range of levels.
* `Set.exists_forall_mem_Ico_of_not_exists_chain`: a set of positive reals without chains of
  `m + 1` points of ratio `R` is covered by `m` windows `[t, 2 R t)`.
* `Submodule.exists_basis_subset` and `Submodule.logHeight_eq_logHeight_of_forall_dotProduct`:
  a spanning set contains a basis, and the height of a hyperplane is the height of its normal
  vector (Bombieri–Gubler's (7.28)).
* `NumberField.PenultimateMinimum.sum_mul_le_of_pattern`: Layer 5.2's pattern as a linear bound
  at one place, with the sum of the ratios pinned by the multidegree: the deviation `rowDev c`
  instead of the book's `2 n ∑ |c|`. `NumberField.budget_dev_of_abs`: the book's budget implies
  the deviation budget of `NumberField.exists_forall_not_chain_of_rothLemmaAt`.
* `NumberField.PenultimateMinimum.le_mul_of_le_mul_div_add_one`,
  `NumberField.PenultimateMinimum.not_of_key_inequality`,
  `NumberField.PenultimateMinimum.two_mul_mul_le_div`,
  `NumberField.PenultimateMinimum.ceil_div_le_mul_ceil_div` and
  `NumberField.PenultimateMinimum.log_box_eq`: the arithmetic of the proof, stated over `ℝ`
  alone.

## Implementation notes

⚠ **The chain rule is not needed a third time.** Layer 5.3 measures the index in the coordinates
in which the forms are the variables, and Layer 5.5 wants a derivative in the original ones. The
change of coordinates *is* a block-wise linear substitution
(`MvPolynomial.substFormInv_eq_linSubst`), so Layer 5.5's own `MvPolynomial.shift_linSubst` and
`MvPolynomial.exists_coeff_ne_zero_of_coeff_linSubst_ne_zero` transport a surviving coefficient
between the two systems **with the same degree in every block** — which is exactly what makes
the two weighted orders agree. That is `FormIndexSubspace.lean`, and it is all the bridge there
is.

⚠ **The pattern of Layer 5.2 enters as one linear bound per place.** Step VI consumes
`∑ j, c j * ρ j ≤ G` for the ratios `ρ j = ∑ h, J (h, j) / d h` of every surviving monomial.
Bombieri–Gubler bound it by the width of Layer 5.2's interval
`(m/(n+1) - 2 m η, m/(n+1) + 2 n m η)` alone, `n ≥ 1` absorbing the asymmetry into
`Δ = 2 n (m+1) η`, which costs `2 n η ∑ |c|` per place. Here only the lower end is used, together
with `m - t ≤ ∑ j, ρ j ≤ m` (`m` blocks, `t ≤ m η` the order of the derivative, read off the
multidegree), which costs `η · rowDev c`: the spread of `c` above its mean, plus the derivative
when every exponent is negative (`PenultimateMinimum.sum_mul_le_of_pattern`).

⚠ **Two invariants of the system of exponents, not one.** Besides `NumberField.approxWeight`,
which is negative, the estimate needs `NumberField.approxAbsWeight`, the weight of the
`|c v i|`; it is the quantity `η` is chosen against, and it is the only place where the size of
the exponents rather than their sum enters. `NumberField.PenultimateMinimum.two_mul_mul_le_div`
is that choice.

⚠ **`S` must contain every archimedean place, and that is where it is used.** Away from `S` the
local bound carries no constant and the point is integral, so the product formula is applied
with `Sinf = univ`. This is the same convention as Layers 4 and 5.4.

⚠ **The Roth lemma is a parameter.** Steps IV and VI use Layer 5.3 once, and everything after
sees it only through the ratio `σ` and the height cost `F (h(P) + g (m + 1) d₀ [K : ℚ])`, which
enter the growth `2 σ⁻¹` of the chain and the level `Qlow`. So the theorems from
`NumberField.exists_forall_not_chain` on take a `NumberField.SubspaceRoth`, and the files of Layer
6.1 and of Q0 pass it on. The qualitative statements use Bombieri–Gubler's; the
`QuantitativeSubspace` roadmap supplies Evertse's (Q1.6).

⚠ **The heartbeat budget is per declaration, which is why the arithmetic is factored out.** The
proof of `exists_forall_not_chain` constructs a dozen parameters before it can state the
hypothesis of Layer 5.3, and every `field_simp`, `positivity` and `linarith` on the way spends
from the same budget. The five lemmas of `NumberField.PenultimateMinimum` carry all the
inequalities that have divisions in them; inside the main proof only `linarith only` is used, on
goals whose atoms are already in normal form.

⚠ **The parameters are uniform in the exponents, through their absolute weight.** The proof
chooses `η` against `approxAbsWeight`, and `m` and `σ` from `η`, `n` and `s`. Stated with a
bound `A` on that weight, they are functions of `n`, `s`, `ε` and `A`, so one `m` and one `σ`
serve every system of exponents with that bound — as the grid systems of Layer 6.1 are
(`NumberField.approxAbsWeight_gridExponent_le`). The book's `m` grows like `(d + |S|) ² / ε ²`
through `A`, not like `log |S| / ε ²`.

⚠ **The finite chain is turned into intervals, not into a contradiction with an infinite
sequence.** Steps IV and VI forbid `m + 1` levels of rank `n` outside `𝒲` whose logarithms grow
by the ratio `2 σ⁻¹`. The greedy covering turns that into at most `m` intervals of ratio `4 σ⁻¹`
in `log Q`, which is the interval result the quantitative theorem consumes; "beyond a level" is
its corollary. The levels form a continuum, so each window starts at an infimum that need not be
a level; the window is `[t, 2 R t)` rather than `[t, R t)`, and only `log` of the ratio enters a
count.

⚠ **The milestone is stated for `1 ≤ Q`, and the bounded range is covered separately.** Layer
5.4 states its dichotomy only for `C₄ / ε ≤ log Q`, but its *upper* bound needs no such
hypothesis; `NumberField.logHeight_approxSpan_le` restates it for every level, and Northcott for
subspaces (`ArithmeticHeights` 3.7) then makes the levels below the threshold contribute
finitely many spans. Bombieri–Gubler leave this to the reader.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Theorem 7.5.13, Steps IV and VI.

[Ste26] R. Stephan, *Line counts and a census for the exceptions to `‖(3/2)^n‖ ≥ (3/4)^n`, with an
application to Waring's problem*, preprint (2026), doi:10.13140/RG.2.2.15019.20008,
§7.3: Steps IV and VI at explicit parameters, with the budget (11), the chain condition (12) and
items (c)–(g).
-/

section

open Finset Module

universe u v

noncomputable section

namespace NumberField.PenultimateMinimum

/-- **The height hypothesis of the generalized Roth lemma, in arithmetic form.** -/
theorem le_mul_of_le_mul_div_add_one {ε Scard Qlow D q dh Mh K₁ C₅ C₅' L : ℝ}
    (hε : 0 < ε) (hS : 0 < Scard) (hQlow : 0 < Qlow) (hD : 0 < D) (hq : 0 < q)
    (hQq : Qlow ≤ q) (hMh : 0 ≤ Mh) (hC₅ : C₅ ≤ C₅') (hC₅0 : 0 ≤ C₅')
    (hQbig : 8 * Scard * (K₁ + C₅') / ε ≤ Qlow) (hDbig : 8 * Scard * K₁ / ε ≤ D)
    (hlow : ε * q / (4 * Scard) - C₅ ≤ Mh) (hdh : D / q ≤ dh)
    (hL : L ≤ K₁ * (D / Qlow + 1)) :
    L ≤ dh * Mh := by
  have hεne : ε ≠ 0 := hε.ne'
  have hSne : Scard ≠ 0 := hS.ne'
  have hQne : Qlow ≠ 0 := hQlow.ne'
  have hqne : q ≠ 0 := hq.ne'
  have hr0 : (0 : ℝ) ≤ D / Qlow := (div_pos hD hQlow).le
  have hDq0 : (0 : ℝ) ≤ D / q := (div_pos hD hq).le
  have h8S : (0 : ℝ) < 8 * Scard := by linarith
  set G : ℝ := ε / (8 * Scard) with hGdef
  have hG0 : 0 < G := by rw [hGdef]; exact div_pos hε h8S
  have hKQ : K₁ + C₅' ≤ G * Qlow := by
    have h := mul_le_mul_of_nonneg_left hQbig hG0.le
    have he : G * (8 * Scard * (K₁ + C₅') / ε) = K₁ + C₅' := by rw [hGdef]; field_simp
    rwa [he] at h
  have hKD : K₁ ≤ G * D := by
    have h := mul_le_mul_of_nonneg_left hDbig hG0.le
    have he : G * (8 * Scard * K₁ / ε) = K₁ := by rw [hGdef]; field_simp
    rwa [he] at h
  have hprod : (K₁ + C₅') * (D / Qlow) ≤ G * D := by
    have h1 : (K₁ + C₅') * (D / Qlow) ≤ G * Qlow * (D / Qlow) :=
      mul_le_mul_of_nonneg_right hKQ hr0
    have h2 : G * Qlow * (D / Qlow) = G * D := by field_simp
    rwa [h2] at h1
  have heq : D / q * (ε * q / (4 * Scard) - C₅) = 2 * (G * D) - D / q * C₅ := by
    rw [hGdef]; field_simp; ring
  have hCb : D / q * C₅ ≤ C₅' * (D / Qlow) := by
    have h1 : D / q * C₅ ≤ D / q * C₅' := mul_le_mul_of_nonneg_left hC₅ hDq0
    have h2 : D / q ≤ D / Qlow := div_le_div_of_nonneg_left hD.le hQlow hQq
    have h3 : D / q * C₅' ≤ D / Qlow * C₅' := mul_le_mul_of_nonneg_right h2 hC₅0
    calc D / q * C₅ ≤ D / q * C₅' := h1
      _ ≤ D / Qlow * C₅' := h3
      _ = C₅' * (D / Qlow) := by ring
  have hstep2 : D / q * (ε * q / (4 * Scard) - C₅) ≤ D / q * Mh :=
    mul_le_mul_of_nonneg_left hlow hDq0
  have hstep1 : D / q * Mh ≤ dh * Mh := mul_le_mul_of_nonneg_right hdh hMh
  linarith only [hL, hprod, hKD, heq, hCb, hstep2, hstep1]

/-- **The final comparison of Step VI, in arithmetic form**: the inequality the product formula
produces is incompatible with a degree `D` so large that `Ca log (D + 2) + E < ε D / (8 n₁)`. -/
theorem not_of_key_inequality {tw n₁ m₁ Ca Cb C₂ Hb bl Ls Dsum D Qlow rr lg ε Qsum AW mixed
    Ph : ℝ}
    (htw0 : 0 ≤ tw) (hn₁ : 0 < n₁) (hm₁ : 0 < m₁) (hCb0 : 0 ≤ Cb)
    (hDsum0 : 0 ≤ Dsum) (hD0 : 0 < D) (hε : 0 < ε) (hrr0 : 0 ≤ rr) (hrr : rr * Qlow = D)
    (hCa : Ca = 2 * tw * n₁) (hCble : tw * bl + C₂ + 2 * Hb ≤ Cb)
    (hLsle : Ls ≤ m₁ * lg) (hDsumle : Dsum ≤ m₁ * (rr + 1)) (hPh : Ph ≤ C₂ * Dsum)
    (hQlowCb : 8 * n₁ * Cb / ε ≤ Qlow) (hmix : mixed ≤ -(m₁ * ε / (4 * n₁)))
    (hkey : 0 ≤ 2 * tw * n₁ * Ls + tw * Dsum * bl + Ph + 2 * Dsum * Hb + D * mixed + Qsum * AW)
    (hDlog : Ca * lg + (Cb + Qsum * AW / m₁) < ε / (8 * n₁) * D) :
    False := by
  subst hCa
  have hεne : ε ≠ 0 := hε.ne'
  have hn₁ne : n₁ ≠ 0 := hn₁.ne'
  have hm₁ne : m₁ ≠ 0 := hm₁.ne'
  have h8n : (0 : ℝ) < 8 * n₁ := by linarith
  set G : ℝ := ε / (8 * n₁) with hGdef
  have hG0 : 0 < G := by rw [hGdef]; exact div_pos hε h8n
  have h1 : 2 * tw * n₁ * Ls ≤ 2 * tw * n₁ * (m₁ * lg) :=
    mul_le_mul_of_nonneg_left hLsle (by positivity)
  have h2 : tw * Dsum * bl + Ph + 2 * Dsum * Hb ≤ Dsum * Cb := by
    have hA : Dsum * (tw * bl + C₂ + 2 * Hb) ≤ Dsum * Cb :=
      mul_le_mul_of_nonneg_left hCble hDsum0
    linarith only [hA, hPh]
  have h3 : Dsum * Cb ≤ m₁ * (rr + 1) * Cb := mul_le_mul_of_nonneg_right hDsumle hCb0
  have h4 : D * mixed ≤ D * -(m₁ * ε / (4 * n₁)) := mul_le_mul_of_nonneg_left hmix hD0.le
  have hCbG : Cb ≤ G * Qlow := by
    have h := mul_le_mul_of_nonneg_left hQlowCb hG0.le
    have he : G * (8 * n₁ * Cb / ε) = Cb := by rw [hGdef]; field_simp
    rwa [he] at h
  have h5 : Cb * rr ≤ G * D := by
    have h := mul_le_mul_of_nonneg_right hCbG hrr0
    rwa [show G * Qlow * rr = G * D by rw [← hrr]; ring] at h
  have h6 : m₁ * (Cb * rr) ≤ m₁ * (G * D) := mul_le_mul_of_nonneg_left h5 hm₁.le
  have h7 := mul_lt_mul_of_pos_left hDlog hm₁
  have he7 : m₁ * (2 * tw * n₁ * lg + (Cb + Qsum * AW / m₁))
      = 2 * tw * n₁ * (m₁ * lg) + m₁ * Cb + Qsum * AW := by field_simp; ring
  rw [he7] at h7
  have he8 : m₁ * (G * D) = m₁ * (ε / (8 * n₁) * D) := by rw [hGdef]
  have hmixeq : D * -(m₁ * ε / (4 * n₁)) = -(2 * (m₁ * (G * D))) := by
    rw [hGdef]; field_simp; ring
  rw [hmixeq] at h4
  rw [← he8] at h7
  linarith only [hkey, h1, h2, h3, h4, h6, h7]

/-- **The choice of `η`**: the weight of the absolute values of the exponents is charged at most
a quarter of `ε`. -/
theorem two_mul_mul_le_div {ε AW η n : ℝ} (hε : 0 < ε) (hAW : 0 ≤ AW) (hn : 0 ≤ n)
    (hη0 : 0 < η) (hle : η ≤ ε / (8 * (n + 1) ^ 2 * (AW + 1))) :
    2 * n * η * AW ≤ ε / (4 * (n + 1)) := by
  have hn1 : (0 : ℝ) < n + 1 := by linarith
  have hA1 : (0 : ℝ) < AW + 1 := by linarith
  have hn1ne : n + 1 ≠ 0 := hn1.ne'
  have hA1ne : AW + 1 ≠ 0 := hA1.ne'
  have hηAW : (0 : ℝ) ≤ η * AW := mul_nonneg hη0.le hAW
  have hs1 : 2 * n * η * AW ≤ 2 * (n + 1) * (η * AW) := by
    have h := mul_le_mul_of_nonneg_right (show (2 : ℝ) * n ≤ 2 * (n + 1) by linarith) hηAW
    linarith only [h]
  have hs2 : 2 * (n + 1) * (η * AW)
      ≤ 2 * (n + 1) * (ε / (8 * (n + 1) ^ 2 * (AW + 1)) * AW) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hAW) (by linarith)
  have heq : 2 * (n + 1) * (ε / (8 * (n + 1) ^ 2 * (AW + 1)) * AW)
      = ε / (4 * (n + 1)) * (AW / (AW + 1)) := by field_simp; ring
  have h3 : AW / (AW + 1) ≤ 1 := by rw [div_le_one hA1]; linarith
  have h4 : (0 : ℝ) ≤ ε / (4 * (n + 1)) := by positivity
  have h5 : ε / (4 * (n + 1)) * (AW / (AW + 1)) ≤ ε / (4 * (n + 1)) * 1 :=
    mul_le_mul_of_nonneg_left h3 h4
  linarith only [hs1, hs2, heq, h5]

/-- **The multidegrees decrease geometrically** when the levels grow geometrically. -/
theorem ceil_div_le_mul_ceil_div {σ D a b : ℝ} (hσ0 : 0 < σ) (hD : 0 < D)
    (ha : 0 < a) (hb : 0 < b) (hab : 2 * σ⁻¹ * a ≤ b) (hDa : 2 * a ≤ σ * D) :
    ((⌈D / b⌉₊ : ℕ) : ℝ) ≤ σ * ((⌈D / a⌉₊ : ℕ) : ℝ) := by
  have hσne : σ ≠ 0 := hσ0.ne'
  have hane : a ≠ 0 := ha.ne'
  have hqsσ : 2 * a ≤ σ * b := by
    have h0 := mul_le_mul_of_nonneg_left hab hσ0.le
    rwa [show σ * (2 * σ⁻¹ * a) = 2 * a by field_simp] at h0
  have hqc2 : (0 : ℝ) < 2 * a := by linarith
  have hdiv : D / b ≤ σ * D / (2 * a) := by
    rw [div_le_div_iff₀ hb hqc2]
    have h := mul_le_mul_of_nonneg_left hqsσ hD.le
    linarith only [h]
  have h1 : ((⌈D / b⌉₊ : ℕ) : ℝ) ≤ D / b + 1 := (Nat.ceil_lt_add_one (div_pos hD hb).le).le
  have h2 : D / a ≤ ((⌈D / a⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have h3 : (1 : ℝ) ≤ σ * D / (2 * a) := by rw [le_div_iff₀ hqc2]; linarith
  calc ((⌈D / b⌉₊ : ℕ) : ℝ) ≤ D / b + 1 := h1
    _ ≤ σ * D / (2 * a) + σ * D / (2 * a) := by linarith
    _ = σ * (D / a) := by field_simp; ring
    _ ≤ σ * ((⌈D / a⌉₊ : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h2 hσ0.le

/-- **The logarithm of the combinatorial constant of the key inequality.** -/
theorem log_box_eq {ι ρ : Type*} [Fintype ι] [Fintype ρ] {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card ι = n + 1) (hcardρ : Fintype.card ρ = n) {m : ℕ} (d : Fin (m + 1) → ℕ) :
    Real.log ((∏ p : Fin (m + 1) × ι, ((d p.1 : ℝ) + 1)) ^ 2
        * (2 * Fintype.card ι * Fintype.card ρ : ℝ) ^ (∑ h, d h))
      = 2 * (((n : ℝ) + 1) * ∑ h, Real.log ((d h : ℝ) + 1))
        + (∑ h, (d h : ℝ)) * Real.log (2 * ((n : ℝ) + 1) * (n : ℝ)) := by
  have hne : ∀ p : Fin (m + 1) × ι, ((d p.1 : ℝ) + 1) ≠ 0 := fun p ↦ by positivity
  have hprodne : (∏ p : Fin (m + 1) × ι, ((d p.1 : ℝ) + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ ↦ hne p
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbaseeq : (2 * (Fintype.card ι : ℝ) * (Fintype.card ρ : ℝ))
      = 2 * ((n : ℝ) + 1) * (n : ℝ) := by
    rw [hcard, hcardρ]; push_cast; ring
  have hbasepos : (0 : ℝ) < 2 * ((n : ℝ) + 1) * (n : ℝ) :=
    mul_pos (by linarith) (by linarith)
  rw [hbaseeq, Real.log_mul (pow_ne_zero 2 hprodne) (pow_ne_zero _ hbasepos.ne'), Real.log_pow,
    Real.log_pow, Real.log_prod (fun p _ ↦ hne p), Fintype.sum_prod_type]
  have hinner : ∀ h : Fin (m + 1), ∑ _i : ι, Real.log ((d h : ℝ) + 1)
      = ((n : ℝ) + 1) * Real.log ((d h : ℝ) + 1) := by
    intro h
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun h _ ↦ hinner h, ← Finset.mul_sum]
  push_cast
  ring

/-- **Layer 5.2's pattern as a linear bound at one place.** If the ratios `ρ j` of a surviving
monomial lie above the lower end `m₁ / #ι - 2 m₁ η` of the interval and their sum lies between
`m₁ - t` and `m₁`, with `0 ≤ t ≤ m₁ η` the order of the derivative, then
`∑ j, c j * ρ j ≤ m₁ / #ι · ∑ c + m₁ η · rowDev c`. Against Bombieri–Gubler's two-sided reading,
which charges `2 n m₁ η ∑ |c|`, only the spread of `c` above its mean is paid for, and the
derivative only when every exponent is negative ([Ste26], item (c)). -/
theorem sum_mul_le_of_pattern {ι : Type*} [Fintype ι] [Nonempty ι] {c ρ : ι → ℝ}
    {m₁ η t : ℝ} (hlo : ∀ j, m₁ / Fintype.card ι - 2 * m₁ * η < ρ j)
    (hup : ∑ j, ρ j ≤ m₁) (hdown : m₁ - t ≤ ∑ j, ρ j) (ht : t ≤ m₁ * η) :
    ∑ j, c j * ρ j ≤ m₁ / Fintype.card ι * ∑ j, c j + m₁ * η * rowDev c := by
  rw [rowDev]
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set s : ℝ := ⨆ i, c i with hs
  have hcs : ∀ j, c j ≤ s := fun j ↦ le_ciSup (Finite.bddAbove_range c) j
  set lo : ℝ := m₁ / N - 2 * m₁ * η with hlodef
  have hNlo : N * lo = m₁ - 2 * N * m₁ * η := by rw [hlodef]; field_simp
  have h1 : ∑ j, c j * ρ j = ∑ j, c j * (ρ j - lo) + lo * ∑ j, c j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ j, c j * (ρ j - lo) ≤ s * (∑ j, ρ j - N * lo) := by
    have h : ∑ j, c j * (ρ j - lo) ≤ ∑ j, s * (ρ j - lo) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcs j) (by linarith [hlo j])
    refine h.trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have e2 : m₁ / N * ∑ j, c j = lo * ∑ j, c j + 2 * m₁ * η * ∑ j, c j := by rw [hlodef]; ring
  rcases le_total 0 s with hs0 | hs0
  · rw [max_eq_right (by linarith)]
    have h3 : s * (∑ j, ρ j - N * lo) ≤ s * (m₁ - N * lo) :=
      mul_le_mul_of_nonneg_left (by linarith) hs0
    have e3 : s * (m₁ - N * lo) = 2 * N * m₁ * η * s := by rw [hNlo]; ring
    nlinarith
  · rw [max_eq_left (by linarith)]
    have h3 : s * (∑ j, ρ j - N * lo) ≤ s * (m₁ - t - N * lo) :=
      mul_le_mul_of_nonpos_left (by linarith) hs0
    have e3 : s * (m₁ - t - N * lo) = 2 * N * m₁ * η * s - t * s := by rw [hNlo]; ring
    have h4 : 0 ≤ (m₁ * η - t) * -s := mul_nonneg (by linarith) (by linarith)
    nlinarith

end NumberField.PenultimateMinimum

namespace Set

/-- **A set of positive reals without long chains is covered by few windows.** If `T` lies above
`a₀ > 0` and contains no chain of `m + 1` points each at least `R` times the previous one, then
`T` is covered by at most `m` windows `[t, 2 R t)` with `t ≥ a₀`. The proof is the greedy
covering: start a window at the infimum `a` of `T`, pick a point `t₀ ∈ T` below `2 a`, and
recurse on the points at least `R t₀`, which have no chain of `m` points. The factor `2` pays for
an infimum that need not be attained. -/
theorem exists_forall_mem_Ico_of_not_exists_chain {T : Set ℝ} {a₀ R : ℝ} (ha₀ : 0 < a₀)
    (hT : ∀ x ∈ T, a₀ ≤ x) :
    ∀ m : ℕ, (¬ ∃ s : Fin (m + 1) → ℝ, (∀ j, s j ∈ T) ∧
        ∀ j : Fin m, R * s j.castSucc ≤ s j.succ) →
      ∃ k ≤ m, ∃ t : Fin k → ℝ, (∀ i, a₀ ≤ t i) ∧ ∀ x ∈ T, ∃ i, t i ≤ x ∧ x < 2 * R * t i := by
  intro m
  induction m generalizing T with
  | zero =>
      intro hchain
      refine ⟨0, le_rfl, Fin.elim0, fun i ↦ i.elim0, fun x hx ↦ ?_⟩
      exact absurd ⟨fun _ ↦ x, fun _ ↦ hx, fun j ↦ j.elim0⟩ hchain
  | succ m ih =>
      intro hchain
      rcases T.eq_empty_or_nonempty with hT0 | hTne
      · exact ⟨0, Nat.zero_le _, Fin.elim0, fun i ↦ i.elim0, fun x hx ↦ by simp [hT0] at hx⟩
      have hbdd : BddBelow T := ⟨a₀, hT⟩
      set a := sInf T with hadef
      have ha : a₀ ≤ a := le_csInf hTne hT
      obtain ⟨t₀, ht₀, ht₀a⟩ := exists_lt_of_csInf_lt hTne (by linarith : a < 2 * a)
      obtain ⟨k, hk, t, hta, ht⟩ := ih (T := {x ∈ T | R * t₀ ≤ x}) (fun x hx ↦ hT x hx.1)
        fun ⟨s, hsT, hs⟩ ↦ by
          refine hchain ⟨Fin.cons t₀ s, fun j ↦ ?_, fun j ↦ ?_⟩
          · refine Fin.cases ?_ (fun j ↦ ?_) j
            · simpa using ht₀
            · simpa using (hsT j).1
          · refine Fin.cases ?_ (fun j ↦ ?_) j
            · simpa using (hsT 0).2
            · simpa [← Fin.succ_castSucc] using hs j
      refine ⟨k + 1, by omega, Fin.cons a t, fun i ↦ Fin.cases ha (fun i ↦ hta i) i,
        fun x hx ↦ ?_⟩
      by_cases hRx : R * t₀ ≤ x
      · obtain ⟨i, hi⟩ := ht x ⟨hx, hRx⟩
        exact ⟨i.succ, by simpa using hi⟩
      · push Not at hRx
        have hx0 : 0 < x := lt_of_lt_of_le ha₀ (hT x hx)
        have ht₀0 : 0 < t₀ := lt_of_lt_of_le ha₀ (hT t₀ ht₀)
        have hR : 0 ≤ R := by
          by_contra hR
          push Not at hR
          nlinarith
        refine ⟨0, ?_⟩
        simp only [Fin.cons_zero]
        refine ⟨csInf_le hbdd hx, lt_of_lt_of_le hRx ?_⟩
        nlinarith

end Set

namespace Submodule

variable {K : Type*} [Field K] {ι : Type*}

/-- **A spanning set contains a basis**, indexed by `Fin n` when the span has dimension `n`. -/
theorem exists_basis_subset [Finite ι] {V : Submodule K (ι → K)} {s : Set (ι → K)}
    (hs : Submodule.span K s = V) {n : ℕ} (hn : Module.finrank K V = n) :
    ∃ y : Fin n → ι → K, LinearIndependent K y ∧
      Submodule.span K (Set.range y) = V ∧ ∀ l, y l ∈ s := by
  classical
  obtain ⟨t, hts, hspan, hli⟩ := exists_linearIndependent K s
  have hfin : t.Finite := hli.finite
  have : Fintype t := hfin.fintype
  have hspanV : Submodule.span K t = V := by rw [hspan, hs]
  have hcard : Fintype.card t = n := by
    rw [← hn, ← hspanV, finrank_span_set_eq_card hli]
    exact (Set.toFinset_card t).symm
  obtain ⟨e⟩ : Nonempty (t ≃ Fin n) := ⟨Fintype.equivFinOfCardEq hcard⟩
  refine ⟨fun l ↦ (e.symm l : ι → K), hli.comp e.symm e.symm.injective, ?_, ?_⟩
  · rw [← hspanV]
    congr 1
    ext x
    constructor
    · rintro ⟨l, rfl⟩
      exact (e.symm l).2
    · intro hx
      exact ⟨e ⟨x, hx⟩, by simp⟩
  · intro l
    exact hts (e.symm l).2

variable [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Height.AdmissibleAbsValues K]

omit [DecidableEq ι] in
/-- **The height of a hyperplane is the height of its normal vector** (Bombieri–Gubler's
(7.28)). -/
theorem logHeight_eq_logHeight_of_forall_dotProduct {V : Submodule K (ι → K)} {ζ : ι → K}
    (hζ : ζ ≠ 0) (hV : ∀ x, x ∈ V ↔ ζ ⬝ᵥ x = 0) :
    V.logHeight = Height.logHeight ζ := by
  classical
  set A : Matrix Unit ι K := fun _ ↦ ζ with hA
  have hker : LinearMap.ker A.mulVecLin = V := by
    ext x
    rw [LinearMap.mem_ker, hV x]
    constructor
    · intro h
      exact congrFun h ()
    · intro h
      funext u
      exact h
  have hrow : Submodule.span K (Set.range A.row) = Submodule.span K {ζ} := by
    congr 1
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact rfl
    · intro hx
      exact ⟨(), hx.symm ▸ rfl⟩
  have := Matrix.logHeight_ker_mulVecLin (K := K) A
  rw [hker, hrow, Submodule.logHeight_span_singleton hζ] at this
  exact this

end Submodule

namespace NumberField

open MvPolynomial Height exteriorPower PenultimateMinimum

variable {K : Type*} [Field K] [NumberField K] {ι : Type u} [Fintype ι] [DecidableEq ι]
  [LinearOrder ι] [Nonempty ι]

omit [DecidableEq ι] in
/-- **The height of `V(Q)` is at most a multiple of `log Q`**, for every level: the upper half of
Lemma 7.5.21 without its hypothesis that `Q` be large. -/
theorem logHeight_approxSpan_le {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {cf : AbsoluteValue K ℝ → ι → ℝ} {n : ℕ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1)) :
    ∃ C₆ : ℝ, ∀ Q : ℝ, 1 ≤ Q → Module.finrank K (approxSpan Sfin L cf Q) = n →
      (approxSpan Sfin L cf Q).logHeight
        ≤ (n : ℝ) * (∑ w : InfinitePlace K, (w.mult : ℝ) * cMax cf w.1
            + ∑ w ∈ Sfin, cMax cf w.1) * Real.log Q + C₆ := by
  obtain ⟨C, hC1, hC⟩ := exists_one_le_forall_mulHeight_plucker_le (c := cf) (n := n) hLinf hLfin
  refine ⟨Real.log C, fun Q hQ hrank ↦ ?_⟩
  have hQ0 : (0 : ℝ) < Q := by linarith
  obtain ⟨y, hymem, hyli, hyspan⟩ :=
    Submodule.exists_linearIndependent_fin (s := approxDomain Sfin L cf Q) (n := n) hrank
  have hVeq : Submodule.span K (Set.range y) = approxSpan Sfin L cf Q := hyspan
  have hHeq : (approxSpan Sfin L cf Q).logHeight
      = Real.log (Height.mulHeight (plucker n y)) := by
    rw [← hVeq, Submodule.logHeight_eq_log_mulHeight, Submodule.mulHeight_span_range hyli]
  have hH1 : 1 ≤ Height.mulHeight (plucker n y) := Height.one_le_mulHeight _
  rw [hHeq]
  refine le_trans (Real.log_le_log (by linarith) (hC Q hQ y hyli hymem)) (le_of_eq ?_)
  rw [Real.log_mul (by linarith : C ≠ 0) (Real.rpow_pos_of_pos hQ0 _).ne', Real.log_rpow hQ0]
  ring


/-! ### The parameters of Steps IV and VI

Everything the proof chooses before it sees a chain, as functions of the dimension `n`, the
number `s` of places of `S`, the margin `ε` and a bound `A` on the weight of the absolute values
of the exponents (`NumberField.approxAbsWeight`). A family of systems of exponents with one bound
`A` shares one chain length and one ratio.
-/

/-- **The `η` of Steps IV and VI**, `min 1 (ε / (8 (n + 1) ^ 2 (A + 1)))`: the weight `A` of the
absolute values of the exponents is charged at most a quarter of `ε`. -/
noncomputable def subspaceEta (n : ℕ) (ε A : ℝ) : ℝ :=
  min 1 (ε / (8 * ((n : ℝ) + 1) ^ 2 * (A + 1)))

/-- **The length of the longest chain of levels Steps IV and VI allow**: no `m + 1` levels of rank
`n` with large spans grow at the rate `2 σ⁻¹`, for `m = ⌈4 log (2 (n + 1) s) / ((n + 1) (n + 2)
η ²)⌉`. It is the number of blocks of the auxiliary polynomial, less one. -/
noncomputable def subspaceChainLength (n s : ℕ) (ε A : ℝ) : ℕ :=
  ⌈4 * Real.log (2 * ((n : ℝ) + 1) * s)
    / (((n : ℝ) + 1) * ((n : ℝ) + 2) * subspaceEta n ε A ^ 2)⌉₊

/-- **The ratio `σ` of consecutive multidegrees**, `(η / 4) ^ (2 ^ m)` with
`m = subspaceChainLength n s ε A`; the levels of a chain grow at the rate `2 σ⁻¹`. -/
noncomputable def subspaceRatio (n s : ℕ) (ε A : ℝ) : ℝ :=
  (subspaceEta n ε A / 4) ^ 2 ^ subspaceChainLength n s ε A

/-- `η` is positive. -/
theorem subspaceEta_pos {n : ℕ} {ε A : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) : 0 < subspaceEta n ε A :=
  lt_min zero_lt_one (div_pos hε (by positivity))

/-- `σ` is positive. -/
theorem subspaceRatio_pos {n s : ℕ} {ε A : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) :
    0 < subspaceRatio n s ε A :=
  pow_pos (div_pos (subspaceEta_pos hε hA) four_pos) _

/-- `σ ≤ 1`. -/
theorem subspaceRatio_le_one {n s : ℕ} {ε A : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) :
    subspaceRatio n s ε A ≤ 1 := by
  have h0 := subspaceEta_pos (n := n) hε hA
  have h1 : subspaceEta n ε A ≤ 1 := min_le_left _ _
  exact pow_le_one₀ (by positivity) (by linarith)

theorem subspaceChainLength_mono {n s s' : ℕ} {ε A : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) (hs : 1 ≤ s)
    (hss : s ≤ s') : subspaceChainLength n s ε A ≤ subspaceChainLength n s' ε A := by
  have hη := subspaceEta_pos (n := n) hε hA
  refine Nat.ceil_mono (div_le_div_of_nonneg_right ?_ (by positivity))
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by norm_num)
  have : (s : ℝ) ≤ s' := by exact_mod_cast hss
  gcongr

theorem subspaceRatio_anti {n s s' : ℕ} {ε A : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) (hs : 1 ≤ s)
    (hss : s ≤ s') : subspaceRatio n s' ε A ≤ subspaceRatio n s ε A := by
  have hη := subspaceEta_pos (n := n) hε hA
  have h1 : subspaceEta n ε A ≤ 1 := min_le_left _ _
  exact pow_le_pow_of_le_one (by positivity) (by linarith)
    (Nat.pow_le_pow_right two_pos (subspaceChainLength_mono hε hA hs hss))

/-- **Layer 5.2's condition at the chain length of Steps IV and VI**:
`4 log (2 (n + 1) s) < (n + 1) (n + 2) η² (m + 1)` for `m = subspaceChainLength n s ε A` and
`η = subspaceEta n ε A`. -/
theorem subspaceChainLength_spec (n s : ℕ) {ε A : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) :
    4 * Real.log (2 * (((n + 1) * s : ℕ) : ℝ)) < ((n : ℝ) + 1) * ((n : ℝ) + 2)
      * subspaceEta n ε A ^ 2 * ((subspaceChainLength n s ε A : ℝ) + 1) := by
  have hη := subspaceEta_pos (n := n) hε hA
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 2) * subspaceEta n ε A ^ 2 := by positivity
  have hmm : 4 * Real.log (2 * ((n : ℝ) + 1) * s)
      / (((n : ℝ) + 1) * ((n : ℝ) + 2) * subspaceEta n ε A ^ 2)
        < (subspaceChainLength n s ε A : ℝ) + 1 :=
    lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  rw [div_lt_iff₀ hpos] at hmm
  have e : 2 * (((n + 1) * s : ℕ) : ℝ) = 2 * ((n : ℝ) + 1) * s := by push_cast; ring
  rw [e]
  linarith only [hmm, hpos]

/-! ### The generalized Roth lemma as an input

Steps IV and VI use Layer 5.3 once, as a black box: for `m + 1 = subspaceChainLength n s ε A + 1`
blocks of `n + 1` variables, multidegrees falling by a ratio `σ`, and forms of large height, the
index of the auxiliary polynomial along the forms is at most `(m + 1) η / 2`. Everything after
(the interval result, the thresholds and the counts) depends on the lemma only through `σ` and
the height cost. `NumberField.SubspaceRoth` packages these, so that a sharper Roth lemma
(Evertse's, in `QuantitativeSubspace/`) can be run through the same proof.
-/

/-- **The parameters of a generalized Roth lemma for Steps IV and VI**, as functions of the
dimension `n`, the number `s` of places of `S`, the margin `ε` and the bound `A` on the absolute
weight: a ratio `0 < σ ≤ 1` of consecutive multidegrees, which may only shrink as `s` grows, and
the factor `F` and the weight `g` of the height cost `F (h(P) + g (m + 1) d₀ [K : ℚ])`. They are
all that the interval result, the thresholds and the counts see of the lemma. -/
structure RothParams where
  /-- The ratio `σ` of consecutive multidegrees. -/
  ratio : ℕ → ℕ → ℝ → ℝ → ℝ
  /-- The factor `F` of the height cost. -/
  factor : ℕ → ℕ → ℝ → ℝ → ℝ
  /-- The weight `g` of the degree in the height cost. -/
  shift : ℕ → ℕ → ℝ → ℝ → ℝ
  ratio_pos {n s : ℕ} {ε A : ℝ} : 0 < ε → 0 ≤ A → 0 < ratio n s ε A
  ratio_le_one {n s : ℕ} {ε A : ℝ} : 0 < ε → 0 ≤ A → ratio n s ε A ≤ 1
  ratio_anti {n s s' : ℕ} {ε A : ℝ} : 0 < ε → 0 ≤ A → 1 ≤ s → s ≤ s' →
    ratio n s' ε A ≤ ratio n s ε A
  factor_nonneg {n s : ℕ} {ε A : ℝ} : 0 < ε → 0 ≤ A → 0 ≤ factor n s ε A
  shift_nonneg {n s : ℕ} {ε A : ℝ} : 0 < ε → 0 ≤ A → 0 ≤ shift n s ε A

/-- **A generalized Roth lemma for Steps IV and VI**: for the parameters `σ`, `F`, `g`, a nonzero
multihomogeneous polynomial in `m + 1 = subspaceChainLength n s ε A + 1` blocks of `n + 1`
variables, with multidegrees falling by `σ` and forms of height cost at most
`F (h(P) + g (m + 1) d₀ [K : ℚ])`, has index at most `(m + 1) η / 2` along the forms, where
`η = subspaceEta n ε A`. Bombieri–Gubler's Lemma 7.5.19 is one
(`NumberField.SubspaceRoth.bombieriGubler`). -/
structure SubspaceRoth (K : Type v) [Field K] [NumberField K] extends RothParams where
  /-- The generalized Roth lemma itself. -/
  formIndex_le {ι : Type u} [Fintype ι] [DecidableEq ι] {n s : ℕ} {ε A : ℝ} (hn : 1 ≤ n)
    (hcard : Fintype.card ι = n + 1) (hε : 0 < ε) (hA : 0 ≤ A)
    {d : Fin (subspaceChainLength n s ε A + 1) → ℕ} (hd : ∀ h, 1 ≤ d h)
    (hratio : ∀ h : Fin (subspaceChainLength n s ε A),
      (d h.succ : ℝ) ≤ ratio n s ε A * d h.castSucc)
    {P : MvPolynomial (Fin (subspaceChainLength n s ε A + 1) × ι) K} (hP0 : P ≠ 0)
    (hP : MvPolynomial.IsMultiHomogeneous d P)
    {M : Fin (subspaceChainLength n s ε A + 1) → ι → K} (hM : ∀ h, M h ≠ 0)
    (hheight : ∀ h, factor n s ε A * (P.logHeight + shift n s ε A
        * ((subspaceChainLength n s ε A : ℝ) + 1) * d 0 * Height.totalWeight K)
      ≤ d h * Height.logHeight (M h)) :
    MvPolynomial.formIndex (fun h ↦ (d h : ℝ)) M P
      ≤ ENNReal.ofReal (((subspaceChainLength n s ε A : ℝ) + 1) * subspaceEta n ε A / 2)

/-- **The parameters of Bombieri–Gubler's generalized Roth lemma**: the ratio
`σ = (η / 4) ^ (2 ^ m)` and the height cost `n σ⁻¹ (h(P) + 4 (m + 1) d₀ [K : ℚ])`. -/
noncomputable def RothParams.bombieriGubler : RothParams where
  ratio := subspaceRatio
  factor n s ε A := n * (subspaceRatio n s ε A)⁻¹
  shift _ _ _ _ := 4
  ratio_pos := subspaceRatio_pos
  ratio_le_one := subspaceRatio_le_one
  ratio_anti := subspaceRatio_anti
  factor_nonneg hε hA := mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.2 (subspaceRatio_pos hε hA).le)
  shift_nonneg _ _ := by norm_num

/-- **Bombieri–Gubler's generalized Roth lemma** (Lemma 7.5.19, Layer 5.3) as an input of Steps
IV and VI, with the parameters `NumberField.RothParams.bombieriGubler`. -/
noncomputable def SubspaceRoth.bombieriGubler (K : Type v) [Field K] [NumberField K] :
    SubspaceRoth.{u} K where
  toRothParams := RothParams.bombieriGubler
  formIndex_le {ι} _ _ n s ε A hn hcard hε hA d hd hratio P hP0 hP M hM hheight := by
    dsimp only [RothParams.bombieriGubler] at hratio hheight
    set m := subspaceChainLength n s ε A
    set η := subspaceEta n ε A
    set σ := subspaceRatio n s ε A
    have hη0 : 0 < η := subspaceEta_pos hε hA
    have hη1 : η ≤ 1 := min_le_left _ _
    have hη40 : (0 : ℝ) < η / 4 := by linarith
    have hσ0 : 0 < σ := subspaceRatio_pos hε hA
    have hσ1 : σ ≤ 1 / 2 := by
      have h1 : σ ≤ (η / 4) ^ 1 :=
        pow_le_pow_of_le_one hη40.le (by linarith) Nat.one_le_two_pow
      rw [pow_one] at h1
      linarith
    have hσrpow : σ ^ ((1 / 2 : ℝ) ^ m) = η / 4 := by
      rw [show σ = (η / 4) ^ (2 ^ m) from rfl, ← Real.rpow_natCast (η / 4) (2 ^ m),
        ← Real.rpow_mul hη40.le]
      have hmul : ((2 ^ m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m = 1 := by
        push_cast
        rw [← mul_pow]
        norm_num
      rw [hmul, Real.rpow_one]
    have h := MvPolynomial.formIndex_le_of_degree_ratio hn hcard hd hσ0 hσ1 hratio hP0 hP
      (fun h ↦ le_rfl) hM fun h ↦ (le_of_eq (by ring)).trans (hheight h)
    rw [hσrpow] at h
    exact h.trans (le_of_eq (congrArg ENNReal.ofReal (by ring)))

/-- **A generalized Roth lemma at given parameters**: for `m + 1` blocks of `n + 1` variables,
multidegrees falling by the ratio `σ` and forms of height cost at most
`F (h(P) + g (m + 1) d₀ [K : ℚ])`, a nonzero multihomogeneous polynomial has index at most
`(m + 1) η / 2` along the forms. A `NumberField.SubspaceRoth` gives it at the chain length
`subspaceChainLength n s ε A` and the `η = subspaceEta n ε A` of Steps IV and VI
(`NumberField.SubspaceRoth.rothLemmaAt`); Evertse's lemma gives it at every `m` and `η ≤ 1`. -/
def RothLemmaAt (K : Type v) [Field K] [NumberField K] (n m : ℕ) (η σ F g : ℝ) : Prop :=
  ∀ (ι : Type u) [Fintype ι] [DecidableEq ι], Fintype.card ι = n + 1 →
    ∀ {d : Fin (m + 1) → ℕ}, (∀ h, 1 ≤ d h) →
    (∀ h : Fin m, (d h.succ : ℝ) ≤ σ * d h.castSucc) →
    ∀ {P : MvPolynomial (Fin (m + 1) × ι) K}, P ≠ 0 → MvPolynomial.IsMultiHomogeneous d P →
    ∀ {M : Fin (m + 1) → ι → K}, (∀ h, M h ≠ 0) →
    (∀ h, F * (P.logHeight + g * ((m : ℝ) + 1) * d 0 * Height.totalWeight K)
      ≤ d h * Height.logHeight (M h)) →
    MvPolynomial.formIndex (fun h ↦ (d h : ℝ)) M P ≤ ENNReal.ofReal (((m : ℝ) + 1) * η / 2)

/-- A `NumberField.SubspaceRoth` is a generalized Roth lemma at the parameters of Steps IV and VI:
`m = subspaceChainLength n s ε A`, `η = subspaceEta n ε A` and its own `σ`, `F`, `g`. -/
theorem SubspaceRoth.rothLemmaAt (R : SubspaceRoth.{u} K) {n s : ℕ} {ε A : ℝ} (hn : 1 ≤ n)
    (hε : 0 < ε) (hA : 0 ≤ A) :
    RothLemmaAt.{u} K n (subspaceChainLength n s ε A) (subspaceEta n ε A) (R.ratio n s ε A)
      (R.factor n s ε A) (R.shift n s ε A) :=
  fun _ _ _ hcard _ hd hratio _ hP0 hP _ hM hheight ↦
    R.formIndex_le hn hcard hε hA hd hratio hP0 hP hM hheight

variable (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) in
/-- **The number of distinct forms** at the places of `S`. Steps IV and VI measure the number of
blocks against it (Layer 5.2 imposes one family of conditions per form), not against `|S|`. -/
noncomputable def formCount : ℕ :=
  (Set.range fun q : (InfinitePlace K ⊕ ↥Sfin) × ι ↦ L (sPlace Sfin q.1) q.2).ncard

omit [DecidableEq ι] [LinearOrder ι] [Nonempty ι] in
/-- There are at most `#ι |S|` distinct forms. -/
theorem formCount_le (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) :
    formCount Sfin L ≤ Fintype.card ι * (Fintype.card (InfinitePlace K) + #Sfin) := by
  classical
  rw [formCount, ← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans_eq ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_coe, mul_comm]

variable (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) in
/-- **The constant `C₂` of the auxiliary polynomial** of Layer 5.2, for the matrices of the forms
at the places of `S`: `log |D_K| / 2 + d #ι / 2 + d log #ι + log H(y)`, where `y` collects the
entries of the inverse matrices and `1`. -/
noncomputable def auxHeightConst : ℝ :=
  2⁻¹ * Real.log |(NumberField.discr K : ℝ)|
    + ((Module.finrank ℚ K : ℝ) / 2 * Fintype.card ι
      + Height.totalWeight K * Real.log (Fintype.card ι)
      + Real.log (Height.mulHeight
          (Sum.elim (fun p : (InfinitePlace K ⊕ ↥Sfin) × ι × ι ↦
            ((formMatrix L (sPlace Sfin p.1))⁻¹) p.2.1 p.2.2) (fun _ : Unit ↦ (1 : K)))))

variable (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) in
/-- **The level `Qlow` of Steps IV and VI at given parameters**: as `chainThreshold`, for the
chain length `m`, the `η` of the auxiliary polynomial, Siegel's exponent `q` (the auxiliary
polynomial's height constant is charged as `q · auxHeightConst`), the margin `ε` and the height
cost `F (h(P) + g (m + 1) d₀ [K : ℚ])` of the Roth lemma given directly. -/
noncomputable def chainThresholdAt (n m : ℕ) (η q ε F g C₅ : ℝ) : ℝ :=
  max 1 (max (8 * ((n : ℝ) + 1) *
      max ((Height.totalWeight K : ℝ) * Real.log (2 * ((n : ℝ) + 1) * (n : ℝ))
        + max (q * auxHeightConst Sfin L) 0
        + 2 * ∑ θ, Real.log (Height.mulHeight₁
            (refFamily L Sfin ⌈2 * (n : ℝ) / η + 1⌉₊ θ))) 0 / ε)
    (8 * ((Fintype.card (InfinitePlace K) + Sfin.card : ℕ) : ℝ) *
      (F * ((m : ℝ) + 1) * (max (q * auxHeightConst Sfin L) 0 + g * (Height.totalWeight K : ℝ))
        + max C₅ 0) / ε))

variable (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) in
/-- **The level `Qlow` of Steps IV and VI**, as a formula in `n`, `|S|`, the form count `s`, `ε`,
`A`, `C₅`, the height cost of the Roth lemma `R`, the constant `auxHeightConst` of the auxiliary
polynomial and the heights of the reference family `refFamily` (the entries of the inverse
matrices and the integers up to `⌈2 n / η + 1⌉`). -/
noncomputable def chainThreshold (R : RothParams) (n s : ℕ) (ε A C₅ : ℝ) : ℝ :=
  max 1 (max (8 * ((n : ℝ) + 1) *
      max ((Height.totalWeight K : ℝ) * Real.log (2 * ((n : ℝ) + 1) * (n : ℝ))
        + max (auxHeightConst Sfin L) 0
        + 2 * ∑ θ, Real.log (Height.mulHeight₁
            (refFamily L Sfin ⌈2 * (n : ℝ) / subspaceEta n ε A + 1⌉₊ θ))) 0 / ε)
    (8 * ((Fintype.card (InfinitePlace K) + Sfin.card : ℕ) : ℝ) *
      (R.factor n s ε A * ((subspaceChainLength n s ε A : ℝ) + 1) *
          (max (auxHeightConst Sfin L) 0 + R.shift n s ε A * (Height.totalWeight K : ℝ))
        + max C₅ 0) / ε))

variable (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) in
/-- **The threshold of the interval form of Layer 5.6**: `max 1 (max Qlow (C₄ / ε))`, with
`Qlow = chainThreshold` at `C₅ = |s log κ⁻¹ + d log n!|` for `κ = normalKappa` and
`C₄ = 4 ((d + |Sfin|) log patternConst + log (2 patternHeightBound)) + 1`. -/
noncomputable def penultimateThreshold (R : RothParams) (n s : ℕ) (ε A : ℝ) : ℝ :=
  max 1 (max (chainThreshold Sfin L R n s ε A
      |((Fintype.card (InfinitePlace K) + #Sfin : ℕ) : ℝ) * Real.log (normalKappa n Sfin L)⁻¹
        + (Height.totalWeight K : ℝ) * Real.log n.factorial|)
    ((4 * ((Height.totalWeight K + #Sfin : ℕ) * Real.log (patternConst Sfin L)
      + Real.log (2 * patternHeightBound Sfin L)) + 1) / ε))

variable (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) in
/-- **The threshold of the interval form of Layer 5.6 at given parameters**: as
`penultimateThreshold`, with `chainThresholdAt` for the chain length `m`, `η`, Siegel's exponent
`q`, and the height cost `F`, `g` of the Roth lemma. -/
noncomputable def penultimateThresholdAt (n m : ℕ) (η q ε F g : ℝ) : ℝ :=
  max 1 (max (chainThresholdAt Sfin L n m η q ε F g
      |((Fintype.card (InfinitePlace K) + #Sfin : ℕ) : ℝ) * Real.log (normalKappa n Sfin L)⁻¹
        + (Height.totalWeight K : ℝ) * Real.log n.factorial|)
    ((4 * ((Height.totalWeight K + #Sfin : ℕ) * Real.log (patternConst Sfin L)
      + Real.log (2 * patternHeightBound Sfin L)) + 1) / ε))

omit [LinearOrder ι] [Nonempty ι] in
/-- `chainThreshold` is `chainThresholdAt` at the parameters of Steps IV and VI. -/
theorem chainThreshold_eq_at (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (R : RothParams) (n s : ℕ) (ε A C₅ : ℝ) :
    chainThreshold Sfin L R n s ε A C₅ = chainThresholdAt Sfin L n (subspaceChainLength n s ε A)
      (subspaceEta n ε A) 1 ε (R.factor n s ε A) (R.shift n s ε A) C₅ := by
  simp only [chainThreshold, chainThresholdAt, one_mul]

omit [Nonempty ι] in
/-- `penultimateThreshold` is `penultimateThresholdAt` at the parameters of Steps IV and VI. -/
theorem penultimateThreshold_eq_at (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (R : RothParams) (n s : ℕ) (ε A : ℝ) :
    penultimateThreshold Sfin L R n s ε A = penultimateThresholdAt Sfin L n
      (subspaceChainLength n s ε A) (subspaceEta n ε A) 1 ε (R.factor n s ε A)
      (R.shift n s ε A) := by
  rw [penultimateThreshold, chainThreshold_eq_at]; rfl

/-- **No chain of levels of rank `n` whose heights grow with the level, at given parameters.**
The whole of Bombieri–Gubler's Steps IV and VI with every choice the proof makes before it sees a
chain handed to the caller: a chain length `m`, the `η` of the auxiliary polynomial and a
generalized Roth lemma `RothLemmaAt K n m η σ F g` at them. The proof uses `m` and `η` only
through two inequalities: Layer 5.2's condition `log ((q + 1) / q · f) < (m + 1) · layerRate n η`
(the variance form of the Chernoff bound, with Siegel's lemma at the exponent `q ≥ 1`, i.e. at
most `q / (q + 1)` as many conditions as unknowns; at `q = 1` the book's
`4 log (2 f) < (n + 1) (n + 2) η² (m + 1)` implies it), for a bound `f` on the number of distinct
forms, and the budget of the final comparison, the weight over `n + 1` plus the deviation error
`η · approxDevWeight` at most `-ε / (4 (n + 1))`. The deviation weight reads Layer 5.2's pattern
with the sum of the ratios pinned by the multidegree (`PenultimateMinimum.sum_mul_le_of_pattern`);
it is at most the book's `2 n AW` (`NumberField.budget_dev_of_abs`), and at `n = 1` it charges
only `2 |c₁ - c₂|` per place where some exponent is nonnegative. The exponent `q` costs only a
factor `q` on the height constant of the auxiliary polynomial inside the threshold. The margin `ε`
is the one of the height bound `ε log Q / (4 |S|) - C₅`, and `Qlow = chainThresholdAt`. At `n = 1`
these are (11) and (12) of [Ste26], with items (c)–(g) there. -/
theorem exists_forall_not_chain_of_rothLemmaAt {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card ι = n + 1) {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {cf : AbsoluteValue K ℝ → ι → ℝ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) {m : ℕ} {η σ F g : ℝ} (hη0 : 0 < η) (hσ0 : 0 < σ) (hF0 : 0 ≤ F)
    (hg0 : 0 ≤ g) (hR : RothLemmaAt.{u} K n m η σ F g)
    (hbudget : approxWeight Sfin cf / ((n : ℝ) + 1)
      + η * approxDevWeight Sfin cf ≤ -(ε / (4 * ((n : ℝ) + 1))))
    {f : ℕ} (hf : formCount Sfin L ≤ f) {q : ℝ} (hq : 1 ≤ q)
    (hm : Real.log ((q + 1) / q * (f : ℝ)) < ((m : ℝ) + 1) * Finset.layerRate n η)
    (C₅ : ℝ) :
    ∃ Qlow : ℝ, Qlow = chainThresholdAt Sfin L n m η q ε F g C₅ ∧
      ∀ Q : Fin (m + 1) → ℝ, (∀ h, 1 < Q h) →
        (∀ h, Qlow ≤ Real.log (Q h)) →
        (∀ h : Fin m, 2 * σ⁻¹ * Real.log (Q h.castSucc) ≤ Real.log (Q h.succ)) →
        (∀ h, Module.finrank K (approxSpan Sfin L cf (Q h)) = n) →
        (∀ h, ε * Real.log (Q h)
              / (4 * ((Fintype.card (InfinitePlace K) + Sfin.card : ℕ) : ℝ)) - C₅
            ≤ (approxSpan Sfin L cf (Q h)).logHeight) → False := by
  classical
  set AW : ℝ := approxAbsWeight Sfin cf with hAWdef
  have hAW0 : 0 ≤ AW := approxAbsWeight_nonneg Sfin cf
  -- the matrices of the forms at the places of `S`
  set Af : (InfinitePlace K ⊕ ↥Sfin) → Matrix ι ι K :=
    fun a ↦ formMatrix L (sPlace Sfin a) with hAfdef
  have hAf : ∀ a, IsUnit (Af a).det := by
    rintro (w | w)
    · exact isUnit_det_formMatrix (hLinf w)
    · exact isUnit_det_formMatrix (hLfin w w.2)
  -- the number of blocks, against the number of distinct forms
  set Scard : ℝ := ((Fintype.card (InfinitePlace K) + Sfin.card : ℕ) : ℝ) with hScard
  set Fset : Set (Dual K (ι → K)) :=
    Set.range fun q : (InfinitePlace K ⊕ ↥Sfin) × ι ↦ L (sPlace Sfin q.1) q.2 with hFset
  set rep : ↥Fset → (InfinitePlace K ⊕ ↥Sfin) × ι := fun f ↦ f.2.choose with hrepdef
  have hrep : ∀ v i, ∃ f, Af (rep f).1 (rep f).2 = Af v i := by
    intro v i
    set f₀ : ↥Fset := ⟨L (sPlace Sfin v) i, (v, i), rfl⟩
    have h : L (sPlace Sfin (rep f₀).1) (rep f₀).2 = L (sPlace Sfin v) i := f₀.2.choose_spec
    refine ⟨f₀, funext fun j ↦ ?_⟩
    rw [hAfdef]
    simp only [formMatrix_apply]
    rw [h]
  have hFcard : (Fintype.card ↥Fset : ℝ) ≤ f := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    exact_mod_cast hf
  have hFpos : (0 : ℝ) < Fintype.card ↥Fset := by
    have : Nonempty ↥Fset := ⟨⟨_, ⟨(Sum.inl (Classical.arbitrary _), Classical.arbitrary ι),
      rfl⟩⟩⟩
    exact_mod_cast Fintype.card_pos
  -- Layer 5.2: the auxiliary polynomial
  have hq0 : 0 < q := by linarith
  have hmκ : Real.log ((q + 1) / q * (Fintype.card ↥Fset : ℝ))
      < (Fintype.card (Fin (m + 1)) : ℕ) * Finset.layerRate n η := by
    rw [Fintype.card_fin]
    push_cast
    refine lt_of_le_of_lt ?_ hm
    have h2 : (q + 1) / q * (Fintype.card ↥Fset : ℝ) ≤ (q + 1) / q * (f : ℝ) :=
      mul_le_mul_of_nonneg_left hFcard (by positivity)
    linarith only [Real.log_le_log (by positivity) h2]
  obtain ⟨C₂₀, C₃, hC₂eq, D₀, haux⟩ :=
    MvPolynomial.exists_ne_zero_isMultiHomogeneous_hasseDeriv_eq_zero_of_layerRate
      (κ := Fin (m + 1)) hn hcard Af hAf rep hrep hη0 hq0 hmκ
  -- Siegel's exponent is charged on the whole constant `auxHeightConst`
  set C₂ : ℝ := q * auxHeightConst Sfin L with hC₂def
  have hC₂le : C₂₀ ≤ C₂ := by
    have hdisc0 : (0 : ℝ) ≤ Real.log |(NumberField.discr K : ℝ)| := by
      refine Real.log_nonneg ?_
      have h : (1 : ℤ) ≤ |NumberField.discr K| :=
        Int.one_le_abs (NumberField.discr_ne_zero (K := K))
      calc (1 : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
        _ ≤ ((|NumberField.discr K| : ℤ) : ℝ) := by exact_mod_cast h
        _ = |(NumberField.discr K : ℝ)| := by push_cast; rfl
    rw [hC₂eq, hC₂def, auxHeightConst]
    nlinarith
  -- the constants of the final comparison
  set tw : ℝ := (Height.totalWeight K : ℝ) with htwdef
  set B : ℕ := ⌈2 * (n : ℝ) / η + 1⌉₊ with hBdef
  set Hβ : ℝ := ∑ θ, Real.log (Height.mulHeight₁ (refFamily L Sfin B θ)) with hHβdef
  set Ca : ℝ := 2 * tw * ((n : ℝ) + 1) with hCadef
  set Cb : ℝ :=
    max (tw * Real.log (2 * ((n : ℝ) + 1) * (n : ℝ)) + max C₂ 0 + 2 * Hβ) 0 with hCbdef
  set K₁ : ℝ := F * ((m : ℝ) + 1) * (max C₂ 0 + g * tw) with hK1def
  set Qlow : ℝ :=
    max 1 (max (8 * ((n : ℝ) + 1) * Cb / ε) (8 * Scard * (K₁ + max C₅ 0) / ε)) with hQlowdef
  refine ⟨Qlow, by rw [hQlowdef, hK1def, hCbdef, hC₂def]; rfl, ?_⟩
  intro Q hQ1 hQlowh hgrow hrank hhgt
  have hlk : 1 + n = Fintype.card ι := by rw [hcard]; ring
  set q : Fin (m + 1) → ℝ := fun h ↦ Real.log (Q h) with hqdef
  have hq0 : ∀ h, 0 < q h := fun h ↦ Real.log_pos (hQ1 h)
  have hQlow1 : (1 : ℝ) ≤ Qlow := le_max_left _ _
  set Qsum : ℝ := ∑ h, q h with hQsumdef
  have hqQsum : ∀ h, q h ≤ Qsum :=
    fun h ↦ Finset.single_le_sum (fun h' _ ↦ (hq0 h').le) (Finset.mem_univ h)
  -- a basis of each `V(Q h)` inside the domain, and its normal vector
  have hbasis : ∀ h, ∃ yb : Fin n → ι → K, LinearIndependent K yb ∧
      Submodule.span K (Set.range yb) = approxSpan Sfin L cf (Q h) ∧
      ∀ l, yb l ∈ approxDomain Sfin L cf (Q h) :=
    fun h ↦ Submodule.exists_basis_subset rfl (hrank h)
  choose yb hyb_li hyb_span hyb_mem using hbasis
  have hnormal : ∀ h, ∃ ζ : ι → K, ζ ≠ 0 ∧
      ∀ x, x ∈ approxSpan Sfin L cf (Q h) ↔ ζ ⬝ᵥ x = 0 := by
    intro h
    obtain ⟨ζ, hζ0, hζV, -⟩ := Submodule.exists_normal (hyb_li h) (hyb_span h) hlk
    exact ⟨ζ, hζ0, hζV⟩
  choose M hM0 hMV using hnormal
  have hMh : ∀ h, Height.logHeight (M h) = (approxSpan Sfin L cf (Q h)).logHeight :=
    fun h ↦ (Submodule.logHeight_eq_logHeight_of_forall_dotProduct (hM0 h) (hMV h)).symm
  -- the degree parameter `D`
  set D₁ : ℝ := max (max ((D₀ : ℝ) * Qsum) (2 * Qsum / σ)) (8 * Scard * K₁ / ε) with hD1def
  have htw0 : (0 : ℝ) ≤ tw := Nat.cast_nonneg _
  have hCa0 : (0 : ℝ) ≤ Ca := by positivity
  have hεc : (0 : ℝ) < ε / (8 * ((n : ℝ) + 1)) := by positivity
  obtain ⟨D, hDD₁, hD0, hDlog⟩ := Real.exists_le_and_mul_log_add_lt
    (B := Ca) (E := Cb + Qsum * AW / ((m : ℝ) + 1)) (D₁ := D₁) hCa0 hεc
  -- the multidegree
  set d : Fin (m + 1) → ℕ := fun h ↦ ⌈D / q h⌉₊ with hddef
  have hdq : ∀ h, D ≤ (d h : ℝ) * q h := by
    intro h
    have h1 : D / q h ≤ (d h : ℝ) := Nat.le_ceil _
    rwa [div_le_iff₀ (hq0 h)] at h1
  have hdq' : ∀ h, (d h : ℝ) * q h ≤ D + q h := by
    intro h
    have hqne : q h ≠ 0 := (hq0 h).ne'
    have h1 : (d h : ℝ) < D / q h + 1 := Nat.ceil_lt_add_one (div_pos hD0 (hq0 h)).le
    have h2 : ((d h : ℝ)) * q h ≤ (D / q h + 1) * q h :=
      mul_le_mul_of_nonneg_right h1.le (hq0 h).le
    have h3 : (D / q h + 1) * q h = D + q h := by field_simp
    linarith
  have hdpos : ∀ h, 0 < d h := fun h ↦ Nat.ceil_pos.mpr (div_pos hD0 (hq0 h))
  have hd1 : ∀ h, 1 ≤ d h := hdpos
  have hdD₀ : ∀ h, D₀ ≤ d h := by
    intro h
    have hbig : (D₀ : ℝ) * Qsum ≤ D :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hDD₁
    have h1 : (D₀ : ℝ) ≤ D / q h := by
      rw [le_div_iff₀ (hq0 h)]
      have : (D₀ : ℝ) * q h ≤ (D₀ : ℝ) * Qsum :=
        mul_le_mul_of_nonneg_left (hqQsum h) (Nat.cast_nonneg _)
      linarith
    exact_mod_cast le_trans h1 (Nat.le_ceil _)
  have hratio : ∀ h : Fin m, (d h.succ : ℝ) ≤ σ * d h.castSucc := by
    intro h
    have hDσ : 2 * Qsum / σ ≤ D :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hDD₁
    have hA2 : 2 * Qsum ≤ σ * D := by
      rw [div_le_iff₀ hσ0, mul_comm] at hDσ
      linarith
    have h2qc : 2 * q h.castSucc ≤ σ * D := by linarith [hqQsum h.castSucc]
    exact ceil_div_le_mul_ceil_div hσ0 hD0 (hq0 h.castSucc) (hq0 h.succ) (hgrow h) h2qc
  -- Layer 5.2 at this multidegree
  obtain ⟨P, hP0, hPhom, hPh₀, -, hPvan⟩ := haux d hdD₀
  have hPh : P.logHeight ≤ C₂ * ∑ h, (d h : ℝ) :=
    hPh₀.trans (mul_le_mul_of_nonneg_right hC₂le
      (Finset.sum_nonneg fun h _ ↦ Nat.cast_nonneg _))
  set Dsum : ℝ := ∑ h, (d h : ℝ) with hDsumdef
  have hQlowpos : (0 : ℝ) < Qlow := lt_of_lt_of_le zero_lt_one hQlow1
  have hdle : ∀ h, (d h : ℝ) ≤ D / Qlow + 1 := by
    intro h
    have h1 : (d h : ℝ) < D / q h + 1 := Nat.ceil_lt_add_one (div_pos hD0 (hq0 h)).le
    have h2 : D / q h ≤ D / Qlow := div_le_div_of_nonneg_left hD0.le hQlowpos (hQlowh h)
    linarith
  have hDsum0 : 0 ≤ Dsum := Finset.sum_nonneg fun h _ ↦ Nat.cast_nonneg _
  have hDsumle : Dsum ≤ ((m : ℝ) + 1) * (D / Qlow + 1) := by
    calc Dsum ≤ ∑ _h : Fin (m + 1), (D / Qlow + 1) := Finset.sum_le_sum fun h _ ↦ hdle h
      _ = ((m : ℝ) + 1) * (D / Qlow + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hK10 : 0 ≤ K₁ := by
    rw [hK1def]
    have : (0 : ℝ) ≤ max C₂ 0 + g * tw := by positivity
    positivity
  have hScard0 : (0 : ℝ) < Scard := by
    rw [hScard]
    have : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
    have hc : 0 < Fintype.card (InfinitePlace K) + Sfin.card := by omega
    exact_mod_cast hc
  have hr0 : (0 : ℝ) ≤ D / Qlow := (div_pos hD0 hQlowpos).le
  have hQne : Qlow ≠ 0 := hQlowpos.ne'
  have hrrQ : D / Qlow * Qlow = D := by field_simp
  have hPle : P.logHeight ≤ max C₂ 0 * Dsum :=
    le_trans hPh (mul_le_mul_of_nonneg_right (le_max_left _ _) hDsum0)
  have hQbig : 8 * Scard * (K₁ + max C₅ 0) / ε ≤ Qlow :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hDbig : 8 * Scard * K₁ / ε ≤ D := le_trans (le_max_right _ _) hDD₁
  -- the height hypothesis of the generalized Roth lemma
  have hheight53 : ∀ h, F * (P.logHeight + g * ((m : ℝ) + 1) * (d 0 : ℝ) * tw)
      ≤ (d h : ℝ) * Height.logHeight (M h) := by
    intro h
    have hlow : ε * q h / (4 * Scard) - C₅ ≤ Height.logHeight (M h) := by
      rw [hMh h]; exact hhgt h
    have hlhs : F * (P.logHeight + g * ((m : ℝ) + 1) * (d 0 : ℝ) * tw)
        ≤ K₁ * (D / Qlow + 1) := by
      have hPle2 : P.logHeight ≤ max C₂ 0 * (((m : ℝ) + 1) * (D / Qlow + 1)) :=
        le_trans hPle (mul_le_mul_of_nonneg_left hDsumle (le_max_right _ _))
      have hd0 : g * ((m : ℝ) + 1) * (d 0 : ℝ) * tw
          ≤ g * ((m : ℝ) + 1) * (D / Qlow + 1) * tw :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hdle 0) (by positivity)) htw0
      have hmul := mul_le_mul_of_nonneg_left (add_le_add hPle2 hd0) hF0
      refine le_trans hmul (le_of_eq ?_)
      rw [hK1def]; ring
    exact le_mul_of_le_mul_div_add_one hε hScard0 hQlowpos hD0 (hq0 h) (hQlowh h)
      (Height.logHeight_nonneg _) (le_max_left C₅ 0) (le_max_right C₅ 0) hQbig hDbig hlow
      (Nat.le_ceil _) hlhs
  -- Layer 5.3: the index of `P` along the forms is small
  have hindex2 : MvPolynomial.formIndex (fun h ↦ (d h : ℝ)) M P
      ≤ ENNReal.ofReal (((m : ℝ) + 1) * η / 2) :=
    hR ι hcard hd1 hratio hP0 hPhom hM0 hheight53
  have ht0 : (0 : ℝ) ≤ ((m : ℝ) + 1) * η / 2 := by positivity
  -- the bridge: a derivative of small order surviving on `V(Q 0) × ⋯ × V(Q m)`
  have hyspan : ∀ (h : Fin (m + 1)) (x : ι → K), ∑ i, M h i * x i = 0 →
      x ∈ Submodule.span K (Set.range (yb h)) := by
    intro h x hx
    rw [hyb_span h, hMV h]
    exact hx
  obtain ⟨I, hIsum, hIne⟩ :=
    MvPolynomial.exists_linSubst_hasseDeriv_ne_zero_of_formIndex_le
      (fun h ↦ (Nat.cast_nonneg (d h) : (0 : ℝ) ≤ (d h : ℝ))) hM0 hyspan hP0 ht0 hindex2
  -- Layer 5.5: a small point at which a further derivative does not vanish
  have hI2 : ∑ h, (∑ i, (I (h, i) : ℝ)) / (d h : ℝ)
      ≤ (Fintype.card (Fin (m + 1)) : ℝ) * η / 2 := by
    rw [Fintype.card_fin]
    push_cast
    linarith only [hIsum]
  obtain ⟨z, hz, I', -, hI'sum, hne'⟩ :=
    MvPolynomial.exists_eval_hasseDeriv_ne_zero_of_sum_div_le hPhom yb hη0 I hI2 hIne
  have hzB : ∀ h l, (z h l).natAbs ≤ B := by
    intro h l
    have h1 : ((z h l).natAbs : ℝ) ≤ 2 * (Fintype.card (Fin n) : ℝ) / η + 1 := hz h l
    rw [Fintype.card_fin] at h1
    have h2 : 2 * (n : ℝ) / η + 1 ≤ (B : ℝ) := by rw [hBdef]; exact Nat.le_ceil _
    exact_mod_cast le_trans h1 h2
  -- the vanishing pattern of Layer 5.2, read as one linear bound per place: every ratio lies above
  -- the lower end of the interval, and their sum is pinned by the multidegree
  have hcardR : (Fintype.card ι : ℝ) = (n : ℝ) + 1 := by rw [hcard]; push_cast; ring
  set t : ℝ := ∑ h, (∑ i, (I' (h, i) : ℝ)) / (d h : ℝ) with htdef
  have htη : t ≤ ((m : ℝ) + 1) * η := by
    have h := hI'sum
    rw [Fintype.card_fin] at h
    push_cast at h
    linarith
  have hpat : ∀ (a : InfinitePlace K ⊕ ↥Sfin) (J : Fin (m + 1) × ι →₀ ℕ),
      (blockSubst (formMatrix L (sPlace Sfin a))⁻¹ (hasseDeriv I' P)).coeff J ≠ 0 →
      ∑ j, cf (sPlace Sfin a) j * ∑ h, (J (h, j) : ℝ) / (d h : ℝ)
        ≤ ((m : ℝ) + 1) / ((n : ℝ) + 1) * ∑ j, cf (sPlace Sfin a) j
          + ((m : ℝ) + 1) * η * rowDev (cf (sPlace Sfin a)) := by
    intro a J hJ
    have hJdeg : ∀ h, ∑ j, J (h, j) = d h - ∑ i, I' (h, i) :=
      fun h ↦ ((hPhom.hasseDeriv I').blockSubst _) hJ h
    have hlo : ∀ j, ((m : ℝ) + 1) / Fintype.card ι - 2 * ((m : ℝ) + 1) * η
        < ∑ h, (J (h, j) : ℝ) / (d h : ℝ) := by
      intro j
      by_contra hc
      refine hJ (hPvan a I' J hI'sum ⟨j, Or.inl ?_⟩)
      rw [hcardR] at hc
      rw [Fintype.card_fin]
      push_cast
      linarith
    have hswap : ∑ j, ∑ h, (J (h, j) : ℝ) / (d h : ℝ)
        = ∑ h, ((∑ j, J (h, j) : ℕ) : ℝ) / (d h : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Nat.cast_sum, Finset.sum_div]
    have hup : ∑ j, ∑ h, (J (h, j) : ℝ) / (d h : ℝ) ≤ (m : ℝ) + 1 := by
      rw [hswap]
      calc ∑ h, ((∑ j, J (h, j) : ℕ) : ℝ) / (d h : ℝ) ≤ ∑ _h : Fin (m + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun h _ ↦ by
              rw [div_le_one (by exact_mod_cast hdpos h), hJdeg h]
              exact_mod_cast Nat.sub_le _ _
        _ = (m : ℝ) + 1 := by simp
    have hdown : ((m : ℝ) + 1) - t ≤ ∑ j, ∑ h, (J (h, j) : ℝ) / (d h : ℝ) := by
      rw [hswap, htdef]
      have hterm : ∀ h : Fin (m + 1), 1 - (∑ i, (I' (h, i) : ℝ)) / (d h : ℝ)
          ≤ ((∑ j, J (h, j) : ℕ) : ℝ) / (d h : ℝ) := by
        intro h
        have hd0 : (0 : ℝ) < d h := by exact_mod_cast hdpos h
        rw [hJdeg h, one_sub_div hd0.ne']
        refine div_le_div_of_nonneg_right ?_ hd0.le
        have hsub : ((d h : ℕ) : ℝ) - ((∑ i, I' (h, i) : ℕ) : ℝ)
            ≤ ((d h - ∑ i, I' (h, i) : ℕ) : ℝ) := by
          rcases le_total (∑ i, I' (h, i)) (d h) with hle | hle
          · rw [Nat.cast_sub hle]
          · have h1 : ((d h : ℕ) : ℝ) ≤ ((∑ i, I' (h, i) : ℕ) : ℝ) := by exact_mod_cast hle
            have h0 : (0 : ℝ) ≤ ((d h - ∑ i, I' (h, i) : ℕ) : ℝ) := Nat.cast_nonneg _
            linarith
        rwa [Nat.cast_sum] at hsub
      calc ((m : ℝ) + 1) - ∑ h, (∑ i, (I' (h, i) : ℝ)) / (d h : ℝ)
          = ∑ h : Fin (m + 1), (1 - (∑ i, (I' (h, i) : ℝ)) / (d h : ℝ)) := by
            rw [Finset.sum_sub_distrib]
            simp
        _ ≤ _ := Finset.sum_le_sum fun h _ ↦ hterm h
    have h := PenultimateMinimum.sum_mul_le_of_pattern (c := cf (sPlace Sfin a)) hlo hup hdown htη
    rwa [hcardR] at h
  -- Step VI: the product formula against the local bounds
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hkey := subspace_key_inequality_of_sum_le hLinf hLfin hQ1 hyb_mem hzB hdpos hD0.le hdq
    hdq' hP0 hPhom hne' (fun v ↦ ((m : ℝ) + 1) / ((n : ℝ) + 1) * ∑ j, cf v j
      + ((m : ℝ) + 1) * η * rowDev (cf v)) hpat
  beta_reduce at hkey
  have hGsum : ∑ v : InfinitePlace K, (v.mult : ℝ) * (((m : ℝ) + 1) / ((n : ℝ) + 1)
        * ∑ j, cf v.1 j + ((m : ℝ) + 1) * η * rowDev (cf v.1))
      + ∑ v ∈ Sfin, (((m : ℝ) + 1) / ((n : ℝ) + 1) * ∑ j, cf v.1 j
        + ((m : ℝ) + 1) * η * rowDev (cf v.1))
      = ((m : ℝ) + 1) / ((n : ℝ) + 1) * approxWeight Sfin cf
        + ((m : ℝ) + 1) * η * approxDevWeight Sfin cf := by
    have h1 : ∀ v : InfinitePlace K, (v.mult : ℝ) * (((m : ℝ) + 1) / ((n : ℝ) + 1)
          * ∑ j, cf v.1 j + ((m : ℝ) + 1) * η * rowDev (cf v.1))
        = ((m : ℝ) + 1) / ((n : ℝ) + 1) * ((v.mult : ℝ) * ∑ j, cf v.1 j)
          + ((m : ℝ) + 1) * η * ((v.mult : ℝ) * rowDev (cf v.1)) := fun v ↦ by ring
    simp only [approxWeight, approxDevWeight, h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hcastDsum : ((∑ h, d h : ℕ) : ℝ) = Dsum := by rw [hDsumdef]; push_cast; ring
  have hQsumeq : Qsum = ∑ h, Real.log (Q h) := rfl
  rw [hGsum, hcastDsum, log_box_eq hn hcard (Fintype.card_fin n) d, ← hDsumdef, ← hAWdef,
    ← htwdef, ← hHβdef, ← hQsumeq] at hkey
  -- the final comparison
  have hLsle : ∑ h, Real.log ((d h : ℝ) + 1) ≤ ((m : ℝ) + 1) * Real.log (D + 2) := by
    have hterm : ∀ h : Fin (m + 1), Real.log ((d h : ℝ) + 1) ≤ Real.log (D + 2) := by
      intro h
      refine Real.log_le_log (by positivity) ?_
      have h1 := hdle h
      have h2 : D / Qlow ≤ D := div_le_self hD0.le hQlow1
      linarith
    calc ∑ h, Real.log ((d h : ℝ) + 1) ≤ ∑ _h : Fin (m + 1), Real.log (D + 2) :=
          Finset.sum_le_sum fun h _ ↦ hterm h
      _ = ((m : ℝ) + 1) * Real.log (D + 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hmix : ((m : ℝ) + 1) / ((n : ℝ) + 1) * approxWeight Sfin cf
      + ((m : ℝ) + 1) * η * approxDevWeight Sfin cf
      ≤ -(((m : ℝ) + 1) * ε / (4 * ((n : ℝ) + 1))) := by
    have h := mul_le_mul_of_nonneg_left hbudget (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
    have e1 : ((m : ℝ) + 1) * (approxWeight Sfin cf / ((n : ℝ) + 1)
          + η * approxDevWeight Sfin cf)
        = ((m : ℝ) + 1) / ((n : ℝ) + 1) * approxWeight Sfin cf
          + ((m : ℝ) + 1) * η * approxDevWeight Sfin cf := by ring
    have e2 : ((m : ℝ) + 1) * -(ε / (4 * ((n : ℝ) + 1)))
        = -(((m : ℝ) + 1) * ε / (4 * ((n : ℝ) + 1))) := by ring
    linarith
  exact not_of_key_inequality (tw := tw) (n₁ := (n : ℝ) + 1) (m₁ := (m : ℝ) + 1) (Ca := Ca)
    (Cb := Cb) (C₂ := max C₂ 0) (Hb := Hβ)
    (bl := Real.log (2 * ((n : ℝ) + 1) * (n : ℝ)))
    (Ls := ∑ h, Real.log ((d h : ℝ) + 1)) (Dsum := Dsum) (D := D) (Qlow := Qlow)
    (rr := D / Qlow) (lg := Real.log (D + 2)) (ε := ε) (Qsum := Qsum) (AW := AW)
    (mixed := ((m : ℝ) + 1) / ((n : ℝ) + 1) * approxWeight Sfin cf
      + ((m : ℝ) + 1) * η * approxDevWeight Sfin cf)
    (Ph := P.logHeight)
    htw0 (by positivity) (by positivity) (le_max_right _ _) hDsum0 hD0 hε hr0 hrrQ hCadef
    (le_max_left _ _) hLsle hDsumle hPle (le_trans (le_max_left _ _) (le_max_right _ _)) hmix
    (by linarith only [hkey]) hDlog

omit [DecidableEq ι] [LinearOrder ι] in
/-- **Bombieri–Gubler's budget implies the deviation budget**: the deviation error `η w(dev)` is
at most `2 n η w(|c|)` (`NumberField.approxDevWeight_le`). -/
theorem budget_dev_of_abs {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    {Sfin : Finset (FinitePlace K)} {cf : AbsoluteValue K ℝ → ι → ℝ} {η ε : ℝ} (hη : 0 ≤ η)
    (hbudget : approxWeight Sfin cf / ((n : ℝ) + 1)
      + 2 * (n : ℝ) * η * approxAbsWeight Sfin cf ≤ -(ε / (4 * ((n : ℝ) + 1)))) :
    approxWeight Sfin cf / ((n : ℝ) + 1)
      + η * approxDevWeight Sfin cf ≤ -(ε / (4 * ((n : ℝ) + 1))) := by
  have h := mul_le_mul_of_nonneg_left (approxDevWeight_le hn hcard Sfin cf) hη
  linarith

/-- **No chain of levels of rank `n` whose heights grow with the level, from the weight budget
alone.** `NumberField.exists_forall_not_chain` with its two hypotheses on the exponents, weight
`≤ -ε/2` and absolute weight `≤ A`, replaced by the one inequality the proof uses (Bombieri–Gubler's
final comparison): the weight over `n + 1` plus the deviation error `2 n η AW` of the auxiliary
polynomial, `η = subspaceEta n ε A`, is at most `-ε / (4 (n + 1))`. Here `ε` and `A` are only
parameters of the chain, the Roth lemma and the threshold, and `A` need not bound the absolute
weight: a caller that knows the weight exactly can spend the whole budget on `η`
(`A = 0`, `ε` as large as the budget allows), where the bounds `≤ -ε/2`, `≤ A` spend half of
it and charge `A + 1` for `A`. It is `NumberField.exists_forall_not_chain_of_rothLemmaAt` at
`m = subspaceChainLength n s ε A` and `η = subspaceEta n ε A`. -/
theorem exists_forall_not_chain_of_budget (R : SubspaceRoth.{u} K) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card ι = n + 1) {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {cf : AbsoluteValue K ℝ → ι → ℝ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) {A : ℝ} (hA0 : 0 ≤ A)
    (hbudget : approxWeight Sfin cf / ((n : ℝ) + 1)
      + 2 * (n : ℝ) * subspaceEta n ε A * approxAbsWeight Sfin cf ≤ -(ε / (4 * ((n : ℝ) + 1))))
    {s : ℕ} (hs : formCount Sfin L ≤ (n + 1) * s) (C₅ : ℝ) :
    ∃ Qlow : ℝ, Qlow = chainThreshold Sfin L R.toRothParams n s ε A C₅ ∧
      ∀ Q : Fin (subspaceChainLength n s ε A + 1) → ℝ, (∀ h, 1 < Q h) →
        (∀ h, Qlow ≤ Real.log (Q h)) →
        (∀ h : Fin (subspaceChainLength n s ε A),
          2 * (R.ratio n s ε A)⁻¹ * Real.log (Q h.castSucc) ≤ Real.log (Q h.succ)) →
        (∀ h, Module.finrank K (approxSpan Sfin L cf (Q h)) = n) →
        (∀ h, ε * Real.log (Q h)
              / (4 * ((Fintype.card (InfinitePlace K) + Sfin.card : ℕ) : ℝ)) - C₅
            ≤ (approxSpan Sfin L cf (Q h)).logHeight) → False := by
  rw [chainThreshold_eq_at]
  exact exists_forall_not_chain_of_rothLemmaAt hn hcard hLinf hLfin hε (subspaceEta_pos hε hA0)
    (R.ratio_pos hε hA0) (R.factor_nonneg hε hA0) (R.shift_nonneg hε hA0)
    (R.rothLemmaAt hn hε hA0) (budget_dev_of_abs hn hcard (subspaceEta_pos hε hA0).le hbudget)
    hs le_rfl (by
      have h := Finset.lt_mul_layerRate (subspaceChainLength_spec n s hε hA0) (by positivity)
      norm_num at h ⊢
      exact h) C₅

omit [DecidableEq ι] [LinearOrder ι] [Nonempty ι] in
/-- **The weight budget from Bombieri–Gubler's two bounds**: weight `≤ -ε/2` and absolute weight
`≤ A` give the hypothesis of `NumberField.exists_forall_not_chain_of_budget`, with half of the
budget left to the deviation error. -/
theorem budget_of_weight_le {Sfin : Finset (FinitePlace K)} {cf : AbsoluteValue K ℝ → ι → ℝ}
    {n : ℕ} {ε : ℝ} (hε : 0 < ε) (hweight : approxWeight Sfin cf ≤ -ε / 2) {A : ℝ}
    (hA : approxAbsWeight Sfin cf ≤ A) :
    approxWeight Sfin cf / ((n : ℝ) + 1)
      + 2 * (n : ℝ) * subspaceEta n ε A * approxAbsWeight Sfin cf
      ≤ -(ε / (4 * ((n : ℝ) + 1))) := by
  have hAW0 : 0 ≤ approxAbsWeight Sfin cf := approxAbsWeight_nonneg Sfin cf
  have hA0 : 0 ≤ A := hAW0.trans hA
  have hη0 : 0 < subspaceEta n ε A := subspaceEta_pos hε hA0
  have hηW : 2 * (n : ℝ) * subspaceEta n ε A * approxAbsWeight Sfin cf
      ≤ ε / (4 * ((n : ℝ) + 1)) := by
    refine two_mul_mul_le_div hε hAW0 (Nat.cast_nonneg n) hη0 ((min_le_right _ _).trans ?_)
    refine div_le_div_of_nonneg_left hε.le (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : approxWeight Sfin cf / ((n : ℝ) + 1) ≤ (-ε / 2) / ((n : ℝ) + 1) :=
    div_le_div_of_nonneg_right hweight hn1.le
  have e : (-ε / 2) / ((n : ℝ) + 1) + ε / (4 * ((n : ℝ) + 1)) = -(ε / (4 * ((n : ℝ) + 1))) := by
    field_simp; ring
  linarith

/-- **No chain of levels of rank `n` whose heights grow with the level**, which is the whole of
Bombieri--Gubler's Steps IV and VI. For exponents whose absolute values have weight at most `A`
and at most `(n + 1) s` distinct forms, no `m + 1` levels with `log Q ≥ Qlow`, growing at the
rate `2 σ⁻¹`, can all have rank `n` and height at least `ε log Q / (4 |S|) - C₅`, where
`m = subspaceChainLength n s ε A` and the ratio `σ = R.ratio n s ε A` of the generalized Roth
lemma `R` depend on `n`, `s`, `ε` and `A` alone. Only `Qlow` depends on the forms and the
exponents. With `s = |S|` the form count is automatic (`NumberField.formCount_le`). -/
theorem exists_forall_not_chain (R : SubspaceRoth.{u} K) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card ι = n + 1) {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {cf : AbsoluteValue K ℝ → ι → ℝ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) (hweight : approxWeight Sfin cf ≤ -ε / 2) {A : ℝ}
    (hA : approxAbsWeight Sfin cf ≤ A) {s : ℕ} (hs : formCount Sfin L ≤ (n + 1) * s) (C₅ : ℝ) :
    ∃ Qlow : ℝ, Qlow = chainThreshold Sfin L R.toRothParams n s ε A C₅ ∧
      ∀ Q : Fin (subspaceChainLength n s ε A + 1) → ℝ, (∀ h, 1 < Q h) →
        (∀ h, Qlow ≤ Real.log (Q h)) →
        (∀ h : Fin (subspaceChainLength n s ε A),
          2 * (R.ratio n s ε A)⁻¹ * Real.log (Q h.castSucc) ≤ Real.log (Q h.succ)) →
        (∀ h, Module.finrank K (approxSpan Sfin L cf (Q h)) = n) →
        (∀ h, ε * Real.log (Q h)
              / (4 * ((Fintype.card (InfinitePlace K) + Sfin.card : ℕ) : ℝ)) - C₅
            ≤ (approxSpan Sfin L cf (Q h)).logHeight) → False := by
  exact exists_forall_not_chain_of_budget R hn hcard hLinf hLfin hε
    ((approxAbsWeight_nonneg Sfin cf).trans hA) (budget_of_weight_le hε hweight hA) hs C₅

/-- **The penultimate-minimum theorem as an interval result, at given parameters**: as
`NumberField.exists_forall_mem_interval_approxSpan`, with the chain length `m`, `η` and the Roth
lemma of `NumberField.exists_forall_not_chain_of_rothLemmaAt`: at most `m` intervals of ratio
`4 σ⁻¹` above `penultimateThresholdAt`. The weight bound `≤ -ε/2` is Layer 5.4's. -/
theorem exists_forall_mem_interval_approxSpan_of_rothLemmaAt {n : ℕ}
    (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {cf : AbsoluteValue K ℝ → ι → ℝ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) (hweight : approxWeight Sfin cf ≤ -ε / 2) {m : ℕ} {η σ F g : ℝ}
    (hη0 : 0 < η) (hσ0 : 0 < σ) (hF0 : 0 ≤ F) (hg0 : 0 ≤ g) (hR : RothLemmaAt.{u} K n m η σ F g)
    (hbudget : approxWeight Sfin cf / ((n : ℝ) + 1)
      + η * approxDevWeight Sfin cf ≤ -(ε / (4 * ((n : ℝ) + 1))))
    {f : ℕ} (hf : formCount Sfin L ≤ f) {q : ℝ} (hq : 1 ≤ q)
    (hm : Real.log ((q + 1) / q * (f : ℝ)) < ((m : ℝ) + 1) * Finset.layerRate n η) :
    ∃ (𝒲 : Set (Submodule K (ι → K))) (Q₀ : ℝ), 𝒲.Finite ∧
      𝒲.ncard ≤ 1 ∧ 0 < Q₀ ∧
      Q₀ = penultimateThresholdAt Sfin L n m η q ε F g ∧ ∀ Q₀' : ℝ, Q₀ ≤ Q₀' →
        ∃ k ≤ m, ∃ t : Fin k → ℝ, (∀ i, Q₀' ≤ t i) ∧
        ∀ Q : ℝ, 1 < Q → Q₀' ≤ Real.log Q →
          Module.finrank K (approxSpan Sfin L cf Q) = n → approxSpan Sfin L cf Q ∉ 𝒲 →
          ∃ i, t i ≤ Real.log Q ∧ Real.log Q < 4 * σ⁻¹ * t i := by
  classical
  have hlk : 1 + n = Fintype.card ι := by rw [hcard]; ring
  obtain ⟨𝒲, C₄, C₅, C₆, h𝒲fin, h𝒲card, hC₄eq, hC₅eq, hdich⟩ :=
    exists_finite_forall_logHeight_approxSpan hlk hLinf hLfin hε hweight
  obtain ⟨Qlow, hQloweq, hchain⟩ :=
    exists_forall_not_chain_of_rothLemmaAt hn hcard hLinf hLfin hε hη0 hσ0 hF0 hg0 hR hbudget hf
      hq hm C₅
  set Q₀ : ℝ := max 1 (max Qlow (C₄ / ε)) with hQ₀def
  have hQ₀1 : 1 ≤ Q₀ := le_max_left _ _
  refine ⟨𝒲, Q₀, h𝒲fin, h𝒲card, by linarith,
    by rw [hQ₀def, hQloweq, hC₄eq, hC₅eq, penultimateThresholdAt], fun Q₀' hQ₀' ↦ ?_⟩
  set T : Set ℝ := {q : ℝ | Q₀' ≤ q ∧ Module.finrank K (approxSpan Sfin L cf (Real.exp q)) = n ∧
    approxSpan Sfin L cf (Real.exp q) ∉ 𝒲} with hTdef
  obtain ⟨k, hk, t, hta, ht⟩ := Set.exists_forall_mem_Ico_of_not_exists_chain
    (T := T) (R := 2 * σ⁻¹) (by linarith) (fun q hq ↦ hq.1) m fun ⟨u, hsT, hu⟩ ↦ by
      have hs1 : ∀ h, 1 ≤ u h := fun h ↦ hQ₀1.trans (hQ₀'.trans (hsT h).1)
      refine hchain (fun h ↦ Real.exp (u h)) (fun h ↦ Real.one_lt_exp_iff.mpr (by linarith [hs1 h]))
        (fun h ↦ ?_) (fun h ↦ ?_) (fun h ↦ (hsT h).2.1) fun h ↦ ?_
      · rw [Real.log_exp]
        exact ((le_max_left _ _).trans (le_max_right _ _)).trans (hQ₀'.trans (hsT h).1)
      · rw [Real.log_exp, Real.log_exp]
        exact hu h
      · refine ((hdich _ (Real.one_le_exp (by linarith [hs1 h])) ?_ (hsT h).2.1).resolve_left
          (hsT h).2.2).1
        rw [Real.log_exp]
        exact ((le_max_right _ _).trans (le_max_right _ _)).trans (hQ₀'.trans (hsT h).1)
  refine ⟨k, hk, t, hta, fun Q hQ1 hQlog hrank hnot ↦ ?_⟩
  have hQexp : Real.exp (Real.log Q) = Q := Real.exp_log (by linarith)
  obtain ⟨i, hi⟩ := ht (Real.log Q) ⟨hQlog, by rwa [hQexp], by rwa [hQexp]⟩
  exact ⟨i, hi.1, by linarith [hi.2]⟩

/-- **The penultimate-minimum theorem as an interval result, from the weight budget**:
`NumberField.exists_forall_mem_interval_approxSpan` with the absolute-weight bound replaced by the
budget of `NumberField.exists_forall_not_chain_of_budget`. The weight bound `≤ -ε/2` stays: Layer
5.4's dichotomy uses it. -/
theorem exists_forall_mem_interval_approxSpan_of_budget (R : SubspaceRoth.{u} K) {n : ℕ}
    (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {cf : AbsoluteValue K ℝ → ι → ℝ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) (hweight : approxWeight Sfin cf ≤ -ε / 2) {A : ℝ} (hA0 : 0 ≤ A)
    (hbudget : approxWeight Sfin cf / ((n : ℝ) + 1)
      + 2 * (n : ℝ) * subspaceEta n ε A * approxAbsWeight Sfin cf ≤ -(ε / (4 * ((n : ℝ) + 1))))
    {s : ℕ} (hs : formCount Sfin L ≤ (n + 1) * s) :
    ∃ (𝒲 : Set (Submodule K (ι → K))) (Q₀ : ℝ), 𝒲.Finite ∧
      𝒲.ncard ≤ 1 ∧ 0 < Q₀ ∧
      Q₀ = penultimateThreshold Sfin L R.toRothParams n s ε A ∧ ∀ Q₀' : ℝ, Q₀ ≤ Q₀' →
        ∃ k ≤ subspaceChainLength n s ε A,
        ∃ t : Fin k → ℝ, (∀ i, Q₀' ≤ t i) ∧
        ∀ Q : ℝ, 1 < Q → Q₀' ≤ Real.log Q →
          Module.finrank K (approxSpan Sfin L cf Q) = n → approxSpan Sfin L cf Q ∉ 𝒲 →
          ∃ i, t i ≤ Real.log Q ∧ Real.log Q < 4 * (R.ratio n s ε A)⁻¹ * t i := by
  rw [penultimateThreshold_eq_at]
  exact exists_forall_mem_interval_approxSpan_of_rothLemmaAt hn hcard hLinf hLfin hε hweight
    (subspaceEta_pos hε hA0) (R.ratio_pos hε hA0) (R.factor_nonneg hε hA0)
    (R.shift_nonneg hε hA0) (R.rothLemmaAt hn hε hA0)
    (budget_dev_of_abs hn hcard (subspaceEta_pos hε hA0).le hbudget) hs le_rfl (by
      have h := Finset.lt_mul_layerRate (subspaceChainLength_spec n s hε hA0) (by positivity)
      norm_num at h ⊢
      exact h)

/-- **The penultimate-minimum theorem as an interval result** (Bombieri–Gubler, Theorem 7.5.13,
read as Schmidt's and Evertse's interval results are). Let `(n + 1) s` bound the number of
distinct forms (`s = |S|` always does) and let `A` bound the weight of the absolute values of the
exponents. There are a set `𝒲` of at most one subspace (Layer
5.4, as in Evertse–Schlickewei's Lemma 12.4) and a level `Q₀ > 0` such that for every
`Q₀' ≥ Q₀` the levels `Q` with
`log Q ≥ Q₀'` at which `V(Q)` has rank `n` and is not in `𝒲` have `log Q` in the union of at
most `m = subspaceChainLength n s ε A` intervals `[t, 4 σ⁻¹ t)` with `t ≥ Q₀'`, where
`σ = subspaceRatio n s ε A`. The number of intervals, their ratio and the bound on `|𝒲|` depend on
`n`, `s`, `ε` and `A` alone.

The proof is Lemma 7.5.21's dichotomy, Steps IV and VI (`NumberField.exists_forall_not_chain`),
and a greedy covering (`Set.exists_forall_mem_Ico_of_not_exists_chain`). It picks no unbounded
sequence of levels and does not use Northcott. -/
theorem exists_forall_mem_interval_approxSpan (R : SubspaceRoth.{u} K) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card ι = n + 1) {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {cf : AbsoluteValue K ℝ → ι → ℝ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) (hweight : approxWeight Sfin cf ≤ -ε / 2) {A : ℝ}
    (hA : approxAbsWeight Sfin cf ≤ A) {s : ℕ} (hs : formCount Sfin L ≤ (n + 1) * s) :
    ∃ (𝒲 : Set (Submodule K (ι → K))) (Q₀ : ℝ), 𝒲.Finite ∧
      𝒲.ncard ≤ 1 ∧ 0 < Q₀ ∧
      Q₀ = penultimateThreshold Sfin L R.toRothParams n s ε A ∧ ∀ Q₀' : ℝ, Q₀ ≤ Q₀' →
        ∃ k ≤ subspaceChainLength n s ε A,
        ∃ t : Fin k → ℝ, (∀ i, Q₀' ≤ t i) ∧
        ∀ Q : ℝ, 1 < Q → Q₀' ≤ Real.log Q →
          Module.finrank K (approxSpan Sfin L cf Q) = n → approxSpan Sfin L cf Q ∉ 𝒲 →
          ∃ i, t i ≤ Real.log Q ∧ Real.log Q < 4 * (R.ratio n s ε A)⁻¹ * t i := by
  exact exists_forall_mem_interval_approxSpan_of_budget R hn hcard hLinf hLfin hε hweight
    ((approxAbsWeight_nonneg Sfin cf).trans hA) (budget_of_weight_le hε hweight hA) hs

omit [DecidableEq ι] in
/-- **Beyond a level, the span of the approximation domain is one of finitely many subspaces**:
Bombieri--Gubler's Theorem 7.5.13 for levels bounded below. It is read off the interval result
`NumberField.exists_forall_mem_interval_approxSpan`: above the last of its intervals no level
is left outside `𝒲`. -/
theorem exists_forall_approxSpan_mem {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {cf : AbsoluteValue K ℝ → ι → ℝ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) (hweight : approxWeight Sfin cf ≤ -ε / 2) :
    ∃ 𝒲 : Set (Submodule K (ι → K)), 𝒲.Finite ∧ ∃ Q₀ : ℝ, ∀ Q : ℝ, 1 < Q → Q₀ ≤ Real.log Q →
      Module.finrank K (approxSpan Sfin L cf Q) = n → approxSpan Sfin L cf Q ∈ 𝒲 := by
  classical
  obtain ⟨𝒲, Q₀, h𝒲fin, -, hQ₀, -, hint⟩ :=
    exists_forall_mem_interval_approxSpan (SubspaceRoth.bombieriGubler K) hn hcard hLinf hLfin hε
      hweight le_rfl (s := Fintype.card (InfinitePlace K) + Sfin.card)
      ((formCount_le Sfin L).trans_eq (by rw [hcard]))
  obtain ⟨k, -, t, -, ht⟩ := hint Q₀ le_rfl
  set σ := (SubspaceRoth.bombieriGubler K).ratio n (Fintype.card (InfinitePlace K) + Sfin.card) ε
    (approxAbsWeight Sfin cf)
  have hsum0 : 0 ≤ ∑ i, |4 * σ⁻¹ * t i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  refine ⟨𝒲, h𝒲fin, Q₀ + ∑ i, |4 * σ⁻¹ * t i|, fun Q hQ1 hQ hrank ↦ ?_⟩
  by_contra hnot
  obtain ⟨i, -, hi⟩ := ht Q hQ1 (by linarith) hrank hnot
  have h1 : 4 * σ⁻¹ * t i ≤ ∑ i, |4 * σ⁻¹ * t i| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i ↦ |4 * σ⁻¹ * t i|)
      (fun i _ ↦ abs_nonneg _) (Finset.mem_univ i))
  linarith

omit [DecidableEq ι] in
/-- **The penultimate-minimum theorem** (Bombieri--Gubler, Theorem 7.5.13): for forms
independent at every place of `S` and exponents of negative weight, the spans of the
approximation domains of rank `n` form a finite set of subspaces. -/
theorem finite_setOf_approxSpan {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {cf : AbsoluteValue K ℝ → ι → ℝ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) (hweight : approxWeight Sfin cf ≤ -ε / 2) :
    {V : Submodule K (ι → K) | ∃ Q : ℝ, 1 ≤ Q ∧
      Module.finrank K (approxSpan Sfin L cf Q) = n ∧ V = approxSpan Sfin L cf Q}.Finite := by
  classical
  obtain ⟨𝒲, h𝒲fin, Q₀, hmem⟩ := exists_forall_approxSpan_mem hn hcard hLinf hLfin hε hweight
  obtain ⟨C₆, hC₆⟩ := logHeight_approxSpan_le (cf := cf) (n := n) hLinf hLfin
  set W' : ℝ := (n : ℝ) * (∑ w : InfinitePlace K, (w.mult : ℝ) * cMax cf w.1
    + ∑ w ∈ Sfin, cMax cf w.1) with hW'def
  refine Set.Finite.subset
    (h𝒲fin.union (Submodule.finite_setOf_logHeight_le (|W'| * max Q₀ 1 + C₆))) ?_
  rintro V ⟨Q, hQ1, hrank, rfl⟩
  rcases le_or_gt (max Q₀ 1) (Real.log Q) with hbig | hsmall
  · refine Or.inl (hmem Q ?_ (le_trans (le_max_left _ _) hbig) hrank)
    rcases eq_or_lt_of_le hQ1 with he | hlt
    · exfalso
      rw [← he, Real.log_one] at hbig
      have h1 : (1 : ℝ) ≤ max Q₀ 1 := le_max_right _ _
      linarith
    · exact hlt
  · refine Or.inr ?_
    have hlog0 : 0 ≤ Real.log Q := Real.log_nonneg hQ1
    have h1 := hC₆ Q hQ1 hrank
    have h2 : W' * Real.log Q ≤ |W'| * Real.log Q :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hlog0
    have h3 : |W'| * Real.log Q ≤ |W'| * max Q₀ 1 :=
      mul_le_mul_of_nonneg_left hsmall.le (abs_nonneg _)
    exact le_trans h1 (by linarith)

end NumberField

end

end

end Upstream124

-- Upstream file DiophantineApproximation/ParametricSubspace.lean
section Upstream125
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






/-!
# The parametric Subspace Theorem

For a number field `K`, forms `L v i : Module.Dual K (Kⁱ)` linearly independent at every infinite
place and at every place of a finite set `Sfin`, and exponents `c` of **negative weight**, there
are a finite set `T` of proper subspaces of `Kⁱ` and a level `Q₀` such that every approximation
domain `approxDomain Sfin L c Q` with `Q ≥ Q₀` is contained in a member of `T`. This is
Bombieri–Gubler's 7.5.32 — Steps VIII and IX of the proof of the Subspace Theorem — and it is the
statement the quantitative theory strengthens by counting `T`.

The route, for a level `Q` at which the domain has rank `R`:

* `R = 0`. The domain spans `⊥`, which is proper.
* `1 ≤ R < #ι`. Layer 4.3 makes the rank less than `#ι` at every large level. The choice (7.41) of
  Layer 4.5 gives a `k` in `[R, #ι)` at which the jump of the minima is large. The vectors
  realizing the minima, scaled so that the minima sit at one infinite place `w₀`, and Evertse's
  lemma (Layer 4.4) there produce vectors `y` whose wedges of the `p`-subsets meeting
  `y 0, …, y (k - 1)`, `k + p = #ι`, lie in a domain in `⋀^p Kⁱ` whose exponents
  `wedgeExponentAt` move with `Q` (`WedgeDomainAt.lean`). They move only through the minima, one
  bijection of Evertse's lemma and a constant, all in a box, so rounding those up to a grid of
  mesh `γ` (`MinimaGrid.lean`) leaves finitely many systems of exponents, each still of negative
  weight (`WedgeExponentBound.lean`);
  the wedge domain is contained in the domain of the rounded system, whose rank is at most
  `M - 1 = #(⋀^p) - 1` at every large level by Layer 4.3 and is therefore **exactly** `M - 1`,
  since the wedges already span a hyperplane. Layer 5.6 in `⋀^p Kⁱ` makes those spans finite in
  number, and Lemma 7.5.33, read as the function `recoverSpan` (`WedgeRecovery.lean`), recovers
  from each the span of `y 0, …, y (k - 1)` — which contains `V(Q)` and is proper because
  `k < #ι`.

## Main results

* `NumberField.approxAbsWeight_gridExponent_le`: the grid systems have uniformly bounded
  absolute weight, so Layer 5.6's chain length and ratio are uniform over them.
* `NumberField.approxAbsWeight_sum_le`: the sums over `p`-subsets have absolute weight at most
  `#(⋀^p)` times that of the exponents.
* `NumberField.exists_forall_mem_interval_approxSpan_le`: along one choice of `k`, the spans of
  the domains lie in a bounded number of proper subspaces, except at levels in a bounded number
  of intervals.
* `NumberField.exists_forall_mem_interval_approxDomain`: **Layer 6.1 as an interval result**,
  with the counts `parametricSubspaceCount`, `parametricIntervalCount` and the ratio
  `parametricRatio` closed forms in `#ι`, `[K : ℚ]`, a bound `s` on the number of distinct
  forms, `ε` and `A`.
* `NumberField.formCount_wedgeForms_le`: at most `s ^ p` distinct wedge forms in `⋀^p`, so the
  chain length of Layer 5.6 there is taken at `s ^ p`.
* `NumberField.exists_finset_submodule_forall_approxDomain_subset`: **the milestone**, read off
  the interval result.

## Main definitions

* `NumberField.parametricMinimaExp`, `parametricDelta`, `parametricMesh`, `parametricBox`,
  `parametricGridCount`, `parametricWedgeAbsWeight`: the exponent `B` of the minima, the weight
  margin `δ`, the mesh `γ`, the box `m`, the number of grids and the absolute-weight bound of the
  grid systems.
* `NumberField.parametricChainLength`, `parametricStepRatio`: Layer 5.6's number of intervals and
  their ratio for one grid system in `⋀^p`. The ratio, the totals below and the thresholds take
  the parameters of the generalized Roth lemma (`NumberField.RothParams`) that Layer 5.6 runs
  with, and the interval results take the lemma itself (`NumberField.SubspaceRoth`); the
  milestone uses Bombieri–Gubler's.
* `NumberField.parametricIntervalCount`, `parametricSubspaceCount`, `parametricRatio`: the totals
  over the classes `(k, g)`.
* `NumberField.parametricStepThreshold`, `parametricThreshold`: the threshold `Q₀`, on the scale of
  `log Q`, as a formula in the forms: `c_K`, `approxConst`, the inverse matrices, the Plücker
  constant and Layer 5.6's `penultimateThreshold` for the wedge forms.

## Implementation notes

⚠ **The rank `#ι - 1` needs no separate argument.** Bombieri–Gubler treat the penultimate case by
Theorem 7.5.13 directly. Here it is the case `k = #ι - 1`, `p = 1` of the same construction: the
wedge domain in `⋀^1 Kⁱ` is the original domain re-indexed by the one-element subsets, with the
exponents shifted by the minima, and Layer 5.6 applies to it exactly as it does in higher `p`. One
mechanism covers every rank from `1` to `#ι - 1`.

⚠ **No pigeonhole and no subsequence.** The book argues along an unbounded family of levels and
extracts a subfamily on which `k` and the rounded exponents are constant. That is not needed: the
rounding is a *function* of the level, its range is finite, and the finite set of subspaces is the
union over that range. What the book's pigeonhole buys — finitely many classes — is bought here by
the box bound alone.

⚠ **The finite set is not the set of spans.** `T` collects subspaces *containing* the domains, not
the spans `V(Q)` themselves: the wedge route recovers the span of the first `k` minimal vectors,
which contains `V(Q)` and is what Lemma 7.5.33 determines. Whether the `V(Q)` themselves are
finite in number is not claimed and is not needed by Layer 6.2.

⚠ **The interval result is summed over the classes.** Each class `(k, g)` contributes Layer 5.6
as an interval result in `⋀^p`, whose exceptional subspaces are pulled back through
`recoverSpan`. The number of classes is bounded because the box is explicit: the minima exponent
is `B = N (A + 1) / d`. The ratios differ between the `p`, and their sum bounds each of them.

⚠ **The grid rounds the minima, not the exponents** (Evertse 1996, Lemma 18). Rounding every
wedge exponent separately would give `(2 m + 1) ^ (r binom(N, p))` grids, doubly exponential in
`N`. The wedge exponents are functions of the `N` minima, the jump, a constant and the
bijections, so rounding the `N` minima gives `N! ^ #bijections (2 m + 1) ^ N` grids
(`NumberField.minimaGrid`), at the cost of a mesh `N + 2` times finer. The constant and the jump
need no integers of their own (Q1.9b): the threshold keeps `0 ≤ log_Q C ≤ γ`, so the constant
rounds to `1`, and the top block of `p = N - k` indices contains `k`, so its sum plus the jump
`log_Q (μ (k - 1) / μ k)` is a sum of `p` minima, with `k - 1` in place of `k`
(`NumberField.minimaJump`).

⚠ **The minima sit at one place** (Evertse–Schlickewei 2002, § 9 and Lemma 18.1). The book's
wedge domain reads the minima at every infinite place, through one bijection per place, which
would cost `N! ^ r` grids, `r` the number of infinite places. Scaling each realizing vector by a
scalar from Minkowski's theorem (`NumberField.exists_balance`) moves its minimum to one infinite
place `w₀` with `mult w₀ ∣ [K : ℚ]`, at the cost of a constant; Evertse's lemma then needs one
bijection, and there are `N! (2 m + 1) ^ N` grids. Together with the single exceptional
subspace of Layer 5.4 in `⋀^p`, the counts are singly exponential in `N` and depend neither on the
number of places nor on that of the infinite places.

⚠ **The order on `ι` is internal.** The milestone is stated without `[LinearOrder ι]`: the wedge
construction needs an order to index the Plücker coordinates, but the statement does not mention
one, so the proof chooses one by transport from `Fin (#ι)`.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
7.5.30–7.5.32.

J.-H. Evertse and H. P. Schlickewei, "A quantitative version of the absolute subspace theorem",
*Journal für die reine und angewandte Mathematik* **548** (2002), 21–127, for the parametric
formulation.

This is Layer 6.1 of the `DiophantineApproximation` roadmap.
-/

section

open Filter Finset Module NumberField NumberField.mixedEmbedding exteriorPower

universe u

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type u} [Fintype ι]
  {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}

omit [Fintype ι] in
/-- **The grid systems have uniformly bounded absolute weight**: rounding at the infinite places by
integers `g w i` raises the weight of the absolute values of the exponents by at most `γ` times
`∑_w mult w ∑_i |g w i|`. So every class of the parametric Subspace Theorem shares one bound `A` in
`NumberField.exists_forall_not_chain`, and with it one chain length and one ratio. -/
theorem approxAbsWeight_gridExponent_le {ρ : Type*} [Fintype ρ] (Sfin : Finset (FinitePlace K))
    (cT : AbsoluteValue K ℝ → ρ → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {g : InfinitePlace K → ρ → ℤ} {X : ℝ}
    (hg : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, |(g w i : ℝ)| ≤ X) :
    approxAbsWeight Sfin (gridExponent cT γ g) ≤ approxAbsWeight Sfin cT + γ * X := by
  classical
  have hfin : ∀ v ∈ Sfin, ∀ i, gridExponent cT γ g v.1 i = cT v.1 i := fun v _ i ↦
    gridExponent_of_forall_ne cT g (fun w hcc ↦ InfinitePlace.not_isNonarchimedean w
      (by rw [hcc]; exact fun a b ↦ v.add_le a b)) i
  have hinf : ∀ (w : InfinitePlace K) (i : ρ),
      |gridExponent cT γ g w.1 i| ≤ |cT w.1 i| + γ * |(g w i : ℝ)| := fun w i ↦ by
    rw [gridExponent_infinitePlace]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_nonneg hγ]
  have hle : ∑ v : InfinitePlace K, (v.mult : ℝ) * ∑ i, |gridExponent cT γ g v.1 i|
      ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * ∑ i, |cT v.1 i| +
        γ * ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, |(g w i : ℝ)| := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    calc (v.mult : ℝ) * ∑ i, |gridExponent cT γ g v.1 i|
        ≤ (v.mult : ℝ) * ∑ i, (|cT v.1 i| + γ * |(g v i : ℝ)|) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hinf v i) (Nat.cast_nonneg _)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hfin' : ∑ v ∈ Sfin, ∑ i, |gridExponent cT γ g v.1 i| = ∑ v ∈ Sfin, ∑ i, |cT v.1 i| :=
    Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hfin v hv i]
  rw [approxAbsWeight, approxAbsWeight, hfin']
  nlinarith [mul_le_mul_of_nonneg_left hg hγ]

/-- **The sums over `p`-subsets have absolute weight at most `#(⋀^p)` times that of the
exponents**: each `|∑_{t ∈ T} c v t|` is at most `∑_i |c v i|`. -/
theorem approxAbsWeight_sum_le (Sfin : Finset (FinitePlace K)) (c : AbsoluteValue K ℝ → ι → ℝ)
    (p : ℕ) :
    approxAbsWeight Sfin (fun v (T : Set.powersetCard ι p) ↦ ∑ t ∈ (T : Finset ι), c v t)
      ≤ Fintype.card (Set.powersetCard ι p) * approxAbsWeight Sfin c := by
  have hv : ∀ v : AbsoluteValue K ℝ,
      ∑ T : Set.powersetCard ι p, |∑ t ∈ (T : Finset ι), c v t|
        ≤ Fintype.card (Set.powersetCard ι p) * ∑ i, |c v i| := by
    intro v
    calc ∑ T : Set.powersetCard ι p, |∑ t ∈ (T : Finset ι), c v t|
        ≤ ∑ _T : Set.powersetCard ι p, ∑ i, |c v i| :=
          Finset.sum_le_sum fun T _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun i _ _ ↦ abs_nonneg _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [approxAbsWeight, approxAbsWeight, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun w _ ↦ ?_) (Finset.sum_le_sum fun v _ ↦ hv v.1)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hv w.1) (Nat.cast_nonneg _)

/-! ### The parameters

Everything below is a function of `N = #ι`, `d = [K : ℚ]`, a bound `s` on the number of distinct
forms, the margin `ε` of the weight and a bound `A` on the absolute weight. The index
`p` is the size of the subsets, so that the wedge domains live in `⋀^p Kⁱ` of dimension
`binom(N, p)`. -/

/-- **The exponent of the minima**, `B = N (A + 1) / d`: for exponents of absolute weight at most
`A`, every minimum of a domain lies between `Q ^ (-B)` and `Q ^ B` at every large level
(`NumberField.exists_pos_forall_rpow_le_successiveMinimum_le`). -/
noncomputable def parametricMinimaExp (N d : ℕ) (A : ℝ) : ℝ :=
  N * (A + 1) / d

/-- **The weight margin of the wedge domains**, `δ = ε / (2 N ^ 2)`. -/
noncomputable def parametricDelta (N : ℕ) (ε : ℝ) : ℝ :=
  ε / (2 * (N : ℝ) ^ 2)

/-- **The mesh of the grid** in `⋀^p`, `γ = δ / (2 d binom(N, p) (N + 2))`: an entry of a grid of
the minima costs up to `p + 1 ≤ N + 2` roundings in the weight
(`NumberField.approxWeight_gridExponent_minimaGrid_le`). -/
noncomputable def parametricMesh (N d p : ℕ) (ε : ℝ) : ℝ :=
  parametricDelta N ε / (2 * ((d : ℝ) * (N.choose p : ℝ) * ((N : ℝ) + 2)))

/-- **The size of the box of grids**, `m = ⌈B / γ⌉`: the rounded minima. The constant is `1`, as
the threshold keeps `log_Q C ≤ γ`, and the jump is a difference of two rounded minima
(`NumberField.minimaGridSet`), so neither needs a box. -/
noncomputable def parametricBox (N d p : ℕ) (ε A : ℝ) : ℤ :=
  ⌈parametricMinimaExp N d A / parametricMesh N d p ε⌉

/-- **The number of grids**, `N! (2 m + 1) ^ N`: the grids of the minima at one place
(`NumberField.minimaGrid`), one bijection and `N` integers. -/
noncomputable def parametricGridCount (N d p : ℕ) (ε A : ℝ) : ℕ :=
  N.factorial * (2 * parametricBox N d p ε A + 1).toNat ^ N

/-- **A bound for the absolute weight of every grid system**,
`binom(N, p) A + γ (1 + N m) binom(N, p) d`: the entries of the grids in play are at most
`1 + N m`, the constant and `p ≤ N` rounded minima. -/
noncomputable def parametricWedgeAbsWeight (N d p : ℕ) (ε A : ℝ) : ℝ :=
  N.choose p * A
    + parametricMesh N d p ε * (1 + N * parametricBox N d p ε A) * (N.choose p * d)

/-- **The number of intervals of one grid system**: Layer 5.6's chain length in `⋀^p`, for at
most `s` distinct forms, so at most `s ^ p` distinct wedge forms
(`NumberField.formCount_wedgeForms_le`). -/
noncomputable def parametricChainLength (N d s p : ℕ) (ε A : ℝ) : ℕ :=
  subspaceChainLength (N.choose p - 1) (s ^ p) (parametricDelta N ε)
    (parametricWedgeAbsWeight N d p ε A)

/-- **The ratio of the intervals of one grid system**, `4 σ⁻¹` for the ratio `σ` of the Roth
lemma `R` that Layer 5.6 runs with in `⋀^p`. -/
noncomputable def parametricStepRatio (R : RothParams) (N d s p : ℕ) (ε A : ℝ) : ℝ :=
  4 * (R.ratio (N.choose p - 1) (s ^ p) (parametricDelta N ε)
    (parametricWedgeAbsWeight N d p ε A))⁻¹

/-- **The number of intervals of the parametric Subspace Theorem**: the sum over `p < N` of the
number of grids times the number of intervals of each. -/
noncomputable def parametricIntervalCount (N d s : ℕ) (ε A : ℝ) : ℕ :=
  ∑ p ∈ Finset.range N, parametricGridCount N d p ε A * parametricChainLength N d s p ε A

/-- **The number of subspaces of the parametric Subspace Theorem**: `⊥`, and for every `p < N`
and every grid at most one subspace, the exceptional subspace of Layer 5.4 in `⋀^p` pulled back.
It does not depend on the number `s` of forms, which is kept as an argument for the callers. -/
noncomputable def parametricSubspaceCount (N d _s : ℕ) (ε A : ℝ) : ℕ :=
  1 + ∑ p ∈ Finset.range N, parametricGridCount N d p ε A

/-- **The ratio of the intervals of the parametric Subspace Theorem**: the sum over `p < N` of
the ratios of the grid systems, which bounds each of them. -/
noncomputable def parametricRatio (R : RothParams) (N d s : ℕ) (ε A : ℝ) : ℝ :=
  ∑ p ∈ Finset.range N, parametricStepRatio R N d s p ε A

theorem parametricDelta_pos {N : ℕ} {ε : ℝ} (hN : 0 < N) (hε : 0 < ε) :
    0 < parametricDelta N ε := by
  rw [parametricDelta]
  positivity

theorem parametricMesh_nonneg (N d p : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ parametricMesh N d p ε := by
  rw [parametricMesh, parametricDelta]
  positivity

theorem parametricWedgeAbsWeight_nonneg (N d p : ℕ) {ε A : ℝ} (hε : 0 ≤ ε) (hA : 0 ≤ A) :
    0 ≤ parametricWedgeAbsWeight N d p ε A := by
  have hγ := parametricMesh_nonneg N d p hε
  have hm0 : 0 ≤ parametricBox N d p ε A := by
    refine Int.ceil_nonneg (div_nonneg ?_ hγ)
    rw [parametricMinimaExp]
    positivity
  have hm : (0 : ℝ) ≤ parametricBox N d p ε A := by exact_mod_cast hm0
  rw [parametricWedgeAbsWeight]
  positivity

theorem parametricStepRatio_pos (R : RothParams) {N : ℕ} (d s p : ℕ) {ε A : ℝ} (hN : 0 < N)
    (hε : 0 < ε) (hA : 0 ≤ A) : 0 < parametricStepRatio R N d s p ε A :=
  mul_pos four_pos (inv_pos.2 (R.ratio_pos (parametricDelta_pos hN hε)
    (parametricWedgeAbsWeight_nonneg N d p hε.le hA)))

section Wedge

variable [LinearOrder ι] [Nonempty ι]

omit [Nonempty ι] in
/-- **At most `s ^ p` distinct wedge forms** for `s` distinct forms: a wedge form is the wedge of
a `p`-tuple of the forms. -/
theorem formCount_wedgeForms_le (p : ℕ) :
    formCount Sfin (fun v ↦ wedgeForms (L v) p) ≤ formCount Sfin L ^ p := by
  classical
  set F := Set.range fun q : (InfinitePlace K ⊕ ↥Sfin) × ι ↦ L (sPlace Sfin q.1) q.2 with hF
  have hsub : (Set.range fun q : (InfinitePlace K ⊕ ↥Sfin) × Set.powersetCard ι p ↦
      wedgeForms (L (sPlace Sfin q.1)) p q.2)
      ⊆ Set.range fun l : Fin p → ↥F ↦ wedgeForm p (fun a ↦ (l a : Dual K (ι → K))) := by
    rintro _ ⟨⟨w, T⟩, rfl⟩
    exact ⟨fun a ↦ ⟨L (sPlace Sfin w) (Set.powersetCard.ofFinEmbEquiv.symm T a), (w, _), rfl⟩,
      rfl⟩
  rw [formCount, formCount]
  refine (Set.ncard_le_ncard hsub (Set.finite_range _)).trans ?_
  rw [← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans_eq ?_
  rw [Set.ncard_univ, Nat.card_fun, Nat.card_fin, Nat.card_coe_set_eq]

open scoped Classical in
/-- **The threshold of Layer 6.1 along one size `p` of subsets**, on the scale of `log Q`: the
largest of `1`, the logarithms of the level `minimaThreshold` of the minima bounds, of `2`, of the
Plücker constant divided by the mesh `γ` (so that `0 ≤ log_Q C ≤ γ` and the constant rounds to
`1`), and of the rank threshold of the wedge forms at weight `-δ / 2`, of
`2 log (wedgeWeightConst) / ε`, and of the threshold `penultimateThreshold` of Layer 5.6 for the
wedge forms. -/
noncomputable def parametricStepThreshold (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (R : RothParams) (s : ℕ) (ε A : ℝ) (p : ℕ) :
    ℝ :=
  letI : LinearOrder (Set.powersetCard ι p) :=
    LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  max 1 (max (Real.log (minimaThreshold Sfin L))
    (max (max (Real.log 2)
        (2 * Real.log (wedgeWeightConst Sfin L (pluckerConstAt K (Fintype.card ι)) p) / ε))
      (max (Real.log (pluckerConstAt K (Fintype.card ι))
          / parametricMesh (Fintype.card ι) (finrank ℚ K) p ε)
        (max (Real.log (rankThreshold Sfin (fun v ↦ wedgeForms (L v) p)
            (parametricDelta (Fintype.card ι) ε / 2)))
          (penultimateThreshold Sfin (fun v ↦ wedgeForms (L v) p) R
            ((Fintype.card ι).choose p - 1) (s ^ p) (parametricDelta (Fintype.card ι) ε)
            (parametricWedgeAbsWeight (Fintype.card ι) (finrank ℚ K) p ε A))))))

open scoped Classical in
/-- **The spans of the domains of a fixed rank, along one choice of `k`, as an interval result**
(Bombieri–Gubler, 7.5.32, Steps VIII and IX, with Layer 5.6 as an interval result). There are at
most `#grids` proper subspaces `𝒮` and a level `Q₀ > 0` such that for every
`Q₀' ≥ Q₀`, at the levels `Q` with `log Q ≥ Q₀'` whose rank `R` and jump at `k` are as in (7.41),
either `V(Q)` lies in a member of `𝒮`, or `log Q` lies in one of at most
`#grids · parametricChainLength` intervals `[t, ρ t)` with `t ≥ Q₀'`,
`ρ = parametricStepRatio`. -/
theorem exists_forall_mem_interval_approxSpan_le (R : SubspaceRoth.{u} K)
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {c : AbsoluteValue K ℝ → ι → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hc : approxWeight Sfin c ≤ -ε) {A : ℝ}
    (hA : approxAbsWeight Sfin c ≤ A) {s : ℕ} (hs : formCount Sfin L ≤ s) {k p : ℕ}
    (hkp : k + p = Fintype.card ι) (hk : 0 < k) (hp : 0 < p) :
    ∃ 𝒮 : Finset (Submodule K (ι → K)),
      #𝒮 ≤ parametricGridCount (Fintype.card ι) (finrank ℚ K) p ε A ∧
      (∀ Z ∈ 𝒮, Z ≠ ⊤) ∧ ∃ Q₀ : ℝ, 0 < Q₀ ∧
      Q₀ = parametricStepThreshold Sfin L R.toRothParams s ε A p ∧
      ∀ Q₀' : ℝ, Q₀ ≤ Q₀' →
      ∃ 𝒯 : Finset ℝ, #𝒯 ≤ parametricGridCount (Fintype.card ι) (finrank ℚ K) p ε A
          * parametricChainLength (Fintype.card ι) (finrank ℚ K) s p ε A ∧
        (∀ t ∈ 𝒯, Q₀' ≤ t) ∧
        ∀ Q : ℝ, 1 < Q → Q₀' ≤ Real.log Q →
        ∀ r : ℕ, finrank K (approxSpan Sfin L c Q) = r → 1 ≤ r → r ≤ k →
          (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (k - 1) /
              successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k) ^
                (Fintype.card ι - r)
            ≤ (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)
                (Fintype.card ι - 1))⁻¹ →
          (∃ Z ∈ 𝒮, approxSpan Sfin L c Q ≤ Z) ∨
            ∃ t ∈ 𝒯, t ≤ Real.log Q ∧ Real.log Q < parametricStepRatio R.toRothParams
              (Fintype.card ι) (finrank ℚ K) s p ε A * t := by
  set N := Fintype.card ι with hN
  set d := finrank ℚ K with hd
  set M := Fintype.card (Set.powersetCard ι p) with hM
  have hMch : M = N.choose p := by
    rw [hM, Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_eq_fintype_card]
  have hNpos : 0 < N := Fintype.card_pos
  have hkN : k < N := by omega
  have hpN : p ≤ N := by omega
  have hd0 : 0 < d := finrank_pos
  -- the wedge forms and the reference exponents
  set L' : AbsoluteValue K ℝ → Set.powersetCard ι p → Dual K (Set.powersetCard ι p → K) :=
    fun v ↦ wedgeForms (L v) p with hL'
  have hL'Inf : ∀ w : InfinitePlace K, LinearIndependent K (L' w.1) :=
    fun w ↦ linearIndependent_wedgeForms (hLInf w) p
  have hL'Fin : ∀ v ∈ Sfin, LinearIndependent K (L' v.1) :=
    fun v hv ↦ linearIndependent_wedgeForms (hLFin v hv) p
  set cT : AbsoluteValue K ℝ → Set.powersetCard ι p → ℝ :=
    fun v T ↦ ∑ t ∈ (T : Finset ι), c v t with hcT
  -- the constants
  obtain ⟨C, hC, hCeq, hplucker⟩ := exists_plucker_mem_approxDomain_wedgeForms_at K ι
  -- the place that carries the minima
  obtain ⟨w₀, a, ha'⟩ := exists_mult_dvd_finrank (K := K)
  have ha : a * w₀.mult = d := by rw [hd, ha', mul_comm]
  set B : ℝ := parametricMinimaExp N d A with hBdef
  obtain ⟨B₀, hB₀, hB₀le, Q₁, hQ₁, hQ₁eq, hminima₀⟩ :=
    exists_pos_forall_rpow_le_successiveMinimum_le hLInf hLFin c
  have hB₀B : B₀ ≤ B := by
    refine hB₀le.trans ?_
    rw [hBdef, parametricMinimaExp]
    rw [approxAbsWeight] at hA
    gcongr
  have hB : 0 < B := hB₀.trans_le hB₀B
  have hminima : ∀ Q : ℝ, Q₁ ≤ Q → ∀ j < N,
      Q ^ (-B) ≤ successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) j ∧
        successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) j ≤ Q ^ B := by
    intro Q hQ j hj
    have hQ1 : 1 ≤ Q := hQ₁.trans hQ
    obtain ⟨h1, h2⟩ := hminima₀ Q hQ j hj
    exact ⟨(Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)).trans h1,
      h2.trans (Real.rpow_le_rpow_of_exponent_le hQ1 hB₀B)⟩
  have hcneg : approxWeight Sfin c < 0 := by linarith
  obtain ⟨Q₂, hQ₂1, hQ₂eq, hwt⟩ :=
    exists_forall_approxWeight_wedgeExponent_le hLInf hLFin hcneg hC hkp hp
  have hM2 : 2 ≤ M := by
    have h1 : Nontrivial (Set.powersetCard ι p) := by
      rw [← not_subsingleton_iff_nontrivial, Set.powersetCard.subsingleton_iff]
      push Not
      exact ⟨by omega, by rw [Nat.card_eq_fintype_card]; omega⟩
    exact Fintype.one_lt_card
  have hMpos : 0 < M := by omega
  set δ : ℝ := parametricDelta N ε with hδ
  have hδ0 : 0 < δ := parametricDelta_pos hNpos hε
  have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hM0' : (0 : ℝ) < M := by exact_mod_cast hMpos
  set γ : ℝ := parametricMesh N d p ε with hγ
  have hγeq : γ = δ / (2 * ((d : ℝ) * (M : ℝ) * ((N : ℝ) + 2))) := by
    rw [hγ, parametricMesh, hMch]
  have hγ0 : 0 < γ := by rw [hγeq]; positivity
  set m : ℤ := parametricBox N d p ε A with hm
  have hmG : m = ⌈B / γ⌉ := by rw [hm, parametricBox]
  have hm0 : 0 ≤ m := by
    rw [hmG]
    exact Int.ceil_nonneg (div_nonneg hB.le hγ0.le)
  -- the finite pool of grids of the minima
  set A' : ℝ := parametricWedgeAbsWeight N d p ε A with hA'
  set pool : Set (InfinitePlace K → Set.powersetCard ι p → ℤ) :=
    {g | g ∈ minimaGridSet K ι w₀ a k p m ∧ approxAbsWeight Sfin (gridExponent cT γ g) ≤ A' ∧
      approxWeight Sfin (gridExponent cT γ g) ≤ -δ / 2} with hpool
  have hpoolfin : pool.Finite :=
    Set.Finite.subset (finite_minimaGridSet w₀ a k p m) fun g hg ↦ hg.1
  set P := hpoolfin.toFinset with hP
  have hpoolcard : #P ≤ parametricGridCount N d p ε A := by
    rw [hP, ← Set.ncard_eq_toFinset_card pool hpoolfin]
    -- Specify the source set so the projection reads the first conjunct.
    have inc : pool ⊆ minimaGridSet K ι w₀ a k p m := fun _ hg => hg.1
    refine (Set.ncard_le_ncard inc (finite_minimaGridSet w₀ a k p m)).trans ?_
    exact ncard_minimaGridSet_le w₀ a k p m
  -- every grid system has absolute weight at most `A'`
  have hAW' : ∀ g ∈ pool, approxAbsWeight Sfin (gridExponent cT γ g) ≤ A' :=
    fun g hg ↦ hg.2.1
  -- for every grid, Layer 5.6 as an interval result in `⋀^p`
  have hne : Nonempty (Set.powersetCard ι p) := Fintype.card_pos_iff.1 hMpos
  let _ : LinearOrder (Set.powersetCard ι p) :=
    LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  have hM1 : 1 ≤ M - 1 := by omega
  have hcardM : Fintype.card (Set.powersetCard ι p) = M - 1 + 1 := by omega
  set Q56 : ℝ := penultimateThreshold Sfin L' R.toRothParams (M - 1) (s ^ p) δ A' with hQ56
  have hs' : formCount Sfin L' ≤ (M - 1 + 1) * s ^ p :=
    (formCount_wedgeForms_le p).trans ((Nat.pow_le_pow_left hs p).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
  have h56 : ∀ g : InfinitePlace K → Set.powersetCard ι p → ℤ,
      ∃ 𝒲 : Set (Submodule K (Set.powersetCard ι p → K)), 𝒲.Finite ∧
        𝒲.ncard ≤ 1 ∧ ∀ Q₀' : ℝ, Q56 ≤ Q₀' →
          ∃ 𝒯 : Finset ℝ, #𝒯 ≤ parametricChainLength N d s p ε A ∧ (∀ t ∈ 𝒯, Q₀' ≤ t) ∧
          (g ∈ pool → ∀ Q : ℝ, 1 < Q → Q₀' ≤ Real.log Q →
            finrank K (approxSpan Sfin L' (gridExponent cT γ g) Q) = M - 1 →
            approxSpan Sfin L' (gridExponent cT γ g) Q ∉ 𝒲 →
            ∃ t ∈ 𝒯, t ≤ Real.log Q ∧ Real.log Q
              < parametricStepRatio R.toRothParams N d s p ε A * t) := by
    intro g
    by_cases hg : g ∈ pool
    · obtain ⟨𝒲, Q₀, hfin, hcard, -, hQ₀eq, hint⟩ :=
        exists_forall_mem_interval_approxSpan R hM1 hcardM hL'Inf hL'Fin hδ0 hg.2.2 (hAW' g hg) hs'
      refine ⟨𝒲, hfin, hcard, fun Q₀' hQ₀' ↦ ?_⟩
      obtain ⟨j, hj, t, ht, hint'⟩ := hint Q₀' (hQ₀eq ▸ hQ₀')
      refine ⟨Finset.univ.image t, ?_, ?_, fun _ Q hQ1 hQ hrank hnot ↦ ?_⟩
      · refine Finset.card_image_le.trans ?_
        rw [Finset.card_univ, Fintype.card_fin, parametricChainLength, ← hMch]
        exact hj
      · simpa using ht
      · obtain ⟨i, hi1, hi2⟩ := hint' Q hQ1 hQ hrank hnot
        refine ⟨t i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi1, ?_⟩
        rwa [parametricStepRatio, ← hMch]
    · exact ⟨∅, Set.finite_empty, by simp,
        fun _ _ ↦ ⟨∅, by simp, by simp, fun h ↦ absurd h hg⟩⟩
  choose 𝒲 h𝒲fin h𝒲card 𝒯g h𝒯gcard h𝒯gge h𝒯gint using h56
  -- the candidate subspaces
  set 𝒮 : Finset (Submodule K (ι → K)) :=
    (P.biUnion fun g ↦ (h𝒲fin g).toFinset.image (recoverSpan p)).filter (· ≠ ⊤) with h𝒮
  have h𝒮card : #𝒮 ≤ parametricGridCount N d p ε A := by
    refine (Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_card_nsmul P _ 1 fun g _ ↦ ?_).trans ?_
    · refine Finset.card_image_le.trans ?_
      rw [← Set.ncard_eq_toFinset_card _ (h𝒲fin g)]
      exact h𝒲card g
    · rw [smul_eq_mul, mul_one]
      exact hpoolcard
  -- the thresholds, on the scale of `log Q`
  have hC1 : 1 ≤ C := by
    rw [hCeq, pluckerConstAt, pluckerConst]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
      (one_le_pow₀ (le_max_left _ _))) (one_le_pow₀ one_le_unitConst)
  set wWC : ℝ := wedgeWeightConst Sfin L C p with hwWC
  have hwWC1 : 1 ≤ wWC := le_max_right _ _
  set aT : ℝ := rankThreshold Sfin L' (δ / 2) with haT
  have haT0 : 0 < aT := by
    rw [haT, rankThreshold]
    positivity
  have hQ₁0 : 0 < Q₁ := lt_of_lt_of_le one_pos hQ₁
  set Q₀ : ℝ := max 1 (max (Real.log Q₁) (max (max (Real.log 2) (2 * Real.log wWC / ε))
    (max (Real.log C / γ) (max (Real.log aT) Q56)))) with hQ₀
  refine ⟨𝒮, h𝒮card, fun Z hZ ↦ (Finset.mem_filter.1 hZ).2, Q₀,
    lt_of_lt_of_le one_pos (le_max_left _ _), ?_, fun Q₀' hQ₀' ↦ ?_⟩
  · rw [hQ₀, hQ₁eq, hwWC, hCeq, haT, hQ56, parametricStepThreshold, hMch]
  have hle : ∀ x, x ≤ max (Real.log Q₁) (max (max (Real.log 2) (2 * Real.log wWC / ε))
      (max (Real.log C / γ) (max (Real.log aT) Q56))) → x ≤ Q₀' := fun x hx ↦
    (hx.trans (le_max_right _ _)).trans hQ₀'
  have hQ₀1 : 1 ≤ Q₀' := (le_max_left _ _).trans hQ₀'
  have hlQ₁ : Real.log Q₁ ≤ Q₀' := hle _ (le_max_left _ _)
  have hl2 : Real.log 2 ≤ Q₀' :=
    hle _ ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hlW : 2 * Real.log wWC / ε ≤ Q₀' :=
    hle _ ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hlC : Real.log C / γ ≤ Q₀' :=
    hle _ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hlaT : Real.log aT ≤ Q₀' := hle _ ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hQ56' : Q56 ≤ Q₀' := hle _ ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  set 𝒯 : Finset ℝ := P.biUnion fun g ↦ 𝒯g g Q₀' hQ56' with h𝒯
  refine ⟨𝒯, ?_, fun t ht ↦ ?_, ?_⟩
  · refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul P _ _
      fun g _ ↦ h𝒯gcard g _ _).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ hpoolcard
  · obtain ⟨g, -, htg⟩ := Finset.mem_biUnion.1 ht
    exact h𝒯gge g _ _ t htg
  intro Q hQ1 hQlog r hrank hR1 hRk hjump
  have hQ0 : (0 : ℝ) < Q := lt_trans one_pos hQ1
  have hQQ₁ : Q₁ ≤ Q := (Real.log_le_log_iff hQ₁0 hQ0).1 (hlQ₁.trans hQlog)
  have hQC : Real.logb Q C ≤ γ := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos hQ1)]
    have := hlC.trans hQlog
    rw [div_le_iff₀ hγ0] at this
    linarith
  have hQC0 : 0 ≤ Real.logb Q C := Real.logb_nonneg hQ1 hC1
  have hQaT : aT ≤ Q := (Real.log_le_log_iff haT0 hQ0).1 (hlaT.trans hQlog)
  have hQQ₂ : Q₂ ≤ Q := by
    rw [hQ₂eq]
    refine max_le ((Real.log_le_log_iff two_pos hQ0).1 (hl2.trans hQlog)) ?_
    rw [← Real.le_log_iff_exp_le hQ0]
    refine le_trans ?_ (hlW.trans hQlog)
    exact div_le_div_of_nonneg_left (by linarith [Real.log_nonneg hwWC1]) hε (by linarith)
  have hrank' : ∀ g ∈ P, finrank K (approxSpan Sfin L' (gridExponent cT γ g) Q) < M := by
    intro g hg
    rw [hP, Set.Finite.mem_toFinset] at hg
    exact finrank_approxSpan_lt_of_rankThreshold_le hL'Inf hL'Fin (half_pos hδ0)
      (by have := hg.2.2; rw [neg_div] at this; exact this) hQaT
  have hna : ∀ v : FinitePlace K, IsNonarchimedean v.1 := fun v a b ↦ v.add_le a b
  have hDt : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ0.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hDt
  have hZl : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ0.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZl
  have hB₂ : (interior (approxBody L c Q)).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ0)⟩
  set μ := successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) with hμ
  have hμpos : ∀ j, j < N → 0 < μ j := fun j hj ↦
    successiveMinimum_pos _ (convex_approxBody L c Q) (fun z hz ↦ neg_mem_approxBody hz) hB₂
      (isBounded_approxBody hLInf c Q) hj
  have hmono : MonotoneOn μ (Set.Iio N) := fun i _ j hj hij ↦
    successiveMinimum_le_of_le _ (convex_approxBody L c Q) (fun z hz ↦ neg_mem_approxBody hz)
      hB₂ (isBounded_approxBody hLInf c Q) hij (Set.mem_Iio.1 hj)
  obtain ⟨x, hxind, hx⟩ := exists_linearIndependent_mem_smul_successiveMinimum
    (approxModule Sfin L c Q) (convex_approxBody L c Q) (fun z hz ↦ neg_mem_approxBody hz) hB₂
    (isBounded_approxBody hLInf c Q) (isClosed_approxBody L c Q)
  obtain ⟨β, hβ0, ξ, hξ, π, hmem⟩ :=
    hplucker Sfin L hLInf hLFin c Q hQ1 w₀ a ha x hxind μ hmono hμpos hx
  set x' : Fin N → ι → K := fun j ↦ β j • x j with hx'
  have hx'ind : LinearIndependent K x' := linearIndependent_smul_of_ne_zero hxind hβ0
  set y : Fin N → ι → K := fun j ↦ x' j + ∑ l ∈ Finset.Iio j, ξ j l • x' l with hy
  have hyind : LinearIndependent K y := linearIndependent_add_sum_smul hx'ind ξ
  set cw := wedgeExponentAt c w₀ a π μ C Q k p with hcw
  set bμ : Fin N → ℤ := fun i ↦ ⌈Real.logb Q (μ i) / γ⌉ with hbμ
  set g := minimaGrid w₀ a k p π 1 (minimaJump k bμ) bμ with hg
  set c' := gridExponent cT γ g with hc'
  have hC0 : 0 < C := by linarith
  have hk1 : k - 1 < N := by omega
  -- the rounded minima stay in the box
  have hlogμ : ∀ i, i < N → |Real.logb Q (μ i)| ≤ B := fun i hi ↦
    Real.abs_logb_le hQ1 (hμpos i hi) (hminima Q hQQ₁ i hi).1 (hminima Q hQQ₁ i hi).2
  have hbμ : ∀ i, |bμ i| ≤ m := fun i ↦ hmG ▸ abs_ceil_div_le hγ0 (hlogμ i i.2)
  have hfinex : ∀ v ∈ Sfin, ∀ T : Set.powersetCard ι p, cw v.1 T = cT v.1 T := by
    intro v _ T
    rw [hcw, wedgeExponentAt]
    simp only [hna v, ↓reduceIte, add_zero]
    rfl
  have hgridfin : ∀ v ∈ Sfin, ∀ T : Set.powersetCard ι p, c' v.1 T = cT v.1 T := by
    intro v _ T
    exact gridExponent_of_forall_ne cT g
      (fun w hcc ↦ InfinitePlace.not_isNonarchimedean w (by rw [hcc]; exact hna v)) T
  -- the rounded exponents are one of the finitely many grids
  have hgpool : g ∈ pool := by
    refine ⟨⟨π, bμ, hbμ, rfl⟩, ?_, ?_⟩
    · -- the absolute weight: the constant and `p ≤ N` rounded minima
      have hbox : ∀ T : Set.powersetCard ι p,
          |((1 : ℤ) : ℝ)| + |(((∑ t ∈ (T : Finset ι), bμ (π.symm t) +
            if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then minimaJump k bμ else 0 : ℤ)) : ℝ)|
            ≤ 1 + N * m := by
        intro T
        have h := abs_sum_add_minimaJump_le hk hkN hkp π hbμ (T : Finset ι)
          (Set.powersetCard.card_eq T)
        have h' : |(((∑ t ∈ (T : Finset ι), bμ (π.symm t) +
            if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then minimaJump k bμ else 0 : ℤ)) : ℝ)|
            ≤ p * m := by
          rw [← Int.cast_abs]; exact_mod_cast h
        have hpm : (p : ℝ) * m ≤ N * m :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hpN) (by exact_mod_cast hm0)
        rw [Int.cast_one, abs_one]
        linarith
      have hsum := sum_mult_abs_minimaGrid_le (π := π) (z := 1) (j := minimaJump k bμ) (b := bμ)
        (m' := 1 + N * (m : ℝ)) ha hbox
      have hab := approxAbsWeight_gridExponent_le Sfin cT hγ0.le (g := g) hsum
      have h1 := approxAbsWeight_sum_le Sfin c p
      have h2 : (M : ℝ) * approxAbsWeight Sfin c ≤ M * A := mul_le_mul_of_nonneg_left hA hM0'.le
      have h3 : approxAbsWeight Sfin (gridExponent cT γ g) ≤ M * A +
          γ * (d * M * (1 + N * (m : ℝ))) := by
        rw [← hM] at h1
        linarith
      refine h3.trans (le_of_eq ?_)
      rw [hA', parametricWedgeAbsWeight, ← hMch]
      ring
    · have h1 := approxWeight_gridExponent_minimaGrid_le (Sfin := Sfin) (c := c) (C := C)
        (Q := Q) (p := p) ha (π := π) hγ0 hμpos hk hkN hkp hQC0
      have h2 : approxWeight Sfin cw ≤ -δ := by
        refine (hwt Q hQQ₂ r hR1 hRk hjump cw
          (rpow_approxWeight_wedgeExponentAt Sfin c w₀ ha π hQ1 hC0 hμpos hkp hp)).trans ?_
        rw [hδ, parametricDelta, ← neg_div]
        exact div_le_div_of_nonneg_right hc (by positivity)
      have h3 : γ * ((d : ℝ) * (M : ℝ) * ((p : ℝ) + 1)) ≤ δ / 2 := by
        have hN2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
        have hpN' : (p : ℝ) ≤ N := by exact_mod_cast hpN
        have : γ * ((d : ℝ) * (M : ℝ) * ((N : ℝ) + 2)) = δ / 2 := by
          rw [hγeq]
          field_simp
        have h4 : γ * ((d : ℝ) * (M : ℝ) * ((p : ℝ) + 1)) ≤
            γ * ((d : ℝ) * (M : ℝ) * ((N : ℝ) + 2)) := by gcongr; linarith
        linarith
      have h1' : approxWeight Sfin c' ≤
          approxWeight Sfin cw + γ * ((d : ℝ) * (M : ℝ) * ((p : ℝ) + 1)) := h1
      change approxWeight Sfin c' ≤ -δ / 2
      linarith
  have hgP : g ∈ P := hpoolfin.mem_toFinset.2 hgpool
  -- the wedges of Evertse's vectors lie in the grid domain
  have hsub : approxDomain Sfin L' cw Q ⊆ approxDomain Sfin L' c' Q :=
    approxDomain_subset_of_le hQ1.le
      (fun w T ↦ le_gridExponent_minimaGrid hγ0 hμpos hk hkN hkp hQC w T)
      (fun v hv T ↦ le_of_eq ((hfinex v hv T).trans (hgridfin v hv T).symm))
  have hwedgele : wedgeSpan k p y ≤ approxSpan Sfin L' c' Q := by
    rw [wedgeSpan]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨J, hJ, rfl⟩
    exact Submodule.subset_span (hsub (hmem k p J hJ))
  have hrk : finrank K (wedgeSpan k p y) + 1 = M := finrank_wedgeSpan_add_one hyind hkp
  have hlt : finrank K (approxSpan Sfin L' c' Q) < M := hrank' g hgP
  have heq : wedgeSpan k p y = approxSpan Sfin L' c' Q :=
    Submodule.eq_of_le_of_finrank_le hwedgele (by omega)
  have hrankM : finrank K (approxSpan Sfin L' c' Q) = M - 1 := by rw [← heq]; omega
  have hZ : recoverSpan p (approxSpan Sfin L' c' Q)
      = Submodule.span K (x '' {j | (j : ℕ) < k}) := by
    rw [← heq, recoverSpan_wedgeSpan hyind hkp, hy, Submodule.span_image_add_sum_smul_eq, hx',
      span_image_smul_of_ne_zero x hβ0]
  by_cases hin : approxSpan Sfin L' c' Q ∈ 𝒲 g
  · refine Or.inl ⟨recoverSpan p (approxSpan Sfin L' c' Q), ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨g, hgP, Finset.mem_image_of_mem _
        ((h𝒲fin g).mem_toFinset.2 hin)⟩, ?_⟩
      rw [hZ]
      exact Submodule.span_image_setOf_lt_ne_top x hkN
    · rw [hZ, approxSpan_eq_span_image hLInf hLFin c hQ0 hxind hx]
      refine Submodule.span_mono (Set.image_mono fun j hj ↦ ?_)
      have hjR : (j : ℕ) < finrank K (approxSpan Sfin L c Q) :=
        (successiveMinimum_approx_le_one_iff hLInf hLFin c hQ0 j.2).1 hj
      rw [hrank] at hjR
      exact lt_of_lt_of_le hjR hRk
  · obtain ⟨t, ht, h1, h2⟩ := h𝒯gint g _ _ hgpool Q hQ1 hQlog hrankM hin
    exact Or.inr ⟨t, Finset.mem_biUnion.2 ⟨g, hgP, ht⟩, h1, h2⟩

end Wedge

open scoped Classical in
/-- **The threshold of Layer 6.1**, on the scale of `log Q`: the largest of `1`, the logarithm of
the rank threshold at weight `-ε`, and the sum over `0 < p < #ι` of the thresholds
`parametricStepThreshold` along `p`. An order on `ι` is chosen by transport from `Fin #ι`, as the
proof does. -/
noncomputable def parametricThreshold (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (R : RothParams) (s : ℕ) (ε A : ℝ) : ℝ :=
  letI : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Equiv.injective _)
  max 1 (max (Real.log (rankThreshold Sfin L ε))
    (∑ p ∈ Finset.range (Fintype.card ι),
      if 0 < p then parametricStepThreshold Sfin L R s ε A p else 1))

open scoped Classical in
/-- **Layer 6.1 as an interval result** (Bombieri–Gubler 7.5.30–7.5.32 with Layer 5.6 as an
interval result; Evertse–Schlickewei for the formulation). For forms with coefficients in `K`,
linearly independent at every infinite place and at every place of `Sfin`, and exponents with
`approxWeight ≤ -ε < 0` and `approxAbsWeight ≤ A`, there are a finite set `T` of at most
`parametricSubspaceCount` proper subspaces of `Kⁱ` and a level `Q₀ > 0` such that for every
`Q₀' ≥ Q₀` the levels `Q` with `log Q ≥ Q₀'` at which the domain lies in no member of `T` have
`log Q` in at most `parametricIntervalCount` intervals `[t, ρ t)` with `t ≥ Q₀'` and
`ρ = parametricRatio`. The two counts and the ratio depend on `#ι`, `[K : ℚ]`, a bound `s` on
the number of distinct forms, `ε` and `A` alone. -/
theorem exists_forall_mem_interval_approxDomain [Nontrivial ι] (R : SubspaceRoth.{u} K)
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {c : AbsoluteValue K ℝ → ι → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hc : approxWeight Sfin c ≤ -ε) {A : ℝ}
    (hA : approxAbsWeight Sfin c ≤ A) {s : ℕ} (hs : formCount Sfin L ≤ s) :
    ∃ T : Finset (Submodule K (ι → K)),
      #T ≤ parametricSubspaceCount (Fintype.card ι) (finrank ℚ K) s ε A ∧
      (∀ W ∈ T, W ≠ ⊤) ∧ ∃ Q₀ : ℝ, 0 < Q₀ ∧ Q₀ = parametricThreshold Sfin L R.toRothParams s ε A ∧
      ∀ Q₀' : ℝ, Q₀ ≤ Q₀' →
      ∃ 𝒯 : Finset ℝ, #𝒯 ≤ parametricIntervalCount (Fintype.card ι) (finrank ℚ K) s ε A ∧
        (∀ t ∈ 𝒯, Q₀' ≤ t) ∧ ∀ Q : ℝ, 1 < Q → Q₀' ≤ Real.log Q →
          (∃ W ∈ T, approxDomain Sfin L c Q ⊆ W) ∨
            ∃ t ∈ 𝒯, t ≤ Real.log Q ∧ Real.log Q < parametricRatio R.toRothParams (Fintype.card ι)
              (finrank ℚ K) s ε A * t := by
  have hne : Nonempty ι := ⟨Classical.arbitrary ι⟩
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Equiv.injective _)
  set N := Fintype.card ι with hN
  set d := finrank ℚ K with hd
  have hN2 : 2 ≤ N := Fintype.one_lt_card
  have hA0 : 0 ≤ A := (approxAbsWeight_nonneg Sfin c).trans hA
  -- for every `p` in `(0, #ι)` the interval result along `k = #ι - p`
  have hfam : ∀ p : ℕ, ∃ 𝒮 : Finset (Submodule K (ι → K)),
      #𝒮 ≤ parametricGridCount N d p ε A ∧ (∀ Z ∈ 𝒮, Z ≠ ⊤) ∧
      ∃ Q₀ : ℝ, 0 < Q₀ ∧
      Q₀ = (if 0 < p ∧ p < N then parametricStepThreshold Sfin L R.toRothParams s ε A p else 1) ∧
      ∀ Q₀' : ℝ, Q₀ ≤ Q₀' →
      ∃ 𝒯 : Finset ℝ, #𝒯 ≤ parametricGridCount N d p ε A * parametricChainLength N d s p ε A ∧
        (∀ t ∈ 𝒯, Q₀' ≤ t) ∧ (0 < p → p < N →
        ∀ Q : ℝ, 1 < Q → Q₀' ≤ Real.log Q →
        ∀ r : ℕ, finrank K (approxSpan Sfin L c Q) = r → 1 ≤ r → r ≤ N - p →
          (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (N - p - 1) /
              successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (N - p)) ^ (N - r)
            ≤ (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (N - 1))⁻¹ →
          (∃ Z ∈ 𝒮, approxSpan Sfin L c Q ≤ Z) ∨
            ∃ t ∈ 𝒯, t ≤ Real.log Q ∧ Real.log Q
              < parametricStepRatio R.toRothParams N d s p ε A * t) := by
    intro p
    by_cases hp : 0 < p ∧ p < N
    · obtain ⟨𝒮, h1, h2, Q₀, h3, h3', h4⟩ := exists_forall_mem_interval_approxSpan_le R hLInf
        hLFin hε hc hA hs (k := N - p) (p := p) (by omega) (by omega) hp.1
      refine ⟨𝒮, h1, h2, Q₀, h3, by simp only [hp, and_self, ↓reduceIte, h3'],
        fun Q₀' hQ₀' ↦ ?_⟩
      obtain ⟨𝒯, h5, h6, h7⟩ := h4 Q₀' hQ₀'
      exact ⟨𝒯, h5, h6, fun _ _ ↦ h7⟩
    · exact ⟨∅, by simp, by simp, 1, one_pos, by simp only [hp, ↓reduceIte],
        fun _ _ ↦ ⟨∅, by simp, by simp, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hp⟩⟩
  choose 𝒮 h𝒮card h𝒮top Q₀p hQ₀p hQ₀peq 𝒯p h𝒯pcard h𝒯pge h𝒯pint using hfam
  set T : Finset (Submodule K (ι → K)) := insert ⊥ ((Finset.range N).biUnion 𝒮) with hT
  set a : ℝ := rankThreshold Sfin L ε with ha
  have ha0 : 0 < a := by
    rw [ha, rankThreshold]
    positivity
  set Q₀ : ℝ := max 1 (max (Real.log a) (∑ p ∈ Finset.range N, Q₀p p)) with hQ₀
  refine ⟨T, ?_, ?_, Q₀, lt_of_lt_of_le one_pos (le_max_left _ _), ?_, fun Q₀' hQ₀' ↦ ?_⟩
  · refine (Finset.card_insert_le _ _).trans ?_
    rw [parametricSubspaceCount, add_comm 1]
    exact Nat.add_le_add_right
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ ↦ h𝒮card p)) 1
  · intro W hW
    rcases Finset.mem_insert.1 hW with rfl | hW
    · exact bot_ne_top
    · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 hW
      exact h𝒮top p W hp
  · rw [hQ₀, parametricThreshold]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun p hp ↦ ?_))
    rw [hQ₀peq p]
    by_cases h0 : 0 < p
    · have hpN : p < N := Finset.mem_range.1 hp
      simp only [h0, hpN, and_self, ↓reduceIte]
    · simp only [h0, false_and, ↓reduceIte]
  have hQ₀1 : 1 ≤ Q₀' := (le_max_left _ _).trans hQ₀'
  have hQ₀a : Real.log a ≤ Q₀' := ((le_max_left _ _).trans (le_max_right _ _)).trans hQ₀'
  have hQ₀p' : ∀ p ∈ Finset.range N, Q₀p p ≤ Q₀' := fun p hp ↦
    (Finset.single_le_sum (f := Q₀p) (fun p _ ↦ (hQ₀p p).le) hp).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hQ₀'))
  set 𝒯 : Finset ℝ := (Finset.range N).biUnion fun p ↦
    𝒯p p (max Q₀' (Q₀p p)) (le_max_right _ _) with h𝒯
  refine ⟨𝒯, ?_, fun t ht ↦ ?_, fun Q hQ1 hQlog ↦ ?_⟩
  · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ ↦ h𝒯pcard p _ _)
  · obtain ⟨p, -, htp⟩ := Finset.mem_biUnion.1 ht
    exact (le_max_left _ _).trans (h𝒯pge p _ _ t htp)
  have hQ0 : (0 : ℝ) < Q := lt_trans one_pos hQ1
  have hrank := finrank_approxSpan_lt_of_rankThreshold_le hLInf hLFin hε hc
    ((Real.log_le_log_iff ha0 hQ0).1 (hQ₀a.trans hQlog))
  have hDt : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ0.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hDt
  have hZl : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ0.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZl
  have hB₂ : (interior (approxBody L c Q)).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ0)⟩
  set μ := successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) with hμ
  have hμpos : ∀ j, j < N → 0 < μ j := fun j hj ↦
    successiveMinimum_pos _ (convex_approxBody L c Q) (fun z hz ↦ neg_mem_approxBody hz) hB₂
      (isBounded_approxBody hLInf c Q) hj
  rcases Nat.eq_zero_or_pos (finrank K (approxSpan Sfin L c Q)) with hR0 | hR1
  · refine Or.inl ⟨⊥, Finset.mem_insert_self _ _, fun z hz ↦ ?_⟩
    have hmem : z ∈ approxSpan Sfin L c Q := Submodule.subset_span hz
    rwa [Submodule.finrank_eq_zero.1 hR0] at hmem
  obtain ⟨k, hkR, hkN, hjump⟩ := exists_div_pow_le_inv (μ := μ)
    (R := finrank K (approxSpan Sfin L c Q)) (N := N) hR1 hrank hμpos
    ((successiveMinimum_approx_le_one_iff hLInf hLFin c hQ0 (by omega)).2 (by omega))
  obtain ⟨p, rfl⟩ : ∃ p, k = N - p := ⟨N - k, by omega⟩
  have hpN : p < N := by omega
  have hp0 : 0 < p := by omega
  have hpr : p ∈ Finset.range N := Finset.mem_range.2 hpN
  rcases h𝒯pint p _ _ hp0 hpN Q hQ1 (max_le hQlog ((hQ₀p' p hpr).trans hQlog)) _ rfl hR1 hkR
      hjump with ⟨Z, hZ, hle⟩ | ⟨t, ht, h1, h2⟩
  · exact Or.inl ⟨Z, Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨p, hpr, hZ⟩),
      Submodule.span_le.1 hle⟩
  · refine Or.inr ⟨t, Finset.mem_biUnion.2 ⟨p, hpr, ht⟩, h1, h2.trans_le ?_⟩
    have ht0 : 0 ≤ t := by linarith [h𝒯pge p _ _ t ht, le_max_left Q₀' (Q₀p p)]
    refine mul_le_mul_of_nonneg_right ?_ ht0
    exact Finset.single_le_sum (f := fun p ↦ parametricStepRatio R.toRothParams N d s p ε A)
      (fun p _ ↦ (parametricStepRatio_pos R.toRothParams d s p (by omega) hε hA0).le) hpr

/-- **Layer 6.1, the parametric Subspace Theorem** (Bombieri–Gubler 7.5.30–7.5.32, Steps VIII and
IX; Evertse–Schlickewei for the formulation). For forms with coefficients in `K`, linearly
independent at every infinite place and at every place of `Sfin`, and exponents of negative
weight, there are a finite set `T` of proper subspaces of `Kⁱ` and a level `Q₀` such that every
approximation domain of level at least `Q₀` is contained in a member of `T`. It is read off the
interval result `NumberField.exists_forall_mem_interval_approxDomain`: above the last of its
intervals no level is left. -/
theorem exists_finset_submodule_forall_approxDomain_subset [Nontrivial ι]
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {c : AbsoluteValue K ℝ → ι → ℝ}
    (hc : approxWeight Sfin c < 0) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∃ Q₀ : ℝ, ∀ Q ≥ Q₀, ∃ W ∈ T, approxDomain Sfin L c Q ⊆ W := by
  obtain ⟨T, -, hT, Q₀, hQ₀, -, hint⟩ := exists_forall_mem_interval_approxDomain
    (SubspaceRoth.bombieriGubler K) hLInf hLFin (neg_pos.2 hc) (neg_neg _).ge le_rfl le_rfl
  obtain ⟨𝒯, -, h𝒯, hQint⟩ := hint Q₀ le_rfl
  set ρ := parametricRatio (SubspaceRoth.bombieriGubler.{u} K).toRothParams (Fintype.card ι)
    (finrank ℚ K) (formCount Sfin L) (-approxWeight Sfin c)
    (approxAbsWeight Sfin c)
  set X : ℝ := Q₀ + ∑ t ∈ 𝒯, |ρ * t| with hX
  have hsum0 : 0 ≤ ∑ t ∈ 𝒯, |ρ * t| := Finset.sum_nonneg fun t _ ↦ abs_nonneg _
  refine ⟨T, hT, Real.exp (X + 1), fun Q hQ ↦ ?_⟩
  have hQ0 : 0 < Q := (Real.exp_pos _).trans_le hQ
  have hlog : X + 1 ≤ Real.log Q := by rwa [Real.le_log_iff_exp_le hQ0]
  have hQ1 : 1 < Q := by
    rw [← Real.log_pos_iff hQ0.le]
    linarith
  rcases hQint Q hQ1 (by linarith) with h | ⟨t, ht, -, h2⟩
  · exact h
  · have h1 : ρ * t ≤ ∑ t ∈ 𝒯, |ρ * t| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun t ↦ |ρ * t|)
        (fun t _ ↦ abs_nonneg _) ht)
    linarith

end NumberField

end
end Upstream125

-- Upstream file DiophantineApproximation/SubspaceTheorem.lean
section Upstream126
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.


/-!
# The Subspace Theorem, with coefficients in the field

For a number field `K`, finite sets `Sinf` of infinite and `Sfin` of finite places, forms
`L v i : Module.Dual K (Kⁱ)` with coefficients in `K` and linearly independent at every place of
`Sinf` and of `Sfin`, and `ε > 0`, the points `x ≠ 0` of `Kⁱ` with

```text
approxProd Sinf Sfin L x ≤ H(x) ^ (-#ι - ε)
```

lie in **finitely many proper linear subspaces** of `Kⁱ`. This is Schmidt's Subspace Theorem in
the `S`-adic form of Schlickewei, and it is Bombieri–Gubler's Theorem 7.2.2 with `F = K`.

It is Layer 6.1 and Layer 5.1 put together, and nothing else. Layer 5.1 replaces the inequality,
for every solution of large height, by membership in one of finitely many approximation domains
of negative weight — after an enlargement of `Sfin` and an extension of the forms by the
coordinate forms, which is harmless because their local factor is at most `1`. Layer 6.1 covers
each of those domains, at every large level, by one of finitely many proper subspaces. What is
left over is bounded: the solutions on the kernel of one of the forms, and the solutions of small
height.

## Main results

* `NumberField.exists_finset_submodule_of_approxProd_le`: **the milestone**, the Subspace Theorem
  with coefficients in `K`.
* `NumberField.exists_finset_submodule_setOf_approxProd_le_subset`: the same read as an inclusion
  of the solution set in a finite union of proper subspaces, the shape the literature states.

## Implementation notes

⚠ **Northcott is applied on projective space, and the small-height solutions contribute lines.**
There is no Northcott property for `Height.mulHeight` on tuples —
`Height.mulHeight_smul_eq_mulHeight` puts a whole line at one height — so the solutions of height
below the threshold are not finite in number and cannot be collected as points. They are collected
as the lines `K ∙ x` they span, which are finite in number by
`Projectivization.finite_setOfPred_mulHeight_le` (`ArithmeticHeights` 1.1). This is the one place
where `[Nontrivial ι]` is used for more than bookkeeping: a line is a proper subspace only when
`2 ≤ #ι`, and indeed for `#ι = 1` the theorem is false — the solutions are then the roots of
unity, finite in number but spanning `⊤`.

⚠ **The kernels are proper because the forms are nonzero, not because they are few.** A form of a
linearly independent family is nonzero (`LinearIndependent.ne_zero`), and the kernel of a nonzero
functional is a proper subspace. No count of the forms enters.

⚠ **The two thresholds are combined by one `max`, and no uniformity is needed.** Layer 5.1
produces a level `Q₀` above which every solution is classified, and Layer 6.1 produces, for each
of the finitely many exponent systems `c`, a level above which its domains are covered. Those
levels are not uniform in `c` and need not be: `Finset.exists_le` bounds finitely many reals.

⚠ **The normalizing scalar never has to be undone.** Layer 5.1 puts a multiple `t • x` in the
domain, not `x` itself, and Layer 6.1 puts `t • x` in a subspace; a subspace is closed under
`t⁻¹ • ‑`, so `x` lies in the same subspace. This is why the conclusion can be about `x` although
every intermediate statement is about a multiple of it.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Theorem 7.2.2 with `F = K`.

W. M. Schmidt, "Norm form equations", *Annals of Mathematics* **96** (1972), 526–551, for
`K = ℚ` and `S = {∞}`.

H. P. Schlickewei, "The `𝔭`-adic Thue–Siegel–Roth–Schmidt theorem", *Archiv der Mathematik* **29**
(1977), 267–270, for the finite places.

This is Layer 6.2 of the `DiophantineApproximation` roadmap.
-/

section

open Finset Height Module

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

open scoped Classical in
/-- **The Subspace Theorem, with coefficients in `K`** (Schmidt 1972 for `K = ℚ` and `S = {∞}`;
Schlickewei 1977 with finite places; Bombieri–Gubler, Theorem 7.2.2 with `F = K`). For forms
linearly independent at every place of `Sinf` and of `Sfin` and `ε > 0`, finitely many proper
subspaces of `Kⁱ` contain every `x ≠ 0` with `approxProd Sinf Sfin L x ≤ H(x) ^ (-#ι - ε)`.

`[Nontrivial ι]` is `n ≥ 1`, without which the statement is false: for `#ι = 1` the solutions are
the roots of unity of `K`, finite in number but spanning the whole line. -/
theorem exists_finset_submodule_of_approxProd_le [Nontrivial ι]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (hLInf : ∀ v ∈ Sinf, LinearIndependent K (L v.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 →
        approxProd Sinf Sfin (fun v ↦ v) L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W := by
  -- Layer 5.1: the enlargement, the forms `L'`, the exponent systems `𝒞` and the level `Qstart`
  obtain ⟨Sfin', hsub, L', hLI, hLF, hIndI, hIndF, 𝒞, h𝒞, Qstart, hQstart⟩ :=
    exists_forall_approxProd_le_imp Sinf Sfin L hLInf hLFin hε
  -- Layer 6.1, applied to each of the finitely many exponent systems
  have hfam : ∀ c : AbsoluteValue K ℝ → ι → ℝ, ∃ (T : Finset (Submodule K (ι → K))) (Q : ℝ),
      c ∈ 𝒞 → ((∀ W ∈ T, W ≠ ⊤) ∧ ∀ Q' ≥ Q, ∃ W ∈ T, approxDomain Sfin' L' c Q' ⊆ W) := by
    intro c
    by_cases hc : c ∈ 𝒞
    · obtain ⟨T, hT, Q, hQ⟩ := exists_finset_submodule_forall_approxDomain_subset hIndI hIndF
        (lt_of_le_of_lt (h𝒞 c hc) (by linarith))
      exact ⟨T, Q, fun _ ↦ ⟨hT, hQ⟩⟩
    · exact ⟨∅, 0, fun h ↦ absurd h hc⟩
  choose Tc Qc hTc using hfam
  obtain ⟨Qmax, hQmax⟩ := (𝒞.image Qc).exists_le
  set Q₀ : ℝ := max Qstart Qmax with hQ₀
  -- the kernels of the forms, at the infinite places and at the places of the enlargement
  set Kinf : Finset (Submodule K (ι → K)) :=
    (Finset.univ : Finset (InfinitePlace K × ι)).image
      fun p ↦ LinearMap.ker (L' p.1.1 p.2) with hKinf
  set Kfin : Finset (Submodule K (ι → K)) :=
    (Sfin' ×ˢ (Finset.univ : Finset ι)).image fun p ↦ LinearMap.ker (L' p.1.1 p.2) with hKfin
  -- the lines spanned by the solutions of height below the threshold, finite by Northcott
  have hNor : {P : Projectivization K (ι → K) | Projectivization.mulHeight P ≤ Q₀}.Finite :=
    Projectivization.finite_setOfPred_mulHeight_le Q₀
  set Tsmall : Finset (Submodule K (ι → K)) :=
    (hNor.image Projectivization.submodule).toFinset with hTsmall
  refine ⟨Kinf ∪ Kfin ∪ Tsmall ∪ 𝒞.biUnion Tc, ?_, ?_⟩
  · intro W hW
    simp only [Finset.mem_union, Finset.mem_biUnion] at hW
    rcases hW with ((hW | hW) | hW) | ⟨c, hc, hW⟩
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hW
      exact fun h ↦ (hIndI p.1).ne_zero p.2 (LinearMap.ker_eq_top.1 h)
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hW
      exact fun h ↦ (hIndF p.1 (Finset.mem_product.1 hp).1).ne_zero p.2 (LinearMap.ker_eq_top.1 h)
    · rw [hTsmall, Set.Finite.mem_toFinset] at hW
      obtain ⟨P, -, rfl⟩ := hW
      intro h
      have h1 : finrank K (P.submodule) = 1 := by
        rw [Projectivization.submodule_eq]
        exact finrank_span_singleton P.rep_ne_zero
      rw [h] at h1
      have htop : finrank K (⊤ : Submodule K (ι → K)) = Fintype.card ι := by
        simp [finrank_top]
      have h2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card
      omega
    · exact (hTc c hc).1 W hW
  · intro x hx happ
    rcases le_or_gt (mulHeight x) Q₀ with hsmall | hlarge
    -- small height: the line `K ∙ x`
    · refine ⟨(Projectivization.mk K x hx).submodule, ?_, ?_⟩
      · simp only [Finset.mem_union]
        refine Or.inl (Or.inr ?_)
        rw [hTsmall, Set.Finite.mem_toFinset]
        exact ⟨Projectivization.mk K x hx, by
          simpa [Projectivization.mulHeight_mk] using hsmall, rfl⟩
      · rw [Projectivization.submodule_mk]
        exact Submodule.mem_span_singleton_self x
    -- large height: Layer 5.1 classifies, Layer 6.1 covers
    · have hQs : Qstart ≤ mulHeight x := le_trans (le_max_left _ _) hlarge.le
      rcases hQstart x hx happ hQs with ⟨w, i, h⟩ | ⟨v, hv, i, h⟩ | ⟨c, hc, t, ht, hmem⟩
      · exact ⟨LinearMap.ker (L' w.1 i), by
          simp only [Finset.mem_union]
          exact Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨(w, i), Finset.mem_univ _, rfl⟩))), h⟩
      · exact ⟨LinearMap.ker (L' v.1 i), by
          simp only [Finset.mem_union]
          exact Or.inl (Or.inl (Or.inr (Finset.mem_image.2
            ⟨(v, i), Finset.mem_product.2 ⟨hv, Finset.mem_univ _⟩, rfl⟩))), h⟩
      · have hQc : Qc c ≤ mulHeight x :=
          le_trans (le_trans (hQmax _ (Finset.mem_image.2 ⟨c, hc, rfl⟩)) (le_max_right _ _))
            hlarge.le
        obtain ⟨W, hWT, hWsub⟩ := (hTc c hc).2 (mulHeight x) hQc
        refine ⟨W, by
          simp only [Finset.mem_union, Finset.mem_biUnion]
          exact Or.inr ⟨c, hc, hWT⟩, ?_⟩
        have hxt : t • x ∈ W := hWsub hmem
        have := W.smul_mem t⁻¹ hxt
        rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at this

/-- **The Subspace Theorem read as an inclusion**: the solution set is contained in a finite union
of proper subspaces. This is the shape the literature states — "the solutions lie in finitely many
proper subspaces" — and it is `exists_finset_submodule_of_approxProd_le` rearranged. -/
theorem exists_finset_submodule_setOf_approxProd_le_subset [Nontrivial ι]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (hLInf : ∀ v ∈ Sinf, LinearIndependent K (L v.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      {x : ι → K | x ≠ 0 ∧ approxProd Sinf Sfin (fun v ↦ v) L x ≤
          mulHeight x ^ (-(Fintype.card ι : ℝ) - ε)} ⊆ ⋃ W ∈ T, (W : Set (ι → K)) := by
  obtain ⟨T, hT, hx⟩ := exists_finset_submodule_of_approxProd_le Sinf Sfin L hLInf hLFin hε
  refine ⟨T, hT, fun x hxmem ↦ ?_⟩
  obtain ⟨W, hWT, hxW⟩ := hx x hxmem.1 hxmem.2
  exact Set.mem_biUnion hWT hxW

end NumberField

end
end Upstream126
