import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.Analysis.Normed.Algebra.GelfandMazur
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.RingTheory.Ideal.Norm.RelNorm

/-!
Standalone adaptation for Lean 4.36.0 of selected proofs from
rwst/Subspace-Theorems at e345643c2531c6902c38d316c3490f5b55b182cc.
Original authors and licenses are indicated at each source boundary.
Changes include regrouping imports and delimiting module scopes.
-/

-- Upstream file DiophantineApproximation/Nonarchimedean.lean
section Upstream0
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.




/-!
# When an absolute value is nonarchimedean, and what follows

Three facts about a real absolute value `w` of a field `F` that Layer 0.1 runs on and Mathlib
does not have:

* an absolute value **bounded by `1` on the natural numbers is nonarchimedean** — the binomial
  theorem and `n ^ (1 / n) → 1`, which is the one implication of Ostrowski's dichotomy that is
  not specific to `ℚ`;
* a nonarchimedean absolute value that is at most `1` on `ℤ` is at most `1` on every element
  **integral over `ℤ`**, so on the whole ring of integers of a number field;
* every **positive real power** of a nonarchimedean absolute value is again an absolute value.

The last is false for archimedean absolute values above the exponent `1` (`|·|^2` on `ℚ` fails the
triangle inequality at `1 + 1`), and the restriction is not cosmetic: the exponent that Layer 0.1
produces at a finite place is `(e f)⁻¹ ≤ 1`, but the route that produces it goes through an
equivalence whose exponent is not yet known to be at most `1`, so the construction has to be
available at every positive exponent.

## Main results

* `AbsoluteValue.isNonarchimedean_of_natCast_le_one`: bounded on `ℕ` implies nonarchimedean.
* `AbsoluteValue.le_one_of_isIntegral`: a nonarchimedean absolute value bounded by `1` on `ℤ` is
  bounded by `1` on the integral elements.
* `AbsoluteValue.nonarchRpow`: the `t`-th power of a nonarchimedean absolute value, `0 < t`.

## Implementation notes

`IsNonarchimedean` is stated for a bare function `α → R`, so it is applied here to the coercion
`(w : F → ℝ)` rather than to `w` itself; Mathlib's own `NumberField.FinitePlace` lemmas do the
same.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
§1.2 and §1.3.

This is part of Layer 0.1 of the `DiophantineApproximation` roadmap.
-/

section

open Filter

namespace AbsoluteValue

variable {F : Type*} [Field F]

/-- An absolute value that is at most `1` on every natural number is nonarchimedean.

The binomial theorem gives `w (x + y) ^ n ≤ (n + 1) * max (w x) (w y) ^ n`, because every binomial
coefficient is a natural number and so has absolute value at most `1`; the factor `n + 1` is
killed by letting `n` tend to infinity. -/
theorem isNonarchimedean_of_natCast_le_one {w : AbsoluteValue F ℝ}
    (h : ∀ n : ℕ, w (n : F) ≤ 1) : IsNonarchimedean (w : F → ℝ) := by
  intro x y
  set M := max (w x) (w y) with hM
  have hM0 : (0 : ℝ) ≤ M := le_trans (w.nonneg x) (le_max_left _ _)
  have key : ∀ n : ℕ, w (x + y) ^ (n + 1) ≤ (n + 2 : ℝ) * M ^ (n + 1) := by
    intro n
    rw [← map_pow, add_pow]
    refine le_trans (w.sum_le _ _) ?_
    have hb : ∀ k ∈ Finset.range (n + 2),
        w (x ^ k * y ^ (n + 1 - k) * ((n + 1).choose k : F)) ≤ M ^ (n + 1) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [map_mul, map_mul, map_pow, map_pow]
      have h1 : w x ^ k ≤ M ^ k := pow_le_pow_left₀ (w.nonneg x) (le_max_left _ _) k
      have h2 : w y ^ (n + 1 - k) ≤ M ^ (n + 1 - k) :=
        pow_le_pow_left₀ (w.nonneg y) (le_max_right _ _) _
      calc w x ^ k * w y ^ (n + 1 - k) * w ((n + 1).choose k : F)
          ≤ M ^ k * M ^ (n + 1 - k) * 1 :=
            mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity))
              (h _) (w.nonneg _) (by positivity)
        _ = M ^ (n + 1) := by rw [mul_one, ← pow_add]; congr 1; omega
    calc ∑ k ∈ Finset.range (n + 2), w (x ^ k * y ^ (n + 1 - k) * ((n + 1).choose k : F))
        ≤ ∑ _k ∈ Finset.range (n + 2), M ^ (n + 1) := Finset.sum_le_sum hb
      _ = (n + 2 : ℝ) * M ^ (n + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  by_contra hcon
  rw [not_le] at hcon
  have ha : 0 < w (x + y) := lt_of_le_of_lt hM0 hcon
  set q : ℝ := M / w (x + y) with hq
  have hq0 : 0 ≤ q := div_nonneg hM0 ha.le
  have hq1 : q < 1 := (div_lt_one ha).mpr hcon
  have hone : ∀ n : ℕ, (1 : ℝ) ≤ (n + 2 : ℝ) * q ^ (n + 1) := by
    intro n
    rw [hq, div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos ha _), one_mul]
    exact key n
  have habs : |q| < 1 := by rwa [abs_of_nonneg hq0]
  have hlim : Tendsto (fun n : ℕ => (n + 2 : ℝ) * q ^ (n + 1)) atTop (nhds 0) := by
    have h0 := ((tendsto_self_mul_const_pow_of_abs_lt_one habs).add
      ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).const_mul 2)).mul_const q
    simp only [mul_zero, zero_add, zero_mul] at h0
    refine h0.congr fun n => ?_
    rw [pow_succ]
    ring
  linarith [ge_of_tendsto' hlim hone]

/-- A nonarchimedean absolute value that is at most `1` on the integers is at most `1` on every
element integral over `ℤ`.

If `w y > 1` then the leading term of a monic equation for `y` strictly dominates every other, so
the ultrametric inequality makes the sum nonzero. -/
theorem le_one_of_isIntegral {w : AbsoluteValue F ℝ} (hna : IsNonarchimedean (w : F → ℝ))
    (h : ∀ n : ℤ, w (n : F) ≤ 1) {y : F} (hy : IsIntegral ℤ y) : w y ≤ 1 := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨p, hmonic, hp⟩ := hy
  set n := p.natDegree with hn
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [Polynomial.eq_one_of_monic_natDegree_zero hmonic h0] at hp
      simp at hp
    · exact h0
  have hsum : (0 : F) = ∑ i ∈ Finset.range (n + 1), (p.coeff i : F) * y ^ i := by
    rw [← hp, Polynomial.eval₂_eq_sum_range]
    simp [hn]
  rw [Finset.sum_range_succ, hmonic.coeff_natDegree] at hsum
  have hpow : y ^ n = -∑ i ∈ Finset.range n, (p.coeff i : F) * y ^ i := by
    rw [Int.cast_one, one_mul] at hsum
    linear_combination -hsum
  obtain ⟨b, hb, hble⟩ := hna.finset_image_add_of_nonempty
    (fun i => (p.coeff i : F) * y ^ i) (Finset.nonempty_range_iff.mpr hn0.ne')
  have hle : w y ^ n ≤ w y ^ b := by
    rw [← map_pow, hpow, w.map_neg]
    refine hble.trans ?_
    rw [map_mul, map_pow]
    exact mul_le_of_le_one_left (by positivity) (h _)
  have hbn : b + 1 ≤ n := Finset.mem_range.mp hb
  have : w y ^ b < w y ^ n := pow_lt_pow_right₀ hcon (by omega)
  linarith

/-- The `t`-th power of a nonarchimedean absolute value, for `0 < t`. The ultrametric inequality
is what makes this an absolute value at every positive exponent; an archimedean absolute value
admits only the exponents `t ≤ 1`. -/
noncomputable def nonarchRpow {w : AbsoluteValue F ℝ} (hna : IsNonarchimedean (w : F → ℝ))
    {t : ℝ} (ht : 0 < t) : AbsoluteValue F ℝ where
  toFun x := w x ^ t
  map_mul' x y := by rw [map_mul, Real.mul_rpow (w.nonneg x) (w.nonneg y)]
  nonneg' x := Real.rpow_nonneg (w.nonneg x) t
  eq_zero' x := by
    rw [Real.rpow_eq_zero_iff_of_nonneg (w.nonneg x)]
    simp [ht.ne', w.eq_zero]
  add_le' x y := by
    have h1 : w (x + y) ^ t ≤ max (w x) (w y) ^ t :=
      Real.rpow_le_rpow (w.nonneg _) (hna x y) ht.le
    have h2 : max (w x) (w y) ^ t = max (w x ^ t) (w y ^ t) := by
      rcases max_cases (w x) (w y) with ⟨he, hle⟩ | ⟨he, hlt⟩
      · rw [he, max_eq_left (Real.rpow_le_rpow (w.nonneg y) hle ht.le)]
      · rw [he, max_eq_right (Real.rpow_le_rpow (w.nonneg x) hlt.le ht.le)]
    rw [h2] at h1
    exact h1.trans (max_le_add_of_nonneg (Real.rpow_nonneg (w.nonneg x) t)
      (Real.rpow_nonneg (w.nonneg y) t))

@[simp] theorem nonarchRpow_apply {w : AbsoluteValue F ℝ} (hna : IsNonarchimedean (w : F → ℝ))
    {t : ℝ} (ht : 0 < t) (x : F) : nonarchRpow hna ht x = w x ^ t := rfl

end AbsoluteValue

section Examples

/-! ### Acceptance criteria -/

/-- **Rejection test for `AbsoluteValue.nonarchRpow`.** The hypothesis that the absolute value is
nonarchimedean cannot be dropped: the square of the usual absolute value of `ℚ` is not an absolute
value, because `4 = |1 + 1| ^ 2 > |1| ^ 2 + |1| ^ 2 = 2`. -/
example : ¬ ∃ N : AbsoluteValue ℚ ℝ, ∀ x : ℚ, N x = |(x : ℝ)| ^ (2 : ℕ) := by
  rintro ⟨N, hN⟩
  have h1 := N.add_le 1 1
  rw [hN] at h1
  norm_num at h1

/-- The other half of the same test: at exponent `1` there is nothing to prove, and at every
exponent below `1` the subadditivity does hold, which is why an archimedean absolute value admits
exactly the exponents `0 < t ≤ 1`. -/
example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (a + b) ^ t ≤ a ^ t + b ^ t :=
  Real.rpow_add_le_add_rpow ha hb ht.le ht1

end Examples

end
end Upstream0

-- Upstream file DiophantineApproximation/PlacesOverFinite.lean
section Upstream1
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.


/-!
# The absolute values of a number field lying over a finite place

Let `F / K` be an extension of number fields, `v` a finite place of `K` and `w` an absolute value
of `F` with `w.LiesOver v` — Mathlib's `AbsoluteValue.LiesOver`, that is, `w` restricted to `K`
is `v` on the nose. Then

```text
w = (NumberField.FinitePlace.mk 𝔓) ^ ((e 𝔓 * f 𝔓 : ℕ) : ℝ)⁻¹
```

for a unique prime `𝔓` of `𝓞 F` above the prime of `v`, `e` and `f` its ramification index and
inertia degree. ⚠ **`w` is in general not itself a finite place of `F`**: it is a *root* of one,
and it is a finite place exactly when `𝔓` is unramified of inertia degree one over `𝔭`.

The classification is the nonarchimedean half of Ostrowski's theorem over a number field, which
Mathlib's `NumberTheory/Ostrowski.lean` proves over `ℚ` and records extending to number fields as
a TODO.

## Main results

* `AbsoluteValue.exists_heightOneSpectrum_rpow_eq`: the theorem with no extension in sight — a
  nonarchimedean absolute value of a number field that is at most `1` on the ring of integers and
  somewhere less than `1` is a positive real power of a finite place. This is where the work is.
* `NumberField.exists_finitePlace_rpow_eq_of_liesOver`: the milestone, in the shape the roadmap
  pins, with the exponent bounded by `1`.
* `NumberField.exists_finitePlace_rpow_inv_eq_of_liesOver`: the same with the exponent named,
  `(e f)⁻¹`, and the prime exhibited above `v`.
* `AbsoluteValue.integerLtIdeal`: the prime the classification produces, `{y ∈ 𝓞 F | w y < 1}`,
  and `AbsoluteValue.heightOneSpectrum_eq_of_rpow_eq`: it is the only one that works, so the `𝔓`
  above is unique. `AbsoluteValue.mem_iff_apply_lt_one_of_rpow_eq` is the step that reads the
  prime off `w`, and is what Layer 0.2 uses to identify the prime of a conjugate.
* `NumberField.exists_apply_algebraMap_eq_mk_rpow`: **nonemptiness**, in the form the further
  extensions of Layer 0.1 need — above `(FinitePlace.mk 𝔭) ^ t` there is an absolute value of `F`,
  for every `t > 0`. `NumberField.exists_liesOver_finitePlace` is the case `t = 1`.
* `NumberField.FinitePlace.mk_algebraMap`: **the local extension formula at a finite place**,
  Layer 0.2's finite half, restated for `FinitePlace.mk`.
* `NumberField.isNonarchimedean_of_liesOver_finitePlace` and
  `NumberField.apply_le_one_of_liesOver_finitePlace`: the two hypotheses of the classification,
  supplied from `w.LiesOver v`.
* `NumberField.FinitePlace.mk_le_one_iff`, `mk_lt_one_iff_mem`, `mk_eq_one_iff_notMem`,
  `apply_intCast_le_one` and `isNonarchimedean_mk`: small bridges Mathlib states for
  `FinitePlace.embedding` but not for `FinitePlace.mk`.

## Implementation notes

The proof is Mathlib's `AbsoluteValue.isEquiv_of_lt_one_imp` plus one decomposition. The only
inequality that has to be proved by hand is `∀ x : F, 𝔓-adic x < 1 → w x < 1`; writing `x = n / d`
with `d` outside `𝔓` (`HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer`) turns it into two
membership statements in `𝔓`, because `w d = 1` for `d` outside `𝔓` and `w n < 1` for `n` inside.
No discrete valuation ring, no uniformizer and no unique factorization of ideals appears.

The bound on the exponent is *not* proved by hand either: Mathlib already has the local extension
formula for finite places, `NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap`,
which is Layer 0.2's finite half, and it pins the exponent to `(e f)⁻¹` at once. ⚠ Without it the
bound `t ≤ 1` still needs `absNorm 𝔭 ≤ absNorm 𝔓`, so it is not free.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
§1.3. K. Conrad, *Ostrowski for number fields*.

This is the nonarchimedean half of Layer 0.1 of the `DiophantineApproximation` roadmap.
-/

section

open IsDedekindDomain NumberField

namespace NumberField.FinitePlace

variable {F : Type*} [Field F] [NumberField F]

/-- A finite place is at most `1` at `x` exactly when the adic valuation is. -/
theorem mk_le_one_iff (P : HeightOneSpectrum (𝓞 F)) (x : F) :
    FinitePlace.mk P x ≤ 1 ↔ P.valuation F x ≤ 1 := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def,
    ← NNReal.coe_one, NNReal.coe_le_coe]
  exact WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal P)

/-- A finite place is at most `1` on the rational integers. -/
theorem apply_intCast_le_one (v : FinitePlace F) (n : ℤ) : v (n : F) ≤ 1 := by
  rw [← v.norm_embedding_eq, FinitePlace.norm_embedding]
  exact HeightOneSpectrum.adicAbv_intCast_le_one F v.maximalIdeal n

/-- A finite place is less than `1` exactly on its own prime. -/
theorem mk_lt_one_iff_mem (P : HeightOneSpectrum (𝓞 F)) (y : 𝓞 F) :
    FinitePlace.mk P (y : F) < 1 ↔ y ∈ P.asIdeal := by
  rw [FinitePlace.mk_apply]
  exact FinitePlace.norm_lt_one_iff_mem F P y

/-- A finite place is `1` exactly off its own prime. -/
theorem mk_eq_one_iff_notMem (P : HeightOneSpectrum (𝓞 F)) (y : 𝓞 F) :
    FinitePlace.mk P (y : F) = 1 ↔ y ∉ P.asIdeal := by
  rw [FinitePlace.mk_apply]
  exact FinitePlace.norm_eq_one_iff_notMem F P y

/-- A finite place is nonarchimedean. -/
theorem isNonarchimedean_mk (P : HeightOneSpectrum (𝓞 F)) :
    IsNonarchimedean ((FinitePlace.mk P).1 : F → ℝ) :=
  fun x y => FinitePlace.add_le (FinitePlace.mk P) x y

/-- **The local extension formula at a finite place** (Layer 0.2, finite half), restated for
`FinitePlace.mk`: restricted to the base field, the place of `𝔓` is the `e f`-th power of the
place of the prime below it. This is Mathlib's
`NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap` with the equivalence
unfolded. -/
theorem mk_algebraMap {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (v : HeightOneSpectrum (𝓞 K)) (P : HeightOneSpectrum (𝓞 F))
    [P.asIdeal.LiesOver v.asIdeal] (u : K) :
    FinitePlace.mk P (algebraMap K F u)
      = FinitePlace.mk v u ^ (P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K)) := by
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap v P u
  simpa [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.mk_apply] using h

end NumberField.FinitePlace

namespace AbsoluteValue

section Ideal

variable {F : Type*} [Field F] {w : AbsoluteValue F ℝ}

/-- The algebraic integers of absolute value less than one, as an ideal of `𝓞 F`. It is the prime
that the classification below attaches to `w`. -/
def integerLtIdeal (w : AbsoluteValue F ℝ) (hna : IsNonarchimedean (w : F → ℝ))
    (hle : ∀ y : 𝓞 F, w (y : F) ≤ 1) : Ideal (𝓞 F) where
  carrier := {y : 𝓞 F | w (y : F) < 1}
  add_mem' {a b} ha hb := by
    have ha' : w (a : F) < 1 := ha
    have hb' : w (b : F) < 1 := hb
    change w ((a + b : 𝓞 F) : F) < 1
    refine lt_of_le_of_lt ?_ (max_lt ha' hb')
    push_cast
    exact hna (a : F) (b : F)
  zero_mem' := by change w ((0 : 𝓞 F) : F) < 1; simp
  smul_mem' c y hy := by
    have hy' : w (y : F) < 1 := hy
    change w ((c • y : 𝓞 F) : F) < 1
    rw [smul_eq_mul]
    push_cast
    rw [map_mul]
    calc w (c : F) * w (y : F) ≤ 1 * w (y : F) :=
          mul_le_mul_of_nonneg_right (hle c) (w.nonneg _)
      _ < 1 := by rw [one_mul]; exact hy'

@[simp] theorem mem_integerLtIdeal {hna : IsNonarchimedean (w : F → ℝ)}
    {hle : ∀ y : 𝓞 F, w (y : F) ≤ 1} {y : 𝓞 F} :
    y ∈ w.integerLtIdeal hna hle ↔ w (y : F) < 1 := Iff.rfl

theorem isPrime_integerLtIdeal (hna : IsNonarchimedean (w : F → ℝ))
    (hle : ∀ y : 𝓞 F, w (y : F) ≤ 1) : (w.integerLtIdeal hna hle).IsPrime := by
  constructor
  · intro htop
    have h1 : (1 : 𝓞 F) ∈ w.integerLtIdeal hna hle := htop ▸ Submodule.mem_top
    rw [mem_integerLtIdeal] at h1
    simp at h1
  · intro a b hab
    rw [mem_integerLtIdeal] at hab
    push_cast at hab
    rw [map_mul] at hab
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    rw [mem_integerLtIdeal] at ha hb
    have ha1 : (1 : ℝ) ≤ w (a : F) := le_of_not_gt ha
    have hb1 : (1 : ℝ) ≤ w (b : F) := le_of_not_gt hb
    nlinarith [w.nonneg (a : F), w.nonneg (b : F)]

end Ideal

variable {F : Type*} [Field F] [NumberField F] {w : AbsoluteValue F ℝ}

/-- The prime of the classification is read off from `w` alone: it is `{y ∈ 𝓞 F | w y < 1}`,
whatever positive exponent is used. -/
theorem mem_iff_apply_lt_one_of_rpow_eq {P : HeightOneSpectrum (𝓞 F)} {t : ℝ} (ht : 0 < t)
    (h : ∀ y : F, w y = FinitePlace.mk P y ^ t) (y : 𝓞 F) :
    y ∈ P.asIdeal ↔ w (y : F) < 1 := by
  rw [← FinitePlace.mk_lt_one_iff_mem, h, Real.rpow_lt_one_iff' (apply_nonneg _ _) ht]

/-- The prime of the classification is determined by `w`. So the `𝔓` produced below is unique. -/
theorem heightOneSpectrum_eq_of_rpow_eq {P P' : HeightOneSpectrum (𝓞 F)} {t t' : ℝ} (ht : 0 < t)
    (ht' : 0 < t') (h : ∀ y : F, w y = FinitePlace.mk P y ^ t)
    (h' : ∀ y : F, w y = FinitePlace.mk P' y ^ t') : P = P' :=
  HeightOneSpectrum.ext (SetLike.ext fun y =>
    (mem_iff_apply_lt_one_of_rpow_eq ht h y).trans (mem_iff_apply_lt_one_of_rpow_eq ht' h' y).symm)

/-- **Ostrowski's theorem at a finite place**, for a number field: a nonarchimedean absolute value
that is at most `1` on the ring of integers and less than `1` somewhere on it is a positive real
power of the absolute value of a finite place. -/
theorem exists_heightOneSpectrum_rpow_eq (hna : IsNonarchimedean (w : F → ℝ))
    (hle : ∀ y : 𝓞 F, w (y : F) ≤ 1) (hnt : ∃ y : 𝓞 F, y ≠ 0 ∧ w (y : F) < 1) :
    ∃ (P : HeightOneSpectrum (𝓞 F)) (t : ℝ), 0 < t ∧
      ∀ y : F, w y = FinitePlace.mk P y ^ t := by
  obtain ⟨y₀, hy₀0, hy₀1⟩ := hnt
  have hIbot : w.integerLtIdeal hna hle ≠ ⊥ := by
    intro h
    have hmem : y₀ ∈ w.integerLtIdeal hna hle := hy₀1
    rw [h, Ideal.mem_bot] at hmem
    exact hy₀0 hmem
  set P : HeightOneSpectrum (𝓞 F) :=
    ⟨w.integerLtIdeal hna hle, isPrime_integerLtIdeal hna hle, hIbot⟩ with hPdef
  have hmemP : ∀ y : 𝓞 F, y ∈ P.asIdeal ↔ w (y : F) < 1 := fun _ => Iff.rfl
  have himp : ∀ x : F, (FinitePlace.mk P).1 x < 1 → w x < 1 := by
    intro x hx
    have hx' : FinitePlace.mk P x < 1 := hx
    obtain ⟨n, d, hnd⟩ :=
      P.exists_primeCompl_mul_eq_of_integer x ((FinitePlace.mk_le_one_iff P x).mp hx'.le)
    have hd_notin : (d : 𝓞 F) ∉ P.asIdeal := d.2
    have hwd1 : w ((d : 𝓞 F) : F) = 1 :=
      le_antisymm (hle d) (le_of_not_gt fun h => hd_notin ((hmemP _).mpr h))
    have hWd1 : FinitePlace.mk P ((d : 𝓞 F) : F) = 1 :=
      (FinitePlace.mk_eq_one_iff_notMem P _).mpr hd_notin
    have hWn : FinitePlace.mk P ((n : 𝓞 F) : F) < 1 := by
      have h1 : FinitePlace.mk P x * FinitePlace.mk P ((d : 𝓞 F) : F)
          = FinitePlace.mk P ((n : 𝓞 F) : F) := by
        rw [← map_mul]; exact congrArg (FinitePlace.mk P) hnd
      rw [hWd1, mul_one] at h1
      rw [← h1]
      exact hx'
    have hwn : w ((n : 𝓞 F) : F) < 1 :=
      (hmemP _).mp ((FinitePlace.mk_lt_one_iff_mem P n).mp hWn)
    have hxd : w x * w ((d : 𝓞 F) : F) = w ((n : 𝓞 F) : F) := by
      rw [← map_mul]; exact congrArg w hnd
    rw [hwd1, mul_one] at hxd
    rw [hxd]
    exact hwn
  have hWnt : (FinitePlace.mk P).1.IsNontrivial := by
    refine ⟨(y₀ : F), by simpa using hy₀0, ?_⟩
    exact ne_of_lt ((FinitePlace.mk_lt_one_iff_mem P y₀).mpr ((hmemP _).mpr hy₀1))
  obtain ⟨t, ht, hfun⟩ := isEquiv_iff_exists_rpow_eq.mp (isEquiv_of_lt_one_imp hWnt himp)
  exact ⟨P, t, ht, fun y => (congrFun hfun y).symm⟩

end AbsoluteValue

namespace AbsoluteValue

/-- An absolute value lying over `v` agrees with `v` on the base field, by definition of
`AbsoluteValue.under`. -/
theorem apply_algebraMap_of_liesOver {K F : Type*} [Field K] [Field F] [Algebra K F]
    {v : AbsoluteValue K ℝ} (w : AbsoluteValue F ℝ) [w.LiesOver v] (y : K) :
    w (algebraMap K F y) = v y := by
  conv_rhs => rw [← AbsoluteValue.LiesOver.under_eq w v]
  rfl

end AbsoluteValue

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

/-- An absolute value lying over a finite place is nonarchimedean: it is at most `1` on the
rational integers, which is all the criterion needs. -/
theorem isNonarchimedean_of_liesOver_finitePlace (v : FinitePlace K) (w : AbsoluteValue F ℝ)
    [w.LiesOver v.1] : IsNonarchimedean (w : F → ℝ) :=
  AbsoluteValue.isNonarchimedean_of_natCast_le_one fun n => by
    rw [show ((n : ℕ) : F) = algebraMap K F ((n : ℕ) : K) by push_cast; rfl,
      AbsoluteValue.apply_algebraMap_of_liesOver (v := v.1) w]
    exact_mod_cast v.apply_intCast_le_one (n : ℤ)

/-- An absolute value lying over a finite place is at most `1` on the ring of integers. -/
theorem apply_le_one_of_liesOver_finitePlace (v : FinitePlace K) (w : AbsoluteValue F ℝ)
    [w.LiesOver v.1] (y : 𝓞 F) : w (y : F) ≤ 1 :=
  AbsoluteValue.le_one_of_isIntegral (isNonarchimedean_of_liesOver_finitePlace v w)
    (fun n => by
      rw [← map_intCast (algebraMap K F) n, AbsoluteValue.apply_algebraMap_of_liesOver (v := v.1) w]
      exact v.apply_intCast_le_one n)
    (RingOfIntegers.isIntegral_coe y)

/-- **Layer 0.1, the nonarchimedean half, with the exponent named.** An absolute value of `F`
lying over a finite place `v` of `K` is the `(e f)⁻¹`-th power of the finite place of a prime
`𝔓` of `𝓞 F` above the prime of `v`, with `e` and `f` the ramification index and the inertia
degree of `𝔓`. -/
theorem exists_finitePlace_rpow_inv_eq_of_liesOver (v : FinitePlace K) (w : AbsoluteValue F ℝ)
    [w.LiesOver v.1] :
    ∃ P : HeightOneSpectrum (𝓞 F), P.asIdeal.LiesOver v.maximalIdeal.asIdeal ∧
      ∀ y : F, w y = FinitePlace.mk P y ^
        (((P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ))⁻¹ := by
  have hres : ∀ y : K, w (algebraMap K F y) = v y :=
    AbsoluteValue.apply_algebraMap_of_liesOver w
  have hint : ∀ n : ℤ, w ((n : ℤ) : F) ≤ 1 := by
    intro n
    rw [← map_intCast (algebraMap K F) n, hres]
    exact v.apply_intCast_le_one n
  have hna : IsNonarchimedean (w : F → ℝ) := isNonarchimedean_of_liesOver_finitePlace v w
  have hle : ∀ y : 𝓞 F, w (y : F) ≤ 1 := apply_le_one_of_liesOver_finitePlace v w
  have hcoe : ∀ u : 𝓞 K,
      ((algebraMap (𝓞 K) (𝓞 F) u : 𝓞 F) : F) = algebraMap K F ((u : 𝓞 K) : K) := by
    intro u
    rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 F) F, ← IsScalarTower.algebraMap_apply (𝓞 K) K F]
  have hvmem : ∀ u : 𝓞 K, u ∈ v.maximalIdeal.asIdeal ↔ v ((u : 𝓞 K) : K) < 1 := by
    intro u
    rw [← FinitePlace.mk_lt_one_iff_mem, FinitePlace.mk_maximalIdeal]
  obtain ⟨z, hzmem, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.maximalIdeal.ne_bot
  have hzK0 : ((z : 𝓞 K) : K) ≠ 0 := fun h => hz0 (by exact_mod_cast h)
  have hvz : v ((z : 𝓞 K) : K) < 1 := (hvmem z).mp hzmem
  have hzF0 : algebraMap (𝓞 K) (𝓞 F) z ≠ 0 := fun h => hz0 <|
    (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 F))).mp h
  have hwzF : w ((algebraMap (𝓞 K) (𝓞 F) z : 𝓞 F) : F) < 1 := by
    rw [hcoe z, hres]; exact hvz
  obtain ⟨P, t, ht, hPt⟩ :=
    AbsoluteValue.exists_heightOneSpectrum_rpow_eq hna hle ⟨_, hzF0, hwzF⟩
  have hmem : ∀ y : 𝓞 F, y ∈ P.asIdeal ↔ w (y : F) < 1 := by
    intro y
    rw [← FinitePlace.mk_lt_one_iff_mem, hPt, Real.rpow_lt_one_iff' (by positivity) ht]
  have hover : P.asIdeal.LiesOver v.maximalIdeal.asIdeal := by
    refine ⟨?_⟩
    ext u
    rw [Ideal.under_def, Ideal.mem_comap, hmem, hcoe u, hres, ← hvmem u]
  refine ⟨P, hover, ?_⟩
  set e := P.asIdeal.ramificationIdx (𝓞 K) with he
  set f := P.asIdeal.inertiaDeg (𝓞 K) with hf
  have hef : 0 < e * f :=
    Nat.mul_pos (P.asIdeal.ramificationIdx_pos (𝓞 K)) (P.asIdeal.inertiaDeg_pos (𝓞 K))
  have hloc : ∀ u : K,
      FinitePlace.mk P (algebraMap K F u) = FinitePlace.mk v.maximalIdeal u ^ (e * f) := fun u =>
    FinitePlace.mk_algebraMap v.maximalIdeal P u
  have hb0 : 0 < FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) := FinitePlace.pos_iff.mpr hzK0
  have hb1 : FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) < 1 := by
    rw [FinitePlace.mk_maximalIdeal]; exact hvz
  have hkey : FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) ^ (((e * f : ℕ) : ℝ) * t)
      = FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) ^ (1 : ℝ) := by
    rw [Real.rpow_mul hb0.le, Real.rpow_natCast, Real.rpow_one, ← hloc ((z : 𝓞 K) : K), ← hPt,
      hres, FinitePlace.mk_maximalIdeal]
  have htef : ((e * f : ℕ) : ℝ) * t = 1 := (Real.rpow_right_inj hb0 hb1.ne).mp hkey
  have ht' : t = (((e * f : ℕ) : ℝ))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact htef)
  intro y
  rw [hPt y, ht']

/-- **Layer 0.1, the nonarchimedean half, in the shape the roadmap pins.** An absolute value of
`F` lying over a finite place of `K` is a positive power, of exponent at most `1`, of the absolute
value of a finite place of `F`. ⚠ It is a finite place of `F` itself only when the exponent is
`1`, that is, only for an unramified prime of inertia degree one. -/
theorem exists_finitePlace_rpow_eq_of_liesOver (v : FinitePlace K) (w : AbsoluteValue F ℝ)
    [w.LiesOver v.1] :
    ∃ (P : HeightOneSpectrum (𝓞 F)) (t : ℝ), 0 < t ∧ t ≤ 1 ∧
      ∀ y : F, w y = FinitePlace.mk P y ^ t := by
  obtain ⟨P, hover, hPt⟩ := exists_finitePlace_rpow_inv_eq_of_liesOver (K := K) v w
  have hef : 0 < P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K) :=
    Nat.mul_pos (P.asIdeal.ramificationIdx_pos (𝓞 K)) (P.asIdeal.inertiaDeg_pos (𝓞 K))
  have hefR : (1 : ℝ) ≤ ((P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) :=
    by exact_mod_cast hef
  exact ⟨P, _, by positivity, inv_le_one_of_one_le₀ hefR, hPt⟩

end NumberField

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

/-- **Above a power of a finite place there is an absolute value.** Given a prime `𝔭` of `𝓞 K`
and an exponent `t > 0`, some absolute value of `F` restricts to `(FinitePlace.mk 𝔭) ^ t`: take a
prime `𝔓` of `𝓞 F` above `𝔭` and the exponent `t / (e f)`. The exponent has to be allowed to move,
which is why `AbsoluteValue.nonarchRpow` is stated for every positive exponent. -/
theorem exists_apply_algebraMap_eq_mk_rpow (P : HeightOneSpectrum (𝓞 K)) {t : ℝ} (ht : 0 < t) :
    ∃ w : AbsoluteValue F ℝ, ∀ u : K, w (algebraMap K F u) = FinitePlace.mk P u ^ t := by
  obtain ⟨⟨Q, hQprime, hQover⟩⟩ :=
    (inferInstance : Nonempty (Ideal.primesOver P.asIdeal (𝓞 F)))
  have hQbot : Q ≠ ⊥ := fun h => P.ne_bot (by
    rw [hQover.over, h, Ideal.under_def, ← RingHom.ker_eq_comap_bot,
      (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 F))])
  set R : HeightOneSpectrum (𝓞 F) := ⟨Q, hQprime, hQbot⟩ with hR
  have hover : R.asIdeal.LiesOver P.asIdeal := hQover
  set n := R.asIdeal.ramificationIdx (𝓞 K) * R.asIdeal.inertiaDeg (𝓞 K) with hn
  have hn0 : 0 < n :=
    Nat.mul_pos (R.asIdeal.ramificationIdx_pos (𝓞 K)) (R.asIdeal.inertiaDeg_pos (𝓞 K))
  have hnR : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast hn0
  refine ⟨AbsoluteValue.nonarchRpow (FinitePlace.isNonarchimedean_mk R) (div_pos ht hnR),
    fun u => ?_⟩
  have hb : (0 : ℝ) ≤ FinitePlace.mk P u := apply_nonneg _ u
  change FinitePlace.mk R (algebraMap K F u) ^ (t / (n : ℝ)) = FinitePlace.mk P u ^ t
  rw [FinitePlace.mk_algebraMap P R u, ← Real.rpow_natCast _ n, ← Real.rpow_mul hb]
  congr 1
  field_simp

/-- **Above a finite place there is an absolute value.** The witness is the `(e f)⁻¹`-th power of
the place of any prime of `𝓞 F` above the prime of `v`; it is a genuine finite place of `F` only
when that prime is unramified of inertia degree one, which is why the power has to be taken. -/
theorem exists_liesOver_finitePlace (v : FinitePlace K) :
    ∃ w : AbsoluteValue F ℝ, w.LiesOver v.1 := by
  obtain ⟨w, hw⟩ := exists_apply_algebraMap_eq_mk_rpow (F := F) v.maximalIdeal zero_lt_one
  refine ⟨w, ⟨AbsoluteValue.ext fun u => ?_⟩⟩
  rw [show (w.under K) u = w (algebraMap K F u) from rfl, hw u, Real.rpow_one,
    FinitePlace.mk_maximalIdeal]
  rfl

end NumberField

end
end Upstream1

-- Upstream file DiophantineApproximation/PlacesOverInfinite.lean
section Upstream2
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






-- Used only inside proofs.



/-!
# The absolute values of a field lying over an infinite place

Let `K ⊆ F` be fields, `v` an infinite place of `K` and `w` an absolute value of `F` with
`w.LiesOver v` — Mathlib's `AbsoluteValue.LiesOver`. Then `w` is the absolute value of an
**infinite place of `F`**: there is a ring homomorphism `φ : F →+* ℂ` with `w = |φ ·|`.

⚠ Unlike the finite case, no power appears and **no finiteness hypothesis is needed**: `F` may be
any extension field of `K` whatsoever. The reason is that the whole argument happens inside the
completion `F_w`, which is a normed `ℝ`-algebra and a field, hence `ℝ` or `ℂ` by Gelfand–Mazur —
Mathlib's `NormedAlgebra.Real.nonempty_algEquiv_or`, which asks neither for completeness nor for
finite dimension.

The archimedean half of Ostrowski's theorem over a number field, which Mathlib's
`NumberTheory/Ostrowski.lean` proves over `ℚ` and records extending to number fields as a TODO.

## Main results

* `NumberField.isInfinitePlace_of_liesOver` and `NumberField.exists_infinitePlace_eq_of_liesOver`:
  the milestone, in the two shapes.
* `NumberField.exists_liesOver_infinitePlace`: above an infinite place of `K` there is an absolute
  value of `F`, for `F / K` algebraic. Here, unlike at a finite place, the witness *is* an
  infinite place of `F`.
* `AbsoluteValue.isInfinitePlace_of_realRingHom`: the step that does the work — if the completion
  of `F` at `w` contains an isometric copy of `ℝ`, then `w` is an infinite place.
* `NumberField.exists_realRingHom_completion_of_liesOver`: that isometric copy, imported from
  `K_v`. This is the only place where `v` is used at all.
* `AbsoluteValue.eq_norm_of_apply_ofReal`: an absolute value of `ℂ` that restricts to the usual
  one on `ℝ` is the usual one. This is what turns Gelfand–Mazur's `ℝ`-algebra isomorphism into an
  isometry, and Mathlib does not have it.

## Implementation notes

Getting `NormedAlgebra ℝ F_w` is the only place where `v` is used, and it is used only to know
that `K_v` is `ℝ` or `ℂ` — `NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal` and
`ringEquivComplexOfIsComplex`. The completion of `ℚ` at its archimedean place would do just as
well, but Mathlib does not identify it with `ℝ`, whereas it does identify `K_v`.

⚠ The `Algebra` instance on the completions is *not* taken from Mathlib's
`AbsoluteValue.Completion.algebraOfLiesOver`, which is deliberately not an instance (it makes
non-defeq diamonds at `K = F`). The underlying ring homomorphism
`UniformSpace.Completion.mapRingHom` is used directly, which is all the proof wants.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
§1.3. K. Conrad, *Ostrowski for number fields*.

This is the archimedean half of Layer 0.1 of the `DiophantineApproximation` roadmap.
-/

section

open Filter NumberField

/-- An absolute value of `ℂ` that restricts to the usual absolute value on `ℝ` is the usual
absolute value. -/
theorem AbsoluteValue.eq_norm_of_apply_ofReal {N : AbsoluteValue ℂ ℝ}
    (h : ∀ r : ℝ, N (r : ℂ) = |r|) (z : ℂ) : N z = ‖z‖ := by
  have hI : N Complex.I = 1 := by
    have h2 : N Complex.I ^ 2 = 1 := by
      rw [← map_pow, Complex.I_sq, show ((-1 : ℂ)) = ((-1 : ℝ) : ℂ) by norm_num, h]
      norm_num
    nlinarith [N.nonneg Complex.I]
  have hupper : ∀ y : ℂ, N y ≤ 2 * ‖y‖ := by
    intro y
    have hy : y = (y.re : ℂ) + (y.im : ℂ) * Complex.I := (Complex.re_add_im y).symm
    calc N y ≤ N ((y.re : ℂ)) + N ((y.im : ℂ) * Complex.I) := by
          conv_lhs => rw [hy]
          exact N.add_le _ _
      _ = |y.re| + |y.im| := by rw [map_mul, hI, mul_one, h, h]
      _ ≤ 2 * ‖y‖ := by
          have h1 := Complex.abs_re_le_norm y
          have h2 := Complex.abs_im_le_norm y
          linarith
  have hle : ∀ y : ℂ, N y ≤ ‖y‖ := by
    intro y
    by_contra hcon
    push Not at hcon
    have hNy : 0 < N y := lt_of_le_of_lt (norm_nonneg y) hcon
    set q := ‖y‖ / N y with hq
    have hq0 : 0 ≤ q := div_nonneg (norm_nonneg y) hNy.le
    have hq1 : q < 1 := (div_lt_one hNy).mpr hcon
    have hone : ∀ n : ℕ, (1 : ℝ) ≤ 2 * q ^ n := by
      intro n
      have hn := hupper (y ^ n)
      rw [map_pow, norm_pow] at hn
      rw [hq, div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hNy n), one_mul]
      exact hn
    have hlim : Tendsto (fun n : ℕ => 2 * q ^ n) atTop (nhds 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_nonneg hq0])).const_mul 2
    linarith [ge_of_tendsto' hlim hone]
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · refine le_antisymm (hle z) ?_
    have h1 := hle z⁻¹
    rw [map_inv₀, norm_inv] at h1
    have hNz : 0 < N z := N.pos hz0
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    exact (inv_le_inv₀ hNz hnz).mp h1

theorem AbsoluteValue.isInfinitePlace_of_realRingHom {F : Type*} [Field F]
    {w : AbsoluteValue F ℝ} (ι : ℝ →+* w.Completion) (hι : ∀ r : ℝ, ‖ι r‖ = ‖r‖) :
    IsInfinitePlace w := by
  let _ : Algebra ℝ w.Completion := ι.toAlgebra
  have hmap : ∀ r : ℝ, algebraMap ℝ w.Completion r = ι r := fun _ => rfl
  let _ : NormedAlgebra ℝ w.Completion :=
    { norm_smul_le := fun r x => by
        rw [Algebra.smul_def, hmap, norm_mul, hι] }
  obtain ⟨ψ, hψ⟩ : ∃ ψ : w.Completion →+* ℂ, ∀ x, ‖ψ x‖ = ‖x‖ := by
    rcases NormedAlgebra.Real.nonempty_algEquiv_or w.Completion with hr | hr
    · obtain ⟨e⟩ := hr
      have hs : ∀ r : ℝ, ‖e.symm r‖ = ‖r‖ := fun r => by
        rw [show e.symm r = algebraMap ℝ w.Completion r by simpa using e.symm.commutes r, hmap, hι]
      refine ⟨Complex.ofRealHom.comp e.toRingHom, fun x => ?_⟩
      rw [RingHom.comp_apply]
      rw [show (Complex.ofRealHom (e.toRingHom x)) = ((e x : ℝ) : ℂ) from rfl,
        Complex.norm_real, ← hs (e x), AlgEquiv.symm_apply_apply]
    · obtain ⟨e⟩ := hr
      have hs : ∀ r : ℝ, ‖e.symm (r : ℂ)‖ = ‖r‖ := fun r => by
        rw [show e.symm (r : ℂ) = algebraMap ℝ w.Completion r by
          simpa using e.symm.commutes r, hmap, hι]
      let N : AbsoluteValue ℂ ℝ :=
        { toFun := fun z => ‖e.symm z‖,
          map_mul' := fun x y => by rw [map_mul, norm_mul],
          nonneg' := fun _ => norm_nonneg _,
          eq_zero' := fun z => by rw [norm_eq_zero, EmbeddingLike.map_eq_zero_iff],
          add_le' := fun x y => by rw [map_add]; exact norm_add_le _ _ }
      have hNr : ∀ r : ℝ, N (r : ℂ) = |r| := fun r => by
        change ‖e.symm (r : ℂ)‖ = |r|
        rw [hs r, Real.norm_eq_abs]
      have hN : ∀ z : ℂ, ‖e.symm z‖ = ‖z‖ := AbsoluteValue.eq_norm_of_apply_ofReal hNr
      refine ⟨e.toRingHom, fun x => ?_⟩
      change ‖e x‖ = ‖x‖
      rw [← hN (e x), AlgEquiv.symm_apply_apply]
  -- In Mathlib 4.36 an absolute-value completion has its own structure.
  -- Its algebra map embeds F with norm exactly w, including at zero.
  refine ⟨ψ.comp (algebraMap F w.Completion), ?_⟩
  refine AbsoluteValue.ext fun x => ?_
  rw [place_apply, RingHom.comp_apply, hψ]
  rw [AbsoluteValue.Completion.algebraMap_def, AbsoluteValue.Completion.norm_coe]
  rfl

open NumberField.InfinitePlace in
/-- An isometric copy of `ℝ` inside the completion of `F` at an absolute value lying over an
infinite place of `K`. -/
theorem NumberField.exists_realRingHom_completion_of_liesOver
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : NumberField.InfinitePlace K) (w : AbsoluteValue F ℝ) [w.LiesOver v.1] :
    ∃ ι : ℝ →+* w.Completion, ∀ r : ℝ, ‖ι r‖ = ‖r‖ := by
  -- Use the isometric extension now bundled by Mathlib. An infinite
  -- place completion is definitionally its absolute-value completion.
  let g := AbsoluteValue.Completion.map v.1 w
  have hg : ∀ y : (v.1).Completion, ‖g y‖ = ‖y‖ :=
    (AddMonoidHomClass.isometry_iff_norm g).mp
      (AbsoluteValue.Completion.isometry_map v.1 w)
  rcases v.isReal_or_isComplex with hv | hv
  · refine ⟨g.comp (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm.toRingHom,
      fun r => ?_⟩
    have hemb : ∀ y : NumberField.InfinitePlace.Completion v,
        ‖NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hv y‖ = ‖y‖ :=
      (AddMonoidHomClass.isometry_iff_norm _).mp
        (NumberField.InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv)
    have hr : ‖(NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm r‖ = ‖r‖ := by
      rw [← hemb ((NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm r),
        ← NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal_apply hv,
        RingEquiv.apply_symm_apply]
    change ‖g ((NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm r)‖ = ‖r‖
    rw [hg, hr]
  · refine ⟨g.comp ((NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm.toRingHom.comp
        Complex.ofRealHom), fun r => ?_⟩
    have hemb : ∀ y : NumberField.InfinitePlace.Completion v,
        ‖NumberField.InfinitePlace.Completion.extensionEmbedding v y‖ = ‖y‖ :=
      (AddMonoidHomClass.isometry_iff_norm _).mp
        (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding v)
    have hr : ‖(NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm
        (r : ℂ)‖ = ‖r‖ := by
      rw [← hemb ((NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm
          (r : ℂ)),
        ← NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply hv,
        RingEquiv.apply_symm_apply, Complex.norm_real]
    change ‖g ((NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm
        (Complex.ofRealHom r))‖ = ‖r‖
    rw [hg]
    exact hr

namespace NumberField

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- **Layer 0.1, the archimedean half.** An absolute value of `F` lying over an infinite place of
`K` is the absolute value of an infinite place of `F`. ⚠ No finiteness of `F / K` is used. -/
theorem isInfinitePlace_of_liesOver (v : InfinitePlace K) (w : AbsoluteValue F ℝ)
    [w.LiesOver v.1] : IsInfinitePlace w :=
  let ⟨ι, hι⟩ := exists_realRingHom_completion_of_liesOver v w
  AbsoluteValue.isInfinitePlace_of_realRingHom ι hι

/-- **Layer 0.1, the archimedean half**, in the shape the roadmap pins. -/
theorem exists_infinitePlace_eq_of_liesOver (v : InfinitePlace K) (w : AbsoluteValue F ℝ)
    [w.LiesOver v.1] : ∃ w' : InfinitePlace F, w'.1 = w :=
  (isInfinitePlace_iff w).mp (isInfinitePlace_of_liesOver v w)

/-- **Above an infinite place there is an infinite place.** Unlike at a finite place, the witness
needs no root taken: the extension of an infinite place is an infinite place on the nose. -/
theorem exists_liesOver_infinitePlace [Algebra.IsAlgebraic K F] (v : InfinitePlace K) :
    ∃ w : InfinitePlace F, (w.1).LiesOver v.1 := by
  let _ : Algebra K ℂ := v.embedding.toAlgebra
  let ψ : F →ₐ[K] ℂ := IsAlgClosed.lift
  refine ⟨InfinitePlace.mk ψ.toRingHom, ⟨AbsoluteValue.ext fun u => ?_⟩⟩
  change ‖ψ (algebraMap K F u)‖ = v.1 u
  rw [ψ.commutes u, RingHom.algebraMap_toAlgebra]
  conv_rhs => rw [← v.mk_embedding]
  rfl

end NumberField

section Examples

/-! ### Acceptance criteria -/

/-- **No finiteness hypothesis is used.** The archimedean half of Layer 0.1 holds for an arbitrary
field extension `F / K`: no `NumberField F`, no `FiniteDimensional K F`, not even algebraicity.
Contrast the nonarchimedean half, whose statement mentions the ramification index and the inertia
degree and so needs `F / K` finite. -/
example {K F : Type*} [Field K] [Field F] [Algebra K F] (v : NumberField.InfinitePlace K)
    (w : AbsoluteValue F ℝ) [w.LiesOver v.1] : NumberField.IsInfinitePlace w :=
  NumberField.isInfinitePlace_of_liesOver v w

/-- **The exponent is `1`.** At an infinite place the absolute values above `v` are the infinite
places above `v` on the nose, with no root taken — the one structural difference from the
nonarchimedean half. -/
example {K F : Type*} [Field K] [Field F] [Algebra K F] (v : NumberField.InfinitePlace K)
    (w : AbsoluteValue F ℝ) [w.LiesOver v.1] :
    ∃ w' : NumberField.InfinitePlace F, ∀ y : F, w y = w' y := by
  obtain ⟨w', hw'⟩ := NumberField.exists_infinitePlace_eq_of_liesOver v w
  exact ⟨w', fun y => by rw [← hw']; rfl⟩

/-- **The complex lemma is what makes Gelfand–Mazur an isometry.** Without it one knows only that
`F_w` is `ℝ`-algebra isomorphic to `ℂ`, which says nothing about norms; with it, conjugation —
any `ℝ`-algebra automorphism of `ℂ` — is norm-preserving. -/
example (f : ℂ ≃ₐ[ℝ] ℂ) (z : ℂ) : ‖f z‖ = ‖z‖ := by
  refine AbsoluteValue.eq_norm_of_apply_ofReal (N :=
    { toFun := fun u => ‖f u‖,
      map_mul' := fun x y => by rw [map_mul, norm_mul],
      nonneg' := fun _ => norm_nonneg _,
      eq_zero' := fun u => by rw [norm_eq_zero, EmbeddingLike.map_eq_zero_iff],
      add_le' := fun x y => by rw [map_add]; exact norm_add_le _ _ }) ?_ z
  intro r
  change ‖f ((r : ℝ) : ℂ)‖ = |r|
  rw [show ((r : ℝ) : ℂ) = algebraMap ℝ ℂ r from rfl, f.commutes r]
  simp

end Examples

end
end Upstream2

-- Upstream file DiophantineApproximation/PlacesOver.lean
section Upstream3
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.



/-!
# Above every place of a number field there are finitely many, and at least one

For an extension `F / K` of number fields and a place `v` of `K` — infinite or finite — the set
of absolute values of `F` lying over `v` is finite and nonempty. Both halves rest on the
classification of Layer 0.1: the absolute values over an infinite place are the infinite places
of `F` above it, and those over a finite place are the `(e f)⁻¹`-th powers of the finite places
of `F` above it.

## Main results

* `NumberField.finite_nonempty_setOf_liesOver`: the milestone, both halves at once, for a place
  given as an absolute value with `IsInfinitePlace v ∨ IsFinitePlace v`.
* `NumberField.finite_setOf_liesOver_infinitePlace`, `NumberField.finite_setOf_liesOver_finitePlace`
  and the two `exists_liesOver_*` theorems: the four statements it is assembled from.
* `NumberField.isNonarchimedean_iff_isFinitePlace`: `w` is nonarchimedean exactly when `v` is
  finite.
* `NumberField.exists_liesOver_of_liesOver`: every `w` over `v` extends to every further number
  field. These two are what the roadmap asks for beside the classification.

## Implementation notes

⚠ The hypothesis `IsInfinitePlace v ∨ IsFinitePlace v` is not decoration: an absolute value of `K`
that is neither, for instance `(|·|_v) ^ (1/2)`, still has absolute values over it — its own
square roots of the places over `v` — and the set is still finite and nonempty, but nothing in
this file proves that, because the classification is stated for places.

At a finite place the fibre is *not* a set of finite places of `F`: its members are roots of
them. Nonemptiness therefore goes through `AbsoluteValue.nonarchRpow`, which Mathlib does not
have, and it is exactly the reason that construction exists.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
§1.3.

This is Layer 0.1 of the `DiophantineApproximation` roadmap.
-/

section

open IsDedekindDomain NumberField

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

/-- Over an infinite place of `K` there are finitely many absolute values of `F`: they are among
the infinite places of `F`, of which there are finitely many. -/
theorem finite_setOf_liesOver_infinitePlace (v : InfinitePlace K) :
    {w : AbsoluteValue F ℝ | w.LiesOver v.1}.Finite := by
  refine Set.Finite.subset (Set.finite_range (fun w' : InfinitePlace F => w'.1)) ?_
  intro w hw
  have : w.LiesOver v.1 := hw
  obtain ⟨w', hw'⟩ := exists_infinitePlace_eq_of_liesOver v w
  exact ⟨w', hw'⟩

/-- Over a finite place of `K` there are finitely many absolute values of `F`: each is the
`(e f)⁻¹`-th power of the place of a prime of `𝓞 F` above the prime of `v`, and there are finitely
many such primes. -/
theorem finite_setOf_liesOver_finitePlace (v : FinitePlace K) :
    {w : AbsoluteValue F ℝ | w.LiesOver v.1}.Finite := by
  have hexp : ∀ P : HeightOneSpectrum (𝓞 F),
      (0 : ℝ) < (((P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ))⁻¹ := by
    intro P
    refine inv_pos.mpr ?_
    exact_mod_cast Nat.mul_pos (P.asIdeal.ramificationIdx_pos (𝓞 K))
      (P.asIdeal.inertiaDeg_pos (𝓞 K))
  set Φ : HeightOneSpectrum (𝓞 F) → AbsoluteValue F ℝ := fun P =>
    AbsoluteValue.nonarchRpow (FinitePlace.isNonarchimedean_mk P) (hexp P) with hΦ
  set S : Set (HeightOneSpectrum (𝓞 F)) :=
    {P | P.asIdeal.LiesOver v.maximalIdeal.asIdeal} with hS
  have hSfin : S.Finite := by
    refine Set.Finite.subset
      ((Algebra.QuasiFinite.finite_primesOver (S := 𝓞 F) v.maximalIdeal.asIdeal).preimage
        (Function.Injective.injOn HeightOneSpectrum.asIdeal_injective)) ?_
    exact fun P hP => ⟨P.isPrime, hP⟩
  refine Set.Finite.subset (hSfin.image Φ) ?_
  intro w hw
  have : w.LiesOver v.1 := hw
  obtain ⟨P, hover, hPt⟩ := exists_finitePlace_rpow_inv_eq_of_liesOver (K := K) v w
  exact ⟨P, hover, (AbsoluteValue.ext fun y => (hPt y).symm)⟩

/-- **Layer 0.1, the fibre.** Above every place of `K` there are finitely many absolute values of
`F`, and at least one. -/
theorem finite_nonempty_setOf_liesOver (v : AbsoluteValue K ℝ)
    (hv : IsInfinitePlace v ∨ IsFinitePlace v) :
    {w : AbsoluteValue F ℝ | w.LiesOver v}.Finite ∧
      {w : AbsoluteValue F ℝ | w.LiesOver v}.Nonempty := by
  rcases hv with h | h
  · obtain ⟨v', rfl⟩ := (isInfinitePlace_iff v).mp h
    refine ⟨finite_setOf_liesOver_infinitePlace v', ?_⟩
    obtain ⟨w, hw⟩ := exists_liesOver_infinitePlace (F := F) v'
    exact ⟨w.1, hw⟩
  · obtain ⟨v', rfl⟩ := (isFinitePlace_iff v).mp h
    exact ⟨finite_setOf_liesOver_finitePlace v', exists_liesOver_finitePlace (F := F) v'⟩

/-- **An infinite place and a finite place never have the same underlying absolute value.** The
infinite one takes the value `2` at `2`, the finite one at most `1`. -/
theorem InfinitePlace.val_ne_finitePlace_val (v : InfinitePlace K) (u : FinitePlace K) :
    v.1 ≠ u.1 := by
  intro hcon
  have h1 : v.1 (((2 : ℕ) : K)) = 2 := by
    rw [← NumberField.InfinitePlace.coe_apply, NumberField.InfinitePlace.map_natCast]
    norm_num
  have h2 : u.1 (((2 : ℕ) : K)) ≤ 1 := by
    rw [← NumberField.FinitePlace.coe_apply,
      show (((2 : ℕ) : K)) = (((2 : ℤ) : K)) by push_cast; ring]
    exact NumberField.FinitePlace.apply_intCast_le_one u 2
  rw [hcon] at h1
  linarith

/-- **An absolute value over a place is nonarchimedean exactly when the place is finite.** -/
theorem isNonarchimedean_iff_isFinitePlace (v : AbsoluteValue K ℝ)
    (hv : IsInfinitePlace v ∨ IsFinitePlace v) (w : AbsoluteValue F ℝ) [w.LiesOver v] :
    IsNonarchimedean (w : F → ℝ) ↔ IsFinitePlace v := by
  refine ⟨fun hna => ?_, fun h => ?_⟩
  · rcases hv with h | h
    · exfalso
      obtain ⟨v', rfl⟩ := (isInfinitePlace_iff v).mp h
      obtain ⟨φ, hφ⟩ := isInfinitePlace_of_liesOver v' w
      have h2 : w ((1 : F) + 1) = 2 := by
        rw [← hφ, place_apply]
        rw [show ((1 : F) + 1) = ((2 : ℕ) : F) by push_cast; ring, map_natCast]
        norm_num
      have h1 : w (1 : F) = 1 := w.map_one
      have := hna (1 : F) 1
      rw [h2, h1] at this
      norm_num at this
    · exact h
  · obtain ⟨v', rfl⟩ := (isFinitePlace_iff v).mp h
    exact isNonarchimedean_of_liesOver_finitePlace v' w

/-- **Every absolute value over a place extends further.** If `w` of `F` lies over a place of `K`,
then some absolute value of any number field `F'` over `F` lies over `w`. -/
theorem exists_liesOver_of_liesOver {F' : Type*} [Field F'] [NumberField F'] [Algebra F F']
    (v : AbsoluteValue K ℝ) (hv : IsInfinitePlace v ∨ IsFinitePlace v) (w : AbsoluteValue F ℝ)
    [w.LiesOver v] : ∃ w' : AbsoluteValue F' ℝ, w'.LiesOver w := by
  rcases hv with h | h
  · obtain ⟨v', rfl⟩ := (isInfinitePlace_iff v).mp h
    obtain ⟨w'', hw''⟩ := exists_infinitePlace_eq_of_liesOver v' w
    obtain ⟨u, hu⟩ := exists_liesOver_infinitePlace (F := F') w''
    exact ⟨u.1, hw'' ▸ hu⟩
  · obtain ⟨v', rfl⟩ := (isFinitePlace_iff v).mp h
    obtain ⟨P, t, ht, -, hPt⟩ := exists_finitePlace_rpow_eq_of_liesOver (K := K) v' w
    obtain ⟨w', hw'⟩ := exists_apply_algebraMap_eq_mk_rpow (F := F') P ht
    refine ⟨w', ⟨AbsoluteValue.ext fun u => ?_⟩⟩
    rw [show (w'.under F) u = w' (algebraMap F F' u) from rfl, hw' u, ← hPt u]

end NumberField

section Examples

/-! ### Acceptance criteria -/

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

/-- **The fibre over `v` in the trivial extension is `{v}`.** -/
example (v w : AbsoluteValue K ℝ) [w.LiesOver v] : w = v := by
  have h := AbsoluteValue.LiesOver.under_eq w v
  refine AbsoluteValue.ext fun x => ?_
  rw [← h]
  rfl

/-- **Rejection test: the exponent of Layer 0.1 cannot be dropped.** The place of a prime `𝔓` of
`𝓞 F` restricts to the place of the prime below it only when `e f = 1`; at a ramified prime, or at
one of inertia degree above one, `FinitePlace.mk 𝔓` does **not** lie over `v`, so a statement
asking for an absolute value over `v` to be a finite place of `F` would be false. -/
example (v : FinitePlace K) (P : HeightOneSpectrum (𝓞 F))
    [P.asIdeal.LiesOver v.maximalIdeal.asIdeal]
    (h : P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K) ≠ 1) :
    ¬ (FinitePlace.mk P).1.LiesOver v.1 := by
  intro hlo
  obtain ⟨z, hzmem, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.maximalIdeal.ne_bot
  have hzK0 : ((z : 𝓞 K) : K) ≠ 0 := fun hh => hz0 (by exact_mod_cast hh)
  have hb0 : 0 < FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) := FinitePlace.pos_iff.mpr hzK0
  have hb1 : FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) < 1 :=
    (FinitePlace.mk_lt_one_iff_mem _ z).mpr hzmem
  have hef : 0 < P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K) :=
    Nat.mul_pos (P.asIdeal.ramificationIdx_pos (𝓞 K)) (P.asIdeal.inertiaDeg_pos (𝓞 K))
  have key : FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) ^
      (P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K))
      = FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) := by
    have hloapp : ((FinitePlace.mk P).1) (algebraMap K F ((z : 𝓞 K) : K))
        = v.1 ((z : 𝓞 K) : K) := AbsoluteValue.apply_algebraMap_of_liesOver (v := v.1) _ _
    rw [← FinitePlace.mk_algebraMap v.maximalIdeal P ((z : 𝓞 K) : K),
      FinitePlace.mk_maximalIdeal]
    exact hloapp
  have hlt : FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) ^
      (P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K))
      < FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) ^ 1 :=
    pow_lt_pow_right_of_lt_one₀ hb0 hb1 (by omega)
  rw [key, pow_one] at hlt
  exact lt_irrefl _ hlt

/-- The positive counterpart: at an unramified prime of inertia degree one the place of `𝔓` does
lie over `v`, and there the absolute value of Layer 0.1 is a finite place of `F` on the nose. -/
example (v : FinitePlace K) (P : HeightOneSpectrum (𝓞 F))
    [P.asIdeal.LiesOver v.maximalIdeal.asIdeal]
    (h : P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K) = 1) :
    (FinitePlace.mk P).1.LiesOver v.1 := by
  refine ⟨AbsoluteValue.ext fun u => ?_⟩
  rw [show ((FinitePlace.mk P).1.under K) u = FinitePlace.mk P (algebraMap K F u) from rfl,
    FinitePlace.mk_algebraMap v.maximalIdeal P u, h, pow_one, FinitePlace.mk_maximalIdeal]
  rfl

/-- **An absolute value over an infinite place is archimedean**, on the nose: it sends `2` to `2`.
This is the content of `isNonarchimedean_iff_isFinitePlace` at a concrete point. -/
example (v : InfinitePlace K) (w : AbsoluteValue F ℝ) [w.LiesOver v.1] : w ((1 : F) + 1) = 2 := by
  obtain ⟨φ, hφ⟩ := isInfinitePlace_of_liesOver v w
  rw [← hφ, place_apply, show ((1 : F) + 1) = ((2 : ℕ) : F) by push_cast; ring, map_natCast]
  norm_num

end Examples

end
end Upstream3

-- Upstream file DiophantineApproximation/LogComparison.lean
section Upstream4
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/



/-!
# A logarithm against a linear function

Both Roth's theorem and the penultimate-minimum theorem end with a degree parameter `D` sent to
infinity, and in both the inequality that has to fail for large `D` is of the shape

```text
B * log (D + 2) + E < c * D,      B ≥ 0,  c > 0.
```

This one-line fact is what replaces the book's `D → ∞`: no limit is taken anywhere, and the
proof produces one explicit `D` above any prescribed threshold.

## Main results

* `Real.exists_le_and_mul_log_add_lt`: **a logarithm is eventually beaten by any positive
  multiple of the identity**, at an explicit point above a prescribed threshold.

## Implementation notes

⚠ **The statement is an existence above a threshold, not a limit.** Every caller needs `D` large
enough for several unrelated reasons at once — feasibility of Siegel's lemma, a ratio of
multidegrees, a lower bound on a height — and `D₁` collects them; the conclusion is what closes
the argument.

This is part of Layers 3.2 and 5.6 of the `DiophantineApproximation` roadmap.
-/

section

/-- **A logarithm is eventually beaten by any positive multiple of the identity.** -/
theorem Real.exists_le_and_mul_log_add_lt {B E c D₁ : ℝ} (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ D : ℝ, D₁ ≤ D ∧ 0 < D ∧ B * Real.log (D + 2) + E < c * D := by
  set t : ℝ := 4 * B / c + 1 with htdef
  have ht0 : (0 : ℝ) < t := by positivity
  have hBt : B / t ≤ c / 4 := by
    rw [div_le_div_iff₀ ht0 (by norm_num), htdef]
    field_simp
    nlinarith
  set D : ℝ := max (max D₁ 1) ((c / 2 + B * Real.log t + E + 1) * 4 / (3 * c)) with hDdef
  have hD1 : D₁ ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
  have hD0 : (1 : ℝ) ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
  have hDbig : (c / 2 + B * Real.log t + E + 1) * 4 / (3 * c) ≤ D := le_max_right _ _
  refine ⟨D, hD1, by linarith, ?_⟩
  have hlog : Real.log (D + 2) ≤ (D + 2) / t + Real.log t - 1 := by
    have h := Real.log_le_sub_one_of_pos (x := (D + 2) / t) (by positivity)
    rw [Real.log_div (by linarith) ht0.ne'] at h
    linarith
  have hstep : B * Real.log (D + 2) ≤ (c / 4) * (D + 2) + B * Real.log t := by
    calc B * Real.log (D + 2) ≤ B * ((D + 2) / t + Real.log t - 1) := by
          exact mul_le_mul_of_nonneg_left hlog hB
      _ = (B / t) * (D + 2) + B * Real.log t - B := by field_simp
      _ ≤ (c / 4) * (D + 2) + B * Real.log t - B := by
          have : (B / t) * (D + 2) ≤ (c / 4) * (D + 2) :=
            mul_le_mul_of_nonneg_right hBt (by linarith)
          linarith
      _ ≤ (c / 4) * (D + 2) + B * Real.log t := by linarith
  have hfin : (c / 2 + B * Real.log t + E + 1) ≤ (3 * c / 4) * D := by
    rw [div_le_iff₀ (by positivity)] at hDbig
    nlinarith
  nlinarith

end

end Upstream4

-- Upstream file ArithmeticHeights/Arakelov.lean
section Upstream5
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






/-!
# The Arakelov height over a number field

Mathlib's `Height.mulHeight` measures a tuple by the **sup norm** at every place. In Arakelov
theory one instead uses the **ℓ² norm at the archimedean places** — the Fubini–Study metric on
`O(1)` — and keeps the sup norm at the finite places. The resulting height is the one in which
the constants of the Siegel-lemma literature (Bombieri–Vaaler, Schmidt) are stated.

This file defines that normalization over a number field `K` and proves its basic API — scaling
invariance and the descent to projective space, `1 ≤ H_Ar`, invariance under reindexing, and the
affine case — together with the two-sided comparison with `Height.mulHeight`, which is what lets
a bound stated in either normalization be read in the other. Not all of
`Mathlib.NumberTheory.Height.Basic` transfers here — see the implementation notes.

## Main definitions

* `NumberField.arakelovMulHeight x` for `x : ι → K`: the multiplicative Arakelov height
  `∏_{v | ∞} (∑ i, v (x i)²)^{mult v / 2} · ∏ᶠ_{v ∤ ∞} ⨆ i, v (x i)`.
* `NumberField.arakelovLogHeight x`: its logarithm.
* `NumberField.arakelovMulHeight₁ x` and `NumberField.arakelovLogHeight₁ x` for `x : K`:
  the one-variable (affine) case, the height of the tuple `![x, 1]`.
* `Projectivization.arakelovMulHeight` and `Projectivization.arakelovLogHeight`: the descent
  of the above to `Projectivization K (ι → K)`, which the scaling invariance below justifies.

## Main results

* `NumberField.arakelovMulHeight_smul_eq`: invariance under scaling by a nonzero element of
  `K`, by the product formula. This is what makes the height projective.
* `NumberField.one_le_arakelovMulHeight`: the Arakelov height is at least `1`.
* `NumberField.arakelovMulHeight_comp_equiv`: invariance under reindexing.
* `NumberField.arakelovMulHeight_one` and `NumberField.arakelovMulHeight₁_one`: the values
  `#ι ^ (totalWeight K / 2)` and `2 ^ (totalWeight K / 2)` on the all-ones tuple and at `1`,
  where the sup-norm height is `1` — the two normalizations genuinely differ.
* `NumberField.arakelovLogHeight₁_eq`: the local formula for the affine logarithmic height,
  with `log⁺ (v x)` at the finite places.
* `NumberField.mulHeight_le_arakelovMulHeight` and `NumberField.arakelovMulHeight_le_mulHeight`:
  the two comparisons with Mathlib's sup-norm height, the second with the constant
  `#ι ^ (totalWeight K / 2)`. These are what transport a constant stated for one normalization
  into the other, and the second is sharp: it is an equality at the all-ones tuple.
* `NumberField.arakelovMulHeight₁_le_mulHeight₁`: the affine case of the same, with constant
  `2 ^ (totalWeight K / 2)` — there is no equality `arakelovMulHeight₁ = mulHeight₁`.
* `Projectivization.mulHeight_le_arakelovMulHeight` and
  `Projectivization.arakelovMulHeight_le_mulHeight`: the same two comparisons on projective space,
  where the heights of Layer 3 live. The first is what makes the Northcott property of Layer 1.1
  carry over to the Arakelov normalization, since it bounds the sup-norm height by the Arakelov
  one with no constant at all.

## Implementation notes

As for `Height.mulHeight`, the zero tuple gets the junk value `1`: the displayed product is `0`
there, which would break `1 ≤ arakelovMulHeight` and the comparison with `Height.mulHeight`.
`NumberField.arakelovMulHeight_eq` recovers the displayed formula for a nonzero tuple, and every
statement below holds unconditionally with this convention.

The index type carries `Fintype` rather than `Finite` because the archimedean local factor is a
`Finset.sum` over `ι`; the value does not depend on the instance.

Only the archimedean factor differs from `NumberField.mulHeight_eq`. Accordingly the proof of
scaling invariance does not redo the product-formula bookkeeping at the finite places: the
transformation law of the finite part is *extracted* from Mathlib's
`Height.mulHeight_smul_eq_mulHeight`, which is the only place where the two normalizations
interact here.

Not every lemma of `Mathlib.NumberTheory.Height.Basic` has an Arakelov analogue, and the two that
fail are not edge cases. `Height.mulHeight_pow` is **false** here — the ℓ² norm is not
multiplicative under coordinatewise powers — and with it `mulHeight₁_pow` and `mulHeight₁_zpow`.
`Height.mulHeight_comp_le` is **false** for a non-injective reindexing, since repeating a
coordinate raises the ℓ² norm at the archimedean places while no sup norm can see the repetition;
it is the injective case that its consumers use. Both are refuted among the examples at the end of
this file.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press
(2006), Definition 2.8.1 and 2.8.2–2.8.3, where `H_u` is the local factor above and `h_Ar` the
resulting height on projective space. Their `h_Ar` is the *absolute* height — its local
exponent is `[F_w : ℚ_p] / [F : ℚ]` — whereas `arakelovMulHeight` here is *relative* to `K`,
matching Mathlib's `Height.mulHeight`; the two differ by the exponent `[K : ℚ]`.

This is Layers 0.1 and 0.2 of the `ArithmeticHeights` roadmap: the normalization and its
comparison with `Height.mulHeight`.
-/

section

namespace NumberField

open Finset Function Height Real

variable {K : Type*} [Field K] [NumberField K] {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- The **Arakelov height** of a tuple of elements of a number field: the ℓ² norm at the
archimedean places, weighted by `InfinitePlace.mult`, and the sup norm at the finite places.
For the zero tuple we take the junk value `1`, as `Height.mulHeight` does.

This is the normalization in which the constants of the Siegel-lemma literature are stated;
`Height.mulHeight` uses the sup norm at every place. Both live in the library and every bound
says which one it is in. -/
noncomputable def arakelovMulHeight (x : ι → K) : ℝ :=
  have : Decidable (x = 0) := Classical.propDecidable _
  if x = 0 then 1 else
    (∏ v : InfinitePlace K, (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ)) *
      ∏ᶠ v : FinitePlace K, ⨆ i, v (x i)

lemma arakelovMulHeight_eq {x : ι → K} (hx : x ≠ 0) :
    arakelovMulHeight x =
      (∏ v : InfinitePlace K, (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ)) *
        ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) := by
  simp [arakelovMulHeight, hx]

@[simp]
lemma arakelovMulHeight_zero : arakelovMulHeight (0 : ι → K) = 1 := by
  simp [arakelovMulHeight]

/-- The logarithmic Arakelov height. As everywhere in this development, the logarithmic height
is *defined* as the logarithm of the multiplicative one and never independently. -/
noncomputable def arakelovLogHeight (x : ι → K) : ℝ := log (arakelovMulHeight x)

lemma arakelovLogHeight_eq_log_arakelovMulHeight (x : ι → K) :
    arakelovLogHeight x = log (arakelovMulHeight x) :=
  rfl

@[simp]
lemma arakelovLogHeight_zero : arakelovLogHeight (0 : ι → K) = 0 := by
  simp [arakelovLogHeight_eq_log_arakelovMulHeight]

/-- The rewriting the archimedean local factor always needs: its exponent `mult v / 2` is real
while the sup-norm factor carries the natural power `mult v`, and `(a ^ 2) ^ (n / 2) = a ^ n`
moves between them. -/
private lemma sq_rpow_div_two {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : (a ^ 2) ^ ((n : ℝ) / 2) = a ^ n := by
  rw [← Real.rpow_natCast a n, ← Real.rpow_natCast a 2, ← Real.rpow_mul ha]
  congr 1
  push_cast
  ring

/-!
### Scaling invariance

The archimedean local factor scales by `v c ^ mult v` and the finite one by `v c`, so the
product formula makes the height invariant. The finite half of that computation is already in
Mathlib, inside `Height.mulHeight_smul_eq_mulHeight`; we read it off rather than redo it.
-/

section Smul

variable {κ : Type*}

omit [NumberField K] in
private lemma iSup_smul_eq {F : Type*} [FunLike F K ℝ] [MonoidWithZeroHomClass F K ℝ]
    [NonnegHomClass F K ℝ] (v : F) (c : K) (x : κ → K) :
    ⨆ i, v ((c • x) i) = v c * ⨆ i, v (x i) := by
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, Real.mul_iSup_of_nonneg (apply_nonneg v c)]

/-- The transformation law of the *finite* part of the height under scaling, extracted from
Mathlib's `Height.mulHeight_smul_eq_mulHeight`. This is the product formula for `c`, applied to
the finite places only. -/
private lemma prod_infinitePlace_mul_finprod_iSup_smul [Finite κ] {x : κ → K} (hx : x ≠ 0)
    {c : K} (hc : c ≠ 0) :
    (∏ v : InfinitePlace K, v c ^ v.mult) * ∏ᶠ v : FinitePlace K, ⨆ i, v ((c • x) i) =
      ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) := by
  have hcx : c • x ≠ 0 := by simp [hc, hx]
  have hA : (0 : ℝ) < ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := ne_iff.mp hx
    exact prod_pos fun v _ ↦ pow_pos
      ((v.pos_iff.mpr hi).trans_le (Finite.le_ciSup_of_le i le_rfl)) _
  have h := Height.mulHeight_smul_eq_mulHeight x hc
  rw [NumberField.mulHeight_eq hcx, NumberField.mulHeight_eq hx] at h
  simp only [iSup_smul_eq, mul_pow, prod_mul_distrib] at h ⊢
  exact mul_left_cancel₀ hA.ne' (by linear_combination h)

/-- The Arakelov height is invariant under scaling, by the product formula, so it descends to
projective space exactly as `Height.mulHeight` does. -/
lemma arakelovMulHeight_smul_eq (x : ι → K) {c : K} (hc : c ≠ 0) :
    arakelovMulHeight (c • x) = arakelovMulHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [smul_zero]
  have hcx : c • x ≠ 0 := by simp [hc, hx]
  have harch (v : InfinitePlace K) :
      (∑ i, v ((c • x) i) ^ 2) ^ (v.mult / 2 : ℝ)
        = v c ^ v.mult * (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ) := by
    have hsum : ∑ i, v ((c • x) i) ^ 2 = v c ^ 2 * ∑ i, v (x i) ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ by simp [mul_pow]
    rw [hsum, Real.mul_rpow (by positivity) (by positivity),
      sq_rpow_div_two (apply_nonneg v c) v.mult]
  rw [arakelovMulHeight_eq hcx, arakelovMulHeight_eq hx]
  simp only [harch, prod_mul_distrib]
  rw [mul_right_comm, prod_infinitePlace_mul_finprod_iSup_smul hx hc, mul_comm]

lemma arakelovLogHeight_smul_eq (x : ι → K) {c : K} (hc : c ≠ 0) :
    arakelovLogHeight (c • x) = arakelovLogHeight x := by
  simp only [arakelovLogHeight_eq_log_arakelovMulHeight,
    arakelovMulHeight_smul_eq x hc]

lemma arakelovMulHeight_neg (x : ι → K) : arakelovMulHeight (-x) = arakelovMulHeight x := by
  rw [← neg_one_smul K x, arakelovMulHeight_smul_eq x (neg_ne_zero.mpr one_ne_zero)]

lemma arakelovLogHeight_neg (x : ι → K) : arakelovLogHeight (-x) = arakelovLogHeight x := by
  simp only [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovMulHeight_neg]

end Smul

/-!
### Positivity and reindexing
-/

/-- The Arakelov height of a tuple is always at least `1`. -/
lemma one_le_arakelovMulHeight (x : ι → K) : 1 ≤ arakelovMulHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := ne_iff.mp hx
  have hx' : (x i)⁻¹ • x ≠ 0 := by simp [hi, hx]
  have hi' : ((x i)⁻¹ • x) i = 1 := by simp [hi]
  rw [← arakelovMulHeight_smul_eq x (inv_ne_zero hi), arakelovMulHeight_eq hx']
  refine one_le_mul_of_one_le_of_one_le (Finset.one_le_prod₀ fun v _ ↦ ?_)
    (one_le_finprod fun v ↦ Finite.le_ciSup_of_le i (by simp [hi']))
  have h1 : (1 : ℝ) ≤ ∑ j, v (((x i)⁻¹ • x) j) ^ 2 :=
    le_trans (le_of_eq (by simp [hi']))
      (single_le_sum (f := fun j ↦ v (((x i)⁻¹ • x) j) ^ 2) (fun j _ ↦ by positivity) (mem_univ i))
  exact Real.one_le_rpow h1 (by positivity)

lemma arakelovMulHeight_pos (x : ι → K) : 0 < arakelovMulHeight x :=
  zero_lt_one.trans_le <| one_le_arakelovMulHeight x

lemma arakelovMulHeight_ne_zero (x : ι → K) : arakelovMulHeight x ≠ 0 :=
  (arakelovMulHeight_pos x).ne'

lemma arakelovLogHeight_nonneg (x : ι → K) : 0 ≤ arakelovLogHeight x :=
  log_nonneg <| one_le_arakelovMulHeight x

/-- The Arakelov height does not change under re-indexing. -/
lemma arakelovMulHeight_comp_equiv (e : ι ≃ ι') (x : ι' → K) :
    arakelovMulHeight (x ∘ e) = arakelovMulHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : x ∘ e ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := ne_iff.mp hx
    exact ne_iff.mpr ⟨e.symm i, by simpa using hi⟩
  have hsum (v : InfinitePlace K) : ∑ i, v (x (e i)) ^ 2 = ∑ i, v (x i) ^ 2 :=
    e.sum_comp fun i ↦ v (x i) ^ 2
  have hsup (v : FinitePlace K) : ⨆ i, v (x (e i)) = ⨆ i, v (x i) :=
    e.iSup_congr (congrFun rfl)
  rw [arakelovMulHeight_eq hx, arakelovMulHeight_eq hx']
  simp only [comp_apply, hsum, hsup]

lemma arakelovLogHeight_comp_equiv (e : ι ≃ ι') (x : ι' → K) :
    arakelovLogHeight (x ∘ e) = arakelovLogHeight x := by
  simp only [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovMulHeight_comp_equiv]

/-- Swapping the two coordinates leaves the Arakelov height of a pair unchanged. -/
lemma arakelovMulHeight_swap (x y : K) :
    arakelovMulHeight ![x, y] = arakelovMulHeight ![y, x] := by
  rw [show ![x, y] = ![y, x] ∘ Equiv.swap (0 : Fin 2) 1 from List.ofFn_inj.mp rfl]
  exact arakelovMulHeight_comp_equiv (Equiv.swap 0 1) ![y, x]

lemma arakelovLogHeight_swap (x y : K) :
    arakelovLogHeight ![x, y] = arakelovLogHeight ![y, x] := by
  simp only [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovMulHeight_swap]

/-!
### Special values

`Height.mulHeight (1 : ι → K) = 1` by the product formula, but the Arakelov height of the same
tuple is `#ι ^ (totalWeight K / 2)`: these are the values that exhibit the difference between
the two normalizations without touching the junk value.
-/

/-- The Arakelov height of the all-ones tuple. Its sup-norm counterpart `Height.mulHeight_one`
has value `1`. -/
lemma arakelovMulHeight_one [Nonempty ι] :
    arakelovMulHeight (1 : ι → K) = (Fintype.card ι : ℝ) ^ ((totalWeight K : ℝ) / 2) := by
  have hne : (1 : ι → K) ≠ 0 := ne_iff.mpr ⟨Classical.arbitrary ι, by simp⟩
  have hfin : ∏ᶠ v : FinitePlace K, ⨆ i, v ((1 : ι → K) i) = 1 :=
    finprod_eq_one_of_forall_eq_one fun v ↦ by simp
  have harch (v : InfinitePlace K) :
      (∑ i, v ((1 : ι → K) i) ^ 2) ^ (v.mult / 2 : ℝ)
        = ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) ^ v.mult := by
    have h2 : ∑ i, v ((1 : ι → K) i) ^ 2 = (Fintype.card ι : ℝ) := by simp
    rw [h2, ← Real.rpow_natCast ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) v.mult,
      ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [arakelovMulHeight_eq hne, hfin, mul_one, Finset.prod_congr rfl fun v _ ↦ harch v,
    Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
    ← Real.rpow_natCast ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) (Module.finrank ℚ K),
    ← Real.rpow_mul (by positivity), totalWeight_eq_finrank]
  congr 1
  ring

/-- On a subsingleton index type every tuple has Arakelov height `1`, by the product formula.
This is the degenerate case in which the Arakelov and sup-norm normalizations agree. -/
@[simp]
lemma arakelovMulHeight_eq_one_of_subsingleton [Subsingleton ι] (x : ι → K) :
    arakelovMulHeight x = 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := ne_iff.mp hx
  have : Nonempty ι := ⟨i⟩
  have hcard : Fintype.card ι = 1 :=
    le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr ‹_›) Fintype.card_pos
  have h1 : (x i)⁻¹ • x = 1 := funext fun j ↦ by
    rw [Subsingleton.elim j i]
    simp [inv_mul_cancel₀ hi]
  rw [← arakelovMulHeight_smul_eq x (inv_ne_zero hi), h1, arakelovMulHeight_one, hcard,
    Nat.cast_one, Real.one_rpow]

@[simp]
lemma arakelovLogHeight_eq_zero_of_subsingleton [Subsingleton ι] (x : ι → K) :
    arakelovLogHeight x = 0 := by
  simp [arakelovLogHeight_eq_log_arakelovMulHeight]

/-!
### The comparison with the sup-norm height

`‖·‖_∞ ≤ ‖·‖_2 ≤ √(#ι) · ‖·‖_∞` at each archimedean place, raised to the weight `mult v` and
multiplied over the places; the finite parts of the two heights are the same number and factor
out. This is Layer 0.2 of the roadmap: the pair of lemmas that transports a constant stated for
the Arakelov height into Mathlib's normalization and back, and so the reason a bound in either
normalization is a bound in the other.

The constant of the upper comparison cannot be improved: at the all-ones tuple it is an equality,
by `arakelovMulHeight_one` against `Height.mulHeight_one`.
-/

section Comparison

omit [NumberField K] in
/-- The sup norm is at most the ℓ² norm, at one place. -/
private lemma iSup_pow_two_le_sum_pow_two [Nonempty ι] (v : InfinitePlace K) (x : ι → K) :
    (⨆ i, v (x i)) ^ 2 ≤ ∑ i, v (x i) ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, v (x i) = ⨆ j, v (x j) := exists_eq_ciSup_of_finite
  rw [← hi]
  exact single_le_sum (f := fun j ↦ v (x j) ^ 2) (fun j _ ↦ by positivity) (mem_univ i)

omit [NumberField K] in
/-- The ℓ² norm is at most `√(#ι)` times the sup norm, at one place. -/
private lemma sum_pow_two_le_card_mul (v : InfinitePlace K) (x : ι → K) :
    ∑ i, v (x i) ^ 2 ≤ (Fintype.card ι : ℝ) * (⨆ i, v (x i)) ^ 2 := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  rw [← card_univ, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun i _ ↦ ?_
  gcongr
  exact Finite.le_ciSup_of_le i le_rfl

omit [NumberField K] in
private lemma iSup_pow_mult_le_sum_rpow [Nonempty ι] (v : InfinitePlace K) (x : ι → K) :
    (⨆ i, v (x i)) ^ v.mult ≤ (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ) := by
  have h0 : (0 : ℝ) ≤ ⨆ i, v (x i) := Real.iSup_nonneg fun i ↦ apply_nonneg v (x i)
  rw [← sq_rpow_div_two h0 v.mult]
  exact Real.rpow_le_rpow (by positivity) (iSup_pow_two_le_sum_pow_two v x) (by positivity)

omit [NumberField K] in
private lemma sum_rpow_le_card_rpow_mul (v : InfinitePlace K) (x : ι → K) :
    (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ) ≤
      ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) ^ v.mult * (⨆ i, v (x i)) ^ v.mult := by
  have h0 : (0 : ℝ) ≤ ⨆ i, v (x i) := Real.iSup_nonneg fun i ↦ apply_nonneg v (x i)
  have hc : ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) ^ v.mult
      = (Fintype.card ι : ℝ) ^ (v.mult / 2 : ℝ) := by
    rw [← Real.rpow_natCast ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) v.mult,
      ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  calc (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ)
      ≤ ((Fintype.card ι : ℝ) * (⨆ i, v (x i)) ^ 2) ^ (v.mult / 2 : ℝ) :=
        Real.rpow_le_rpow (sum_nonneg fun i _ ↦ by positivity) (sum_pow_two_le_card_mul v x)
          (by positivity)
    _ = (Fintype.card ι : ℝ) ^ (v.mult / 2 : ℝ) * ((⨆ i, v (x i)) ^ 2) ^ (v.mult / 2 : ℝ) :=
        Real.mul_rpow (by positivity) (by positivity)
    _ = ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) ^ v.mult * (⨆ i, v (x i)) ^ v.mult := by
        rw [hc, sq_rpow_div_two h0 v.mult]

private lemma prod_iSup_pow_mult_le [Nonempty ι] (x : ι → K) :
    ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult ≤
      ∏ v : InfinitePlace K, (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ) :=
  Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg v (x i)) _)
    fun v _ ↦ iSup_pow_mult_le_sum_rpow v x

/-- The archimedean half of the upper comparison. The exponent is collected with
`InfinitePlace.sum_mult_eq` and `totalWeight_eq_finrank`, exactly as in
`arakelovMulHeight_one`, which is the case of equality. -/
private lemma prod_sum_rpow_le (x : ι → K) :
    ∏ v : InfinitePlace K, (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ) ≤
      (Fintype.card ι : ℝ) ^ ((totalWeight K : ℝ) / 2) *
        ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult := by
  calc ∏ v : InfinitePlace K, (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ)
      ≤ ∏ v : InfinitePlace K,
          ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) ^ v.mult * (⨆ i, v (x i)) ^ v.mult :=
        Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ sum_rpow_le_card_rpow_mul v x
    _ = (∏ v : InfinitePlace K, ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) ^ v.mult) *
          ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult := prod_mul_distrib
    _ = (Fintype.card ι : ℝ) ^ ((totalWeight K : ℝ) / 2) *
          ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult := by
        congr 1
        rw [prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
          ← Real.rpow_natCast ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) (Module.finrank ℚ K),
          ← Real.rpow_mul (by positivity), totalWeight_eq_finrank]
        congr 1
        ring

omit [Fintype ι] in
private lemma finprod_finitePlace_nonneg (x : ι → K) :
    (0 : ℝ) ≤ ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) :=
  finprod_nonneg fun v ↦ Real.iSup_nonneg fun i ↦ apply_nonneg v (x i)

/-- **The sup-norm height is at most the Arakelov height.** The finite parts agree and the
archimedean ones compare place by place, since `‖·‖_∞ ≤ ‖·‖_2`. -/
lemma mulHeight_le_arakelovMulHeight (x : ι → K) : Height.mulHeight x ≤ arakelovMulHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have : Nonempty ι := (ne_iff.mp hx).nonempty
  rw [NumberField.mulHeight_eq hx, arakelovMulHeight_eq hx]
  exact mul_le_mul_of_nonneg_right (prod_iSup_pow_mult_le x) (finprod_finitePlace_nonneg x)

/-- **The Arakelov height is at most `#ι ^ (totalWeight K / 2)` times the sup-norm height** —
the lemma that carries the constants of the Siegel-lemma literature into Mathlib's
normalization, from `‖·‖_2 ≤ √(#ι) · ‖·‖_∞` at each archimedean place.

`ι` must be nonempty: on the empty index type both heights take the junk value `1` while the
right-hand side is `0`. The constant is sharp — `arakelovMulHeight_one` is the case of
equality. -/
lemma arakelovMulHeight_le_mulHeight [Nonempty ι] (x : ι → K) :
    arakelovMulHeight x ≤
      (Fintype.card ι : ℝ) ^ ((totalWeight K : ℝ) / 2) * Height.mulHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [arakelovMulHeight_zero, Height.mulHeight_zero, mul_one]
    exact Real.one_le_rpow (by exact_mod_cast Fintype.card_pos) (by positivity)
  rw [NumberField.mulHeight_eq hx, arakelovMulHeight_eq hx, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (prod_sum_rpow_le x) (finprod_finitePlace_nonneg x)

/-- On a subsingleton index type the two normalizations agree: both are `1`, by the product
formula. This is the only index type on which they agree unconditionally. -/
lemma arakelovMulHeight_eq_mulHeight_of_subsingleton [Subsingleton ι] (x : ι → K) :
    arakelovMulHeight x = Height.mulHeight x := by
  rw [arakelovMulHeight_eq_one_of_subsingleton, Height.mulHeight_eq_one_of_subsingleton]

lemma logHeight_le_arakelovLogHeight (x : ι → K) :
    Height.logHeight x ≤ arakelovLogHeight x := by
  rw [Height.logHeight_eq_log_mulHeight, arakelovLogHeight_eq_log_arakelovMulHeight]
  exact Real.log_le_log (Height.mulHeight_pos x) (mulHeight_le_arakelovMulHeight x)

lemma arakelovLogHeight_le_logHeight [Nonempty ι] (x : ι → K) :
    arakelovLogHeight x ≤
      (totalWeight K : ℝ) / 2 * log (Fintype.card ι) + Height.logHeight x := by
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [arakelovLogHeight_eq_log_arakelovMulHeight, Height.logHeight_eq_log_mulHeight,
    ← Real.log_rpow hcard, ← Real.log_mul (by positivity) (Height.mulHeight_pos x).ne']
  exact Real.log_le_log (arakelovMulHeight_pos x) (arakelovMulHeight_le_mulHeight x)

lemma arakelovLogHeight_eq_logHeight_of_subsingleton [Subsingleton ι] (x : ι → K) :
    arakelovLogHeight x = Height.logHeight x := by
  rw [arakelovLogHeight_eq_log_arakelovMulHeight, Height.logHeight_eq_log_mulHeight,
    arakelovMulHeight_eq_mulHeight_of_subsingleton]

end Comparison

/-!
### The one-variable case

`arakelovMulHeight₁ x` is the Arakelov height of the point `(x : 1)` of the projective line.
Unlike the sup-norm normalization, its archimedean local factor is `((v x) ^ 2 + 1) ^ (mult v / 2)`
rather than `max (v x) 1 ^ mult v`, so it does **not** agree with `Height.mulHeight₁`.
-/

/-- The multiplicative Arakelov height of an element of a number field, i.e. of the point
`(x : 1)` of the projective line. -/
noncomputable def arakelovMulHeight₁ (x : K) : ℝ := arakelovMulHeight ![x, 1]

/-- The logarithmic Arakelov height of an element of a number field. -/
noncomputable def arakelovLogHeight₁ (x : K) : ℝ := log (arakelovMulHeight₁ x)

lemma arakelovMulHeight₁_eq_arakelovMulHeight (x : K) :
    arakelovMulHeight₁ x = arakelovMulHeight ![x, 1] :=
  rfl

lemma arakelovLogHeight₁_eq_log_arakelovMulHeight₁ (x : K) :
    arakelovLogHeight₁ x = log (arakelovMulHeight₁ x) :=
  rfl

lemma arakelovLogHeight₁_eq_arakelovLogHeight (x : K) :
    arakelovLogHeight₁ x = arakelovLogHeight ![x, 1] :=
  rfl

omit [NumberField K] in
private lemma iSup_cons_one {F : Type*} [FunLike F K ℝ] [MonoidWithZeroHomClass F K ℝ]
    (v : F) (x : K) : ⨆ i, v (![x, 1] i) = max (v x) 1 := by
  have h (i : Fin 2) : v (![x, 1] i) = ![v x, 1] i := by fin_cases i <;> simp
  simp only [h]
  exact le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp)
    (max_le (Finite.le_ciSup_of_le 0 (by simp)) (Finite.le_ciSup_of_le 1 (by simp)))

/-- The familiar formula for the Arakelov height of a single element. -/
lemma arakelovMulHeight₁_eq (x : K) :
    arakelovMulHeight₁ x =
      (∏ v : InfinitePlace K, (v x ^ 2 + 1) ^ (v.mult / 2 : ℝ)) *
        ∏ᶠ v : FinitePlace K, max (v x) 1 := by
  have hx : ![x, 1] ≠ 0 := by simp
  rw [arakelovMulHeight₁_eq_arakelovMulHeight, arakelovMulHeight_eq hx]
  simp only [iSup_cons_one, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_one, one_pow]

@[simp]
lemma arakelovMulHeight₁_zero : arakelovMulHeight₁ (0 : K) = 1 := by
  simp [arakelovMulHeight₁_eq]

@[simp]
lemma arakelovLogHeight₁_zero : arakelovLogHeight₁ (0 : K) = 0 := by
  simp [arakelovLogHeight₁_eq_log_arakelovMulHeight₁]

lemma one_le_arakelovMulHeight₁ (x : K) : 1 ≤ arakelovMulHeight₁ x :=
  one_le_arakelovMulHeight _

lemma arakelovMulHeight₁_pos (x : K) : 0 < arakelovMulHeight₁ x :=
  arakelovMulHeight_pos _

lemma arakelovMulHeight₁_ne_zero (x : K) : arakelovMulHeight₁ x ≠ 0 :=
  arakelovMulHeight_ne_zero _

lemma arakelovLogHeight₁_nonneg (x : K) : 0 ≤ arakelovLogHeight₁ x :=
  arakelovLogHeight_nonneg _

/-- The local formula for the affine logarithmic Arakelov height: the finite places contribute
`log⁺ (v x)`, the positive part of the logarithm. -/
lemma arakelovLogHeight₁_eq (x : K) :
    arakelovLogHeight₁ x =
      (∑ v : InfinitePlace K, (v.mult / 2 : ℝ) * log (v x ^ 2 + 1)) +
        ∑ᶠ v : FinitePlace K, log⁺ (v x) := by
  have harch (v : InfinitePlace K) : (0 : ℝ) < (v x ^ 2 + 1) ^ (v.mult / 2 : ℝ) := by positivity
  have hfin (v : FinitePlace K) : (0 : ℝ) < max (v x) 1 := lt_max_of_lt_right zero_lt_one
  have harchprod : (0 : ℝ) < ∏ v : InfinitePlace K, (v x ^ 2 + 1) ^ (v.mult / 2 : ℝ) :=
    Finset.prod_pos fun v _ ↦ harch v
  have hfinprod : (0 : ℝ) < ∏ᶠ v : FinitePlace K, max (v x) 1 :=
    zero_lt_one.trans_le <| one_le_finprod fun v ↦ le_max_right _ _
  have hlog (v : InfinitePlace K) :
      log ((v x ^ 2 + 1) ^ (v.mult / 2 : ℝ)) = (v.mult / 2 : ℝ) * log (v x ^ 2 + 1) :=
    log_rpow (by positivity) _
  have hposlog : log (∏ᶠ v : FinitePlace K, max (v x) 1) = ∑ᶠ v : FinitePlace K, log⁺ (v x) := by
    rw [Real.log_finprod hfin]
    exact finsum_congr fun v ↦ by simp [max_comm, posLog_eq_log_max_one]
  rw [arakelovLogHeight₁_eq_log_arakelovMulHeight₁, arakelovMulHeight₁_eq,
    log_mul harchprod.ne' hfinprod.ne', Real.log_prod fun v _ ↦ (harch v).ne', hposlog]
  simp_rw [hlog]

/-- The value of the affine Arakelov height at `1`: `2 ^ (totalWeight K / 2)`, not `1`. This is
the positive form of the warning that `arakelovMulHeight₁` is *not* `Height.mulHeight₁`; the two
one-variable heights are related only by the comparison lemmas of Layer 0.2. -/
lemma arakelovMulHeight₁_one :
    arakelovMulHeight₁ (1 : K) = 2 ^ ((totalWeight K : ℝ) / 2) := by
  rw [arakelovMulHeight₁_eq_arakelovMulHeight,
    show ![(1 : K), 1] = 1 from by ext i; fin_cases i <;> rfl, arakelovMulHeight_one]
  simp

lemma arakelovMulHeight₁_neg (x : K) : arakelovMulHeight₁ (-x) = arakelovMulHeight₁ x := by
  have h1 (v : InfinitePlace K) : v (-x) = v x := AbsoluteValue.map_neg v.1 x
  have h2 (v : FinitePlace K) : v (-x) = v x := AbsoluteValue.map_neg v.1 x
  simp only [arakelovMulHeight₁_eq, h1, h2]

lemma arakelovLogHeight₁_neg (x : K) : arakelovLogHeight₁ (-x) = arakelovLogHeight₁ x := by
  simp only [arakelovLogHeight₁_eq_log_arakelovMulHeight₁, arakelovMulHeight₁_neg]

/-- The affine Arakelov height is invariant under inversion: `H_Ar(x⁻¹ : 1) = H_Ar(x : 1)`,
since both are the height of the projective point `(x : 1) = (1 : x⁻¹)`. -/
lemma arakelovMulHeight₁_inv (x : K) : arakelovMulHeight₁ x⁻¹ = arakelovMulHeight₁ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [inv_zero]
  have h : ![x⁻¹, 1] = x⁻¹ • ![1, x] := by
    ext i
    fin_cases i <;> simp [inv_mul_cancel₀ hx]
  rw [arakelovMulHeight₁_eq_arakelovMulHeight, arakelovMulHeight₁_eq_arakelovMulHeight, h,
    arakelovMulHeight_smul_eq _ (inv_ne_zero hx), arakelovMulHeight_swap]

lemma arakelovLogHeight₁_inv (x : K) : arakelovLogHeight₁ x⁻¹ = arakelovLogHeight₁ x := by
  simp only [arakelovLogHeight₁_eq_log_arakelovMulHeight₁, arakelovMulHeight₁_inv]

/-!
The comparison of Layer 0.2, applied to `![x, 1]`. This is the only relation between the two
one-variable heights: `arakelovMulHeight₁ = mulHeight₁` is false, already at `x = 1`.
-/

lemma mulHeight₁_le_arakelovMulHeight₁ (x : K) : Height.mulHeight₁ x ≤ arakelovMulHeight₁ x := by
  rw [Height.mulHeight₁_eq_mulHeight, arakelovMulHeight₁_eq_arakelovMulHeight]
  exact mulHeight_le_arakelovMulHeight _

lemma arakelovMulHeight₁_le_mulHeight₁ (x : K) :
    arakelovMulHeight₁ x ≤ 2 ^ ((totalWeight K : ℝ) / 2) * Height.mulHeight₁ x := by
  rw [Height.mulHeight₁_eq_mulHeight, arakelovMulHeight₁_eq_arakelovMulHeight]
  simpa using arakelovMulHeight_le_mulHeight ![x, 1]

lemma logHeight₁_le_arakelovLogHeight₁ (x : K) :
    Height.logHeight₁ x ≤ arakelovLogHeight₁ x := by
  rw [Height.logHeight₁_eq_logHeight, arakelovLogHeight₁_eq_arakelovLogHeight]
  exact logHeight_le_arakelovLogHeight _

lemma arakelovLogHeight₁_le_logHeight₁ (x : K) :
    arakelovLogHeight₁ x ≤ (totalWeight K : ℝ) / 2 * log 2 + Height.logHeight₁ x := by
  rw [Height.logHeight₁_eq_logHeight, arakelovLogHeight₁_eq_arakelovLogHeight]
  simpa using arakelovLogHeight_le_logHeight ![x, 1]

end NumberField

/-!
### The descent to projective space

Scaling invariance makes the Arakelov height a well-defined function on
`Projectivization K (ι → K)`, exactly as for `Projectivization.mulHeight`.
-/

namespace Projectivization

open NumberField Real

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

private lemma arakelovMulHeight_aux (a b : { v : ι → K // v ≠ 0 }) (t : K)
    (h : a.val = t • b.val) :
    NumberField.arakelovMulHeight a.val = NumberField.arakelovMulHeight b.val :=
  have ht : t ≠ 0 := by
    contrapose! h
    simpa [h] using a.prop
  h ▸ arakelovMulHeight_smul_eq _ ht

private lemma arakelovLogHeight_aux (a b : { v : ι → K // v ≠ 0 }) (t : K)
    (h : a.val = t • b.val) :
    NumberField.arakelovLogHeight a.val = NumberField.arakelovLogHeight b.val := by
  simp only [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovMulHeight_aux a b t h]

-- We do not expose the bodies of these definitions so that we can keep the "_aux" lemmas
-- above private.

/-- The multiplicative Arakelov height of a point of projective space over a number field. -/
noncomputable def arakelovMulHeight (x : Projectivization K (ι → K)) : ℝ :=
  x.lift (fun r ↦ NumberField.arakelovMulHeight r.val) arakelovMulHeight_aux

/-- The logarithmic Arakelov height of a point of projective space over a number field. -/
noncomputable def arakelovLogHeight (x : Projectivization K (ι → K)) : ℝ :=
  x.lift (fun r ↦ NumberField.arakelovLogHeight r.val) arakelovLogHeight_aux

lemma arakelovMulHeight_mk {x : ι → K} (hx : x ≠ 0) :
    arakelovMulHeight (mk K x hx) = NumberField.arakelovMulHeight x := by
  rfl

lemma arakelovLogHeight_mk {x : ι → K} (hx : x ≠ 0) :
    arakelovLogHeight (mk K x hx) = NumberField.arakelovLogHeight x := by
  rfl

lemma arakelovLogHeight_eq_log_arakelovMulHeight (x : Projectivization K (ι → K)) :
    arakelovLogHeight x = log (arakelovMulHeight x) := by
  rw [← x.mk_rep, arakelovMulHeight_mk, arakelovLogHeight_mk,
    NumberField.arakelovLogHeight_eq_log_arakelovMulHeight]

lemma one_le_arakelovMulHeight (x : Projectivization K (ι → K)) : 1 ≤ arakelovMulHeight x := by
  rw [← x.mk_rep, arakelovMulHeight_mk]
  exact NumberField.one_le_arakelovMulHeight _

lemma arakelovMulHeight_pos (x : Projectivization K (ι → K)) : 0 < arakelovMulHeight x :=
  zero_lt_one.trans_le <| one_le_arakelovMulHeight x

lemma arakelovMulHeight_ne_zero (x : Projectivization K (ι → K)) : arakelovMulHeight x ≠ 0 :=
  (arakelovMulHeight_pos x).ne'

lemma arakelovLogHeight_nonneg (x : Projectivization K (ι → K)) : 0 ≤ arakelovLogHeight x := by
  rw [arakelovLogHeight_eq_log_arakelovMulHeight]
  exact log_nonneg x.one_le_arakelovMulHeight

/-- On a subsingleton index type every point of projective space has Arakelov height `1`;
the projective form of `NumberField.arakelovMulHeight_eq_one_of_subsingleton`, and the degenerate
case in which the Arakelov and sup-norm normalizations agree. -/
@[simp]
lemma arakelovMulHeight_eq_one_of_subsingleton [Subsingleton ι]
    (x : Projectivization K (ι → K)) : arakelovMulHeight x = 1 := by
  rw [← x.mk_rep, arakelovMulHeight_mk]
  exact NumberField.arakelovMulHeight_eq_one_of_subsingleton _

@[simp]
lemma arakelovLogHeight_eq_zero_of_subsingleton [Subsingleton ι]
    (x : Projectivization K (ι → K)) : arakelovLogHeight x = 0 := by
  simp [arakelovLogHeight_eq_log_arakelovMulHeight]

/-!
#### Comparison of the two normalizations on projective space

`NumberField.mulHeight_le_arakelovMulHeight` and `NumberField.arakelovMulHeight_le_mulHeight` read
on `Projectivization K (ι → K)`. Both sides are computed on any representative, so the comparisons
descend to projective space with the same constant.
-/

/-- **The projective sup-norm height is at most the projective Arakelov height.** -/
lemma mulHeight_le_arakelovMulHeight (x : Projectivization K (ι → K)) :
    mulHeight x ≤ arakelovMulHeight x := by
  rw [← x.mk_rep, mulHeight_mk, arakelovMulHeight_mk]
  exact NumberField.mulHeight_le_arakelovMulHeight _

/-- **The projective Arakelov height is at most `#ι ^ (totalWeight K / 2)` times the projective
sup-norm height**, with the constant — sharp — of `NumberField.arakelovMulHeight_le_mulHeight`. -/
lemma arakelovMulHeight_le_mulHeight [Nonempty ι] (x : Projectivization K (ι → K)) :
    arakelovMulHeight x ≤
      (Fintype.card ι : ℝ) ^ ((Height.totalWeight K : ℝ) / 2) * mulHeight x := by
  rw [← x.mk_rep, mulHeight_mk, arakelovMulHeight_mk]
  exact NumberField.arakelovMulHeight_le_mulHeight _

lemma logHeight_le_arakelovLogHeight (x : Projectivization K (ι → K)) :
    logHeight x ≤ arakelovLogHeight x := by
  rw [← x.mk_rep, logHeight_mk, arakelovLogHeight_mk]
  exact NumberField.logHeight_le_arakelovLogHeight _

lemma arakelovLogHeight_le_logHeight [Nonempty ι] (x : Projectivization K (ι → K)) :
    arakelovLogHeight x ≤ (Height.totalWeight K : ℝ) / 2 * log (Fintype.card ι) + logHeight x := by
  rw [← x.mk_rep, logHeight_mk, arakelovLogHeight_mk]
  exact NumberField.arakelovLogHeight_le_logHeight _

end Projectivization

/-!
### `positivity` extensions

The Arakelov heights are positive (multiplicative) resp. nonnegative (logarithmic), exactly as
their sup-norm counterparts in `Mathlib.NumberTheory.Height.Basic`.
-/

namespace Mathlib.Meta.Positivity

open Lean.Meta Qq

/-- Extension for the `positivity` tactic: `NumberField.arakelovMulHeight` is always positive. -/
@[positivity NumberField.arakelovMulHeight _]
meta def evalArakelovMulHeight : PositivityExt where eval {u α} _ pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@NumberField.arakelovMulHeight $K $KF $KNF $ι $ιF $a) =>
    assertInstancesCommute
    pure (.positive q(NumberField.arakelovMulHeight_pos $a))
  | _, _, _ => throwError "not NumberField.arakelovMulHeight"

/-- Extension for the `positivity` tactic: `NumberField.arakelovLogHeight` is always
nonnegative. -/
@[positivity NumberField.arakelovLogHeight _]
meta def evalArakelovLogHeight : PositivityExt where eval {u α} _ pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@NumberField.arakelovLogHeight $K $KF $KNF $ι $ιF $a) =>
    assertInstancesCommute
    pure (.nonnegative q(NumberField.arakelovLogHeight_nonneg $a))
  | _, _, _ => throwError "not NumberField.arakelovLogHeight"

/-- Extension for the `positivity` tactic: `NumberField.arakelovMulHeight₁` is always
positive. -/
@[positivity NumberField.arakelovMulHeight₁ _]
meta def evalArakelovMulHeight₁ : PositivityExt where eval {u α} _ pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@NumberField.arakelovMulHeight₁ $K $KF $KNF $a) =>
    assertInstancesCommute
    pure (.positive q(NumberField.arakelovMulHeight₁_pos $a))
  | _, _, _ => throwError "not NumberField.arakelovMulHeight₁"

/-- Extension for the `positivity` tactic: `NumberField.arakelovLogHeight₁` is always
nonnegative. -/
@[positivity NumberField.arakelovLogHeight₁ _]
meta def evalArakelovLogHeight₁ : PositivityExt where eval {u α} _ pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@NumberField.arakelovLogHeight₁ $K $KF $KNF $a) =>
    assertInstancesCommute
    pure (.nonnegative q(NumberField.arakelovLogHeight₁_nonneg $a))
  | _, _, _ => throwError "not NumberField.arakelovLogHeight₁"

/-- Extension for the `positivity` tactic: `Projectivization.arakelovMulHeight` is always
positive. -/
@[positivity Projectivization.arakelovMulHeight _]
meta def evalProjArakelovMulHeight : PositivityExt where eval {u α} _ pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@Projectivization.arakelovMulHeight $K $KF $KNF $ι $ιF $a) =>
    assertInstancesCommute
    pure (.positive q(Projectivization.arakelovMulHeight_pos $a))
  | _, _, _ => throwError "not Projectivization.arakelovMulHeight"

/-- Extension for the `positivity` tactic: `Projectivization.arakelovLogHeight` is always
nonnegative. -/
@[positivity Projectivization.arakelovLogHeight _]
meta def evalProjArakelovLogHeight : PositivityExt where eval {u α} _ pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@Projectivization.arakelovLogHeight $K $KF $KNF $ι $ιF $a) =>
    assertInstancesCommute
    pure (.nonnegative q(Projectivization.arakelovLogHeight_nonneg $a))
  | _, _, _ => throwError "not Projectivization.arakelovLogHeight"

end Mathlib.Meta.Positivity

/-!
### Worked examples

Cheap checks that the definition means what it should. Over `ℚ` the two normalizations of the
height of the point `(1 : 1)` genuinely differ, so the `√N` factors in the Siegel-lemma
literature are not cosmetic and a proof that silently interchanges the two heights is wrong.

The third shows that the constant of `arakelovMulHeight_le_mulHeight` is attained, so it cannot be
improved. The last two are rejection tests: they refute the two lemmas of
`Mathlib.NumberTheory.Height.Basic` that a reader would expect to carry over to this normalization
and that do not.
-/

section Examples

open Height NumberField

/-- The Arakelov height of `(1 : 1)` over `ℚ` is `√2`: the archimedean local factor is the
ℓ² norm `√(1² + 1²)`. -/
example : arakelovMulHeight ![(1 : ℚ), 1] = Real.sqrt 2 := by
  have hx : ![(1 : ℚ), 1] ≠ 0 := by simp
  have h1 (i : Fin 2) : ![(1 : ℚ), 1] i = 1 := by fin_cases i <;> rfl
  have hfin : ∏ᶠ v : FinitePlace ℚ, ⨆ i, v (![(1 : ℚ), 1] i) = 1 :=
    finprod_eq_one_of_forall_eq_one fun v ↦ by simp [h1]
  have harch (v : InfinitePlace ℚ) :
      (∑ i, v (![(1 : ℚ), 1] i) ^ 2) ^ (v.mult / 2 : ℝ) = Real.sqrt 2 ^ v.mult := by
    have h2 : ∑ i, v (![(1 : ℚ), 1] i) ^ 2 = (2 : ℝ) := by simp [h1]
    rw [h2, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 2)) v.mult,
      ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [arakelovMulHeight_eq hx, hfin, mul_one, Finset.prod_congr rfl fun v _ ↦ harch v,
    Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  simp

/-- …whereas the sup-norm height of the same tuple is `1`. -/
example : Height.mulHeight ![(1 : ℚ), 1] = 1 := by
  rw [show ![(1 : ℚ), 1] = 1 from by ext i; fin_cases i <;> rfl]
  exact Height.mulHeight_one

/-- The upper comparison is sharp: the all-ones tuple attains it, since its sup-norm height is
`1` by the product formula while its Arakelov height is the constant itself. -/
example {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [Nonempty ι] :
    arakelovMulHeight (1 : ι → K) =
      (Fintype.card ι : ℝ) ^ ((totalWeight K : ℝ) / 2) * Height.mulHeight (1 : ι → K) := by
  rw [arakelovMulHeight_one, Height.mulHeight_one, mul_one]

/-- The same `√2` through `arakelovMulHeight_one` instead of through the definition, which
cross-checks the two routes; the rejection tests below consume it as a value. -/
private lemma arakelovMulHeight_one_fin_two_rat :
    arakelovMulHeight (1 : Fin 2 → ℚ) = Real.sqrt 2 := by
  rw [arakelovMulHeight_one, Fintype.card_fin, totalWeight_eq_finrank, Module.finrank_self,
    Nat.cast_one, Real.sqrt_eq_rpow]
  norm_num

/-- **Rejection test.** `Height.mulHeight_pow` has no Arakelov analogue: coordinatewise squaring
fixes the all-ones tuple over `ℚ`, so it cannot square the height — `√2` against `2`. -/
example :
    arakelovMulHeight ((1 : Fin 2 → ℚ) ^ 2) ≠ arakelovMulHeight (1 : Fin 2 → ℚ) ^ 2 := by
  rw [one_pow, arakelovMulHeight_one_fin_two_rat, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  intro h
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2, h]

/-- **Rejection test.** `Height.mulHeight_comp_le` fails for a non-injective reindexing:
duplicating the one coordinate of `(1)` raises the ℓ² norm at the real place from `1` to `√2`,
while no sup norm can see a repetition. The injective case — the one its consumers use — is
unaffected. -/
example : ¬ arakelovMulHeight ((![1] : Fin 1 → ℚ) ∘ (fun _ : Fin 2 ↦ 0)) ≤
    arakelovMulHeight (![1] : Fin 1 → ℚ) := by
  have h : (![1] : Fin 1 → ℚ) ∘ (fun _ : Fin 2 ↦ 0) = 1 := by ext i; simp
  rw [h, arakelovMulHeight_one_fin_two_rat, arakelovMulHeight_eq_one_of_subsingleton]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

end Examples

end

end Upstream5

-- Upstream file ArithmeticHeights/Extension.lean
section Upstream6
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# Heights under a finite extension of number fields

Mathlib's `Height.mulHeight` is the height **relative** to the field it is computed over. This
file proves how it changes when that field grows: for a finite extension `L / K` of number
fields and a tuple `x` over `K`,

`mulHeight x ^ [L : K] = mulHeight (algebraMap K L ∘ x)`.

Equivalently, `mulHeight x ^ (finrank ℚ K)⁻¹` does not depend on the field the coordinates are
read in — the statement that the *absolute* height is well defined, recorded here for a single
element as `NumberField.absMulHeight₁_eq`.

## Main results

* `NumberField.mulHeight_pow_finrank` and `NumberField.mulHeight₁_pow_finrank`: the tuple and
  one-variable forms of the displayed identity.
* `NumberField.finrank_nsmul_logHeight` and `NumberField.finrank_nsmul_logHeight₁`: the
  logarithmic forms, where the power becomes an `nsmul`.
* `NumberField.absMulHeight₁_eq`: over *any* number field `K` containing it, the absolute height
  of `x` is `mulHeight₁ x ^ (finrank ℚ K : ℝ)⁻¹`. This is the classical statement that the
  absolute height does not depend on the field of definition, and
  `NumberField.absMulHeight₁_pow_finrank` is the same identity with a natural-number exponent.
  `NumberField.absLogHeight₁_eq` is its logarithmic form: the absolute logarithmic height is the
  relative one divided by the degree.

## Implementation notes

The two factors of the height are handled by different mechanisms, and neither is the
places-above-places bookkeeping one might expect.

The **archimedean** factor is first turned into a product over the complex embeddings — this is
what `InfinitePlace.card_filter_mk_eq` does, the exponent `mult v` being the number of embeddings
inducing `v`. The statement then becomes the count `#{φ : L →+* ℂ | φ.comp (algebraMap K L) = ψ}
= [L : K]`, which is `AlgHom.card` once `ℂ` carries the `K`-algebra structure of `ψ`. The
roadmap asks for `InfinitePlace.liesOver_iff_comap_eq` as the first step of this layer; it is not
needed on this route, and Mathlib meanwhile carries that theory itself, in
`Mathlib/NumberTheory/NumberField/InfinitePlace/Ramification.lean`.

The **nonarchimedean** factor of the height of an *integral* tuple is the inverse of the absolute
norm of the ideal its coordinates generate, by
`NumberField.absNorm_mul_finprod_finitePlace_eq_one`. So that half reduces to
`Ideal.absNorm (I.map (algebraMap (𝓞 K) (𝓞 L))) = Ideal.absNorm I ^ [L : K]`, which is
`Ideal.relNorm_algebraMap` followed by `Ideal.absNorm_relNorm` — no ramification or inertia
appears, since those are already inside Mathlib's relative ideal norm.

⚠ The nonarchimedean factor alone is **not** invariant under scaling: `∏ᶠ v, ⨆ i, v (c * x i)`
picks up the finite part of the product formula for `c`. The reduction from an arbitrary tuple to
an integral one is therefore performed on the whole height, where
`Height.mulHeight_smul_eq_mulHeight` applies to both sides at once, and not factor by factor.

## References

These are the statements of
[mathlib4#41606](https://github.com/leanprover-community/mathlib4/pull/41606) and carry its
names, so that adopting Mathlib's version is a deletion plus an import.

This is Layer 0.3 of the `ArithmeticHeights` roadmap.
-/

section

namespace NumberField

open Finset Function Height InfinitePlace Module

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable {ι : Type*} [Finite ι]

/-!
### The archimedean factor

A product over the infinite places, weighted by `mult`, is a product over the complex embeddings;
in that form the extension statement is the count of extensions of an embedding.
-/

section Archimedean

/-- A `mult`-weighted product over the infinite places is the product over the complex
embeddings, each place counted once per embedding inducing it. -/
lemma prod_embeddings_eq {M : Type*} [CommMonoid M] (f : InfinitePlace K → M) :
    ∏ φ : K →+* ℂ, f (InfinitePlace.mk φ) = ∏ w : InfinitePlace K, f w ^ w.mult := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ ↦ f (InfinitePlace.mk φ))]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [Finset.prod_congr rfl (fun φ hφ ↦ by rw [(Finset.mem_filter.mp hφ).2]),
    Finset.prod_const, card_filter_mk_eq]

open scoped Classical in
/-- Every complex embedding of `K` has exactly `[L : K]` extensions to `L`. -/
private lemma card_filter_comp_eq (ψ : K →+* ℂ) :
    #{φ : L →+* ℂ | φ.comp (algebraMap K L) = ψ} = finrank K L := by
  let : Algebra K ℂ := ψ.toAlgebra
  rw [← AlgHom.card K L ℂ]
  refine (Finset.card_nbij AlgHom.toRingHom (fun σ _ ↦ ?_) AlgHom.toRingHom_injective.injOn
    (fun φ hφ ↦ ?_)).symm
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_univ, true_and]
    ext r
    simp [RingHom.algebraMap_toAlgebra]
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hφ
    exact ⟨⟨φ, fun r ↦ by simp [RingHom.algebraMap_toAlgebra, ← hφ]⟩, mem_univ _, rfl⟩

open scoped Classical in
/-- A product over the complex embeddings of `L` of a factor that reads an embedding only through
its restriction to `K` is the `[L : K]`-th power of the product over the embeddings of `K`. -/
lemma prod_comp_eq_prod_pow (F : (K →+* ℂ) → ℝ) :
    ∏ φ : L →+* ℂ, F (φ.comp (algebraMap K L)) = (∏ ψ : K →+* ℂ, F ψ) ^ finrank K L := by
  rw [← Finset.prod_fiberwise Finset.univ (fun φ : L →+* ℂ ↦ φ.comp (algebraMap K L))
    (fun φ ↦ F (φ.comp (algebraMap K L))), ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun ψ _ ↦ ?_
  rw [Finset.prod_congr rfl (fun φ hφ ↦ by rw [(Finset.mem_filter.mp hφ).2]),
    Finset.prod_const, card_filter_comp_eq]

/-- **The archimedean half of every extension formula for a height.** A `mult`-weighted product
over the infinite places of `L` of a local factor `g` that reads a place only through its
restriction to `K` is the `[L : K]`-th power of the corresponding product over `K`. The two
normalizations of Layer 0 differ in `g` and in nothing else, so both take this lemma as it
stands. -/
theorem prod_infinitePlace_pow_mult_eq (f : InfinitePlace K → ℝ) (g : InfinitePlace L → ℝ)
    (h : ∀ φ : L →+* ℂ, g (InfinitePlace.mk φ) = f (InfinitePlace.mk (φ.comp (algebraMap K L)))) :
    ∏ w : InfinitePlace L, g w ^ w.mult = (∏ v : InfinitePlace K, f v ^ v.mult) ^ finrank K L := by
  rw [← prod_embeddings_eq (K := L) g, ← prod_embeddings_eq (K := K) f,
    ← prod_comp_eq_prod_pow (fun ψ ↦ f (InfinitePlace.mk ψ))]
  exact Finset.prod_congr rfl fun φ _ ↦ h φ

omit [Finite ι] in
private lemma prod_infinitePlace_algebraMap (x : ι → K) :
    ∏ w : InfinitePlace L, (⨆ i, w (algebraMap K L (x i))) ^ w.mult =
      (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) ^ finrank K L :=
  prod_infinitePlace_pow_mult_eq _ _ fun φ ↦ iSup_congr fun i ↦ by simp [InfinitePlace.apply]

end Archimedean

/-!
### The nonarchimedean factor

For an integral tuple this factor is the inverse of the absolute norm of the ideal the
coordinates generate, so the extension statement is one about ideal norms.
-/

section NonArchimedean

private lemma absNorm_map_eq (I : Ideal (𝓞 K)) :
    Ideal.absNorm (I.map (algebraMap (𝓞 K) (𝓞 L))) = Ideal.absNorm I ^ finrank K L := by
  rw [← Ideal.absNorm_relNorm (𝓞 K), Ideal.relNorm_algebraMap, map_pow,
    IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]

omit [NumberField K] [NumberField L] in
private lemma coe_algebraMap_ringOfIntegers (a : 𝓞 K) :
    ((algebraMap (𝓞 K) (𝓞 L) a : 𝓞 L) : L) = algebraMap K L (a : K) :=
  (IsScalarTower.algebraMap_apply K K L a).symm

private lemma finprod_finitePlace_algebraMap_int {y : ι → 𝓞 K} (hy : y ≠ 0) :
    ∏ᶠ w : FinitePlace L, ⨆ i, w (algebraMap K L (y i : K)) =
      (∏ᶠ v : FinitePlace K, ⨆ i, v (y i : K)) ^ finrank K L := by
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 L)) :=
    FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)
  have hy' : (fun i ↦ algebraMap (𝓞 K) (𝓞 L) (y i)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact Function.ne_iff.mpr ⟨i, fun h ↦ hi (hinj (h.trans (map_zero _).symm))⟩
  have hspan : Ideal.span (Set.range fun i ↦ algebraMap (𝓞 K) (𝓞 L) (y i)) =
      (Ideal.span (Set.range y)).map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hK := absNorm_mul_finprod_finitePlace_eq_one hy
  have hL := absNorm_mul_finprod_finitePlace_eq_one hy'
  rw [hspan, absNorm_map_eq] at hL
  simp_rw [coe_algebraMap_ringOfIntegers (L := L)] at hL
  have hN : ((Ideal.span (Set.range y)).absNorm : ℝ) ≠ 0 := by
    have : Ideal.span (Set.range y) ≠ ⊥ := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
      exact fun h ↦ hi (by simpa using (Ideal.span_eq_bot.mp h) (y i) ⟨i, rfl⟩)
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr this
  refine mul_left_cancel₀ (pow_ne_zero (finrank K L) hN) ?_
  rw [← mul_pow, hK, one_pow]
  exact_mod_cast hL

end NonArchimedean

/-!
### The extension formula
-/

/-- Every tuple over a number field is a nonzero multiple of an integral one. -/
private lemma exists_integer_tuple (x : ι → K) :
    ∃ (d : K) (y : ι → 𝓞 K), d ≠ 0 ∧ ∀ i, (y i : K) = d * x i := by
  have := Fintype.ofFinite ι
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 K))
    (Finset.univ : Finset ι) x
  refine ⟨algebraMap (𝓞 K) K (b : 𝓞 K), fun i ↦ (hb i (Finset.mem_univ i)).choose, ?_, fun i ↦ ?_⟩
  · exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr
      (nonZeroDivisors.coe_ne_zero b)
  · have h := (hb i (Finset.mem_univ i)).choose_spec
    rw [show (((hb i (Finset.mem_univ i)).choose : 𝓞 K) : K)
      = algebraMap (𝓞 K) K (hb i (Finset.mem_univ i)).choose from rfl, h, Algebra.smul_def]

private lemma mulHeight_pow_finrank_int (y : ι → 𝓞 K) :
    Height.mulHeight (fun i ↦ (y i : K)) ^ finrank K L
      = Height.mulHeight (fun i ↦ algebraMap K L (y i : K)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hz : (fun i ↦ (y i : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact Function.ne_iff.mpr ⟨i, by simpa using hi⟩
  have hz' : (fun i ↦ algebraMap K L (y i : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    exact Function.ne_iff.mpr ⟨i, fun h ↦ hi (FaithfulSMul.algebraMap_injective K L
      (by simpa using h))⟩
  rw [NumberField.mulHeight_eq hz, NumberField.mulHeight_eq hz', mul_pow,
    prod_infinitePlace_algebraMap (L := L), finprod_finitePlace_algebraMap_int hy]

/-- **The height over `L` is the `[L : K]`-th power of the height over `K`.** The relative height
grows with the field the tuple is read in, by exactly the degree. -/
theorem mulHeight_pow_finrank (x : ι → K) :
    Height.mulHeight x ^ finrank K L = Height.mulHeight (algebraMap K L ∘ x) := by
  obtain ⟨d, y, hd, hy⟩ := exists_integer_tuple (K := K) x
  have hd' : algebraMap K L d ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K L)).mpr hd
  have h1 : (fun i ↦ (y i : K)) = d • x := funext fun i ↦ by rw [hy i]; rfl
  have h2 : (fun i ↦ algebraMap K L (y i : K)) = algebraMap K L d • (algebraMap K L ∘ x) := by
    funext i
    simp [hy i]
  have e1 : Height.mulHeight (fun i ↦ (y i : K)) = Height.mulHeight x :=
    h1 ▸ Height.mulHeight_smul_eq_mulHeight x hd
  have e2 : Height.mulHeight (fun i ↦ algebraMap K L (y i : K))
      = Height.mulHeight (algebraMap K L ∘ x) :=
    h2 ▸ Height.mulHeight_smul_eq_mulHeight _ hd'
  rw [← e1, ← e2]
  exact mulHeight_pow_finrank_int y

/-- The one-variable form of `NumberField.mulHeight_pow_finrank`. -/
theorem mulHeight₁_pow_finrank (x : K) :
    Height.mulHeight₁ x ^ finrank K L = Height.mulHeight₁ (algebraMap K L x) := by
  rw [Height.mulHeight₁_eq_mulHeight, Height.mulHeight₁_eq_mulHeight,
    mulHeight_pow_finrank (L := L)]
  congr 1
  funext i
  fin_cases i <;> simp

/-- The logarithmic form of `NumberField.mulHeight_pow_finrank`. -/
theorem finrank_nsmul_logHeight (x : ι → K) :
    finrank K L • Height.logHeight x = Height.logHeight (algebraMap K L ∘ x) := by
  rw [Height.logHeight_eq_log_mulHeight, Height.logHeight_eq_log_mulHeight,
    ← mulHeight_pow_finrank (L := L), Real.log_pow, nsmul_eq_mul]

/-- The logarithmic form of `NumberField.mulHeight₁_pow_finrank`. -/
theorem finrank_nsmul_logHeight₁ (x : K) :
    finrank K L • Height.logHeight₁ x = Height.logHeight₁ (algebraMap K L x) := by
  rw [Height.logHeight₁_eq_log_mulHeight₁, Height.logHeight₁_eq_log_mulHeight₁,
    ← mulHeight₁_pow_finrank (L := L), Real.log_pow, nsmul_eq_mul]

open scoped Classical IntermediateField in
/-- **The absolute height does not depend on the field of definition.** Mathlib defines
`absMulHeight₁ x` through `ℚ⟮x⟯`; this computes it in any number field containing `x`. -/
theorem absMulHeight₁_eq (x : K) :
    absMulHeight₁ x = Height.mulHeight₁ x ^ (finrank ℚ K : ℝ)⁻¹ := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
  have : NumberField ℚ⟮x⟯ := {}
  rw [absMulHeight₁, dite_eq_left_of_eq_true (eq_true hx)]
  have key : Height.mulHeight₁ (IntermediateField.AdjoinSimple.gen ℚ x) ^ finrank ℚ⟮x⟯ K
      = Height.mulHeight₁ x := mulHeight₁_pow_finrank _
  have hpos : (0 : ℝ) ≤ Height.mulHeight₁ (IntermediateField.AdjoinSimple.gen ℚ x) :=
    le_trans zero_le_one (Height.one_le_mulHeight₁ _)
  rw [← key, ← Real.rpow_natCast _ (finrank ℚ⟮x⟯ K), ← Real.rpow_mul hpos]
  congr 1
  rw [← Module.finrank_mul_finrank ℚ ℚ⟮x⟯ K]
  have h1 : (Module.finrank ℚ ℚ⟮x⟯ : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := ℚ⟮x⟯)).ne'
  have h2 : (Module.finrank ℚ⟮x⟯ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ⟮x⟯) (M := K)).ne'
  push_cast
  field_simp

/-- The relative height is the `[K : ℚ]`-th power of the absolute one: `absMulHeight₁_eq` read
backwards, in the form that carries a natural-number exponent rather than a real one. -/
theorem absMulHeight₁_pow_finrank (x : K) :
    absMulHeight₁ x ^ finrank ℚ K = Height.mulHeight₁ x := by
  rw [absMulHeight₁_eq, ← Real.rpow_natCast _ (finrank ℚ K),
    ← Real.rpow_mul (Height.mulHeight₁_nonneg x), inv_mul_cancel₀, Real.rpow_one]
  exact Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := K)).ne'

/-- The logarithmic form of `NumberField.absMulHeight₁_eq`: the absolute logarithmic height is
the relative one divided by the degree. -/
theorem absLogHeight₁_eq (x : K) :
    absLogHeight₁ x = Height.logHeight₁ x / finrank ℚ K := by
  rw [absLogHeight₁, absMulHeight₁_eq, Real.log_rpow (Height.mulHeight₁_pos x),
    Height.logHeight₁_eq_log_mulHeight₁, inv_mul_eq_div]

/-!
### The Arakelov normalization

`NumberField.arakelovMulHeight` differs from `Height.mulHeight` only in the archimedean local
factor, and that factor reads a place in exactly the same way, so the two counts above prove the
extension formula for it too. The nonarchimedean factor is literally the same expression, and the
reduction to an integral tuple is the same reduction.
-/

section Arakelov

variable {κ : Type*} [Fintype κ]

/-- `√S ^ n = S ^ (n / 2)`. The Arakelov local factor carries the real exponent `mult v / 2`
while `prod_infinitePlace_pow_mult_eq` carries the natural power `mult v`; this moves between
them. -/
private lemma sqrt_pow_eq_rpow {S : ℝ} (hS : 0 ≤ S) (n : ℕ) :
    Real.sqrt S ^ n = S ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (S ^ ((1 : ℝ) / 2)) n, ← Real.rpow_mul hS]
  congr 1
  ring

private lemma prod_infinitePlace_arakelov_algebraMap (x : κ → K) :
    ∏ w : InfinitePlace L, (∑ i, w (algebraMap K L (x i)) ^ 2) ^ ((w.mult : ℝ) / 2) =
      (∏ v : InfinitePlace K, (∑ i, v (x i) ^ 2) ^ ((v.mult : ℝ) / 2)) ^ finrank K L := by
  have key := prod_infinitePlace_pow_mult_eq (K := K) (L := L)
    (fun v ↦ Real.sqrt (∑ i, v (x i) ^ 2))
    (fun w ↦ Real.sqrt (∑ i, w (algebraMap K L (x i)) ^ 2))
    (fun φ ↦ congrArg Real.sqrt
      (Finset.sum_congr rfl fun i _ ↦ by simp [InfinitePlace.apply]))
  calc ∏ w : InfinitePlace L, (∑ i, w (algebraMap K L (x i)) ^ 2) ^ ((w.mult : ℝ) / 2)
      = ∏ w : InfinitePlace L, Real.sqrt (∑ i, w (algebraMap K L (x i)) ^ 2) ^ w.mult :=
        Finset.prod_congr rfl fun w _ ↦ (sqrt_pow_eq_rpow (by positivity) w.mult).symm
    _ = (∏ v : InfinitePlace K, Real.sqrt (∑ i, v (x i) ^ 2) ^ v.mult) ^ finrank K L := key
    _ = _ := by
        congr 1
        exact Finset.prod_congr rfl fun v _ ↦ sqrt_pow_eq_rpow (by positivity) v.mult

private lemma arakelovMulHeight_pow_finrank_int (y : κ → 𝓞 K) :
    arakelovMulHeight (fun i ↦ (y i : K)) ^ finrank K L
      = arakelovMulHeight (fun i ↦ algebraMap K L (y i : K)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [show (fun _ : κ ↦ (0 : K)) = 0 from rfl, show (fun _ : κ ↦ (0 : L)) = 0 from rfl]
  have hz : (fun i ↦ (y i : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact Function.ne_iff.mpr ⟨i, by simpa using hi⟩
  have hz' : (fun i ↦ algebraMap K L (y i : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    exact Function.ne_iff.mpr ⟨i, fun h ↦ hi (FaithfulSMul.algebraMap_injective K L
      (by simpa using h))⟩
  rw [arakelovMulHeight_eq hz, arakelovMulHeight_eq hz', mul_pow,
    prod_infinitePlace_arakelov_algebraMap (L := L), finprod_finitePlace_algebraMap_int hy]

/-- **The Arakelov height over `L` is the `[L : K]`-th power of the Arakelov height over `K`**,
the companion of `NumberField.mulHeight_pow_finrank` in the normalization of Layer 0.1. Only the
archimedean factor has to be redone, and only through the local factor it reads off a place. -/
theorem arakelovMulHeight_pow_finrank (x : κ → K) :
    arakelovMulHeight x ^ finrank K L = arakelovMulHeight (algebraMap K L ∘ x) := by
  obtain ⟨d, y, hd, hy⟩ := exists_integer_tuple (K := K) x
  have hd' : algebraMap K L d ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K L)).mpr hd
  have h1 : (fun i ↦ (y i : K)) = d • x := funext fun i ↦ by rw [hy i]; rfl
  have h2 : (fun i ↦ algebraMap K L (y i : K)) = algebraMap K L d • (algebraMap K L ∘ x) := by
    funext i
    simp [hy i]
  have e1 : arakelovMulHeight (fun i ↦ (y i : K)) = arakelovMulHeight x :=
    h1 ▸ arakelovMulHeight_smul_eq x hd
  have e2 : arakelovMulHeight (fun i ↦ algebraMap K L (y i : K))
      = arakelovMulHeight (algebraMap K L ∘ x) :=
    h2 ▸ arakelovMulHeight_smul_eq _ hd'
  rw [← e1, ← e2]
  exact arakelovMulHeight_pow_finrank_int y

/-- The logarithmic form of `NumberField.arakelovMulHeight_pow_finrank`. -/
theorem finrank_nsmul_arakelovLogHeight (x : κ → K) :
    finrank K L • arakelovLogHeight x = arakelovLogHeight (algebraMap K L ∘ x) := by
  rw [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovLogHeight_eq_log_arakelovMulHeight,
    ← arakelovMulHeight_pow_finrank (L := L), Real.log_pow, nsmul_eq_mul]

end Arakelov

/-!
### Worked examples

The special case `K = ℚ` is the acceptance test the roadmap names for the general statement: it
needs no places above places, and it is literally an instance.
-/

section Examples

/-- `H_K(x) = H_ℚ(x) ^ [K : ℚ]` for a rational tuple. -/
example {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι] (x : ι → ℚ) :
    Height.mulHeight x ^ finrank ℚ K = Height.mulHeight (algebraMap ℚ K ∘ x) :=
  mulHeight_pow_finrank x

/-- A concrete value: `H_ℚ(3/4) = 4` by `Rat.mulHeight₁_eq_max`, so over a number field of
degree `d` the same number has height `4 ^ d`. -/
example {K : Type*} [Field K] [NumberField K] :
    Height.mulHeight₁ (algebraMap ℚ K (3 / 4)) = 4 ^ finrank ℚ K := by
  rw [← mulHeight₁_pow_finrank, Rat.mulHeight₁_eq_max]
  norm_num

end Examples

end NumberField

end

end Upstream6

-- Upstream file ArithmeticHeights/Absolute.lean
section Upstream7
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# The absolute height of a tuple of algebraic numbers

Mathlib's `Height.mulHeight` is the height **relative** to the field it is computed over: over a
number field `K` it is the `[K : ℚ]`-th power of the classical absolute height. This file defines
the absolute height of a tuple of algebraic numbers,

`absMulHeight x = mulHeight_F x ^ (1 / [F : ℚ])` with `F = ℚ(x₀, x₁, …)`,

and proves that the field of definition does not matter: any number field containing the
coordinates computes the same number. It is the tuple analogue of Mathlib's
`NumberField.absMulHeight₁`, which handles a single element through `ℚ⟮x⟯`, and restricts to it.

## Main definitions

* `NumberField.absMulHeight x` for `x : ι → K` over a field `K` of characteristic zero, and
  `NumberField.absLogHeight x`, its logarithm. A tuple with a coordinate that is not algebraic
  gets the junk value `1`, as `NumberField.absMulHeight₁` does.
* `Projectivization.absMulHeight` and `Projectivization.absLogHeight`: the descent to
  `Projectivization K (ι → K)` over a field all of whose elements are algebraic.

## Main results

* `NumberField.absMulHeight_eq`: over a number field `K`, `absMulHeight x` is
  `mulHeight x ^ (finrank ℚ K)⁻¹`. With `NumberField.mulHeight_pow_finrank` of Layer 0.3 this is
  the classical statement that the absolute height does not depend on the field of definition.
* `NumberField.absMulHeight_eq_of_mem`: the same, computed in an intermediate field containing
  the coordinates rather than in `K` itself. This is the form the other results consume.
* `NumberField.absMulHeight_comp`: invariance under an embedding of fields of characteristic
  zero — the absolute height belongs to the algebraic numbers themselves, not to any field
  holding them. It is what lets a value computed over `ℚ` be read off in `ℝ` or `ℂ`.
* `NumberField.absMulHeight_eq_absMulHeight₁`: the absolute height of `![x, 1]` is Mathlib's
  absolute height of `x`, so the tuple definition extends the one-variable one. With it,
  `NumberField.absMulHeight₁_comp` transports Mathlib's `absMulHeight₁` along an embedding —
  an algebraic number and each of its conjugates have the same absolute height.
* `NumberField.absMulHeight_smul_eq`: scaling invariance, for an **algebraic** scalar.
* `NumberField.absMulHeight_comp_le`: reindexing does not raise the height, and
  `NumberField.absMulHeight₁_le_absMulHeight`, the bound on the coordinates of an affine chart
  that Northcott's theorem on projective space runs on.
* `NumberField.absMulHeight_pow` and `NumberField.absMulHeight₁_pow`: the height of a
  coordinatewise power, together with `NumberField.absMulHeight₁_zero` and
  `NumberField.absMulHeight₁_one`. Kronecker's theorem of Layer 1.4 runs on these.

## Implementation notes

⚠ The algebraicity hypothesis on the scalar in `absMulHeight_smul_eq` is not decorative. For `c`
transcendental and `x` a nonzero algebraic tuple, `c • x` has a transcendental coordinate, so its
absolute height is the junk value `1` while that of `x` need not be; `absMulHeight` is then not
constant on the line through `x`. This is refuted among the examples at the end of the file. The
descent to `Projectivization K (ι → K)` is therefore stated over a field with
`[Algebra.IsAlgebraic ℚ K]` — a number field, or `AlgebraicClosure ℚ` — and not over a general
field of characteristic zero, even though `absMulHeight` itself is defined there.

Two facts about `Height.mulHeight` do the work. Passing from the field `ℚ(x₀, x₁, …)` generated by
the coordinates to a larger number field is `NumberField.mulHeight_pow_finrank` of Layer 0.3, and
the normalizing exponent is what cancels the degree it introduces. Passing between two *isomorphic*
number fields is the degree-one case of the same theorem, recorded here as
`NumberField.mulHeight_comp_ringEquiv`; it is what `absMulHeight_comp` needs, since an embedding
carries `ℚ(x₀, x₁, …)` to the field generated by the image coordinates, not into a fixed field.

The index type carries `Finite`, as `Height.mulHeight` does, where the roadmap's pinned signature
has `Fintype`; nothing here sums over `ι`.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
§1.5. Their `h(P)` is Definition 1.5.4, the absolute *logarithmic* height; the independence of the
field of definition is Lemma 1.5.2, the invariance under coordinate scaling that makes the height
projective is Lemma 1.5.3, and the affine case — the height of `(x₁, …, xₙ)` read as the height of
`(1 : x₁ : ⋯ : xₙ)` — is 1.5.6. `NumberField.absMulHeight_comp` generalizes their Proposition
1.5.17, which states the same invariance for an element of the absolute Galois group of `ℚ`.

This is Layer 0.4 of the `ArithmeticHeights` roadmap.
-/

section

namespace NumberField

open Function IntermediateField Module

/-!
### The definition

The absolute height is computed over `IntermediateField.adjoin ℚ (Set.range x)`, the field the
coordinates generate, and normalized by the inverse of its degree.
-/

section Def

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Finite ι]

/-- The field a tuple of algebraic numbers generates is a number field. Every proof below enters
through this; the definition itself repeats it inline, its exposed body being public. -/
private lemma numberField_adjoin_range {x : ι → K} (hx : ∀ i, IsIntegral ℚ (x i)) :
    NumberField (adjoin ℚ (Set.range x)) :=
  have : FiniteDimensional ℚ (adjoin ℚ (Set.range x)) :=
    finiteDimensional_adjoin fun y hy ↦ by obtain ⟨i, rfl⟩ := hy; exact hx i
  {}

open scoped Classical in
/-- The **absolute multiplicative height** of a tuple of algebraic numbers: the height relative to
the field the coordinates generate, taken to the power `1 / [ℚ(x₀, x₁, …) : ℚ]`. A tuple with a
coordinate that is not algebraic gets the junk value `1`.

This is the tuple analogue of Mathlib's `NumberField.absMulHeight₁`, which takes this route
through `ℚ⟮x⟯`; `absMulHeight_eq_absMulHeight₁` says the two agree where both apply. -/
noncomputable def absMulHeight (x : ι → K) : ℝ :=
  if hx : ∀ i, IsIntegral ℚ (x i) then
    haveI : FiniteDimensional ℚ (adjoin ℚ (Set.range x)) :=
      finiteDimensional_adjoin fun y hy ↦ by obtain ⟨i, rfl⟩ := hy; exact hx i
    haveI : NumberField (adjoin ℚ (Set.range x)) := {}
    Height.mulHeight (fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))
      ^ ((finrank ℚ (adjoin ℚ (Set.range x)) : ℝ))⁻¹
  else 1

/-- The **absolute logarithmic height** of a tuple of algebraic numbers. -/
noncomputable def absLogHeight (x : ι → K) : ℝ := Real.log (absMulHeight x)

lemma absLogHeight_eq_log_absMulHeight (x : ι → K) :
    absLogHeight x = Real.log (absMulHeight x) :=
  rfl

/-- The definition, with the `NumberField` instance on the generated field taken from the context
instead of rebuilt; every proof below enters through this. -/
private lemma absMulHeight_def {x : ι → K} (hx : ∀ i, IsIntegral ℚ (x i))
    [NumberField (adjoin ℚ (Set.range x))] :
    absMulHeight x =
      Height.mulHeight (fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))
        ^ ((finrank ℚ (adjoin ℚ (Set.range x)) : ℝ))⁻¹ := by
  rw [absMulHeight, dite_eq_left_of_eq_true (eq_true hx)]

open scoped Classical in
/-- The junk value: a tuple with a coordinate that is not algebraic has absolute height `1`. -/
lemma absMulHeight_eq_one_of_not_isIntegral {x : ι → K} (hx : ¬ ∀ i, IsIntegral ℚ (x i)) :
    absMulHeight x = 1 := by
  rw [absMulHeight, dite_eq_right_of_eq_false (eq_false hx)]

lemma absLogHeight_eq_zero_of_not_isIntegral {x : ι → K} (hx : ¬ ∀ i, IsIntegral ℚ (x i)) :
    absLogHeight x = 0 := by
  rw [absLogHeight, absMulHeight_eq_one_of_not_isIntegral hx, Real.log_one]

end Def

/-!
### Heights of isomorphic number fields

`NumberField.mulHeight_pow_finrank` at degree one: an isomorphism of number fields preserves the
relative height. This is the second ingredient of `absMulHeight_comp`, where the two fields
generated by a tuple and by its image are isomorphic but not equal.
-/

section RingEquiv

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] {ι : Type*} [Finite ι]

/-- The relative height is invariant under an isomorphism of number fields, being the degree-one
case of `NumberField.mulHeight_pow_finrank`. -/
theorem mulHeight_comp_ringEquiv (e : K ≃+* L) (x : ι → K) :
    Height.mulHeight (e ∘ x) = Height.mulHeight x := by
  let : Algebra K L := e.toRingHom.toAlgebra
  have hb : Function.Bijective (Algebra.linearMap K L) := e.bijective
  have h1 : finrank K L = 1 := by
    rw [← (LinearEquiv.ofBijective (Algebra.linearMap K L) hb).finrank_eq, finrank_self]
  simpa [h1, RingHom.algebraMap_toAlgebra] using (mulHeight_pow_finrank (K := K) (L := L) x).symm

end RingEquiv

/-!
### The field of definition does not matter

The two statements of the layer. Both come from `NumberField.mulHeight_pow_finrank`: passing from
`ℚ(x₀, x₁, …)` to a larger field raises the relative height to the degree of the step, which the
normalizing exponent divides out again.
-/

section FieldOfDefinition

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Finite ι]

/-- The arithmetic behind the normalization: raising to the `n`-th power and normalizing by
`1 / (m * n)` is normalizing by `1 / m`. -/
private lemma rpow_inv_natCast_mul {a : ℝ} (ha : 0 ≤ a) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (a ^ n) ^ (((m * n : ℕ) : ℝ))⁻¹ = a ^ ((m : ℝ))⁻¹ := by
  rw [← Real.rpow_natCast a n, ← Real.rpow_mul ha]
  congr 1
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  push_cast
  field_simp

/-- **The absolute height computed in a field of definition.** Any number field between
`ℚ(x₀, x₁, …)` and `K` gives the same value. -/
theorem absMulHeight_eq_of_mem {E : IntermediateField ℚ K} [NumberField E] {x : ι → K}
    (hx : ∀ i, x i ∈ E) :
    absMulHeight x = Height.mulHeight (fun i ↦ (⟨x i, hx i⟩ : E)) ^ ((finrank ℚ E : ℝ))⁻¹ := by
  have hint : ∀ i, IsIntegral ℚ (x i) := fun i ↦
    (Algebra.IsIntegral.isIntegral (⟨x i, hx i⟩ : E)).map E.val
  have hFE : adjoin ℚ (Set.range x) ≤ E := adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hx i)
  have := numberField_adjoin_range hint
  let : Algebra (adjoin ℚ (Set.range x)) E := (inclusion hFE).toAlgebra
  have : IsScalarTower ℚ (adjoin ℚ (Set.range x)) E :=
    IsScalarTower.of_algebraMap_eq fun r ↦ ((inclusion hFE).commutes r).symm
  have : Module.Finite (adjoin ℚ (Set.range x)) E :=
    Module.Finite.of_restrictScalars_finite ℚ _ E
  have hcomp : (algebraMap (adjoin ℚ (Set.range x)) E) ∘
      (fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))
      = fun i ↦ (⟨x i, hx i⟩ : E) := rfl
  rw [absMulHeight_def hint, ← hcomp, ← mulHeight_pow_finrank,
    ← Module.finrank_mul_finrank ℚ (adjoin ℚ (Set.range x)) E,
    rpow_inv_natCast_mul (Height.mulHeight_pos _).le
      (Module.finrank_pos (R := ℚ) (M := adjoin ℚ (Set.range x))).ne'
      (Module.finrank_pos (R := adjoin ℚ (Set.range x)) (M := E)).ne']

end FieldOfDefinition

section NumberFieldBase

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι]

/-- **The absolute height over a number field is the relative height normalized by the degree.**
With `NumberField.mulHeight_pow_finrank`, this says that the absolute height does not depend on
the field the coordinates are read in. -/
theorem absMulHeight_eq (x : ι → K) :
    absMulHeight x = Height.mulHeight x ^ ((finrank ℚ K : ℝ))⁻¹ := by
  have hint : ∀ i, IsIntegral ℚ (x i) := fun i ↦ Algebra.IsIntegral.isIntegral _
  have := numberField_adjoin_range hint
  have : Module.Finite (adjoin ℚ (Set.range x)) K :=
    Module.Finite.of_restrictScalars_finite ℚ _ K
  have hcomp : (algebraMap (adjoin ℚ (Set.range x)) K) ∘
      (fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x))) = x := rfl
  rw [absMulHeight_def hint]
  conv_rhs => rw [← hcomp]
  rw [← mulHeight_pow_finrank, ← Module.finrank_mul_finrank ℚ (adjoin ℚ (Set.range x)) K,
    rpow_inv_natCast_mul (Height.mulHeight_pos _).le
      (Module.finrank_pos (R := ℚ) (M := adjoin ℚ (Set.range x))).ne'
      (Module.finrank_pos (R := adjoin ℚ (Set.range x)) (M := K)).ne']

/-- The logarithmic form: the absolute logarithmic height is the relative one divided by the
degree. -/
theorem absLogHeight_eq (x : ι → K) :
    absLogHeight x = ((finrank ℚ K : ℝ))⁻¹ * Height.logHeight x := by
  rw [absLogHeight, absMulHeight_eq, Real.log_rpow (Height.mulHeight_pos x),
    Height.logHeight_eq_log_mulHeight]

end NumberFieldBase

/-!
### Invariance under an embedding

The absolute height is attached to the algebraic numbers themselves: an embedding of fields of
characteristic zero leaves it unchanged. This is what makes a value computed over `ℚ` readable
inside `ℝ` or `ℂ`, where `absMulHeight_eq` does not apply because the ambient field is not a
number field.
-/

section Comp

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {ι : Type*} [Finite ι]

/-- **The absolute height is invariant under an embedding.** The height of `x` is a property of
the algebraic numbers `x i`, not of the field they are read in. -/
theorem absMulHeight_comp (f : K →ₐ[ℚ] L) (x : ι → K) :
    absMulHeight (f ∘ x) = absMulHeight x := by
  by_cases hx : ∀ i, IsIntegral ℚ (x i)
  · have hfx : ∀ i, IsIntegral ℚ ((f ∘ x) i) := fun i ↦ (hx i).map f
    have := numberField_adjoin_range hx
    have := numberField_adjoin_range hfx
    have hmap : (adjoin ℚ (Set.range x)).map f = adjoin ℚ (Set.range (f ∘ x)) := by
      rw [adjoin_map, Set.range_comp]
    let e : adjoin ℚ (Set.range x) ≃ₐ[ℚ] adjoin ℚ (Set.range (f ∘ x)) :=
      ((adjoin ℚ (Set.range x)).equivMap f).trans (equivOfEq hmap)
    have hcomp : (e.toRingEquiv : _ → _) ∘
        (fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))
        = fun i ↦ (⟨(f ∘ x) i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range (f ∘ x))) := by
      funext i
      exact Subtype.ext rfl
    rw [absMulHeight_def hfx, absMulHeight_def hx, ← hcomp, mulHeight_comp_ringEquiv,
      e.toLinearEquiv.finrank_eq]
  · rw [absMulHeight_eq_one_of_not_isIntegral hx, absMulHeight_eq_one_of_not_isIntegral]
    intro h
    exact hx fun i ↦
      ((isAlgebraic_algHom_iff f f.injective).mp (h i).isAlgebraic).isIntegral

/-- The logarithmic form of `NumberField.absMulHeight_comp`. -/
theorem absLogHeight_comp (f : K →ₐ[ℚ] L) (x : ι → K) :
    absLogHeight (f ∘ x) = absLogHeight x :=
  congrArg Real.log (absMulHeight_comp f x)

end Comp

/-!
### The absolute Arakelov height is invariant under an embedding

The Arakelov normalization has no absolute form of its own in this development — it is written
`arakelovMulHeight x ^ (finrank ℚ K : ℝ)⁻¹` wherever it is needed — so the statement is that that
expression does not change along a homomorphism of number fields. It is
`NumberField.arakelovMulHeight_pow_finrank` of Layer 0.3 read through the degree, and it is what
lets a conjugate of a tuple be compared with the tuple itself.
-/

section ArakelovComp

variable {F L : Type*} [Field F] [NumberField F] [Field L] [NumberField L]
variable {κ : Type*} [Fintype κ]

/-- **The absolute Arakelov height is invariant under an embedding of number fields.** Every ring
homomorphism between fields of characteristic zero is a `ℚ`-algebra map, so no compatibility
hypothesis is needed; the degree of the extension it exhibits is exactly what the normalizing
exponent divides out. -/
theorem arakelovMulHeight_rpow_comp (f : F →+* L) (x : κ → F) :
    arakelovMulHeight (f ∘ x) ^ ((finrank ℚ L : ℝ))⁻¹
      = arakelovMulHeight x ^ ((finrank ℚ F : ℝ))⁻¹ := by
  let : Algebra F L := f.toAlgebra
  have : IsScalarTower ℚ F L :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Module.Finite F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have hmul : finrank ℚ F * finrank F L = finrank ℚ L := Module.finrank_mul_finrank ℚ F L
  have hkey : arakelovMulHeight x ^ finrank F L = arakelovMulHeight (f ∘ x) := by
    simpa [RingHom.algebraMap_toAlgebra] using
      arakelovMulHeight_pow_finrank (K := F) (L := L) x
  rw [← hkey, ← hmul, rpow_inv_natCast_mul (arakelovMulHeight_pos x).le
    (Module.finrank_pos (R := ℚ) (M := F)).ne' (Module.finrank_pos (R := F) (M := L)).ne']

end ArakelovComp

/-!
### Basic API, the affine case, and scaling
-/

section Basic

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Finite ι]

lemma one_le_absMulHeight (x : ι → K) : 1 ≤ absMulHeight x := by
  by_cases hx : ∀ i, IsIntegral ℚ (x i)
  · have := numberField_adjoin_range hx
    rw [absMulHeight_def hx]
    exact Real.one_le_rpow (Height.one_le_mulHeight _) (by positivity)
  · rw [absMulHeight_eq_one_of_not_isIntegral hx]

lemma absMulHeight_pos (x : ι → K) : 0 < absMulHeight x :=
  zero_lt_one.trans_le <| one_le_absMulHeight x

lemma absMulHeight_ne_zero (x : ι → K) : absMulHeight x ≠ 0 :=
  (absMulHeight_pos x).ne'

lemma absLogHeight_nonneg (x : ι → K) : 0 ≤ absLogHeight x :=
  Real.log_nonneg <| one_le_absMulHeight x
/-- On a subsingleton index type every tuple has absolute height `1`: the height is computed in
the field the single coordinate generates, where `Height.mulHeight_eq_one_of_subsingleton` is the
product formula. -/
@[simp]
lemma absMulHeight_eq_one_of_subsingleton [Subsingleton ι] (x : ι → K) : absMulHeight x = 1 := by
  by_cases hx : ∀ i, IsIntegral ℚ (x i)
  · have := numberField_adjoin_range hx
    rw [absMulHeight_def hx, Height.mulHeight_eq_one_of_subsingleton, Real.one_rpow]
  · rw [absMulHeight_eq_one_of_not_isIntegral hx]

@[simp]
lemma absLogHeight_eq_zero_of_subsingleton [Subsingleton ι] (x : ι → K) : absLogHeight x = 0 := by
  simp [absLogHeight_eq_log_absMulHeight]

/-- **The absolute height does not increase under reindexing.** Dropping or repeating coordinates
of an algebraic tuple cannot raise its height; this is `Height.mulHeight_comp_le` read in the
field the coordinates generate.

⚠ The algebraicity hypothesis is not decorative. Without it the statement is false: if some
coordinate of `x` is transcendental then `absMulHeight x` is the junk value `1`, while `x ∘ f`
may omit that coordinate and have a larger height. -/
theorem absMulHeight_comp_le {ι' : Type*} [Finite ι'] (f : ι → ι') {x : ι' → K}
    (hx : ∀ i, IsIntegral ℚ (x i)) : absMulHeight (x ∘ f) ≤ absMulHeight x := by
  have := numberField_adjoin_range hx
  have hmem : ∀ i, x i ∈ adjoin ℚ (Set.range x) := fun i ↦ subset_adjoin ℚ _ ⟨i, rfl⟩
  rw [absMulHeight_eq_of_mem hmem, absMulHeight_eq_of_mem (x := x ∘ f) fun i ↦ hmem (f i)]
  exact Real.rpow_le_rpow (Height.mulHeight_pos _).le
    (Height.mulHeight_comp_le f fun i ↦ (⟨x i, hmem i⟩ : adjoin ℚ (Set.range x)))
    (by positivity)

/-- The logarithmic form of `NumberField.absMulHeight_comp_le`. -/
theorem absLogHeight_comp_le {ι' : Type*} [Finite ι'] (f : ι → ι') {x : ι' → K}
    (hx : ∀ i, IsIntegral ℚ (x i)) : absLogHeight (x ∘ f) ≤ absLogHeight x :=
  Real.log_le_log (absMulHeight_pos _) (absMulHeight_comp_le f hx)
/-- **The absolute height is invariant under re-indexing.** Unlike
`NumberField.absMulHeight_comp_le`, of which it is the two-sided form, this needs no algebraicity
hypothesis: an equivalence permutes the transcendental coordinates rather than dropping them, so
the two sides take the junk value together. -/
theorem absMulHeight_comp_equiv {ι' : Type*} [Finite ι'] (e : ι ≃ ι') (x : ι' → K) :
    absMulHeight (x ∘ e) = absMulHeight x := by
  by_cases hx : ∀ i, IsIntegral ℚ (x i)
  · refine le_antisymm (absMulHeight_comp_le e hx) ?_
    have hcomp : (x ∘ e) ∘ e.symm = x := by
      funext i
      simp
    simpa [hcomp] using absMulHeight_comp_le e.symm (x := x ∘ e) fun i ↦ hx (e i)
  · rw [absMulHeight_eq_one_of_not_isIntegral hx,
      absMulHeight_eq_one_of_not_isIntegral fun h ↦ hx fun i ↦ by simpa using h (e.symm i)]

/-- The logarithmic form of `NumberField.absMulHeight_comp_equiv`. -/
theorem absLogHeight_comp_equiv {ι' : Type*} [Finite ι'] (e : ι ≃ ι') (x : ι' → K) :
    absLogHeight (x ∘ e) = absLogHeight x :=
  congrArg Real.log (absMulHeight_comp_equiv e x)

/-- **The absolute height of a coordinatewise power.** Raising every coordinate of an algebraic
tuple to the `n`-th power raises the height to the `n`-th power. This is `Height.mulHeight_pow`
read in the field the coordinates generate, which the power does not enlarge, so the normalizing
exponent is the same on both sides. -/
theorem absMulHeight_pow {x : ι → K} (hx : ∀ i, IsIntegral ℚ (x i)) (n : ℕ) :
    absMulHeight (x ^ n) = absMulHeight x ^ n := by
  have hmem : ∀ i, x i ∈ adjoin ℚ (Set.range x) := fun i ↦ subset_adjoin ℚ _ ⟨i, rfl⟩
  have hmem' : ∀ i, (x ^ n) i ∈ adjoin ℚ (Set.range x) := fun i ↦ pow_mem (hmem i) n
  have := numberField_adjoin_range hx
  rw [absMulHeight_eq_of_mem hmem, absMulHeight_eq_of_mem hmem',
    show (fun i ↦ (⟨(x ^ n) i, hmem' i⟩ : adjoin ℚ (Set.range x)))
      = (fun i ↦ (⟨x i, hmem i⟩ : adjoin ℚ (Set.range x))) ^ n from funext fun i ↦ Subtype.ext rfl,
    Height.mulHeight_pow, Real.rpow_pow_comm (Height.mulHeight_pos _).le]

/-- The logarithmic form of `NumberField.absMulHeight_pow`. -/
theorem absLogHeight_pow {x : ι → K} (hx : ∀ i, IsIntegral ℚ (x i)) (n : ℕ) :
    absLogHeight (x ^ n) = n * absLogHeight x := by
  rw [absLogHeight, absMulHeight_pow hx, Real.log_pow, absLogHeight]

open scoped Classical in
/-- **The tuple definition extends Mathlib's one-variable one.** Both sides take the junk value
`1` when `x` is not algebraic. -/
theorem absMulHeight_eq_absMulHeight₁ (x : K) : absMulHeight ![x, 1] = absMulHeight₁ x := by
  by_cases hx : IsIntegral ℚ x
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
    have : NumberField ℚ⟮x⟯ := {}
    have hmem : ∀ i, (![x, 1] : Fin 2 → K) i ∈ ℚ⟮x⟯ := by
      intro i
      fin_cases i
      · exact mem_adjoin_simple_self ℚ x
      · exact one_mem _
    have heq : (fun i ↦ (⟨(![x, 1] : Fin 2 → K) i, hmem i⟩ : ℚ⟮x⟯))
        = ![AdjoinSimple.gen ℚ x, 1] := by
      funext i
      fin_cases i <;> exact Subtype.ext rfl
    rw [absMulHeight_eq_of_mem hmem, heq, absMulHeight₁, dite_eq_left_of_eq_true (eq_true hx),
      Height.mulHeight₁_eq_mulHeight]
  · have hne : ¬ ∀ i, IsIntegral ℚ ((![x, 1] : Fin 2 → K) i) := fun h ↦ hx (by simpa using h 0)
    rw [absMulHeight_eq_one_of_not_isIntegral hne, absMulHeight₁,
      dite_eq_right_of_eq_false (eq_false hx)]

/-- The logarithmic form of `NumberField.absMulHeight_eq_absMulHeight₁`. -/
theorem absLogHeight_eq_absLogHeight₁ (x : K) : absLogHeight ![x, 1] = absLogHeight₁ x :=
  congrArg Real.log (absMulHeight_eq_absMulHeight₁ x)

/-- Mathlib's absolute height of an element is at least `1`, the junk value included. -/
lemma one_le_absMulHeight₁ (x : K) : 1 ≤ absMulHeight₁ x :=
  absMulHeight_eq_absMulHeight₁ x ▸ one_le_absMulHeight ![x, 1]

/-- The logarithmic form of `NumberField.one_le_absMulHeight₁`. -/
lemma absLogHeight₁_nonneg (x : K) : 0 ≤ absLogHeight₁ x :=
  Real.log_nonneg (one_le_absMulHeight₁ x)

/-- **Mathlib's absolute height of a power**: the one-variable form of
`NumberField.absMulHeight_pow`. It is what makes the easy half of Kronecker's theorem immediate —
a root of unity has a power of height `1`, hence height `1`. -/
theorem absMulHeight₁_pow {x : K} (hx : IsIntegral ℚ x) (n : ℕ) :
    absMulHeight₁ (x ^ n) = absMulHeight₁ x ^ n := by
  rw [← absMulHeight_eq_absMulHeight₁, ← absMulHeight_eq_absMulHeight₁,
    show (![x ^ n, 1] : Fin 2 → K) = ![x, 1] ^ n from by funext i; fin_cases i <;> simp,
    absMulHeight_pow (fun i ↦ by fin_cases i; exacts [hx, isIntegral_one])]

/-- The logarithmic form of `NumberField.absMulHeight₁_pow`. -/
theorem absLogHeight₁_pow {x : K} (hx : IsIntegral ℚ x) (n : ℕ) :
    absLogHeight₁ (x ^ n) = n * absLogHeight₁ x := by
  rw [absLogHeight₁, absMulHeight₁_pow hx, Real.log_pow, absLogHeight₁]

/-- **Zero has absolute height `1`**, the value Mathlib's `Height.mulHeight₁_zero` gives for the
relative height. Both this and `NumberField.absMulHeight₁_one` come from `absMulHeight₁_pow`:
`0` and `1` are the idempotents of `K`, and a real number at least `1` that is its own square
is `1`. -/
lemma absMulHeight₁_zero : absMulHeight₁ (0 : K) = 1 := by
  have ha : (0 : ℝ) < absMulHeight₁ (0 : K) := zero_lt_one.trans_le (one_le_absMulHeight₁ _)
  have h := absMulHeight₁_pow (isIntegral_zero (R := ℚ) (B := K)) 2
  rw [zero_pow two_ne_zero, pow_two] at h
  exact (mul_left_cancel₀ ha.ne' ((mul_one _).trans h)).symm

/-- The logarithmic form of `NumberField.absMulHeight₁_zero`. -/
lemma absLogHeight₁_zero : absLogHeight₁ (0 : K) = 0 := by
  rw [absLogHeight₁, absMulHeight₁_zero, Real.log_one]

/-- **One has absolute height `1`**; see `NumberField.absMulHeight₁_zero`. -/
lemma absMulHeight₁_one : absMulHeight₁ (1 : K) = 1 := by
  have ha : (0 : ℝ) < absMulHeight₁ (1 : K) := zero_lt_one.trans_le (one_le_absMulHeight₁ _)
  have h := absMulHeight₁_pow (isIntegral_one (R := ℚ) (B := K)) 2
  rw [one_pow, pow_two] at h
  exact (mul_left_cancel₀ ha.ne' ((mul_one _).trans h)).symm

/-- The logarithmic form of `NumberField.absMulHeight₁_one`. -/
lemma absLogHeight₁_one : absLogHeight₁ (1 : K) = 0 := by
  rw [absLogHeight₁, absMulHeight₁_one, Real.log_one]

/-- **In an affine chart, every coordinate has absolute height at most that of the tuple.** A
tuple with a coordinate equal to `1` is the affine normalization of the projective point it
represents, and this is the bound its coordinates then satisfy.

It is the absolute counterpart of `Height.mulHeight₁_div_le_mulHeight`, and the one arithmetic
step in Northcott's theorem on projective space. -/
theorem absMulHeight₁_le_absMulHeight {x : ι → K} (hx : ∀ i, IsIntegral ℚ (x i)) {j : ι}
    (hj : x j = 1) (i : ι) : absMulHeight₁ (x i) ≤ absMulHeight x := by
  rw [← absMulHeight_eq_absMulHeight₁, show ![x i, 1] = x ∘ ![i, j] from by
    funext k; fin_cases k <;> simp [hj]]
  exact absMulHeight_comp_le _ hx

/-- The logarithmic form of `NumberField.absMulHeight₁_le_absMulHeight`. -/
theorem absLogHeight₁_le_absLogHeight {x : ι → K} (hx : ∀ i, IsIntegral ℚ (x i)) {j : ι}
    (hj : x j = 1) (i : ι) : absLogHeight₁ (x i) ≤ absLogHeight x :=
  Real.log_le_log (zero_lt_one.trans_le (one_le_absMulHeight₁ (x i)))
    (absMulHeight₁_le_absMulHeight hx hj i)

/-- **Mathlib's absolute height of an element is invariant under an embedding.** This is the
one-variable form of `NumberField.absMulHeight_comp`, obtained from it through
`absMulHeight_eq_absMulHeight₁`; it is the statement that an algebraic number and each of its
conjugates have the same absolute height. -/
theorem absMulHeight₁_comp {L : Type*} [Field L] [CharZero L] (f : K →ₐ[ℚ] L) (x : K) :
    absMulHeight₁ (f x) = absMulHeight₁ x := by
  rw [← absMulHeight_eq_absMulHeight₁, ← absMulHeight_eq_absMulHeight₁,
    show ![f x, 1] = ⇑f ∘ ![x, 1] from by funext i; fin_cases i <;> simp, absMulHeight_comp]

/-- The logarithmic form of `NumberField.absMulHeight₁_comp`. -/
theorem absLogHeight₁_comp {L : Type*} [Field L] [CharZero L] (f : K →ₐ[ℚ] L) (x : K) :
    absLogHeight₁ (f x) = absLogHeight₁ x :=
  congrArg Real.log (absMulHeight₁_comp f x)

/-- **Scaling invariance, for an algebraic scalar.** ⚠ The algebraicity hypothesis is not
decorative: for `c` transcendental and `x` a nonzero algebraic tuple, `c • x` has a transcendental
coordinate and `absMulHeight (c • x)` is the junk value `1`. See the examples at the end of the
file. -/
theorem absMulHeight_smul_eq (x : ι → K) {c : K} (hc : c ≠ 0) (hc' : IsAlgebraic ℚ c) :
    absMulHeight (c • x) = absMulHeight x := by
  by_cases hx : ∀ i, IsIntegral ℚ (x i)
  · have hfin : (insert c (Set.range x)).Finite := (Set.finite_range x).insert c
    have := hfin.to_subtype
    have hfd : FiniteDimensional ℚ (adjoin ℚ (insert c (Set.range x))) :=
      finiteDimensional_adjoin fun y hy ↦ by
        rcases hy with rfl | ⟨i, rfl⟩
        · exact hc'.isIntegral
        · exact hx i
    have : NumberField (adjoin ℚ (insert c (Set.range x))) := {}
    have hcE : c ∈ adjoin ℚ (insert c (Set.range x)) := subset_adjoin ℚ _ (Set.mem_insert _ _)
    have hxE : ∀ i, x i ∈ adjoin ℚ (insert c (Set.range x)) := fun i ↦
      subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    have hcxE : ∀ i, (c • x) i ∈ adjoin ℚ (insert c (Set.range x)) := fun i ↦ mul_mem hcE (hxE i)
    have hsmul : (fun i ↦ (⟨(c • x) i, hcxE i⟩ : adjoin ℚ (insert c (Set.range x))))
        = (⟨c, hcE⟩ : adjoin ℚ (insert c (Set.range x))) •
          fun i ↦ (⟨x i, hxE i⟩ : adjoin ℚ (insert c (Set.range x))) := by
      funext i
      exact Subtype.ext rfl
    rw [absMulHeight_eq_of_mem hcxE, absMulHeight_eq_of_mem hxE, hsmul,
      Height.mulHeight_smul_eq_mulHeight _ (fun h ↦ hc (congrArg Subtype.val h))]
  · rw [absMulHeight_eq_one_of_not_isIntegral hx, absMulHeight_eq_one_of_not_isIntegral]
    intro h
    refine hx fun i ↦ ?_
    have hxi : x i = c⁻¹ * (c * x i) := by field_simp
    rw [hxi]
    exact hc'.inv.isIntegral.mul (h i)

/-- The logarithmic form of `NumberField.absMulHeight_smul_eq`. -/
theorem absLogHeight_smul_eq (x : ι → K) {c : K} (hc : c ≠ 0) (hc' : IsAlgebraic ℚ c) :
    absLogHeight (c • x) = absLogHeight x :=
  congrArg Real.log (absMulHeight_smul_eq x hc hc')

end Basic

end NumberField

/-!
### The descent to projective space

Scaling invariance makes the absolute height a well-defined function on
`Projectivization K (ι → K)` — but only over a field all of whose elements are algebraic, since
that is where `NumberField.absMulHeight_smul_eq` applies to every scalar.
-/

namespace Projectivization

open NumberField Real

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {ι : Type*} [Finite ι]

private lemma absMulHeight_aux (a b : { v : ι → K // v ≠ 0 }) (t : K) (h : a.val = t • b.val) :
    NumberField.absMulHeight a.val = NumberField.absMulHeight b.val :=
  have ht : t ≠ 0 := by
    contrapose! h
    simpa [h] using a.prop
  h ▸ absMulHeight_smul_eq _ ht (Algebra.IsAlgebraic.isAlgebraic t)

private lemma absLogHeight_aux (a b : { v : ι → K // v ≠ 0 }) (t : K) (h : a.val = t • b.val) :
    NumberField.absLogHeight a.val = NumberField.absLogHeight b.val := by
  simp only [absLogHeight_eq_log_absMulHeight, absMulHeight_aux a b t h]

-- We do not expose the bodies of these definitions so that we can keep the "_aux" lemmas
-- above private.

/-- The absolute multiplicative height of a point of projective space over a field of algebraic
numbers. -/
noncomputable def absMulHeight (x : Projectivization K (ι → K)) : ℝ :=
  x.lift (fun r ↦ NumberField.absMulHeight r.val) absMulHeight_aux

/-- The absolute logarithmic height of a point of projective space over a field of algebraic
numbers. -/
noncomputable def absLogHeight (x : Projectivization K (ι → K)) : ℝ :=
  x.lift (fun r ↦ NumberField.absLogHeight r.val) absLogHeight_aux

lemma absMulHeight_mk {x : ι → K} (hx : x ≠ 0) :
    absMulHeight (mk K x hx) = NumberField.absMulHeight x := by
  rfl

lemma absLogHeight_mk {x : ι → K} (hx : x ≠ 0) :
    absLogHeight (mk K x hx) = NumberField.absLogHeight x := by
  rfl

lemma absLogHeight_eq_log_absMulHeight (x : Projectivization K (ι → K)) :
    absLogHeight x = log (absMulHeight x) := by
  rw [← x.mk_rep, absMulHeight_mk, absLogHeight_mk,
    NumberField.absLogHeight_eq_log_absMulHeight]

lemma one_le_absMulHeight (x : Projectivization K (ι → K)) : 1 ≤ absMulHeight x := by
  rw [← x.mk_rep, absMulHeight_mk]
  exact NumberField.one_le_absMulHeight _

lemma absMulHeight_pos (x : Projectivization K (ι → K)) : 0 < absMulHeight x :=
  zero_lt_one.trans_le <| one_le_absMulHeight x

lemma absMulHeight_ne_zero (x : Projectivization K (ι → K)) : absMulHeight x ≠ 0 :=
  (absMulHeight_pos x).ne'

lemma absLogHeight_nonneg (x : Projectivization K (ι → K)) : 0 ≤ absLogHeight x := by
  rw [absLogHeight_eq_log_absMulHeight]
  exact log_nonneg x.one_le_absMulHeight
/-- On a subsingleton index type every point of projective space has absolute height `1`;
the projective form of `NumberField.absMulHeight_eq_one_of_subsingleton`. -/
@[simp]
lemma absMulHeight_eq_one_of_subsingleton [Subsingleton ι] (x : Projectivization K (ι → K)) :
    absMulHeight x = 1 := by
  rw [← x.mk_rep, absMulHeight_mk]
  exact NumberField.absMulHeight_eq_one_of_subsingleton _

@[simp]
lemma absLogHeight_eq_zero_of_subsingleton [Subsingleton ι] (x : Projectivization K (ι → K)) :
    absLogHeight x = 0 := by
  simp [absLogHeight_eq_log_absMulHeight]

/-- Over a number field the projective absolute height is the projective relative height
normalized by the degree, as it is for tuples. -/
lemma absMulHeight_eq [NumberField K] (x : Projectivization K (ι → K)) :
    absMulHeight x = Projectivization.mulHeight x ^ ((Module.finrank ℚ K : ℝ))⁻¹ := by
  rw [← x.mk_rep, absMulHeight_mk, mulHeight_mk, NumberField.absMulHeight_eq]

end Projectivization

/-!
### `positivity` extensions

The absolute heights are positive (multiplicative) resp. nonnegative (logarithmic), exactly as
their relative counterparts in `Mathlib.NumberTheory.Height.Basic`.
-/

namespace Mathlib.Meta.Positivity

open Lean.Meta Qq

/-- Extension for the `positivity` tactic: `NumberField.absMulHeight` is always positive. -/
@[positivity NumberField.absMulHeight _]
meta def evalAbsMulHeight : PositivityExt where eval {u α} _ pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@NumberField.absMulHeight $K $KF $KCZ $ι $ιF $a) =>
    assertInstancesCommute
    pure (.positive q(NumberField.absMulHeight_pos $a))
  | _, _, _ => throwError "not NumberField.absMulHeight"

/-- Extension for the `positivity` tactic: `NumberField.absLogHeight` is always nonnegative. -/
@[positivity NumberField.absLogHeight _]
meta def evalAbsLogHeight : PositivityExt where eval {u α} _ pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@NumberField.absLogHeight $K $KF $KCZ $ι $ιF $a) =>
    assertInstancesCommute
    pure (.nonnegative q(NumberField.absLogHeight_nonneg $a))
  | _, _, _ => throwError "not NumberField.absLogHeight"

/-- Extension for the `positivity` tactic: `Projectivization.absMulHeight` is always positive. -/
@[positivity Projectivization.absMulHeight _]
meta def evalProjAbsMulHeight : PositivityExt where eval {u α} _ pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@Projectivization.absMulHeight $K $KF $KCZ $KA $ι $ιF $a) =>
    assertInstancesCommute
    pure (.positive q(Projectivization.absMulHeight_pos $a))
  | _, _, _ => throwError "not Projectivization.absMulHeight"

/-- Extension for the `positivity` tactic: `Projectivization.absLogHeight` is always
nonnegative. -/
@[positivity Projectivization.absLogHeight _]
meta def evalProjAbsLogHeight : PositivityExt where eval {u α} _ pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@Projectivization.absLogHeight $K $KF $KCZ $KA $ι $ιF $a) =>
    assertInstancesCommute
    pure (.nonnegative q(Projectivization.absLogHeight_nonneg $a))
  | _, _, _ => throwError "not Projectivization.absLogHeight"

end Mathlib.Meta.Positivity

/-!
### Worked examples

The layer's acceptance test is that one number has one absolute height, whichever field it is
read in; the rejection test is that the scaling invariance really does need its algebraicity
hypothesis.
-/

namespace NumberField

section Examples

open Function IntermediateField Module

/-- Over `ℚ` the absolute height is the relative one, the degree being `1`. The values below
consume it. -/
private lemma absMulHeight_rat {ι : Type*} [Finite ι] (x : ι → ℚ) :
    absMulHeight x = Height.mulHeight x := by
  rw [absMulHeight_eq, Module.finrank_self, Nat.cast_one, inv_one, Real.rpow_one]

/-- `H(3/4) = 4`, from Mathlib's `Rat.mulHeight₁_eq_max`. A definition that does not give `4` here
has the numerator and the denominator confused. -/
private lemma absMulHeight_fin_two_rat : absMulHeight ![(3 / 4 : ℚ), 1] = 4 := by
  rw [absMulHeight_rat, ← Height.mulHeight₁_eq_mulHeight, Rat.mulHeight₁_eq_max]
  norm_num

/-- **Acceptance test.** The same rational tuple has the same absolute height over `ℚ` and over
any number field containing it: this is Layer 0.3's `mulHeight_pow_finrank` and the normalizing
exponent cancelling. -/
example {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι] (x : ι → ℚ) :
    absMulHeight (algebraMap ℚ K ∘ x) = absMulHeight x :=
  absMulHeight_comp (Algebra.ofId ℚ K) x

/-- The same number in `ℝ`, where `absMulHeight_eq` does not apply because `ℝ` is not a number
field: `absMulHeight_comp` is what carries the value across. The rejection test below consumes it
as a value. -/
private lemma absMulHeight_fin_two_real : absMulHeight ![(3 / 4 : ℝ), 1] = 4 := by
  rw [show ![(3 / 4 : ℝ), 1] = ⇑(Algebra.ofId ℚ ℝ) ∘ ![(3 / 4 : ℚ), 1] from by
    funext i
    fin_cases i <;> simp, absMulHeight_comp, absMulHeight_fin_two_rat]

/-- **Rejection test.** Scaling invariance fails for a transcendental scalar: `c • ![3/4, 1]` has
transcendental coordinates, so its absolute height is the junk value `1`, while the height of
`![3/4, 1]` is `4`. A statement of `absMulHeight_smul_eq` without the algebraicity hypothesis is
refuted here, and with it the descent to `Projectivization K (ι → K)` over a general field of
characteristic zero. -/
example {c : ℝ} (hc : Transcendental ℚ c) :
    absMulHeight (c • ![(3 / 4 : ℝ), 1]) ≠ absMulHeight ![(3 / 4 : ℝ), 1] := by
  have hjunk : absMulHeight (c • ![(3 / 4 : ℝ), 1]) = 1 := by
    refine absMulHeight_eq_one_of_not_isIntegral fun h ↦ hc ?_
    have h1 : IsIntegral ℚ (c * 1) := h 1
    rw [mul_one] at h1
    exact h1.isAlgebraic
  rw [hjunk, absMulHeight_fin_two_real]
  norm_num

end Examples

end NumberField

end

end Upstream7
