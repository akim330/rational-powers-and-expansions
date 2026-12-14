import Proofs.NumberTheory.SubspaceMinima
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.Order.Northcott

/-!
Standalone adaptation for Lean 4.36.0 of selected proofs from
rwst/Subspace-Theorems at e345643c2531c6902c38d316c3490f5b55b182cc.
Original authors and licenses are indicated at each source boundary.
Changes include regrouping imports and delimiting module scopes.
-/

-- Upstream file DiophantineApproximation/SIntegerApproximation.lean
section Upstream98
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.






/-!
# Simultaneous approximation by `S`-integers

For a number field `K` and a finite set `Sfin` of finite places, every family of targets
`γ v ∈ K`, one at each infinite place and at each place of `Sfin`, is approximated by one
`Sfin`-integer `ξ`: `v (ξ + γ v) ≤ 1` at every place of `Sfin` and `w (ξ + γ w) ≤ A` at every
infinite place, with `A` depending only on `K`. This is the arithmetic input of Evertse's lemma
(`EvertseLemma.lean`), where the targets are the coefficients of the book's (7.40).

The finite conditions are met one place at a time and summed: at `v₀` the element
`-γ s a ∑_{i < N} p ^ i` has the pole of `-γ` and nothing else, where `s` is an algebraic integer
that is a unit at `v₀` and cancels the poles of `γ` elsewhere, and `a s + p = 1` with `p` in the
prime of `v₀`, so that `1 - s a ∑_{i < N} p ^ i = p ^ N`. An algebraic integer then translates the
result into a fundamental domain of `𝓞 K` in the mixed space, which moves nothing at the finite
places.

## Main results

* `NumberField.FinitePlace.exists_apply_add_le_one`: the principal part at one finite place — for
  `γ ∈ K` and a finite place `v₀`, an element `ξ` integral away from `v₀` with `v₀ (ξ + γ) ≤ 1`.
* `NumberField.FinitePlace.exists_forall_apply_add_le_one`: the same at every place of `Sfin` at
  once, `ξ` integral away from `Sfin`.
* `NumberField.exists_integer_forall_infinitePlace_add_le`: an algebraic integer moves any targets
  at the infinite places into a ball of radius `A`, depending only on `K`.
* `NumberField.exists_forall_apply_add_le`: **simultaneous approximation by `Sfin`-integers**,
  both at once.

## Implementation notes

⚠ **No completion appears.** Bombieri–Gubler take the targets in the completions `K_v` and use
that the `S`-integers are a lattice in `∏_{v ∈ S} K_v`. The targets of Evertse's lemma lie in `K`
once the forms have coefficients in `K`, and for targets in `K` the finite places need no
topology: the principal part at `v₀` is written down, from prime avoidance at finitely many
places (`NumberField.FinitePlace.exists_apply_eq_one_forall_apply_le`) and one geometric sum.

⚠ **The constant is exact at the finite places and depends only on `K` at the infinite ones.**
The book first obtains `|ξ + γ_v|_v ≤ A_v` at every place of `S` and then rescales by an
`S`-integer small at the finite places to make `A_v = 1` there. Here the finite conditions are met
with `1` directly, and the translation by `𝓞 K` that handles the infinite places does not disturb
them. So `A` is the sum of the norms of the embedded integral basis, and depends on neither
`Sfin` nor the targets.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
the proof of Lemma 7.5.29.

This is Layer 4.4 (infrastructure) of the `DiophantineApproximation` roadmap.
-/

section

open NumberField.mixedEmbedding

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

namespace FinitePlace

/-- **The principal part at one finite place**: for `γ ∈ K` there is an element `ξ`, integral at
every finite place other than `v₀`, with `v₀ (ξ + γ) ≤ 1`. -/
theorem exists_apply_add_le_one (v₀ : FinitePlace K) (γ : K) :
    ∃ ξ : K, v₀ (ξ + γ) ≤ 1 ∧ ∀ w : FinitePlace K, w ≠ v₀ → w ξ ≤ 1 := by
  classical
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact ⟨0, by simp, fun w _ ↦ by simp⟩
  set T : Finset (FinitePlace K) := (FinitePlace.hasFiniteMulSupport hγ).toFinset.erase v₀
    with hT
  obtain ⟨s, hs₀, hsT⟩ := exists_apply_eq_one_forall_apply_le v₀ T (Finset.notMem_erase v₀ _)
    (ε := fun w ↦ (w γ)⁻¹) fun w _ ↦ inv_pos.2 ((pos_iff).2 hγ)
  have hsnot : s ∉ v₀.maximalIdeal.asIdeal := by
    rw [← FinitePlace.mk_eq_one_iff_notMem, ← apply_eq_mk_maximalIdeal]
    exact hs₀
  obtain ⟨a, p, hp, hap⟩ := v₀.maximalIdeal.isMaximal.exists_inv hsnot
  have hpv : v₀ (p : K) < 1 := by
    rw [apply_eq_mk_maximalIdeal]
    exact (FinitePlace.mk_lt_one_iff_mem _ _).2 hp
  have hγpos : 0 < v₀ γ := (pos_iff).2 hγ
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hγpos) hpv
  set e : 𝓞 K := s * (a * ∑ i ∈ Finset.range N, p ^ i) with he
  have he1 : 1 - e = p ^ N := by
    rw [he, ← mul_assoc, mul_comm s a, show a * s = 1 - p by linear_combination hap,
      mul_neg_geom_sum]
    ring
  refine ⟨-(γ * e), ?_, fun w hw ↦ ?_⟩
  · have : -(γ * (e : K)) + γ = γ * ((p : K) ^ N) := by
      have := congrArg (fun z : 𝓞 K ↦ (z : K)) he1
      push_cast at this
      rw [← this]; ring
    rw [this, map_mul, map_pow]
    calc v₀ γ * v₀ (p : K) ^ N ≤ v₀ γ * (v₀ γ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hγpos.ne'
  · rw [FinitePlace.coe_apply, AbsoluteValue.map_neg, ← FinitePlace.coe_apply, map_mul, he]
    push_cast
    rw [map_mul]
    have hint : w ((a : K) * ∑ i ∈ Finset.range N, (p : K) ^ i) ≤ 1 := by
      have := apply_le_one w (a * ∑ i ∈ Finset.range N, p ^ i)
      push_cast at this
      exact this
    by_cases hwT : w ∈ T
    · have := hsT w hwT
      calc w γ * (w (s : K) * w ((a : K) * ∑ i ∈ Finset.range N, (p : K) ^ i))
          ≤ w γ * ((w γ)⁻¹ * 1) := by gcongr
        _ = 1 := by rw [mul_one, mul_inv_cancel₀ ((pos_iff).2 hγ).ne']
    · have hw1 : w γ = 1 := by
        by_contra h
        exact hwT (Finset.mem_erase.2 ⟨hw, (Set.Finite.mem_toFinset _).2 h⟩)
      rw [hw1, one_mul]
      calc w (s : K) * w ((a : K) * ∑ i ∈ Finset.range N, (p : K) ^ i) ≤ 1 * 1 := by
            gcongr
            exact apply_le_one w s
        _ = 1 := one_mul 1

/-- **Approximation at the places of `Sfin` by `Sfin`-integers**: for targets `γ v ∈ K` there is
an element `ξ`, integral at every finite place outside `Sfin`, with `v (ξ + γ v) ≤ 1` at every
place of `Sfin`. -/
theorem exists_forall_apply_add_le_one (Sfin : Finset (FinitePlace K)) (γ : FinitePlace K → K) :
    ∃ ξ : K, (∀ v : FinitePlace K, v ∉ Sfin → v ξ ≤ 1) ∧ ∀ v ∈ Sfin, v (ξ + γ v) ≤ 1 := by
  classical
  choose ξ hξ using fun v : FinitePlace K ↦ exists_apply_add_le_one v (γ v)
  refine ⟨∑ u ∈ Sfin, ξ u, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · exact apply_sum_le_of_forall_le v zero_le_one fun u hu ↦
      (hξ u).2 v fun h ↦ hv (h ▸ hu)
  · rw [← Finset.add_sum_erase Sfin ξ hv, add_right_comm]
    refine (v.add_le _ _).trans (max_le (hξ v).1 ?_)
    exact apply_sum_le_of_forall_le v zero_le_one fun u hu ↦
      (hξ u).2 v (Finset.ne_of_mem_erase hu).symm

end FinitePlace

namespace mixedEmbedding

open scoped Classical in
/-- The norm at one infinite place is at most the norm, which is their maximum. -/
theorem normAtPlace_le_norm (w : InfinitePlace K) (z : mixedSpace K) :
    normAtPlace w z ≤ ‖z‖ := by
  rw [norm_eq_sup'_normAtPlace]
  exact Finset.le_sup' (fun w ↦ normAtPlace w z) (Finset.mem_univ w)

end mixedEmbedding

/-- **An algebraic integer moves any targets at the infinite places into a ball of radius
`d · reducedBasisBound K`**: the sum of the houses of a reduced integral basis
(`NumberField.exists_basis_house_le`), which bounds a fundamental domain of `𝓞 K` in the mixed
space. -/
theorem exists_integer_forall_infinitePlace_add_le (t : InfinitePlace K → K) :
    ∃ a : 𝓞 K, ∀ w : InfinitePlace K,
      w ((a : K) + t w) ≤ Module.finrank ℚ K * reducedBasisBound K := by
  classical
  obtain ⟨b, hb⟩ := exists_basis_house_le K
  set f : 𝓞 K →ₗ[ℤ] mixedSpace K :=
    ((mixedEmbedding K).comp (algebraMap (𝓞 K) K)).toIntAlgHom.toLinearMap with hf
  have hinj : Function.Injective f := fun x y hxy ↦
    RingOfIntegers.coe_injective (mixedEmbedding_injective K hxy)
  set e : 𝓞 K ≃ₗ[ℤ] mixedEmbedding.integerLattice K := LinearEquiv.ofInjective f hinj
  set P := (b.map e).ofZLatticeBasis ℝ (mixedEmbedding.integerLattice K) with hP
  have hPi : ∀ i, P i = mixedEmbedding K (b i : K) := fun i ↦ by
    rw [hP, Module.Basis.ofZLatticeBasis_apply, Module.Basis.map_apply]
    rfl
  let z : mixedSpace K := (fun w ↦ (mixedEmbedding K (t w.1)).1 w,
    fun w ↦ (mixedEmbedding K (t w.1)).2 w)
  have hfl : (ZSpan.floor P z : mixedSpace K) ∈ mixedEmbedding.integerLattice K := by
    rw [← Module.Basis.ofZLatticeBasis_span ℝ (mixedEmbedding.integerLattice K) (b.map e)]
    exact (ZSpan.floor P z).2
  obtain ⟨a, ha⟩ := hfl
  refine ⟨-a, fun w ↦ ?_⟩
  have hz : normAtPlace w (z - mixedEmbedding K (a : K)) = w ((-a : 𝓞 K) + t w) := by
    have h' : ((-a : 𝓞 K) : K) + t w = t w - a := by push_cast; ring
    rw [h', ← normAtPlace_apply, map_sub (mixedEmbedding K)]
    rcases w.isReal_or_isComplex with hw | hw
    · rw [normAtPlace_apply_of_isReal hw, normAtPlace_apply_of_isReal hw]
      rfl
    · rw [normAtPlace_apply_of_isComplex hw, normAtPlace_apply_of_isComplex hw]
      rfl
  have hfr : z - mixedEmbedding K (a : K) = ZSpan.fract P z := by
    rw [ZSpan.fract_apply, ← ha]
    rfl
  rw [← hz, hfr]
  refine (normAtPlace_le_norm w _).trans ((ZSpan.norm_fract_le _ _).trans ?_)
  calc ∑ i, ‖P i‖ ≤ ∑ _i : Fin (Module.finrank ℚ K), reducedBasisBound K :=
        Finset.sum_le_sum fun i _ ↦ by rw [hPi, norm_mixedEmbedding_eq_house]; exact hb i
    _ = Module.finrank ℚ K * reducedBasisBound K := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Simultaneous approximation by `Sfin`-integers**, stated without completions: for targets
`γ v ∈ K` there is an `Sfin`-integer `ξ` with `v (ξ + γ v) ≤ 1` at every place of `Sfin` and
`w (ξ + γ w) ≤ A` at every infinite place, with `A` depending only on `K`. -/
theorem exists_forall_apply_add_le (Sfin : Finset (FinitePlace K)) (γ : AbsoluteValue K ℝ → K) :
    ∃ ξ : K, (∀ v : FinitePlace K, v ∉ Sfin → v ξ ≤ 1) ∧ (∀ v ∈ Sfin, v (ξ + γ v.1) ≤ 1) ∧
      ∀ w : InfinitePlace K, w (ξ + γ w.1) ≤ Module.finrank ℚ K * reducedBasisBound K := by
  obtain ⟨ξ₀, hξ₀, hξ₀S⟩ := FinitePlace.exists_forall_apply_add_le_one Sfin fun v ↦ γ v.1
  obtain ⟨a, ha⟩ := exists_integer_forall_infinitePlace_add_le fun w ↦ ξ₀ + γ w.1
  refine ⟨ξ₀ + a, fun v hv ↦ ?_, fun v hv ↦ ?_, fun w ↦ ?_⟩
  · exact (v.add_le _ _).trans (max_le (hξ₀ v hv) (FinitePlace.apply_le_one v a))
  · rw [add_right_comm]
    exact (v.add_le _ _).trans (max_le (hξ₀S v hv) (FinitePlace.apply_le_one v a))
  · convert ha w using 2
    ring

end NumberField

end
end Upstream98

-- Upstream file DiophantineApproximation/EvertseLemma.lean
section Upstream99
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/









-- Used only inside proofs.










/-!
# Evertse's lemma

For a number field `K`, a finite set `Sfin` of finite places, linearly independent forms `L v i`
on `Kⁱ` at every infinite place and every place of `Sfin`, and a basis `x 1, …, x (n+1)` of `Kⁱ`
with `v (L v i (x j)) ≤ ν v i * μ v j`, `μ v` nondecreasing, there are vectors

```text
y j = x j + ∑_{l < j} ξ j l • x l,     ξ j l an Sfin-integer,
```

and bijections `π v` from the vectors to the forms with

```text
v (L v (π v i) (y j)) ≤ C ν v (π v i) min (μ v i) (μ v j)    at the infinite places,
v (L v (π v i) (y j)) ≤   ν v (π v i) min (μ v i) (μ v j)    at the places of Sfin,
```

`C` depending only on `K` and `#ι` (Evertse; Bombieri–Gubler, Lemma 7.5.29). It is the step that
replaces Mahler's theorem on compound convex bodies and Davenport's lemma in Schmidt's proof.

The proof is the book's induction, run over any field with a family of absolute values that
admits simultaneous approximation by a subring, `AbsoluteValue.exists_evertse_of_approx`: remove
the last vector, remove the form whose restriction to the span of the others depends on the
remaining forms with the largest coefficient (7.38), apply the induction, and correct the last
vector by an approximation to the solution of the system (7.40). For a number field the
approximation is `NumberField.exists_forall_apply_add_le`, from `SIntegerApproximation.lean`.

## Main results

* `AbsoluteValue.exists_evertse_of_approx`: the lemma for any places admitting simultaneous
  approximation by a subring `R`, with `P` the places carrying a constant and `N` the
  nonarchimedean places carrying none.
* `NumberField.exists_evertse`: **Evertse's lemma** over a number field, with a weight `ν v i` per
  form.
* `NumberField.exists_evertse_unweighted`: the book's statement, `ν = 1`.

## Implementation notes

⚠ **The constant depends on neither the forms nor `Sfin`.** Bombieri–Gubler let `C` depend on
`K`, `S` and the forms. Their proof gives a constant depending on `K` and the dimension only: the
coefficients of (7.38) are at most `1` at every place, and the approximation constant is the
book's `A_v`, which depends on `K` alone once the finite places are handled exactly. This is not
cosmetic: 7.5.30 applies the lemma to the forms `Q ^ (-c v i) L v i`, which change with `Q`, and
needs one `C` for all of them. Here `C` is chosen before the forms, `Sfin` and the vectors.

⚠ **The forms carry weights instead of being rescaled.** Over `K` the forms `Q ^ (-c v i) L v i`
of 7.5.30 do not have coefficients in `K`, and at a finite place `Q ^ (-c v i)` is not a value of
`v` in general. So the lemma takes a positive weight `ν v i` per form, the hypothesis
`v (L v i (x j)) ≤ ν v i * μ v j` and the conclusion with `ν v (π v i)`; the book's statement is
`ν = 1`, and 7.5.30 takes `ν v i = Q ^ c v i`. In the reduction (7.38) the removed form maximizes
`v (α k) * ν v k` rather than `v (α k)`, which is the rescaled choice without the rescaling.

⚠ **The bijections are chosen from the top, the vectors from the bottom.** The form paired with
the last vector is chosen first, from a relation among the restrictions of all the forms to the
span of the other vectors; the vectors are built from the first upwards. The induction removes
the last vector and one form, so after reindexing by `Fin.succAbove` the smaller instance has the
same shape, and the ambient space never changes: the forms stay forms on `E`, and "restricted to
the span" is "independent rows of values on the first `m` vectors".

⚠ **One estimate serves both kinds of place.** The inductive step is proved once, for a place
whose sums of `n` terms are at most `τ n` times a common bound; `τ n = n` at an infinite place and
`τ n = 1` at a finite one, where the constants that appear collapse to `1`.

⚠ **Four acceptance tests, over `ℚ` in two variables with the standard basis.** For the forms
`± (2/5) X₀ + X₁` at `∞` and `μ = (2/5, 1)`, the constant `9/5` suffices, and `1` does not, for
any real `ξ`: the constant at the infinite places is genuinely larger than at the finite ones. For
`X₀ ± ε X₁` and `μ = (1, ε)` decreasing, no constant works for all `ε`: the minima must be sorted.
And at the `2`-adic place, for `4 X₀ + X₁`, `4 X₀ + 3 X₁` and `μ = (1/4, 1)`, no coefficient
integral at `2` works: the lemma produces `Sfin`-integers, not algebraic integers. The book's
`0 < μ v j` is not assumed; nonnegativity follows from the bounds.

⚠ **The approximation lemma is stated without completions.** With coefficients in `K`, the
solutions `γ v j` of (7.40) lie in `K`, so the book's use of `O_S` as a lattice in `∏_{v ∈ S} K_v`
is replaced by `NumberField.exists_forall_apply_add_le`, which is about `K` alone.

## References

J.-H. Evertse, *An improvement of the quantitative subspace theorem*, Compositio Math. **101**
(1996), 225–311.
E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
7.5.27–7.5.29.

This is Layer 4.4 of the `DiophantineApproximation` roadmap.
-/

section

open Module

section Core

variable {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E]

/-- **The constant of Evertse's lemma**, by the recursion of its proof: `1` for no vectors, and
`max C (max (m C) (max (m A C) (2 max 1 (m (2 max (m A C) 1)))))` for `m + 1` vectors, where `C`
is the constant for `m` and `A` the radius of simultaneous approximation. -/
noncomputable def evertseConst (A : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => max (evertseConst A m) (max (m * evertseConst A m) (max (m * A * evertseConst A m)
      (2 * max 1 (m * (2 * max (m * A * evertseConst A m) 1)))))

/-- The constant of Evertse's lemma is at least `1`. -/
theorem one_le_evertseConst (A : ℝ) (m : ℕ) : 1 ≤ evertseConst A m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact ih.trans (le_max_left _ _)

namespace AbsoluteValue

/-- A sum of `n` terms is at most `n` times a common bound. -/
private theorem apply_sum_fin_le_mul (v : AbsoluteValue K ℝ) {n : ℕ} (f : Fin n → K) {b : ℝ}
    (h : ∀ i, v (f i) ≤ b) : v (∑ i, f i) ≤ n * b := by
  calc v (∑ i, f i) ≤ ∑ i, v (f i) := v.sum_le _ _
    _ ≤ ∑ _i : Fin n, b := Finset.sum_le_sum fun i _ ↦ h i
    _ = n * b := by simp

/-- A nonarchimedean sum is at most a common nonnegative bound. -/
private theorem apply_sum_fin_le_of_isNonarchimedean {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v)
    {n : ℕ} (f : Fin n → K) {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, v (f i) ≤ b) :
    v (∑ i, f i) ≤ b :=
  Finset.sum_induction f (fun y ↦ v y ≤ b) (fun a c ha hc ↦ (hv a c).trans (max_le ha hc))
    (by simpa using hb) fun i _ ↦ h i

/-- **The reduction at one place** (the book's (7.38)): of `m + 1` independent rows, restricted to
their first `m` coordinates, one — `k₀`, chosen to maximize `v (α k) * ν k` over a relation `α` —
is a combination of the others with coefficients `β i`, `v (β i) * ν i ≤ ν k₀`, and the others
stay independent. -/
private theorem exists_reduction {m : ℕ} (v : AbsoluteValue K ℝ) {a : Fin (m + 1) → Fin (m + 1) → K}
    (ha : LinearIndependent K a) {ν : Fin (m + 1) → ℝ} (hν : ∀ k, 0 < ν k) :
    ∃ k₀ : Fin (m + 1), ∃ β : Fin m → K,
      (∀ j : Fin m, a k₀ j.castSucc = ∑ i, β i * a (k₀.succAbove i) j.castSucc) ∧
      (∀ i, v (β i) * ν (k₀.succAbove i) ≤ ν k₀) ∧
      LinearIndependent K fun i (j : Fin m) ↦ a (k₀.succAbove i) j.castSucc := by
  set ρ : (Fin (m + 1) → K) →ₗ[K] (Fin m → K) := LinearMap.funLeft K K Fin.castSucc with hρ
  set r : Fin (m + 1) → Fin m → K := fun k j ↦ a k j.castSucc with hr
  have hr' : r = ρ ∘ a := rfl
  have hnot : ¬ LinearIndependent K r := fun h ↦ by
    have := h.fintype_card_le_finrank
    simp at this
  obtain ⟨α, hα, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hnot
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ (fun k ↦ v (α k) * ν k)
    Finset.univ_nonempty
  have hα₀ : α k₀ ≠ 0 := by
    intro h0
    have h1 := hk₀ i₀ (Finset.mem_univ _)
    rw [h0, map_zero, zero_mul] at h1
    have : 0 < v (α i₀) * ν i₀ := mul_pos (v.pos hi₀) (hν i₀)
    linarith
  have hv₀ : 0 < v (α k₀) := v.pos hα₀
  have hrel : ∀ j : Fin m, a k₀ j.castSucc =
      ∑ i, -α (k₀.succAbove i) / α k₀ * a (k₀.succAbove i) j.castSucc := by
    intro j
    have hj := congrFun hα j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hr] at hj
    rw [Fin.sum_univ_succAbove _ k₀] at hj
    have : ∑ i, -α (k₀.succAbove i) / α k₀ * a (k₀.succAbove i) j.castSucc =
        -(∑ i, α (k₀.succAbove i) * a (k₀.succAbove i) j.castSucc) / α k₀ := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [this, eq_div_iff hα₀]
    linear_combination hj
  refine ⟨k₀, fun i ↦ -α (k₀.succAbove i) / α k₀, hrel, fun i ↦ ?_, ?_⟩
  · simp only
    rw [map_div₀, v.map_neg, div_mul_eq_mul_div, div_le_iff₀ hv₀]
    have := hk₀ (k₀.succAbove i) (Finset.mem_univ _)
    linarith
  · refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)
    have htop : Submodule.span K (Set.range r) = ⊤ := by
      rw [hr', Set.range_comp, Submodule.span_image,
        ha.span_eq_top_of_card_eq_finrank (by simp), Submodule.map_top,
        LinearMap.range_eq_top]
      exact LinearMap.funLeft_surjective_of_injective K K _ (Fin.castSucc_injective m)
    rw [← htop]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    rcases Fin.eq_self_or_eq_succAbove k₀ k with rfl | ⟨i, rfl⟩
    · have : r k = ∑ i, (-α (k.succAbove i) / α k) • r (k.succAbove i) := by
        funext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hr]
        exact hrel j
      rw [this]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · exact Submodule.subset_span ⟨i, rfl⟩

/-- **The system (7.40)**: if `m` forms have independent rows of values on `x`, and `x` lies in the
span of `y`, then the values of the forms at any vector are a combination of their values on
`y`. -/
private theorem exists_solve {m : ℕ} (L : Fin m → E →ₗ[K] K) {x y : Fin m → E}
    (hxy : ∀ j, x j ∈ Submodule.span K (Set.range y))
    (hL : LinearIndependent K fun i j ↦ L i (x j)) (x₀ : E) :
    ∃ γ : Fin m → K, ∀ i, L i x₀ = ∑ j, γ j * L i (y j) := by
  classical
  set M : Matrix (Fin m) (Fin m) K := Matrix.of fun i j ↦ L i (x j)
  have hM : IsUnit M := Matrix.linearIndependent_row_iff_isUnit.1 hL
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hM fun i ↦ L i x₀
  have hu : ∑ j, c j • x j ∈ Submodule.span K (Set.range y) :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hxy j)
  obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hu
  refine ⟨γ, fun i ↦ ?_⟩
  have h1 := congrFun hc i
  simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply] at h1
  have h2 := congrArg (L i) hγ
  simp only [map_sum, map_smul, smul_eq_mul] at h2
  rw [← h1, h2]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **The estimates of the inductive step at one place**, for a place whose sums of `n` terms are
at most `τ n` times a common bound: `τ n = n` at an archimedean place and `τ n = 1` at a
nonarchimedean one. The three conclusions are the bounds for the removed form on the old vectors,
for the kept forms on the new vector, and for the removed form on the new vector. -/
private theorem step_bounds (v : AbsoluteValue K ℝ) (τ : ℕ → ℝ) (hτ0 : ∀ n, 0 ≤ τ n)
    (hτ : ∀ (n : ℕ) (f : Fin n → K) (b : ℝ), 0 ≤ b → (∀ i, v (f i) ≤ b) → v (∑ i, f i) ≤ τ n * b)
    {m : ℕ} {Av Cv : ℝ} (hAv : 0 ≤ Av) (hCv : 0 ≤ Cv)
    {L₀ : E →ₗ[K] K} {L' : Fin m → E →ₗ[K] K} {β : Fin m → K} {V : Submodule K E}
    (hrel : ∀ u ∈ V, L₀ u = ∑ i, β i * L' i u)
    {y' : Fin m → E} (hy'V : ∀ j, y' j ∈ V) {x₀ : E} {γ ξ : Fin m → K}
    (hγ : ∀ i, L' i x₀ = ∑ j, γ j * L' i (y' j)) (hξ : ∀ j, v (ξ j + γ j) ≤ Av)
    {ν₀ μ₀ : ℝ} {ν' μ' : Fin m → ℝ} (hν₀ : 0 < ν₀) (hν' : ∀ i, 0 < ν' i)
    (hμ' : ∀ j, 0 ≤ μ' j) (hμ₀ : ∀ j, μ' j ≤ μ₀)
    (hβ : ∀ i, v (β i) * ν' i ≤ ν₀)
    (hL'y' : ∀ i j, v (L' i (y' j)) ≤ Cv * ν' i * min (μ' i) (μ' j))
    (hL₀x₀ : v (L₀ x₀) ≤ ν₀ * μ₀) (hL'x₀ : ∀ i, v (L' i x₀) ≤ ν' i * μ₀) :
    (∀ j, v (L₀ (y' j)) ≤ τ m * Cv * ν₀ * μ' j) ∧
    (∀ i, v (L' i (x₀ + ∑ j, ξ j • y' j)) ≤ τ m * Av * Cv * ν' i * μ' i) ∧
    v (L₀ (x₀ + ∑ j, ξ j • y' j)) ≤
      τ 2 * max 1 (τ m * (τ 2 * max (τ m * Av * Cv) 1)) * ν₀ * μ₀ := by
  have hμ₀0 : 0 ≤ μ₀ := by
    rcases eq_or_ne m 0 with rfl | hm
    · exact (mul_nonneg_iff_of_pos_left hν₀).1 ((v.nonneg _).trans hL₀x₀)
    · exact (hμ' ⟨0, Nat.pos_of_ne_zero hm⟩).trans (hμ₀ _)
  -- the vectors `y' j` and the removed form
  have ha : ∀ j, v (L₀ (y' j)) ≤ τ m * Cv * ν₀ * μ' j := by
    intro j
    rw [hrel _ (hy'V j), mul_assoc, mul_assoc]
    refine hτ m _ _ (mul_nonneg hCv (mul_nonneg hν₀.le (hμ' j))) fun i ↦ ?_
    rw [map_mul]
    calc v (β i) * v (L' i (y' j)) ≤ v (β i) * (Cv * ν' i * μ' j) :=
          mul_le_mul_of_nonneg_left ((hL'y' i j).trans (mul_le_mul_of_nonneg_left
            (min_le_right _ _) (mul_nonneg hCv (hν' i).le))) (v.nonneg _)
      _ = Cv * (v (β i) * ν' i) * μ' j := by ring
      _ ≤ Cv * ν₀ * μ' j :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hβ i) hCv) (hμ' j)
      _ = Cv * (ν₀ * μ' j) := by ring
  -- the new vector and the forms kept
  have hsum : ∀ i, L' i (x₀ + ∑ j, ξ j • y' j) = ∑ j, (ξ j + γ j) * L' i (y' j) := by
    intro i
    simp only [map_add, map_sum, map_smul, smul_eq_mul, hγ i, add_mul, Finset.sum_add_distrib]
    ring
  have hb : ∀ i, v (L' i (x₀ + ∑ j, ξ j • y' j)) ≤ τ m * Av * Cv * ν' i * μ' i := by
    intro i
    rw [hsum i, mul_assoc, mul_assoc, mul_assoc]
    refine hτ m _ _ (by have := hν' i; have := hμ' i; positivity) fun j ↦ ?_
    rw [map_mul]
    calc v (ξ j + γ j) * v (L' i (y' j)) ≤ Av * (Cv * ν' i * μ' i) :=
          mul_le_mul (hξ j) ((hL'y' i j).trans (mul_le_mul_of_nonneg_left
            (min_le_left _ _) (mul_nonneg hCv (hν' i).le))) (v.nonneg _) hAv
      _ = Av * (Cv * (ν' i * μ' i)) := by ring
  -- the new vector and the removed form
  refine ⟨ha, hb, ?_⟩
  set y₀ := x₀ + ∑ j, ξ j • y' j with hy₀
  have hV : y₀ - x₀ ∈ V := by
    rw [hy₀, add_sub_cancel_left]
    exact V.sum_mem fun j _ ↦ V.smul_mem _ (hy'V j)
  set D := max (τ m * Av * Cv) 1 with hD
  have hD0 : 0 ≤ D := le_max_of_le_right zero_le_one
  have hdiff : ∀ i, v (L' i y₀ - L' i x₀) ≤ τ 2 * D * ν' i * μ₀ := by
    intro i
    have h2 : L' i y₀ - L' i x₀ = ∑ k : Fin 2, ![L' i y₀, -L' i x₀] k := by
      simp [sub_eq_add_neg]
    rw [h2, mul_assoc, mul_assoc]
    refine hτ 2 _ _ (by have := hν' i; positivity) fun k ↦ ?_
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      calc v (L' i y₀) ≤ τ m * Av * Cv * ν' i * μ' i := hb i
        _ ≤ D * ν' i * μ₀ :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (hν' i).le) (hμ₀ i)
              (hμ' i) (mul_nonneg hD0 (hν' i).le)
        _ = D * (ν' i * μ₀) := by ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        v.map_neg]
      calc v (L' i x₀) ≤ ν' i * μ₀ := hL'x₀ i
        _ ≤ D * (ν' i * μ₀) := by
            have := hν' i
            exact le_mul_of_one_le_left (by positivity) (le_max_right _ _)
  have hlast : L₀ y₀ = ∑ k : Fin 2, ![L₀ x₀, ∑ i, β i * (L' i y₀ - L' i x₀)] k := by
    have := hrel _ hV
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib] at this
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_sub, Finset.sum_sub_distrib]
    linear_combination this
  rw [hlast, mul_assoc, mul_assoc]
  refine hτ 2 _ _ (by positivity) fun k ↦ ?_
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    calc v (L₀ x₀) ≤ ν₀ * μ₀ := hL₀x₀
      _ ≤ max 1 (τ m * (τ 2 * D)) * (ν₀ * μ₀) :=
          le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc v (∑ i, β i * (L' i y₀ - L' i x₀)) ≤ τ m * (τ 2 * D * (ν₀ * μ₀)) := by
          refine hτ m _ _ (mul_nonneg (mul_nonneg (hτ0 2) hD0) (mul_nonneg hν₀.le hμ₀0))
            fun i ↦ ?_
          rw [map_mul]
          calc v (β i) * v (L' i y₀ - L' i x₀) ≤ v (β i) * (τ 2 * D * ν' i * μ₀) :=
                mul_le_mul_of_nonneg_left (hdiff i) (v.nonneg _)
            _ = τ 2 * D * (v (β i) * ν' i) * μ₀ := by ring
            _ ≤ τ 2 * D * ν₀ * μ₀ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hβ i)
                  (mul_nonneg (hτ0 2) hD0)) hμ₀0
            _ = τ 2 * D * (ν₀ * μ₀) := by ring
      _ = τ m * (τ 2 * D) * (ν₀ * μ₀) := by ring
      _ ≤ max 1 (τ m * (τ 2 * D)) * (ν₀ * μ₀) := by
          gcongr
          exact le_max_right _ _

/-- **Evertse's lemma for any places admitting simultaneous approximation** (the induction of
Bombieri–Gubler, Lemma 7.5.29). Let `R ⊆ K` be a subring, `P` and `N` sets of absolute values,
`N` nonarchimedean, such that for all targets `γ v` some `ξ ∈ R` has `v (ξ + γ v) ≤ A` on `P` and
`≤ 1` on `N`. For `m` vectors `x j` and forms `L v k` whose values have independent rows at every
place, bounded by `ν v k * μ v j` with `μ v` monotone, there are vectors `y j`, with `y j - x j` an
`R`-combination of the `x l` with `l < j`, and bijections `π v` of `Fin m`, with
`v (L v (π v i) (y j)) ≤ C * ν v (π v i) * min (μ v i) (μ v j)` on `P` and the same without `C` on
`N`. The constant is `evertseConst A m`. -/
theorem exists_evertse_of_approx {A : ℝ} (hA : 0 ≤ A) (m : ℕ) : ∃ C : ℝ, 0 < C ∧
    C = evertseConst A m ∧ ∀ (R : Subring K) (P N : Set (AbsoluteValue K ℝ)),
    (∀ v ∈ N, IsNonarchimedean v) →
    (∀ γ : AbsoluteValue K ℝ → K, ∃ ξ ∈ R, (∀ v ∈ P, v (ξ + γ v) ≤ A) ∧
      ∀ v ∈ N, v (ξ + γ v) ≤ 1) →
    ∀ (x : Fin m → E) (L : AbsoluteValue K ℝ → Fin m → E →ₗ[K] K)
      (μ ν : AbsoluteValue K ℝ → Fin m → ℝ),
    (∀ v ∈ P ∪ N, LinearIndependent K fun k j ↦ L v k (x j)) → (∀ v, Monotone (μ v)) →
    (∀ v k, 0 < ν v k) → (∀ v ∈ P ∪ N, ∀ k j, v (L v k (x j)) ≤ ν v k * μ v j) →
    ∃ y : Fin m → E, (∀ j, y j - x j ∈ Submodule.span R (x '' Set.Iio j)) ∧
      (∀ j, x j ∈ Submodule.span K (Set.range y)) ∧
      ∃ π : AbsoluteValue K ℝ → Equiv.Perm (Fin m),
        (∀ v ∈ P, ∀ i j, v (L v (π v i) (y j)) ≤ C * ν v (π v i) * min (μ v i) (μ v j)) ∧
        ∀ v ∈ N, ∀ i j, v (L v (π v i) (y j)) ≤ ν v (π v i) * min (μ v i) (μ v j) := by
  induction m with
  | zero =>
    exact ⟨1, one_pos, rfl, fun R P N _ _ x L μ ν _ _ _ _ ↦
      ⟨x, fun j ↦ j.elim0, fun j ↦ j.elim0, fun _ ↦ 1, fun _ _ i ↦ i.elim0,
        fun _ _ i ↦ i.elim0⟩⟩
  | succ m ih =>
    obtain ⟨C, hC, hCeq, ih⟩ := ih
    set C' : ℝ := max C (max (m * C) (max (m * A * C)
      (2 * max 1 (m * (2 * max (m * A * C) 1))))) with hC'
    refine ⟨C', lt_max_of_lt_left hC, by rw [hC', hCeq, evertseConst], ?_⟩
    intro R P N hN happrox x L μ ν hL hμ hν hLx
    classical
    have hμ0 : ∀ v ∈ P ∪ N, ∀ j, 0 ≤ μ v j := fun v hv j ↦
      (mul_nonneg_iff_of_pos_left (hν v 0)).1 ((v.nonneg _).trans (hLx v hv 0 j))
    have hred : ∀ v : AbsoluteValue K ℝ, ∃ k₀ : Fin (m + 1), ∃ β : Fin m → K, v ∈ P ∪ N →
        (∀ j : Fin m, L v k₀ (x j.castSucc) =
          ∑ i, β i * L v (k₀.succAbove i) (x j.castSucc)) ∧
        (∀ i, v (β i) * ν v (k₀.succAbove i) ≤ ν v k₀) ∧
        LinearIndependent K fun i (j : Fin m) ↦ L v (k₀.succAbove i) (x j.castSucc) := by
      intro v
      by_cases hv : v ∈ P ∪ N
      · obtain ⟨k₀, β, h⟩ := exists_reduction v (hL v hv) (hν v)
        exact ⟨k₀, β, fun _ ↦ h⟩
      · exact ⟨0, 0, fun h ↦ (hv h).elim⟩
    choose k₀ β hred using hred
    set x' : Fin m → E := fun j ↦ x j.castSucc with hx'
    set L' : AbsoluteValue K ℝ → Fin m → E →ₗ[K] K := fun v i ↦ L v ((k₀ v).succAbove i)
      with hL'
    obtain ⟨y', hy'x, hxy', π', hπ'P, hπ'N⟩ := ih R P N hN happrox x' L'
      (fun v j ↦ μ v j.castSucc) (fun v i ↦ ν v ((k₀ v).succAbove i))
      (fun v hv ↦ (hred v hv).2.2) (fun v ↦ (hμ v).comp Fin.strictMono_castSucc.monotone)
      (fun v i ↦ hν v _) (fun v hv i j ↦ hLx v hv _ _)
    -- the span of the first `m` vectors
    set V := Submodule.span K (Set.range x') with hV
    have hy'V : ∀ j, y' j ∈ V := by
      intro j
      have h1 : y' j - x' j ∈ V :=
        Submodule.span_mono (Set.image_subset_range _ _)
          (Submodule.span_le_restrictScalars R K (x' '' Set.Iio j) (hy'x j))
      have h2 : x' j ∈ V := Submodule.subset_span ⟨j, rfl⟩
      simpa using V.add_mem h1 h2
    have hrelV : ∀ v ∈ P ∪ N, ∀ u ∈ V, L v (k₀ v) u = ∑ i, β v i * L' v i u := by
      intro v hv u hu
      induction hu using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨j, rfl⟩ := hz
        exact (hred v hv).1 j
      | zero => simp
      | add a b _ _ ha hb => simp only [map_add, ha, hb, mul_add, Finset.sum_add_distrib]
      | smul c a _ ha =>
        simp only [map_smul, smul_eq_mul, ha, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    -- solving for the last vector
    have hsolve : ∀ v : AbsoluteValue K ℝ, ∃ γ : Fin m → K, v ∈ P ∪ N →
        ∀ i, L' v (π' v i) (x (Fin.last m)) = ∑ j, γ j * L' v (π' v i) (y' j) := by
      intro v
      by_cases hv : v ∈ P ∪ N
      · obtain ⟨γ, h⟩ := exists_solve (fun i ↦ L' v (π' v i)) hxy'
          ((hred v hv).2.2.comp _ (π' v).injective) (x (Fin.last m))
        exact ⟨γ, fun _ ↦ h⟩
      · exact ⟨0, fun h ↦ (hv h).elim⟩
    choose γ hγ using hsolve
    choose ξ hξR hξP hξN using fun j : Fin m ↦ happrox fun v ↦ γ v j
    -- the new vectors and bijections
    set y : Fin (m + 1) → E :=
      Fin.snoc (α := fun _ ↦ E) y' (x (Fin.last m) + ∑ j, ξ j • y' j) with hy
    set π : AbsoluteValue K ℝ → Equiv.Perm (Fin (m + 1)) := fun v ↦
      finSuccEquivLast.trans ((Equiv.optionCongr (π' v)).trans (finSuccEquiv' (k₀ v)).symm)
      with hπ
    have hπc : ∀ v i, π v i.castSucc = (k₀ v).succAbove (π' v i) := by
      intro v i; simp [hπ]
    have hπl : ∀ v, π v (Fin.last m) = k₀ v := by
      intro v; simp [hπ]
    have hyc : ∀ j, y j.castSucc = y' j := fun j ↦ by simp [hy]
    have hyl : y (Fin.last m) = x (Fin.last m) + ∑ j, ξ j • y' j := by simp [hy]
    have hrelπ : ∀ v ∈ P ∪ N, ∀ u ∈ V,
        L v (k₀ v) u = ∑ i, β v (π' v i) * L' v (π' v i) u := fun v hv u hu ↦ by
      rw [hrelV v hv u hu]
      exact (Equiv.sum_comp (π' v) fun i ↦ β v i * L' v i u).symm
    refine ⟨y, ?_, ?_, π, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · rw [hyl, add_sub_cancel_left]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        have hmem : y' j ∈ Submodule.span R (x '' Set.Iio (Fin.last m)) := by
          have h1 : y' j - x' j ∈ Submodule.span R (x '' Set.Iio (Fin.last m)) := by
            refine Submodule.span_mono ?_ (hy'x j)
            rintro _ ⟨l, -, rfl⟩
            exact ⟨l.castSucc, Fin.castSucc_lt_last l, rfl⟩
          have h2 : x' j ∈ Submodule.span R (x '' Set.Iio (Fin.last m)) :=
            Submodule.subset_span ⟨j.castSucc, Fin.castSucc_lt_last j, rfl⟩
          simpa using Submodule.add_mem _ h1 h2
        exact Submodule.smul_mem _ (⟨ξ j, hξR j⟩ : R) hmem
      · rw [hyc]
        refine Submodule.span_mono ?_ (hy'x j)
        rintro _ ⟨l, hl, rfl⟩
        exact ⟨l.castSucc, Fin.castSucc_lt_castSucc_iff.2 hl, rfl⟩
    · have hsub : Submodule.span K (Set.range y') ≤ Submodule.span K (Set.range y) := by
        refine Submodule.span_mono ?_
        rintro _ ⟨j, rfl⟩
        exact ⟨j.castSucc, hyc j⟩
      intro j
      refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · have : x (Fin.last m) = y (Fin.last m) - ∑ j, ξ j • y' j := by rw [hyl]; abel
        rw [this]
        refine Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) ?_
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (hsub (Submodule.subset_span ⟨j, rfl⟩))
      · exact hsub (hxy' j)
    · intro v hvP i j
      have hv : v ∈ P ∪ N := Or.inl hvP
      obtain ⟨ha, hb, hc⟩ := step_bounds v (fun n ↦ n) (fun n ↦ Nat.cast_nonneg n)
        (fun n f b _ h ↦ apply_sum_fin_le_mul v f h) hA hC.le
        (L₀ := L v (k₀ v)) (L' := fun i ↦ L' v (π' v i)) (β := fun i ↦ β v (π' v i))
        (hrelπ v hv) hy'V (hγ v hv) (fun j ↦ hξP j v hvP)
        (ν' := fun i ↦ ν v ((k₀ v).succAbove (π' v i))) (μ' := fun j ↦ μ v j.castSucc)
        (hν v _) (fun i ↦ hν v _) (fun j ↦ hμ0 v hv _) (fun j ↦ hμ v (Fin.le_last _))
        (fun i ↦ (hred v hv).2.1 (π' v i)) (fun i j ↦ hπ'P v hvP i j)
        (hLx v hv _ _) (fun i ↦ hLx v hv _ _)
      have hνk : 0 ≤ ν v (k₀ v) := (hν v _).le
      refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · rw [hπl, hyl, min_self]
        refine hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hνk)
          (hμ0 v hv _))
        push_cast
        exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
      · rw [hπl, hyc, min_eq_right (hμ v (Fin.le_last _))]
        refine (ha j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hνk)
          (hμ0 v hv _))
        exact le_max_of_le_right (le_max_left _ _)
      · rw [hπc, hyl, min_eq_left (hμ v (Fin.le_last _))]
        refine (hb i).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
          (hν v _).le) (hμ0 v hv _))
        exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
      · rw [hπc, hyc]
        refine (hπ'P v hvP i j).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (hν v _).le)
          (le_min (hμ0 v hv _) (hμ0 v hv _)))
    · intro v hvN i j
      have hv : v ∈ P ∪ N := Or.inr hvN
      obtain ⟨ha, hb, hc⟩ := step_bounds v (fun _ ↦ 1) (fun _ ↦ zero_le_one)
        (fun n f b hb h ↦ by
          rw [one_mul]; exact apply_sum_fin_le_of_isNonarchimedean (hN v hvN) f hb h)
        zero_le_one zero_le_one
        (L₀ := L v (k₀ v)) (L' := fun i ↦ L' v (π' v i)) (β := fun i ↦ β v (π' v i))
        (hrelπ v hv) hy'V (hγ v hv) (fun j ↦ hξN j v hvN)
        (ν' := fun i ↦ ν v ((k₀ v).succAbove (π' v i))) (μ' := fun j ↦ μ v j.castSucc)
        (hν v _) (fun i ↦ hν v _) (fun j ↦ hμ0 v hv _) (fun j ↦ hμ v (Fin.le_last _))
        (fun i ↦ (hred v hv).2.1 (π' v i)) (fun i j ↦ by rw [one_mul]; exact hπ'N v hvN i j)
        (hLx v hv _ _) (fun i ↦ hLx v hv _ _)
      simp only [one_mul, max_self] at ha hb hc
      refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · rw [hπl, hyl, min_self]
        exact hc
      · rw [hπl, hyc, min_eq_right (hμ v (Fin.le_last _))]
        exact ha j
      · rw [hπc, hyl, min_eq_left (hμ v (Fin.le_last _))]
        exact hb i
      · rw [hπc, hyc]
        exact hπ'N v hvN i j

end AbsoluteValue

end Core

/-- **Independent forms have independent rows of values on a spanning family.** -/
theorem LinearIndependent.apply_of_span_eq_top {K V κ : Type*} [Field K] [AddCommGroup V]
    [Module K V] {l : κ → Dual K V} (hl : LinearIndependent K l) {n : ℕ} {x : Fin n → V}
    (hx : Submodule.span K (Set.range x) = ⊤) : LinearIndependent K fun k j ↦ l k (x j) := by
  set Φ : Dual K V →ₗ[K] (Fin n → K) := LinearMap.pi fun j ↦ Dual.eval K V (x j) with hΦ
  have hker : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro φ hφ
    exact LinearMap.ext_on_range hx fun j ↦ by simpa [hΦ] using congrFun hφ j
  exact hl.map' Φ hker

namespace NumberField

variable (K : Type*) [Field K] [NumberField K] (ι : Type*) [Fintype ι]

/-- **Evertse's lemma** (Evertse; Bombieri–Gubler, Lemma 7.5.29, with a weight per form). There is
a constant `C`, depending only on `K` and `#ι`, such that: for forms `L v` independent at every
infinite place and every place of `Sfin`, and a basis `x` of `Kⁱ` with
`v (L v i (x j)) ≤ ν v i * μ v j`, `ν > 0` and `μ v` nondecreasing, there are `Sfin`-integers
`ξ j l` and bijections `π v` such that the vectors `y j = x j + ∑_{l < j} ξ j l • x l` satisfy
`v (L v (π v i) (y j)) ≤ C * ν v (π v i) * min (μ v i) (μ v j)` at the infinite places and the same
without `C` at the places of `Sfin`. -/
theorem exists_evertse : ∃ C : ℝ, 0 < C ∧
    C = evertseConst (finrank ℚ K * reducedBasisBound K) (Fintype.card ι) ∧
    ∀ (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)),
    (∀ w : InfinitePlace K, LinearIndependent K (L w.1)) →
    (∀ v ∈ Sfin, LinearIndependent K (L v.1)) →
    ∀ (x : Fin (Fintype.card ι) → ι → K), LinearIndependent K x →
    ∀ (μ : AbsoluteValue K ℝ → Fin (Fintype.card ι) → ℝ) (ν : AbsoluteValue K ℝ → ι → ℝ),
    (∀ v, Monotone (μ v)) → (∀ v i, 0 < ν v i) →
    (∀ (w : InfinitePlace K) i j, w (L w.1 i (x j)) ≤ ν w.1 i * μ w.1 j) →
    (∀ v ∈ Sfin, ∀ i j, v (L v.1 i (x j)) ≤ ν v.1 i * μ v.1 j) →
    ∃ ξ : Fin (Fintype.card ι) → Fin (Fintype.card ι) → K,
      (∀ i j, ∀ v : FinitePlace K, v ∉ Sfin → v (ξ i j) ≤ 1) ∧
      ∃ π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι,
        (∀ (w : InfinitePlace K) i j,
          w (L w.1 (π w.1 i) (x j + ∑ l ∈ Finset.Iio j, ξ j l • x l)) ≤
            C * ν w.1 (π w.1 i) * min (μ w.1 i) (μ w.1 j)) ∧
        ∀ v ∈ Sfin, ∀ i j,
          v (L v.1 (π v.1 i) (x j + ∑ l ∈ Finset.Iio j, ξ j l • x l)) ≤
            ν v.1 (π v.1 i) * min (μ v.1 i) (μ v.1 j) := by
  classical
  set A : ℝ := finrank ℚ K * reducedBasisBound K with hAdef
  have hA : 0 ≤ A := by rw [hAdef, reducedBasisBound]; positivity
  have happ := exists_forall_apply_add_le (K := K)
  obtain ⟨C, hC, hCeq, hcore⟩ :=
    AbsoluteValue.exists_evertse_of_approx (K := K) (E := ι → K) hA (Fintype.card ι)
  refine ⟨C, hC, hCeq, fun Sfin L hLInf hLFin x hx μ ν hμ hν hInf hFin ↦ ?_⟩
  set e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm with he
  -- the `Sfin`-integers
  let R : Subring K :=
    { carrier := {z | ∀ v : FinitePlace K, v ∉ Sfin → v z ≤ 1}
      mul_mem' := fun {a b} ha hb v hv ↦ by
        rw [map_mul]
        calc v a * v b ≤ 1 * 1 := mul_le_mul (ha v hv) (hb v hv) (apply_nonneg _ _) zero_le_one
          _ = 1 := one_mul 1
      one_mem' := fun v _ ↦ by rw [map_one]
      add_mem' := fun {a b} ha hb v hv ↦ (v.add_le a b).trans (max_le (ha v hv) (hb v hv))
      zero_mem' := fun v _ ↦ by rw [map_zero]; exact zero_le_one
      neg_mem' := fun {a} ha v hv ↦ by
        rw [FinitePlace.coe_apply, AbsoluteValue.map_neg, ← FinitePlace.coe_apply]
        exact ha v hv }
  set P : Set (AbsoluteValue K ℝ) := Set.range fun w : InfinitePlace K ↦ w.1 with hP
  set N : Set (AbsoluteValue K ℝ) := (fun v : FinitePlace K ↦ v.1) '' (Sfin : Set _) with hN
  have hNna : ∀ v ∈ N, IsNonarchimedean v := by
    rintro _ ⟨u, -, rfl⟩ a b
    exact u.add_le a b
  have happrox : ∀ γ : AbsoluteValue K ℝ → K, ∃ ξ ∈ R, (∀ v ∈ P, v (ξ + γ v) ≤ A) ∧
      ∀ v ∈ N, v (ξ + γ v) ≤ 1 := by
    intro γ
    obtain ⟨ξ, h1, h2, h3⟩ := happ Sfin γ
    refine ⟨ξ, h1, ?_, ?_⟩
    · rintro _ ⟨w, rfl⟩
      exact h3 w
    · rintro _ ⟨u, hu, rfl⟩
      exact h2 u hu
  have hspan : Submodule.span K (Set.range x) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hx]; simp)
  have hrows : ∀ v ∈ P ∪ N, LinearIndependent K fun k j ↦ L v (e k) (x j) := by
    rintro _ (⟨w, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact ((hLInf w).comp e e.injective).apply_of_span_eq_top hspan
    · exact ((hLFin u hu).comp e e.injective).apply_of_span_eq_top hspan
  have hbd : ∀ v ∈ P ∪ N, ∀ k j, v (L v (e k) (x j)) ≤ ν v (e k) * μ v j := by
    rintro _ (⟨w, rfl⟩ | ⟨u, hu, rfl⟩) k j
    · exact hInf w (e k) j
    · exact hFin u hu (e k) j
  obtain ⟨y, hyx, -, π, hπP, hπN⟩ := hcore R P N hNna happrox x (fun v k ↦ L v (e k)) μ
    (fun v k ↦ ν v (e k)) hrows hμ (fun v k ↦ hν v _) hbd
  -- the coefficients of `y j` in the `x l`, `l < j`
  have hcoef : ∀ j, ∃ c : Fin (Fintype.card ι) → K,
      (∀ l, ∀ v : FinitePlace K, v ∉ Sfin → v (c l) ≤ 1) ∧
        y j = x j + ∑ l ∈ Finset.Iio j, c l • x l := by
    intro j
    obtain ⟨f, hf, hfx⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1 (hyx j)
    refine ⟨fun l ↦ (f l : K), fun l ↦ (f l).2, ?_⟩
    have hsum : ∑ l ∈ Finset.Iio j, (f l : K) • x l = ∑ l, (f l : K) • x l :=
      Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ by
        rw [(Finsupp.mem_supported' R f).1 hf l (by simpa using hl)]
        simp
    rw [hsum, ← sub_eq_iff_eq_add', ← hfx, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype _ _ (by simp)]
    rfl
  choose ξ hξ hyξ using hcoef
  refine ⟨ξ, fun i j v hv ↦ hξ i j v hv, fun v ↦ (π v).trans e, fun w i j ↦ ?_,
    fun v hv i j ↦ ?_⟩
  · rw [← hyξ j]
    exact hπP w.1 ⟨w, rfl⟩ i j
  · rw [← hyξ j]
    exact hπN v.1 ⟨v, hv, rfl⟩ i j

/-- **Evertse's lemma in the book's form** (Bombieri–Gubler, Lemma 7.5.29): the weights are `1`. -/
theorem exists_evertse_unweighted : ∃ C : ℝ, 0 < C ∧
    ∀ (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)),
    (∀ w : InfinitePlace K, LinearIndependent K (L w.1)) →
    (∀ v ∈ Sfin, LinearIndependent K (L v.1)) →
    ∀ (x : Fin (Fintype.card ι) → ι → K), LinearIndependent K x →
    ∀ μ : AbsoluteValue K ℝ → Fin (Fintype.card ι) → ℝ, (∀ v, Monotone (μ v)) →
    (∀ (w : InfinitePlace K) i j, w (L w.1 i (x j)) ≤ μ w.1 j) →
    (∀ v ∈ Sfin, ∀ i j, v (L v.1 i (x j)) ≤ μ v.1 j) →
    ∃ ξ : Fin (Fintype.card ι) → Fin (Fintype.card ι) → K,
      (∀ i j, ∀ v : FinitePlace K, v ∉ Sfin → v (ξ i j) ≤ 1) ∧
      ∃ π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι,
        (∀ (w : InfinitePlace K) i j,
          w (L w.1 (π w.1 i) (x j + ∑ l ∈ Finset.Iio j, ξ j l • x l)) ≤
            C * min (μ w.1 i) (μ w.1 j)) ∧
        ∀ v ∈ Sfin, ∀ i j,
          v (L v.1 (π v.1 i) (x j + ∑ l ∈ Finset.Iio j, ξ j l • x l)) ≤
            min (μ v.1 i) (μ v.1 j) := by
  obtain ⟨C, hC, -, h⟩ := exists_evertse K ι
  refine ⟨C, hC, fun Sfin L hLInf hLFin x hx μ hμ hInf hFin ↦ ?_⟩
  obtain ⟨ξ, hξ, π, hπInf, hπFin⟩ := h Sfin L hLInf hLFin x hx μ (fun _ _ ↦ 1) hμ
    (fun _ _ ↦ one_pos) (fun w i j ↦ by rw [one_mul]; exact hInf w i j)
    (fun v hv i j ↦ by rw [one_mul]; exact hFin v hv i j)
  refine ⟨ξ, hξ, π, fun w i j ↦ ?_, fun v hv i j ↦ ?_⟩
  · simpa using hπInf w i j
  · simpa using hπFin v hv i j

end NumberField

section Tests

open NumberField

/-- The form `a X₀ + b X₁` on `ℚ²`. -/
private def form2 (a b : ℚ) : Dual ℚ (Fin 2 → ℚ) := a • LinearMap.proj 0 + b • LinearMap.proj 1

private theorem form2_apply (a b : ℚ) (z : Fin 2 → ℚ) : form2 a b z = a * z 0 + b * z 1 := by
  simp [form2]

/-- The standard basis of `ℚ²`, indexed as Evertse's lemma indexes its vectors. -/
private def basis2 : Fin (Fintype.card (Fin 2)) → Fin 2 → ℚ := ![![1, 0], ![0, 1]]

private theorem basis2_zero : basis2 0 = ![1, 0] := rfl

private theorem basis2_one : basis2 1 = ![0, 1] := rfl

/-- The second vector of the lemma, corrected by `ξ` times the first. -/
private theorem basis2_one_add (ξ : Fin (Fintype.card (Fin 2)) → ℚ) :
    basis2 1 + ∑ l ∈ Finset.Iio 1, ξ l • basis2 l = ![ξ 0, 1] := by
  have hI : Finset.Iio (1 : Fin (Fintype.card (Fin 2))) = {0} := by decide
  rw [hI, Finset.sum_singleton, basis2_zero, basis2_one]
  funext k
  fin_cases k <;> simp

private theorem basis2_zero_add (ξ : Fin (Fintype.card (Fin 2)) → ℚ) :
    basis2 0 + ∑ l ∈ Finset.Iio 0, ξ l • basis2 l = ![1, 0] := by
  have hI : Finset.Iio (0 : Fin (Fintype.card (Fin 2))) = ∅ := by decide
  rw [hI, Finset.sum_empty, add_zero, basis2_zero]

/-- A bijection `Fin 2 ≃ Fin 2` is the identity or the swap. -/
private theorem equiv_fin_two_cases (π : Fin (Fintype.card (Fin 2)) ≃ Fin 2) :
    (π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0) := by
  have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
  generalize π 0 = a at h01 ⊢
  generalize π 1 = b at h01 ⊢
  fin_cases a <;> fin_cases b <;> simp_all

private theorem fin_card_two_cases (j : Fin (Fintype.card (Fin 2))) : j = 0 ∨ j = 1 := by
  revert j; decide

private theorem infinitePlace_rat_apply (w : InfinitePlace ℚ) (x : ℚ) : w x = |(x : ℝ)| := by
  rw [Subsingleton.elim w Rat.infinitePlace, Rat.infinitePlace_apply, Rat.cast_abs]

/-- **Conformance: over `ℚ`, the constant `9/5` suffices for the forms `± (2/5) X₀ + X₁`.** With
the standard basis, `μ = (2/5, 1)`, `ξ = -2` and `π` the identity, the corrected vector is
`y₁ = (-2, 1)`, at which the two forms are `1/5` and `9/5`; every bound of the conclusion holds with
the constant `9/5`. By the next test the constant cannot be `1`, so for these data the best constant
lies in `(1, 9/5]`. -/
example : ∃ (ξ : Fin (Fintype.card (Fin 2)) → Fin (Fintype.card (Fin 2)) → ℚ)
      (π : AbsoluteValue ℚ ℝ → Fin (Fintype.card (Fin 2)) ≃ Fin 2),
      ∀ (w : InfinitePlace ℚ) i j,
        w (![form2 (2/5) 1, form2 (-2/5) 1] (π w.1 i)
          (basis2 j + ∑ l ∈ Finset.Iio j, ξ j l • basis2 l)) ≤
          9 / 5 * min ((![2/5, 1] : Fin (Fintype.card (Fin 2)) → ℝ) i) (![2/5, 1] j) := by
  refine ⟨fun _ _ ↦ -2, fun _ ↦ finCongr (Fintype.card_fin 2), fun w i j ↦ ?_⟩
  rw [infinitePlace_rat_apply]
  rcases fin_card_two_cases i with rfl | rfl <;> rcases fin_card_two_cases j with rfl | rfl
  · rw [basis2_zero_add]
    change |((form2 (2/5) 1 ![1, 0] : ℚ) : ℝ)| ≤ 9 / 5 * min (2 / 5 : ℝ) (2 / 5)
    norm_num [form2_apply]
  · rw [basis2_one_add]
    change |((form2 (2/5) 1 ![-2, 1] : ℚ) : ℝ)| ≤ 9 / 5 * min (2 / 5 : ℝ) 1
    norm_num [form2_apply, abs_le]
  · rw [basis2_zero_add]
    change |((form2 (-2/5) 1 ![1, 0] : ℚ) : ℝ)| ≤ 9 / 5 * min (1 : ℝ) (2 / 5)
    norm_num [form2_apply, abs_le]
  · rw [basis2_one_add]
    change |((form2 (-2/5) 1 ![-2, 1] : ℚ) : ℝ)| ≤ 9 / 5 * min (1 : ℝ) 1
    norm_num [form2_apply, abs_le]

/-- **Rejection: the constant at the infinite places is not `1`.** Over `ℚ`, the forms
`± (2/5) X₀ + X₁`, the standard basis and `μ = (2/5, 1)` satisfy the hypotheses with `ν = 1`, and
no coefficient `ξ` — rational or not — makes `y₁ = x₁ + ξ x₀` satisfy the conclusion with constant
`1`: one form would have to be at most `2/5` at `y₁` and the other at most `1`, which puts `ξ` in
`[-7/2, -3/2]` and in `[0, 5]`, or in `[3/2, 7/2]` and in `[-5, 0]`. At the places of `Sfin` the
constant is `1`; at an infinite place the triangle inequality in (7.38) costs a factor. -/
example : (∀ (w : InfinitePlace ℚ) i j, w (![form2 (2/5) 1, form2 (-2/5) 1] i (basis2 j)) ≤
      (![2/5, 1] : Fin (Fintype.card (Fin 2)) → ℝ) j) ∧
    ¬ ∃ (ξ : Fin (Fintype.card (Fin 2)) → Fin (Fintype.card (Fin 2)) → ℚ)
      (π : AbsoluteValue ℚ ℝ → Fin (Fintype.card (Fin 2)) ≃ Fin 2),
      ∀ (w : InfinitePlace ℚ) i j,
        w (![form2 (2/5) 1, form2 (-2/5) 1] (π w.1 i)
          (basis2 j + ∑ l ∈ Finset.Iio j, ξ j l • basis2 l)) ≤
          min ((![2/5, 1] : Fin (Fintype.card (Fin 2)) → ℝ) i) (![2/5, 1] j) := by
  refine ⟨fun w i j ↦ ?_, ?_⟩
  · rw [infinitePlace_rat_apply]
    rcases fin_card_two_cases j with rfl | rfl <;>
      rcases (by revert i; decide : i = 0 ∨ i = 1) with rfl | rfl <;>
      norm_num [form2_apply, basis2_zero, basis2_one]
  rintro ⟨ξ, π, h⟩
  have h0 := h Rat.infinitePlace 0 1
  have h1 := h Rat.infinitePlace 1 1
  rw [basis2_one_add, infinitePlace_rat_apply] at h0 h1
  rcases equiv_fin_two_cases (π Rat.infinitePlace.1) with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    simp only [ha, hb, form2_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 <;>
    push_cast at h0 h1 <;>
    generalize (ξ 1 0 : ℝ) = t at h0 h1 <;>
    norm_num [abs_le] at h0 h1 <;>
    linarith [h0.1, h0.2, h1.1, h1.2]

/-- **Rejection: the minima have to be nondecreasing.** Over `ℚ`, with the forms `X₀ ± ε X₁`, the
standard basis and `μ = (1, ε)` decreasing, every hypothesis but monotonicity holds, and no
constant survives: the first vector is not corrected, so the form paired with the second index is
`1` at it, against the bound `C min (μ 1, μ 0) = C ε`. -/
example (C : ℝ) : ∃ ε : ℚ, 0 < ε ∧
    (∀ (w : InfinitePlace ℚ) i j, w (![form2 1 ε, form2 1 (-ε)] i (basis2 j)) ≤
      (![1, (ε : ℝ)] : Fin (Fintype.card (Fin 2)) → ℝ) j) ∧
    ¬ ∃ (ξ : Fin (Fintype.card (Fin 2)) → Fin (Fintype.card (Fin 2)) → ℚ)
      (π : AbsoluteValue ℚ ℝ → Fin (Fintype.card (Fin 2)) ≃ Fin 2),
      ∀ (w : InfinitePlace ℚ) i j,
        w (![form2 1 ε, form2 1 (-ε)] (π w.1 i)
          (basis2 j + ∑ l ∈ Finset.Iio j, ξ j l • basis2 l)) ≤
          C * min ((![1, (ε : ℝ)] : Fin (Fintype.card (Fin 2)) → ℝ) i) (![1, (ε : ℝ)] j) := by
  have hn : (0 : ℝ) < ⌈C⌉₊ + 1 := by positivity
  refine ⟨1 / (⌈C⌉₊ + 1), by positivity, fun w i j ↦ ?_, ?_⟩
  · rw [infinitePlace_rat_apply]
    rcases fin_card_two_cases j with rfl | rfl <;>
      rcases (by revert i; decide : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp [form2_apply, basis2_zero, basis2_one, abs_of_pos hn]
  rintro ⟨ξ, π, h⟩
  have h10 := h Rat.infinitePlace 1 0
  rw [basis2_zero_add, infinitePlace_rat_apply] at h10
  have hval : ∀ k, ![form2 1 (1 / (⌈C⌉₊ + 1)), form2 1 (-(1 / (⌈C⌉₊ + 1)))] k ![1, 0] = 1 := by
    intro k
    rcases (by revert k; decide : k = 0 ∨ k = 1) with rfl | rfl <;> simp [form2_apply]
  rw [hval] at h10
  have hε : (((1 / (⌈C⌉₊ + 1) : ℚ) : ℝ)) ≤ 1 := by
    push_cast
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg ⌈C⌉₊ : (0 : ℝ) ≤ ⌈C⌉₊)]
  change _ ≤ C * min (((1 / (⌈C⌉₊ + 1) : ℚ) : ℝ)) 1 at h10
  rw [min_eq_left hε, Rat.cast_one, abs_one] at h10
  have hC : C * (((1 / (⌈C⌉₊ + 1) : ℚ) : ℝ)) < 1 := by
    push_cast
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith [Nat.le_ceil C]
  linarith

/-- The `2`-adic place of `ℚ`. -/
private theorem finitePlace_two_apply (x : ℚ) :
    Rat.finitePlace (⟨2, Nat.prime_two⟩ : Nat.Primes) x = ((padicNorm 2 x : ℚ) : ℝ) :=
  Rat.finitePlace_apply _ x

/-- **Rejection: the coefficients need denominators at the places of `Sfin`.** At the `2`-adic place
of `ℚ`, the forms `4 X₀ + X₁` and `4 X₀ + 3 X₁`, the standard basis and `μ = (1/4, 1)` satisfy the
hypotheses, and no coefficient integral at `2` meets the bound `min (μ 0, μ 1) = 1/4` at
`y₁ = x₁ + ξ x₀`: the paired form is `4 ξ + 1` or `4 ξ + 3`, of value `1`. So the lemma produces
`Sfin`-integers, not algebraic integers. -/
example : (∀ i j, Rat.finitePlace (⟨2, Nat.prime_two⟩ : Nat.Primes)
      (![form2 4 1, form2 4 3] i (basis2 j)) ≤
      (![1 / 4, 1] : Fin (Fintype.card (Fin 2)) → ℝ) j) ∧
    ¬ ∃ (ξ : Fin (Fintype.card (Fin 2)) → Fin (Fintype.card (Fin 2)) → ℚ)
      (π : AbsoluteValue ℚ ℝ → Fin (Fintype.card (Fin 2)) ≃ Fin 2),
      (∀ i j, ∀ v : FinitePlace ℚ, v (ξ i j) ≤ 1) ∧
      ∀ i j, Rat.finitePlace (⟨2, Nat.prime_two⟩ : Nat.Primes)
        (![form2 4 1, form2 4 3] (π (Rat.finitePlace (⟨2, Nat.prime_two⟩ : Nat.Primes)).1 i)
          (basis2 j + ∑ l ∈ Finset.Iio j, ξ j l • basis2 l)) ≤
          min ((![1 / 4, 1] : Fin (Fintype.card (Fin 2)) → ℝ) i) (![1 / 4, 1] j) := by
  set v := Rat.finitePlace (⟨2, Nat.prime_two⟩ : Nat.Primes) with hv
  have h2 : v 2 = 1 / 2 := by
    have := padicNorm.padicNorm_p_of_prime (p := 2)
    rw [Nat.cast_ofNat] at this
    rw [hv, finitePlace_two_apply, this]
    norm_num
  have h4 : v 4 = 1 / 4 := by
    rw [show (4 : ℚ) = 2 * 2 by norm_num, map_mul, h2]
    norm_num
  have h3 : v 3 = 1 := by
    rw [hv, finitePlace_two_apply]
    have := padicNorm.padicNorm_of_prime_of_ne (p := 2) (q := 3) (by decide)
    exact_mod_cast congrArg (fun q : ℚ ↦ (q : ℝ)) this
  refine ⟨fun i j ↦ ?_, ?_⟩
  · rcases fin_card_two_cases j with rfl | rfl <;>
      rcases (by revert i; decide : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp [form2_apply, basis2_zero, basis2_one, h3, h4]
  rintro ⟨ξ, π, hint, h⟩
  have h01 := h 0 1
  rw [basis2_one_add] at h01
  change _ ≤ min (1 / 4 : ℝ) 1 at h01
  rw [min_eq_left (by norm_num)] at h01
  have hξ4 : v (4 * ξ 1 0) ≤ 1 / 4 := by
    rw [map_mul, h4]
    have := hint 1 0 v
    nlinarith [apply_nonneg v (ξ 1 0)]
  -- the value of the paired form is `4 ξ + c` with `v c = 1`
  have key : ∀ c : ℚ, v c = 1 → v (4 * ξ 1 0 + c) ≤ 1 / 4 → False := by
    intro c hc hle
    have : v c ≤ max (v (4 * ξ 1 0 + c)) (v (-(4 * ξ 1 0))) := by
      have := v.add_le (4 * ξ 1 0 + c) (-(4 * ξ 1 0))
      rwa [add_neg_cancel_comm] at this
    rw [FinitePlace.coe_apply v (-(4 * ξ 1 0)), AbsoluteValue.map_neg,
      ← FinitePlace.coe_apply] at this
    rw [hc] at this
    have := this.trans (max_le hle hξ4)
    norm_num at this
  rcases equiv_fin_two_cases (π v.1) with ⟨ha, -⟩ | ⟨ha, -⟩ <;>
    simp only [ha, form2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h01
  · exact key 1 (map_one v) h01
  · exact key 3 h3 h01

end Tests

end
end Upstream99

-- Upstream file DiophantineApproximation/WedgeDomain.lean
section Upstream100
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.



/-!
# The wedge domain of an approximation domain

For a number field `K`, a domain `approxDomain Sfin L c Q` of `Kⁱ` (Layer 4.1), vectors
`x 0, …, x (#ι - 1)` realizing its successive minima `μ 0 ≤ ⋯ ≤ μ (#ι - 1)` over `K` (Layer 4.2)
and the vectors `y j = x j + ∑ l < j, ξ j l • x l` and bijections `π v` of Evertse's lemma
(Layer 4.4), applied with the weights `Q ^ c v i`, pass to the exterior power
`⋀^p Kⁱ = Set.powersetCard ι p → K`, `k + p = #ι`: the wedges `y J` of the `p`-subsets `J` of the
vector indices that meet the first `k` lie in an approximation domain for the wedges of the forms
(`WedgeForm.lean`) — Bombieri–Gubler's `S(Q)`, the book's (7.44) and (7.45). Its exponents depend
on `Q`, the minima and the bijections. Every minimum of that domain but the last is at most `1`,
because the wedges meeting the first `k` span a hyperplane, and the last is at least a constant
times `μ k / μ (k - 1)` by Minkowski's second theorem over `K`, from below in `⋀^p` and from above
in `Kⁱ` (Lemma 7.5.31). If the rank `R` of the domain is at least `1`, some `k` in `[R, #ι)` makes
`(μ (k - 1) / μ k) ^ (#ι - R)` at most `(μ (#ι - 1))⁻¹` (the book's (7.41)), and Layer 4.3 makes
that a negative power of `Q` when the weight is negative: the last minimum of the wedge domain is
then at least a positive power of `Q`.

## Main results

* `NumberField.wedgeExponent`: the exponents of the wedge domain.
* `NumberField.exists_plucker_mem_approxDomain_wedgeForms`: the wedges of Evertse's vectors that
  meet the first `k` indices lie in the wedge domain (Bombieri–Gubler 7.5.30, (7.44)–(7.45)), with
  a constant depending only on `K` and `#ι`.
* `NumberField.apply_wedgeForms_plucker_le`: the wedge estimate (7.44)–(7.45) at one place, from
  Evertse's bound there; it serves the wedge domain at one place (`WedgeDomainAt.lean`) as well.
* `NumberField.rpow_approxWeight_wedgeExponent`: the weight of the wedge domain, exactly, and
  `NumberField.rpow_approxWeight_wedgeExponent_le`: bounded by `(μ (k - 1) / μ k) ^ d` times a
  constant, for every system of exponents with that exact weight
  (`NumberField.rpow_approxWeight_le_of_eq`).
* `NumberField.exists_successiveMinimum_wedge`: Bombieri–Gubler, Lemma 7.5.31.
* `NumberField.exists_div_pow_le_inv`: the choice of `k`, (7.41).
* `NumberField.exists_successiveMinimum_wedge_pow`: the two together — the last minimum of the
  wedge domain to the power `d #ι (#ι - R)` is at least a constant times `Q ^ (-weight)`.
* `NumberField.InfinitePlace.not_isNonarchimedean`: an infinite place is archimedean.

## Implementation notes

⚠ **The wedge domain is an approximation domain whose exponents move with `Q`.** The book's `S(Q)`
bounds the wedge form of the forms `π v I` by `C μ_I Q ^ c(π v I)` at the infinite places, with an
extra factor `μ k / μ (k + 1)` (the book's indexing) on the top block, and by `Q ^ c(π v I)` at the
places of `S₀`. Here the forms are indexed by the `p`-subsets `T` of the form indices, the vector
indices are `π v⁻¹ T`, and the bound at an infinite place is written `Q ^ e` with
`e = ∑_{t ∈ T} c v t + logb Q (C μ_{π v⁻¹ T} ρ)`; for `Q > 1` that is the bound itself. So Layers
4.2 and 4.3 apply to `S(Q)` verbatim, with their constants — which see the wedge forms only through
the determinants — uniform in `Q`.

⚠ **No normalization at the infinite places.** The book raises each minimum to `ε v = [K_v : ℝ] / d`
so that the product over the infinite places is the minimum, (7.42). In Mathlib's normalization a
dilation by `λ` multiplies the bound at every infinite place by `λ`, so the minima enter each place
unnormalized, and `d` reappears as the exponent of Minkowski's second theorem.

⚠ **The refinement (7.45) is a statement about one factor.** A subset `J ≠ top` of the vector
indices contains an index `j₀ < k`, so in each term of the determinant one factor is at most
`μ j₀ ≤ μ (k - 1)` instead of the minimum of its form index, which is at least `μ k`; that alone
gains `μ (k - 1) / μ k`, with no need to order `J`.

⚠ **The constant of the wedge estimate depends only on `K` and `#ι`**, as Evertse's does: a
determinant of `p` terms costs `p!` and Evertse's constant to the `p`, and
`p! C ^ p ≤ #ι! max 1 C ^ #ι`. The constant of Lemma 7.5.31 depends on `Sfin`, the forms and `p`
as well, through Minkowski's theorem, and on nothing else.

⚠ **The weight is computed exactly.** Each form index lies in `e = (#ι - 1).choose (p - 1)` of the
`p`-subsets, each vector index likewise through `π v`, and exactly one wedge form comes from the top
block; so `Q` to the weight of the wedge domain is `Q ^ (e w)` times
`(C ^ M (∏ μ) ^ e μ (k - 1) / μ k) ^ d`, and Minkowski's upper bound `(∏ μ) ^ d ≪ Q ^ (-w)` leaves
`(μ (k - 1) / μ k) ^ d` up to a constant. This is the book's chain after (7.46), and it is the form
Layer 6.1 needs: once the exponents are rounded to a grid, a negative weight of the wedge domain is
what makes its rank eventually `M - 1`.

⚠ **The choice of `k` needs `R ≥ 1`, and any `k` with a large jump will do.** The book takes the
smallest `k` in `[R, n]` minimizing `λ k / λ (k + 1)`; the proof uses only that the jump is at
least the geometric mean, `λ (R - 1) ≤ 1` telescoping the product. Without `λ (R - 1) ≤ 1` no `k`
need exist.

⚠ **Two acceptance tests, on the choice of `k`.** For the minima `1/2, 2, 2, 8` of a domain of
rank `1` the jump at `k = 2` is `1` and fails (7.41), while the jump at `k = 1` meets it: the
choice matters. And for the minima `4, 8` of a domain of rank `0` no `k` meets it: the rank has to
be positive.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
7.5.30 and Lemma 7.5.31.

This is Layer 4.5 of the `DiophantineApproximation` roadmap.
-/

section

open Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace exteriorPower

open scoped Pointwise

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [NumberField K] in
/-- **An infinite place is archimedean**: `w (1 + 1) = 2`. -/
theorem InfinitePlace.not_isNonarchimedean (w : InfinitePlace K) : ¬ IsNonarchimedean w.1 := by
  intro h
  have h2 := h 1 1
  have : w.1 (1 + 1) = 2 := by
    have := w.map_natCast 2
    rw [Nat.cast_ofNat, Nat.cast_ofNat] at this
    rw [one_add_one_eq_two]
    exact this
  rw [this, map_one, max_self] at h2
  norm_num at h2

omit [NumberField K] [LinearOrder ι] in
/-- **A unitriangular change of a basis is a basis.** -/
theorem linearIndependent_add_sum_smul {x : Fin (Fintype.card ι) → ι → K}
    (hx : LinearIndependent K x) (ξ : Fin (Fintype.card ι) → Fin (Fintype.card ι) → K) :
    LinearIndependent K fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l := by
  set y := fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l
  have hmem : ∀ n, ∀ j : Fin (Fintype.card ι), (j : ℕ) < n →
      x j ∈ Submodule.span K (Set.range y) := by
    intro n
    induction n with
    | zero => intro j hj; omega
    | succ n ih =>
      intro j hj
      have hxj : x j = y j - ∑ l ∈ Finset.Iio j, ξ j l • x l := by simp [y]
      rw [hxj]
      refine Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩)
        (Submodule.sum_mem _ fun l hl ↦ ?_)
      exact Submodule.smul_mem _ _ (ih l (by rw [Finset.mem_Iio] at hl; omega))
  have hsp : Submodule.span K (Set.range x) = ⊤ :=
    hx.span_eq_top_of_card_eq_finrank' (by simp)
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)
  rw [← hsp, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact hmem _ j (Nat.lt_succ_self _)


open scoped Classical in
/-- **The exponents of the wedge domain** (Bombieri–Gubler 7.5.30–7.5.31). -/
noncomputable def wedgeExponent (c : AbsoluteValue K ℝ → ι → ℝ)
    (π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι) (μ : ℕ → ℝ) (C Q : ℝ) (k p : ℕ)
    (v : AbsoluteValue K ℝ) (T : Set.powersetCard ι p) : ℝ :=
  ∑ t ∈ (T : Finset ι), c v t + if IsNonarchimedean v then 0 else Real.logb Q
    (C * (∏ t ∈ (T : Finset ι), μ ((π v).symm t)) *
      if ∀ t ∈ (T : Finset ι), k ≤ ((π v).symm t : ℕ) then μ (k - 1) / μ k else 1)

section Exponent

variable {c : AbsoluteValue K ℝ → ι → ℝ} {π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι}
  {μ : ℕ → ℝ} {C Q : ℝ} {k p : ℕ}

omit [NumberField K] in
private theorem rpow_wedgeExponent_of_isNonarchimedean (hQ : 0 < Q) {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (T : Set.powersetCard ι p) :
    Q ^ wedgeExponent c π μ C Q k p v T = ∏ t ∈ (T : Finset ι), Q ^ c v t := by
  simp only [wedgeExponent, hv, ↓reduceIte, add_zero]
  exact Real.rpow_sum_of_pos hQ _ _

omit [NumberField K] in
private theorem rpow_wedgeExponent_of_not_isNonarchimedean (hQ : 0 < Q) (hQ1 : Q ≠ 1)
    {v : AbsoluteValue K ℝ} (hv : ¬ IsNonarchimedean v) (T : Set.powersetCard ι p)
    (hpos : 0 < C * (∏ t ∈ (T : Finset ι), μ ((π v).symm t)) *
      if ∀ t ∈ (T : Finset ι), k ≤ ((π v).symm t : ℕ) then μ (k - 1) / μ k else 1) :
    Q ^ wedgeExponent c π μ C Q k p v T = (∏ t ∈ (T : Finset ι), Q ^ c v t) *
      (C * (∏ t ∈ (T : Finset ι), μ ((π v).symm t)) *
        if ∀ t ∈ (T : Finset ι), k ≤ ((π v).symm t : ℕ) then μ (k - 1) / μ k else 1) := by
  classical
  simp only [wedgeExponent, hv, ↓reduceIte]
  rw [Real.rpow_add hQ, Real.rpow_sum_of_pos hQ, Real.rpow_logb hQ hQ1 hpos]

end Exponent

/-- **The book's (7.44) and (7.45) for one term of a determinant**: of `p` minima, each paired with
a vector index and a form index, the product is at most that over the form indices, and if every
form index is in the top block `{k, …}` while some vector index is below it, by a factor
`μ (k - 1) / μ k` less. -/
private theorem prod_min_le {N k p : ℕ} {μ : ℕ → ℝ} (hμm : MonotoneOn μ (Set.Iio N))
    (hμp : ∀ j < N, 0 < μ j) {i j : Fin p → ℕ} (hi : ∀ b, i b < N) (hj : ∀ b, j b < N)
    (hk : ∃ b, j b < k) (P : Prop) [Decidable P] (hP : P → ∀ b, k ≤ i b) :
    ∏ b, min (μ (i b)) (μ (j b)) ≤ (if P then μ (k - 1) / μ k else 1) * ∏ b, μ (i b) := by
  have hm0 : ∀ b, 0 ≤ min (μ (i b)) (μ (j b)) := fun b ↦
    le_min (hμp _ (hi b)).le (hμp _ (hj b)).le
  split_ifs with hPt
  · have htop := hP hPt
    obtain ⟨b₀, hb₀⟩ := hk
    have hkN : k < N := (htop b₀).trans_lt (hi b₀)
    have hk0 : 0 < μ k := hμp k hkN
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b₀),
      ← Finset.mul_prod_erase _ (fun b ↦ μ (i b)) (Finset.mem_univ b₀), ← mul_assoc]
    refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun b _ ↦ hm0 b) fun b _ ↦ min_le_left _ _)
      (Finset.prod_nonneg fun b _ ↦ hm0 b) ?_
    · calc min (μ (i b₀)) (μ (j b₀)) ≤ μ (j b₀) := min_le_right _ _
        _ ≤ μ (k - 1) := hμm (hj b₀) (by simp only [Set.mem_Iio]; omega) (by omega)
        _ = μ (k - 1) / μ k * μ k := by field_simp
        _ ≤ μ (k - 1) / μ k * μ (i b₀) := by
          refine mul_le_mul_of_nonneg_left (hμm hkN (hi b₀) (htop b₀)) ?_
          exact div_nonneg (hμp _ (by omega)).le hk0.le
    · exact mul_nonneg (div_nonneg (hμp _ (by omega)).le hk0.le) (hμp _ (hi b₀)).le
  · rw [one_mul]
    exact Finset.prod_le_prod₀ (fun b _ ↦ hm0 b) fun b _ ↦ min_le_left _ _

omit [NumberField K] in
open scoped Classical in
/-- **The wedge estimate at one place** (Bombieri–Gubler (7.44) and (7.45)): if Evertse's bound
`v (l (σ i) (y j)) ≤ C_E ν (σ i) min (μ i) (μ j)` holds at `v`, the wedge form of `T` on the
wedge of the vectors of `J`, `J` meeting the first `k` indices, is at most `N! max 1 C_E ^ N`
times the product of the `ν` over `T`, the minima read through `σ`, and the jump
`μ (k - 1) / μ k` if `T` comes from the top block. -/
theorem apply_wedgeForms_plucker_le (v : AbsoluteValue K ℝ) (l : ι → Dual K (ι → K))
    (σ : Fin (Fintype.card ι) ≃ ι) {μ : ℕ → ℝ} (hμm : MonotoneOn μ (Set.Iio (Fintype.card ι)))
    (hμp : ∀ j < Fintype.card ι, 0 < μ j) {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i) {CE : ℝ} (hCE : 0 < CE)
    {y : Fin (Fintype.card ι) → ι → K}
    (hy : ∀ i j, v (l (σ i) (y j)) ≤ CE * ν (σ i) * min (μ i) (μ j)) {k p : ℕ}
    (J : Set.powersetCard (Fin (Fintype.card ι)) p) (hJ : ∃ j ∈ J, (j : ℕ) < k)
    (T : Set.powersetCard ι p) :
    v (wedgeForms l p T (plucker p (y ∘ Set.powersetCard.ofFinEmbEquiv.symm J))) ≤
      (Fintype.card ι).factorial * max 1 CE ^ Fintype.card ι * ((∏ t ∈ (T : Finset ι), ν t) *
        ((if ∀ t ∈ (T : Finset ι), k ≤ (σ.symm t : ℕ) then μ (k - 1) / μ k else 1) *
          ∏ t ∈ (T : Finset ι), μ (σ.symm t))) := by
  set eJ := Set.powersetCard.ofFinEmbEquiv.symm J with heJ
  set eT := Set.powersetCard.ofFinEmbEquiv.symm T with heT
  obtain ⟨j₀, hj₀J, hj₀k⟩ := hJ
  obtain ⟨b₀, hb₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J j₀).2 hj₀J
  have hbJ : ∃ b, ((eJ b : Fin (Fintype.card ι)) : ℕ) < k := ⟨b₀, by rw [heJ, hb₀]; exact hj₀k⟩
  have hpN : p ≤ Fintype.card ι := by
    have := Finset.card_le_univ (J : Finset (Fin (Fintype.card ι)))
    rwa [Set.powersetCard.card_eq, Fintype.card_fin] at this
  -- the products over `σ` of a subset in order, as products over the subset
  have hperm : ∀ (τ : Equiv.Perm (Fin p)) (g : ι → ℝ),
      ∏ b, g (eT (τ b)) = ∏ t ∈ (T : Finset ι), g t :=
    fun τ g ↦ (Equiv.prod_comp τ fun a ↦ g (eT a)).trans
      (Set.powersetCard.prod_comp_ofFinEmbEquiv_symm T g)
  set P : Prop := ∀ t ∈ (T : Finset ι), k ≤ (σ.symm t : ℕ) with hPdef
  have hρ : 0 ≤ if P then μ (k - 1) / μ k else 1 := by
    split_ifs with hP
    · obtain ⟨a, -⟩ : ∃ a : Fin p, True := ⟨⟨0, by have := b₀.2; omega⟩, trivial⟩
      have hk := hP (eT a) ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T _).1
        ⟨a, rfl⟩)
      have hkN := (σ.symm (eT a)).2
      exact (div_pos (hμp _ (by omega)) (hμp _ (by omega))).le
    · exact zero_le_one
  have hμT : 0 ≤ ∏ t ∈ (T : Finset ι), μ (σ.symm t) :=
    Finset.prod_nonneg fun t _ ↦ (hμp _ (σ.symm t).2).le
  have hνT : 0 ≤ ∏ t ∈ (T : Finset ι), ν t := Finset.prod_nonneg fun t _ ↦ hν t
  rw [wedgeForms_plucker]
  have hterm : ∀ τ : Equiv.Perm (Fin p),
      ∏ b, v ((Matrix.of fun a b ↦ l (eT a) ((y ∘ eJ) b)) (τ b) b) ≤
        max 1 CE ^ p * ((∏ t ∈ (T : Finset ι), ν t) *
          ((if P then μ (k - 1) / μ k else 1) * ∏ t ∈ (T : Finset ι), μ (σ.symm t))) := by
    intro τ
    have hb : ∀ b, v ((Matrix.of fun a b ↦ l (eT a) ((y ∘ eJ) b)) (τ b) b) ≤
        CE * ν (eT (τ b)) * min (μ (σ.symm (eT (τ b)))) (μ (eJ b)) := by
      intro b
      have h := hy (σ.symm (eT (τ b))) (eJ b)
      rw [Equiv.apply_symm_apply] at h
      exact h
    refine (Finset.prod_le_prod₀ (fun b _ ↦ v.nonneg _) fun b _ ↦ hb b).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hperm τ ν, ← hperm τ fun t ↦ μ (σ.symm t)]
    have hmin := prod_min_le (N := Fintype.card ι) hμm hμp
      (i := fun b ↦ ((σ.symm (eT (τ b)) : Fin (Fintype.card ι)) : ℕ))
      (j := fun b ↦ ((eJ b : Fin (Fintype.card ι)) : ℕ)) (fun b ↦ Fin.is_lt _)
      (fun b ↦ Fin.is_lt _) hbJ P fun hP b ↦
        hP _ ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T _).1 ⟨τ b, rfl⟩)
    calc CE ^ p * (∏ t ∈ (T : Finset ι), ν t) * ∏ b, min (μ (σ.symm (eT (τ b)))) (μ (eJ b))
        ≤ CE ^ p * (∏ t ∈ (T : Finset ι), ν t) * ((if P then μ (k - 1) / μ k else 1) *
            ∏ b, μ (σ.symm (eT (τ b)))) :=
          mul_le_mul_of_nonneg_left hmin (mul_nonneg (by positivity) hνT)
      _ ≤ max 1 CE ^ p * ((∏ t ∈ (T : Finset ι), ν t) *
            ((if P then μ (k - 1) / μ k else 1) * ∏ b, μ (σ.symm (eT (τ b))))) := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hCE.le (le_max_right _ _) _) ?_
          rw [hperm τ fun t ↦ μ (σ.symm t)]
          positivity
  refine (v.apply_det_le _ hterm).trans ?_
  have hfac : ((p.factorial : ℕ) : ℝ) * max 1 CE ^ p ≤
      (Fintype.card ι).factorial * max 1 CE ^ Fintype.card ι := by
    gcongr
    · exact le_max_left _ _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hfac (by positivity)


variable (K) in
/-- **The constant of the wedge domain**, `N! · max 1 C_E ^ N` for Evertse's constant `C_E` in
`N` variables. -/
noncomputable def pluckerConst (N : ℕ) : ℝ :=
  N.factorial * max 1 (evertseConst (finrank ℚ K * reducedBasisBound K) N) ^ N

variable (K ι) in
/-- **The wedges of Evertse's vectors lie in the wedge domain** (Bombieri–Gubler 7.5.30, (7.44)
and (7.45)), with the constant `pluckerConst K #ι`. -/
theorem exists_plucker_mem_approxDomain_wedgeForms : ∃ C : ℝ, 0 < C ∧
    C = pluckerConst K (Fintype.card ι) ∧
    ∀ (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)),
    (∀ w : InfinitePlace K, LinearIndependent K (L w.1)) →
    (∀ v ∈ Sfin, LinearIndependent K (L v.1)) →
    ∀ (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ), 1 < Q →
    ∀ (x : Fin (Fintype.card ι) → ι → K), LinearIndependent K x →
    ∀ μ : ℕ → ℝ, MonotoneOn μ (Set.Iio (Fintype.card ι)) →
    (∀ j < Fintype.card ι, 0 < μ j) →
    (∀ j, x j ∈ approxModule Sfin L c Q ∧
      (fun i ↦ mixedEmbedding K (x j i)) ∈ μ j • approxBody L c Q) →
    ∃ ξ : Fin (Fintype.card ι) → Fin (Fintype.card ι) → K,
      (∀ i j, ∀ v : FinitePlace K, v ∉ Sfin → v (ξ i j) ≤ 1) ∧
      ∃ π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι, ∀ k p : ℕ,
        ∀ J : Set.powersetCard (Fin (Fintype.card ι)) p, (∃ j ∈ J, (j : ℕ) < k) →
          plucker p ((fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l) ∘
              Set.powersetCard.ofFinEmbEquiv.symm J) ∈
            approxDomain Sfin (fun v ↦ wedgeForms (L v) p) (wedgeExponent c π μ C Q k p) Q := by
  obtain ⟨CE, hCE, hCEeq, hev⟩ := exists_evertse K ι
  refine ⟨(Fintype.card ι).factorial * max 1 CE ^ Fintype.card ι, by positivity,
    by rw [hCEeq, pluckerConst], ?_⟩
  intro Sfin L hLInf hLFin c Q hQ x hx μ hμm hμp hxm
  classical
  have hQ0 : 0 < Q := by linarith
  have hna : ∀ v : FinitePlace K, IsNonarchimedean v.1 := fun v a b ↦ v.add_le a b
  set μ' : AbsoluteValue K ℝ → Fin (Fintype.card ι) → ℝ :=
    fun v j ↦ if IsNonarchimedean v then 1 else μ j with hμ'
  set ν : AbsoluteValue K ℝ → ι → ℝ := fun v i ↦ Q ^ c v i with hν
  have hmono : ∀ v, Monotone (μ' v) := fun v i j hij ↦ by
    by_cases hv : IsNonarchimedean v
    · simp [hμ', hv]
    · simp only [hμ', hv, ↓reduceIte]
      exact hμm i.2 j.2 hij
  have hinf : ∀ (w : InfinitePlace K) i j, w (L w.1 i (x j)) ≤ ν w.1 i * μ' w.1 j := by
    intro w i j
    have h := ((mem_smul_approxBody_iff (hμp j j.2)).1 (hxm j).2) w i
    rw [normAtPlace_sum_mixedEmbedding] at h
    simp only [hμ', hν, InfinitePlace.not_isNonarchimedean w, ↓reduceIte]
    linarith
  have hfin : ∀ v ∈ Sfin, ∀ i j, v (L v.1 i (x j)) ≤ ν v.1 i * μ' v.1 j := by
    intro v hv i j
    have h := (hxm j).1.1 v hv i
    simp only [hμ', hν, hna v, ↓reduceIte, mul_one]
    rwa [abs_of_pos hQ0] at h
  obtain ⟨ξ, hξ, π, hπinf, hπfin⟩ := hev Sfin L hLInf hLFin x hx μ' ν hmono
    (fun v i ↦ Real.rpow_pos_of_pos hQ0 _) hinf hfin
  refine ⟨ξ, hξ, π, fun k p J hJ ↦ ?_⟩
  set y := fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l with hy
  set eJ := Set.powersetCard.ofFinEmbEquiv.symm J with heJ
  obtain ⟨j₀, hj₀J, hj₀k⟩ := hJ
  obtain ⟨b₀, -⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J j₀).2 hj₀J
  -- the products over `σ` of a subset in order, as products over the subset
  have hperm : ∀ (T : Set.powersetCard ι p) (σ : Equiv.Perm (Fin p)) (g : ι → ℝ),
      ∏ b, g (Set.powersetCard.ofFinEmbEquiv.symm T (σ b)) = ∏ t ∈ (T : Finset ι), g t :=
    fun T σ g ↦ (Equiv.prod_comp σ fun a ↦ g (Set.powersetCard.ofFinEmbEquiv.symm T a)).trans
      (Set.powersetCard.prod_comp_ofFinEmbEquiv_symm T g)
  refine ⟨fun w T ↦ ?_, fun v hv T ↦ ?_, fun v hv s ↦ ?_⟩
  · -- an infinite place: Evertse's bound, a sum of `p!` terms, and the top block
    have hμT : 0 < ∏ t ∈ (T : Finset ι), μ ((π w.1).symm t) :=
      Finset.prod_pos fun t _ ↦ hμp _ ((π w.1).symm t).2
    have hρ : 0 < if ∀ t ∈ (T : Finset ι), k ≤ ((π w.1).symm t : ℕ) then μ (k - 1) / μ k
        else 1 := by
      split_ifs with hP
      · obtain ⟨a, -⟩ : ∃ a : Fin p, True := ⟨⟨0, by have := b₀.2; omega⟩, trivial⟩
        have hk := hP (Set.powersetCard.ofFinEmbEquiv.symm T a)
          ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T _).1 ⟨a, rfl⟩)
        have hkN := ((π w.1).symm (Set.powersetCard.ofFinEmbEquiv.symm T a)).2
        exact div_pos (hμp _ (by omega)) (hμp _ (by omega))
      · exact one_pos
    rw [rpow_wedgeExponent_of_not_isNonarchimedean hQ0 hQ.ne'
      (InfinitePlace.not_isNonarchimedean w) T (by positivity)]
    have hy : ∀ i j, w.1 (L w.1 (π w.1 i) (y j)) ≤
        CE * Q ^ c w.1 (π w.1 i) * min (μ i) (μ j) := by
      intro i j
      have h := hπinf w i j
      simp only [hμ', hν, InfinitePlace.not_isNonarchimedean w, ↓reduceIte] at h
      exact h
    refine (apply_wedgeForms_plucker_le w.1 (L w.1) (π w.1) hμm hμp
      (fun i ↦ (Real.rpow_pos_of_pos hQ0 _).le) hCE hy J ⟨j₀, hj₀J, hj₀k⟩ T).trans
      (le_of_eq ?_)
    ring
  · -- a place of `Sfin`: the ultrametric bound, exactly
    rw [wedgeForms_plucker, rpow_wedgeExponent_of_isNonarchimedean hQ0 (hna v) T]
    refine AbsoluteValue.apply_det_le_of_isNonarchimedean (hna v) _
      (Finset.prod_nonneg fun t _ ↦ (Real.rpow_pos_of_pos hQ0 _).le) fun σ ↦ ?_
    rw [← hperm T σ fun t ↦ Q ^ c v.1 t]
    refine Finset.prod_le_prod₀ (fun b _ ↦ v.1.nonneg _) fun b _ ↦ ?_
    have h := hπfin v hv ((π v.1).symm (Set.powersetCard.ofFinEmbEquiv.symm T (σ b))) (eJ b)
    simp only [Equiv.apply_symm_apply, hμ', hν, hna v, ↓reduceIte, min_self, mul_one] at h
    exact h
  · -- outside `Sfin`: the wedge of integral vectors is integral
    have hyint : ∀ j i, v (y j i) ≤ 1 := fun j i ↦ by
      simp only [hy, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine (hna v _ _).trans (max_le ((hxm j).1.2 v hv i) ?_)
      refine Finset.sum_induction _ (fun z ↦ v z ≤ 1)
        (fun a b ha hb ↦ (hna v a b).trans (max_le ha hb)) (by simp) fun l _ ↦ ?_
      rw [map_mul]
      calc v (ξ j l) * v (x l i) ≤ 1 * 1 :=
            mul_le_mul (hξ j l v hv) ((hxm l).1.2 v hv i) (v.1.nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact apply_plucker_le_one (hna v) (fun b i ↦ hyint _ i) s


open scoped Classical in
/-- Exactly one `p`-subset of forms comes from the top block of vectors. -/
theorem prod_ite_topBlock (σ : Fin (Fintype.card ι) ≃ ι) {k p : ℕ}
    (h : k + p = Fintype.card ι) (r : ℝ) :
    ∏ T : Set.powersetCard ι p,
      (if ∀ t ∈ (T : Finset ι), k ≤ (σ.symm t : ℕ) then r else 1) = r := by
  set T₀ := Set.powersetCard.map p σ.toEmbedding (topBlock h) with hT₀
  have hT : ∀ T : Set.powersetCard ι p, (∀ t ∈ (T : Finset ι), k ≤ (σ.symm t : ℕ)) ↔ T = T₀ := by
    intro T
    constructor
    · intro hT
      refine Set.powersetCard.eq_iff_subset.2 fun t ht ↦ ?_
      exact (Set.powersetCard.mem_map_iff_mem_range p σ.toEmbedding (topBlock h) t).2
        ⟨σ.symm t, (mem_topBlock h).2 (hT t ht), by simp⟩
    · rintro rfl t ht
      obtain ⟨j, hj, rfl⟩ := (Set.powersetCard.mem_map_iff_mem_range p σ.toEmbedding _ t).1 ht
      simpa using (mem_topBlock h).1 hj
  simp [hT]

omit [LinearOrder ι] in
/-- A product over the forms of values at the corresponding vectors is the product over the
vectors. -/
theorem prod_symm_eq_prod_range (σ : Fin (Fintype.card ι) ≃ ι) (μ : ℕ → ℝ) :
    ∏ t, μ (σ.symm t) = ∏ j ∈ Finset.range (Fintype.card ι), μ j := by
  rw [Equiv.prod_comp σ.symm (fun j ↦ μ j), Fin.prod_univ_eq_prod_range]

/-- **The weight of the wedge domain, exactly** (Bombieri–Gubler 7.5.31): `Q` to it is `Q` to
`e` times the weight of the domain, times `(C ^ M (∏ μ) ^ e μ (k - 1) / μ k) ^ d`, where `M` is the
number of `p`-subsets and `e = (#ι - 1).choose (p - 1)`. -/
theorem rpow_approxWeight_wedgeExponent (Sfin : Finset (FinitePlace K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι)
    {μ : ℕ → ℝ} {C Q : ℝ} {k p : ℕ} (hQ : 1 < Q) (hC : 0 < C)
    (hμ : ∀ j < Fintype.card ι, 0 < μ j) (h : k + p = Fintype.card ι) (hp : 0 < p) :
    Q ^ approxWeight Sfin (wedgeExponent c π μ C Q k p) =
      Q ^ ((Fintype.card ι - 1).choose (p - 1) * approxWeight Sfin c) *
        (C ^ Fintype.card (Set.powersetCard ι p) *
          (∏ j ∈ Finset.range (Fintype.card ι), μ j) ^ (Fintype.card ι - 1).choose (p - 1) *
            (μ (k - 1) / μ k)) ^ finrank ℚ K := by
  classical
  have hQ0 : 0 < Q := by linarith
  set e := (Fintype.card ι - 1).choose (p - 1) with he
  set r := μ (k - 1) / μ k with hr
  have hr0 : 0 < r := div_pos (hμ _ (by omega)) (hμ _ (by omega))
  set X : ℝ := C ^ Fintype.card (Set.powersetCard ι p) *
    (∏ j ∈ Finset.range (Fintype.card ι), μ j) ^ e * r with hX
  have hprod : 0 < ∏ j ∈ Finset.range (Fintype.card ι), μ j :=
    Finset.prod_pos fun j hj ↦ hμ j (Finset.mem_range.1 hj)
  have hX0 : 0 < X := by positivity
  have hB : ∀ (v : AbsoluteValue K ℝ) (T : Set.powersetCard ι p),
      0 < C * (∏ t ∈ (T : Finset ι), μ ((π v).symm t)) *
        (if ∀ t ∈ (T : Finset ι), k ≤ ((π v).symm t : ℕ) then r else 1) := fun v T ↦ by
    have : 0 < ∏ t ∈ (T : Finset ι), μ ((π v).symm t) :=
      Finset.prod_pos fun t _ ↦ hμ _ ((π v).symm t).2
    split_ifs <;> positivity
  have hprodB : ∀ v : AbsoluteValue K ℝ, ∏ T : Set.powersetCard ι p,
      (C * (∏ t ∈ (T : Finset ι), μ ((π v).symm t)) *
        (if ∀ t ∈ (T : Finset ι), k ≤ ((π v).symm t : ℕ) then r else 1)) = X := fun v ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Set.powersetCard.prod_prod_mem _ hp, prod_symm_eq_prod_range, prod_ite_topBlock _ h]
  have hfin : ∀ v : FinitePlace K, ∑ T : Set.powersetCard ι p,
      wedgeExponent c π μ C Q k p v.1 T = e * ∑ i, c v.1 i := fun v ↦ by
    have hna : IsNonarchimedean v.1 := fun a b ↦ v.add_le a b
    simp only [wedgeExponent, hna, ↓reduceIte, add_zero]
    rw [Set.powersetCard.sum_sum_mem _ hp, nsmul_eq_mul]
  have hinf : ∀ w : InfinitePlace K, ∑ T : Set.powersetCard ι p,
      wedgeExponent c π μ C Q k p w.1 T = e * ∑ i, c w.1 i + Real.logb Q X := fun w ↦ by
    simp only [wedgeExponent, InfinitePlace.not_isNonarchimedean w, ↓reduceIte]
    rw [Finset.sum_add_distrib, Set.powersetCard.sum_sum_mem _ hp, nsmul_eq_mul, ← hprodB w.1,
      Real.logb_prod _ _ fun T _ ↦ (hB w.1 T).ne']
  have hw : approxWeight Sfin (wedgeExponent c π μ C Q k p) =
      e * approxWeight Sfin c + Real.logb Q X * finrank ℚ K := by
    have h1 : ∀ w : InfinitePlace K, (w.mult : ℝ) * (e * ∑ i, c w.1 i + Real.logb Q X) =
        e * (w.mult * ∑ i, c w.1 i) + Real.logb Q X * w.mult := fun w ↦ by ring
    simp only [approxWeight, hinf, hfin, h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum]
    ring
  rw [hw, Real.rpow_add hQ0, Real.rpow_mul_natCast hQ0.le, Real.rpow_logb hQ0 hQ.ne' hX0]


omit [LinearOrder ι] in
open scoped Classical in
/-- **A wedge weight is at most a constant times the jump of the minima** (Bombieri–Gubler
7.5.31, the chain after (7.46)): for exponents `c'` in `⋀^p` whose weight is given by the exact
formula of `NumberField.rpow_approxWeight_wedgeExponent` at the minima `μ` of the domain,
Minkowski's second theorem over `K` from above cancels everything but `(μ (k - 1) / μ k) ^ d`. The
constant depends on `K`, `Sfin`, the forms, `C` and `p`, and not on `c`, `Q` or `c'`. -/
theorem rpow_approxWeight_le_of_eq {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ)
    {C Q : ℝ} {k p : ℕ} (hQ : 1 < Q) (hC : 0 < C) (h : k + p = Fintype.card ι) (hp : 0 < p)
    {c' : AbsoluteValue K ℝ → Set.powersetCard ι p → ℝ}
    (hwt : Q ^ approxWeight Sfin c' =
      Q ^ ((Fintype.card ι - 1).choose (p - 1) * approxWeight Sfin c) *
        (C ^ Fintype.card (Set.powersetCard ι p) *
          (∏ j ∈ Finset.range (Fintype.card ι),
            successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) j) ^
              (Fintype.card ι - 1).choose (p - 1) *
            (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (k - 1) /
              successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k)) ^
          finrank ℚ K) :
    Q ^ approxWeight Sfin c' ≤
      C ^ (Fintype.card (Set.powersetCard ι p) * finrank ℚ K) *
        (2 ^ (finrank ℚ K * Fintype.card ι) *
          (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι) /
            approxConst Sfin L) ^ (Fintype.card ι - 1).choose (p - 1) *
        (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (k - 1) /
          successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k) ^ finrank ℚ K := by
  have hQ0 : 0 < Q := by linarith
  set M := Fintype.card (Set.powersetCard ι p) with hM
  set e := (Fintype.card ι - 1).choose (p - 1) with he
  set d := finrank ℚ K with hd
  set a₂ : ℝ := 2 ^ (d * Fintype.card ι) *
    (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι) /
      approxConst Sfin L with ha₂
  set lam := successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) with hlam
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ0.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ0.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  have hB₂ : (interior (approxBody L c Q)).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ0)⟩
  have hlampos : ∀ j < Fintype.card ι, 0 < lam j := fun j hj ↦
    successiveMinimum_pos _ (convex_approxBody L c Q) (fun x hx ↦ neg_mem_approxBody hx) hB₂
      (isBounded_approxBody hLInf c Q) hj
  have hup := prod_successiveMinimum_approx_le hLInf hLFin c hQ0
  set Pr := ∏ j ∈ Finset.range (Fintype.card ι), lam j with hPr
  set r := lam (k - 1) / lam k with hr
  have hr0 : 0 < r := div_pos (hlampos _ (by omega)) (hlampos _ (by omega))
  have hPr0 : 0 < Pr := Finset.prod_pos fun j hj ↦ hlampos j (Finset.mem_range.1 hj)
  have hQw : Q ^ ((e : ℝ) * approxWeight Sfin c) * (Q ^ (-approxWeight Sfin c)) ^ e = 1 := by
    rw [← Real.rpow_mul_natCast hQ0.le, ← Real.rpow_add hQ0]
    ring_nf
    exact Real.rpow_zero Q
  have hPre : (Pr ^ d) ^ e ≤ (a₂ * Q ^ (-approxWeight Sfin c)) ^ e :=
    pow_le_pow_left₀ (by positivity) hup e
  rw [hwt, mul_pow, mul_pow, pow_right_comm Pr e d, pow_mul C M d]
  calc Q ^ ((e : ℝ) * approxWeight Sfin c) * ((C ^ M) ^ d * (Pr ^ d) ^ e * r ^ d)
      ≤ Q ^ ((e : ℝ) * approxWeight Sfin c) * ((C ^ M) ^ d *
          (a₂ * Q ^ (-approxWeight Sfin c)) ^ e * r ^ d) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hPre (by positivity)) (by positivity)) (by positivity)
    _ = (C ^ M) ^ d * a₂ ^ e * r ^ d *
          (Q ^ ((e : ℝ) * approxWeight Sfin c) * (Q ^ (-approxWeight Sfin c)) ^ e) := by ring
    _ = (C ^ M) ^ d * a₂ ^ e * r ^ d := by rw [hQw, mul_one]

open scoped Classical in
/-- **The weight of the wedge domain is at most a constant times the jump of the minima**
(Bombieri–Gubler 7.5.31, the chain after (7.46)): `NumberField.rpow_approxWeight_le_of_eq` for the
wedge domain itself. The constant does not depend on `c`, `Q` or the bijections. -/
theorem rpow_approxWeight_wedgeExponent_le {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ)
    (π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι) {C Q : ℝ} {k p : ℕ} (hQ : 1 < Q)
    (hC : 0 < C) (h : k + p = Fintype.card ι) (hp : 0 < p) :
    Q ^ approxWeight Sfin (wedgeExponent c π
        (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)) C Q k p) ≤
      C ^ (Fintype.card (Set.powersetCard ι p) * finrank ℚ K) *
        (2 ^ (finrank ℚ K * Fintype.card ι) *
          (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι) /
            approxConst Sfin L) ^ (Fintype.card ι - 1).choose (p - 1) *
        (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (k - 1) /
          successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k) ^ finrank ℚ K := by
  have hQ0 : 0 < Q := by linarith
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ0.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ0.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  have hB₂ : (interior (approxBody L c Q)).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ0)⟩
  exact rpow_approxWeight_le_of_eq hLInf hLFin c hQ hC h hp
    (rpow_approxWeight_wedgeExponent Sfin c π hQ hC (fun j hj ↦ successiveMinimum_pos _
      (convex_approxBody L c Q) (fun x hx ↦ neg_mem_approxBody hx) hB₂
      (isBounded_approxBody hLInf c Q) hj) h hp)

variable (K ι) in
open scoped Classical in
/-- **Bombieri–Gubler, Lemma 7.5.31**: in the wedge domain of Evertse's vectors built on vectors
realizing the minima, every minimum but the last is at most `1`, and the last is at least a
constant times `μ k / μ (k - 1)`. -/
theorem exists_successiveMinimum_wedge : ∃ C : ℝ, 0 < C ∧
    ∀ (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)),
    (∀ w : InfinitePlace K, LinearIndependent K (L w.1)) →
    (∀ v ∈ Sfin, LinearIndependent K (L v.1)) →
    ∀ {k p : ℕ}, k + p = Fintype.card ι → 0 < p →
    ∃ A : ℝ, 0 < A ∧ ∀ (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ), 1 < Q →
    ∀ x : Fin (Fintype.card ι) → ι → K, LinearIndependent K x →
    (∀ j, x j ∈ approxModule Sfin L c Q ∧ (fun i ↦ mixedEmbedding K (x j i)) ∈
      successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) j • approxBody L c Q) →
    ∃ ξ : Fin (Fintype.card ι) → Fin (Fintype.card ι) → K,
      (∀ i j, ∀ v : FinitePlace K, v ∉ Sfin → v (ξ i j) ≤ 1) ∧
      ∃ π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι,
        (∀ J : Set.powersetCard (Fin (Fintype.card ι)) p, (∃ j ∈ J, (j : ℕ) < k) →
          plucker p ((fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l) ∘
              Set.powersetCard.ofFinEmbEquiv.symm J) ∈
            approxDomain Sfin (fun v ↦ wedgeForms (L v) p) (wedgeExponent c π
              (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)) C Q k p) Q) ∧
        (∀ m < Fintype.card (Set.powersetCard ι p) - 1,
          successiveMinimum (approxModule Sfin (fun v ↦ wedgeForms (L v) p) (wedgeExponent c π
              (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)) C Q k p) Q)
            (approxBody (fun v ↦ wedgeForms (L v) p) (wedgeExponent c π
              (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)) C Q k p) Q) m ≤ 1) ∧
        A ≤ (successiveMinimum (approxModule Sfin (fun v ↦ wedgeForms (L v) p) (wedgeExponent c π
              (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)) C Q k p) Q)
            (approxBody (fun v ↦ wedgeForms (L v) p) (wedgeExponent c π
              (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)) C Q k p) Q)
            (Fintype.card (Set.powersetCard ι p) - 1) *
          (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (k - 1) /
            successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k)) ^ finrank ℚ K := by
  obtain ⟨C, hC, -, hmem⟩ := exists_plucker_mem_approxDomain_wedgeForms K ι
  refine ⟨C, hC, fun Sfin L hLInf hLFin k p hkp hp ↦ ?_⟩
  set M := Fintype.card (Set.powersetCard ι p) with hM
  set N := Fintype.card ι with hN
  set e := (N - 1).choose (p - 1) with he
  set d := finrank ℚ K with hd
  have hLInf' : ∀ w : InfinitePlace K, LinearIndependent K (wedgeForms (L w.1) p) := fun w ↦
    linearIndependent_wedgeForms (hLInf w) p
  have hLFin' : ∀ v ∈ Sfin, LinearIndependent K (wedgeForms (L v.1) p) := fun v hv ↦
    linearIndependent_wedgeForms (hLFin v hv) p
  set a₁ : ℝ := 2 ^ (d * M) / ((d * M).factorial * integralBasisHouse K ^ (d * M) *
    approxConst Sfin fun v ↦ wedgeForms (L v) p) with ha₁
  set a₂ : ℝ := 2 ^ (d * N) * (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ N) /
    approxConst Sfin L with ha₂
  have ha₁0 : 0 < a₁ := by
    have := approxConst_pos (L := fun v ↦ wedgeForms (L v) p) hLInf' hLFin'
    have := one_le_integralBasisHouse (K := K)
    positivity
  have ha₂0 : 0 < a₂ := by
    have := approxConst_pos hLInf hLFin
    have : ∀ v ∈ Sfin, (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ N := fun v _ ↦
      pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h ↦ by
        simp [Ideal.absNorm_eq_zero_iff, v.maximalIdeal.ne_bot] at h)) _
    have := Finset.prod_pos this
    positivity
  refine ⟨a₁ / (C ^ (M * d) * a₂ ^ e), by positivity, fun c Q hQ x hx hxm ↦ ?_⟩
  have hQ0 : 0 < Q := by linarith
  set lam := successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) with hlam
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ0.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ0.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  have hB₂ : (interior (approxBody L c Q)).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ0)⟩
  have hlampos : ∀ j < N, 0 < lam j := fun j hj ↦
    successiveMinimum_pos _ (convex_approxBody L c Q) (fun x hx ↦ neg_mem_approxBody hx) hB₂
      (isBounded_approxBody hLInf c Q) hj
  have hlammono : MonotoneOn lam (Set.Iio N) := fun i _ j hj hij ↦
    successiveMinimum_le_of_le _ (convex_approxBody L c Q) (fun x hx ↦ neg_mem_approxBody hx) hB₂
      (isBounded_approxBody hLInf c Q) hij hj
  obtain ⟨ξ, hξ, π, hπ⟩ := hmem Sfin L hLInf hLFin c Q hQ x hx lam hlammono hlampos hxm
  refine ⟨ξ, hξ, π, fun J hJ ↦ hπ k p J hJ, ?_⟩
  set c' := wedgeExponent c π lam C Q k p with hc'
  set lamW := successiveMinimum (approxModule Sfin (fun v ↦ wedgeForms (L v) p) c' Q)
    (approxBody (fun v ↦ wedgeForms (L v) p) c' Q) with hlamW
  have hyind := linearIndependent_add_sum_smul hx ξ
  -- the span of the wedge domain contains the wedges meeting the first `k` indices
  have hspan : wedgeSpan k p (fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l) ≤
      approxSpan Sfin (fun v ↦ wedgeForms (L v) p) c' Q := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨J, hJ, rfl⟩
    exact Submodule.subset_span (hπ k p J hJ)
  have hcodim := finrank_wedgeSpan_add_one hyind hkp
  have hrank := Submodule.finrank_mono hspan
  have hle1 : ∀ m < M - 1, lamW m ≤ 1 := fun m hm ↦
    (successiveMinimum_approx_le_one_iff (L := fun v ↦ wedgeForms (L v) p) hLInf' hLFin' c' hQ0
      (by omega)).2 (by omega)
  refine ⟨hle1, ?_⟩
  -- Minkowski's second theorem over `K` from below in `⋀^p`, and the weight from above
  have hlow := le_prod_successiveMinimum_approx (L := fun v ↦ wedgeForms (L v) p) hLInf' hLFin'
    c' hQ0
  have hWle := rpow_approxWeight_wedgeExponent_le hLInf hLFin c π hQ hC hkp hp
  set r := lam (k - 1) / lam k with hr
  have hr0 : 0 < r := div_pos (hlampos _ (by omega)) (hlampos _ (by omega))
  have hW0 : 0 < Q ^ approxWeight Sfin c' := Real.rpow_pos_of_pos hQ0 _
  have hlamW0 : ∀ m, 0 ≤ lamW m := fun m ↦ successiveMinimum_nonneg _ _ m
  -- the product of the wedge minima is at most the last
  have hM1 : 1 ≤ M := by omega
  have hPle : ∏ m ∈ Finset.range M, lamW m ≤ lamW (M - 1) := by
    rw [show M = M - 1 + 1 by omega, Finset.prod_range_succ, Nat.add_sub_cancel]
    exact mul_le_of_le_one_left (hlamW0 _) (Finset.prod_le_one₀ (fun m _ ↦ hlamW0 m)
      fun m hm ↦ hle1 m (Finset.mem_range.1 hm))
  have hP0 : 0 ≤ ∏ m ∈ Finset.range M, lamW m := Finset.prod_nonneg fun m _ ↦ hlamW0 m
  rw [Real.rpow_neg hQ0.le] at hlow
  have h1 : a₁ ≤ (∏ m ∈ Finset.range M, lamW m) ^ d * (C ^ (M * d) * a₂ ^ e * r ^ d) :=
    ((mul_inv_le_iff₀ hW0).1 hlow).trans (mul_le_mul_of_nonneg_left hWle (pow_nonneg hP0 d))
  have hCa : 0 < C ^ (M * d) * a₂ ^ e := mul_pos (pow_pos hC _) (pow_pos ha₂0 _)
  rw [div_le_iff₀ hCa]
  calc a₁ ≤ (∏ m ∈ Finset.range M, lamW m) ^ d * (C ^ (M * d) * a₂ ^ e * r ^ d) := h1
    _ = ((∏ m ∈ Finset.range M, lamW m) * r) ^ d * (C ^ (M * d) * a₂ ^ e) := by
      rw [mul_pow]; ring
    _ ≤ (lamW (M - 1) * r) ^ d * (C ^ (M * d) * a₂ ^ e) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hP0 hr0.le)
        (mul_le_mul_of_nonneg_right hPle hr0.le) d) hCa.le


omit [NumberField K] [Fintype ι] [LinearOrder ι] in
/-- The quotients of consecutive minima telescope. -/
private theorem prod_Ico_div {μ : ℕ → ℝ} {R N : ℕ} (hR : 0 < R) (hμ : ∀ j < N, 0 < μ j) :
    ∀ n, R + n ≤ N → ∏ k ∈ Finset.Ico R (R + n), μ (k - 1) / μ k = μ (R - 1) / μ (R + n - 1) := by
  intro n
  induction n with
  | zero =>
    intro h
    rw [add_zero, Finset.Ico_self, Finset.prod_empty, div_self (hμ _ (by omega)).ne']
  | succ n ih =>
    intro h
    rw [← add_assoc, Finset.prod_Ico_succ_top (by omega), ih (by omega),
      show R + n + 1 - 1 = R + n by omega]
    have h1 := hμ (R + n - 1) (by omega)
    have h2 := hμ (R + n) (by omega)
    field_simp

omit [NumberField K] [Fintype ι] [LinearOrder ι] in
/-- **The choice of `k`** (Bombieri–Gubler (7.41)): if the `R`-th minimum, `R ≥ 1`, is at most
`1` and the first `N` are positive, some `k` in `[R, N)` has
`(μ (k - 1) / μ k) ^ (N - R) ≤ (μ (N - 1))⁻¹`. -/
theorem exists_div_pow_le_inv {μ : ℕ → ℝ} {R N : ℕ} (hR : 0 < R) (hRN : R < N)
    (hμ : ∀ j < N, 0 < μ j) (hR1 : μ (R - 1) ≤ 1) :
    ∃ k, R ≤ k ∧ k < N ∧ (μ (k - 1) / μ k) ^ (N - R) ≤ (μ (N - 1))⁻¹ := by
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.Ico R N) (fun k ↦ μ (k - 1) / μ k)
    ⟨R, Finset.mem_Ico.2 ⟨le_rfl, hRN⟩⟩
  obtain ⟨hRk, hkN⟩ := Finset.mem_Ico.1 hk
  refine ⟨k, hRk, hkN, ?_⟩
  have hpos : ∀ j ∈ Finset.Ico R N, 0 < μ (j - 1) / μ j := fun j hj ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj
    exact div_pos (hμ _ (by omega)) (hμ _ h2)
  calc (μ (k - 1) / μ k) ^ (N - R) = ∏ _j ∈ Finset.Ico R N, μ (k - 1) / μ k := by
        rw [Finset.prod_const, Nat.card_Ico]
    _ ≤ ∏ j ∈ Finset.Ico R N, μ (j - 1) / μ j :=
        Finset.prod_le_prod₀ (fun _ _ ↦ (hpos k hk).le) fun j hj ↦ hmin j hj
    _ = μ (R - 1) / μ (N - 1) := by
        have := prod_Ico_div hR hμ (N - R) (by omega)
        rwa [show R + (N - R) = N by omega] at this
    _ ≤ (μ (N - 1))⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_pos.2 (hμ _ (by omega))).le hR1


omit [NumberField K] [LinearOrder ι] in
/-- A product of numbers in `(0, 1]` is at most each of them. -/
private theorem prod_min_one_le {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) {n j : ℕ} (hj : j < n) :
    ∏ i ∈ Finset.range n, min 1 (a i) ≤ a j := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.2 hj)]
  exact (mul_le_of_le_one_right (lt_min one_pos (ha j)).le (Finset.prod_le_one₀
    (fun i _ ↦ (lt_min one_pos (ha i)).le) fun i _ ↦ min_le_left _ _)).trans (min_le_right _ _)

variable (K ι) in
open scoped Classical in
/-- **Bombieri–Gubler, Lemma 7.5.31, with the choice of `k`** (7.41): for a domain of rank `R`,
`1 ≤ R < #ι`, some `k` in `[R, #ι)` makes every minimum of the wedge domain in `⋀^(#ι - k)` but
the last at most `1`, and the last to the power `d #ι (#ι - R)` at least a constant times
`Q ^ (-weight)` — for negative weight, a positive power of `Q`. -/
theorem exists_successiveMinimum_wedge_pow : ∃ C : ℝ, 0 < C ∧
    ∀ (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)),
    (∀ w : InfinitePlace K, LinearIndependent K (L w.1)) →
    (∀ v ∈ Sfin, LinearIndependent K (L v.1)) →
    ∃ A : ℝ, 0 < A ∧ ∀ (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ), 1 < Q →
    0 < finrank K (approxSpan Sfin L c Q) → finrank K (approxSpan Sfin L c Q) < Fintype.card ι →
    ∀ x : Fin (Fintype.card ι) → ι → K, LinearIndependent K x →
    (∀ j, x j ∈ approxModule Sfin L c Q ∧ (fun i ↦ mixedEmbedding K (x j i)) ∈
      successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) j • approxBody L c Q) →
    ∃ k, finrank K (approxSpan Sfin L c Q) ≤ k ∧ k < Fintype.card ι ∧
    ∃ ξ : Fin (Fintype.card ι) → Fin (Fintype.card ι) → K,
      (∀ i j, ∀ v : FinitePlace K, v ∉ Sfin → v (ξ i j) ≤ 1) ∧
      ∃ π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι,
        (∀ J : Set.powersetCard (Fin (Fintype.card ι)) (Fintype.card ι - k),
          (∃ j ∈ J, (j : ℕ) < k) →
          plucker (Fintype.card ι - k) ((fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l) ∘
              Set.powersetCard.ofFinEmbEquiv.symm J) ∈
            approxDomain Sfin (fun v ↦ wedgeForms (L v) (Fintype.card ι - k)) (wedgeExponent c π
              (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)) C Q k
                (Fintype.card ι - k)) Q) ∧
        (∀ m < Fintype.card (Set.powersetCard ι (Fintype.card ι - k)) - 1,
          successiveMinimum (approxModule Sfin (fun v ↦ wedgeForms (L v) (Fintype.card ι - k))
              (wedgeExponent c π (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q))
                C Q k (Fintype.card ι - k)) Q)
            (approxBody (fun v ↦ wedgeForms (L v) (Fintype.card ι - k)) (wedgeExponent c π
              (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)) C Q k
                (Fintype.card ι - k)) Q) m ≤ 1) ∧
        A * Q ^ (-approxWeight Sfin c) ≤
          successiveMinimum (approxModule Sfin (fun v ↦ wedgeForms (L v) (Fintype.card ι - k))
              (wedgeExponent c π (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q))
                C Q k (Fintype.card ι - k)) Q)
            (approxBody (fun v ↦ wedgeForms (L v) (Fintype.card ι - k)) (wedgeExponent c π
              (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)) C Q k
                (Fintype.card ι - k)) Q)
            (Fintype.card (Set.powersetCard ι (Fintype.card ι - k)) - 1) ^
              (finrank ℚ K * Fintype.card ι *
                (Fintype.card ι - finrank K (approxSpan Sfin L c Q))) := by
  obtain ⟨C, hC, hwedge⟩ := exists_successiveMinimum_wedge K ι
  refine ⟨C, hC, fun Sfin L hLInf hLFin ↦ ?_⟩
  set N := Fintype.card ι with hN
  set d := finrank ℚ K with hd
  have hA : ∀ k, ∃ A : ℝ, 0 < A ∧ (k < N → ∀ (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ), 1 < Q →
      ∀ x : Fin N → ι → K, LinearIndependent K x →
      (∀ j, x j ∈ approxModule Sfin L c Q ∧ (fun i ↦ mixedEmbedding K (x j i)) ∈
        successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) j • approxBody L c Q) →
      ∃ ξ : Fin N → Fin N → K, (∀ i j, ∀ v : FinitePlace K, v ∉ Sfin → v (ξ i j) ≤ 1) ∧
        ∃ π : AbsoluteValue K ℝ → Fin N ≃ ι,
          (∀ J : Set.powersetCard (Fin N) (N - k), (∃ j ∈ J, (j : ℕ) < k) →
            plucker (N - k) ((fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l) ∘
                Set.powersetCard.ofFinEmbEquiv.symm J) ∈
              approxDomain Sfin (fun v ↦ wedgeForms (L v) (N - k)) (wedgeExponent c π
                (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)) C Q k
                  (N - k)) Q) ∧
          (∀ m < Fintype.card (Set.powersetCard ι (N - k)) - 1,
            successiveMinimum (approxModule Sfin (fun v ↦ wedgeForms (L v) (N - k))
                (wedgeExponent c π (successiveMinimum (approxModule Sfin L c Q)
                  (approxBody L c Q)) C Q k (N - k)) Q)
              (approxBody (fun v ↦ wedgeForms (L v) (N - k)) (wedgeExponent c π
                (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)) C Q k
                  (N - k)) Q) m ≤ 1) ∧
          A ≤ (successiveMinimum (approxModule Sfin (fun v ↦ wedgeForms (L v) (N - k))
                (wedgeExponent c π (successiveMinimum (approxModule Sfin L c Q)
                  (approxBody L c Q)) C Q k (N - k)) Q)
              (approxBody (fun v ↦ wedgeForms (L v) (N - k)) (wedgeExponent c π
                (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)) C Q k
                  (N - k)) Q)
              (Fintype.card (Set.powersetCard ι (N - k)) - 1) *
            (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (k - 1) /
              successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k)) ^ d) := by
    intro k
    by_cases hk : k < N
    · obtain ⟨A, hA0, hAP⟩ := hwedge Sfin L hLInf hLFin (k := k) (p := N - k) (by omega)
        (by omega)
      exact ⟨A, hA0, fun _ ↦ hAP⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hk⟩
  choose A hA0 hAP using hA
  set B := ∏ i ∈ Finset.range N, min 1 (A i) with hB
  have hB0 : 0 < B := Finset.prod_pos fun i _ ↦ lt_min one_pos (hA0 i)
  have hB1 : B ≤ 1 := Finset.prod_le_one₀ (fun i _ ↦ (lt_min one_pos (hA0 i)).le)
    fun i _ ↦ min_le_left _ _
  set a₁ : ℝ := 2 ^ (d * N) / ((d * N).factorial * integralBasisHouse K ^ (d * N) *
    approxConst Sfin L) with ha₁
  have ha₁0 : 0 < a₁ := by
    have := approxConst_pos hLInf hLFin
    have := one_le_integralBasisHouse (K := K)
    positivity
  refine ⟨B ^ (N * N) * a₁, by positivity, fun c Q hQ hR hRN x hx hxm ↦ ?_⟩
  have hQ0 : 0 < Q := by linarith
  set R := finrank K (approxSpan Sfin L c Q) with hRdef
  set lam := successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) with hlam
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ0.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ0.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  have hB₂ : (interior (approxBody L c Q)).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ0)⟩
  have hlampos : ∀ j < N, 0 < lam j := fun j hj ↦
    successiveMinimum_pos _ (convex_approxBody L c Q) (fun x hx ↦ neg_mem_approxBody hx) hB₂
      (isBounded_approxBody hLInf c Q) hj
  have hlamR : lam (R - 1) ≤ 1 :=
    (successiveMinimum_approx_le_one_iff hLInf hLFin c hQ0 (by omega)).2 (by omega)
  obtain ⟨k, hRk, hkN, hr⟩ := exists_div_pow_le_inv hR hRN hlampos hlamR
  obtain ⟨ξ, hξ, π, hmemJ, hle1, hlast⟩ := hAP k hkN c Q hQ x hx hxm
  refine ⟨k, hRk, hkN, ξ, hξ, π, hmemJ, hle1, ?_⟩
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hlastN := le_successiveMinimum_approx_pow hLInf hLFin c hQ0
  set t := successiveMinimum (approxModule Sfin (fun v ↦ wedgeForms (L v) (N - k))
    (wedgeExponent c π lam C Q k (N - k)) Q) (approxBody (fun v ↦ wedgeForms (L v) (N - k))
      (wedgeExponent c π lam C Q k (N - k)) Q)
    (Fintype.card (Set.powersetCard ι (N - k)) - 1) with ht
  set r := lam (k - 1) / lam k with hrdef
  set sN := lam (N - 1) with hsN
  have ht0 : 0 ≤ t := successiveMinimum_nonneg _ _ _
  have hr0 : 0 < r := div_pos (hlampos _ (by omega)) (hlampos _ hkN)
  have hs0 : 0 < sN := hlampos _ (by omega)
  have hBA : B ^ (N * N) ≤ A k ^ (N * (N - R)) :=
    (pow_le_pow_of_le_one hB0.le hB1 (Nat.mul_le_mul_left N (Nat.sub_le N R))).trans
      (pow_le_pow_left₀ hB0.le (prod_min_one_le hA0 hkN) _)
  have h1 : A k ^ (N * (N - R)) ≤ t ^ (d * N * (N - R)) * (r ^ (N - R)) ^ (d * N) := by
    calc A k ^ (N * (N - R)) ≤ ((t * r) ^ d) ^ (N * (N - R)) :=
          pow_le_pow_left₀ (hA0 k).le hlast _
      _ = t ^ (d * N * (N - R)) * (r ^ (N - R)) ^ (d * N) := by
          rw [← pow_mul, mul_pow, ← pow_mul, mul_assoc d N (N - R),
            show (N - R) * (d * N) = d * (N * (N - R)) by ring]
  have h2 : (r ^ (N - R)) ^ (d * N) ≤ sN⁻¹ ^ (d * N) := pow_le_pow_left₀ (by positivity) hr _
  calc B ^ (N * N) * a₁ * Q ^ (-approxWeight Sfin c)
      = B ^ (N * N) * (a₁ * Q ^ (-approxWeight Sfin c)) := mul_assoc _ _ _
    _ ≤ A k ^ (N * (N - R)) * sN ^ (d * N) :=
        mul_le_mul hBA hlastN (mul_pos ha₁0 (Real.rpow_pos_of_pos hQ0 _)).le
          (pow_pos (hA0 k) _).le
    _ ≤ t ^ (d * N * (N - R)) * (r ^ (N - R)) ^ (d * N) * sN ^ (d * N) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ t ^ (d * N * (N - R)) * sN⁻¹ ^ (d * N) * sN ^ (d * N) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
    _ = t ^ (d * N * (N - R)) := by
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hs0.ne', one_pow, mul_one]

end NumberField

section Tests

/-- Four minima `1/2, 2, 2, 8` of a domain of rank `1`. -/
private noncomputable def minima4 (j : ℕ) : ℝ := if j = 0 then 1 / 2 else if j = 3 then 8 else 2

/-- **Not every `k` in `[R, #ι)` will do** (7.41): for the minima `1/2, 2, 2, 8`, rank `1`, the
jump at `k = 2` is `1` and fails the bound `(μ (k-1) / μ k) ^ 3 ≤ (μ 3)⁻¹ = 1/8`, while the jump
at `k = 1` meets it. -/
example : ¬ (minima4 1 / minima4 2) ^ (4 - 1) ≤ (minima4 3)⁻¹ ∧
    (minima4 0 / minima4 1) ^ (4 - 1) ≤ (minima4 3)⁻¹ := by
  norm_num [minima4]

/-- Two minima `4, 8` of a domain of rank `0`. -/
private noncomputable def minima2 (j : ℕ) : ℝ := if j = 0 then 4 else 8

/-- **The choice of `k` needs the rank to be positive**: for the minima `4, 8`, of a domain of
rank `0`, no `k` in `[1, 2)` meets the bound, since `μ 0 = 4 > 1`. -/
example : ¬ ∃ k, 1 ≤ k ∧ k < 2 ∧ (minima2 (k - 1) / minima2 k) ^ (2 - 1) ≤ (minima2 (2 - 1))⁻¹ := by
  rintro ⟨k, h1, h2, h⟩
  obtain rfl : k = 1 := by omega
  norm_num [minima2] at h

end Tests

end
end Upstream100

-- Upstream file DiophantineApproximation/SubspaceNormal.lean
section Upstream101
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# The normal vector of a hyperplane and the transformed Plücker coordinates

Two pieces of linear algebra that Step III of the Subspace Theorem needs, both about a subspace
`V` of `Kⁿ⁺¹` of dimension `n`.

*The normal vector.* Such a `V` is the kernel of a single vector, `V = {x | ζ ⬝ᵥ x = 0}` with
`ζ ≠ 0`, and the Plücker coordinate of a basis of `V` at the `n`-subset omitting `k` vanishes
exactly when `ζ k` does (`Submodule.exists_normal`). This is Layer 3.5's Plücker duality
(`Submodule.exists_plucker_eq_plucker_compl`) read at the ranks `n` and `1`, where the annihilator
is a line and its one Plücker coordinate is a coordinate.

*The transformed coordinates.* For a system of forms `l : ι → Dual K (ι → K)`, the Plücker
coordinates of the transformed family `y j ↦ (l i (y j))ᵢ` are the values of the wedges of the
forms at the Plücker point of `y` (`exteriorPower.plucker_pi_apply`), so they are at once
determinants of the small numbers `l i (y j)` — which is how they are bounded at a place — and
linear forms in the Plücker coordinates of `y` with coefficients the minors of the coefficient
matrix of `l` — which is how they are bounded from below.

## Main definitions

* `Set.powersetCard.omitOne`: the `n`-element subset of an `(n+1)`-element `ι` omitting one index.
* `exteriorPower.wedgeFormCoeff`: the coefficient tuple of the wedge of the forms indexed by an
  `n`-subset, as a linear form on the Plücker coordinates.

## Main results

* `Submodule.exists_linearIndependent_fin`: a span of rank `n` is spanned by `n` independent
  members of the set.
* `Submodule.exists_normal`: the normal vector of a hyperplane, with the vanishing dictionary
  between its coordinates and the Plücker coordinates of a basis.
* `exteriorPower.plucker_pi_apply`: Laplace's identity for a transformed family.
* `exteriorPower.apply_plucker_le`, `exteriorPower.apply_plucker_pi_le` and
  `exteriorPower.apply_plucker_pi_le_of_isNonarchimedean`: the local bound on a transformed
  Plücker coordinate from local bounds on the values of the forms.

## Implementation notes

⚠ **The normal vector is not produced by a dimension count alone.** Only the inclusion
`V ⊆ ker ζ` is free — it is membership in the annihilator — and the reverse inclusion is a
comparison of ranks, for which the useful form is `Submodule.finrank_lt`: a proper submodule of
`Kⁿ⁺¹` has rank at most `n`, so `V` and `ker ζ` agree as soon as `ζ ≠ 0`. No rank-nullity
computation and no surjectivity of the functional appears.

⚠ **The vanishing dictionary is where the choice of basis disappears.** Layer 3.5 delivers *its
own* basis of `V`; the basis at hand is another one, and the two Plücker tuples differ by a
nonzero scalar because they define the same Plücker point (`Submodule.pluckerPoint_span_range`
and the injectivity of `Projectivization.mk` up to scalars). Only the *supports* are compared,
so the scalar and the sign at each index — Schmidt's involution `τ` — are both harmless.

⚠ **The transformed coordinates are a transpose away from Laplace's identity.** `plucker_apply`
reads the rows of a family along the columns of a subset, `wedgeForms_plucker` reads the forms
along the rows; the two matrices are transposes of each other, so `Matrix.det_transpose` is the
whole proof.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
(7.16), (7.17) and Lemma 7.5.21; W. M. Schmidt, *On heights of algebraic subspaces and
diophantine problems*, Ann. of Math. 85 (1967), §1.

This is Layer 5.4 of the `DiophantineApproximation` roadmap.
-/

section

noncomputable section

open Finset Module exteriorPower Matrix

namespace Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **A span of rank `n` is spanned by `n` independent members of the set.** -/
theorem exists_linearIndependent_fin {s : Set V} {n : ℕ} (hs : finrank K (span K s) = n) :
    ∃ y : Fin n → V, (∀ j, y j ∈ s) ∧ LinearIndependent K y ∧
      span K (Set.range y) = span K s := by
  classical
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent K s
  have hrange : Set.range ((↑) : b → V) = b := Subtype.range_coe
  have hfin : Fintype b := by
    have : FiniteDimensional K (span K (Set.range ((↑) : b → V))) := inferInstance
    exact (hbli.setFinite).fintype
  have hcard : Fintype.card b = n := by
    have hbas : Basis b K (span K (Set.range ((↑) : b → V))) := Basis.span hbli
    have hfr := finrank_eq_card_basis hbas
    rw [hrange] at hfr
    rw [← hs, ← hbspan, hfr]
  obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hcard
  have hr : Set.range (fun j ↦ ((e.symm j : b) : V)) = b := by
    rw [show (fun j ↦ ((e.symm j : b) : V)) = Subtype.val ∘ e.symm from rfl,
      Set.range_comp, e.symm.range_eq_univ, Set.image_univ, hrange]
  exact ⟨fun j ↦ ((e.symm j : b) : V), fun j ↦ hbsub (e.symm j).2,
    hbli.comp _ e.symm.injective, by rw [hr]; exact hbspan⟩

end Submodule

namespace Set.powersetCard

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- **The `n`-element subset that omits one index**, when `ι` has `n + 1` members. -/
def omitOne (hlk : 1 + n = Fintype.card ι) (k : ι) : Set.powersetCard ι n :=
  (Set.powersetCard.compl hlk).symm (Set.powersetCard.ofSingleton k)

theorem compl_omitOne (hlk : 1 + n = Fintype.card ι) (k : ι) :
    Set.powersetCard.compl hlk (omitOne hlk k) = Set.powersetCard.ofSingleton k :=
  Equiv.apply_symm_apply _ _

@[simp]
theorem coe_omitOne (hlk : 1 + n = Fintype.card ι) (k : ι) :
    ((omitOne hlk k : Set.powersetCard ι n) : Finset ι) = ({k}ᶜ : Finset ι) := rfl

end Set.powersetCard

namespace exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ}

/-- **The Plücker coordinates of a transformed family are the wedges of the forms at the
Plücker point.** This is Laplace's identity read in the other direction: transforming the
family by a system of forms and taking minors is applying the wedges of the forms. -/
theorem plucker_pi_apply (l : ι → Dual K (ι → K)) (y : Fin n → ι → K)
    (s : Set.powersetCard ι n) :
    plucker n (fun j i ↦ l i (y j)) s = wedgeForms l n s (plucker n y) := by
  rw [plucker_apply, wedgeForms_plucker, ← Matrix.det_transpose]
  rfl

/-- The coefficient tuple of the wedge of the forms indexed by `s`: its value at `t` is the
minor of the coefficient matrix of the forms cut out by the rows `s` and the columns `t`. -/
def wedgeFormCoeff (l : ι → Dual K (ι → K)) (n : ℕ) (s : Set.powersetCard ι n) :
    Set.powersetCard ι n → K :=
  plucker n fun a j ↦ l (Set.powersetCard.ofFinEmbEquiv.symm s a) (Pi.basisFun K ι j)

/-- The wedge of the forms indexed by `s`, read as a linear form in the Plücker coordinates. -/
theorem wedgeForms_eq_sum (l : ι → Dual K (ι → K)) (n : ℕ) (s : Set.powersetCard ι n)
    (z : Set.powersetCard ι n → K) :
    wedgeForms l n s z = ∑ t, wedgeFormCoeff l n s t * z t :=
  wedgeForm_apply n _ z

/-- **The coefficient tuple of a wedge of independent forms is nonzero.** -/
theorem wedgeCoeff_ne_zero {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l)
    (s : Set.powersetCard ι n) : wedgeFormCoeff l n s ≠ 0 := by
  intro h
  refine (linearIndependent_wedgeForms hl n).ne_zero s (LinearMap.ext fun z ↦ ?_)
  rw [wedgeForms_eq_sum]
  simp [show ∀ t, wedgeFormCoeff l n s t = 0 from fun t ↦ congrFun h t]

/-- **The transformed Plücker coordinates are bounded by the products of the local bounds on
the values of the forms**, with a factorial at an archimedean place. -/
theorem apply_plucker_pi_le (v : AbsoluteValue K ℝ) (l : ι → Dual K (ι → K))
    (y : Fin n → ι → K) {b : ι → ℝ} (hb : ∀ i j, v (l i (y j)) ≤ b i)
    (s : Set.powersetCard ι n) :
    v (plucker n (fun j i ↦ l i (y j)) s)
      ≤ n.factorial * ∏ i ∈ (s : Finset ι), b i := by
  rw [plucker_apply]
  refine AbsoluteValue.apply_det_le v _ fun σ ↦ ?_
  rw [← Set.powersetCard.prod_comp_ofFinEmbEquiv_symm s b]
  exact Finset.prod_le_prod₀ (fun a _ ↦ v.nonneg _) fun a _ ↦ hb _ _

/-- **A Plücker coordinate is bounded by the products of the local bounds on the entries**, with
a factorial at an archimedean place. -/
theorem apply_plucker_le (v : AbsoluteValue K ℝ) (y : Fin n → ι → K) {b : ι → ℝ}
    (hb : ∀ i j, v (y j i) ≤ b i) (s : Set.powersetCard ι n) :
    v (plucker n y s) ≤ n.factorial * ∏ i ∈ (s : Finset ι), b i := by
  rw [plucker_apply]
  refine AbsoluteValue.apply_det_le v _ fun σ ↦ ?_
  rw [← Set.powersetCard.prod_comp_ofFinEmbEquiv_symm s b]
  exact Finset.prod_le_prod₀ (fun a _ ↦ v.nonneg _) fun a _ ↦ hb _ _

/-- The nonarchimedean companion of `exteriorPower.apply_plucker_pi_le`: no factorial. -/
theorem apply_plucker_pi_le_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (l : ι → Dual K (ι → K)) (y : Fin n → ι → K) {b : ι → ℝ} (hb0 : ∀ i, 0 ≤ b i)
    (hb : ∀ i j, v (l i (y j)) ≤ b i) (s : Set.powersetCard ι n) :
    v (plucker n (fun j i ↦ l i (y j)) s) ≤ ∏ i ∈ (s : Finset ι), b i := by
  rw [plucker_apply]
  refine AbsoluteValue.apply_det_le_of_isNonarchimedean hv _
    (Finset.prod_nonneg fun i _ ↦ hb0 i) fun σ ↦ ?_
  rw [← Set.powersetCard.prod_comp_ofFinEmbEquiv_symm s b]
  exact Finset.prod_le_prod₀ (fun a _ ↦ v.nonneg _) fun a _ ↦ hb _ _

end exteriorPower

namespace Submodule

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ}

theorem exists_normal {V : Submodule K (ι → K)} {y : Fin n → ι → K}
    (hy : LinearIndependent K y) (hVy : span K (Set.range y) = V)
    (hlk : 1 + n = Fintype.card ι) :
    ∃ ζ : ι → K, ζ ≠ 0 ∧ (∀ x, x ∈ V ↔ ζ ⬝ᵥ x = 0) ∧
      ∀ k : ι, (plucker n y (Set.powersetCard.omitOne hlk k) = 0 ↔ ζ k = 0) := by
  have hV : finrank K V = n := by
    rw [← hVy]
    exact (finrank_span_eq_card hy).trans (Fintype.card_fin n)
  obtain ⟨v, w, c, hc, hv, hw, hspanv, hspanw, hpl⟩ :=
    exists_plucker_eq_plucker_compl V hV hlk
  refine ⟨w 0, hw.ne_zero 0, ?_, ?_⟩
  · -- the kernel description
    have hmem : ∀ x ∈ V, w 0 ⬝ᵥ x = 0 := by
      intro x hx
      have hz : w 0 ∈ V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap := by
        rw [← hspanw]; exact subset_span ⟨0, rfl⟩
      rw [mem_comap_piEquiv_dualAnnihilator] at hz
      rw [dotProduct_comm]
      exact hz x hx
    have hf0 : Module.piEquiv ι K K (w 0) ≠ 0 := by
      simpa using (Module.piEquiv ι K K).map_eq_zero_iff.not.mpr (hw.ne_zero 0)
    have hle : V ≤ LinearMap.ker (Module.piEquiv ι K K (w 0)) := by
      intro x hx
      simp only [LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul]
      have := hmem x hx
      rw [dotProduct_comm] at this
      simpa [dotProduct] using this
    have hlt : finrank K (LinearMap.ker (Module.piEquiv ι K K (w 0))) < Fintype.card ι := by
      have := Submodule.finrank_lt (K := K) (V := ι → K)
        (s := LinearMap.ker (Module.piEquiv ι K K (w 0))) (by rwa [Ne, LinearMap.ker_eq_top])
      rwa [finrank_fintype_fun_eq_card] at this
    have heq : V = LinearMap.ker (Module.piEquiv ι K K (w 0)) :=
      Submodule.eq_of_le_of_finrank_le hle (by rw [hV]; omega)
    intro x
    rw [heq]
    simp only [LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul]
    rw [dotProduct_comm]
    simp [dotProduct]
  · intro k
    have h1 : finrank K (span K (Set.range y)) = n := by rw [hVy]; exact hV
    have h2 : finrank K (span K (Set.range v)) = n := by rw [hspanv]; exact hV
    have hpt : Projectivization.mk K (plucker n y) (plucker_ne_zero hy)
        = Projectivization.mk K (plucker n v) (plucker_ne_zero hv) := by
      rw [← pluckerPoint_span_range hy h1, ← pluckerPoint_span_range hv h2]
      exact pluckerPoint_congr (hVy.trans hspanv.symm) h1 h2
    obtain ⟨lam, hlam⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 hpt
    have hlam0 : lam ≠ 0 := by
      rintro rfl
      exact plucker_ne_zero hy (by simpa using hlam.symm)
    have hw' : w = ![w 0] := by
      funext i
      fin_cases i
      rfl
    have hpw : plucker 1 w (Set.powersetCard.ofSingleton k) = w 0 k := by
      rw [hw']
      exact plucker_one_ofSingleton (w 0) k
    have hvk := hpl (Set.powersetCard.omitOne hlk k)
    rw [Set.powersetCard.compl_omitOne, hpw] at hvk
    have hyk : plucker n y (Set.powersetCard.omitOne hlk k)
        = lam * plucker n v (Set.powersetCard.omitOne hlk k) := by
      rw [← hlam]
      rfl
    rw [hyk]
    rcases hvk with h | h <;> rw [h] <;>
      simp [hlam0, hc]

end Submodule

end
end
end Upstream101

-- Upstream file DiophantineApproximation/LinearFormValue.lean
section Upstream102
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/



/-!
# Liouville's inequality for the value of a linear form

A nonzero element of a number field is not small at one place unless it is large at another: that
is the fundamental inequality of Bombieri–Gubler (1.8). This file records the form of it that the
Subspace Theorem's Step III needs, where the element is the value `∑ s, a s * z s` of a linear
form and what has to be bounded is the **local factor of the point `z`**, not the element itself.

For a tuple `b` one of whose subsums over a `Finset` `t` is nonzero, at every place the local
factor `⨆ p, |b p|` is at most `(#t) ^ [K : ℚ]` times the height of `b` times the local value of
the subsum. Applied to the multiplication table `b (s, s') = a s * z s'` and the diagonal, this
reads

```text
(⨆ s, |a s|_v) * (⨆ s, |z s|_v)  ≤  (#ρ) ^ [K : ℚ] * H(a) * H(z) * |∑ s, a s * z s|_v ,
```

a two-sided statement: the value of the form is small at `v` only if the point is small at `v`
in the projective sense, with a constant that depends on the coefficients only through their
height.

## Main results

* `NumberField.InfinitePlace.iSup_pow_mult_le_of_sum_ne_zero` and
  `NumberField.FinitePlace.iSup_le_of_sum_ne_zero`: the bound for a subsum of a tuple.
* `NumberField.InfinitePlace.iSup_mul_iSup_pow_mult_le` and
  `NumberField.FinitePlace.iSup_mul_iSup_le`: the bound for the value of a linear form.
* `NumberField.FinitePlace.hasFiniteMulSupport_iSup_wedge`: the local factor of a nonzero tuple is `1`
  at all but finitely many finite places, in the `FinitePlace` indexing. Mathlib proves this only
  for the `nonarchAbsVal` indexing, and privately.
* `NumberField.prod_le_finprod_of_one_le` and `NumberField.finprod_le_prod_of_le_one_outside`:
  the two comparisons between a `finprod` over the finite places and a subproduct.

An acceptance test at the end of the file machine-checks that the book's form of the inequality is
false: over `ℚ` the tuple `![N, 0]` has projective height `1` and the value `N` of the first
coordinate form has height `|N|`.

## Implementation notes

⚠ **The product formula is not used, and the normalization carries it.** The proof divides the
tuple by the value of the subsum, which leaves the height unchanged
(`Height.mulHeight_smul_eq_mulHeight`) — that invariance *is* the product formula — and then
reads off that every local factor of the normalized tuple is at least `(#t)⁻¹` at an infinite
place and at least `1` at a finite one, because the entries sum to `1`. The height of a tuple
whose local factors are bounded below everywhere bounds each of them above. No `finprod` is ever
split at a place.

⚠ **Bombieri–Gubler's form of the inequality is not the one that is true.** The proof of Lemma
7.5.21 bounds `h(D_{vi})` — the height of the single number `L̂_{vi}(w)` — by `h(V(Q)) + C₇`.
That cannot hold: the left-hand side changes when `w` is rescaled and the right-hand side does
not, and over `ℚ` the vector `w = (N, 0)` has `h(V) = 0` and `h(w_0) = log N`. What is true, and
what the proof needs, is the displayed inequality above, in which the local factor of `z` appears
on the left and the *projective* height of `z` on the right. It is also **stronger** than what
the book extracts: summing it over `S` costs `|S| - 1` powers of the height of the subspace and
not `|S|`, because the local factors of `z` at the places of `S` multiply to at least its height.

⚠ **The archimedean count is the number of terms, not the number of variables.** Only the
diagonal of the multiplication table is summed, so `#t = #ρ` and not `#ρ ^ 2`; at a
nonarchimedean place there is no count at all, and the constant is a power of `#t` over the
archimedean places only, which is `(#t) ^ totalWeight K`.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
(1.8) and Lemma 7.5.21.

This is Layer 5.4 of the `DiophantineApproximation` roadmap.
-/

section

noncomputable section

open Finset Real Height

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

section FiniteSupport

variable {ι : Type*} [Finite ι]

/-- The local factor of a nonzero tuple is `1` at all but finitely many finite places. -/
theorem FinitePlace.hasFiniteMulSupport_iSup_wedge {x : ι → K} (hx : x ≠ 0) :
    (fun v : FinitePlace K ↦ ⨆ i, v (x i)).HasFiniteMulSupport := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  have hsub : Function.mulSupport (fun v : FinitePlace K ↦ ⨆ i, v (x i))
      ⊆ ⋃ i ∈ {i : ι | x i ≠ 0}, Function.mulSupport (fun v : FinitePlace K ↦ v (x i)) := by
    intro v hv
    by_contra hc
    refine hv ?_
    simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not,
      Set.mem_ofPred_eq] at hc
    have hall : ∀ i, v (x i) ≤ 1 := by
      intro i
      rcases eq_or_ne (x i) 0 with h | h
      · rw [h, map_zero]; exact zero_le_one
      · exact le_of_eq (hc i h)
    have h1 : v (x i₀) = 1 := hc i₀ hi₀
    refine le_antisymm (Real.iSup_le hall zero_le_one) ?_
    rw [← h1]
    exact Finite.le_ciSup_of_le i₀ le_rfl
  exact Set.Finite.subset
    (Set.Finite.biUnion (Set.toFinite _) fun i hi ↦ FinitePlace.hasFiniteMulSupport hi) hsub

/-- A subproduct of factors `≥ 1` is at most the whole `finprod`. -/
theorem prod_le_finprod_of_one_le {α : Type*} {f : α → ℝ} (s : Finset α) (hf : ∀ a, 1 ≤ f a)
    (hfin : Function.HasFiniteMulSupport f) : ∏ a ∈ s, f a ≤ ∏ᶠ a, f a := by
  have h1 : Function.HasFiniteMulSupport ((s : Set α).mulIndicator f) := by
    refine Set.Finite.subset s.finite_toSet fun a ha ↦ ?_
    simp only [Function.mem_mulSupport, Set.mulIndicator_apply_ne_one] at ha
    exact ha.1
  have h2 : (∏ᶠ a, (s : Set α).mulIndicator f a) = ∏ a ∈ s, f a := by
    rw [← finprod_mem_def, finprod_mem_coe_finset]
  rw [← h2]
  exact finprod_le_finprod₀ h1
    (fun a ↦ le_trans zero_le_one (Set.one_le_mulIndicator (fun b _ ↦ hf b) a)) hfin
    (Set.mulIndicator_le_self' fun b _ ↦ hf b)

/-- A `finprod` of nonnegative factors that are at most `1` outside a `Finset` is at most the
subproduct over that `Finset`. -/
theorem finprod_le_prod_of_le_one_outside {α : Type*} {f : α → ℝ} (s : Finset α)
    (hf0 : ∀ a, 0 ≤ f a) (hf : ∀ a ∉ s, f a ≤ 1) (hfin : Function.HasFiniteMulSupport f) :
    ∏ᶠ a, f a ≤ ∏ a ∈ s, f a := by
  have h1 : Function.HasFiniteMulSupport ((s : Set α).mulIndicator f) := by
    refine Set.Finite.subset s.finite_toSet fun a ha ↦ ?_
    simp only [Function.mem_mulSupport, Set.mulIndicator_apply_ne_one] at ha
    exact ha.1
  have h2 : (∏ᶠ a, (s : Set α).mulIndicator f a) = ∏ a ∈ s, f a := by
    rw [← finprod_mem_def, finprod_mem_coe_finset]
  rw [← h2]
  refine finprod_le_finprod₀ hfin hf0 h1 fun a ↦ ?_
  by_cases ha : a ∈ s
  · rw [Set.mulIndicator_of_mem (by exact_mod_cast ha)]
  · rw [Set.mulIndicator_of_notMem (by exact_mod_cast ha)]
    exact hf a ha

end FiniteSupport

/-!
### Liouville's inequality for the value of a linear form
-/

section LinearForm

variable {ρ : Type*} [Finite ρ] [Nonempty ρ]

omit [Nonempty ρ] [NumberField K] in
/-- The local factor of a tuple whose entries sum to `1` over `t` is at least `(#t)⁻¹`. -/
private theorem inv_card_le_iSup_infinite (w : InfinitePlace K) {b : ρ → K} {t : Finset ρ}
    (ht : ∑ p ∈ t, b p = 1) : ((#t : ℝ))⁻¹ ≤ ⨆ p, w (b p) := by
  have hb : ∀ p, w (b p) ≤ ⨆ q, w (b q) := fun p ↦ Finite.le_ciSup_of_le p le_rfl
  have h1 : (1 : ℝ) ≤ ∑ p ∈ t, w (b p) := by
    calc (1 : ℝ) = w (∑ p ∈ t, b p) := by rw [ht, map_one]
      _ ≤ ∑ p ∈ t, w (b p) := w.1.sum_le _ _
  have h2 : ∑ p ∈ t, w (b p) ≤ (#t : ℝ) * ⨆ q, w (b q) := by
    calc ∑ p ∈ t, w (b p) ≤ ∑ _p ∈ t, ⨆ q, w (b q) := Finset.sum_le_sum fun p _ ↦ hb p
      _ = (#t : ℝ) * ⨆ q, w (b q) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : 0 < (#t : ℝ) := by
    rcases Finset.eq_empty_or_nonempty t with rfl | hne
    · simp at ht
    · exact_mod_cast Finset.card_pos.mpr hne
  rw [inv_le_iff_one_le_mul₀ hcard]
  linarith

/-- The local factor at a finite place of a tuple whose entries sum to `1` over `t` is at
least `1`: the ultrametric inequality needs no count of the terms. -/
private theorem one_le_iSup_finite (w : FinitePlace K) {b : ρ → K} {t : Finset ρ}
    (ht : ∑ p ∈ t, b p = 1) : (1 : ℝ) ≤ ⨆ p, w (b p) := by
  have hb : ∀ p, w (b p) ≤ ⨆ q, w (b q) := fun p ↦ Finite.le_ciSup_of_le p le_rfl
  have key : w (∑ p ∈ t, b p) ≤ ⨆ q, w (b q) := by
    refine Finset.sum_induction b (fun y ↦ w y ≤ ⨆ q, w (b q))
      (fun a c ha hc ↦ (w.add_le a c).trans (max_le ha hc)) ?_ (fun p _ ↦ hb p)
    have : (0 : ℝ) ≤ ⨆ q, w (b q) := le_trans (w.1.nonneg _) (hb Classical.ofNonempty)
    simpa using this
  rw [ht, map_one] at key
  exact key

/-- The data attached to a tuple with a nonzero subsum: its normalization `D⁻¹ • b` is nonzero,
its entries sum to `1` over `t`, its height is that of `b`, and its local factors are those of
`b` divided by the local value of the subsum. -/
private theorem normalization {b : ρ → K} {t : Finset ρ} (hD : ∑ p ∈ t, b p ≠ 0) :
    (1 : ℝ) ≤ (#t : ℝ) ∧ ((∑ p ∈ t, b p)⁻¹ • b) ≠ 0 ∧
      (∑ p ∈ t, ((∑ p ∈ t, b p)⁻¹ • b) p) = 1 ∧
      Height.mulHeight ((∑ p ∈ t, b p)⁻¹ • b) = Height.mulHeight b ∧
      (∀ u : InfinitePlace K, ((#t : ℝ))⁻¹ ≤ ⨆ p, u (((∑ p ∈ t, b p)⁻¹ • b) p)) ∧
      (∀ u : FinitePlace K, (1 : ℝ) ≤ ⨆ p, u (((∑ p ∈ t, b p)⁻¹ • b) p)) ∧
      (∀ u : InfinitePlace K, (⨆ p, u (((∑ p ∈ t, b p)⁻¹ • b) p))
        = (u (∑ p ∈ t, b p))⁻¹ * ⨆ p, u (b p)) ∧
      ∀ u : FinitePlace K, (⨆ p, u (((∑ p ∈ t, b p)⁻¹ • b) p))
        = (u (∑ p ∈ t, b p))⁻¹ * ⨆ p, u (b p) := by
  have hb : b ≠ 0 := fun h ↦ hD (by simp [h])
  have hz : ((∑ p ∈ t, b p)⁻¹ • b) ≠ 0 := smul_ne_zero (inv_ne_zero hD) hb
  have hsum : (∑ p ∈ t, ((∑ p ∈ t, b p)⁻¹ • b) p) = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hD
  have hcard : (1 : ℝ) ≤ (#t : ℝ) := by
    rcases Finset.eq_empty_or_nonempty t with rfl | hne
    · simp at hsum
    · exact_mod_cast Finset.card_pos.mpr hne
  refine ⟨hcard, hz, hsum, Height.mulHeight_smul_eq_mulHeight b (inv_ne_zero hD),
    fun u ↦ inv_card_le_iSup_infinite u hsum, fun u ↦ one_le_iSup_finite u hsum,
    fun u ↦ ?_, fun u ↦ ?_⟩
  · have hp : ∀ p, u (((∑ p ∈ t, b p)⁻¹ • b) p) = (u (∑ p ∈ t, b p))⁻¹ * u (b p) := fun p ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    simp only [hp]
    exact (Real.mul_iSup_of_nonneg (by positivity) _).symm
  · have hp : ∀ p, u (((∑ p ∈ t, b p)⁻¹ • b) p) = (u (∑ p ∈ t, b p))⁻¹ * u (b p) := fun p ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    simp only [hp]
    exact (Real.mul_iSup_of_nonneg (by positivity) _).symm

omit [Nonempty ρ] in
/-- **The local factor is bounded by the height once it is bounded below everywhere.** If the
local factors of `z` are at least `c ≤ 1` at the infinite places and at least `1` at the finite
ones, then at any one place the local factor is at most `c ^ (-totalWeight)` times the height. -/
private theorem bound_of_local_lower {z : ρ → K} (hz : z ≠ 0) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hinf : ∀ u : InfinitePlace K, c ≤ ⨆ p, u (z p))
    (hfin : ∀ u : FinitePlace K, (1 : ℝ) ≤ ⨆ p, u (z p)) :
    (∀ w : InfinitePlace K,
        (⨆ p, w (z p)) ^ w.mult ≤ (c⁻¹) ^ Height.totalWeight K * Height.mulHeight z) ∧
      ∀ w : FinitePlace K,
        (⨆ p, w (z p)) ≤ (c⁻¹) ^ Height.totalWeight K * Height.mulHeight z := by
  classical
  have hHeq : Height.mulHeight z
      = (∏ u : InfinitePlace K, (⨆ p, u (z p)) ^ u.mult) * ∏ᶠ u : FinitePlace K, ⨆ p, u (z p) :=
    NumberField.mulHeight_eq hz
  have hfinC : Function.HasFiniteMulSupport (fun u : FinitePlace K ↦ ⨆ p, u (z p)) :=
    FinitePlace.hasFiniteMulSupport_iSup_wedge hz
  have hcpow : (0 : ℝ) < c ^ Height.totalWeight K := pow_pos hc0 _
  have hprodC : (1 : ℝ) ≤ ∏ᶠ u : FinitePlace K, ⨆ p, u (z p) := one_le_finprod hfin
  have hsum : ∀ s : Finset (InfinitePlace K),
      c ^ (∑ u ∈ s, u.mult) ≤ ∏ u ∈ s, (⨆ p, u (z p)) ^ u.mult := by
    intro s
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun u _ ↦ pow_nonneg hc0.le _)
      fun u _ ↦ pow_le_pow_left₀ hc0.le (hinf u) _
  have htw : Height.totalWeight K = ∑ u : InfinitePlace K, u.mult :=
    NumberField.totalWeight_eq_sum_mult K
  constructor
  · intro w
    have herase : ∑ u ∈ univ.erase w, u.mult ≤ Height.totalWeight K := by
      rw [htw]
      exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    have hsplit : (∏ u : InfinitePlace K, (⨆ p, u (z p)) ^ u.mult)
        = (⨆ p, w (z p)) ^ w.mult * ∏ u ∈ univ.erase w, (⨆ p, u (z p)) ^ u.mult :=
      (Finset.mul_prod_erase _ _ (mem_univ w)).symm
    have hlow : c ^ Height.totalWeight K * (⨆ p, w (z p)) ^ w.mult
        ≤ ∏ u : InfinitePlace K, (⨆ p, u (z p)) ^ u.mult := by
      rw [hsplit]
      have h1 : c ^ Height.totalWeight K ≤ c ^ (∑ u ∈ univ.erase w, u.mult) :=
        pow_le_pow_of_le_one hc0.le hc1 herase
      have h2 := hsum (univ.erase w)
      have h3 : (0 : ℝ) ≤ (⨆ p, w (z p)) ^ w.mult :=
        pow_nonneg (le_trans hc0.le (hinf w)) _
      nlinarith [hcpow, h1.trans h2]
    have hfinal : c ^ Height.totalWeight K * (⨆ p, w (z p)) ^ w.mult ≤ Height.mulHeight z := by
      rw [hHeq]
      have hnn := Finset.prod_nonneg
        (fun u (_ : u ∈ (univ : Finset (InfinitePlace K))) ↦
          pow_nonneg (le_trans hc0.le (hinf u)) u.mult)
      nlinarith [hlow, hprodC, hnn]
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ hcpow, mul_comm]
    exact hfinal
  · intro w
    have hlow : c ^ Height.totalWeight K ≤ ∏ u : InfinitePlace K, (⨆ p, u (z p)) ^ u.mult := by
      have := hsum univ
      rwa [← htw] at this
    have hCw : (⨆ p, w (z p)) ≤ ∏ᶠ u : FinitePlace K, ⨆ p, u (z p) := by
      have := prod_le_finprod_of_one_le (f := fun u : FinitePlace K ↦ ⨆ p, u (z p)) {w} hfin hfinC
      simpa using this
    have hfinal : c ^ Height.totalWeight K * (⨆ p, w (z p)) ≤ Height.mulHeight z := by
      rw [hHeq]
      nlinarith [hlow, hCw, hcpow, le_trans zero_le_one (hfin w)]
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ hcpow, mul_comm]
    exact hfinal

/-- **Liouville's inequality for the value of a linear form** (the lower bound of
Bombieri–Gubler (1.8), read on a subsum of a tuple). If a subsum over `t` of the entries of a
tuple `b` is nonzero, then at every infinite place the local factor of `b` is at most the height
of `b` times that value, up to the number of terms. -/
theorem InfinitePlace.iSup_pow_mult_le_of_sum_ne_zero (w : InfinitePlace K) (b : ρ → K)
    (t : Finset ρ) (hD : ∑ p ∈ t, b p ≠ 0) :
    (⨆ p, w (b p)) ^ w.mult
      ≤ (#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b * w (∑ p ∈ t, b p) ^ w.mult := by
  obtain ⟨hcard, hz, hsum, hHeq, hinf, hfin, hscaleI, hscaleF⟩ := normalization hD
  obtain ⟨key, -⟩ := bound_of_local_lower hz (c := ((#t : ℝ))⁻¹)
    (by positivity) ((inv_le_one₀ (lt_of_lt_of_le zero_lt_one hcard)).mpr hcard) hinf hfin
  have hw : (0 : ℝ) < w (∑ p ∈ t, b p) := by
    simpa using (InfinitePlace.pos_iff (w := w)).mpr hD
  have hk := key w
  rw [hscaleI w, hHeq, inv_inv, mul_pow] at hk
  calc (⨆ p, w (b p)) ^ w.mult
      = ((w (∑ p ∈ t, b p))⁻¹ ^ w.mult * (⨆ p, w (b p)) ^ w.mult)
          * w (∑ p ∈ t, b p) ^ w.mult := by
        rw [mul_comm _ ((⨆ p, w (b p)) ^ w.mult), mul_assoc, ← mul_pow,
          inv_mul_cancel₀ hw.ne', one_pow, mul_one]
    _ ≤ ((#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b) * w (∑ p ∈ t, b p) ^ w.mult :=
        mul_le_mul_of_nonneg_right hk (pow_nonneg hw.le _)
    _ = (#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b * w (∑ p ∈ t, b p) ^ w.mult := rfl

/-- The finite-place companion of
`NumberField.InfinitePlace.iSup_pow_mult_le_of_sum_ne_zero`. -/
theorem FinitePlace.iSup_le_of_sum_ne_zero (w : FinitePlace K) (b : ρ → K)
    (t : Finset ρ) (hD : ∑ p ∈ t, b p ≠ 0) :
    (⨆ p, w (b p)) ≤ (#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b * w (∑ p ∈ t, b p) := by
  obtain ⟨hcard, hz, hsum, hHeq, hinf, hfin, hscaleI, hscaleF⟩ := normalization hD
  obtain ⟨-, key⟩ := bound_of_local_lower hz (c := ((#t : ℝ))⁻¹)
    (by positivity) ((inv_le_one₀ (lt_of_lt_of_le zero_lt_one hcard)).mpr hcard) hinf hfin
  have hw : (0 : ℝ) < w (∑ p ∈ t, b p) := FinitePlace.pos_iff.mpr hD
  have hk := key w
  rw [hscaleF w, hHeq, inv_inv] at hk
  calc (⨆ p, w (b p))
      = ((w (∑ p ∈ t, b p))⁻¹ * ⨆ p, w (b p)) * w (∑ p ∈ t, b p) := by
        rw [mul_comm _ (⨆ p, w (b p)), mul_assoc, inv_mul_cancel₀ hw.ne', mul_one]
    _ ≤ ((#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b) * w (∑ p ∈ t, b p) :=
        mul_le_mul_of_nonneg_right hk hw.le
    _ = (#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b * w (∑ p ∈ t, b p) := rfl

/-! ### The form read on its coefficients and its point -/

section DotProduct

variable {σ : Type*} [Fintype σ] [Nonempty σ]

omit [Nonempty σ] in
/-- The data shared by the two places: the diagonal of the multiplication table. -/
private theorem diagonal_data (a z : σ → K) (hD : ∑ s, a s * z s ≠ 0) :
    ∃ t : Finset (σ × σ), #t = Fintype.card σ ∧
      (∑ p ∈ t, (fun p : σ × σ ↦ a p.1 * z p.2) p) = ∑ s, a s * z s ∧
      Height.mulHeight (fun p : σ × σ ↦ a p.1 * z p.2)
        = Height.mulHeight a * Height.mulHeight z := by
  classical
  have ha : a ≠ 0 := fun h ↦ hD (by simp [h])
  have hz : z ≠ 0 := fun h ↦ hD (by simp [h])
  refine ⟨Finset.univ.image fun s ↦ (s, s), ?_, ?_, Height.mulHeight_fun_mul_eq ha hz⟩
  · rw [Finset.card_image_of_injective _ (fun s t h ↦ (Prod.mk.injEq .. ▸ h).1),
      Finset.card_univ]
  · rw [Finset.sum_image (fun s _ t _ h ↦ (Prod.mk.injEq .. ▸ h).1)]

/-- **Liouville's inequality for the value of a linear form**, at an infinite place: the product
of the local factors of the coefficient tuple and of the point is at most the height of the two
tuples times the local value of the form. -/
theorem InfinitePlace.iSup_mul_iSup_pow_mult_le (w : InfinitePlace K) (a z : σ → K)
    (hD : ∑ s, a s * z s ≠ 0) :
    ((⨆ s, w (a s)) * ⨆ s, w (z s)) ^ w.mult
      ≤ (Fintype.card σ : ℝ) ^ Height.totalWeight K
        * (Height.mulHeight a * Height.mulHeight z) * w (∑ s, a s * z s) ^ w.mult := by
  obtain ⟨t, hcard, hsum, hH⟩ := diagonal_data a z hD
  have key := InfinitePlace.iSup_pow_mult_le_of_sum_ne_zero w
    (fun p : σ × σ ↦ a p.1 * z p.2) t (by rw [hsum]; exact hD)
  rwa [hsum, hcard, hH, Real.iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg w a z] at key

/-- The finite-place companion of `NumberField.InfinitePlace.iSup_mul_iSup_pow_mult_le`. -/
theorem FinitePlace.iSup_mul_iSup_le (w : FinitePlace K) (a z : σ → K)
    (hD : ∑ s, a s * z s ≠ 0) :
    ((⨆ s, w (a s)) * ⨆ s, w (z s))
      ≤ (Fintype.card σ : ℝ) ^ Height.totalWeight K
        * (Height.mulHeight a * Height.mulHeight z) * w (∑ s, a s * z s) := by
  obtain ⟨t, hcard, hsum, hH⟩ := diagonal_data a z hD
  have key := FinitePlace.iSup_le_of_sum_ne_zero w
    (fun p : σ × σ ↦ a p.1 * z p.2) t (by rw [hsum]; exact hD)
  rwa [hsum, hcard, hH, Real.iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg w a z] at key

end DotProduct

end LinearForm

end NumberField

/-!
### Acceptance criteria

That the book's form of the inequality is false, and that no constant repairs it.
-/

section Examples

/-- **Bombieri–Gubler's `h(D_{v i}) ≤ h(V(Q)) + C₇` holds for no constant.** Over `ℚ`, take the
first coordinate form `a = ![1, 0]` and the point `z = ![N, 0]`. The value of the form is `N`,
whose height is `|N|` and grows without bound, while the **projective** height of `z` is `1`,
whatever `N` is: scaling a tuple does not change it. The inequality proved above puts the *local
factor* of `z` on the left instead, and is invariant under the same scaling as its right-hand
side. -/
example (N : ℤ) (hN : N ≠ 0) :
    (∑ s, (![(1 : ℚ), 0]) s * (![(N : ℚ), 0]) s) = (N : ℚ) ∧
      Height.mulHeight (![(N : ℚ), 0]) = 1 ∧
      Height.mulHeight₁ ((N : ℚ)) = (N.natAbs : ℝ) := by
  refine ⟨by simp [Fin.sum_univ_two], ?_, ?_⟩
  · have h1 : (![(N : ℚ), 0]) = (N : ℚ) • (![(1 : ℚ), 0]) := by
      funext i
      fin_cases i <;> simp
    rw [h1, Height.mulHeight_smul_eq_mulHeight _ (by exact_mod_cast hN)]
    have hgcd : (Finset.univ.gcd (![(1 : ℤ), 0])) = 1 := by decide
    have key := Rat.mulHeight_eq_max_abs_of_gcd_eq_one hgcd
    have hcast : ((↑) : ℤ → ℚ) ∘ (![(1 : ℤ), 0]) = ![(1 : ℚ), 0] := by
      funext i
      fin_cases i <;> simp
    rw [hcast] at key
    rw [key]
    have hone : (⨆ i, |(![(1 : ℤ), 0]) i|) = 1 := by
      refine le_antisymm (ciSup_le fun i ↦ ?_) (Finite.le_ciSup_of_le 0 (by simp))
      fin_cases i <;> simp
    rw [hone]
    norm_num
  · rw [Rat.mulHeight₁_eq_max]
    simp [Int.natAbs_eq_zero.not.mpr hN, Nat.one_le_iff_ne_zero]

end Examples

end
end
end Upstream102

-- Upstream file DiophantineApproximation/SubspaceHeightBounds.lean
section Upstream103
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# The height of the span of an approximation domain

Step III of Bombieri–Gubler's proof of the Subspace Theorem (7.5.20, Lemma 7.5.21) compares the
height of `V(Q)`, the span of the approximation domain of level `Q`, with `log Q`. This file
proves the two estimates that comparison rests on, for a basis `y` of `V(Q)` drawn from the
domain, in terms of the Plücker point `plucker n y` whose height is that of `V(Q)`
(`Submodule.mulHeight_span_range`).

*Above.* At a place of `S` the coordinates of a point of the domain are bounded by the values of
the forms at it, so each Plücker coordinate is at most `Q` to `n` times the largest exponent; off
`S` the point is integral and the Plücker coordinate is at most `1`. Hence
`H(V(Q)) ≤ C · Q ^ (n ∑_{v ∈ S} d_v c_max(v))`.

*Below.* The wedge of the forms at a place, evaluated at the Plücker point, is at once a
determinant of the small numbers `L v i (y j)` — so it is at most `Q` to the sum of the
exponents omitting one — and a linear form in the Plücker coordinates with coefficients fixed by
the forms — so, by Liouville's inequality for the value of a linear form
(`DiophantineApproximation/LinearFormValue.lean`), it is at least the local factor of the Plücker
point divided by its height. Multiplying over `S` and using that the local factors over `S`
multiply to at least the height gives

```text
κ ^ |S| · H(V(Q))  ≤  H(V(Q)) ^ |S| · ∏_{v ∈ S} |D_v|_v  ≤  H(V(Q)) ^ |S| · C · Q ^ (w - γ),
```

with `w` the weight of the exponents and `γ` the weight along the chosen indices.

## Main definitions

* `NumberField.cMax`: the largest exponent at a place.
* `NumberField.weightAt`: the weight of the exponents along a choice of one index at each place.

## Main results

* `NumberField.exists_one_le_forall_mulHeight_plucker_le`: the upper bound.
* `NumberField.exists_pos_forall_prod_le`: the lower bound, over all of `S`.
* `NumberField.prod_apply_plucker_pi_le`: the upper bound on the same product, from the domain.
* `LinearMap.exists_inverse_forms`: an independent system of `#ι` forms on `Kⁱ` is invertible.
* `Finset.exists_pos_forall_le` and `Finset.exists_one_le_forall_le`: a constant uniform over a
  finite family, the device that keeps every constant below independent of `Q`.

## Implementation notes

⚠ **Every constant is quantified before `Q` and before the basis, and that is the whole point of
Lemma 7.5.21.** The book writes `C₄`, `C₅`, `C₆` and says they depend only on `K`, `S`, the forms
and `c`; here each is produced by `Finset.exists_pos_forall_le` or
`Finset.exists_one_le_forall_le` from a family indexed by the places of `S` and by `ι`, both
finite. The `⨅`/`⨆` of such a family is a product of truncations, which avoids the nonemptiness
side conditions of `Finset.inf'`.

⚠ **The lower bound is stronger than the book's, by one power of the height.** Summing the
per-place inequality costs `|S|` powers of `H(V(Q))` on the right but returns one on the left,
because the local factors of the Plücker point at the places of `S` multiply to at least its
height (`NumberField.mulHeight_plucker_le_prod`, which is where the integrality off `S` is
spent). The book's chain gives `H ^ (-|S|)`; this one gives `H ^ (1 - |S|)`.

⚠ **The inverse of the system of forms is used only for the upper bound.** The lower bound never
inverts anything: the coefficients it needs are the maximal minors of the coefficient matrix of
the forms, which are the coefficients of the wedge forms, and those are nonzero exactly because
the forms are independent (`exteriorPower.wedgeCoeff_ne_zero`).

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
7.5.20 and Lemma 7.5.21.

This is Layer 5.4 of the `DiophantineApproximation` roadmap.
-/

section

noncomputable section

open Finset Module exteriorPower Matrix Real NumberField Height

namespace Finset

/-- A positive lower bound for a family, uniform over a `Finset`. -/
theorem exists_pos_forall_le {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ a ∈ s, 0 < f a) :
    ∃ κ : ℝ, 0 < κ ∧ κ = ∏ a ∈ s, min 1 (f a) ∧ ∀ a ∈ s, κ ≤ f a := by
  classical
  refine ⟨∏ a ∈ s, min 1 (f a), Finset.prod_pos fun a ha ↦ lt_min zero_lt_one (hf a ha), rfl,
    fun a ha ↦ ?_⟩
  have h1 : ∏ b ∈ s.erase a, min 1 (f b) ≤ 1 :=
    Finset.prod_le_one₀ (fun b hb ↦ le_min zero_le_one (hf b (Finset.mem_of_mem_erase hb)).le)
      fun b _ ↦ min_le_left _ _
  have h2 : (0 : ℝ) < min 1 (f a) := lt_min zero_lt_one (hf a ha)
  calc ∏ b ∈ s, min 1 (f b) = (∏ b ∈ s.erase a, min 1 (f b)) * min 1 (f a) :=
        (Finset.prod_erase_mul s _ ha).symm
    _ ≤ 1 * min 1 (f a) := mul_le_mul_of_nonneg_right h1 h2.le
    _ ≤ f a := by rw [one_mul]; exact min_le_right _ _

/-- An upper bound for a family, uniform over a `Finset` and at least `1`. -/
theorem exists_one_le_forall_le {α : Type*} (s : Finset α) (f : α → ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a ∈ s, f a ≤ C := by
  classical
  have hnn : (0 : ℝ) ≤ ∑ a ∈ s, |f a| := Finset.sum_nonneg fun a _ ↦ abs_nonneg _
  refine ⟨1 + ∑ a ∈ s, |f a|, by linarith, fun a ha ↦ ?_⟩
  have h1 : |f a| ≤ ∑ b ∈ s, |f b| :=
    Finset.single_le_sum (f := fun b ↦ |f b|) (fun b _ ↦ abs_nonneg _) ha
  have := le_abs_self (f a)
  linarith

end Finset

namespace LinearMap

variable {K : Type*} [Field K] {ι : Type*} [Finite ι]

/-- **A linearly independent system of `#ι` forms on `Kⁱ` can be inverted**: there are forms
reading back the coordinates of a point from its values under the system. -/
theorem exists_inverse_forms {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l) :
    ∃ e : ι → Dual K (ι → K), ∀ (x : ι → K) (i : ι), e i (fun k ↦ l k x) = x i := by
  obtain ⟨u, hu⟩ : IsUnit (LinearMap.pi l : Module.End K (ι → K)) :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (LinearMap.det_pi_ne_zero hl))
  refine ⟨fun i ↦ (Pi.basisFun K ι).coord i ∘ₗ (↑u⁻¹ : Module.End K (ι → K)), fun x i ↦ ?_⟩
  have hx : (fun k ↦ l k x) = (u : Module.End K (ι → K)) x := by rw [hu]; rfl
  have h1 : (↑u⁻¹ : Module.End K (ι → K)) ((u : Module.End K (ι → K)) x) = x := by
    calc (↑u⁻¹ : Module.End K (ι → K)) ((u : Module.End K (ι → K)) x)
        = ((↑u⁻¹ * ↑u : Module.End K (ι → K))) x := rfl
      _ = x := by rw [u.inv_mul]; rfl
  simp [hx, h1]

end LinearMap

namespace AbsoluteValue

variable {K : Type*} [Field K] {ρ : Type*} [Fintype ρ] [Nonempty ρ]

omit [Nonempty ρ] in
/-- The value of a linear form is at most the number of terms times the product of the local
factors of the coefficients and of the point. -/
theorem apply_sum_mul_le (v : AbsoluteValue K ℝ) (a z : ρ → K) :
    v (∑ s, a s * z s) ≤ (Fintype.card ρ : ℝ) * ((⨆ s, v (a s)) * ⨆ s, v (z s)) := by
  have hb : ∀ s, v (a s) * v (z s) ≤ (⨆ t, v (a t)) * ⨆ t, v (z t) := fun s ↦
    mul_le_mul (Finite.le_ciSup_of_le s le_rfl) (Finite.le_ciSup_of_le s le_rfl) (v.nonneg _)
      (le_trans (v.nonneg (a s)) (Finite.le_ciSup_of_le s le_rfl))
  calc v (∑ s, a s * z s) ≤ ∑ s, v (a s * z s) := v.sum_le _ _
    _ = ∑ s, v (a s) * v (z s) := by simp [map_mul]
    _ ≤ ∑ _s : ρ, (⨆ t, v (a t)) * ⨆ t, v (z t) := Finset.sum_le_sum fun s _ ↦ hb s
    _ = (Fintype.card ρ : ℝ) * ((⨆ s, v (a s)) * ⨆ s, v (z s)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The nonarchimedean companion of `AbsoluteValue.apply_sum_mul_le`: no count of the terms. -/
theorem apply_sum_mul_le_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (a z : ρ → K) : v (∑ s, a s * z s) ≤ (⨆ s, v (a s)) * ⨆ s, v (z s) := by
  have hb : ∀ s, v (a s) * v (z s) ≤ (⨆ t, v (a t)) * ⨆ t, v (z t) := fun s ↦
    mul_le_mul (Finite.le_ciSup_of_le s le_rfl) (Finite.le_ciSup_of_le s le_rfl) (v.nonneg _)
      (le_trans (v.nonneg (a s)) (Finite.le_ciSup_of_le s le_rfl))
  refine Finset.sum_induction _ (fun t ↦ v t ≤ (⨆ s, v (a s)) * ⨆ s, v (z s))
    (fun p q hp hq ↦ (hv p q).trans (max_le hp hq)) ?_ fun s _ ↦ by
      rw [map_mul]; exact hb s
  have h0 : (0 : ℝ) ≤ (⨆ s, v (a s)) * ⨆ s, v (z s) :=
    le_trans (mul_nonneg (v.nonneg (a Classical.ofNonempty)) (v.nonneg (z Classical.ofNonempty)))
      (hb Classical.ofNonempty)
  simpa using h0

end AbsoluteValue

/-- A form is the linear form in the coordinates given by its values at the standard basis. -/
theorem Module.Dual.apply_eq_sum {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Dual K (ι → K)) (x : ι → K) : f x = ∑ k, x k * f (Pi.single k 1) := by
  conv_lhs => rw [← (Pi.basisFun K ι).sum_repr x]
  simp [map_sum]

open scoped Classical in
/-- **The local size of the inverse of a system of forms**: `#ι (1 + ∑_{i,k} v ((M⁻¹) i k))`, for
the matrix `M` of the system. -/
noncomputable def NumberField.invFormBound {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (v : AbsoluteValue K ℝ) (l : ι → Dual K (ι → K)) : ℝ :=
  Fintype.card ι * (1 + ∑ p : ι × ι, v ((LinearMap.toMatrix' (LinearMap.pi l))⁻¹ p.1 p.2))

open scoped Classical in
/-- **The inverse matrix reads back the coordinates**: `x i = ∑_k (M⁻¹) i k · l k x`. -/
theorem NumberField.sum_inv_toMatrix'_pi_mul {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l) (x : ι → K) (i : ι) :
    ∑ k, (LinearMap.toMatrix' (LinearMap.pi l))⁻¹ i k * l k x = x i := by
  set M := LinearMap.toMatrix' (LinearMap.pi l)
  have hdet : IsUnit M.det := by
    rw [LinearMap.det_toMatrix']
    exact isUnit_iff_ne_zero.mpr (LinearMap.det_pi_ne_zero hl)
  have hM : M *ᵥ x = fun k ↦ l k x := by
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have h := congrFun (congrArg (fun y ↦ M⁻¹ *ᵥ y) hM) i
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec] at h
  rw [h]
  rfl

open scoped Classical in
/-- **A combination of some of the forms is bounded by those forms and the size of its
coefficient vector.** If `ζ ⬝ x = ∑_{i ∈ T} β i · l i x` for every `x`, and the forms indexed by
`T` are at most `b` at `x`, then `v (ζ ⬝ x) ≤ #ι · invFormBound v l · max_k v (ζ k) · b`: the
coefficients are `β j = ζ ⬝ (M⁻¹ e_j)`. -/
theorem NumberField.apply_dotProduct_le_of_forall_eq_sum {K : Type*} [Field K] {ι : Type*}
    [Fintype ι] (v : AbsoluteValue K ℝ) {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l)
    {T : Finset ι} {ζ : ι → K} {β : ι → K} (hβT : ∀ i ∉ T, β i = 0)
    (hβ : ∀ x : ι → K, ζ ⬝ᵥ x = ∑ i, β i * l i x) (x : ι → K) {b : ℝ} (hb : 0 ≤ b)
    (hx : ∀ i ∈ T, v (l i x) ≤ b) :
    v (ζ ⬝ᵥ x) ≤ Fintype.card ι * invFormBound v l * (⨆ k, v (ζ k)) * b := by
  set M := LinearMap.toMatrix' (LinearMap.pi l) with hMdef
  have hdet : IsUnit M.det := by
    rw [hMdef, LinearMap.det_toMatrix']
    exact isUnit_iff_ne_zero.mpr (LinearMap.det_pi_ne_zero hl)
  set a : ℝ := ⨆ k, v (ζ k) with ha
  have hak : ∀ k, v (ζ k) ≤ a := fun k ↦ Finite.le_ciSup_of_le k le_rfl
  have ha0 : ∀ k, 0 ≤ a := fun k ↦ (v.nonneg _).trans (hak k)
  have hsum0 : (0 : ℝ) ≤ ∑ p : ι × ι, v (M⁻¹ p.1 p.2) := Finset.sum_nonneg fun p _ ↦ v.nonneg _
  have hIFB : invFormBound v l = Fintype.card ι * (1 + ∑ p : ι × ι, v (M⁻¹ p.1 p.2)) := rfl
  -- the coefficients
  have hIFB0 : 0 ≤ invFormBound v l := by rw [hIFB]; positivity
  have hβj : ∀ j, v (β j) ≤ invFormBound v l * a := by
    intro j
    set y : ι → K := M⁻¹ *ᵥ Pi.single j 1 with hy
    have hly : ∀ i, l i y = (Pi.single j (1 : K) : ι → K) i := by
      intro i
      have h1 : M *ᵥ y = Pi.single j 1 := by
        rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
      have h2 : M *ᵥ y = fun k ↦ l k y := by
        rw [hMdef, LinearMap.toMatrix'_mulVec]
        rfl
      rw [← h1, h2]
    have hβy : β j = ζ ⬝ᵥ y := by
      rw [hβ y]
      simp only [hly, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    have hyk : ∀ k, y k = M⁻¹ k j := fun k ↦ by
      rw [hy, Matrix.mulVec_single_one]
      rfl
    have hcol : ∑ k, v (M⁻¹ k j) ≤ ∑ p : ι × ι, v (M⁻¹ p.1 p.2) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_le_sum fun k _ ↦
        Finset.single_le_sum (f := fun j' ↦ v (M⁻¹ k j')) (fun _ _ ↦ v.nonneg _)
          (Finset.mem_univ j)
    have : Nonempty ι := ⟨j⟩
    have hN : (1 : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α := ι))
    rw [hβy, dotProduct]
    calc v (∑ k, ζ k * y k) ≤ ∑ k, v (ζ k * y k) := v.sum_le _ _
      _ ≤ ∑ k, a * v (M⁻¹ k j) := Finset.sum_le_sum fun k _ ↦ by
          rw [map_mul, hyk]
          exact mul_le_mul_of_nonneg_right (hak k) (v.nonneg _)
      _ = a * ∑ k, v (M⁻¹ k j) := (Finset.mul_sum _ _ _).symm
      _ ≤ a * (Fintype.card ι * (1 + ∑ p : ι × ι, v (M⁻¹ p.1 p.2))) := by
          refine mul_le_mul_of_nonneg_left ?_ (ha0 j)
          nlinarith
      _ = invFormBound v l * a := by rw [hIFB, mul_comm]
  rw [hβ x]
  calc v (∑ i, β i * l i x) ≤ ∑ i, v (β i * l i x) := v.sum_le _ _
    _ ≤ ∑ _i : ι, invFormBound v l * a * b := Finset.sum_le_sum fun i _ ↦ by
        rw [map_mul]
        by_cases hi : i ∈ T
        · exact mul_le_mul (hβj i) (hx i hi) (v.nonneg _) (mul_nonneg hIFB0 (ha0 i))
        · rw [hβT i hi, map_zero, zero_mul]
          exact mul_nonneg (mul_nonneg hIFB0 (ha0 i)) hb
    _ = Fintype.card ι * invFormBound v l * (⨆ k, v (ζ k)) * b := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ha]
        ring

/-- **At a place where the system of forms is invertible, the coordinates of a point are
bounded by the values of the forms**, up to the constant `NumberField.invFormBound v l`. -/
theorem NumberField.exists_one_le_forall_apply_le {K : Type*} [Field K] {ι : Type*} [Finite ι]
    [Nonempty ι] (v : AbsoluteValue K ℝ) {l : ι → Dual K (ι → K)}
    (hl : LinearIndependent K l) :
    ∃ B : ℝ, 1 ≤ B ∧ (∀ _ : Fintype ι, B = invFormBound v l) ∧
      ∀ (x : ι → K) (b : ℝ), 0 ≤ b → (∀ k, v (l k x) ≤ b) → ∀ i, v (x i) ≤ B * b := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  set M := LinearMap.toMatrix' (LinearMap.pi l) with hMdef
  set B₀ : ℝ := 1 + ∑ p : ι × ι, v (M⁻¹ p.1 p.2) with hB₀def
  have hB₀ : 1 ≤ B₀ := by
    have : (0 : ℝ) ≤ ∑ p : ι × ι, v (M⁻¹ p.1 p.2) := Finset.sum_nonneg fun p _ ↦ v.nonneg _
    linarith
  have hB : ∀ i k, v (M⁻¹ i k) ≤ B₀ := fun i k ↦ by
    have := Finset.single_le_sum (f := fun p : ι × ι ↦ v (M⁻¹ p.1 p.2))
      (fun p _ ↦ v.nonneg _) (mem_univ (i, k))
    simp only at this
    linarith
  refine ⟨(Fintype.card ι : ℝ) * B₀, ?_, fun inst ↦ ?_, fun x b hb hx i ↦ ?_⟩
  · have : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero
    nlinarith
  · rw [Subsingleton.elim inst this]
    rfl
  · have hxi : x i = ∑ k, (l k x) * M⁻¹ i k := by
      rw [← sum_inv_toMatrix'_pi_mul hl x i]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hxi]
    refine (AbsoluteValue.apply_sum_mul_le v (fun k ↦ l k x) (fun k ↦ M⁻¹ i k)).trans ?_
    have h1 : (⨆ k, v (l k x)) ≤ b := Real.iSup_le hx hb
    have h2 : (⨆ k, v (M⁻¹ i k)) ≤ B₀ :=
      Real.iSup_le (fun k ↦ hB i k) (le_trans zero_le_one hB₀)
    have h3 : (0 : ℝ) ≤ ⨆ k, v (l k x) :=
      le_trans (v.nonneg (l (Classical.ofNonempty) x)) (Finite.le_ciSup_of_le _ le_rfl)
    have h5 : (0 : ℝ) ≤ ⨆ k, v (M⁻¹ i k) :=
      le_trans (v.nonneg (M⁻¹ i Classical.ofNonempty)) (Finite.le_ciSup_of_le _ le_rfl)
    have hkey : (⨆ s, v (l s x)) * (⨆ s, v (M⁻¹ i s)) ≤ b * B₀ :=
      mul_le_mul h1 h2 h5 hb
    have h4 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
    calc (Fintype.card ι : ℝ) * ((⨆ s, v (l s x)) * ⨆ s, v (M⁻¹ i s))
        ≤ (Fintype.card ι : ℝ) * (b * B₀) := by nlinarith
      _ = (Fintype.card ι : ℝ) * B₀ * b := by ring


namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]
  [Nonempty ι] {n : ℕ} {S₀ : Finset (FinitePlace K)}
  {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {c : AbsoluteValue K ℝ → ι → ℝ}

omit [NumberField K] in
/-- **The local factor of the Plücker point of a family is bounded by the local bound on the
values of the forms**, to the power `n`. -/
theorem exists_one_le_forall_apply_plucker_le (v : AbsoluteValue K ℝ) {l : ι → Dual K (ι → K)}
    (hl : LinearIndependent K l) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (y : Fin n → ι → K) (b : ℝ), 0 ≤ b → (∀ j k, v (l k (y j)) ≤ b) →
      ∀ t : Set.powersetCard ι n, v (plucker n y t) ≤ A * b ^ n := by
  obtain ⟨B, hB1, -, hB⟩ := exists_one_le_forall_apply_le v hl
  have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  have h2 : (1 : ℝ) ≤ B ^ n := one_le_pow₀ hB1
  refine ⟨n.factorial * B ^ n, by nlinarith, fun y b hb hy t ↦ ?_⟩
  have hcoord : ∀ j i, v (y j i) ≤ B * b := fun j i ↦ hB (y j) b hb (fun k ↦ hy j k) i
  have key := apply_plucker_le v y (b := fun _ ↦ B * b) (fun i j ↦ hcoord j i) t
  rw [Finset.prod_const, Set.powersetCard.card_eq] at key
  calc v (plucker n y t) ≤ n.factorial * (B * b) ^ n := key
    _ = n.factorial * B ^ n * b ^ n := by rw [mul_pow]; ring

/-- The largest exponent at a place. -/
def cMax (c : AbsoluteValue K ℝ → ι → ℝ) (v : AbsoluteValue K ℝ) : ℝ := ⨆ i, c v i

/-- **The local factors of the Plücker point of a domain basis**, at the places of `S` and
outside. -/
theorem exists_one_le_forall_iSup_apply_plucker_le
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ S₀, LinearIndependent K (L w.1)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (Q : ℝ), 1 ≤ Q → ∀ y : Fin n → ι → K,
      (∀ j, y j ∈ approxDomain S₀ L c Q) →
        (∀ (w : InfinitePlace K) (t : Set.powersetCard ι n),
            w (plucker n y t) ≤ A * Q ^ ((n : ℝ) * cMax c w.1)) ∧
        (∀ w ∈ S₀, ∀ t : Set.powersetCard ι n,
            w (plucker n y t) ≤ A * Q ^ ((n : ℝ) * cMax c w.1)) ∧
        ∀ w : FinitePlace K, w ∉ S₀ → ∀ t : Set.powersetCard ι n, w (plucker n y t) ≤ 1 := by
  classical
  choose AI hAI1 hAI using fun w : InfinitePlace K ↦
    exists_one_le_forall_apply_plucker_le (n := n) w.1 (hLinf w)
  choose AF hAF1 hAF using fun w : {w : FinitePlace K // w ∈ S₀} ↦
    exists_one_le_forall_apply_plucker_le (n := n) w.1.1 (hLfin w.1 w.2)
  obtain ⟨A₁, hA₁, hA₁le⟩ := Finset.exists_one_le_forall_le (univ : Finset (InfinitePlace K)) AI
  obtain ⟨A₂, hA₂, hA₂le⟩ :=
    Finset.exists_one_le_forall_le (univ : Finset {w : FinitePlace K // w ∈ S₀}) AF
  have hA : (1 : ℝ) ≤ A₁ * A₂ := by
    simpa using mul_le_mul hA₁ hA₂ zero_le_one (by linarith : (0 : ℝ) ≤ A₁)
  refine ⟨A₁ * A₂, hA, fun Q hQ y hy ↦ ⟨?_, ?_, ?_⟩⟩
  · intro w t
    have hb : ∀ j k, w (L w.1 k (y j)) ≤ Q ^ cMax c w.1 := fun j k ↦
      le_trans ((hy j).1 w k)
        (Real.rpow_le_rpow_of_exponent_le hQ (Finite.le_ciSup_of_le k le_rfl))
    have := hAI w y (Q ^ cMax c w.1) (Real.rpow_nonneg (by linarith) _) hb t
    rw [← Real.rpow_natCast (Q ^ cMax c w.1) n, ← Real.rpow_mul (by linarith),
      mul_comm (cMax c w.1)] at this
    refine this.trans ?_
    have h0 : (0 : ℝ) ≤ Q ^ ((n : ℝ) * cMax c w.1) := Real.rpow_nonneg (by linarith) _
    have hle : AI w ≤ A₁ * A₂ :=
      le_trans (hA₁le w (mem_univ w)) (le_mul_of_one_le_right (by linarith) hA₂)
    exact mul_le_mul_of_nonneg_right hle h0
  · intro w hw t
    have hb : ∀ j k, w (L w.1 k (y j)) ≤ Q ^ cMax c w.1 := fun j k ↦
      le_trans ((hy j).2.1 w hw k)
        (Real.rpow_le_rpow_of_exponent_le hQ (Finite.le_ciSup_of_le k le_rfl))
    have := hAF ⟨w, hw⟩ y (Q ^ cMax c w.1) (Real.rpow_nonneg (by linarith) _) hb t
    rw [← Real.rpow_natCast (Q ^ cMax c w.1) n, ← Real.rpow_mul (by linarith),
      mul_comm (cMax c w.1)] at this
    refine this.trans ?_
    have h0 : (0 : ℝ) ≤ Q ^ ((n : ℝ) * cMax c w.1) := Real.rpow_nonneg (by linarith) _
    have hle : AF ⟨w, hw⟩ ≤ A₁ * A₂ :=
      le_trans (hA₂le ⟨w, hw⟩ (mem_univ _)) (le_mul_of_one_le_left (by linarith) hA₁)
    exact mul_le_mul_of_nonneg_right hle h0
  · intro w hw t
    exact apply_plucker_le_one (fun a b ↦ w.add_le a b) (fun b i ↦ (hy b).2.2 w hw i) t

/-- A product of powers of `A * Q ^ f a`, read off as a power of `A` times a power of `Q`. -/
theorem prod_mul_rpow_pow {A Q : ℝ} (hQ : 0 < Q) {α : Type*} (s : Finset α) (f : α → ℝ)
    (m : α → ℕ) :
    ∏ a ∈ s, (A * Q ^ f a) ^ m a = A ^ (∑ a ∈ s, m a) * Q ^ (∑ a ∈ s, f a * m a) := by
  rw [Real.rpow_sum_of_pos hQ, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [mul_pow, ← Real.rpow_natCast (Q ^ f a) (m a), ← Real.rpow_mul hQ.le]

/-- **The upper bound of Bombieri–Gubler, Lemma 7.5.21**: the height of the span of a basis of
the domain is at most `Q` to `n` times the sum over `S` of the largest exponents. -/
theorem exists_one_le_forall_mulHeight_plucker_le
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ S₀, LinearIndependent K (L w.1)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : ℝ), 1 ≤ Q → ∀ y : Fin n → ι → K, LinearIndependent K y →
      (∀ j, y j ∈ approxDomain S₀ L c Q) →
        Height.mulHeight (plucker n y)
          ≤ C * Q ^ ((n : ℝ) * (∑ w : InfinitePlace K, (w.mult : ℝ) * cMax c w.1
              + ∑ w ∈ S₀, cMax c w.1)) := by
  obtain ⟨A, hA1, hA⟩ := exists_one_le_forall_iSup_apply_plucker_le (c := c) hLinf hLfin
  have hA0 : (0 : ℝ) ≤ A := by linarith
  refine ⟨A ^ (Height.totalWeight K + #S₀), one_le_pow₀ hA1, fun Q hQ y hyli hy ↦ ?_⟩
  have hQ0 : (0 : ℝ) < Q := by linarith
  obtain ⟨hinf, hfin, hout⟩ := hA Q hQ y hy
  have hz : plucker n y ≠ 0 := plucker_ne_zero hyli
  have hnn : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) ≤ ⨆ t, v (plucker n y t) :=
    fun v ↦ Real.iSup_nonneg fun t ↦ v.nonneg _
  have hIsup : ∀ w : InfinitePlace K,
      (⨆ t, w (plucker n y t)) ≤ A * Q ^ ((n : ℝ) * cMax c w.1) := fun w ↦
    Real.iSup_le (hinf w) (by positivity)
  have hFsup : ∀ w ∈ S₀, (⨆ t, w (plucker n y t)) ≤ A * Q ^ ((n : ℝ) * cMax c w.1) :=
    fun w hw ↦ Real.iSup_le (hfin w hw) (by positivity)
  have hOsup : ∀ w : FinitePlace K, w ∉ S₀ → (⨆ t, w (plucker n y t)) ≤ 1 :=
    fun w hw ↦ Real.iSup_le (hout w hw) zero_le_one
  rw [NumberField.mulHeight_eq hz]
  have h1 : (∏ w : InfinitePlace K, (⨆ t, w (plucker n y t)) ^ w.mult)
      ≤ ∏ w : InfinitePlace K, (A * Q ^ ((n : ℝ) * cMax c w.1)) ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (hnn w.1) _)
      fun w _ ↦ pow_le_pow_left₀ (hnn w.1) (hIsup w) _
  have h2 : (∏ᶠ w : FinitePlace K, ⨆ t, w (plucker n y t))
      ≤ ∏ w ∈ S₀, A * Q ^ ((n : ℝ) * cMax c w.1) := by
    refine le_trans (finprod_le_prod_of_le_one_outside S₀ (fun w ↦ hnn w.1) hOsup
      (FinitePlace.hasFiniteMulSupport_iSup_wedge hz)) ?_
    exact Finset.prod_le_prod₀ (fun w _ ↦ hnn w.1) fun w hw ↦ hFsup w hw
  have h3 : (0 : ℝ) ≤ ∏ᶠ w : FinitePlace K, ⨆ t, w (plucker n y t) :=
    finprod_nonneg fun w ↦ hnn w.1
  have h4 : (0 : ℝ) ≤ ∏ w : InfinitePlace K, (A * Q ^ ((n : ℝ) * cMax c w.1)) ^ w.mult :=
    Finset.prod_nonneg fun w _ ↦ pow_nonneg (by positivity) _
  refine le_trans (mul_le_mul h1 h2 h3 h4) ?_
  rw [prod_mul_rpow_pow hQ0 univ (fun w : InfinitePlace K ↦ (n : ℝ) * cMax c w.1)
      (fun w ↦ w.mult),
    show (∏ w ∈ S₀, A * Q ^ ((n : ℝ) * cMax c w.1))
        = ∏ w ∈ S₀, (A * Q ^ ((n : ℝ) * cMax c w.1)) ^ (fun _ : FinitePlace K ↦ 1) w from
      by simp,
    prod_mul_rpow_pow hQ0 S₀ (fun w : FinitePlace K ↦ (n : ℝ) * cMax c w.1) (fun _ ↦ 1)]
  rw [mul_mul_mul_comm, ← pow_add, ← Real.rpow_add hQ0]
  refine le_of_eq (congrArg₂ _ (congrArg _ ?_) (congrArg _ ?_))
  · rw [← NumberField.totalWeight_eq_sum_mult K, Finset.sum_const, smul_eq_mul, mul_one]
  · rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    exact congrArg₂ _ (Finset.sum_congr rfl fun w _ ↦ by ring)
      (Finset.sum_congr rfl fun w _ ↦ by push_cast; ring)

omit [NumberField K] in
/-- The local factor of a nonzero tuple is positive. -/
private theorem iSup_pos {ρ : Type*} [Finite ρ] {v : AbsoluteValue K ℝ} {a : ρ → K}
    (ha : a ≠ 0) : 0 < ⨆ t, v (a t) := by
  obtain ⟨t, ht⟩ := Function.ne_iff.mp ha
  exact lt_of_lt_of_le (v.pos ht) (Finite.le_ciSup_of_le t le_rfl)

variable (S₀ L n) in
open scoped Classical in
/-- **The constant of the lower bound of Lemma 7.5.21**: the minimum of
`∏ min 1 (‖a‖_w ^ mult w / (N H(a)))` over the infinite places and of
`∏ min 1 (‖a‖_v / (N H(a)))` over the places of `S₀`, where `a` runs through the coefficient
vectors `wedgeFormCoeff (L v) n s` of the maximal minors, `‖a‖_v = max_t v (a t)` and
`N = #(⋀^n) ^ d`. -/
noncomputable def normalKappa : ℝ :=
  min (∏ p : InfinitePlace K × Set.powersetCard ι n,
      min 1 ((⨆ t, p.1 (wedgeFormCoeff (L p.1.1) n p.2 t)) ^ p.1.mult
        / ((Fintype.card (Set.powersetCard ι n) : ℝ) ^ Height.totalWeight K
          * Height.mulHeight (wedgeFormCoeff (L p.1.1) n p.2))))
    (∏ p ∈ S₀ ×ˢ (univ : Finset (Set.powersetCard ι n)),
      min 1 ((⨆ t, p.1 (wedgeFormCoeff (L p.1.1) n p.2 t))
        / ((Fintype.card (Set.powersetCard ι n) : ℝ) ^ Height.totalWeight K
          * Height.mulHeight (wedgeFormCoeff (L p.1.1) n p.2))))

/-- **The lower bound of Bombieri–Gubler, Lemma 7.5.21, at one place**: a nonvanishing
transformed Plücker coordinate is at least the local factor of the Plücker point divided by its
height, up to a constant depending only on the forms. -/
theorem exists_pos_forall_mul_iSup_le (hlk : 1 + n = Fintype.card ι)
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ S₀, LinearIndependent K (L w.1)) :
    ∃ κ : ℝ, 0 < κ ∧ κ = normalKappa n S₀ L ∧ ∀ y : Fin n → ι → K,
      (∀ (w : InfinitePlace K) (s : Set.powersetCard ι n),
          plucker n (fun j i ↦ L w.1 i (y j)) s ≠ 0 →
          κ * (⨆ t, w (plucker n y t)) ^ w.mult
            ≤ Height.mulHeight (plucker n y)
                * w (plucker n (fun j i ↦ L w.1 i (y j)) s) ^ w.mult) ∧
      ∀ w ∈ S₀, ∀ s : Set.powersetCard ι n,
          plucker n (fun j i ↦ L w.1 i (y j)) s ≠ 0 →
          κ * (⨆ t, w (plucker n y t))
            ≤ Height.mulHeight (plucker n y)
                * w (plucker n (fun j i ↦ L w.1 i (y j)) s) := by
  classical
  have hne : Nonempty (Set.powersetCard ι n) :=
    ⟨Set.powersetCard.omitOne hlk Classical.ofNonempty⟩
  set N : ℝ := (Fintype.card (Set.powersetCard ι n) : ℝ) ^ Height.totalWeight K with hNdef
  have hN0 : 0 < N := pow_pos (by exact_mod_cast Fintype.card_pos) _
  set κI : InfinitePlace K × Set.powersetCard ι n → ℝ := fun p ↦
    (⨆ t, p.1 (wedgeFormCoeff (L p.1.1) n p.2 t)) ^ p.1.mult
      / (N * Height.mulHeight (wedgeFormCoeff (L p.1.1) n p.2)) with hκIdef
  set κF : FinitePlace K × Set.powersetCard ι n → ℝ := fun p ↦
    (⨆ t, p.1 (wedgeFormCoeff (L p.1.1) n p.2 t))
      / (N * Height.mulHeight (wedgeFormCoeff (L p.1.1) n p.2)) with hκFdef
  have hposI : ∀ p : InfinitePlace K × Set.powersetCard ι n, 0 < κI p := fun p ↦
    div_pos (pow_pos (iSup_pos (wedgeCoeff_ne_zero (hLinf p.1) p.2)) _)
      (mul_pos hN0 (Height.mulHeight_pos _))
  have hposF : ∀ p ∈ S₀ ×ˢ (univ : Finset (Set.powersetCard ι n)), 0 < κF p := by
    intro p hp
    rw [Finset.mem_product] at hp
    exact div_pos (iSup_pos (wedgeCoeff_ne_zero (hLfin p.1 hp.1) p.2))
      (mul_pos hN0 (Height.mulHeight_pos _))
  obtain ⟨κ₁, hκ₁, hκ₁eq, hκ₁le⟩ := Finset.exists_pos_forall_le univ κI fun p _ ↦ hposI p
  obtain ⟨κ₂, hκ₂, hκ₂eq, hκ₂le⟩ := Finset.exists_pos_forall_le (S₀ ×ˢ univ) κF hposF
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, by rw [hκ₁eq, hκ₂eq, normalKappa],
    fun y ↦ ⟨fun w s hD ↦ ?_, fun w hw s hD ↦ ?_⟩⟩
  · set a := wedgeFormCoeff (L w.1) n s with hadef
    have hDz : (∑ t, a t * plucker n y t) = plucker n (fun j i ↦ L w.1 i (y j)) s := by
      rw [plucker_pi_apply, wedgeForms_eq_sum]
    have key := InfinitePlace.iSup_mul_iSup_pow_mult_le w a (plucker n y) (by rw [hDz]; exact hD)
    rw [mul_pow, hDz] at key
    have hHa : 0 < Height.mulHeight a := Height.mulHeight_pos _
    have hzn : (0 : ℝ) ≤ (⨆ t, w (plucker n y t)) ^ w.mult :=
      pow_nonneg (Real.iSup_nonneg fun t ↦ w.1.nonneg _) _
    calc min κ₁ κ₂ * (⨆ t, w (plucker n y t)) ^ w.mult
        ≤ ((⨆ t, w (a t)) ^ w.mult / (N * Height.mulHeight a))
            * (⨆ t, w (plucker n y t)) ^ w.mult :=
          mul_le_mul_of_nonneg_right
            (le_trans (min_le_left _ _) (hκ₁le (w, s) (mem_univ _))) hzn
      _ ≤ Height.mulHeight (plucker n y)
            * w (plucker n (fun j i ↦ L w.1 i (y j)) s) ^ w.mult := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hN0 hHa)]
          exact le_trans key (le_of_eq (by ring))
  · set a := wedgeFormCoeff (L w.1) n s with hadef
    have hDz : (∑ t, a t * plucker n y t) = plucker n (fun j i ↦ L w.1 i (y j)) s := by
      rw [plucker_pi_apply, wedgeForms_eq_sum]
    have key := FinitePlace.iSup_mul_iSup_le w a (plucker n y) (by rw [hDz]; exact hD)
    rw [hDz] at key
    have hHa : 0 < Height.mulHeight a := Height.mulHeight_pos _
    have hzn : (0 : ℝ) ≤ ⨆ t, w (plucker n y t) := Real.iSup_nonneg fun t ↦ w.1.nonneg _
    calc min κ₁ κ₂ * (⨆ t, w (plucker n y t))
        ≤ ((⨆ t, w (a t)) / (N * Height.mulHeight a)) * (⨆ t, w (plucker n y t)) :=
          mul_le_mul_of_nonneg_right
            (le_trans (min_le_right _ _)
              (hκ₂le (w, s) (Finset.mem_product.mpr ⟨hw, mem_univ _⟩))) hzn
      _ ≤ Height.mulHeight (plucker n y)
            * w (plucker n (fun j i ↦ L w.1 i (y j)) s) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hN0 hHa)]
          exact le_trans key (le_of_eq (by ring))

/-- The weight of a system of exponents along a choice of one index at each place of `S`. -/
def weightAt (S₀ : Finset (FinitePlace K)) (c : AbsoluteValue K ℝ → ι → ℝ)
    (k : AbsoluteValue K ℝ → ι) : ℝ :=
  ∑ v : InfinitePlace K, (v.mult : ℝ) * c v.1 (k v.1) + ∑ v ∈ S₀, c v.1 (k v.1)

omit [Nonempty ι] in
/-- **The upper bound of the generalized Roth machinery at the places of `S`** (Bombieri–Gubler
(7.30) and (7.32)): the product over `S` of the transformed Plücker coordinates omitting the
chosen index is at most `Q` to the weight of the exponents minus the weight along the choice. -/
theorem prod_apply_plucker_pi_le (hlk : 1 + n = Fintype.card ι) {Q : ℝ} (hQ : 1 ≤ Q)
    {y : Fin n → ι → K} (hy : ∀ j, y j ∈ approxDomain S₀ L c Q)
    (k : AbsoluteValue K ℝ → ι) :
    (∏ w : InfinitePlace K, w (plucker n (fun j i ↦ L w.1 i (y j))
          (Set.powersetCard.omitOne hlk (k w.1))) ^ w.mult)
        * ∏ w ∈ S₀, w (plucker n (fun j i ↦ L w.1 i (y j))
          (Set.powersetCard.omitOne hlk (k w.1)))
      ≤ ((n.factorial : ℝ) ^ Height.totalWeight K)
          * Q ^ (approxWeight S₀ c - weightAt S₀ c k) := by
  classical
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hsum : ∀ (v : AbsoluteValue K ℝ) (i₀ : ι),
      ∑ i ∈ ((Set.powersetCard.omitOne hlk i₀ : Set.powersetCard ι n) : Finset ι), c v i
        = (∑ i, c v i) - c v i₀ := by
    intro v i₀
    rw [Set.powersetCard.coe_omitOne]
    have := Finset.sum_compl_add_sum ({i₀} : Finset ι) (fun i ↦ c v i)
    simp only [Finset.sum_singleton] at this
    linarith
  have hI : ∀ w : InfinitePlace K,
      w (plucker n (fun j i ↦ L w.1 i (y j)) (Set.powersetCard.omitOne hlk (k w.1)))
        ≤ (n.factorial : ℝ) * Q ^ ((∑ i, c w.1 i) - c w.1 (k w.1)) := by
    intro w
    rw [← hsum w.1 (k w.1), Real.rpow_sum_of_pos hQ0]
    exact apply_plucker_pi_le w.1 (L w.1) y (fun i j ↦ (hy j).1 w i) _
  have hF : ∀ w ∈ S₀,
      w (plucker n (fun j i ↦ L w.1 i (y j)) (Set.powersetCard.omitOne hlk (k w.1)))
        ≤ (1 : ℝ) * Q ^ ((∑ i, c w.1 i) - c w.1 (k w.1)) := by
    intro w hw
    rw [← hsum w.1 (k w.1), Real.rpow_sum_of_pos hQ0, one_mul]
    exact apply_plucker_pi_le_of_isNonarchimedean (fun a b ↦ w.add_le a b) (L w.1) y
      (fun i ↦ Real.rpow_nonneg hQ0.le _) (fun i j ↦ (hy j).2.1 w hw i) _
  have h1 : (∏ w : InfinitePlace K, w (plucker n (fun j i ↦ L w.1 i (y j))
          (Set.powersetCard.omitOne hlk (k w.1))) ^ w.mult)
      ≤ ∏ w : InfinitePlace K,
          ((n.factorial : ℝ) * Q ^ ((∑ i, c w.1 i) - c w.1 (k w.1))) ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (w.1.nonneg _) _)
      fun w _ ↦ pow_le_pow_left₀ (w.1.nonneg _) (hI w) _
  have h2 : (∏ w ∈ S₀, w (plucker n (fun j i ↦ L w.1 i (y j))
          (Set.powersetCard.omitOne hlk (k w.1))))
      ≤ ∏ w ∈ S₀,
          ((1 : ℝ) * Q ^ ((∑ i, c w.1 i) - c w.1 (k w.1))) ^ (fun _ ↦ 1 : FinitePlace K → ℕ) w := by
    simp only [pow_one]
    exact Finset.prod_le_prod₀ (fun w _ ↦ w.1.nonneg _) fun w hw ↦ hF w hw
  refine le_trans (mul_le_mul h1 h2 (Finset.prod_nonneg fun w _ ↦ w.1.nonneg _)
    (Finset.prod_nonneg fun w _ ↦ pow_nonneg (by positivity) _)) (le_of_eq ?_)
  rw [prod_mul_rpow_pow hQ0 univ (fun w : InfinitePlace K ↦ (∑ i, c w.1 i) - c w.1 (k w.1))
      (fun w ↦ w.mult),
    prod_mul_rpow_pow hQ0 S₀ (fun w : FinitePlace K ↦ (∑ i, c w.1 i) - c w.1 (k w.1))
      (fun _ ↦ 1),
    one_pow, one_mul, mul_assoc, ← Real.rpow_add hQ0]
  refine congrArg₂ _ (congrArg _ ?_) (congrArg _ ?_)
  · rw [← NumberField.totalWeight_eq_sum_mult K]
  · rw [approxWeight, weightAt]
    simp only [Nat.cast_one, mul_one]
    rw [show (∑ w : InfinitePlace K, ((∑ i, c w.1 i) - c w.1 (k w.1)) * (w.mult : ℝ))
          = (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, c w.1 i)
            - ∑ w : InfinitePlace K, (w.mult : ℝ) * c w.1 (k w.1) from by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun w _ ↦ by ring,
      show (∑ w ∈ S₀, ((∑ i, c w.1 i) - c w.1 (k w.1)))
          = (∑ w ∈ S₀, ∑ i, c w.1 i) - ∑ w ∈ S₀, c w.1 (k w.1) from
        Finset.sum_sub_distrib (fun w : FinitePlace K ↦ ∑ i, c w.1 i)
          (fun w : FinitePlace K ↦ c w.1 (k w.1))]
    ring

omit [Nonempty ι] in
/-- **The height of an `S`-integral tuple is at most the product of its local factors over
`S`**: the factors outside `S` are at most `1`. -/
theorem mulHeight_plucker_le_prod {Q : ℝ} {y : Fin n → ι → K} (hyli : LinearIndependent K y)
    (hy : ∀ j, y j ∈ approxDomain S₀ L c Q) :
    Height.mulHeight (plucker n y)
      ≤ (∏ w : InfinitePlace K, (⨆ t, w (plucker n y t)) ^ w.mult)
          * ∏ w ∈ S₀, ⨆ t, w (plucker n y t) := by
  have hz : plucker n y ≠ 0 := plucker_ne_zero hyli
  have hnn : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) ≤ ⨆ t, v (plucker n y t) :=
    fun v ↦ Real.iSup_nonneg fun t ↦ v.nonneg _
  rw [NumberField.mulHeight_eq hz]
  refine mul_le_mul_of_nonneg_left ?_
    (Finset.prod_nonneg fun w _ ↦ pow_nonneg (hnn w.1) _)
  refine finprod_le_prod_of_le_one_outside S₀ (fun w ↦ hnn w.1) (fun w hw ↦ ?_)
    (FinitePlace.hasFiniteMulSupport_iSup_wedge hz)
  exact Real.iSup_le
    (fun t ↦ apply_plucker_le_one (fun a b ↦ w.add_le a b) (fun b i ↦ (hy b).2.2 w hw i) t)
    zero_le_one

/-- **The lower bound of Bombieri–Gubler, Lemma 7.5.21, over all of `S`**: the product of the
nonvanishing transformed Plücker coordinates is at least the height of the subspace to the power
`1 - |S|`, up to a constant. -/
theorem exists_pos_forall_prod_le (hlk : 1 + n = Fintype.card ι)
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ S₀, LinearIndependent K (L w.1)) :
    ∃ κ : ℝ, 0 < κ ∧ κ = normalKappa n S₀ L ∧
      ∀ {Q : ℝ} (y : Fin n → ι → K), LinearIndependent K y →
      (∀ j, y j ∈ approxDomain S₀ L c Q) →
      ∀ s : AbsoluteValue K ℝ → Set.powersetCard ι n,
        (∀ w : InfinitePlace K, plucker n (fun j i ↦ L w.1 i (y j)) (s w.1) ≠ 0) →
        (∀ w ∈ S₀, plucker n (fun j i ↦ L w.1 i (y j)) (s w.1) ≠ 0) →
        κ ^ (Fintype.card (InfinitePlace K) + #S₀) * Height.mulHeight (plucker n y)
          ≤ Height.mulHeight (plucker n y) ^ (Fintype.card (InfinitePlace K) + #S₀)
            * ((∏ w : InfinitePlace K,
                  w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1)) ^ w.mult)
                * ∏ w ∈ S₀, w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1))) := by
  obtain ⟨κ, hκ0, hκeq, hκ⟩ := exists_pos_forall_mul_iSup_le hlk hLinf hLfin
  refine ⟨κ, hκ0, hκeq, fun {Q} y hyli hy s hsI hsF ↦ ?_⟩
  obtain ⟨hI, hF⟩ := hκ y
  set H := Height.mulHeight (plucker n y) with hHdef
  have hH0 : 0 < H := Height.mulHeight_pos _
  have hnn : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) ≤ ⨆ t, v (plucker n y t) :=
    fun v ↦ Real.iSup_nonneg fun t ↦ v.nonneg _
  have h1 : (∏ w : InfinitePlace K, κ * (⨆ t, w (plucker n y t)) ^ w.mult)
      ≤ ∏ w : InfinitePlace K,
          H * w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1)) ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ ↦ mul_nonneg hκ0.le (pow_nonneg (hnn w.1) _))
      fun w _ ↦ hI w (s w.1) (hsI w)
  have h2 : (∏ w ∈ S₀, κ * ⨆ t, w (plucker n y t))
      ≤ ∏ w ∈ S₀, H * w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1)) :=
    Finset.prod_le_prod₀ (fun w _ ↦ mul_nonneg hκ0.le (hnn w.1))
      fun w hw ↦ hF w hw (s w.1) (hsF w hw)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ] at h1
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_const] at h2
  have hmul := mul_le_mul h1 h2
    (mul_nonneg (pow_nonneg hκ0.le _) (Finset.prod_nonneg fun w _ ↦ hnn w.1))
    (mul_nonneg (pow_nonneg hH0.le _)
      (Finset.prod_nonneg fun w _ ↦ pow_nonneg (w.1.nonneg _) _))
  have hHle := mulHeight_plucker_le_prod (c := c) hyli hy
  calc κ ^ (Fintype.card (InfinitePlace K) + #S₀) * H
      ≤ κ ^ (Fintype.card (InfinitePlace K) + #S₀)
          * ((∏ w : InfinitePlace K, (⨆ t, w (plucker n y t)) ^ w.mult)
              * ∏ w ∈ S₀, ⨆ t, w (plucker n y t)) :=
        mul_le_mul_of_nonneg_left hHle (pow_nonneg hκ0.le _)
    _ = (κ ^ Fintype.card (InfinitePlace K)
            * ∏ w : InfinitePlace K, (⨆ t, w (plucker n y t)) ^ w.mult)
          * (κ ^ #S₀ * ∏ w ∈ S₀, ⨆ t, w (plucker n y t)) := by rw [pow_add]; ring
    _ ≤ (H ^ Fintype.card (InfinitePlace K)
            * ∏ w : InfinitePlace K,
                w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1)) ^ w.mult)
          * (H ^ #S₀ * ∏ w ∈ S₀, w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1))) := hmul
    _ = H ^ (Fintype.card (InfinitePlace K) + #S₀)
          * ((∏ w : InfinitePlace K,
                w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1)) ^ w.mult)
              * ∏ w ∈ S₀, w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1))) := by
        rw [pow_add]; ring

end NumberField

end
end
end Upstream103

-- Upstream file DiophantineApproximation/MinimaBounds.lean
section Upstream104
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/



-- Used only inside proofs.


/-!
# The minima of an approximation domain lie between two powers of the level

For a number field `K`, forms `L` independent at every infinite place and at every place of
`Sfin`, exponents `c` and a level `Q`, the successive minima over `K` of the approximation domain
(Layer 4.2) satisfy

```text
Q ^ (-B)  ≤  μ j  ≤  Q ^ B      for all  j < #ι  and all large  Q,
```

with `B ≤ #ι (AW + 1) / [K : ℚ]` for the absolute weight `AW` of `c`, and a threshold for `Q`
depending on `K`, `Sfin`, the forms and `c`. This is the one estimate
Step IX of Bombieri–Gubler's proof needs that Layers 4.1–4.5 do not state: it is what confines the
exponents of the wedge domain to a box, so that rounding them to a grid leaves finitely many
systems of exponents.

The lower bound is arithmetic and not geometry of numbers: a nonzero point of `Λ ∩ t B` has
height at least `1`, while its height is at most a constant times `t ^ d` times `Q` to the sum of
the largest exponents, so `t` cannot be smaller than a fixed negative power of `Q`. The upper
bound is then Minkowski's second theorem over `K` from above (Layer 4.2), which bounds the product
of all the minima: the last is the product divided by the others, and the others are bounded below
by the first bound.

## Main results

* `NumberField.exists_pos_forall_one_le_mul_pow_rpow`: the height of a nonzero point of a dilated
  domain, from below by `1` and from above by the local bounds.
* `NumberField.exists_pos_forall_rpow_le_successiveMinimum`: the first minimum is at least a
  negative power of `Q`.
* `NumberField.exists_pos_forall_rpow_le_successiveMinimum_le`: **all the minima lie between
  `Q ^ (-B)` and `Q ^ B`**, with `B ≤ #ι (AW + 1) / d` for the absolute weight `AW` of `c`.

## Implementation notes

⚠ **Only the lower bound is new.** Layer 4.2 bounds the product of the minima from both sides, and
both bounds are useless alone at the ends: the product bounds give an upper bound for the *first*
minimum and a lower bound for the *last*, which are the two directions that do not confine the
system. The missing direction is the product formula, in the form `1 ≤ H(x)`.

⚠ **The exponent absorbs every constant.** The statements are of the shape `Q ^ (-B) ≤ μ j` and
not `E · Q ^ (-B) ≤ μ j`: above a threshold the constant is at most `Q`, and one more unit in the
exponent swallows it. That keeps the grid of Layer 6.1 free of constants.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
7.5.32 (Step IX).

This is part of Layer 6.1 of the `DiophantineApproximation` roadmap.
-/

section

open Finset Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace

open scoped Pointwise

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Nonempty ι]
  {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}

variable (Sfin L) in
/-- **The constant of the height bound for a point of a dilated domain**:
`((1 + ∑_w B_w) (1 + ∑_{v ∈ Sfin} B_v)) ^ (d + |Sfin|)` with `B_v = invFormBound v (L v)`. -/
noncomputable def pointHeightConst [Fintype ι] : ℝ :=
  ((1 + ∑ w : InfinitePlace K, invFormBound w.1 (L w.1)) *
    (1 + ∑ v : {v : FinitePlace K // v ∈ Sfin}, invFormBound v.1.1 (L v.1.1))) ^
      (finrank ℚ K + #Sfin)

/-- **A nonzero point of a dilated approximation domain is not too small**: its height is at
least `1`, and its height is at most `pointHeightConst Sfin L` times `t ^ d` times `Q` to the sum
of the largest exponents. -/
theorem exists_pos_forall_one_le_mul_pow_rpow [Fintype ι]
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) :
    ∃ A : ℝ, 0 < A ∧ A = pointHeightConst Sfin L ∧
      ∀ Q t : ℝ, 1 ≤ Q → 0 < t → ∀ x : ι → K, x ≠ 0 →
      (∀ (w : InfinitePlace K) (i : ι), w (L w.1 i x) ≤ t * Q ^ c w.1 i) →
      (∀ v ∈ Sfin, ∀ i : ι, v (L v.1 i x) ≤ Q ^ c v.1 i) →
      (∀ v : FinitePlace K, v ∉ Sfin → ∀ j : ι, v (x j) ≤ 1) →
      1 ≤ A * t ^ finrank ℚ K *
        Q ^ (∑ w : InfinitePlace K, (w.mult : ℝ) * (⨆ i, c w.1 i)
          + ∑ v ∈ Sfin, (⨆ i, c v.1 i)) := by
  classical
  choose AI hAI1 hAIeq hAI using fun w : InfinitePlace K ↦
    NumberField.exists_one_le_forall_apply_le w.1 (hLInf w)
  choose AF hAF1 hAFeq hAF using fun v : {v : FinitePlace K // v ∈ Sfin} ↦
    NumberField.exists_one_le_forall_apply_le v.1.1 (hLFin v.1 v.2)
  set A₁ : ℝ := 1 + ∑ w, AI w with hA₁def
  set A₂ : ℝ := 1 + ∑ v, AF v with hA₂def
  have hA₁ : 1 ≤ A₁ := by
    have : 0 ≤ ∑ w, AI w := Finset.sum_nonneg fun w _ ↦ zero_le_one.trans (hAI1 w)
    linarith
  have hA₂ : 1 ≤ A₂ := by
    have : 0 ≤ ∑ v, AF v := Finset.sum_nonneg fun v _ ↦ zero_le_one.trans (hAF1 v)
    linarith
  have hA₁le : ∀ w ∈ (univ : Finset (InfinitePlace K)), AI w ≤ A₁ := fun w hw ↦ by
    have := Finset.single_le_sum (fun w _ ↦ zero_le_one.trans (hAI1 w)) hw
    linarith
  have hA₂le : ∀ v ∈ (univ : Finset {v : FinitePlace K // v ∈ Sfin}), AF v ≤ A₂ := fun v hv ↦ by
    have := Finset.single_le_sum (fun v _ ↦ zero_le_one.trans (hAF1 v)) hv
    linarith
  set A' : ℝ := A₁ * A₂ with hA'
  have hA'1 : 1 ≤ A' := by nlinarith
  refine ⟨A' ^ (finrank ℚ K + #Sfin), by positivity, ?_, ?_⟩
  · rw [pointHeightConst, hA', hA₁def, hA₂def]
    congr 3
    · exact Finset.sum_congr rfl fun w _ ↦ hAIeq w _
    · exact Finset.sum_congr rfl fun v _ ↦ hAFeq v _
  intro Q t hQ ht x hx hinf hfin hout
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le one_pos hQ
  have hnn : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) ≤ ⨆ i, v (x i) :=
    fun v ↦ Real.iSup_nonneg fun i ↦ v.nonneg _
  have hcle : ∀ (v : AbsoluteValue K ℝ) (i : ι), Q ^ c v i ≤ Q ^ (⨆ i, c v i) := fun v i ↦
    Real.rpow_le_rpow_of_exponent_le hQ (Finite.le_ciSup_of_le i le_rfl)
  have hI : ∀ w : InfinitePlace K, (⨆ i, w (x i)) ≤ A' * (t * Q ^ (⨆ i, c w.1 i)) := by
    intro w
    have hb : ∀ k, w.1 (L w.1 k x) ≤ t * Q ^ (⨆ i, c w.1 i) := fun k ↦
      (hinf w k).trans (by nlinarith [hcle w.1 k, Real.rpow_nonneg hQ0.le (c w.1 k)])
    have hb0 : (0 : ℝ) ≤ t * Q ^ (⨆ i, c w.1 i) := by positivity
    refine Real.iSup_le (fun i ↦ le_trans (hAI w x _ hb0 hb i) ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right
      (le_trans (hA₁le w (mem_univ w)) (le_mul_of_one_le_right (by linarith) hA₂)) hb0
  have hF : ∀ v ∈ Sfin, (⨆ i, v (x i)) ≤ A' * Q ^ (⨆ i, c v.1 i) := by
    intro v hv
    have hb : ∀ k, v.1 (L v.1 k x) ≤ Q ^ (⨆ i, c v.1 i) := fun k ↦ (hfin v hv k).trans (hcle v.1 k)
    have hb0 : (0 : ℝ) ≤ Q ^ (⨆ i, c v.1 i) := Real.rpow_nonneg hQ0.le _
    refine Real.iSup_le (fun i ↦ le_trans (hAF ⟨v, hv⟩ x _ hb0 hb i) ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right
      (le_trans (hA₂le ⟨v, hv⟩ (mem_univ _)) (le_mul_of_one_le_left (by linarith) hA₁)) hb0
  have hO : ∀ v : FinitePlace K, v ∉ Sfin → (⨆ i, v (x i)) ≤ 1 := fun v hv ↦
    Real.iSup_le (fun i ↦ hout v hv i) zero_le_one
  have hkey : Height.mulHeight x ≤ A' ^ (finrank ℚ K + #Sfin) * t ^ finrank ℚ K *
      Q ^ (∑ w : InfinitePlace K, (w.mult : ℝ) * (⨆ i, c w.1 i) + ∑ v ∈ Sfin, (⨆ i, c v.1 i)) := by
    rw [NumberField.mulHeight_eq hx]
    have h1 : (∏ w : InfinitePlace K, (⨆ i, w (x i)) ^ w.mult)
        ≤ ∏ w : InfinitePlace K, (A' * t * Q ^ (⨆ i, c w.1 i)) ^ w.mult :=
      Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (hnn w.1) _)
        fun w _ ↦ pow_le_pow_left₀ (hnn w.1) (by rw [mul_assoc]; exact hI w) _
    have h2 : (∏ᶠ v : FinitePlace K, ⨆ i, v (x i)) ≤ ∏ v ∈ Sfin, A' * Q ^ (⨆ i, c v.1 i) := by
      refine le_trans (finprod_le_prod_of_le_one_outside Sfin (fun v ↦ hnn v.1) hO
        (FinitePlace.hasFiniteMulSupport_iSup_wedge hx)) ?_
      exact Finset.prod_le_prod₀ (fun v _ ↦ hnn v.1) fun v hv ↦ hF v hv
    have h3 : (0 : ℝ) ≤ ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) := finprod_nonneg fun v ↦ hnn v.1
    have h4 : (0 : ℝ) ≤ ∏ w : InfinitePlace K, (A' * t * Q ^ (⨆ i, c w.1 i)) ^ w.mult :=
      Finset.prod_nonneg fun w _ ↦ pow_nonneg (by positivity) _
    refine le_trans (mul_le_mul h1 h2 h3 h4) ?_
    rw [prod_mul_rpow_pow hQ0 univ (fun w : InfinitePlace K ↦ ⨆ i, c w.1 i) (fun w ↦ w.mult),
      show (∏ v ∈ Sfin, A' * Q ^ (⨆ i, c v.1 i))
          = ∏ v ∈ Sfin, (A' * Q ^ (⨆ i, c v.1 i)) ^ (fun _ : FinitePlace K ↦ 1) v from by simp,
      prod_mul_rpow_pow hQ0 Sfin (fun v : FinitePlace K ↦ ⨆ i, c v.1 i) (fun _ ↦ 1)]
    rw [mul_mul_mul_comm, ← Real.rpow_add hQ0]
    have hmult : ∑ w : InfinitePlace K, w.mult = finrank ℚ K := by
      rw [← NumberField.totalWeight_eq_sum_mult K, NumberField.totalWeight_eq_finrank]
    have hcard : ∑ _v ∈ Sfin, 1 = #Sfin := by simp
    have he1 : (∑ a : InfinitePlace K, (⨆ i, c a.1 i) * (a.mult : ℝ))
        = ∑ w : InfinitePlace K, (w.mult : ℝ) * ⨆ i, c w.1 i :=
      Finset.sum_congr rfl fun w _ ↦ mul_comm _ _
    have he2 : (∑ a ∈ Sfin, (⨆ i, c a.1 i) * (((1 : ℕ) : ℝ))) = ∑ v ∈ Sfin, ⨆ i, c v.1 i :=
      Finset.sum_congr rfl fun v _ ↦ by push_cast; ring
    rw [hmult, hcard, he1, he2, mul_pow, pow_add]
    exact le_of_eq (by ring)
  linarith [Height.one_le_mulHeight x, hkey]

variable [Fintype ι]

open scoped Classical in
/-- **The first minimum of an approximation domain is at least a negative power of `Q`**: a
nonzero point of the domain has height at least `1`, and its height is at most a constant times
the dilation to the power `d` times `Q` to the sum of the largest exponents. -/
theorem exists_pos_forall_rpow_le_successiveMinimum
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) :
    ∃ B : ℝ, 0 < B ∧
      B ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, |c w.1 i| + ∑ v ∈ Sfin, ∑ i, |c v.1 i| + 1)
        / finrank ℚ K ∧
      ∃ Q₁ : ℝ, 1 ≤ Q₁ ∧ Q₁ = max 1 (pointHeightConst Sfin L) ∧ ∀ Q : ℝ, Q₁ ≤ Q →
        Q ^ (-B) ≤ successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) 0 := by
  obtain ⟨A, hA, hAeq, hW⟩ := exists_pos_forall_one_le_mul_pow_rpow hLInf hLFin c
  set W : ℝ := ∑ w : InfinitePlace K, (w.mult : ℝ) * (⨆ i, c w.1 i) + ∑ v ∈ Sfin, (⨆ i, c v.1 i)
    with hWdef
  have hd : 0 < finrank ℚ K := finrank_pos
  have hd0 : ((finrank ℚ K : ℝ)) ≠ 0 := by positivity
  have hsup : ∀ v : AbsoluteValue K ℝ, (⨆ i, c v i) ≤ ∑ i, |c v i| := fun v ↦
    ciSup_le fun i ↦ (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i ↦ |c v i|) (fun i _ ↦ abs_nonneg _) (mem_univ i))
  have hWabs : max W 0
      ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, |c w.1 i| + ∑ v ∈ Sfin, ∑ i, |c v.1 i| := by
    refine max_le (add_le_add (Finset.sum_le_sum fun w _ ↦ ?_)
      (Finset.sum_le_sum fun v _ ↦ hsup v.1)) (add_nonneg (Finset.sum_nonneg fun w _ ↦ ?_)
      (Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _))
    · exact mul_le_mul_of_nonneg_left (hsup w.1) (Nat.cast_nonneg _)
    · exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  refine ⟨(max W 0 + 1) / finrank ℚ K, by positivity,
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _), max 1 A, le_max_left _ _,
    by rw [hAeq], fun Q hQ ↦ ?_⟩
  set B : ℝ := (max W 0 + 1) / finrank ℚ K with hB
  have hQ1 : (1 : ℝ) ≤ Q := le_trans (le_max_left _ _) hQ
  have hQA : A ≤ Q := le_trans (le_max_right _ _) hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le one_pos hQ1
  have hBd : B * finrank ℚ K = max W 0 + 1 := div_mul_cancel₀ _ hd0
  have hprod : A * Q ^ (W - B * finrank ℚ K) ≤ 1 := by
    have h1 : Q ^ (W - B * finrank ℚ K) ≤ Q ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hQ1 (by rw [hBd]; linarith [le_max_left W 0])
    rw [Real.rpow_neg hQ0.le, Real.rpow_one] at h1
    have h2 : A * Q⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hQ0, one_mul]
      exact hQA
    nlinarith [Real.rpow_nonneg hQ0.le (W - B * finrank ℚ K)]
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ0.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ0.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  refine le_successiveMinimum _ (convex_approxBody L c Q) (fun z hz ↦ neg_mem_approxBody hz)
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ0)⟩
    (isBounded_approxBody hLInf c Q) Fintype.card_pos ?_
  intro t ht x hx hind
  by_contra hcon
  push Not at hcon
  have hne : x 0 ≠ 0 := hind.ne_zero 0
  have hinf : ∀ (w : InfinitePlace K) (i : ι), w (L w.1 i (x 0)) ≤ t * Q ^ c w.1 i := by
    intro w i
    have h := (mem_smul_approxBody_iff ht).1 (hx 0).2 w i
    rwa [normAtPlace_sum_mixedEmbedding] at h
  have hfin : ∀ v ∈ Sfin, ∀ i : ι, v (L v.1 i (x 0)) ≤ Q ^ c v.1 i := by
    intro v hv i
    have h := (hx 0).1.1 v hv i
    rwa [abs_of_pos hQ0] at h
  have hkey := hW Q t hQ1 ht (x 0) hne hinf hfin (hx 0).1.2
  have hpow : t ^ finrank ℚ K < Q ^ (-(B * finrank ℚ K)) := by
    have h1 : t ^ finrank ℚ K < (Q ^ (-B)) ^ finrank ℚ K :=
      pow_lt_pow_left₀ hcon ht.le hd.ne'
    rwa [← Real.rpow_natCast (Q ^ (-B)) (finrank ℚ K), ← Real.rpow_mul hQ0.le,
      show -B * (finrank ℚ K : ℝ) = -(B * finrank ℚ K) by ring] at h1
  have hQW : (0 : ℝ) < Q ^ W := Real.rpow_pos_of_pos hQ0 _
  have hchain : A * t ^ finrank ℚ K * Q ^ W < A * Q ^ (W - B * finrank ℚ K) := by
    have heq : A * Q ^ (-(B * (finrank ℚ K : ℝ))) * Q ^ W = A * Q ^ (W - B * finrank ℚ K) := by
      rw [mul_assoc, ← Real.rpow_add hQ0]
      ring_nf
    have h1 : A * t ^ finrank ℚ K < A * Q ^ (-(B * (finrank ℚ K : ℝ))) :=
      mul_lt_mul_of_pos_left hpow hA
    have h2 := mul_lt_mul_of_pos_right h1 hQW
    rwa [heq] at h2
  linarith

theorem _root_.Real.rpow_le_of_pow_le_rpow {x Q a b : ℝ} {d : ℕ} (hQ : 1 ≤ Q) (hx : 0 ≤ x)
    (hd : d ≠ 0) (h : x ^ d ≤ Q ^ a) (hab : a ≤ b * d) : x ≤ Q ^ b := by
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le one_pos hQ
  have h1 : Q ^ a ≤ (Q ^ b) ^ d := by
    rw [← Real.rpow_natCast (Q ^ b) d, ← Real.rpow_mul hQ0.le]
    exact Real.rpow_le_rpow_of_exponent_le hQ hab
  exact (pow_le_pow_iff_left₀ hx (Real.rpow_nonneg hQ0.le b) hd).1 (h.trans h1)

variable (Sfin L) in
open scoped Classical in
/-- **The level above which the minima lie between `Q ^ (-B)` and `Q ^ B`**: the larger of
`max 1 (pointHeightConst Sfin L)` and `2 ^ (d #ι) ∏_{v ∈ Sfin} N(v) ^ #ι / approxConst Sfin L`. -/
noncomputable def minimaThreshold : ℝ :=
  max (max 1 (pointHeightConst Sfin L))
    (max (2 ^ (finrank ℚ K * Fintype.card ι) *
      (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι) /
        approxConst Sfin L) 1)

open scoped Classical in
/-- **The minima of an approximation domain lie between two powers of `Q`** (Bombieri–Gubler,
Step IX): the first is at least `Q ^ (-B)` because a nonzero point has height at least `1`, and
the last is then at most `Q ^ B` by Minkowski's second theorem over `K` from above. -/
theorem exists_pos_forall_rpow_le_successiveMinimum_le
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) :
    ∃ B : ℝ, 0 < B ∧
      B ≤ Fintype.card ι * (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, |c w.1 i|
        + ∑ v ∈ Sfin, ∑ i, |c v.1 i| + 1) / finrank ℚ K ∧
      ∃ Q₁ : ℝ, 1 ≤ Q₁ ∧ Q₁ = minimaThreshold Sfin L ∧ ∀ Q : ℝ, Q₁ ≤ Q → ∀ j < Fintype.card ι,
        Q ^ (-B) ≤ successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) j ∧
          successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) j ≤ Q ^ B := by
  obtain ⟨B₀, hB₀, hB₀le, Q₁, hQ₁, hQ₁eq, hlow⟩ :=
    exists_pos_forall_rpow_le_successiveMinimum hLInf hLFin c
  set N := Fintype.card ι with hN
  set d := finrank ℚ K with hd
  have hd0 : 0 < d := finrank_pos
  have hN0 : 0 < N := Fintype.card_pos
  set Wa : ℝ := ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, |c w.1 i|
    + ∑ v ∈ Sfin, ∑ i, |c v.1 i| with hWa
  have hWa0 : 0 ≤ Wa := add_nonneg
    (Finset.sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun i _ ↦ abs_nonneg _))
    (Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  have hWle : |approxWeight Sfin c| ≤ Wa := by
    rw [approxWeight]
    refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun w _ ↦ ?_)) ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun v _ ↦ Finset.abs_sum_le_sum_abs _ _)))
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
  set A₂ : ℝ := 2 ^ (d * N) *
    (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ N) / approxConst Sfin L with hA₂
  set m : ℕ := N - 1 with hm
  have hmN : m + 1 = N := by omega
  set W : ℝ := approxWeight Sfin c with hW
  set B : ℝ := max B₀ ((|W| + B₀ * m * d + 1) / d) with hBdef
  have hB : 0 < B := lt_of_lt_of_le hB₀ (le_max_left _ _)
  have hBle : B ≤ N * (Wa + 1) / d := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
    have hmR : (m : ℝ) + 1 = N := by exact_mod_cast hmN
    have hB₀d : B₀ * d ≤ Wa + 1 := by rwa [le_div_iff₀ hd'] at hB₀le
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    refine max_le ?_ ?_
    · rw [le_div_iff₀ hd']
      nlinarith
    · rw [div_le_div_iff_of_pos_right hd']
      nlinarith [mul_le_mul_of_nonneg_left hB₀d hm0]
  refine ⟨B, hB, hBle, max Q₁ (max A₂ 1), le_trans hQ₁ (le_max_left _ _),
    by rw [hQ₁eq, minimaThreshold], fun Q hQ j hj ↦ ?_⟩
  have hQ1 : (1 : ℝ) ≤ Q := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hQ
  have hQA₂ : A₂ ≤ Q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hQ
  have hQQ₁ : Q₁ ≤ Q := le_trans (le_max_left _ _) hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le one_pos hQ1
  have hDt : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ0.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hDt
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ0.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  set μ : ℕ → ℝ := successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) with hμ
  have hmono : ∀ i j : ℕ, i ≤ j → j < N → μ i ≤ μ j := fun i j hij hjN ↦
    successiveMinimum_le_of_le _ (convex_approxBody L c Q) (fun z hz ↦ neg_mem_approxBody hz)
      ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ0)⟩
      (isBounded_approxBody hLInf c Q) hij hjN
  have hlow0 : Q ^ (-B₀) ≤ μ 0 := hlow Q hQQ₁
  have hlowj : ∀ i, i < N → Q ^ (-B₀) ≤ μ i := fun i hi ↦ le_trans hlow0 (hmono 0 i (by omega) hi)
  have hnneg : ∀ i, 0 ≤ μ i := fun i ↦ successiveMinimum_nonneg _ _ _
  have hupper : μ m ≤ Q ^ B := by
    have hprod := prod_successiveMinimum_approx_le hLInf hLFin c hQ0
    have hsplit : ∏ i ∈ Finset.range N, μ i = (∏ i ∈ Finset.range m, μ i) * μ m := by
      conv_lhs => rw [← hmN]
      rw [Finset.prod_range_succ]
    have hge : (Q ^ (-B₀)) ^ m ≤ ∏ i ∈ Finset.range m, μ i := by
      have := Finset.prod_le_prod₀ (s := Finset.range m) (f := fun _ ↦ Q ^ (-B₀)) (g := μ)
        (fun i _ ↦ Real.rpow_nonneg hQ0.le _)
        (fun i hi ↦ hlowj i (by rw [Finset.mem_range] at hi; omega))
      rwa [Finset.prod_const, Finset.card_range] at this
    have hmid : (Q ^ (-B₀)) ^ m * μ m ≤ ∏ i ∈ Finset.range N, μ i := by
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hge (hnneg _)
    have hpowle : ((Q ^ (-B₀)) ^ m * μ m) ^ d ≤ A₂ * Q ^ (-W) :=
      le_trans (pow_le_pow_left₀
        (mul_nonneg (pow_nonneg (Real.rpow_nonneg hQ0.le _) _) (hnneg _)) hmid d) hprod
    have hQpow : ((Q ^ (-B₀)) ^ m) ^ d = Q ^ (-(B₀ * m * d)) := by
      rw [← Real.rpow_natCast (Q ^ (-B₀)) m, ← Real.rpow_mul hQ0.le,
        ← Real.rpow_natCast (Q ^ (-B₀ * (m : ℝ))) d, ← Real.rpow_mul hQ0.le]
      ring_nf
    have h1 : Q ^ (-(B₀ * (m : ℝ) * d)) * μ m ^ d ≤ A₂ * Q ^ (-W) := by
      rw [← hQpow, ← mul_pow]
      exact hpowle
    have h2 : A₂ * Q ^ (-W) ≤ Q ^ (1 + |W|) := by
      have hle : Q ^ (-W) ≤ Q ^ |W| := Real.rpow_le_rpow_of_exponent_le hQ1 (neg_le_abs _)
      have h := mul_le_mul hQA₂ hle (Real.rpow_nonneg hQ0.le _) hQ0.le
      rwa [show Q * Q ^ |W| = Q ^ (1 + |W|) by rw [Real.rpow_add hQ0, Real.rpow_one]] at h
    have hkey : μ m ^ d ≤ Q ^ (|W| + B₀ * m * d + 1) := by
      have h4 : μ m ^ d = Q ^ (B₀ * (m : ℝ) * d) * (Q ^ (-(B₀ * (m : ℝ) * d)) * μ m ^ d) := by
        rw [← mul_assoc, ← Real.rpow_add hQ0, add_neg_cancel, Real.rpow_zero, one_mul]
      rw [h4]
      have h5 : Q ^ (B₀ * (m : ℝ) * d) * (Q ^ (-(B₀ * (m : ℝ) * d)) * μ m ^ d)
          ≤ Q ^ (B₀ * (m : ℝ) * d) * Q ^ (1 + |W|) :=
        mul_le_mul_of_nonneg_left (le_trans h1 h2) (Real.rpow_nonneg hQ0.le _)
      refine le_trans h5 (le_of_eq ?_)
      rw [← Real.rpow_add hQ0]
      ring_nf
    refine Real.rpow_le_of_pow_le_rpow hQ1 (hnneg _) hd0.ne' hkey ?_
    have hle : (|W| + B₀ * m * d + 1) / d ≤ B := le_max_right _ _
    rw [div_le_iff₀ (by positivity)] at hle
    linarith
  refine ⟨le_trans (Real.rpow_le_rpow_of_exponent_le hQ1 ?_) (hlowj j hj),
    le_trans (hmono j m (by omega) (by omega)) hupper⟩
  have : B₀ ≤ B := le_max_left _ _
  linarith

end NumberField

end
end Upstream104

-- Upstream file DiophantineApproximation/WedgeExponentBound.lean
section Upstream105
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# The weight of the wedge domain is negative

The wedge domain of Layer 4.5 is an approximation domain in `⋀^p Kⁱ` whose exponents move with the
level `Q`. Step IX of Bombieri–Gubler's proof needs its weight to be negative uniformly in `Q`,
and this file proves it for every system of exponents whose weight is given by the exact formula
of Layer 4.5 (`NumberField.rpow_approxWeight_wedgeExponent`): the wedge domain of the book, and the
wedge domain with the minima at one place (`NumberField.rpow_approxWeight_wedgeExponentAt`) that
Layer 6.1 uses.

Lemma 7.5.31 bounds `Q` to that weight by a constant times the jump `(μ (k - 1) / μ k) ^ d` of the
minima, and the choice (7.41) of `k` bounds that jump by the last minimum, which Layer 4.3 bounds
below by a positive power of `Q`. Together: the weight is at most `weight / (2 (#ι) ^ 2)` at every
large enough level — a negative number fixed in advance.

## Main results

* `NumberField.exists_forall_approxWeight_wedgeExponent_le`: **the negative weight**, uniformly in
  the level, the rank and the exponents.
* `Real.abs_logb_le`, `Real.le_div_of_rpow_pow_le`: the two arithmetic steps, factored out.

## Implementation notes

⚠ **The rank enters the weight only through `N - R`.** The chain raises the jump to the power
`d N (N - R)`, so the constant that survives depends on `R`; it is bounded by taking the maximum
of the base with `1` and the exponent with `(#ι) ^ 2`, which is why the conclusion carries
`2 (#ι) ^ 2` and not the sharper `2 N (N - R)`.

⚠ **The statement quantifies over the exponents and over `R` after `Q`.** Layer 6.1 chooses `k`,
the bijection and the realizing vectors only after it has fixed `Q`, so every constant here is
chosen before any of them; the exponents enter only through the exact formula for their weight.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Lemma 7.5.31 and 7.5.32 (Step IX).

This is part of Layer 6.1 of the `DiophantineApproximation` roadmap.
-/

section

open Finset Module NumberField NumberField.mixedEmbedding exteriorPower

namespace Real

/-- A logarithm to a base greater than one, of an argument confined between two powers. -/
theorem abs_logb_le {Q X G : ℝ} (hQ : 1 < Q) (hX : 0 < X) (h1 : Q ^ (-G) ≤ X) (h2 : X ≤ Q ^ G) :
    |Real.logb Q X| ≤ G := by
  have hQ0 : (0 : ℝ) < Q := lt_trans one_pos hQ
  have hlogQ : 0 < Real.log Q := Real.log_pos hQ
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · rw [Real.logb, le_div_iff₀ hlogQ]
    have h := Real.log_le_log (Real.rpow_pos_of_pos hQ0 (-G)) h1
    rwa [Real.log_rpow hQ0] at h
  · rw [Real.logb, div_le_iff₀ hlogQ]
    have h := Real.log_le_log hX h2
    rwa [Real.log_rpow hQ0] at h

/-- From a power of `Q` to an exponent bound: if `(Q ^ a) ^ s` is at most `C * Q ^ W` with `W`
negative, `C` at least `1` and `Q` large enough that `2 log C ≤ (-W) log Q`, then `a` is at most
`W / (2 N ^ 2)` for every `N` with `s ≤ N ^ 2`. -/
theorem le_div_of_rpow_pow_le {a W Q C : ℝ} {s N : ℕ} (hQ : 1 < Q) (hs : 0 < s)
    (hsN : s ≤ N ^ 2) (hW : W < 0) (hC : 1 ≤ C)
    (hlogQ : 2 * Real.log C ≤ (-W) * Real.log Q) (h : (Q ^ a) ^ s ≤ C * Q ^ W) :
    a ≤ W / (2 * (N : ℝ) ^ 2) := by
  have hQ0 : (0 : ℝ) < Q := lt_trans one_pos hQ
  have hlog : 0 < Real.log Q := Real.log_pos hQ
  have hpow : (Q ^ a) ^ s = Q ^ (a * s) := by
    rw [← Real.rpow_natCast (Q ^ a) s, ← Real.rpow_mul hQ0.le]
  rw [hpow] at h
  have hlogle : a * s * Real.log Q ≤ Real.log C + W * Real.log Q := by
    have hle := Real.log_le_log (Real.rpow_pos_of_pos hQ0 _) h
    rwa [Real.log_rpow hQ0, Real.log_mul (by linarith) (Real.rpow_pos_of_pos hQ0 W).ne',
      Real.log_rpow hQ0] at hle
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hsN' : (s : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hsN
  have hN0 : (0 : ℝ) < (N : ℝ) ^ 2 := lt_of_lt_of_le hs0 hsN'
  have hhalf : a * s ≤ W / 2 := by
    have : a * s * Real.log Q ≤ (W / 2) * Real.log Q := by nlinarith
    exact le_of_mul_le_mul_right (by linarith) hlog
  have hwc : a < 0 := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  have hstep : a * (2 * (N : ℝ) ^ 2) ≤ a * (2 * s) :=
    mul_le_mul_of_nonpos_left (by linarith) hwc.le
  nlinarith

end Real

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]

open scoped Classical in
/-- **The constant of the wedge weight**: `max (max C₁ 1 ^ (N ^ 2) / A₃) 1`, where
`C₁ = C ^ (M d) a₂ ^ binom(N - 1, p - 1)`, `a₂ = 2 ^ (d N) ∏_{v ∈ Sfin} N(v) ^ N / approxConst`
and `A₃ = 2 ^ (d N) / ((d N)! c_K ^ (d N) approxConst)`. -/
noncomputable def wedgeWeightConst (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (C : ℝ) (p : ℕ) : ℝ :=
  max (max (C ^ (Fintype.card (Set.powersetCard ι p) * finrank ℚ K) *
      (2 ^ (finrank ℚ K * Fintype.card ι) *
        (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι) /
          approxConst Sfin L) ^ ((Fintype.card ι - 1).choose (p - 1))) 1 ^
      (Fintype.card ι ^ 2) *
    (2 ^ (finrank ℚ K * Fintype.card ι) / ((finrank ℚ K * Fintype.card ι).factorial *
      integralBasisHouse K ^ (finrank ℚ K * Fintype.card ι) * approxConst Sfin L))⁻¹) 1

omit [LinearOrder ι] in
open scoped Classical in
/-- **The weight of the wedge domain is negative, uniformly in the level** (Bombieri–Gubler,
7.5.31 and (7.41) put together): for a domain of rank `R` with `1 ≤ R ≤ k` whose jump at `k` is
large enough, every system of exponents in `⋀^p` with the exact weight of Layer 4.5 at the minima
of the domain has weight at most `weight / (2 (#ι) ^ 2)` at every large enough level, and that is a
negative number depending on nothing but the data. -/
theorem exists_forall_approxWeight_wedgeExponent_le [Nonempty ι]
    {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {c : AbsoluteValue K ℝ → ι → ℝ}
    (hc : approxWeight Sfin c < 0) {C : ℝ} (hC : 0 < C) {k p : ℕ}
    (hkp : k + p = Fintype.card ι) (hp : 0 < p) :
    ∃ Q₂ : ℝ, 1 < Q₂ ∧ Q₂ = max 2 (Real.exp (2 * Real.log (wedgeWeightConst Sfin L C p) /
        (-approxWeight Sfin c))) ∧ ∀ Q : ℝ, Q₂ ≤ Q → ∀ R : ℕ, 1 ≤ R → R ≤ k →
      (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (k - 1) /
          successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k) ^ (Fintype.card ι - R)
        ≤ (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)
            (Fintype.card ι - 1))⁻¹ →
      ∀ c' : AbsoluteValue K ℝ → Set.powersetCard ι p → ℝ,
      Q ^ approxWeight Sfin c' =
        Q ^ ((Fintype.card ι - 1).choose (p - 1) * approxWeight Sfin c) *
          (C ^ Fintype.card (Set.powersetCard ι p) *
            (∏ j ∈ Finset.range (Fintype.card ι),
              successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) j) ^
                (Fintype.card ι - 1).choose (p - 1) *
              (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (k - 1) /
                successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k)) ^
            finrank ℚ K →
        approxWeight Sfin c' ≤ approxWeight Sfin c / (2 * (Fintype.card ι : ℝ) ^ 2) := by
  set N := Fintype.card ι with hN
  set d := finrank ℚ K with hd
  set W := approxWeight Sfin c with hW
  set M := Fintype.card (Set.powersetCard ι p) with hM
  set a₂ : ℝ := 2 ^ (d * N) *
    (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ N) / approxConst Sfin L with ha₂
  set C₁ : ℝ := C ^ (M * d) * a₂ ^ ((N - 1).choose (p - 1)) with hC₁
  set A₃ : ℝ := 2 ^ (d * N) / ((d * N).factorial * integralBasisHouse K ^ (d * N) *
    approxConst Sfin L) with hA₃
  have hconst : 0 < approxConst Sfin L := approxConst_pos hLInf hLFin
  have hA₃0 : 0 < A₃ := by
    have := zero_lt_one.trans_le (one_le_integralBasisHouse K)
    rw [hA₃]
    positivity
  have ha₂0 : 0 ≤ a₂ := by
    rw [ha₂]
    positivity
  have hC₁0 : 0 ≤ C₁ := by
    rw [hC₁]
    positivity
  set C₂ : ℝ := max (max C₁ 1 ^ (N ^ 2) * A₃⁻¹) 1 with hC₂
  have hC₂1 : 1 ≤ C₂ := le_max_right _ _
  have hC₂0 : 0 < C₂ := lt_of_lt_of_le one_pos hC₂1
  refine ⟨max 2 (Real.exp (2 * Real.log C₂ / (-W))), lt_of_lt_of_le one_lt_two (le_max_left _ _),
    by rw [hC₂, hC₁, ha₂, hA₃, wedgeWeightConst], fun Q hQ R hR1 hRk hjump c' hc' ↦ ?_⟩
  have hQ2 : (2 : ℝ) ≤ Q := le_trans (le_max_left _ _) hQ
  have hQ1 : (1 : ℝ) < Q := by linarith
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hlogQ : 2 * Real.log C₂ ≤ (-W) * Real.log Q := by
    have hexp : Real.exp (2 * Real.log C₂ / (-W)) ≤ Q := le_trans (le_max_right _ _) hQ
    have hle : 2 * Real.log C₂ / (-W) ≤ Real.log Q := by
      have := Real.log_le_log (Real.exp_pos _) hexp
      rwa [Real.log_exp] at this
    rw [div_le_iff₀ (by linarith)] at hle
    linarith
  set μ := successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) with hμ
  have hDt : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ0.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hDt
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ0.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  have hNpos : 0 < N := Fintype.card_pos
  have hkN : k < N := by omega
  have hμpos : ∀ j, j < N → 0 < μ j := fun j hj ↦
    successiveMinimum_pos _ (convex_approxBody L c Q) (fun z hz ↦ neg_mem_approxBody hz)
      ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ0)⟩
      (isBounded_approxBody hLInf c Q) hj
  set r : ℝ := μ (k - 1) / μ k with hr
  have hr0 : 0 ≤ r := le_of_lt (div_pos (hμpos _ (by omega)) (hμpos k hkN))
  set s : ℕ := N * (N - R) with hs
  have hs0 : 0 < s := Nat.mul_pos hNpos (by omega)
  have hsN : s ≤ N ^ 2 := by
    rw [hs, sq]
    exact Nat.mul_le_mul_left N (by omega)
  have hmink := le_successiveMinimum_approx_pow (Sfin := Sfin) (L := L) hLInf hLFin c hQ0
  have hchain : r ^ (d * s) ≤ A₃⁻¹ * Q ^ W := by
    have h1 : r ^ (d * s) = (r ^ (N - R)) ^ (d * N) := by
      rw [← pow_mul]
      congr 1
      rw [hs]
      ring
    have h2 : (r ^ (N - R)) ^ (d * N) ≤ ((μ (N - 1))⁻¹) ^ (d * N) :=
      pow_le_pow_left₀ (pow_nonneg hr0 _) hjump _
    have h4 : (μ (N - 1) ^ (d * N))⁻¹ ≤ (A₃ * Q ^ (-W))⁻¹ := inv_anti₀ (by positivity) hmink
    calc r ^ (d * s) = (r ^ (N - R)) ^ (d * N) := h1
      _ ≤ ((μ (N - 1))⁻¹) ^ (d * N) := h2
      _ = (μ (N - 1) ^ (d * N))⁻¹ := by rw [inv_pow]
      _ ≤ (A₃ * Q ^ (-W))⁻¹ := h4
      _ = A₃⁻¹ * Q ^ W := by rw [mul_inv, Real.rpow_neg hQ0.le, inv_inv]
  have hwedge := rpow_approxWeight_le_of_eq hLInf hLFin c hQ1 hC hkp hp hc'
  have hQw0 : (0 : ℝ) ≤ Q ^ approxWeight Sfin (c') :=
    (Real.rpow_pos_of_pos hQ0 _).le
  have hfinal : (Q ^ approxWeight Sfin (c')) ^ s ≤ C₂ * Q ^ W := by
    have h1 : (Q ^ approxWeight Sfin (c')) ^ s ≤ (C₁ * r ^ d) ^ s :=
      pow_le_pow_left₀ hQw0 hwedge s
    have h2 : (C₁ * r ^ d) ^ s = C₁ ^ s * r ^ (d * s) := by
      rw [mul_pow, ← pow_mul]
    have h3 : C₁ ^ s ≤ max C₁ 1 ^ (N ^ 2) :=
      le_trans (pow_le_pow_left₀ hC₁0 (le_max_left _ _) s)
        (pow_le_pow_right₀ (le_max_right _ _) hsN)
    have h4 : C₁ ^ s * r ^ (d * s) ≤ max C₁ 1 ^ (N ^ 2) * (A₃⁻¹ * Q ^ W) :=
      mul_le_mul h3 hchain (pow_nonneg hr0 _) (by positivity)
    have h5 : max C₁ 1 ^ (N ^ 2) * (A₃⁻¹ * Q ^ W) ≤ C₂ * Q ^ W := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQ0.le _)
    rw [h2] at h1
    linarith
  exact Real.le_div_of_rpow_pow_le hQ1 hs0 hsN hc hC₂1 hlogQ hfinal

end NumberField

end
end Upstream105

-- Upstream file DiophantineApproximation/WedgeRecovery.lean
section Upstream106
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/



/-!
# Recovering a subspace from the span of its wedges

For a basis `x` of `Kⁱ` and `k + p = #ι`, Lemma 7.5.33 of Bombieri–Gubler says that the span
`wedgeSpan k p x` of the wedges of the `p`-subsets meeting `x 0, …, x (k - 1)` determines the span
of those `k` vectors (`WedgeForm.lean`). Layer 6.1 needs that as a **function** of the subspace:
finitely many subspaces of `⋀^p Kⁱ` must yield finitely many subspaces of `Kⁱ`, and the map that
does it cannot mention the basis. `exteriorPower.recoverSpan` is that map — the span of the vectors
all of whose wedges lie in the given subspace — and it inverts `wedgeSpan`.

The file also carries the two facts about a **unitriangular change** of a family that Layer 6.1
needs beside it: it does not change the span of an initial segment, and that span is proper when
the segment is.

## Main results

* `exteriorPower.recoverSpan`: the subspace of `Kⁱ` recovered from a subspace of `⋀^p Kⁱ`.
* `exteriorPower.recoverSpan_wedgeSpan`: **Lemma 7.5.33 as a function** — it recovers the span of
  the first `k` members of a basis from the span of the wedges that meet them.
* `Submodule.span_image_add_sum_smul_eq`: a unitriangular change of a family does not change the
  span of an initial segment.
* `Submodule.span_image_setOf_lt_ne_top`: the span of a proper initial segment is proper.

## Implementation notes

⚠ **The recovered subspace is a span, not a carrier.** `recoverSpan` is defined as the span of the
set of vectors whose wedges all lie in `U`, and not as that set made into a submodule: the set is
one — the wedge is multilinear in each argument — but proving so needs an API for the Plücker
coordinates that nothing else in this development wants, while the span is a submodule for free and
is the same subspace whenever `U` is a `wedgeSpan`.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Lemma 7.5.33.

This is part of Layer 6.1 of the `DiophantineApproximation` roadmap.
-/

section

open Finset Module

namespace Submodule

variable {K : Type*} [Field K] {ι : Type*} {N : ℕ}

/-- The image of an initial segment of `Fin N` is a range. -/
theorem image_setOf_lt_eq_range {α : Type*} (x : Fin N → α) {k : ℕ} (hk : k ≤ N) :
    x '' {j : Fin N | (j : ℕ) < k} = Set.range fun i : Fin k ↦ x (Fin.castLE hk i) := by
  ext u
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Fin.castLE hk i, by simp, rfl⟩

/-- **The span of an initial segment of a family has rank at most its length.** -/
theorem finrank_span_image_setOf_lt_le (x : Fin N → ι → K) {k : ℕ} (hk : k ≤ N) :
    finrank K (span K (x '' {j : Fin N | (j : ℕ) < k})) ≤ k := by
  rw [image_setOf_lt_eq_range x hk]
  simpa [Set.finrank] using finrank_range_le_card (R := K) fun i : Fin k ↦ x (Fin.castLE hk i)

/-- **The span of a proper initial segment of a family is a proper subspace.** -/
theorem span_image_setOf_lt_ne_top [Fintype ι] (x : Fin (Fintype.card ι) → ι → K) {k : ℕ}
    (hk : k < Fintype.card ι) : span K (x '' {j | (j : ℕ) < k}) ≠ ⊤ := by
  intro htop
  have h := finrank_span_image_setOf_lt_le x hk.le
  rw [htop, finrank_top, finrank_fintype_fun_eq_card] at h
  omega

/-- **A unitriangular change of a family does not change the span of an initial segment.** -/
theorem span_image_add_sum_smul_eq (x : Fin N → ι → K) (ξ : Fin N → Fin N → K) (k : ℕ) :
    span K ((fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l) '' {j | (j : ℕ) < k})
      = span K (x '' {j | (j : ℕ) < k}) := by
  set y := fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l with hy
  refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
  · rintro _ ⟨j, hj, rfl⟩
    refine add_mem (subset_span ⟨j, hj, rfl⟩) (sum_mem fun l hl ↦ ?_)
    rw [Finset.mem_Iio] at hl
    have hlk : (l : ℕ) < k := lt_trans (Fin.lt_def.1 hl) hj
    exact smul_mem _ _ (subset_span ⟨l, hlk, rfl⟩)
  · have key : ∀ m : ℕ, ∀ j : Fin N, (j : ℕ) < m → (j : ℕ) < k →
        x j ∈ span K (y '' {j | (j : ℕ) < k}) := by
      intro m
      induction m with
      | zero => intro j hj; omega
      | succ m ih =>
        intro j hjm hjk
        have hxj : x j = y j - ∑ l ∈ Finset.Iio j, ξ j l • x l := by simp [hy]
        rw [hxj]
        refine sub_mem (subset_span ⟨j, hjk, rfl⟩) (sum_mem fun l hl ↦ ?_)
        rw [Finset.mem_Iio] at hl
        have hlj : (l : ℕ) < (j : ℕ) := Fin.lt_def.1 hl
        exact smul_mem _ _ (ih l (by omega) (by omega))
    rintro _ ⟨j, hj, rfl⟩
    exact key (j + 1) j (by omega) hj

end Submodule

namespace exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The span of `Kⁱ` recovered from a subspace of the Plücker coordinates** (Bombieri–Gubler,
Lemma 7.5.33, read as a function of the subspace): the span of the vectors every one of whose
wedges lies in `U`. -/
noncomputable def recoverSpan (p : ℕ) (U : Submodule K (Set.powersetCard ι p → K)) :
    Submodule K (ι → K) :=
  Submodule.span K {u : ι → K | ∀ (ω : Fin p → ι → K) (b : Fin p), ω b = u → plucker p ω ∈ U}

/-- **Lemma 7.5.33 as a function**: the span of the first `k` members of a basis is recovered from
the span of the wedges that meet them. -/
theorem recoverSpan_wedgeSpan {x : Fin (Fintype.card ι) → ι → K} (hx : LinearIndependent K x)
    {k p : ℕ} (h : k + p = Fintype.card ι) :
    recoverSpan p (wedgeSpan k p x) = Submodule.span K (x '' {j | (j : ℕ) < k}) := by
  have hset : {u : ι → K | ∀ (ω : Fin p → ι → K) (b : Fin p), ω b = u →
        plucker p ω ∈ wedgeSpan k p x}
      = (Submodule.span K (x '' {j | (j : ℕ) < k}) : Set (ι → K)) :=
    Set.ext fun u ↦ (mem_span_iff_forall_plucker_mem_wedgeSpan hx h u).symm
  rw [recoverSpan, hset, Submodule.span_eq]

end exteriorPower

end
end Upstream106

-- Upstream file DiophantineApproximation/WedgeDomainAt.lean
section Upstream107
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/



/-!
# The wedge domain with the minima at one place

The wedge domain of Layer 4.5 (`WedgeDomain.lean`) carries the minima `μ` at every infinite place,
read through one bijection `π v` per place from Evertse's lemma. Rounding those exponents to a grid
(Layer 6.1) then costs `#ι! ^ r` grids for the bijections, `r` the number of infinite places: the
`n d` in the exponent of the quantitative count. Evertse–Schlickewei 2002 avoid it by putting all
the minima at one place `v₀`, where Davenport's lemma (their § 9) needs one permutation only.

Here the place is an infinite place `w₀` with `mult w₀ ∣ [K : ℚ]`, `a = [K : ℚ] / mult w₀`, and the
move costs nothing but a constant. A vector `x j` realizing the `j`-th minimum `μ j` at every
infinite place is replaced by `β j • x j`, where Minkowski's first theorem for one scalar gives a
nonzero integer `β j` with `|β j|_w ≤ μ j⁻¹` at `w ≠ w₀` and `|β j|_{w₀} ≤ c μ j ^ (a - 1)`; the
product formula balances because `mult w₀ (a - 1) = [K : ℚ] - mult w₀`. The new vectors satisfy the
original bounds at every place but `w₀`, and `c μ j ^ a` times them at `w₀`. Evertse's lemma, run
with minima at `w₀` alone, then has only one bijection that matters, and the wedge domain
`NumberField.wedgeExponentAt` has the exponents of the domain plus a constant at every infinite
place, and `a` times the minima correction at `w₀` alone. Its weight is that of the wedge domain of
Layer 4.5 exactly (`NumberField.rpow_approxWeight_wedgeExponentAt`), so Layer 4.5's bounds on it
apply verbatim.

## Main results

* `NumberField.exists_ne_zero_le_of_unitConst_le`: Minkowski's first theorem for one scalar at
  the infinite places, with the constant `NumberField.unitConst K = 2 ^ [K : ℚ] √|D_K|`.
* `NumberField.exists_mult_dvd_finrank`: an infinite place whose multiplicity divides `[K : ℚ]`.
* `NumberField.exists_balance`: the scalar that moves a minimum to `w₀`.
* `NumberField.exists_plucker_mem_approxDomain_wedgeForms_at`: the wedges of Evertse's vectors
  built on the balanced vectors lie in the wedge domain at `w₀`, with one bijection.
* `NumberField.rpow_approxWeight_wedgeExponentAt`: its weight, exactly as in Layer 4.5.

## Implementation notes

⚠ **The place is infinite, not finite.** Evertse–Schlickewei need `v₀` nonarchimedean to keep
Davenport's coefficients at most `1` ((9.31)): their constants are absolute. Evertse's lemma over a
fixed field has a constant at the archimedean places anyway (`evertseConst`), so an infinite `w₀`
costs nothing more, and moving the minima there needs a scalar from Minkowski's theorem only, not
`S`-units with a controlled regulator, which a finite `v₀` would.

⚠ **`a` is an integer.** If `K` has a real place, `w₀` is real and `a = [K : ℚ]`; otherwise every
place is complex, `[K : ℚ]` is even and `a = [K : ℚ] / 2`. An integer `a` keeps the grid of the
minima at `w₀` on the same mesh as the constant (`MinimaGrid.lean`).

## References

J.-H. Evertse and H. P. Schlickewei, "A quantitative version of the absolute subspace theorem",
*J. reine angew. Math.* **548** (2002), 21–127, § 9 and Lemmas 17.2, 18.1.

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
7.5.29–7.5.31.

This is part of Layer 6.1 of the `DiophantineApproximation` roadmap, and item Q1.8c of the
`QuantitativeSubspace` roadmap.
-/

section

open Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace exteriorPower

open scoped Pointwise

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-! ### One scalar -/

variable (K) in
/-- **The constant of Minkowski's theorem for one scalar**, `2 ^ [K : ℚ] √|D_K|`. -/
noncomputable def unitConst : ℝ :=
  2 ^ finrank ℚ K * √|(discr K : ℝ)|

theorem one_le_unitConst : 1 ≤ unitConst K := by
  have hD : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (Real.one_le_sqrt.2 hD)

open scoped Classical in
/-- The constant of the coordinate form on `K¹`. -/
theorem approxConst_proj (Sfin : Finset (FinitePlace K)) :
    approxConst Sfin (fun _ _ ↦ (LinearMap.proj () : Dual K (Unit → K))) =
      2 ^ InfinitePlace.nrRealPlaces K * Real.pi ^ InfinitePlace.nrComplexPlaces K /
        ZLattice.covolume (mixedEmbedding.integerLattice K) := by
  have hid : LinearMap.pi (fun _ : Unit ↦ (LinearMap.proj () : Dual K (Unit → K))) =
      LinearMap.id := rfl
  simp [approxConst, hid]

/-- **Minkowski's first theorem for one scalar at the infinite places.** If the product of
positive bounds `B w` is at least `unitConst K`, some nonzero integer `β` has
`|β|_w ^ mult w ≤ B w` at every infinite place. This is the domain of Layer 4.1 for the coordinate
form on `K¹` and no finite places: its first minimum is at most `1`. -/
theorem exists_ne_zero_le_of_unitConst_le {B : InfinitePlace K → ℝ} (hB : ∀ w, 0 < B w)
    (h : unitConst K ≤ ∏ w, B w) :
    ∃ β : K, β ≠ 0 ∧ (∀ v : FinitePlace K, v β ≤ 1) ∧
      ∀ w : InfinitePlace K, w β ^ w.mult ≤ B w := by
  classical
  set L₀ : AbsoluteValue K ℝ → Unit → Dual K (Unit → K) := fun _ _ ↦ LinearMap.proj ()
    with hL₀
  set c : AbsoluteValue K ℝ → Unit → ℝ := fun a _ ↦
    Function.extend (fun w : InfinitePlace K ↦ w.1) (fun w ↦ Real.log (B w) / w.mult) 0 a
    with hc
  have hc' : ∀ (w : InfinitePlace K) i, c w.1 i = Real.log (B w) / w.mult := fun w i ↦
    Subtype.val_injective.extend_apply _ _ _
  set Q := Real.exp 1 with hQ
  have hQ0 : 0 < Q := Real.exp_pos 1
  have hLI : ∀ a, LinearIndependent K (L₀ a) := fun a ↦ linearIndependent_unique_iff.2 fun h0 ↦ by
    have := LinearMap.congr_fun h0 fun _ ↦ 1
    simp [hL₀] at this
  have hw : approxWeight ∅ c = ∑ w, Real.log (B w) := by
    rw [approxWeight, Finset.sum_empty, add_zero]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, hc' w ()]
    field_simp [w.mult_pos.ne']
  have hpow : ∀ (w : InfinitePlace K) (a : ℝ), 0 ≤ a → a ≤ Q ^ c w.1 () →
      a ^ w.mult ≤ B w := fun w a ha hle ↦ by
    have hm : (0 : ℝ) < w.mult := by exact_mod_cast w.mult_pos
    rw [hc' w (), hQ, Real.exp_one_rpow] at hle
    calc a ^ w.mult ≤ Real.exp (Real.log (B w) / w.mult) ^ w.mult := pow_le_pow_left₀ ha hle _
      _ = B w := by
          rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hm.ne', Real.exp_log (hB w)]
  have hprod := prod_successiveMinimum_approx_le (Sfin := ∅) (L := L₀) (fun w ↦ hLI w.1)
    (fun v hv ↦ absurd hv (Finset.notMem_empty v)) c hQ0
  simp only [Fintype.card_unit, Finset.range_one, Finset.prod_singleton, mul_one, pow_one,
    Finset.prod_empty] at hprod
  rw [approxConst_proj, hw] at hprod
  have hQB : Q ^ (-∑ w, Real.log (B w)) = (∏ w, B w)⁻¹ := by
    rw [hQ, Real.exp_one_rpow, Real.exp_neg, Real.exp_sum]
    simp only [Real.exp_log (hB _)]
  rw [hQB] at hprod
  have hBpos : 0 < ∏ w, B w := Finset.prod_pos fun w _ ↦ hB w
  have hcov : ZLattice.covolume (mixedEmbedding.integerLattice K) ≤ √|(discr K : ℝ)| := by
    rw [mixedEmbedding.covolume_integerLattice]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
  have hcov0 := ZLattice.covolume_pos (mixedEmbedding.integerLattice K)
  have hpi : (1 : ℝ) ≤
      2 ^ InfinitePlace.nrRealPlaces K * Real.pi ^ InfinitePlace.nrComplexPlaces K :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
      (one_le_pow₀ (by linarith [Real.pi_gt_three]))
  have hRHS : 2 ^ finrank ℚ K /
      (2 ^ InfinitePlace.nrRealPlaces K * Real.pi ^ InfinitePlace.nrComplexPlaces K /
        ZLattice.covolume (mixedEmbedding.integerLattice K)) * (∏ w, B w)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hBpos, div_div_eq_mul_div]
    refine (div_le_of_le_mul₀ (by positivity) (zero_le_one.trans one_le_unitConst) ?_).trans h
    rw [unitConst]
    calc 2 ^ finrank ℚ K * ZLattice.covolume (mixedEmbedding.integerLattice K)
        ≤ 2 ^ finrank ℚ K * √|(discr K : ℝ)| := mul_le_mul_of_nonneg_left hcov (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hpi
  have hμ0 := successiveMinimum_nonneg (approxModule ∅ L₀ c Q) (approxBody L₀ c Q) 0
  have hμ : successiveMinimum (approxModule ∅ L₀ c Q) (approxBody L₀ c Q) 0 ≤ 1 :=
    (pow_le_one_iff_of_nonneg hμ0 (finrank_pos (R := ℚ) (M := K)).ne').1 (hprod.trans hRHS)
  rw [successiveMinimum_approx_le_one_iff (fun w ↦ hLI w.1)
    (fun v hv ↦ absurd hv (Finset.notMem_empty v)) c hQ0 (by simp)] at hμ
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ approxDomain ∅ L₀ c Q, y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : approxSpan ∅ L₀ c Q = ⊥ := Submodule.span_eq_bot.2 hcon
    rw [h0, finrank_bot] at hμ
    exact lt_irrefl _ hμ
  exact ⟨y (), fun h0 ↦ hy0 (funext fun _ ↦ h0), fun v ↦ hy.2.2 v (Finset.notMem_empty v) (),
    fun w ↦ hpow w _ (apply_nonneg _ _) (hy.1 w ())⟩

/-- **An infinite place whose multiplicity divides the degree**: a real place if there is one,
and otherwise any place, every place being complex and the degree even. -/
theorem exists_mult_dvd_finrank : ∃ w₀ : InfinitePlace K, w₀.mult ∣ finrank ℚ K := by
  by_cases h : ∃ w : InfinitePlace K, w.IsReal
  · obtain ⟨w, hw⟩ := h
    exact ⟨w, by simp [InfinitePlace.mult, hw]⟩
  · push Not at h
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    have hm : ∀ w : InfinitePlace K, w.mult = 2 := fun w ↦ by
      simp [InfinitePlace.mult, h w]
    refine ⟨w, ?_⟩
    rw [hm, ← InfinitePlace.sum_mult_eq]
    exact Finset.dvd_sum fun w _ ↦ by rw [hm]

/-- **The scalar that moves a minimum to one place.** For an infinite place `w₀` with
`a mult w₀ = [K : ℚ]` and `μ > 0`, some nonzero integer `β` has `|β|_w μ ≤ 1` at every other
infinite place and `|β|_{w₀} ≤ unitConst K · μ ^ (a - 1)`: the product formula balances because
the other places carry `[K : ℚ] - mult w₀ = (a - 1) mult w₀` in total. -/
theorem exists_balance (w₀ : InfinitePlace K) {a : ℕ} (ha : a * w₀.mult = finrank ℚ K) {μ : ℝ}
    (hμ : 0 < μ) :
    ∃ β : K, β ≠ 0 ∧ (∀ v : FinitePlace K, v β ≤ 1) ∧
      (∀ w : InfinitePlace K, w ≠ w₀ → w β * μ ≤ 1) ∧ w₀ β ≤ unitConst K * μ ^ (a - 1) := by
  classical
  set U := unitConst K with hU
  have hU1 : 1 ≤ U := one_le_unitConst
  have hm₀ : 0 < w₀.mult := w₀.mult_pos
  set B : InfinitePlace K → ℝ := fun w ↦
    if w = w₀ then (U * μ ^ (a - 1)) ^ w₀.mult else μ⁻¹ ^ w.mult with hB
  have hBpos : ∀ w, 0 < B w := fun w ↦ by
    simp only [hB]
    split_ifs <;> positivity
  have hsum : ∑ w ∈ Finset.univ.erase w₀, w.mult = (a - 1) * w₀.mult := by
    have h1 := Finset.add_sum_erase Finset.univ (fun w : InfinitePlace K ↦ w.mult)
      (Finset.mem_univ w₀)
    rw [InfinitePlace.sum_mult_eq, ← ha] at h1
    rw [Nat.sub_mul, one_mul]
    omega
  have hprod : ∏ w, B w = U ^ w₀.mult := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w₀)]
    have h2 : ∏ w ∈ Finset.univ.erase w₀, B w = μ⁻¹ ^ ((a - 1) * w₀.mult) := by
      rw [← hsum, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun w hw ↦ by
        simp only [hB, Finset.ne_of_mem_erase hw, ↓reduceIte]
    rw [h2]
    simp only [hB, ↓reduceIte]
    rw [pow_mul, ← mul_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ hμ.ne', one_pow, mul_one]
  obtain ⟨β, hβ0, hβint, hβ⟩ := exists_ne_zero_le_of_unitConst_le hBpos
    (hprod ▸ le_self_pow₀ hU1 hm₀.ne')
  refine ⟨β, hβ0, hβint, fun w hw ↦ ?_, ?_⟩
  · have h := hβ w
    simp only [hB, hw, ↓reduceIte] at h
    have := (pow_le_pow_iff_left₀ (apply_nonneg _ _) (by positivity) w.mult_pos.ne').1 h
    calc w β * μ ≤ μ⁻¹ * μ := mul_le_mul_of_nonneg_right this hμ.le
      _ = 1 := inv_mul_cancel₀ hμ.ne'
  · have h := hβ w₀
    simp only [hB, ↓reduceIte] at h
    exact (pow_le_pow_iff_left₀ (apply_nonneg _ _) (by positivity) hm₀.ne').1 h

/-! ### Scaling vectors -/

omit [NumberField K] in
/-- Scaling vectors by nonzero scalars keeps them linearly independent. -/
theorem linearIndependent_smul_of_ne_zero {κ V : Type*} [AddCommGroup V] [Module K V]
    {x : κ → V} (hx : LinearIndependent K x) {β : κ → K} (hβ : ∀ j, β j ≠ 0) :
    LinearIndependent K fun j ↦ β j • x j := by
  have := hx.units_smul fun j ↦ Units.mk0 (β j) (hβ j)
  convert this using 1
  funext j
  simp [Units.smul_def]

omit [NumberField K] in
/-- Scaling vectors by nonzero scalars does not change the spans of their subfamilies. -/
theorem span_image_smul_of_ne_zero {κ V : Type*} [AddCommGroup V] [Module K V] (x : κ → V)
    {β : κ → K} (hβ : ∀ j, β j ≠ 0) (S : Set κ) :
    Submodule.span K ((fun j ↦ β j • x j) '' S) = Submodule.span K (x '' S) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨j, hj, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  · rintro _ ⟨j, hj, rfl⟩
    have h : x j = (β j)⁻¹ • (β j • x j) := by rw [smul_smul, inv_mul_cancel₀ (hβ j), one_smul]
    rw [SetLike.mem_coe, h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

/-! ### The wedge domain at one place -/

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

open scoped Classical in
/-- **The exponents of the wedge domain at one place**: the sums of the exponents of the domain
over a `p`-subset `T`, plus `logb Q C` at every infinite place, plus at `w₀` alone `a` times the
logarithm of the minima read through `π` and, if `T` comes from the top block `{k, …}`, of the
jump `μ (k - 1) / μ k`. -/
noncomputable def wedgeExponentAt (c : AbsoluteValue K ℝ → ι → ℝ) (w₀ : InfinitePlace K) (a : ℕ)
    (π : Fin (Fintype.card ι) ≃ ι) (μ : ℕ → ℝ) (C Q : ℝ) (k p : ℕ) (v : AbsoluteValue K ℝ)
    (T : Set.powersetCard ι p) : ℝ :=
  ∑ t ∈ (T : Finset ι), c v t + if IsNonarchimedean v then 0 else
    Real.logb Q C + if v = w₀.1 then Real.logb Q ((∏ t ∈ (T : Finset ι), μ (π.symm t)) *
      if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then μ (k - 1) / μ k else 1) * a else 0

section Exponent

variable {c : AbsoluteValue K ℝ → ι → ℝ} {w₀ : InfinitePlace K} {a : ℕ}
  {π : Fin (Fintype.card ι) ≃ ι} {μ : ℕ → ℝ} {C Q : ℝ} {k p : ℕ}

omit [NumberField K] in
open scoped Classical in
private theorem rpow_wedgeExponentAt_of_isNonarchimedean (hQ : 0 < Q) {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (T : Set.powersetCard ι p) :
    Q ^ wedgeExponentAt c w₀ a π μ C Q k p v T = ∏ t ∈ (T : Finset ι), Q ^ c v t := by
  simp only [wedgeExponentAt, hv, ↓reduceIte, add_zero]
  exact Real.rpow_sum_of_pos hQ _ _

omit [NumberField K] in
open scoped Classical in
private theorem rpow_wedgeExponentAt_of_not_isNonarchimedean (hQ : 0 < Q) (hQ1 : Q ≠ 1)
    (hC : 0 < C) {v : AbsoluteValue K ℝ} (hv : ¬ IsNonarchimedean v) (T : Set.powersetCard ι p)
    (hpos : v = w₀.1 → 0 < (∏ t ∈ (T : Finset ι), μ (π.symm t)) *
      if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then μ (k - 1) / μ k else 1) :
    Q ^ wedgeExponentAt c w₀ a π μ C Q k p v T = (∏ t ∈ (T : Finset ι), Q ^ c v t) *
      (C * if v = w₀.1 then ((∏ t ∈ (T : Finset ι), μ (π.symm t)) *
        if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then μ (k - 1) / μ k else 1) ^ a
      else 1) := by
  by_cases hw : v = w₀.1
  · have h := hpos hw
    subst hw
    simp only [wedgeExponentAt, hv, ↓reduceIte]
    rw [Real.rpow_add hQ, Real.rpow_sum_of_pos hQ, Real.rpow_add hQ, Real.rpow_logb hQ hQ1 hC,
      Real.rpow_mul_natCast hQ.le, Real.rpow_logb hQ hQ1 h]
  · simp only [wedgeExponentAt, hv, hw, ↓reduceIte, add_zero]
    rw [Real.rpow_add hQ, Real.rpow_sum_of_pos hQ, Real.rpow_logb hQ hQ1 hC, mul_one]

end Exponent

variable (K) in
/-- **The constant of the wedge domain at one place**, `pluckerConst K N · unitConst K ^ N`: the
constant of Layer 4.5 and the cost of moving the minima to `w₀`. -/
noncomputable def pluckerConstAt (N : ℕ) : ℝ :=
  pluckerConst K N * unitConst K ^ N

variable (K ι) in
open scoped Classical in
/-- **The wedges lie in the wedge domain at one place** (Bombieri–Gubler 7.5.30 with the minima
at `w₀`, Evertse–Schlickewei Lemma 9.2). For vectors `x j` realizing the minima `μ j` of the
domain, there are nonzero integers `β j`, `Sfin`-integers `ξ j l` and **one** bijection `π` such
that the wedges of `y j = β j • x j + ∑_{l < j} ξ j l • β l • x l` over the `p`-subsets meeting
the first `k` indices lie in the domain of `NumberField.wedgeExponentAt`, with the constant
`pluckerConstAt K #ι`. -/
theorem exists_plucker_mem_approxDomain_wedgeForms_at : ∃ C : ℝ, 0 < C ∧
    C = pluckerConstAt K (Fintype.card ι) ∧
    ∀ (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)),
    (∀ w : InfinitePlace K, LinearIndependent K (L w.1)) →
    (∀ v ∈ Sfin, LinearIndependent K (L v.1)) →
    ∀ (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ), 1 < Q →
    ∀ (w₀ : InfinitePlace K) (a : ℕ), a * w₀.mult = finrank ℚ K →
    ∀ (x : Fin (Fintype.card ι) → ι → K), LinearIndependent K x →
    ∀ μ : ℕ → ℝ, MonotoneOn μ (Set.Iio (Fintype.card ι)) →
    (∀ j < Fintype.card ι, 0 < μ j) →
    (∀ j, x j ∈ approxModule Sfin L c Q ∧
      (fun i ↦ mixedEmbedding K (x j i)) ∈ μ j • approxBody L c Q) →
    ∃ β : Fin (Fintype.card ι) → K, (∀ j, β j ≠ 0) ∧
      ∃ ξ : Fin (Fintype.card ι) → Fin (Fintype.card ι) → K,
      (∀ i j, ∀ v : FinitePlace K, v ∉ Sfin → v (ξ i j) ≤ 1) ∧
      ∃ π : Fin (Fintype.card ι) ≃ ι, ∀ k p : ℕ,
        ∀ J : Set.powersetCard (Fin (Fintype.card ι)) p, (∃ j ∈ J, (j : ℕ) < k) →
          plucker p ((fun j ↦ β j • x j + ∑ l ∈ Finset.Iio j, ξ j l • (β l • x l)) ∘
              Set.powersetCard.ofFinEmbEquiv.symm J) ∈
            approxDomain Sfin (fun v ↦ wedgeForms (L v) p)
              (wedgeExponentAt c w₀ a π μ C Q k p) Q := by
  obtain ⟨CE, hCE, hCEeq, hev⟩ := exists_evertse K ι
  set N := Fintype.card ι with hN
  set U := unitConst K with hU
  have hU1 : 1 ≤ U := one_le_unitConst
  refine ⟨N.factorial * max 1 CE ^ N * U ^ N, by positivity,
    by rw [hCEeq, pluckerConstAt, pluckerConst], ?_⟩
  intro Sfin L hLInf hLFin c Q hQ w₀ a ha x hx μ hμm hμp hxm
  classical
  have hQ0 : 0 < Q := by linarith
  have hna : ∀ v : FinitePlace K, IsNonarchimedean v.1 := fun v a b ↦ v.add_le a b
  have hw₀na : ¬ IsNonarchimedean w₀.1 := InfinitePlace.not_isNonarchimedean w₀
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0, zero_mul] at ha
      exact absurd ha.symm (finrank_pos (R := ℚ) (M := K)).ne'
    · exact h0
  -- the balanced vectors
  choose β hβ0 hβint hβw hβw₀ using fun j : Fin N ↦ exists_balance w₀ ha (hμp j j.2)
  set g : Fin N → ι → K := fun j ↦ β j • x j with hg
  have hgind : LinearIndependent K g := linearIndependent_smul_of_ne_zero hx hβ0
  -- Evertse's lemma with the minima at `w₀` alone
  set μ₀ : ℕ → ℝ := fun j ↦ U * μ j ^ a with hμ₀
  have hμ₀m : MonotoneOn μ₀ (Set.Iio N) := fun i hi j hj hij ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hμp i hi).le (hμm hi hj hij) a) (by positivity)
  have hμ₀p : ∀ j < N, 0 < μ₀ j := fun j hj ↦ by have := hμp j hj; positivity
  set μ' : AbsoluteValue K ℝ → Fin N → ℝ := fun v j ↦ if v = w₀.1 then μ₀ j else 1 with hμ'
  set ν : AbsoluteValue K ℝ → ι → ℝ := fun v i ↦ Q ^ c v i with hν
  have hmono : ∀ v, Monotone (μ' v) := fun v i j hij ↦ by
    by_cases hv : v = w₀.1
    · simp only [hμ', hv, ↓reduceIte]
      exact hμ₀m i.2 j.2 hij
    · simp [hμ', hv]
  have hLg : ∀ (l : Dual K (ι → K)) j, l (g j) = β j * l (x j) := fun l j ↦ by
    simp only [hg, map_smul, smul_eq_mul]
  have hinf : ∀ (w : InfinitePlace K) i j, w (L w.1 i (g j)) ≤ ν w.1 i * μ' w.1 j := by
    intro w i j
    have h := ((mem_smul_approxBody_iff (hμp j j.2)).1 (hxm j).2) w i
    rw [normAtPlace_sum_mixedEmbedding] at h
    rw [hLg, map_mul]
    by_cases hw : w = w₀
    · subst hw
      simp only [hμ', hν, hμ₀, ↓reduceIte]
      calc w (β j) * w (L w.1 i (x j)) ≤ (U * μ j ^ (a - 1)) * (μ j * Q ^ c w.1 i) :=
            mul_le_mul (hβw₀ j) h (apply_nonneg _ _) (by have := hμp j j.2; positivity)
        _ = Q ^ c w.1 i * (U * μ j ^ a) := by
            rw [← Nat.sub_add_cancel ha1, pow_succ, Nat.add_sub_cancel]; ring
    · have hw' : w.1 ≠ w₀.1 := fun h ↦ hw (Subtype.ext h)
      simp only [hμ', hν, hw', ↓reduceIte, mul_one]
      calc w (β j) * w (L w.1 i (x j)) ≤ w (β j) * (μ j * Q ^ c w.1 i) :=
            mul_le_mul_of_nonneg_left h (apply_nonneg _ _)
        _ = (w (β j) * μ j) * Q ^ c w.1 i := by ring
        _ ≤ 1 * Q ^ c w.1 i :=
            mul_le_mul_of_nonneg_right (hβw j w hw) (Real.rpow_pos_of_pos hQ0 _).le
        _ = Q ^ c w.1 i := one_mul _
  have hvw₀ : ∀ v : FinitePlace K, v.1 ≠ w₀.1 := fun v h ↦ hw₀na (h ▸ hna v)
  have hfin : ∀ v ∈ Sfin, ∀ i j, v (L v.1 i (g j)) ≤ ν v.1 i * μ' v.1 j := by
    intro v hv i j
    have h := (hxm j).1.1 v hv i
    rw [abs_of_pos hQ0] at h
    simp only [hμ', hν, hvw₀ v, ↓reduceIte, mul_one]
    rw [hLg, FinitePlace.coe_apply, map_mul, ← FinitePlace.coe_apply, ← FinitePlace.coe_apply]
    calc v (β j) * v (L v.1 i (x j)) ≤ 1 * Q ^ c v.1 i :=
          mul_le_mul (hβint j v) h (apply_nonneg _ _) zero_le_one
      _ = Q ^ c v.1 i := one_mul _
  obtain ⟨ξ, hξ, π, hπinf, hπfin⟩ := hev Sfin L hLInf hLFin g hgind μ' ν hmono
    (fun v i ↦ Real.rpow_pos_of_pos hQ0 _) hinf hfin
  refine ⟨β, hβ0, ξ, hξ, π w₀.1, fun k p J hJ ↦ ?_⟩
  set y := fun j ↦ g j + ∑ l ∈ Finset.Iio j, ξ j l • g l with hy
  change plucker p (y ∘ Set.powersetCard.ofFinEmbEquiv.symm J) ∈ _
  have hpN : p ≤ N := by
    have := Finset.card_le_univ (J : Finset (Fin N))
    rwa [Set.powersetCard.card_eq, Fintype.card_fin] at this
  obtain ⟨j₀, hj₀J, hj₀k⟩ := hJ
  obtain ⟨b₀, -⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J j₀).2 hj₀J
  have hν0 : ∀ v i, 0 ≤ ν v i := fun v i ↦ (Real.rpow_pos_of_pos hQ0 _).le
  have hC0 : 0 < N.factorial * max 1 CE ^ N * U ^ N := by positivity
  have hEC : (N.factorial : ℝ) * max 1 CE ^ N ≤ N.factorial * max 1 CE ^ N * U ^ N :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hU1)
  -- the products over `σ` of a subset in order, as products over the subset
  have hperm : ∀ (T : Set.powersetCard ι p) (σ : Equiv.Perm (Fin p)) (f : ι → ℝ),
      ∏ b, f (Set.powersetCard.ofFinEmbEquiv.symm T (σ b)) = ∏ t ∈ (T : Finset ι), f t :=
    fun T σ f ↦ (Equiv.prod_comp σ fun a ↦ f (Set.powersetCard.ofFinEmbEquiv.symm T a)).trans
      (Set.powersetCard.prod_comp_ofFinEmbEquiv_symm T f)
  refine ⟨fun w T ↦ ?_, fun v hv T ↦ ?_, fun v hv s ↦ ?_⟩
  · -- an infinite place: Evertse's bound, with the minima at `w₀` alone
    set P : Prop := ∀ t ∈ (T : Finset ι), k ≤ ((π w₀.1).symm t : ℕ) with hPdef
    have hμT : 0 < ∏ t ∈ (T : Finset ι), μ ((π w₀.1).symm t) :=
      Finset.prod_pos fun t _ ↦ hμp _ ((π w₀.1).symm t).2
    have hρ : 0 < if P then μ (k - 1) / μ k else 1 := by
      split_ifs with hP
      · obtain ⟨a', -⟩ : ∃ a' : Fin p, True := ⟨⟨0, by have := b₀.2; omega⟩, trivial⟩
        have hk := hP (Set.powersetCard.ofFinEmbEquiv.symm T a')
          ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T _).1 ⟨a', rfl⟩)
        have hkN := ((π w₀.1).symm (Set.powersetCard.ofFinEmbEquiv.symm T a')).2
        exact div_pos (hμp _ (by omega)) (hμp _ (by omega))
      · exact one_pos
    rw [rpow_wedgeExponentAt_of_not_isNonarchimedean hQ0 hQ.ne' hC0
      (InfinitePlace.not_isNonarchimedean w) T fun _ ↦ mul_pos hμT hρ]
    have hQT : 0 ≤ ∏ t ∈ (T : Finset ι), Q ^ c w.1 t :=
      Finset.prod_nonneg fun t _ ↦ (Real.rpow_pos_of_pos hQ0 _).le
    by_cases hw : w = w₀
    · subst hw
      have hy : ∀ i j, w.1 (L w.1 (π w.1 i) (y j)) ≤ CE * ν w.1 (π w.1 i) * min (μ₀ i) (μ₀ j) := by
        intro i j
        have h := hπinf w i j
        simp only [hμ', ↓reduceIte] at h
        exact h
      refine (apply_wedgeForms_plucker_le w.1 (L w.1) (π w.1) hμ₀m hμ₀p (hν0 w.1) hCE hy J
        ⟨j₀, hj₀J, hj₀k⟩ T).trans ?_
      simp only [↓reduceIte]
      -- the minima at `w₀` are `U μ ^ a`
      have hjump : (if P then μ₀ (k - 1) / μ₀ k else 1) =
          (if P then μ (k - 1) / μ k else 1) ^ a := by
        split_ifs
        · simp only [hμ₀]
          rw [div_pow, mul_div_mul_left _ _ (by positivity : U ≠ 0)]
        · rw [one_pow]
      have hprodT : ∏ t ∈ (T : Finset ι), μ₀ ((π w.1).symm t) =
          U ^ p * (∏ t ∈ (T : Finset ι), μ ((π w.1).symm t)) ^ a := by
        simp only [hμ₀]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Set.powersetCard.card_eq,
          Finset.prod_pow]
      rw [hjump, hprodT]
      have hUp : U ^ p ≤ U ^ N := pow_le_pow_right₀ hU1 hpN
      have hX : 0 ≤ ((∏ t ∈ (T : Finset ι), μ ((π w.1).symm t)) *
          if P then μ (k - 1) / μ k else 1) ^ a := by positivity
      calc (N.factorial : ℝ) * max 1 CE ^ N * ((∏ t ∈ (T : Finset ι), ν w.1 t) *
            ((if P then μ (k - 1) / μ k else 1) ^ a *
              (U ^ p * (∏ t ∈ (T : Finset ι), μ ((π w.1).symm t)) ^ a)))
          = (∏ t ∈ (T : Finset ι), Q ^ c w.1 t) * ((N.factorial * max 1 CE ^ N * U ^ p) *
              ((∏ t ∈ (T : Finset ι), μ ((π w.1).symm t)) *
                if P then μ (k - 1) / μ k else 1) ^ a) := by
            rw [mul_pow]; ring
        _ ≤ _ := by gcongr
    · have hw' : w.1 ≠ w₀.1 := fun h ↦ hw (Subtype.ext h)
      have hy : ∀ i j, w.1 (L w.1 (π w.1 i) (y j)) ≤
          CE * ν w.1 (π w.1 i) * min ((fun _ ↦ (1 : ℝ)) i) ((fun _ ↦ (1 : ℝ)) j) := by
        intro i j
        have h := hπinf w i j
        simp only [hμ', hw', ↓reduceIte] at h
        exact h
      refine (apply_wedgeForms_plucker_le w.1 (L w.1) (π w.1) (μ := fun _ ↦ 1)
        (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ ↦ one_pos) (hν0 w.1) hCE hy J
        ⟨j₀, hj₀J, hj₀k⟩ T).trans ?_
      simp only [hw', ↓reduceIte, div_one, ite_self, Finset.prod_const_one, mul_one]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hEC hQT
  · -- a place of `Sfin`: the ultrametric bound, exactly
    rw [wedgeForms_plucker, rpow_wedgeExponentAt_of_isNonarchimedean hQ0 (hna v) T]
    refine AbsoluteValue.apply_det_le_of_isNonarchimedean (hna v) _
      (Finset.prod_nonneg fun t _ ↦ (Real.rpow_pos_of_pos hQ0 _).le) fun σ ↦ ?_
    rw [← hperm T σ fun t ↦ Q ^ c v.1 t]
    refine Finset.prod_le_prod₀ (fun b _ ↦ v.1.nonneg _) fun b _ ↦ ?_
    have h := hπfin v hv ((π v.1).symm (Set.powersetCard.ofFinEmbEquiv.symm T (σ b)))
      (Set.powersetCard.ofFinEmbEquiv.symm J b)
    simp only [Equiv.apply_symm_apply, hμ', hν, hvw₀ v, ↓reduceIte, min_self, mul_one] at h
    exact h
  · -- outside `Sfin`: the wedge of integral vectors is integral
    have hgint : ∀ j i, v (g j i) ≤ 1 := fun j i ↦ by
      simp only [hg, Pi.smul_apply, smul_eq_mul]
      rw [FinitePlace.coe_apply, map_mul, ← FinitePlace.coe_apply, ← FinitePlace.coe_apply]
      calc v (β j) * v (x j i) ≤ 1 * 1 :=
            mul_le_mul (hβint j v) ((hxm j).1.2 v hv i) (apply_nonneg _ _) zero_le_one
        _ = 1 := one_mul 1
    have hyint : ∀ j i, v (y j i) ≤ 1 := fun j i ↦ by
      simp only [hy, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine (hna v _ _).trans (max_le (hgint j i) ?_)
      refine Finset.sum_induction _ (fun z ↦ v z ≤ 1)
        (fun a b ha hb ↦ (hna v a b).trans (max_le ha hb)) (by simp) fun l _ ↦ ?_
      rw [FinitePlace.coe_apply, map_mul, ← FinitePlace.coe_apply, ← FinitePlace.coe_apply]
      calc v (ξ j l) * v (g l i) ≤ 1 * 1 :=
            mul_le_mul (hξ j l v hv) (hgint l i) (apply_nonneg _ _) zero_le_one
        _ = 1 := one_mul 1
    exact apply_plucker_le_one (hna v) (fun b i ↦ hyint _ i) s

open scoped Classical in
/-- **The weight of the wedge domain at one place, exactly**: as in Layer 4.5
(`NumberField.rpow_approxWeight_wedgeExponent`), `Q` to it is `Q` to `e` times the weight of the
domain, times `(C ^ M (∏ μ) ^ e μ (k - 1) / μ k) ^ d`, `M` the number of `p`-subsets and
`e = (#ι - 1).choose (p - 1)`: the place `w₀` carries `a` times the minima and `mult w₀` in the
weight, and `a mult w₀ = d`. -/
theorem rpow_approxWeight_wedgeExponentAt (Sfin : Finset (FinitePlace K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (w₀ : InfinitePlace K) {a : ℕ}
    (ha : a * w₀.mult = finrank ℚ K) (π : Fin (Fintype.card ι) ≃ ι) {μ : ℕ → ℝ} {C Q : ℝ}
    {k p : ℕ} (hQ : 1 < Q) (hC : 0 < C) (hμ : ∀ j < Fintype.card ι, 0 < μ j)
    (h : k + p = Fintype.card ι) (hp : 0 < p) :
    Q ^ approxWeight Sfin (wedgeExponentAt c w₀ a π μ C Q k p) =
      Q ^ ((Fintype.card ι - 1).choose (p - 1) * approxWeight Sfin c) *
        (C ^ Fintype.card (Set.powersetCard ι p) *
          (∏ j ∈ Finset.range (Fintype.card ι), μ j) ^ (Fintype.card ι - 1).choose (p - 1) *
            (μ (k - 1) / μ k)) ^ finrank ℚ K := by
  have hQ0 : 0 < Q := by linarith
  set e := (Fintype.card ι - 1).choose (p - 1) with he
  set M := Fintype.card (Set.powersetCard ι p) with hM
  set r := μ (k - 1) / μ k with hr
  have hr0 : 0 < r := div_pos (hμ _ (by omega)) (hμ _ (by omega))
  set Y : ℝ := (∏ j ∈ Finset.range (Fintype.card ι), μ j) ^ e * r with hY
  have hprod : 0 < ∏ j ∈ Finset.range (Fintype.card ι), μ j :=
    Finset.prod_pos fun j hj ↦ hμ j (Finset.mem_range.1 hj)
  have hY0 : 0 < Y := by positivity
  set X : Set.powersetCard ι p → ℝ := fun T ↦ (∏ t ∈ (T : Finset ι), μ (π.symm t)) *
    if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then r else 1 with hX
  have hX0 : ∀ T, 0 < X T := fun T ↦ by
    have : 0 < ∏ t ∈ (T : Finset ι), μ (π.symm t) :=
      Finset.prod_pos fun t _ ↦ hμ _ (π.symm t).2
    simp only [hX]
    split_ifs <;> positivity
  have hprodX : ∏ T, X T = Y := by
    rw [Finset.prod_mul_distrib, Set.powersetCard.prod_prod_mem _ hp, prod_symm_eq_prod_range,
      prod_ite_topBlock _ h]
  have hfin : ∀ v : FinitePlace K, ∑ T : Set.powersetCard ι p,
      wedgeExponentAt c w₀ a π μ C Q k p v.1 T = e * ∑ i, c v.1 i := fun v ↦ by
    have hna : IsNonarchimedean v.1 := fun a b ↦ v.add_le a b
    simp only [wedgeExponentAt, hna, ↓reduceIte, add_zero]
    rw [Set.powersetCard.sum_sum_mem _ hp, nsmul_eq_mul]
  have hinf : ∀ w : InfinitePlace K, ∑ T : Set.powersetCard ι p,
      wedgeExponentAt c w₀ a π μ C Q k p w.1 T =
        e * ∑ i, c w.1 i + (M * Real.logb Q C + if w = w₀ then Real.logb Q Y * a else 0) := by
    intro w
    simp only [wedgeExponentAt, InfinitePlace.not_isNonarchimedean w, ↓reduceIte]
    rw [Finset.sum_add_distrib, Set.powersetCard.sum_sum_mem _ hp, nsmul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 2
    by_cases hw : w = w₀
    · have hw' : w.1 = w₀.1 := congrArg Subtype.val hw
      simp only [hw, ↓reduceIte]
      rw [← Finset.sum_mul, ← hprodX, Real.logb_prod _ _ fun T _ ↦ (hX0 T).ne']
    · have hw' : w.1 ≠ w₀.1 := fun h ↦ hw (Subtype.ext h)
      simp only [hw', hw, ↓reduceIte, Finset.sum_const_zero]
  have hw : approxWeight Sfin (wedgeExponentAt c w₀ a π μ C Q k p) =
      e * approxWeight Sfin c + Real.logb Q (C ^ M * Y) * finrank ℚ K := by
    have h1 : ∀ w : InfinitePlace K, (w.mult : ℝ) *
        (e * ∑ i, c w.1 i + (M * Real.logb Q C + if w = w₀ then Real.logb Q Y * a else 0)) =
        e * (w.mult * ∑ i, c w.1 i) + M * Real.logb Q C * w.mult +
          if w = w₀ then Real.logb Q Y * (a * w₀.mult) else 0 := fun w ↦ by
      split_ifs with hw
      · subst hw; ring
      · ring
    simp only [approxWeight, hinf, hfin, h1, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Nat.cast_mul, ha, ← InfinitePlace.sum_mult_eq, Nat.cast_sum,
      Real.logb_mul (by positivity) hY0.ne', Real.logb_pow]
    ring
  rw [hw, Real.rpow_add hQ0, Real.rpow_mul_natCast hQ0.le, Real.rpow_logb hQ0 hQ.ne'
    (by positivity), mul_assoc (C ^ M)]

end NumberField

end
end Upstream107

-- Upstream file DiophantineApproximation/ExponentGrid.lean
section Upstream108
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# Systems of exponents on a grid

Step IX of Bombieri–Gubler's proof of the Subspace Theorem replaces the exponents of a wedge
domain — which move with the level `Q` — by exponents drawn from a fixed finite set, at the cost
of enlarging the domain by an arbitrarily small amount. This file is the device, stated for an
arbitrary index type and an arbitrary system of exponents: given a reference system `cT`, a mesh
`γ` and integers `g w T` attached to the infinite places, the **grid system**
`gridExponent cT γ g` is `cT` corrected at each infinite place by `γ` times an integer, and
`roundExponent cT e γ` is the family of integers that rounds `e` up to that grid.

Two properties make it work: a grid system dominates the system it rounds, by at most one mesh;
and for a system confined to a box, the integers are bounded, so there are finitely many grid
systems in play. Beside them the file carries the two monotonicity statements about approximation
domains that Layer 6.1 uses: the domain grows with its exponents, and so does the weight.

## Main results

* `NumberField.approxDomain_subset_of_le`: the domain grows with its exponents.
* `NumberField.approxWeight_le_of_le`: the weight of a system that exceeds another by at most `ε`
  at the infinite places and not at all at the places of `Sfin`.
* `NumberField.gridExponent`, `NumberField.roundExponent`: the grid and the rounding.
* `NumberField.le_gridExponent_roundExponent`, `NumberField.gridExponent_roundExponent_le`:
  rounding up dominates, and costs at most one mesh.
* `NumberField.abs_roundExponent_le`, `NumberField.finite_setOf_abs_le`: the rounded integers of a
  system confined to a box are bounded, and there are finitely many bounded families.
* `NumberField.ncard_setOf_abs_le_le`: at most `(2 m + 1) ^ (#∞ · #σ)` of them.

## Implementation notes

⚠ **The correction is attached to the infinite places, not to absolute values.** A system of
exponents is a function of an arbitrary `AbsoluteValue K ℝ`, of which there are infinitely many,
and a domain reads it at the infinite places and at the places of `Sfin` only. If the correction
were defined by rounding at every absolute value the systems in play would not be finite in
number, so `gridExponent` is indexed by a function on `InfinitePlace K` and selects with
`∑ w, if w.1 = v then … else 0`, which is the integer at an infinite place and `0` elsewhere.

⚠ **Nothing is rounded at the finite places.** The exponents of the wedge domain differ from their
reference values only at the archimedean places — a nonarchimedean local bound is exact — so
`gridExponent` leaves the other places alone and `approxWeight_le_of_le` asks for equality there.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
7.5.32 (Step IX).

This is part of Layer 6.1 of the `DiophantineApproximation` roadmap.
-/

section

open Finset Module NumberField NumberField.mixedEmbedding

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

variable {ρ : Type*}

section Grid

variable [Fintype ρ] {Sfin : Finset (FinitePlace K)}
  {L : AbsoluteValue K ℝ → ρ → Dual K (ρ → K)} {f g : AbsoluteValue K ℝ → ρ → ℝ} {Q : ℝ}

omit [Fintype ρ] in
/-- **An approximation domain grows with its exponents**, at a level at least `1`. -/
theorem approxDomain_subset_of_le (hQ : 1 ≤ Q)
    (hinf : ∀ (w : InfinitePlace K) (i : ρ), f w.1 i ≤ g w.1 i)
    (hfin : ∀ v ∈ Sfin, ∀ i : ρ, f v.1 i ≤ g v.1 i) :
    approxDomain Sfin L f Q ⊆ approxDomain Sfin L g Q := by
  rintro x ⟨h1, h2, h3⟩
  exact ⟨fun w i ↦ (h1 w i).trans (Real.rpow_le_rpow_of_exponent_le hQ (hinf w i)),
    fun v hv i ↦ (h2 v hv i).trans (Real.rpow_le_rpow_of_exponent_le hQ (hfin v hv i)),
    h3⟩

/-- **The weight of a system of exponents that exceeds another by at most `ε` at the infinite
places and not at all at the places of `Sfin`.** -/
theorem approxWeight_le_of_le {ε : ℝ}
    (hinf : ∀ (w : InfinitePlace K) (i : ρ), f w.1 i ≤ g w.1 i + ε)
    (hfin : ∀ v ∈ Sfin, ∀ i : ρ, f v.1 i ≤ g v.1 i) :
    approxWeight Sfin f ≤ approxWeight Sfin g + ε * (finrank ℚ K * Fintype.card ρ) := by
  have hmult : ∑ w : InfinitePlace K, (w.mult : ℝ) = finrank ℚ K := by
    rw [← Nat.cast_sum, ← NumberField.totalWeight_eq_sum_mult K,
      NumberField.totalWeight_eq_finrank]
  have h1 : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, f w.1 i
      ≤ (w.mult : ℝ) * ∑ i, g w.1 i + (w.mult : ℝ) * (ε * Fintype.card ρ) := by
    intro w
    have hsum : ∑ i, f w.1 i ≤ ∑ i, g w.1 i + ε * Fintype.card ρ := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hinf w i)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      linarith [this]
    have hm : (0 : ℝ) ≤ (w.mult : ℝ) := Nat.cast_nonneg _
    nlinarith [hsum]
  have h2 : ∀ v ∈ Sfin, ∑ i, f v.1 i ≤ ∑ i, g v.1 i :=
    fun v hv ↦ Finset.sum_le_sum fun i _ ↦ hfin v hv i
  have hA : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, f w.1 i
      ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, g w.1 i)
        + ε * (finrank ℚ K * Fintype.card ρ) := by
    have := Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) ↦ h1 w)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hmult] at this
    calc ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, f w.1 i
        ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, g w.1 i)
          + finrank ℚ K * (ε * Fintype.card ρ) := this
      _ = _ := by ring
  have hB : ∑ v ∈ Sfin, ∑ i, f v.1 i ≤ ∑ v ∈ Sfin, ∑ i, g v.1 i :=
    Finset.sum_le_sum h2
  rw [approxWeight, approxWeight]
  linarith

end Grid

section GridExponent

variable {γ : ℝ} {cT e : AbsoluteValue K ℝ → ρ → ℝ}

open scoped Classical in
/-- **A system of exponents on a grid**: the sums of the original exponents over each `p`-subset,
corrected at each infinite place by an integer multiple of the mesh `γ`. Every wedge domain of
large level is contained in one of these, and there are finitely many with bounded integers. -/
noncomputable def gridExponent (cT : AbsoluteValue K ℝ → ρ → ℝ) (γ : ℝ)
    (g : InfinitePlace K → ρ → ℤ) : AbsoluteValue K ℝ → ρ → ℝ :=
  fun v T ↦ cT v T + γ * ∑ w : InfinitePlace K, if w.1 = v then (g w T : ℝ) else 0

open scoped Classical in
/-- The value of a grid system at an infinite place. -/
theorem gridExponent_infinitePlace (cT : AbsoluteValue K ℝ → ρ → ℝ)
    (g : InfinitePlace K → ρ → ℤ) (w₀ : InfinitePlace K) (T : ρ) :
    gridExponent cT γ g w₀.1 T = cT w₀.1 T + γ * (g w₀ T : ℝ) := by
  have hsum : (∑ w : InfinitePlace K, if w.1 = w₀.1 then (g w T : ℝ) else 0) = (g w₀ T : ℝ) := by
    rw [Finset.sum_eq_single w₀ (fun w _ hw ↦ ?_) (fun h ↦ absurd (Finset.mem_univ w₀) h)]
    · simp
    · simp only [ite_eq_right_iff]
      exact fun hc ↦ absurd (Subtype.ext hc) hw
  rw [gridExponent, hsum]

open scoped Classical in
/-- The value of a grid system at an absolute value that is no infinite place — at a finite place,
for one — where the correction is absent. -/
theorem gridExponent_of_forall_ne (cT : AbsoluteValue K ℝ → ρ → ℝ)
    (g : InfinitePlace K → ρ → ℤ) {v : AbsoluteValue K ℝ} (hv : ∀ w : InfinitePlace K, w.1 ≠ v)
    (T : ρ) : gridExponent cT γ g v T = cT v T := by
  have hsum : (∑ w : InfinitePlace K, if w.1 = v then (g w T : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    simp only [ite_eq_right_iff]
    exact fun hc ↦ absurd hc (hv w)
  rw [gridExponent, hsum, mul_zero, add_zero]

open scoped Classical in
/-- **Rounding a system of exponents up to the grid**: at each infinite place, the multiple of
the mesh `γ` just above the deviation from the sums of the original exponents. -/
noncomputable def roundExponent (cT e : AbsoluteValue K ℝ → ρ → ℝ) (γ : ℝ) :
    InfinitePlace K → ρ → ℤ :=
  fun w T ↦ ⌈(e w.1 T - cT w.1 T) / γ⌉

/-- **Rounding up dominates.** -/
theorem le_gridExponent_roundExponent (hγ : 0 < γ) (w : InfinitePlace K) (T : ρ) :
    e w.1 T ≤ gridExponent cT γ (roundExponent cT e γ) w.1 T := by
  rw [gridExponent_infinitePlace, roundExponent]
  have h := Int.le_ceil ((e w.1 T - cT w.1 T) / γ)
  have := (div_le_iff₀ hγ).1 h
  linarith

/-- **Rounding up costs at most one mesh.** -/
theorem gridExponent_roundExponent_le (hγ : 0 < γ) (w : InfinitePlace K) (T : ρ) :
    gridExponent cT γ (roundExponent cT e γ) w.1 T ≤ e w.1 T + γ := by
  rw [gridExponent_infinitePlace, roundExponent]
  have h := Int.ceil_lt_add_one ((e w.1 T - cT w.1 T) / γ)
  have h2 : γ * ((⌈(e w.1 T - cT w.1 T) / γ⌉ : ℤ) : ℝ)
      ≤ γ * ((e w.1 T - cT w.1 T) / γ + 1) :=
    mul_le_mul_of_nonneg_left h.le hγ.le
  rw [mul_add, mul_div_cancel₀ _ hγ.ne', mul_one] at h2
  linarith

omit [NumberField K] in
/-- **The rounded exponents of a system confined to a box are bounded integers.** -/
theorem abs_roundExponent_le {G : ℝ} (hγ : 0 < γ)
    (h : ∀ (w : InfinitePlace K) (T : ρ), |e w.1 T - cT w.1 T| ≤ G)
    (w : InfinitePlace K) (T : ρ) : |roundExponent cT e γ w T| ≤ ⌈G / γ⌉ := by
  rw [roundExponent, abs_le]
  have habs := abs_le.1 (h w T)
  constructor
  · have h1 : (-G) / γ ≤ (e w.1 T - cT w.1 T) / γ := by
      gcongr
      exact habs.1
    have h2 : ⌈(-G) / γ⌉ ≤ ⌈(e w.1 T - cT w.1 T) / γ⌉ := Int.ceil_mono h1
    have h3 : -⌈G / γ⌉ ≤ ⌈(-G) / γ⌉ := by
      rw [neg_div, Int.ceil_neg, neg_le_neg_iff]
      exact Int.floor_le_ceil _
    omega
  · refine Int.ceil_mono ?_
    gcongr
    exact habs.2

/-- **There are finitely many grids with bounded integers.** -/
theorem finite_setOf_abs_le (σ : Type*) [Finite σ] (m : ℤ) :
    {g : InfinitePlace K → σ → ℤ | ∀ w T, |g w T| ≤ m}.Finite := by
  refine Set.Finite.subset (Set.Finite.pi fun w ↦ Set.Finite.pi fun T ↦ Set.finite_Icc (-m) m) ?_
  intro g hg
  simp only [Set.mem_pi, Set.mem_univ, forall_const]
  exact fun w ↦ fun T ↦ Set.mem_Icc.2 (abs_le.1 (hg w T))

/-- **The number of bounded families of integers**: at most `(2 m + 1) ^ (#∞ · #σ)` families
`g : InfinitePlace K → σ → ℤ` have every entry of absolute value at most `m`. This bounds the
number of grid systems, the classes of the parametric Subspace Theorem. -/
theorem ncard_setOf_abs_le_le (σ : Type*) [Fintype σ] (m : ℤ) :
    {g : InfinitePlace K → σ → ℤ | ∀ w T, |g w T| ≤ m}.ncard
      ≤ (2 * m + 1).toNat ^ (Fintype.card (InfinitePlace K) * Fintype.card σ) := by
  classical
  have hsub : {g : InfinitePlace K → σ → ℤ | ∀ w T, |g w T| ≤ m}
      ⊆ ↑(Fintype.piFinset fun _ : InfinitePlace K ↦
          Fintype.piFinset fun _ : σ ↦ Finset.Icc (-m) m) := by
    intro g hg
    simp only [Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ,
      Finset.coe_Icc, Set.mem_Icc, forall_const]
    exact fun w T ↦ abs_le.1 (hg w T)
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans (le_of_eq ?_)
  rw [Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc, ← pow_mul,
    mul_comm (Fintype.card (InfinitePlace K))]
  congr 2
  ring

end GridExponent

end NumberField

end
end Upstream108

-- Upstream file DiophantineApproximation/MinimaGrid.lean
section Upstream109
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# Grids of the minima at one place

The exponents `NumberField.wedgeExponentAt` of the wedge domain at one place `w₀`
(`WedgeDomainAt.lean`) move with the level `Q`, and Layer 6.1 rounds them to a grid so that only
finitely many systems of exponents occur. They are the sums of the exponents of the domain plus
`logb Q C` at every infinite place, plus at `w₀` alone `a` times

```text
∑_{t ∈ T} logb Q μ (π⁻¹ t) + [T in the top block] · logb Q (μ (k - 1) / μ k),
```

a function of the `#ι` numbers `logb Q μ i`, of `logb Q C`, of the jump, and of **one** bijection
`π`. Rounding the `#ι` numbers `logb Q μ i` (Evertse 1996, Lemma 18; Evertse–Schlickewei 2002,
Lemma 18.1) gives the **grid of the minima** `NumberField.minimaGrid`, and there are at most
`(#ι)! (2 m + 1) ^ #ι` of them: singly exponential in `#ι`, and independent of the number of
infinite places. The constant and the jump take no integers of their own: for
`0 ≤ logb Q C ≤ γ` the constant rounds to `1`, and the top block, of `p = #ι - k` indices,
contains `k`, so its sum plus the jump is the sum with `k - 1` in place of `k`, rounded by
`b (k - 1) - b k` (`NumberField.minimaJump`). An entry at `w₀` collects `a p + 1` roundings, but
`w₀` carries `mult w₀ = [K : ℚ] / a` in the weight, so the total cost in the weight is
`[K : ℚ] (p + 1)` meshes per subset, as if every infinite place had collected `p + 1`.

## Main definitions

* `NumberField.minimaGrid`: the integers of a grid system, from a bijection `π`, a constant `z`, a
  jump `j` and integers `b` for the minima.
* `NumberField.minimaJump`: the jump `b (k - 1) - b k` of the grids that occur.
* `NumberField.minimaGridSet`: the grids of the minima with bounded integers.

## Main results

* `NumberField.le_gridExponent_minimaGrid`, `NumberField.gridExponent_minimaGrid_le`: rounding the
  minima up dominates the wedge exponents, and costs at most one mesh, plus `a p` at `w₀`.
* `NumberField.approxWeight_gridExponent_minimaGrid_le`: the cost in the weight is
  `γ [K : ℚ] binom(#ι, p) (p + 1)`.
* `NumberField.sum_mult_abs_minimaGrid_le`: the entries of a grid, weighted by the multiplicities,
  are bounded by those of the integers at one place.
* `NumberField.ncard_minimaGridSet_le`: there are at most `(#ι)! (2 m + 1) ^ #ι` grids of the
  minima.

## References

J.-H. Evertse, "An improvement of the quantitative subspace theorem", *Compositio Mathematica*
**101** (1996), 225–311, Lemma 18 and (6.53).

J.-H. Evertse and H. P. Schlickewei, "A quantitative version of the absolute subspace theorem",
*J. reine angew. Math.* **548** (2002), 21–127, Lemmas 17.2 and 18.1.

This is part of Layer 6.1 of the `DiophantineApproximation` roadmap, and items Q1.7, Q1.8c and Q1.9b
of the `QuantitativeSubspace` roadmap.
-/

section

open Finset Module NumberField

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]

open scoped Classical in
/-- **The grid of the minima at `w₀`**: at every infinite place the integer `z`, and at `w₀` in
addition `a` times `∑_{t ∈ T} b (π⁻¹ t)`, plus `j` if `T` lies in the top block `{k, …}` of `π`.
It rounds the corrections of `NumberField.wedgeExponentAt` when `z`, `b` and `j` round `logb Q C`,
the `logb Q μ i` and `logb Q (μ (k - 1) / μ k)`. -/
noncomputable def minimaGrid (w₀ : InfinitePlace K) (a k p : ℕ) (π : Fin (Fintype.card ι) ≃ ι)
    (z j : ℤ) (b : Fin (Fintype.card ι) → ℤ) : InfinitePlace K → Set.powersetCard ι p → ℤ :=
  fun w T ↦ z + if w = w₀ then a * (∑ t ∈ (T : Finset ι), b (π.symm t) +
    if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then j else 0) else 0

/-- **The jump of a grid of the minima**, `b (k - 1) - b k` (`0` if `k` is out of range): the
top block `{k, …}` of size `p = #ι - k` contains `k`, so rounding `logb Q μ (k - 1)` and the
`logb Q μ i` of the top block other than `k` rounds the top block's sum plus the jump, and the
jump needs no integer of its own. -/
def minimaJump {n : ℕ} (k : ℕ) (b : Fin n → ℤ) : ℤ :=
  if h : 0 < k ∧ k < n then b ⟨k - 1, by omega⟩ - b ⟨k, h.2⟩ else 0

variable (K ι) in
/-- **The grids of the minima at `w₀` with integers in `[-m, m]`**, for one `k` and one `p`: the
constant is `1` and the jump is `NumberField.minimaJump`, so a grid is a bijection and `#ι`
integers. -/
def minimaGridSet (w₀ : InfinitePlace K) (a k p : ℕ) (m : ℤ) :
    Set (InfinitePlace K → Set.powersetCard ι p → ℤ) :=
  {g | ∃ (π : Fin (Fintype.card ι) ≃ ι) (b : Fin (Fintype.card ι) → ℤ),
      (∀ i, |b i| ≤ m) ∧ g = minimaGrid w₀ a k p π 1 (minimaJump k b) b}

omit [NumberField K] [LinearOrder ι] in
/-- **The top block contains `k`**: a `p`-subset `T` with `π⁻¹ t ≥ k` for all `t ∈ T`, where
`k + p = #ι`, contains `π k`. -/
theorem mem_of_forall_le {k p : ℕ} (hkN : k < Fintype.card ι) (hkp : k + p = Fintype.card ι)
    (π : Fin (Fintype.card ι) ≃ ι) {T : Finset ι} (hT : T.card = p)
    (htop : ∀ t ∈ T, k ≤ (π.symm t : ℕ)) : π ⟨k, hkN⟩ ∈ T := by
  classical
  by_contra h
  have hsub : T.image (fun t ↦ (π.symm t : ℕ)) ⊆ Finset.Ico (k + 1) (Fintype.card ι) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_Ico.2 ⟨?_, (π.symm t).2⟩
    rcases (htop t ht).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      refine h ?_
      have : π.symm t = ⟨k, hkN⟩ := Fin.ext heq.symm
      rw [← this, Equiv.apply_symm_apply]
      exact ht
  have hinj : Set.InjOn (fun t ↦ (π.symm t : ℕ)) T := fun x _ y _ hxy ↦
    π.symm.injective (Fin.ext hxy)
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Nat.card_Ico] at this
  omega

omit [NumberField K] in
open scoped Classical in
/-- On the top block, the rounded sum plus the jump is the sum over the top block with `k`
replaced by `k - 1`. -/
theorem sum_add_minimaJump_eq {k p : ℕ} (hk : 0 < k) (hkN : k < Fintype.card ι)
    (hkp : k + p = Fintype.card ι) (π : Fin (Fintype.card ι) ≃ ι) {T : Finset ι} (hT : T.card = p)
    (htop : ∀ t ∈ T, k ≤ (π.symm t : ℕ)) {M : Type*} [AddCommGroup M]
    (b : Fin (Fintype.card ι) → M) :
    ∑ t ∈ T, b (π.symm t) + (b ⟨k - 1, by omega⟩ - b ⟨k, hkN⟩)
      = ∑ t ∈ T.erase (π ⟨k, hkN⟩), b (π.symm t) + b ⟨k - 1, by omega⟩ := by
  rw [← Finset.add_sum_erase T _ (mem_of_forall_le hkN hkp π hT htop), Equiv.symm_apply_apply]
  abel

/-- `γ ⌈x / γ⌉` lies in `[x, x + γ)`. -/
private theorem le_mul_ceil_div {γ : ℝ} (hγ : 0 < γ) (x : ℝ) : x ≤ γ * ⌈x / γ⌉ := by
  have h := Int.le_ceil (x / γ)
  rw [div_le_iff₀ hγ] at h
  linarith

private theorem mul_ceil_div_le {γ : ℝ} (hγ : 0 < γ) (x : ℝ) : γ * ⌈x / γ⌉ ≤ x + γ := by
  have h := (Int.ceil_lt_add_one (x / γ)).le
  have h2 := mul_le_mul_of_nonneg_left h hγ.le
  rw [mul_add, mul_div_cancel₀ _ hγ.ne', mul_one] at h2
  exact h2

/-- **A number in `[-G, G]` rounds to an integer in `[-⌈G / γ⌉, ⌈G / γ⌉]`.** -/
theorem abs_ceil_div_le {γ G x : ℝ} (hγ : 0 < γ) (hx : |x| ≤ G) : |⌈x / γ⌉| ≤ ⌈G / γ⌉ := by
  rw [abs_le]
  have habs := abs_le.1 hx
  constructor
  · have h1 : (-G) / γ ≤ x / γ := by gcongr; exact habs.1
    have h2 : ⌈(-G) / γ⌉ ≤ ⌈x / γ⌉ := Int.ceil_mono h1
    have h3 : -⌈G / γ⌉ ≤ ⌈(-G) / γ⌉ := by
      rw [neg_div, Int.ceil_neg, neg_le_neg_iff]
      exact Int.floor_le_ceil _
    omega
  · exact Int.ceil_mono (by gcongr; exact habs.2)

section Round

variable {c : AbsoluteValue K ℝ → ι → ℝ} {w₀ : InfinitePlace K} {a : ℕ}
  {π : Fin (Fintype.card ι) ≃ ι} {μ : ℕ → ℝ} {C Q γ : ℝ} {k p : ℕ}

omit [NumberField K] in
open scoped Classical in
/-- The correction of the wedge exponent at an infinite place, as a sum of logarithms. -/
private theorem wedgeExponentAt_eq (hμ : ∀ j < Fintype.card ι, 0 < μ j)
    (hk : 0 < k) (hkN : k < Fintype.card ι) (w : InfinitePlace K) (T : Set.powersetCard ι p) :
    wedgeExponentAt c w₀ a π μ C Q k p w.1 T = ∑ t ∈ (T : Finset ι), c w.1 t + (Real.logb Q C
      + if w = w₀ then (∑ t ∈ (T : Finset ι), Real.logb Q (μ (π.symm t))
        + if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ)
          then Real.logb Q (μ (k - 1) / μ k) else 0) * a else 0) := by
  have hprod : ∀ t ∈ (T : Finset ι), μ (π.symm t) ≠ 0 := fun t _ ↦ (hμ _ (π.symm t).2).ne'
  have hprod0 : (∏ t ∈ (T : Finset ι), μ (π.symm t)) ≠ 0 := Finset.prod_ne_zero_iff.2 hprod
  have hratio : μ (k - 1) / μ k ≠ 0 := div_ne_zero (hμ _ (by omega)).ne' (hμ _ hkN).ne'
  have hww : w.1 = w₀.1 ↔ w = w₀ := Subtype.ext_iff.symm
  simp only [wedgeExponentAt, InfinitePlace.not_isNonarchimedean w, ↓reduceIte, hww]
  by_cases hw : w = w₀
  · simp only [hw, ↓reduceIte]
    congr 3
    split_ifs with hT
    · rw [Real.logb_mul hprod0 hratio, Real.logb_prod _ _ hprod]
    · rw [mul_one, Real.logb_prod _ _ hprod, add_zero]
  · simp only [hw, ↓reduceIte]

open scoped Classical in
/-- The rounding of the corrections, as a sum of roundings. -/
private theorem gridExponent_minimaGrid_eq (w : InfinitePlace K) (T : Set.powersetCard ι p)
    (z j : ℤ) (b : Fin (Fintype.card ι) → ℤ) :
    gridExponent (fun v (T : Set.powersetCard ι p) ↦ ∑ t ∈ (T : Finset ι), c v t) γ
        (minimaGrid w₀ a k p π z j b) w.1 T
      = ∑ t ∈ (T : Finset ι), c w.1 t + (γ * z + if w = w₀ then
        (∑ t ∈ (T : Finset ι), γ * b (π.symm t)
          + if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then γ * j else 0) * a else 0) := by
  rw [gridExponent_infinitePlace, minimaGrid]
  by_cases hw : w = w₀
  · simp only [hw, ↓reduceIte]
    split_ifs <;> push_cast <;> rw [← Finset.mul_sum] <;> ring
  · simp only [hw, ↓reduceIte]
    push_cast
    ring

omit [NumberField K] in
open scoped Classical in
/-- **The rounded minima on a subset**: with `b i = ⌈logb Q μ i / γ⌉` and the jump
`NumberField.minimaJump`, the sum over `T` of the `γ b` plus `γ j` on the top block lies between
the sum of the `logb Q μ` plus the jump and that plus `p γ`. -/
private theorem minima_bracket (Q : ℝ) (hγ : 0 < γ) (hμ : ∀ j < Fintype.card ι, 0 < μ j)
    (hk : 0 < k) (hkN : k < Fintype.card ι) (hkp : k + p = Fintype.card ι)
    (T : Set.powersetCard ι p) :
    (∑ t ∈ (T : Finset ι), Real.logb Q (μ (π.symm t)) +
        if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then Real.logb Q (μ (k - 1) / μ k) else 0)
      ≤ ∑ t ∈ (T : Finset ι), γ * ⌈Real.logb Q (μ (π.symm t)) / γ⌉ +
        (if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ)
          then γ * (minimaJump k fun i : Fin (Fintype.card ι) ↦ ⌈Real.logb Q (μ i) / γ⌉) else 0) ∧
    (∑ t ∈ (T : Finset ι), γ * ⌈Real.logb Q (μ (π.symm t)) / γ⌉ +
        if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ)
          then γ * (minimaJump k fun i : Fin (Fintype.card ι) ↦ ⌈Real.logb Q (μ i) / γ⌉) else 0)
      ≤ (∑ t ∈ (T : Finset ι), Real.logb Q (μ (π.symm t)) +
        if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then Real.logb Q (μ (k - 1) / μ k) else 0)
        + p * γ := by
  set x : Fin (Fintype.card ι) → ℝ := fun i ↦ Real.logb Q (μ i) with hx
  set b : Fin (Fintype.card ι) → ℤ := fun i ↦ ⌈Real.logb Q (μ i) / γ⌉ with hb
  have hT := Set.powersetCard.card_eq T
  have hlo : ∀ i, x i ≤ γ * b i := fun i ↦ le_mul_ceil_div hγ _
  have hhi : ∀ i, γ * b i ≤ x i + γ := fun i ↦ mul_ceil_div_le hγ _
  change (∑ t ∈ (T : Finset ι), x (π.symm t) + _) ≤ ∑ t ∈ (T : Finset ι), γ * (b (π.symm t) : ℝ)
      + _ ∧ (∑ t ∈ (T : Finset ι), γ * (b (π.symm t) : ℝ) + _) ≤ _
  by_cases htop : ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ)
  · have hmem := mem_of_forall_le hkN hkp π hT htop
    have hX : (∑ t ∈ (T : Finset ι), x (π.symm t) + Real.logb Q (μ (k - 1) / μ k))
        = ∑ t ∈ (T : Finset ι).erase (π ⟨k, hkN⟩), x (π.symm t) + x ⟨k - 1, by omega⟩ := by
      rw [Real.logb_div (hμ _ (by omega)).ne' (hμ _ hkN).ne', ← sum_add_minimaJump_eq hk hkN hkp π
        hT htop x]
    have hY : (∑ t ∈ (T : Finset ι), γ * (b (π.symm t) : ℝ) + γ * (minimaJump k b : ℝ))
        = ∑ t ∈ (T : Finset ι).erase (π ⟨k, hkN⟩), γ * (b (π.symm t) : ℝ)
          + γ * b ⟨k - 1, by omega⟩ := by
      rw [minimaJump, dite_eq_left ⟨hk, hkN⟩, ← sum_add_minimaJump_eq hk hkN hkp π hT htop
        (fun i ↦ γ * (b i : ℝ))]
      push_cast
      ring
    rw [ite_eq_left htop, ite_eq_left htop, hX, hY]
    have hcard := Finset.card_erase_add_one hmem
    rw [hT] at hcard
    have hs1 := Finset.sum_le_sum fun t (_ : t ∈ (T : Finset ι).erase (π ⟨k, hkN⟩)) ↦
      hlo (π.symm t)
    have hs2 := Finset.sum_le_sum fun t (_ : t ∈ (T : Finset ι).erase (π ⟨k, hkN⟩)) ↦
      hhi (π.symm t)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs2
    have hc : (((T : Finset ι).erase (π ⟨k, hkN⟩)).card : ℝ) + 1 = p := by exact_mod_cast hcard
    have h1 := hlo ⟨k - 1, by omega⟩
    have h2 := hhi ⟨k - 1, by omega⟩
    constructor
    · linarith
    · nlinarith
  · simp only [htop, ↓reduceIte, add_zero]
    have hs1 := Finset.sum_le_sum fun t (_ : t ∈ (T : Finset ι)) ↦ hlo (π.symm t)
    have hs2 := Finset.sum_le_sum fun t (_ : t ∈ (T : Finset ι)) ↦ hhi (π.symm t)
    rw [Finset.sum_add_distrib, Finset.sum_const, hT, nsmul_eq_mul] at hs2
    exact ⟨hs1, by linarith⟩

open scoped Classical in
/-- **Rounding the minima up dominates the wedge exponents**: with the constant `1`, which
dominates `logb Q C ≤ γ`, the `b i = ⌈logb Q μ i / γ⌉` and the jump `NumberField.minimaJump`, the
grid exponent is at least the wedge exponent at every infinite place. -/
theorem le_gridExponent_minimaGrid (hγ : 0 < γ)
    (hμ : ∀ j < Fintype.card ι, 0 < μ j) (hk : 0 < k) (hkN : k < Fintype.card ι)
    (hkp : k + p = Fintype.card ι) (hC : Real.logb Q C ≤ γ)
    (w : InfinitePlace K) (T : Set.powersetCard ι p) :
    wedgeExponentAt c w₀ a π μ C Q k p w.1 T
      ≤ gridExponent (fun v (T : Set.powersetCard ι p) ↦ ∑ t ∈ (T : Finset ι), c v t) γ
        (minimaGrid w₀ a k p π 1
          (minimaJump k fun i : Fin (Fintype.card ι) ↦ ⌈Real.logb Q (μ i) / γ⌉)
          fun i ↦ ⌈Real.logb Q (μ i) / γ⌉) w.1 T := by
  rw [wedgeExponentAt_eq hμ hk hkN, gridExponent_minimaGrid_eq]
  have hz : Real.logb Q C ≤ γ * ((1 : ℤ) : ℝ) := by rw [Int.cast_one, mul_one]; exact hC
  by_cases hw : w = w₀
  · simp only [hw, ↓reduceIte]
    refine add_le_add le_rfl (add_le_add hz ?_)
    exact mul_le_mul_of_nonneg_right (minima_bracket Q hγ hμ hk hkN hkp T).1 (Nat.cast_nonneg a)
  · simp only [hw, ↓reduceIte, add_zero]
    exact add_le_add le_rfl hz

open scoped Classical in
/-- **Rounding the minima up costs at most one mesh**, and `a p` more at `w₀`, if
`0 ≤ logb Q C`. -/
theorem gridExponent_minimaGrid_le (hγ : 0 < γ)
    (hμ : ∀ j < Fintype.card ι, 0 < μ j) (hk : 0 < k) (hkN : k < Fintype.card ι)
    (hkp : k + p = Fintype.card ι) (hC : 0 ≤ Real.logb Q C)
    (w : InfinitePlace K) (T : Set.powersetCard ι p) :
    gridExponent (fun v (T : Set.powersetCard ι p) ↦ ∑ t ∈ (T : Finset ι), c v t) γ
        (minimaGrid w₀ a k p π 1
          (minimaJump k fun i : Fin (Fintype.card ι) ↦ ⌈Real.logb Q (μ i) / γ⌉)
          fun i ↦ ⌈Real.logb Q (μ i) / γ⌉) w.1 T
      ≤ wedgeExponentAt c w₀ a π μ C Q k p w.1 T +
        (γ + if w = w₀ then γ * ((p : ℝ) * a) else 0) := by
  rw [wedgeExponentAt_eq hμ hk hkN, gridExponent_minimaGrid_eq]
  have hz : γ * ((1 : ℤ) : ℝ) ≤ Real.logb Q C + γ := by rw [Int.cast_one, mul_one]; linarith
  by_cases hw : w = w₀
  · simp only [hw, ↓reduceIte]
    have h := mul_le_mul_of_nonneg_right (minima_bracket (π := π) Q hγ hμ hk hkN hkp T).2
      (Nat.cast_nonneg a)
    nlinarith
  · simp only [hw, ↓reduceIte, add_zero]
    linarith

end Round

/-- **The cost of a rounding in the weight**, place by place: if `f` exceeds `g` by at most `ε w`
at each infinite place and not at all at the places of `Sfin`, the weight of `f` exceeds that of
`g` by at most `#ρ ∑_w mult w · ε w`. -/
theorem approxWeight_le_add_of_le {ρ : Type*} [Fintype ρ] {Sfin : Finset (FinitePlace K)}
    {f g : AbsoluteValue K ℝ → ρ → ℝ} {ε : InfinitePlace K → ℝ}
    (hinf : ∀ (w : InfinitePlace K) (i : ρ), f w.1 i ≤ g w.1 i + ε w)
    (hfin : ∀ v ∈ Sfin, ∀ i : ρ, f v.1 i ≤ g v.1 i) :
    approxWeight Sfin f ≤
      approxWeight Sfin g + Fintype.card ρ * ∑ w : InfinitePlace K, (w.mult : ℝ) * ε w := by
  have h1 : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, f w.1 i
      ≤ (w.mult : ℝ) * ∑ i, g w.1 i + Fintype.card ρ * ((w.mult : ℝ) * ε w) := by
    intro w
    have hsum : ∑ i, f w.1 i ≤ ∑ i, g w.1 i + Fintype.card ρ * ε w := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hinf w i)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      exact this
    have hm : (0 : ℝ) ≤ (w.mult : ℝ) := Nat.cast_nonneg _
    nlinarith [hsum]
  have hA := Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) ↦ h1 w)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hA
  have hB : ∑ v ∈ Sfin, ∑ i, f v.1 i ≤ ∑ v ∈ Sfin, ∑ i, g v.1 i :=
    Finset.sum_le_sum fun v hv ↦ Finset.sum_le_sum fun i _ ↦ hfin v hv i
  rw [approxWeight, approxWeight]
  linarith

open scoped Classical in
/-- **The cost of rounding the minima in the weight**: `γ [K : ℚ] binom(#ι, p) (p + 1)`, the
place `w₀` carrying `mult w₀ a p = [K : ℚ] p` of it. -/
theorem approxWeight_gridExponent_minimaGrid_le {Sfin : Finset (FinitePlace K)}
    {c : AbsoluteValue K ℝ → ι → ℝ} {w₀ : InfinitePlace K} {a : ℕ}
    (ha : a * w₀.mult = finrank ℚ K) {π : Fin (Fintype.card ι) ≃ ι} {μ : ℕ → ℝ} {C Q γ : ℝ}
    {k p : ℕ} (hγ : 0 < γ) (hμ : ∀ j < Fintype.card ι, 0 < μ j) (hk : 0 < k)
    (hkN : k < Fintype.card ι) (hkp : k + p = Fintype.card ι) (hC : 0 ≤ Real.logb Q C) :
    approxWeight Sfin (gridExponent (fun v (T : Set.powersetCard ι p) ↦ ∑ t ∈ (T : Finset ι),
        c v t) γ (minimaGrid w₀ a k p π 1
          (minimaJump k fun i : Fin (Fintype.card ι) ↦ ⌈Real.logb Q (μ i) / γ⌉)
          fun i ↦ ⌈Real.logb Q (μ i) / γ⌉))
      ≤ approxWeight Sfin (wedgeExponentAt c w₀ a π μ C Q k p) +
        γ * (finrank ℚ K * Fintype.card (Set.powersetCard ι p) * (p + 1)) := by
  have hna : ∀ v : FinitePlace K, IsNonarchimedean v.1 := fun v a b ↦ v.add_le a b
  refine (approxWeight_le_add_of_le
    (fun w T ↦ gridExponent_minimaGrid_le hγ hμ hk hkN hkp hC w T)
    fun v _ T ↦ le_of_eq ?_).trans (le_of_eq ?_)
  · rw [gridExponent_of_forall_ne _ _ (fun w hcc ↦ InfinitePlace.not_isNonarchimedean w
      (by rw [hcc]; exact hna v)) T]
    simp only [wedgeExponentAt, hna v, ↓reduceIte, add_zero]
  · have hsum : ∑ w : InfinitePlace K, (w.mult : ℝ) * (γ + if w = w₀ then
        γ * ((p : ℝ) * a) else 0) = γ * (finrank ℚ K * (p + 1)) := by
      simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hd : ∑ w : InfinitePlace K, (w.mult : ℝ) = finrank ℚ K := by
        exact_mod_cast InfinitePlace.sum_mult_eq
      have ha' : (a : ℝ) * w₀.mult = finrank ℚ K := by exact_mod_cast ha
      rw [← Finset.sum_mul, hd]
      linear_combination γ * p * ha'
    rw [hsum]
    ring

open scoped Classical in
/-- **The entries of a grid of the minima, weighted by the multiplicities**: at most
`[K : ℚ] binom(#ι, p) m'` in total if `|z| + |∑ b + j| ≤ m'` for every subset. -/
theorem sum_mult_abs_minimaGrid_le {w₀ : InfinitePlace K} {a k p : ℕ}
    (ha : a * w₀.mult = finrank ℚ K) {π : Fin (Fintype.card ι) ≃ ι} {z j : ℤ}
    {b : Fin (Fintype.card ι) → ℤ} {m' : ℝ}
    (hm : ∀ T : Set.powersetCard ι p, |(z : ℝ)| + |(((∑ t ∈ (T : Finset ι), b (π.symm t) +
      if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then j else 0 : ℤ)) : ℝ)| ≤ m') :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ T, |(minimaGrid w₀ a k p π z j b w T : ℝ)|
      ≤ finrank ℚ K * Fintype.card (Set.powersetCard ι p) * m' := by
  set S : Set.powersetCard ι p → ℝ := fun T ↦ |(((∑ t ∈ (T : Finset ι), b (π.symm t) +
      if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then j else 0 : ℤ)) : ℝ)| with hS
  have hle : ∀ w T, |(minimaGrid w₀ a k p π z j b w T : ℝ)| ≤
      |(z : ℝ)| + if w = w₀ then a * S T else 0 := by
    intro w T
    rw [minimaGrid]
    by_cases hw : w = w₀
    · simp only [hw, ↓reduceIte]
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, Nat.abs_cast]
    · simp [hw]
  have hd : ∑ w : InfinitePlace K, (w.mult : ℝ) = finrank ℚ K := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have ha' : (a : ℝ) * w₀.mult = finrank ℚ K := by exact_mod_cast ha
  calc ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ T, |(minimaGrid w₀ a k p π z j b w T : ℝ)|
      ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ T, (|(z : ℝ)| + if w = w₀ then a * S T else 0) :=
        Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun T _ ↦ hle w T) (Nat.cast_nonneg _)
    _ = finrank ℚ K * ∑ T, (|(z : ℝ)| + S T) := by
        have h1 : ∀ w : InfinitePlace K, (w.mult : ℝ) *
            ∑ T, (|(z : ℝ)| + if w = w₀ then a * S T else 0) =
            w.mult * (Fintype.card (Set.powersetCard ι p) * |(z : ℝ)|) +
              if w = w₀ then (w₀.mult : ℝ) * (a * ∑ T, S T) else 0 := by
          intro w
          rw [Finset.sum_add_distrib]
          by_cases hw : w = w₀
          · subst hw
            simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.mul_sum]
            ring
          · simp only [hw, ↓reduceIte, Finset.sum_const_zero, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul]
            ring
        rw [Finset.sum_congr rfl fun w _ ↦ h1 w]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← Finset.sum_mul, hd]
        linear_combination (∑ T, S T) * ha'
    _ ≤ finrank ℚ K * ∑ _T : Set.powersetCard ι p, m' :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T _ ↦ hm T) (Nat.cast_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

omit [NumberField K] in
open scoped Classical in
/-- **The rounded integers stay in a box**: if the `|b i| ≤ m`, the sum `∑_{t ∈ T} b (π⁻¹ t)` over
a `p`-subset, plus the jump `NumberField.minimaJump` on the top block, is at most `p m` in absolute
value: on the top block it is a sum of `p` of the `b i` too. -/
theorem abs_sum_add_minimaJump_le {k p : ℕ} (hk : 0 < k) (hkN : k < Fintype.card ι)
    (hkp : k + p = Fintype.card ι) (π : Fin (Fintype.card ι) ≃ ι) {m : ℤ}
    {b : Fin (Fintype.card ι) → ℤ} (hb : ∀ i, |b i| ≤ m) (T : Finset ι) (hT : T.card = p) :
    |∑ t ∈ T, b (π.symm t) + if ∀ t ∈ T, k ≤ (π.symm t : ℕ) then minimaJump k b else 0|
      ≤ p * m := by
  by_cases htop : ∀ t ∈ T, k ≤ (π.symm t : ℕ)
  · have hmem := mem_of_forall_le hkN hkp π hT htop
    rw [ite_eq_left htop, minimaJump, dite_eq_left ⟨hk, hkN⟩,
      sum_add_minimaJump_eq hk hkN hkp π hT htop b]
    have hcard := Finset.card_erase_add_one hmem
    have h1 : |∑ t ∈ T.erase (π ⟨k, hkN⟩), b (π.symm t)| ≤ (T.erase (π ⟨k, hkN⟩)).card * m :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun t _ ↦ hb _).trans (by rw [nsmul_eq_mul]))
    refine (abs_add_le _ _).trans ?_
    have h2 := hb ⟨k - 1, by omega⟩
    have : ((T.erase (π ⟨k, hkN⟩)).card : ℤ) + 1 = p := by rw [← hT]; exact_mod_cast hcard
    rw [← this, add_mul, one_mul]
    linarith
  · simp only [htop, ↓reduceIte, add_zero]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun t _ ↦ hb _).trans ?_)
    rw [nsmul_eq_mul, hT]

/-- **The number of grids of the minima**: at most `(#ι)! (2 m + 1) ^ #ι` — one bijection, and
`#ι` integers for the minima; the constant and the jump cost nothing. -/
theorem ncard_minimaGridSet_le (w₀ : InfinitePlace K) (a k p : ℕ) (m : ℤ) :
    (minimaGridSet K ι w₀ a k p m).ncard
      ≤ (Fintype.card ι).factorial * (2 * m + 1).toNat ^ Fintype.card ι := by
  classical
  set P := (Finset.univ : Finset (Fin (Fintype.card ι) ≃ ι)) ×ˢ
      Fintype.piFinset (fun _ : Fin (Fintype.card ι) ↦ Finset.Icc (-m) m) with hP
  have hsub : minimaGridSet K ι w₀ a k p m
      ⊆ ↑(P.image fun q ↦ minimaGrid w₀ a k p q.1 1 (minimaJump k q.2) q.2) := by
    rintro g ⟨π, b, hb, rfl⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(π, b), ?_, rfl⟩)
    simp only [hP, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, Fintype.mem_piFinset,
      true_and]
    exact fun i ↦ abs_le.1 (hb i)
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [hP, Finset.card_product, Finset.card_univ,
    Fintype.card_equiv (Fintype.equivFin ι).symm, Fintype.card_fin,
    Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc,
    show m + 1 - -m = 2 * m + 1 by ring]

/-- There are finitely many grids of the minima with bounded integers. -/
theorem finite_minimaGridSet (w₀ : InfinitePlace K) (a k p : ℕ) (m : ℤ) :
    (minimaGridSet K ι w₀ a k p m).Finite := by
  classical
  refine Set.Finite.subset (Finset.finite_toSet (((Finset.univ : Finset
      (Fin (Fintype.card ι) ≃ ι)) ×ˢ
      Fintype.piFinset fun _ : Fin (Fintype.card ι) ↦ Finset.Icc (-m) m).image
      fun q ↦ minimaGrid w₀ a k p q.1 1 (minimaJump k q.2) q.2)) ?_
  rintro g ⟨π, b, hb, rfl⟩
  refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(π, b), ?_, rfl⟩)
  simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, Fintype.mem_piFinset, true_and]
  exact fun i ↦ abs_le.1 (hb i)

end NumberField

end
end Upstream109

-- Upstream file ArithmeticHeights/Northcott.lean
section Upstream110
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






/-!
# The Northcott property on projective space

`Mathlib/NumberTheory/Height/Northcott.lean` records as its own TODO the `Northcott` instances
for `Projectivization.mulHeight` and `Projectivization.logHeight`. This file supplies them, in
the generality that file works in: a field `K` carrying a family of admissible absolute values
and having the Northcott property for `Height.mulHeight₁`. Over a number field that hypothesis is
Mathlib's `NumberField.finite_setOfPred_mulHeight₁_le`, so the instances apply there with no
further input.

## Main results

* `Height.mulHeight₁_div_le_mulHeight`: the height of a ratio of two coordinates of a tuple is at
  most the height of the tuple. This is the one arithmetic ingredient the instances need.
* `Projectivization.exists_rep_apply_eq_one_of_ne_zero`: at any coordinate where a point of
  `Projectivization K (ι → K)` does not vanish there is a representative with that coordinate
  equal to `1`, whose coordinates are then the ratios of the coordinates of any representative,
  with `Projectivization.exists_rep_apply_eq_one` the form that leaves the index unnamed. No
  heights appear in either; they are statements about projective space.
* `Projectivization.finite_setOfPred_mulHeight_le` and
  `Projectivization.finite_setOfPred_logHeight_le`, with the instances
  `Projectivization.instNorthcottMulHeight` and `Projectivization.instNorthcottLogHeight` that
  are the point of the file.

## Implementation notes

⚠ There is no `Northcott` instance for `Height.mulHeight` on `ι → K`, and none is to be stated:
`Height.mulHeight_smul_eq_mulHeight` puts the whole line `Kˣ • x` at a single height, so
`{x : ι → K | Height.mulHeight x ≤ B}` is infinite as soon as `1 ≤ B` and `ι` is nonempty. This
is refuted among the examples at the end of the file. Northcott is a property of the projective
height, which is why the roadmap asks for these instances and not for one on tuples.

The roadmap proposes a different route — a representative with coordinates in `𝓞 K` generating
an ideal whose absolute norm is bounded by the height, and
`NumberField.absNorm_mul_finprod_finitePlace_eq_one` for the finite part of the height. That
route is not taken. Normalizing a coordinate to `1` reduces the statement to Mathlib's Northcott
property for `mulHeight₁` with `mulHeight₁_div_le_mulHeight` as the only step; it needs no ring
of integers, no ideal norm and no class group, and — the substantive gain — it proves the
instances over any field with `Northcott (Height.mulHeight₁ (K := K))` rather than only over a
number field. The hypothesis cannot be dropped further: by Bombieri–Gubler's Remark 2.4.10 a
general field with a product formula carries Weil heights but not the Northcott property.

The normalization is what `Height.mulHeight_comp_le` is for: with `v i₀ = 1`, the pair
`![v i, v i₀]` is `v ∘ ![i, i₀]`, a reindexing of `v` along a map of index types, so its height
is at most that of `v`. Everything else is finiteness bookkeeping — a bounded-height projective
point lies in the image of a finite set of normalized tuples.

## References

M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*, Springer GTM 201 (2000),
Theorem B.2.3. Its second statement — for a fixed number field `k`, the set
`{P ∈ ℙⁿ(k) | H_k(P) ≤ B}` is finite — is what is proved here, and the argument is theirs:
normalize one coordinate to `1`, then bound the height of every coordinate by the height of the
point. The same statement is Bombieri–Gubler, *Heights in Diophantine Geometry*, Cambridge
University Press (2006), Theorem 2.4.9 for `X = ℙⁿ` and degree bound `1`. The varying-degree form
of both, which is the theorem the literature calls Northcott's, is Layer 1.3 of the roadmap and
needs the Mahler-measure bridge of Layer 1.2; it is not this statement.

This is Layer 1.1 of the `ArithmeticHeights` roadmap.
-/

section

namespace Height

/-- The pair of coordinates `(x i, x j)` of a tuple is that tuple reindexed along `![i, j]`. Both
bounds below are `Height.mulHeight_comp_le` read through this identification. -/
private lemma pair_eq_comp {α ι : Type*} (x : ι → α) (i j : ι) : ![x i, x j] = x ∘ ![i, j] := by
  funext k
  fin_cases k <;> rfl

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]

/-- The multiplicative height of a ratio of two coordinates of a tuple is at most the
multiplicative height of the tuple.

This is the inequality Northcott's property on projective space rests on: the ratios `x i / x j`
are the affine coordinates of the projective point `x` represents, and there are finitely many
elements of bounded height. -/
lemma mulHeight₁_div_le_mulHeight (x : ι → K) (i j : ι) :
    mulHeight₁ (x i / x j) ≤ mulHeight x := by
  rw [mulHeight₁_div_eq_mulHeight, pair_eq_comp]
  exact mulHeight_comp_le _ x

/-- The logarithmic form of `Height.mulHeight₁_div_le_mulHeight`. -/
lemma logHeight₁_div_le_logHeight (x : ι → K) (i j : ι) :
    logHeight₁ (x i / x j) ≤ logHeight x := by
  rw [logHeight₁_div_eq_logHeight, pair_eq_comp]
  exact logHeight_comp_le _ x

end Height

namespace Projectivization

open Height

section Rep

variable {K : Type*} [Field K] {ι : Type*}

/-- **Normalizing a chosen nonzero coordinate to `1`.** Dividing a representative by a coordinate
that does not vanish gives a representative whose coordinates are the ratios `rep j / rep i`, and
those do not depend on the representative chosen. This is the affine normalization of a projective
point; it carries no arithmetic.

The index is an input, not an output: Kronecker's theorem of Layer 1.4 ranges over every pair of
coordinates, so it needs the normalization at each nonvanishing coordinate in turn. -/
lemma exists_rep_apply_eq_one_of_ne_zero (x : Projectivization K (ι → K)) {i : ι}
    (hi : x.rep i ≠ 0) :
    ∃ (v : ι → K) (hv : v ≠ 0), v i = 1 ∧ (∀ j, v j = x.rep j / x.rep i) ∧ mk K v hv = x := by
  refine ⟨(x.rep i)⁻¹ • x.rep, smul_ne_zero (inv_ne_zero hi) x.rep_ne_zero,
    inv_mul_cancel₀ hi, fun j ↦ (div_eq_inv_mul _ _).symm, ?_⟩
  conv_rhs => rw [← x.mk_rep]
  exact (mk_eq_mk_iff' K _ _ _ x.rep_ne_zero).mpr ⟨_, rfl⟩

/-- A point of `Projectivization K (ι → K)` has a representative one of whose coordinates is `1`:
apply `Projectivization.exists_rep_apply_eq_one_of_ne_zero` at a coordinate where the point does
not vanish. Layer 1.3 consumes it in this form, the index being immaterial there. -/
lemma exists_rep_apply_eq_one (x : Projectivization K (ι → K)) :
    ∃ (v : ι → K) (hv : v ≠ 0) (i : ι), v i = 1 ∧ (∀ j, v j = x.rep j / x.rep i) ∧
      mk K v hv = x :=
  let ⟨i, hi⟩ := Function.ne_iff.mp x.rep_ne_zero
  let ⟨v, hv, h1, hratio, hmk⟩ := exists_rep_apply_eq_one_of_ne_zero x hi
  ⟨v, hv, i, h1, hratio, hmk⟩

end Rep

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]
variable [Northcott (mulHeight₁ (K := K))]

/-- **The Northcott property on projective space.** Over a field whose elements of bounded height
are finite in number, the points of `Projectivization K (ι → K)` of bounded multiplicative height
are finite in number.

Over a number field this is Hindry–Silverman, Theorem B.2.3; the hypothesis is then Mathlib's
`NumberField.finite_setOfPred_mulHeight₁_le`. -/
theorem finite_setOfPred_mulHeight_le (B : ℝ) :
    {x : Projectivization K (ι → K) | mulHeight x ≤ B}.Finite := by
  have hpi : {v : ι → K | ∀ i, mulHeight₁ (v i) ≤ B}.Finite :=
    (Set.Finite.pi fun _ : ι ↦ Northcott.finite_le (h := mulHeight₁ (K := K)) B).subset
      fun v hv i _ ↦ hv i
  have hsub : (Subtype.val ⁻¹' {v : ι → K | ∀ i, mulHeight₁ (v i) ≤ B} :
      Set {w : ι → K // w ≠ 0}).Finite :=
    hpi.preimage Subtype.val_injective.injOn
  refine (hsub.image (mk' K)).subset ?_
  rintro x hx
  obtain ⟨v, hv, i₀, hi₀, -, rfl⟩ := exists_rep_apply_eq_one x
  refine ⟨⟨v, hv⟩, fun i ↦ ?_, rfl⟩
  have h := mulHeight₁_div_le_mulHeight v i i₀
  rw [hi₀, div_one] at h
  exact h.trans (by rwa [← mulHeight_mk hv])

/-- The `Northcott` instance for the projective multiplicative height, which
`Mathlib/NumberTheory/Height/Northcott.lean` asks for. -/
instance instNorthcottMulHeight : Northcott (mulHeight (K := K) (ι := ι)) where
  finite_le := finite_setOfPred_mulHeight_le

/-- The `Northcott` instance for the projective logarithmic height, deduced from the
multiplicative one exactly as Mathlib deduces `Northcott (logHeight₁ (K := K))` from
`Northcott (mulHeight₁ (K := K))`. -/
instance instNorthcottLogHeight : Northcott (logHeight (K := K) (ι := ι)) := by
  rw [show logHeight (K := K) (ι := ι) = Real.log ∘ mulHeight from
    funext logHeight_eq_log_mulHeight]
  exact Northcott.comp_of_bddAbove _ _ fun B ↦
    bddAbove_def.mpr ⟨Real.exp B, fun _ ↦ Real.le_exp_of_log_le⟩

/-- The logarithmic form of `Projectivization.finite_setOfPred_mulHeight_le`. -/
theorem finite_setOfPred_logHeight_le (B : ℝ) :
    {x : Projectivization K (ι → K) | logHeight x ≤ B}.Finite :=
  Northcott.finite_le B

/-!
### Worked examples

The acceptance criteria the roadmap attaches to this layer: that the statement is about the
projective height and not about tuples, and that it is not vacuous.
-/

section Examples

/-- **Rejection test.** `{x : Fin 2 → ℚ | Height.mulHeight x ≤ 1}` is infinite: it contains
`c • ![1, 1]` for every `c ≠ 0`, all of height `1` by `Height.mulHeight_smul_eq_mulHeight`. So no
`Northcott` instance for `Height.mulHeight` on tuples can exist, and the instances above, which
are for the projective height, are the strongest form of the statement. -/
example : {x : Fin 2 → ℚ | Height.mulHeight x ≤ 1}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ ((n : ℚ) + 1) • (1 : Fin 2 → ℚ)) (fun m n h ↦ ?_) fun n ↦ ?_
  · simpa using congrFun h 0
  · have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    simp [Height.mulHeight_smul_eq_mulHeight _ hn]

/-- **Acceptance test.** The instances are not vacuous: `Projectivization ℚ (Fin 2 → ℚ)` is
itself infinite — it contains `[n : 1]` for every `n` — so cutting it down by a height bound is a
statement about the height. -/
example : (Set.univ : Set (Projectivization ℚ (Fin 2 → ℚ))).Infinite := by
  have hne (n : ℕ) : ![(n : ℚ), 1] ≠ 0 := by simp
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ mk ℚ ![(n : ℚ), 1] (hne n)) (fun m n h ↦ ?_) fun _ ↦ Set.mem_univ _
  rw [mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  have h1 : a = 1 := by simpa using congrFun ha 1
  subst h1
  have h0 : (n : ℚ) = m := by simpa using congrFun ha 0
  exact_mod_cast h0.symm

/-- **Conformance.** The roadmap pins the instances over a number field; they are the special
case of the above in which the Northcott hypothesis comes from
`NumberField.finite_setOfPred_mulHeight₁_le`. -/
example {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι] :
    Northcott (mulHeight (K := K) (ι := ι)) ∧ Northcott (logHeight (K := K) (ι := ι)) :=
  ⟨inferInstance, inferInstance⟩

end Examples

end Projectivization

end

end Upstream110

-- Upstream file ArithmeticHeights/NorthcottSubspace.lean
section Upstream111
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# The Northcott property for subspaces

The subspaces of `ι → K` of bounded height are finite in number. This is Northcott's theorem on
projective space, transported along the Plücker embedding: a subspace is determined by its Plücker
point (Layer 3.1) and its height *is* the height of that point (Layer 3.2), so the statement is
Layer 1.1 read through an injection.

## Main results

* `Submodule.finite_setOf_finrank_eq_and_mulHeight_le`: the roadmap's form — for a fixed rank `k`
  and a bound `B`, the subspaces of `ι → K` of rank `k` and height at most `B` are finite in
  number.
* `Submodule.finite_setOf_mulHeight_le`: the same **without the rank condition**. A subspace of
  `ι → K` has rank at most `Fintype.card ι`, so the rank-free set is a finite union of the sets
  above; the rank is not a second parameter that has to be bounded.
* `Submodule.instNorthcottMulHeight` and the five instances beside it: the `Northcott` typeclass
  for each of the six subspace heights — sup-norm, Arakelov and absolute, multiplicative and
  logarithmic. These are what `Northcott.exists_min_image` needs, so a nonempty set of subspaces
  has one of least height.
* `Submodule.mulHeight_le_arakelovMulHeight` of Layer 3.2 is what carries the property to the
  Arakelov normalization, and `Submodule.absMulHeight_eq` to the absolute one. Neither needs the
  Plücker embedding again.

## Implementation notes

The rank-free statement is the stronger one and the instances are stated in terms of it, so the
milestone's rank-fixed form is the one that is proved first and the rank-free one the corollary.
The rank enters only through the index type `Set.powersetCard ι k` of the Plücker coordinates,
which is why the two cannot be merged: the Plücker points of subspaces of different ranks live in
different projective spaces.

⚠ **`Northcott` is a property of the height, not of the ambient space**, so the six instances
above are six separate statements and not one. The multiplicative ones are proved from the
projective height and the logarithmic ones deduced from them by `Northcott.comp_of_bddAbove`,
exactly as Mathlib deduces `Northcott (Height.logHeight₁ (K := K))` from
`Northcott (Height.mulHeight₁ (K := K))` and as `Projectivization.instNorthcottLogHeight` of
Layer 1.1 does.

The hypothesis is `Northcott (Height.mulHeight₁ (K := K))` rather than `NumberField K`, following
Layer 1.1: nothing in the sup-norm half of this file needs a number field. The Arakelov and
absolute halves do, since those heights are only defined there.

## References

M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*, Springer GTM 201 (2000),
Theorem B.2.3, and E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge
University Press (2006), Theorem 2.4.9: the finiteness on projective space that is transported
here. The transport is the Plücker embedding of Bombieri–Gubler 2.8.4, and using it this way —
finiteness of the subspaces of bounded height — is how W. M. Schmidt, "On heights of algebraic
subspaces and diophantine approximations", *Annals of Mathematics* **85** (1967), 430–472, §1
reads his height.

This is Layer 3.7 of the `ArithmeticHeights` roadmap.
-/

section

open Module

namespace Submodule

/-- The preimage of a set bounded above under `Real.log` is bounded above, by its exponential.
This is the hypothesis of `Northcott.comp_of_bddAbove` for every logarithmic height below. -/
private lemma bddAbove_log_preimage (c : ℝ) : BddAbove (Real.log ⁻¹' {x : ℝ | x ≤ c}) :=
  bddAbove_def.mpr ⟨Real.exp c, fun _ ↦ Real.le_exp_of_log_le⟩

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-!
### The sup-norm height
-/

section Relative

variable [Height.AdmissibleAbsValues K] [Northcott (Height.mulHeight₁ (K := K))]

/-- **Northcott for subspaces of a fixed rank.** The subspaces of `ι → K` of rank `k` and height
at most `B` are finite in number.

The Plücker map is injective on subspaces of rank `k` (`Submodule.pluckerPoint_injective`) and the
height of a subspace is by definition the height of its Plücker point, so this set injects into a
set of bounded height in `Projectivization K (Set.powersetCard ι k → K)`, finite by Layer 1.1. -/
theorem finite_setOf_finrank_eq_and_mulHeight_le (k : ℕ) (B : ℝ) :
    {V : Submodule K (ι → K) | finrank K V = k ∧ V.mulHeight ≤ B}.Finite := by
  have hfin : ((fun V : {V : Submodule K (ι → K) // finrank K V = k} ↦ V.1.pluckerPoint V.2) ⁻¹'
      {x : Projectivization K (Set.powersetCard ι k → K) |
        Projectivization.mulHeight x ≤ B}).Finite :=
    (Projectivization.finite_setOfPred_mulHeight_le B).preimage (pluckerPoint_injective k).injOn
  refine (hfin.image Subtype.val).subset ?_
  rintro V ⟨hV, hB⟩
  refine ⟨⟨V, hV⟩, ?_, rfl⟩
  have : Projectivization.mulHeight (V.pluckerPoint hV) ≤ B := by
    rwa [← mulHeight_eq_mulHeight_pluckerPoint hV]
  exact this

/-- **Northcott for subspaces**, with no condition on the rank: a subspace of `ι → K` has rank at
most `Fintype.card ι`, so the set is the union of the finitely many sets of
`Submodule.finite_setOf_finrank_eq_and_mulHeight_le`. -/
theorem finite_setOf_mulHeight_le (B : ℝ) :
    {V : Submodule K (ι → K) | V.mulHeight ≤ B}.Finite := by
  refine ((Set.finite_Iic (Fintype.card ι)).biUnion
    fun k _ ↦ finite_setOf_finrank_eq_and_mulHeight_le k B).subset fun V hV ↦ ?_
  have hle : finrank K V ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le V
  exact Set.mem_biUnion (Set.mem_Iic.2 hle) ⟨rfl, hV⟩

/-- The `Northcott` instance for the height of a subspace. -/
instance instNorthcottMulHeight : Northcott (mulHeight (K := K) (ι := ι)) where
  finite_le := finite_setOf_mulHeight_le

/-- The `Northcott` instance for the logarithmic height of a subspace. -/
instance instNorthcottLogHeight : Northcott (logHeight (K := K) (ι := ι)) := by
  rw [show logHeight (K := K) (ι := ι) = Real.log ∘ mulHeight from
    funext logHeight_eq_log_mulHeight]
  exact Northcott.comp_of_bddAbove _ _ bddAbove_log_preimage

/-- The logarithmic form of `Submodule.finite_setOf_mulHeight_le`. -/
theorem finite_setOf_logHeight_le (B : ℝ) :
    {V : Submodule K (ι → K) | V.logHeight ≤ B}.Finite :=
  Northcott.finite_le B

end Relative

/-!
### The Arakelov height

No second Plücker argument: `Submodule.mulHeight_le_arakelovMulHeight` bounds the sup-norm height
by the Arakelov height with no constant, so a set of bounded Arakelov height is a subset of one of
bounded height.
-/

section Arakelov

variable [NumberField K]

/-- **Northcott for the Arakelov height of a subspace.** -/
theorem finite_setOf_arakelovMulHeight_le (B : ℝ) :
    {V : Submodule K (ι → K) | V.arakelovMulHeight ≤ B}.Finite :=
  (finite_setOf_mulHeight_le B).subset fun V hV ↦ (mulHeight_le_arakelovMulHeight V).trans hV

/-- The `Northcott` instance for the Arakelov height of a subspace. -/
instance instNorthcottArakelovMulHeight : Northcott (arakelovMulHeight (K := K) (ι := ι)) where
  finite_le := finite_setOf_arakelovMulHeight_le

/-- The `Northcott` instance for the logarithmic Arakelov height of a subspace. -/
instance instNorthcottArakelovLogHeight : Northcott (arakelovLogHeight (K := K) (ι := ι)) := by
  rw [show arakelovLogHeight (K := K) (ι := ι) = Real.log ∘ arakelovMulHeight from
    funext arakelovLogHeight_eq_log_arakelovMulHeight]
  exact Northcott.comp_of_bddAbove _ _ bddAbove_log_preimage

/-- The logarithmic form of `Submodule.finite_setOf_arakelovMulHeight_le`. -/
theorem finite_setOf_arakelovLogHeight_le (B : ℝ) :
    {V : Submodule K (ι → K) | V.arakelovLogHeight ≤ B}.Finite :=
  Northcott.finite_le B

end Arakelov

/-!
### The absolute height

The absolute height is the relative one raised to the power `1 / [K : ℚ]`
(`Submodule.absMulHeight_eq`), so a bound `B` on it is the bound `B ^ [K : ℚ]` on the relative one.
-/

section Absolute

variable [NumberField K]

/-- **Northcott for the absolute height of a subspace.** -/
theorem finite_setOf_absMulHeight_le (B : ℝ) :
    {V : Submodule K (ι → K) | V.absMulHeight ≤ B}.Finite := by
  refine (finite_setOf_mulHeight_le (B ^ (finrank ℚ K : ℝ))).subset fun V hV ↦ ?_
  simp only [Set.mem_ofPred_eq, absMulHeight_eq] at hV ⊢
  have hd : (0 : ℝ) < (finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have hH : (0 : ℝ) < V.mulHeight := mulHeight_pos V
  have key := Real.rpow_le_rpow (Real.rpow_nonneg hH.le _) hV hd.le
  rwa [← Real.rpow_mul hH.le, inv_mul_cancel₀ hd.ne', Real.rpow_one] at key

/-- The `Northcott` instance for the absolute height of a subspace. -/
instance instNorthcottAbsMulHeight : Northcott (absMulHeight (K := K) (ι := ι)) where
  finite_le := finite_setOf_absMulHeight_le

/-- The `Northcott` instance for the absolute logarithmic height of a subspace. -/
instance instNorthcottAbsLogHeight : Northcott (absLogHeight (K := K) (ι := ι)) := by
  rw [show absLogHeight (K := K) (ι := ι) = Real.log ∘ absMulHeight from
    funext absLogHeight_eq_log_absMulHeight]
  exact Northcott.comp_of_bddAbove _ _ bddAbove_log_preimage

/-- The logarithmic form of `Submodule.finite_setOf_absMulHeight_le`. -/
theorem finite_setOf_absLogHeight_le (B : ℝ) :
    {V : Submodule K (ι → K) | V.absLogHeight ≤ B}.Finite :=
  Northcott.finite_le B

end Absolute

end Submodule

/-!
### Worked examples

The acceptance criteria the roadmap attaches to this layer: that the height bound is what makes
the set finite, that the instance form is usable, and that the milestone is stated over a number
field.
-/

section Examples

open Submodule

/-- The lines `ℚ · (1, n)` of `ℚ²` are pairwise distinct. -/
private lemma span_pair_injective {m n : ℕ}
    (h : span ℚ {![(1 : ℚ), (m : ℚ)]} = span ℚ {![(1 : ℚ), (n : ℚ)]}) : m = n := by
  have hm : ![(1 : ℚ), (m : ℚ)] ∈ span ℚ {![(1 : ℚ), (n : ℚ)]} := by
    rw [← h]
    exact mem_span_singleton_self _
  rw [mem_span_singleton] at hm
  obtain ⟨c, hc⟩ := hm
  have h0 : c = 1 := by simpa using congrFun hc 0
  have h1 : (n : ℚ) = m := by simpa [h0] using congrFun hc 1
  exact_mod_cast h1.symm

/-- **Rejection test.** The height bound is what makes the set finite, not the rank condition:
there are infinitely many lines in `ℚ²`. -/
example : {V : Submodule ℚ (Fin 2 → ℚ) | finrank ℚ V = 1}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ span ℚ {![(1 : ℚ), (n : ℚ)]}) (fun m n h ↦ span_pair_injective h) fun n ↦ ?_
  exact finrank_span_singleton fun h ↦ by simpa using congrFun h 0

/-- **Acceptance test.** The instance form, not merely the finiteness statement, is what gives the
minimum principle: every nonempty set of subspaces contains one of least height. -/
example {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]
    (s : Set (Submodule K (ι → K))) (hs : s.Nonempty) :
    ∃ V ∈ s, ∀ W ∈ s, V.mulHeight ≤ W.mulHeight :=
  Northcott.exists_min_image _ s hs

/-- **Conformance.** The milestone as the roadmap pins it, over a number field, together with the
rank-free strengthening and the same statement in the other two normalizations. -/
example {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]
    (k : ℕ) (B : ℝ) :
    {V : Submodule K (ι → K) | finrank K V = k ∧ V.mulHeight ≤ B}.Finite ∧
      {V : Submodule K (ι → K) | V.mulHeight ≤ B}.Finite ∧
        {V : Submodule K (ι → K) | V.arakelovMulHeight ≤ B}.Finite ∧
          {V : Submodule K (ι → K) | V.absMulHeight ≤ B}.Finite :=
  ⟨finite_setOf_finrank_eq_and_mulHeight_le k B, finite_setOf_mulHeight_le B,
    finite_setOf_arakelovMulHeight_le B, finite_setOf_absMulHeight_le B⟩

end Examples

end

end Upstream111

-- Upstream file DiophantineApproximation/ExceptionalSubspace.lean
section Upstream112
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# The exceptional subspaces, and the height of `V(Q)`

Bombieri–Gubler's Lemma 7.5.21, Step III of the proof of the Subspace Theorem. For approximation
domains whose exponents have weight at most `-ε/2` there are a **finite** set `𝒲` of subspaces,
depending only on the forms and on `S`, and constants `C₄`, `C₅`, `C₆` **not depending on `Q`**,
such that for every level `Q` with `log Q ≥ C₄ / ε` at which the domain has rank `n`, either its
span `V(Q)` lies in `𝒲` or

```text
ε log Q / (4 |S|) - C₅  ≤  h(V(Q))  ≤  n (∑_{v ∈ S} d_v c_max(v)) log Q + C₆ .
```

The dichotomy is on the **pattern** of `V(Q)`: at each place of `S`, the set `I v` of indices `i`
for which the wedge of the forms `L v i'`, `i' ≠ i`, does not vanish at the Plücker point. Let
`k v` be the index of `I v` with the largest exponent. If the weight along `k` is at least
`-ε/4`, the two bounds of `DiophantineApproximation/SubspaceHeightBounds.lean` apply and give the
lower bound. If it is below `-ε/4`, then `V(Q)` is the kernel of a single vector fixed in
advance, the same for every such `Q`.

## Main definitions

* `Module.Dual.vec`: the coefficient vector of a linear form, `f.vec ⬝ᵥ x = f x`.
* `NumberField.patternSpace`: the vectors carried by a pattern — at each place of `S`, the span of
  the coefficient vectors of the forms the pattern names.

## Main results

* `NumberField.exists_finite_forall_logHeight_approxSpan`: **the milestone**, Lemma 7.5.21, with
  at most one exceptional subspace.
* `NumberField.exists_finite_forall_mem_of_weightAt_lt`: the exceptional alternative.
* `NumberField.mem_span_vec_of_normal`: the normal vector of `V(Q)` is carried by its pattern.
* `NumberField.one_le_mul_rpow_weightAt`: the product formula against the bounds at `S`.
* `exists_smul_eq_of_forall_dotProduct_eq_zero`: two vectors with nested kernels are proportional.
* `NumberField.exists_smul_apply_le_one`: every tuple has a nonzero multiple integral at every
  finite place.

## Implementation notes

⚠ **The book's single exceptional space is true, but its proof does not give it.**
Bombieri–Gubler write "there is a linear space `W`, independent of `Π(Q)` and `ε`"; their proof
fixes one solution `w` of the system `L̂_{v i}(w) = 0`, `i ∉ I_v`, and that system depends on the
pattern `(I_v)`, which moves with `Q`. The single space comes from Evertse–Schlickewei 2002,
Lemma 12.3: the vector is chosen once and for all, and then shown to kill the domain at *every*
large level.

⚠ **The exceptional vector is chosen by a condition independent of `Q`.** Only two facts about
the pattern `I v` are used: it carries the normal vector of `V(Q)`, and every index in it has
exponent at most `c v (k v)`. The threshold set `{i | c v i ≤ c v (k v)}` contains `I v`, has both
properties and depends on `k v` alone (Evertse 1996, Lemma 27). Call `k` *bad* if
`weightAt c k < -ε/4` and its threshold pattern carries a nonzero vector; that is a condition on
`k`, not on `Q`. If some `k` is bad, fix one, `k₀`, and its vector `ζ₀`: the product formula
gives `ζ₀ · x = 0` for every `x` of every domain of large level, so every `V(Q)` of rank `n` is
`ker ζ₀`. If none is bad, the exceptional alternative never occurs. Either way there is at most
one exceptional subspace (Evertse–Schlickewei 2002, Lemma 12.4), against `2 ^ (#ι |S|)` patterns.
In `⋀^p` this removes the number of places from the count of the parametric theorem.

⚠ **The system is an intersection of spans of coefficient vectors, and no star operator appears.**
Read in the original coordinates, `L̂_{v i}(w) = 0` for `i ∉ I_v` says exactly that `w` lies in the
span of the coefficient vectors of the forms `L v i` with `i ∈ I_v` (`NumberField.patternSpace`).
That description is manifestly independent of `Q`, needs no Hodge star, no adjugate and no Laplace
expansion of an `(n+1) × (n+1)` determinant, and it hands the estimate its coefficients directly:
`w ⬝ᵥ x = ∑_{i ∈ I_v} β_i · L v i (x)`, each term small because `x` lies in the domain.

⚠ **That the pattern of `V(Q)` is the pattern of its normal vector is Plücker duality at the ranks
`n` and `1`.** `Submodule.exists_normal` says that the Plücker coordinate of a basis at the
`n`-subset omitting `i` vanishes exactly when the `i`-th coordinate of the normal vector does;
applying it to the family transformed by the forms at `v` turns "the wedge omitting `i` kills the
Plücker point" into "the `i`-th coordinate of the normal vector of the transformed subspace
vanishes", and the two normal vectors are proportional because their kernels agree.

⚠ **The chosen exceptional vector has to be scaled into the integers, and that is what confines
the product formula to `S`.** A nonzero vector of the pattern space becomes integral at *every*
finite place after multiplication by a common denominator
(`NumberField.exists_smul_apply_le_one`), and only then is `|w ⬝ᵥ x|_v ≤ 1` outside `S`, which is
what lets `1 = ∏_v |w ⬝ᵥ x|_v` be bounded by the product over `S` alone. Scaling changes neither
the kernel nor the pattern, so nothing else has to be re-proved.

⚠ **`n ≥ 1` is not needed.** In rank `0` the single `n`-subset is the empty one, every wedge is
the empty product `1`, so the pattern is full, `k v` is the only index, the weight along `k` *is*
the weight of the exponents, and the hypothesis `weight ≤ -ε/2` puts every level in the
exceptional branch. The statement is then vacuously true there, and the proof never divides by
`n`.

⚠ **The constant is `(4 |S|)⁻¹` and not the book's `(4 r |S|)⁻¹`**, because in Mathlib's
normalization the local degrees `d_v` sit inside the local factors; `|S|` here counts the places
of `S` without multiplicity, and the upper bound correspondingly reads
`n ∑_{v ∈ S} d_v c_max(v)` where the book reads `n c_max |S|`.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
7.5.20 and Lemma 7.5.21.

This is Layer 5.4 of the `DiophantineApproximation` roadmap.
-/

section

noncomputable section

open Finset Module exteriorPower Matrix Real NumberField Height

/-- The coefficient vector of a linear form: its values at the standard basis. -/
def Module.Dual.vec {K ι : Type*} [Field K] [DecidableEq ι]
    (f : Dual K (ι → K)) : ι → K := fun j ↦ f (Pi.single j 1)

theorem Module.Dual.vec_dotProduct {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (f : Dual K (ι → K)) (x : ι → K) : f.vec ⬝ᵥ x = f x := by
  rw [Module.Dual.apply_eq_sum f x, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **Two vectors whose kernels are nested are proportional.** -/
theorem exists_smul_eq_of_forall_dotProduct_eq_zero {K ι : Type*} [Field K] [Fintype ι]
    {ζ ζ' : ι → K} (hζ' : ζ' ≠ 0)
    (h : ∀ x : ι → K, ζ' ⬝ᵥ x = 0 → ζ ⬝ᵥ x = 0) : ∃ μ : K, ζ = μ • ζ' := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hζ'
  rw [Pi.zero_apply] at hj
  refine ⟨ζ j / ζ' j, funext fun i ↦ ?_⟩
  have hx : ζ' ⬝ᵥ (ζ' j • Pi.single i 1 - ζ' i • Pi.single j (1 : K)) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_single, dotProduct_single]
    ring
  have hy := h _ hx
  rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_single, dotProduct_single] at hy
  simp only [smul_eq_mul, mul_one] at hy
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj]
  linear_combination hy

/-- **Every tuple has a nonzero multiple that is integral at every finite place.** -/
theorem NumberField.exists_smul_apply_le_one {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Finite ι] (ζ : ι → K) :
    ∃ lam : K, lam ≠ 0 ∧ ∀ (w : FinitePlace K) (i : ι), w (lam * ζ i) ≤ 1 := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (RingOfIntegers K)) ζ
  refine ⟨algebraMap (RingOfIntegers K) K (b : RingOfIntegers K), ?_, fun w i ↦ ?_⟩
  · simp [nonZeroDivisors.coe_ne_zero b]
  · obtain ⟨a, ha⟩ := hb i
    have : algebraMap (RingOfIntegers K) K (b : RingOfIntegers K) * ζ i
        = algebraMap (RingOfIntegers K) K a := by
      rw [ha, Algebra.smul_def]
    rw [this]
    exact FinitePlace.apply_le_one w a

namespace AbsoluteValue

variable {K ι : Type*} [Field K]

/-- A sum is at most the number of terms times a common bound. -/
theorem apply_sum_le_of_le (v : AbsoluteValue K ℝ) (T : Finset ι) (f : ι → K) {b : ℝ}
    (hb : ∀ i ∈ T, v (f i) ≤ b) : v (∑ i ∈ T, f i) ≤ (#T : ℝ) * b := by
  calc v (∑ i ∈ T, f i) ≤ ∑ i ∈ T, v (f i) := v.sum_le _ _
    _ ≤ ∑ _i ∈ T, b := Finset.sum_le_sum hb
    _ = (#T : ℝ) * b := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The nonarchimedean companion of `AbsoluteValue.apply_sum_le_of_le`. -/
theorem apply_sum_le_of_le_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (T : Finset ι) (f : ι → K) {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ i ∈ T, v (f i) ≤ b) :
    v (∑ i ∈ T, f i) ≤ b :=
  Finset.sum_induction f (fun t ↦ v t ≤ b) (fun p q hp hq ↦ (hv p q).trans (max_le hp hq))
    (by simpa using hb0) hb

end AbsoluteValue

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
  {S₀ : Finset (FinitePlace K)} {c : AbsoluteValue K ℝ → ι → ℝ}

omit [Fintype ι] in
/-- **The product formula against the bounds at the places of `S`.** If a nonzero element of `K`
is at most `A * Q ^ c v (k v)` at each place of `S` and at most `1` at the other finite places,
then `1` is at most `A` to the number of places times `Q` to the weight along `k`. -/
theorem one_le_mul_rpow_weightAt {Q : ℝ} (hQ : 1 ≤ Q) {D : K} (hD : D ≠ 0) {A : ℝ} (hA : 1 ≤ A)
    {k : AbsoluteValue K ℝ → ι}
    (hI : ∀ w : InfinitePlace K, w D ≤ A * Q ^ c w.1 (k w.1))
    (hF : ∀ w ∈ S₀, w D ≤ A * Q ^ c w.1 (k w.1))
    (hO : ∀ w : FinitePlace K, w ∉ S₀ → w D ≤ 1) :
    (1 : ℝ) ≤ A ^ (Height.totalWeight K + #S₀) * Q ^ weightAt S₀ c k := by
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hpf := NumberField.prod_abs_eq_one hD
  have h1 : (∏ w : InfinitePlace K, w D ^ w.mult)
      ≤ ∏ w : InfinitePlace K, (A * Q ^ c w.1 (k w.1)) ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (w.1.nonneg _) _)
      fun w _ ↦ pow_le_pow_left₀ (w.1.nonneg _) (hI w) _
  have h2 : (∏ᶠ w : FinitePlace K, w D)
      ≤ ∏ w ∈ S₀, (A * Q ^ c w.1 (k w.1)) ^ (fun _ ↦ 1 : FinitePlace K → ℕ) w := by
    simp only [pow_one]
    refine le_trans (finprod_le_prod_of_le_one_outside S₀ (fun w ↦ w.1.nonneg _) hO
      (FinitePlace.hasFiniteMulSupport hD)) ?_
    exact Finset.prod_le_prod₀ (fun w _ ↦ w.1.nonneg _) fun w hw ↦ hF w hw
  have h3 : (1 : ℝ) ≤ (∏ w : InfinitePlace K, (A * Q ^ c w.1 (k w.1)) ^ w.mult)
      * ∏ w ∈ S₀, (A * Q ^ c w.1 (k w.1)) ^ (fun _ ↦ 1 : FinitePlace K → ℕ) w := by
    rw [← hpf]
    exact mul_le_mul h1 h2 (finprod_nonneg fun w ↦ w.1.nonneg _)
      (Finset.prod_nonneg fun w _ ↦ pow_nonneg (by positivity) _)
  refine le_trans h3 (le_of_eq ?_)
  rw [prod_mul_rpow_pow hQ0 univ (fun w : InfinitePlace K ↦ c w.1 (k w.1)) (fun w ↦ w.mult),
    prod_mul_rpow_pow hQ0 S₀ (fun w : FinitePlace K ↦ c w.1 (k w.1)) (fun _ ↦ 1),
    mul_mul_mul_comm, ← pow_add, ← Real.rpow_add hQ0]
  refine congrArg₂ _ (congrArg _ ?_) (congrArg _ ?_)
  · rw [← NumberField.totalWeight_eq_sum_mult K, Finset.sum_const, smul_eq_mul, mul_one]
  · rw [weightAt]
    simp only [Nat.cast_one, mul_one]
    exact congrArg₂ _ (Finset.sum_congr rfl fun w _ ↦ by ring) rfl

omit [Fintype ι] in
/-- The product of the local bounds `A * Q ^ c v (k v)` over the places of `S` is
`A ^ (d + |S₀|) * Q ^ weightAt`. -/
theorem prod_mul_rpow_eq_mul_rpow_weightAt {Q : ℝ} (hQ : 0 < Q) (A : ℝ)
    (k : AbsoluteValue K ℝ → ι) :
    (∏ w : InfinitePlace K, (A * Q ^ c w.1 (k w.1)) ^ w.mult)
      * ∏ w ∈ S₀, (A * Q ^ c w.1 (k w.1)) ^ (fun _ ↦ 1 : FinitePlace K → ℕ) w
      = A ^ (Height.totalWeight K + #S₀) * Q ^ weightAt S₀ c k := by
  rw [prod_mul_rpow_pow hQ univ (fun w : InfinitePlace K ↦ c w.1 (k w.1)) (fun w ↦ w.mult),
    prod_mul_rpow_pow hQ S₀ (fun w : FinitePlace K ↦ c w.1 (k w.1)) (fun _ ↦ 1),
    mul_mul_mul_comm, ← pow_add, ← Real.rpow_add hQ]
  refine congrArg₂ _ (congrArg _ ?_) (congrArg _ ?_)
  · rw [← NumberField.totalWeight_eq_sum_mult K, Finset.sum_const, smul_eq_mul, mul_one]
  · rw [weightAt]
    simp only [Nat.cast_one, mul_one]
    exact congrArg₂ _ (Finset.sum_congr rfl fun w _ ↦ by ring) rfl

omit [Fintype ι] in
/-- **The product formula against the bounds at the places of `S`, with a height.** If a nonzero
element of `K` is at most `A * ‖ζ‖_v * Q ^ c v (k v)` at each place of `S` and at most `‖ζ‖_v`
at the other finite places, for a nonzero tuple `ζ` with `‖ζ‖_v = max_i v (ζ i)`, then `1` is at
most `A` to the number of places times `H(ζ)` times `Q` to the weight along `k`. -/
theorem one_le_mul_mulHeight_rpow_weightAt {κ : Type*} [Finite κ] {Q : ℝ} (hQ : 1 ≤ Q) {D : K}
    (hD : D ≠ 0) {A : ℝ} (hA : 1 ≤ A) {ζ : κ → K} (hζ : ζ ≠ 0) {k : AbsoluteValue K ℝ → ι}
    (hI : ∀ w : InfinitePlace K, w D ≤ A * (⨆ i, w (ζ i)) * Q ^ c w.1 (k w.1))
    (hF : ∀ w ∈ S₀, w D ≤ A * (⨆ i, w (ζ i)) * Q ^ c w.1 (k w.1))
    (hO : ∀ w : FinitePlace K, w ∉ S₀ → w D ≤ ⨆ i, w (ζ i)) :
    (1 : ℝ) ≤ A ^ (Height.totalWeight K + #S₀) * Height.mulHeight ζ * Q ^ weightAt S₀ c k := by
  classical
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hnn : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) ≤ ⨆ i, v (ζ i) :=
    fun v ↦ Real.iSup_nonneg fun i ↦ v.nonneg _
  set g : FinitePlace K → ℝ := fun w ↦ if w ∈ S₀ then A * Q ^ c w.1 (k w.1) else 1 with hg
  have hgsub : Function.mulSupport g ⊆ (S₀ : Set (FinitePlace K)) := fun w hw ↦ by
    by_contra h
    exact hw (by simp only [g, ite_eq_right_iff]; exact fun h' ↦ absurd h' h)
  have hgsupp : g.HasFiniteMulSupport := S₀.finite_toSet.subset hgsub
  have hζsupp := FinitePlace.hasFiniteMulSupport_iSup_wedge hζ
  have hfin : ∀ w : FinitePlace K, w D ≤ g w * ⨆ i, w (ζ i) := fun w ↦ by
    by_cases hw : w ∈ S₀
    · simp only [g, hw, ↓reduceIte]
      exact (hF w hw).trans_eq (mul_right_comm _ _ _)
    · simp only [g, hw, ↓reduceIte, one_mul]
      exact hO w hw
  have hpf := NumberField.prod_abs_eq_one hD
  have h1 : (∏ w : InfinitePlace K, w D ^ w.mult)
      ≤ ∏ w : InfinitePlace K, ((A * Q ^ c w.1 (k w.1)) * ⨆ i, w (ζ i)) ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (w.1.nonneg _) _)
      fun w _ ↦ pow_le_pow_left₀ (w.1.nonneg _) ((hI w).trans_eq (mul_right_comm _ _ _)) _
  have h2 : (∏ᶠ w : FinitePlace K, w D) ≤ (∏ᶠ w, g w) * ∏ᶠ w : FinitePlace K, ⨆ i, w (ζ i) := by
    rw [← finprod_mul_distrib hgsupp hζsupp]
    exact finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport hD) (fun w ↦ w.1.nonneg _)
      ((hgsupp.union hζsupp).subset (Function.mulSupport_mul _ _)) hfin
  have hgS : ∏ᶠ w, g w
      = ∏ w ∈ S₀, (A * Q ^ c w.1 (k w.1)) ^ (fun _ ↦ 1 : FinitePlace K → ℕ) w := by
    rw [finprod_eq_prod_of_mulSupport_subset g hgsub]
    exact Finset.prod_congr rfl fun w hw ↦ by simp [g, hw]
  have hsplit : ∏ w : InfinitePlace K, ((A * Q ^ c w.1 (k w.1)) * ⨆ i, w (ζ i)) ^ w.mult
      = (∏ w : InfinitePlace K, (A * Q ^ c w.1 (k w.1)) ^ w.mult)
        * ∏ w : InfinitePlace K, (⨆ i, w (ζ i)) ^ w.mult := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ ↦ mul_pow _ _ _
  have hpos : (0 : ℝ) ≤ ∏ w : InfinitePlace K, ((A * Q ^ c w.1 (k w.1)) * ⨆ i, w (ζ i)) ^ w.mult :=
    Finset.prod_nonneg fun w _ ↦ pow_nonneg (mul_nonneg (by positivity) (hnn w.1)) _
  have h3 := mul_le_mul h1 h2 (finprod_nonneg fun w ↦ w.1.nonneg _) hpos
  rw [hpf, hsplit, hgS] at h3
  rw [NumberField.mulHeight_eq hζ, mul_right_comm,
    ← prod_mul_rpow_eq_mul_rpow_weightAt hQ0 A k]
  refine h3.trans (le_of_eq ?_)
  ring

variable {n : ℕ} [LinearOrder ι]

omit [NumberField K] in
/-- **The normal vector of a hyperplane is supported by the pattern of the forms.** If `V` is
spanned by `y`, has normal vector `ζ` and `l` is an independent system of forms, then `ζ` lies in
the span of the coefficient vectors of the forms `l i` for which the transformed Plücker
coordinate omitting `i` does not vanish. -/
theorem mem_span_vec_of_normal {V : Submodule K (ι → K)} {y : Fin n → ι → K}
    (hyli : LinearIndependent K y) (hyspan : Submodule.span K (Set.range y) = V)
    (hlk : 1 + n = Fintype.card ι) {ζ : ι → K} (hker : ∀ x, x ∈ V ↔ ζ ⬝ᵥ x = 0)
    {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l) (T : Finset ι)
    (hT : ∀ i, i ∈ T ↔
      plucker n (fun j i' ↦ l i' (y j)) (Set.powersetCard.omitOne hlk i) ≠ 0) :
    ζ ∈ Submodule.span K (Set.range fun i : {i : ι // i ∈ T} ↦ (l i.1).vec) := by
  classical
  have hinj : Function.Injective (LinearMap.pi l) := by
    obtain ⟨e, he⟩ := LinearMap.exists_inverse_forms hl
    exact fun x x' hx ↦ funext fun i ↦ by
      rw [← he x i, ← he x' i]
      exact congrArg (e i) hx
  have hy'li : LinearIndependent K (fun j i' ↦ l i' (y j)) := by
    have : (fun j ↦ (fun i' ↦ l i' (y j))) = (LinearMap.pi l) ∘ y := rfl
    rw [this]
    exact hyli.map' (LinearMap.pi l) (LinearMap.ker_eq_bot.mpr hinj)
  obtain ⟨d, hd0, hdker, hdsupp⟩ := Submodule.exists_normal hy'li rfl hlk
  set ζ' : ι → K := ∑ i, d i • (l i).vec with hζ'def
  have hζ'dot : ∀ x : ι → K, ζ' ⬝ᵥ x = d ⬝ᵥ (LinearMap.pi l x) := by
    intro x
    rw [hζ'def, _root_.sum_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_dotProduct, smul_eq_mul, Module.Dual.vec_dotProduct]
      rfl
  have hmapV : Submodule.span K (Set.range (fun j i' ↦ l i' (y j) : Fin n → ι → K))
      = Submodule.map (LinearMap.pi l) V := by
    rw [← hyspan, ← Submodule.span_image, ← Set.range_comp]
    rfl
  have hker' : ∀ x : ι → K, ζ' ⬝ᵥ x = 0 ↔ x ∈ V := by
    intro x
    rw [hζ'dot, ← hdker, hmapV]
    constructor
    · rintro ⟨z, hz, hzx⟩
      rwa [hinj hzx] at hz
    · exact fun hx ↦ ⟨x, hx, rfl⟩
  have hζ'0 : ζ' ≠ 0 := by
    intro h
    have hV : V = ⊤ := by
      refine eq_top_iff.mpr fun x _ ↦ (hker' x).mp ?_
      rw [h]
      simp
    have h1 : Module.finrank K V = n := by
      rw [← hyspan]
      exact (finrank_span_eq_card hyli).trans (Fintype.card_fin n)
    rw [hV, finrank_top, finrank_fintype_fun_eq_card] at h1
    omega
  obtain ⟨μ, hμ⟩ := exists_smul_eq_of_forall_dotProduct_eq_zero hζ'0
    fun x hx ↦ (hker x).mp ((hker' x).mp hx)
  refine (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨fun i ↦ μ * d i.1, ?_⟩
  rw [hμ, hζ'def, Finset.smul_sum]
  rw [Finset.sum_coe_sort T (fun i ↦ (μ * d i) • (l i).vec)]
  refine (Finset.sum_subset (Finset.subset_univ T) fun i _ hi ↦ ?_).trans
    (Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul])
  rw [(hdsupp i).mp (not_not.mp (fun hc ↦ hi ((hT i).mpr hc))), mul_zero, zero_smul]

variable [Nonempty ι] {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}

/-- The subspace of vectors carried by a pattern: at each place of `S`, the span of the
coefficient vectors of the forms indexed by the pattern. -/
def patternSpace (S₀ : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (p : (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ S₀} → Finset ι)) :
    Submodule K (ι → K) :=
  (⨅ w : InfinitePlace K,
      Submodule.span K (Set.range fun i : {i : ι // i ∈ p.1 w} ↦ (L w.1 i.1).vec))
    ⊓ ⨅ w : {w : FinitePlace K // w ∈ S₀},
      Submodule.span K (Set.range fun i : {i : ι // i ∈ p.2 w} ↦ (L w.1.1 i.1).vec)

omit [NumberField K] [Nonempty ι] in
/-- **A vector in the span of some of the forms is bounded by those forms and its own size.**
If `ζ` is a combination of the coefficient vectors of the forms `l i`, `i ∈ T`, and these forms are
at most `b` at `x`, then `v (ζ ⬝ x) ≤ #ι · invFormBound v l · max_k v (ζ k) · b`. -/
theorem apply_dotProduct_le_of_mem_span_vec (v : AbsoluteValue K ℝ) {l : ι → Dual K (ι → K)}
    (hl : LinearIndependent K l) (T : Finset ι) {ζ : ι → K}
    (hζ : ζ ∈ Submodule.span K (Set.range fun i : {i : ι // i ∈ T} ↦ (l i.1).vec)) (x : ι → K)
    {b : ℝ} (hb : 0 ≤ b) (hx : ∀ i ∈ T, v (l i x) ≤ b) :
    v (ζ ⬝ᵥ x) ≤ Fintype.card ι * invFormBound v l * (⨆ k, v (ζ k)) * b := by
  classical
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hζ
  set β' : ι → K := fun i ↦ if h : i ∈ T then β ⟨i, h⟩ else 0 with hβ'
  refine apply_dotProduct_le_of_forall_eq_sum v hl (T := T) (β := β')
    (fun i hi ↦ by simp [β', hi]) (fun x' ↦ ?_) x hb hx
  rw [← hβ, _root_.sum_dotProduct]
  have h1 : ∑ i : {i : ι // i ∈ T}, (β i • (l i.1).vec) ⬝ᵥ x' = ∑ i ∈ T, β' i * l i x' := by
    rw [← Finset.sum_coe_sort T (fun i ↦ β' i * l i x')]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_dotProduct, smul_eq_mul, Module.Dual.vec_dotProduct]
      simp [β', i.2]
  rw [h1]
  exact Finset.sum_subset (Finset.subset_univ T) fun i _ hi ↦ by simp [β', hi]

variable (S₀ L) in
/-- **The least height of a nonzero vector of a pattern space**, or `0` if there is none. -/
def patternHeight
    (p : (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ S₀} → Finset ι)) : ℝ :=
  sInf ((fun ζ ↦ Height.mulHeight ζ) '' {ζ | ζ ∈ patternSpace S₀ L p ∧ ζ ≠ 0})

variable (S₀ L) in
open scoped Classical in
/-- **The bound on the heights of the chosen pattern vectors**: the sum over all patterns of
`max 1 (patternHeight p)`. -/
def patternHeightBound : ℝ :=
  ∑ p : (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ S₀} → Finset ι),
    max 1 (patternHeight S₀ L p)

variable (S₀ L) in
/-- **The constant of the pattern vectors**: `#ι (1 + ∑_{v ∈ S} invFormBound v (L v))`. -/
def patternConst : ℝ :=
  Fintype.card ι * (1 + ∑ w : InfinitePlace K, invFormBound w.1 (L w.1)
    + ∑ w : {w : FinitePlace K // w ∈ S₀}, invFormBound w.1.1 (L w.1.1))

omit [Nonempty ι] in
open scoped Classical in
/-- **A pattern space that is not zero holds a nonzero vector of height at most twice the
least.** -/
theorem exists_mem_patternSpace_mulHeight_le
    (p : (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ S₀} → Finset ι))
    (h : ∃ ξ ∈ patternSpace S₀ L p, ξ ≠ 0) :
    ∃ ζ ∈ patternSpace S₀ L p, ζ ≠ 0 ∧ Height.mulHeight ζ ≤ 2 * patternHeightBound S₀ L := by
  classical
  set U : Set ℝ := (fun ζ ↦ Height.mulHeight ζ) '' {ζ | ζ ∈ patternSpace S₀ L p ∧ ζ ≠ 0}
  have hUne : U.Nonempty := by
    obtain ⟨ξ, hξ, hξ0⟩ := h
    exact ⟨_, ξ, ⟨hξ, hξ0⟩, rfl⟩
  have hinf1 : 1 ≤ patternHeight S₀ L p :=
    le_csInf hUne (by rintro _ ⟨ζ, -, rfl⟩; exact Height.one_le_mulHeight _)
  obtain ⟨_, ⟨ζ, ⟨hζ, hζ0⟩, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt hUne (lt_two_mul_self (by linarith) : patternHeight S₀ L p < _)
  refine ⟨ζ, hζ, hζ0, hlt.le.trans ?_⟩
  have hle : max 1 (patternHeight S₀ L p) ≤ patternHeightBound S₀ L :=
    Finset.single_le_sum (f := fun p ↦ max 1 (patternHeight S₀ L p))
      (fun p _ ↦ zero_le_one.trans (le_max_left _ _)) (Finset.mem_univ p)
  linarith [le_max_right 1 (patternHeight S₀ L p)]

/-- **The exceptional subspaces** (Bombieri–Gubler, Lemma 7.5.21). There is a finite set of
subspaces, depending only on the forms and on `S`, and a constant `C₄`, such that whenever the
weight of the exponents along the largest surviving index at each place is below `-ε/4` and
`log Q ≥ C₄ / ε`, the span of a basis of the domain is one of them. -/
theorem exists_finite_forall_mem_of_weightAt_lt {n : ℕ} (hlk : 1 + n = Fintype.card ι)
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ S₀, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (𝒲 : Set (Submodule K (ι → K))) (C₄ : ℝ), 𝒲.Finite ∧
      𝒲.ncard ≤ 1 ∧
      C₄ = 4 * ((Height.totalWeight K + #S₀ : ℕ) * Real.log (patternConst S₀ L)
        + Real.log (2 * patternHeightBound S₀ L)) + 1 ∧
      ∀ Q : ℝ, 1 ≤ Q → C₄ / ε ≤ Real.log Q →
      ∀ y : Fin n → ι → K, LinearIndependent K y →
        (∀ j, y j ∈ approxDomain S₀ L c Q) →
        ∀ k : AbsoluteValue K ℝ → ι,
          (∀ (w : InfinitePlace K) (i : ι),
             plucker n (fun j i' ↦ L w.1 i' (y j)) (Set.powersetCard.omitOne hlk i) ≠ 0 →
             c w.1 i ≤ c w.1 (k w.1)) →
          (∀ w ∈ S₀, ∀ i : ι,
             plucker n (fun j i' ↦ L w.1 i' (y j)) (Set.powersetCard.omitOne hlk i) ≠ 0 →
             c w.1 i ≤ c w.1 (k w.1)) →
          weightAt S₀ c k < -ε / 4 →
          Submodule.span K (Set.range y) ∈ 𝒲 := by
  classical
  have hchoice : ∀ p : (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ S₀} → Finset ι),
      ∃ ζ : ι → K, (∃ ξ ∈ patternSpace S₀ L p, ξ ≠ 0) →
        ζ ∈ patternSpace S₀ L p ∧ ζ ≠ 0 ∧ Height.mulHeight ζ ≤ 2 * patternHeightBound S₀ L := by
    intro p
    by_cases h : ∃ ξ ∈ patternSpace S₀ L p, ξ ≠ 0
    · obtain ⟨ζ, hζ, hζ0, hH⟩ := exists_mem_patternSpace_mulHeight_le p h
      exact ⟨ζ, fun _ ↦ ⟨hζ, hζ0, hH⟩⟩
    · exact ⟨0, fun hc ↦ absurd hc h⟩
  choose ζ hdata using hchoice
  set m : ℕ := Height.totalWeight K + #S₀ with hm
  set A := patternConst S₀ L with hAdef
  set HB := patternHeightBound S₀ L with hHB
  have hIFB : ∀ v : AbsoluteValue K ℝ, LinearIndependent K (L v) → 0 ≤ invFormBound v (L v) :=
    fun v _ ↦ by rw [invFormBound]; positivity
  have hsumI : 0 ≤ ∑ w : InfinitePlace K, invFormBound w.1 (L w.1) :=
    Finset.sum_nonneg fun w _ ↦ hIFB _ (hLinf w)
  have hsumF : 0 ≤ ∑ w : {w : FinitePlace K // w ∈ S₀}, invFormBound w.1.1 (L w.1.1) :=
    Finset.sum_nonneg fun w _ ↦ hIFB _ (hLfin w.1 w.2)
  have hN1 : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero
  have hA1 : 1 ≤ A := by
    rw [hAdef, patternConst]
    nlinarith
  have hAI : ∀ w : InfinitePlace K, Fintype.card ι * invFormBound w.1 (L w.1) ≤ A := by
    intro w
    rw [hAdef, patternConst]
    have := Finset.single_le_sum (f := fun w : InfinitePlace K ↦ invFormBound w.1 (L w.1))
      (fun w _ ↦ hIFB _ (hLinf w)) (Finset.mem_univ w)
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hAF : ∀ w : {w : FinitePlace K // w ∈ S₀},
      Fintype.card ι * invFormBound w.1.1 (L w.1.1) ≤ A := by
    intro w
    rw [hAdef, patternConst]
    have := Finset.single_le_sum
      (f := fun w : {w : FinitePlace K // w ∈ S₀} ↦ invFormBound w.1.1 (L w.1.1))
      (fun w _ ↦ hIFB _ (hLfin w.1 w.2)) (Finset.mem_univ w)
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  -- the pattern of a choice `k` of one index per place: the indices of exponent at most `c v k`
  set pat : (InfinitePlace K → ι) × ({w : FinitePlace K // w ∈ S₀} → ι) →
      (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ S₀} → Finset ι) :=
    fun k ↦ (fun w ↦ univ.filter fun i ↦ c w.1 i ≤ c w.1 (k.1 w),
      fun w ↦ univ.filter fun i ↦ c w.1.1 i ≤ c w.1.1 (k.2 w)) with hpat
  set pat' : (AbsoluteValue K ℝ → ι) →
      (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ S₀} → Finset ι) :=
    fun k ↦ pat (fun w ↦ k w.1, fun w ↦ k w.1.1) with hpat'
  -- the bad choices: weight below `-ε/4` along `k`, and a nonzero vector in the pattern of `k`;
  -- a condition independent of `Q`, so one of them can be fixed in advance
  set B : Set (AbsoluteValue K ℝ → ι) :=
    {k | weightAt S₀ c k < -ε / 4 ∧ ∃ ξ ∈ patternSpace S₀ L (pat' k), ξ ≠ 0} with hBdef
  refine ⟨if hB : B.Nonempty then {LinearMap.ker (Module.piEquiv ι K K (ζ (pat' hB.some)))}
      else ∅, 4 * ((m : ℝ) * Real.log A + Real.log (2 * HB)) + 1, ?_, ?_, rfl, ?_⟩
  · split_ifs
    · exact Set.finite_singleton _
    · exact Set.finite_empty
  · split_ifs
    · rw [Set.ncard_singleton]
    · rw [Set.ncard_empty]; exact zero_le_one
  intro Q hQ hQlarge y hyli hy k hkI hkF hbad
  have hQ0 : (0 : ℝ) < Q := by linarith
  set T : AbsoluteValue K ℝ → Finset ι := fun v ↦
    univ.filter fun i ↦ plucker n (fun j i' ↦ L v i' (y j))
      (Set.powersetCard.omitOne hlk i) ≠ 0 with hT
  set p₀ := pat' k with hp₀
  obtain ⟨ζQ, hζQ0, hζQker, -⟩ := Submodule.exists_normal hyli rfl hlk
  have hmemT : ∀ (v : AbsoluteValue K ℝ) (i : ι), i ∈ T v ↔
      plucker n (fun j i' ↦ L v i' (y j)) (Set.powersetCard.omitOne hlk i) ≠ 0 := by
    intro v i
    rw [hT]
    simp
  -- the support of the normal vector lies in the pattern of `k`
  have hspan : ∀ (v : AbsoluteValue K ℝ), (∀ i, i ∈ T v → c v i ≤ c v (k v)) →
      LinearIndependent K (L v) →
      ζQ ∈ Submodule.span K (Set.range
        fun i : {i : ι // i ∈ univ.filter fun i ↦ c v i ≤ c v (k v)} ↦ (L v i.1).vec) := by
    intro v hkv hv
    refine Submodule.span_mono ?_ (mem_span_vec_of_normal hyli rfl hlk hζQker hv (T v) (hmemT v))
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hkv i.1 i.2⟩⟩, rfl⟩
  have hζQU : ζQ ∈ patternSpace S₀ L p₀ := by
    refine ⟨Submodule.mem_iInf _ |>.mpr fun w ↦ ?_, Submodule.mem_iInf _ |>.mpr fun w ↦ ?_⟩
    · exact hspan w.1 (fun i hi ↦ hkI w i ((hmemT w.1 i).mp hi)) (hLinf w)
    · exact hspan w.1.1 (fun i hi ↦ hkF w.1 w.2 i ((hmemT w.1.1 i).mp hi)) (hLfin w.1 w.2)
  -- `k` is bad, so some bad choice `k₀` was fixed in advance, and its vector kills `y`
  have hB : B.Nonempty := ⟨k, hbad, ζQ, hζQU, hζQ0⟩
  set k₀ := hB.some with hk₀def
  have hk₀ : k₀ ∈ B := hB.some_mem
  set p₁ := pat' k₀ with hp₁
  obtain ⟨hζU, hζ0, hζH⟩ := hdata p₁ hk₀.2
  have hvanish : ∀ j, ζ p₁ ⬝ᵥ y j = 0 := by
    intro j
    by_contra hne
    have hnn : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) ≤ ⨆ i, v (ζ p₁ i) :=
      fun v ↦ Real.iSup_nonneg fun i ↦ v.nonneg _
    have hI : ∀ w : InfinitePlace K,
        w (ζ p₁ ⬝ᵥ y j) ≤ A * (⨆ i, w (ζ p₁ i)) * Q ^ c w.1 (k₀ w.1) := by
      intro w
      refine (apply_dotProduct_le_of_mem_span_vec w.1 (hLinf w) _
        (Submodule.mem_iInf _ |>.mp hζU.1 w) (y j) (b := Q ^ c w.1 (k₀ w.1))
        (Real.rpow_nonneg hQ0.le _)
        fun i hi ↦ ?_).trans ?_
      · exact le_trans ((hy j).1 w i)
          (Real.rpow_le_rpow_of_exponent_le hQ (Finset.mem_filter.1 hi).2)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hAI w) (hnn w.1))
          (Real.rpow_nonneg hQ0.le _)
    have hF : ∀ w ∈ S₀, w (ζ p₁ ⬝ᵥ y j) ≤ A * (⨆ i, w (ζ p₁ i)) * Q ^ c w.1 (k₀ w.1) := by
      intro w hw
      refine (apply_dotProduct_le_of_mem_span_vec w.1 (hLfin w hw) _
        (Submodule.mem_iInf _ |>.mp hζU.2 ⟨w, hw⟩) (y j) (b := Q ^ c w.1 (k₀ w.1))
        (Real.rpow_nonneg hQ0.le _)
        fun i hi ↦ ?_).trans ?_
      · exact le_trans ((hy j).2.1 w hw i)
          (Real.rpow_le_rpow_of_exponent_le hQ (Finset.mem_filter.1 hi).2)
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hAF ⟨w, hw⟩) (hnn w.1)) (Real.rpow_nonneg hQ0.le _)
    have hO : ∀ w : FinitePlace K, w ∉ S₀ → w (ζ p₁ ⬝ᵥ y j) ≤ ⨆ i, w (ζ p₁ i) := by
      intro w hw
      rw [dotProduct]
      refine AbsoluteValue.apply_sum_le_of_le_of_isNonarchimedean (fun a b ↦ w.add_le a b)
        univ _ (hnn w.1) fun i _ ↦ ?_
      rw [map_mul]
      have h1 : w (ζ p₁ i) ≤ ⨆ i, w (ζ p₁ i) := Finite.le_ciSup_of_le i le_rfl
      have hmul := mul_le_mul h1 ((hy j).2.2 w hw i) (w.1.nonneg _) (hnn w.1)
      rwa [mul_one] at hmul
    have hone := one_le_mul_mulHeight_rpow_weightAt (c := c) hQ hne hA1 hζ0 hI hF hO
    have hstep : Q ^ weightAt S₀ c k₀ ≤ Q ^ (-ε / 4) :=
      Real.rpow_le_rpow_of_exponent_le hQ hk₀.1.le
    have hApos : (0 : ℝ) < A ^ m := pow_pos (by linarith) _
    have hH1 : (1 : ℝ) ≤ Height.mulHeight (ζ p₁) := Height.one_le_mulHeight _
    have hHB : (0 : ℝ) < 2 * HB := by linarith
    have h2 : (1 : ℝ) ≤ A ^ m * (2 * HB) * Q ^ (-ε / 4) :=
      le_trans hone (mul_le_mul (mul_le_mul_of_nonneg_left hζH hApos.le) hstep
        (Real.rpow_nonneg hQ0.le _) (mul_nonneg hApos.le hHB.le))
    have h3 : Q ^ (ε / 4) ≤ A ^ m * (2 * HB) := by
      rw [show (-ε / 4 : ℝ) = -(ε / 4) by ring, Real.rpow_neg hQ0.le] at h2
      have hp : (0 : ℝ) < Q ^ (ε / 4) := Real.rpow_pos_of_pos hQ0 _
      have hmul := mul_le_mul_of_nonneg_right h2 hp.le
      rwa [one_mul, mul_assoc, inv_mul_cancel₀ hp.ne', mul_one] at hmul
    have h4 : (ε / 4) * Real.log Q ≤ (m : ℝ) * Real.log A + Real.log (2 * HB) := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hQ0 (ε / 4)) h3
      rwa [Real.log_rpow hQ0, Real.log_mul hApos.ne' hHB.ne', Real.log_pow] at this
    have h5 : (4 * ((m : ℝ) * Real.log A + Real.log (2 * HB)) + 1) / ε ≤ Real.log Q := hQlarge
    rw [div_le_iff₀ hε] at h5
    nlinarith
  have hVrank : Module.finrank K (Submodule.span K (Set.range y)) = n :=
    (finrank_span_eq_card hyli).trans (Fintype.card_fin n)
  have hle : Submodule.span K (Set.range y) ≤ LinearMap.ker (Module.piEquiv ι K K (ζ p₁)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul]
    have := hvanish j
    rw [dotProduct_comm] at this
    simpa [dotProduct] using this
  have hlt : Module.finrank K (LinearMap.ker (Module.piEquiv ι K K (ζ p₁))) < Fintype.card ι := by
    have hne : Module.piEquiv ι K K (ζ p₁) ≠ 0 := by
      simpa using (Module.piEquiv ι K K).map_eq_zero_iff.not.mpr hζ0
    have := Submodule.finrank_lt (K := K) (V := ι → K)
      (s := LinearMap.ker (Module.piEquiv ι K K (ζ p₁))) (by rwa [Ne, LinearMap.ker_eq_top])
    rwa [finrank_fintype_fun_eq_card] at this
  have heq := Submodule.eq_of_le_of_finrank_le hle (by rw [hVrank]; omega)
  simp only [hB, ↓reduceDIte, Set.mem_singleton_iff]
  exact heq

omit [NumberField K] [Nonempty ι] in
/-- Every `n`-subset of an `(n+1)`-element index type omits exactly one index. -/
theorem _root_.Set.powersetCard.omitOne_surjective {n : ℕ} (hlk : 1 + n = Fintype.card ι) :
    Function.Surjective (Set.powersetCard.omitOne (ι := ι) hlk) := fun s ↦
  ⟨Set.powersetCard.ofSingleton.symm (Set.powersetCard.compl hlk s), by
    rw [Set.powersetCard.omitOne, Equiv.apply_symm_apply, Equiv.symm_apply_apply]⟩

/-- **The height of `V(Q)` and the exceptional subspaces** (Bombieri–Gubler, Lemma 7.5.21). For
exponents of weight at most `-ε/2` there are a finite set `𝒲` of subspaces and constants `C₄`,
`C₅`, `C₆`, all independent of `Q`, such that for every level `Q` with `log Q ≥ C₄ / ε` at which
the approximation domain has rank `n`, either its span is one of the exceptional subspaces or its
height is between a positive multiple of `ε log Q` and a multiple of `log Q`. -/
theorem exists_finite_forall_logHeight_approxSpan {n : ℕ} (hlk : 1 + n = Fintype.card ι)
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ S₀, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) (hweight : approxWeight S₀ c ≤ -ε / 2) :
    ∃ (𝒲 : Set (Submodule K (ι → K))) (C₄ C₅ C₆ : ℝ), 𝒲.Finite ∧
      𝒲.ncard ≤ 1 ∧
      C₄ = 4 * ((Height.totalWeight K + #S₀ : ℕ) * Real.log (patternConst S₀ L)
        + Real.log (2 * patternHeightBound S₀ L)) + 1 ∧
      C₅ = |((Fintype.card (InfinitePlace K) + #S₀ : ℕ) : ℝ) * Real.log (normalKappa n S₀ L)⁻¹
        + (Height.totalWeight K : ℝ) * Real.log n.factorial| ∧
      ∀ Q : ℝ, 1 ≤ Q → C₄ / ε ≤ Real.log Q →
        Module.finrank K (approxSpan S₀ L c Q) = n →
          approxSpan S₀ L c Q ∈ 𝒲 ∨
            (ε * Real.log Q / (4 * (Fintype.card (InfinitePlace K) + #S₀ : ℕ))
                  - C₅ ≤ (approxSpan S₀ L c Q).logHeight ∧
              (approxSpan S₀ L c Q).logHeight
                ≤ (n : ℝ) * (∑ w : InfinitePlace K, (w.mult : ℝ) * cMax c w.1
                    + ∑ w ∈ S₀, cMax c w.1) * Real.log Q + C₆) := by
  classical
  obtain ⟨𝒲, C₄, h𝒲fin, h𝒲card, hC₄eq, hexc⟩ :=
    exists_finite_forall_mem_of_weightAt_lt (c := c) hlk hLinf hLfin hε
  obtain ⟨C₆, hC₆1, hC₆⟩ := exists_one_le_forall_mulHeight_plucker_le (c := c) hLinf hLfin
  obtain ⟨κ, hκ0, hκeq, hκ⟩ := exists_pos_forall_prod_le (c := c) hlk hLinf hLfin
  set NS : ℕ := Fintype.card (InfinitePlace K) + #S₀ with hNS
  have hNS1 : 1 ≤ NS := by
    have : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
    omega
  refine ⟨𝒲, C₄, |(NS : ℝ) * Real.log κ⁻¹
      + (Height.totalWeight K : ℝ) * Real.log n.factorial|, Real.log C₆, h𝒲fin, h𝒲card, hC₄eq,
      by rw [hκeq], ?_⟩
  intro Q hQ hQlarge hrank
  have hQ0 : (0 : ℝ) < Q := by linarith
  obtain ⟨y, hymem, hyli, hyspan⟩ :=
    Submodule.exists_linearIndependent_fin (s := approxDomain S₀ L c Q) (n := n) hrank
  have hVeq : Submodule.span K (Set.range y) = approxSpan S₀ L c Q := hyspan
  have hHeq : (approxSpan S₀ L c Q).logHeight = Real.log (Height.mulHeight (plucker n y)) := by
    rw [← hVeq, Submodule.logHeight_eq_log_mulHeight, Submodule.mulHeight_span_range hyli]
  set H := Height.mulHeight (plucker n y) with hHdef
  have hH1 : 1 ≤ H := Height.one_le_mulHeight _
  have hH0 : (0 : ℝ) < H := by linarith
  -- the upper bound
  have hupper : (approxSpan S₀ L c Q).logHeight
      ≤ (n : ℝ) * (∑ w : InfinitePlace K, (w.mult : ℝ) * cMax c w.1
          + ∑ w ∈ S₀, cMax c w.1) * Real.log Q + Real.log C₆ := by
    rw [hHeq]
    refine le_trans (Real.log_le_log hH0 (hC₆ Q hQ y hyli hymem)) (le_of_eq ?_)
    rw [Real.log_mul (by linarith) (by positivity), Real.log_rpow hQ0]
    ring
  -- the pattern and the maximizing index at each place
  set T : AbsoluteValue K ℝ → Finset ι := fun v ↦
    univ.filter fun i ↦ plucker n (fun j i' ↦ L v i' (y j))
      (Set.powersetCard.omitOne hlk i) ≠ 0 with hT
  have hmemT : ∀ (v : AbsoluteValue K ℝ) (i : ι), i ∈ T v ↔
      plucker n (fun j i' ↦ L v i' (y j)) (Set.powersetCard.omitOne hlk i) ≠ 0 := by
    intro v i
    rw [hT]
    simp
  have hTne : ∀ v : AbsoluteValue K ℝ, LinearIndependent K (L v) → (T v).Nonempty := by
    intro v hv
    obtain ⟨e, he⟩ := LinearMap.exists_inverse_forms hv
    have hinj : Function.Injective (LinearMap.pi (L v)) := fun x x' hx ↦
      funext fun i ↦ by rw [← he x i, ← he x' i]; exact congrArg (e i) hx
    have hy'li : LinearIndependent K (fun j i' ↦ L v i' (y j)) := by
      have hcomp : (fun j ↦ (fun i' ↦ L v i' (y j))) = (LinearMap.pi (L v)) ∘ y := rfl
      rw [hcomp]
      exact hyli.map' (LinearMap.pi (L v)) (LinearMap.ker_eq_bot.mpr hinj)
    obtain ⟨s, hs⟩ := Function.ne_iff.mp (plucker_ne_zero hy'li)
    obtain ⟨i, rfl⟩ := Set.powersetCard.omitOne_surjective hlk s
    exact ⟨i, (hmemT v i).mpr (by simpa using hs)⟩
  have hex : ∀ v : AbsoluteValue K ℝ, ∃ i : ι,
      ((T v).Nonempty → i ∈ T v) ∧ ∀ i' ∈ T v, c v i' ≤ c v i := by
    intro v
    by_cases h : (T v).Nonempty
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (T v) (c v) h
      exact ⟨i, fun _ ↦ hi, hmax⟩
    · exact ⟨Classical.ofNonempty, fun hc ↦ absurd hc h, fun i' hi' ↦ absurd ⟨i', hi'⟩ h⟩
  choose k hkmem hkmax using hex
  rcases lt_or_ge (weightAt S₀ c k) (-ε / 4) with hbad | hgood
  · exact Or.inl (hVeq ▸ hexc Q hQ hQlarge y hyli hymem k
      (fun w i hi ↦ hkmax w.1 i ((hmemT w.1 i).mpr hi))
      (fun w _ i hi ↦ hkmax w.1 i ((hmemT w.1 i).mpr hi)) hbad)
  · refine Or.inr ⟨?_, hupper⟩
    have hsI : ∀ w : InfinitePlace K,
        plucker n (fun j i ↦ L w.1 i (y j)) (Set.powersetCard.omitOne hlk (k w.1)) ≠ 0 :=
      fun w ↦ (hmemT w.1 (k w.1)).mp (hkmem w.1 (hTne w.1 (hLinf w)))
    have hsF : ∀ w ∈ S₀,
        plucker n (fun j i ↦ L w.1 i (y j)) (Set.powersetCard.omitOne hlk (k w.1)) ≠ 0 :=
      fun w hw ↦ (hmemT w.1 (k w.1)).mp (hkmem w.1 (hTne w.1 (hLfin w hw)))
    have hlow := hκ y hyli hymem (fun v ↦ Set.powersetCard.omitOne hlk (k v)) hsI hsF
    have hup := prod_apply_plucker_pi_le (c := c) hlk hQ hymem k
    have hchain : κ ^ NS * H
        ≤ H ^ NS * ((n.factorial : ℝ) ^ Height.totalWeight K * Q ^ (-ε / 4)) := by
      refine le_trans hlow (mul_le_mul_of_nonneg_left (le_trans hup ?_) (pow_nonneg hH0.le _))
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ ?_) (by positivity)
      linarith
    have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
    have hlog := Real.log_le_log (by positivity) hchain
    rw [Real.log_mul (by positivity) (by linarith), Real.log_pow,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_rpow hQ0] at hlog
    have hLH : (0 : ℝ) ≤ Real.log H := Real.log_nonneg hH1
    have hLn : (0 : ℝ) ≤ Real.log (n.factorial : ℝ) := Real.log_nonneg hfac
    have hNSr : (1 : ℝ) ≤ (NS : ℝ) := by exact_mod_cast hNS1
    set C₅ := |(NS : ℝ) * Real.log κ⁻¹
      + (Height.totalWeight K : ℝ) * Real.log n.factorial| with hC₅def
    have hC₅ : (NS : ℝ) * (-Real.log κ)
        + (Height.totalWeight K : ℝ) * Real.log n.factorial ≤ C₅ := by
      rw [hC₅def, ← Real.log_inv κ]
      exact le_abs_self _
    have hC₅0 : (0 : ℝ) ≤ C₅ := abs_nonneg _
    have hkey : (0 : ℝ) ≤ C₅ * ((NS : ℝ) - 1) := mul_nonneg hC₅0 (by linarith)
    rw [hHeq, div_sub' (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [hlog, hLH, hLn, hNSr, hC₅, hC₅0, hkey]

end NumberField

end
end
end Upstream112
