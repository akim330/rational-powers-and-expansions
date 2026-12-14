import Proofs.NumberTheory.SubspaceTheorem
import Mathlib.NumberTheory.NumberField.Completion.Ramification
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.NumberTheory.NumberField.ProductFormula

/-!
Adapted for Lean 4.36 from rwst/Subspace-Theorems at commit
30cdebcd87e4d990b3f08e1b3828b3bda7883c06. See Subspace-LICENSE.txt.
The original copyright and authorship are recorded at each source
boundary. The port reuses the local qualitative development, groups
imports and encloses the source files in individual Lean sections.
-/

-- Upstream file DiophantineApproximation/LocalExtension.lean
section IntervalSource0
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.



/-!
# The local extension formula

Let `F / K` be an extension of number fields and `v` a place of `K`. The places of `F` above `v`
carry the degree `[F : K]` between them, and the formula that says so is *local*: for `y` in the
base field,

```text
∏ 𝔚 above 𝔳, 𝔚 y ^ 𝔚.mult = (𝔳 y ^ 𝔳.mult) ^ [F : K]   (infinite places)
∏ 𝔚 above 𝔳, 𝔚 y          = 𝔳 y ^ [F : K]              (finite places)
```

Both are the multiplicative reading of an additive identity Mathlib already has:
`Ideal.sum_ramification_inertia_eq_finrank` at a finite place and
`NumberField.InfinitePlace.sum_inertiaDeg_eq_finrank` at an infinite one. Mathlib states neither
multiplicatively, and its per-place finite formula is stated for prime ideals rather than for
places, with a TODO asking for the restatement; that restatement is
`NumberField.FinitePlace.apply_algebraMap` below.

⚠ **`NumberField.InfinitePlace.inertiaDeg` is the local degree, not the residue degree.** It is
`[F_w : K_v]`, which is `1` or `2`; at a finite place `Ideal.inertiaDeg` is the residue degree `f`
alone and the local degree is `e f`. The quantity the two halves share is the **local degree**,
called `NumberField.FinitePlace.localDegree` here and read off Mathlib on the infinite side. The
two sums are then the same statement: local degrees above `v` add up to `[F : K]`.

⚠ **`NumberField.FinitePlace.LiesOver` is not `AbsoluteValue.LiesOver`.** A finite place of `F`
lies over a finite place of `K` when the *primes* do; it restricts to `v` on the nose only when
its local degree `e f` is `1`. That is `liesOver_val_iff_localDegree_eq_one`, and it is the
reason Layer 0.1 classifies the absolute values over `v` as roots of finite places. At the
infinite places there is no such gap: Mathlib's `InfinitePlace.LiesOver` *is* the restriction
condition, and the exponent there lives in `mult`, not in the place.

## Main results

* `NumberField.FinitePlace.prod_apply_algebraMap` and
  `NumberField.InfinitePlace.prod_apply_algebraMap_pow_mult`: the milestone, both halves.
* `NumberField.FinitePlace.sum_localDegree` and `NumberField.InfinitePlace.sum_mult`: the additive
  identities they rest on, `∑ e f = [F : K]` and `∑ mult 𝔚 = mult 𝔳 * [F : K]`.
* `NumberField.FinitePlace.apply_algebraMap`: the per-place local extension formula at a finite
  place, `𝔚 y = 𝔳 y ^ (e f)`, which is Mathlib's
  `FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap` restated for places as its own TODO
  asks.
* `NumberField.FinitePlace.LiesOver`, `localDegree`, `placesOver`, `placesOverFinset` and
  `liesOver_val_iff_localDegree_eq_one`: the ramification vocabulary for finite places that
  Mathlib lacks, on the scale this layer needs.
* `NumberField.FinitePlace.nonempty_placesOver`, `finite_placesOver` and their infinite
  counterparts: the index set of the products is finite and nonempty.

## Implementation notes

⚠ **Mathlib has ramification theory for infinite places and none for finite ones.**
`InfinitePlace` carries `LiesOver`, `comap`, `IsUnramified`, `placesOver`, a local degree and the
count `sum_inertiaDeg_eq_finrank`; `FinitePlace` carries none of it. So the infinite half here is
three lines — `mult w = mult v * [F_w : K_v]` is `InfinitePlace.mult_mul_finrank` — and the work
on the finite side is the vocabulary: `LiesOver`, `localDegree`, `placesOver`, its finiteness and
nonemptiness, and the transfer of Mathlib's sum over `Ideal.primesOver` to a sum over places.

The `mult v` on the right of the infinite formula is what makes one statement out of two. Above a
*complex* `v` no place is ramified — ramified means complex over real — so every multiplicity
upstairs is `2` and the bare count is the degree; above a real `v` the multiplicities are mixed.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Corollary 1.3.2.

This is the second half of Layer 0.2 of the `DiophantineApproximation` roadmap.
-/



open IsDedekindDomain NumberField Module

namespace NumberField.FinitePlace

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

/-- A finite place of `F` **lies over** a finite place of `K` when its prime lies over the prime
of `v`. -/
protected abbrev LiesOver (w : FinitePlace F) (v : FinitePlace K) : Prop :=
  w.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal

variable (K) in
/-- The local degree `e f` of a finite place of `F` over the base field `K`. -/
noncomputable def localDegree (w : FinitePlace F) : ℕ :=
  w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) * w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K)

theorem localDegree_pos (w : FinitePlace F) : 0 < w.localDegree K :=
  Nat.mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 K))
    (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 K))

/-- **The local extension formula at a finite place.** -/
theorem apply_algebraMap (w : FinitePlace F) (v : FinitePlace K) [w.LiesOver v] (y : K) :
    w (algebraMap K F y) = v y ^ w.localDegree K := by
  conv_lhs => rw [← w.mk_maximalIdeal]
  rw [FinitePlace.mk_algebraMap v.maximalIdeal w.maximalIdeal y, v.mk_maximalIdeal]
  rfl

variable (F) in
/-- The finite places of `F` that lie above a finite place of `K`. -/
def placesOver (v : FinitePlace K) : Set (FinitePlace F) := {w | w.LiesOver v}

theorem mem_placesOver {v : FinitePlace K} {w : FinitePlace F} :
    w ∈ placesOver F v ↔ w.LiesOver v := Iff.rfl

variable (F) in
/-- Only finitely many finite places of `F` lie above a finite place of `K`. -/
theorem finite_placesOver (v : FinitePlace K) : (placesOver F v).Finite := by
  refine Set.Finite.subset
    ((Algebra.QuasiFinite.finite_primesOver (S := 𝓞 F) v.maximalIdeal.asIdeal).preimage
      (Function.Injective.injOn
        (HeightOneSpectrum.asIdeal_injective.comp FinitePlace.maximalIdeal_injective))) ?_
  exact fun w hw => ⟨w.maximalIdeal.isPrime, hw⟩

variable (F) in
/-- The finite places of `F` above a finite place of `K`, as a `Finset`. -/
noncomputable def placesOverFinset (v : FinitePlace K) : Finset (FinitePlace F) :=
  (finite_placesOver F v).toFinset

@[simp] theorem mem_placesOverFinset {v : FinitePlace K} {w : FinitePlace F} :
    w ∈ placesOverFinset F v ↔ w.LiesOver v := by
  rw [placesOverFinset, Set.Finite.mem_toFinset, mem_placesOver]

variable (F) in
/-- **Above every finite place of `K` there is a finite place of `F`.** -/
theorem nonempty_placesOver (v : FinitePlace K) : (placesOver F v).Nonempty := by
  obtain ⟨Q, hQprime, hQover⟩ := Ideal.nonempty_primesOver (S := 𝓞 F) v.maximalIdeal.asIdeal
  have hQ : Q ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver v.maximalIdeal.ne_bot ⟨hQprime, hQover⟩
  refine ⟨FinitePlace.mk ⟨Q, hQprime, hQ⟩, ?_⟩
  change (FinitePlace.mk _).maximalIdeal.asIdeal.LiesOver _
  rw [FinitePlace.maximalIdeal_mk]
  exact hQover

/-- **`FinitePlace.LiesOver` is not `AbsoluteValue.LiesOver`.** A finite place of `F` above `v`
restricts to `v` itself exactly when its local degree is `1`; otherwise it restricts to a proper
power of `v`, which is a different absolute value. This is why Layer 0.1 classifies the absolute
values over `v` as *roots* of finite places rather than as finite places. -/
theorem liesOver_val_iff_localDegree_eq_one (w : FinitePlace F) (v : FinitePlace K)
    [w.LiesOver v] : w.1.LiesOver v.1 ↔ w.localDegree K = 1 := by
  constructor
  · intro hlo
    obtain ⟨z, hzmem, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.maximalIdeal.ne_bot
    have hzK0 : ((z : 𝓞 K) : K) ≠ 0 := fun hh => hz0 (by exact_mod_cast hh)
    have hb0 : 0 < v ((z : 𝓞 K) : K) := FinitePlace.pos_iff.mpr hzK0
    have hb1 : v ((z : 𝓞 K) : K) < 1 := by
      rw [← v.mk_maximalIdeal]
      exact (FinitePlace.mk_lt_one_iff_mem _ z).mpr hzmem
    have hres : w (algebraMap K F ((z : 𝓞 K) : K)) = v ((z : 𝓞 K) : K) :=
      AbsoluteValue.apply_algebraMap_of_liesOver (v := v.1) w.1 _
    rw [apply_algebraMap w v] at hres
    by_contra hne
    have hlt : v ((z : 𝓞 K) : K) ^ w.localDegree K < v ((z : 𝓞 K) : K) ^ 1 :=
      pow_lt_pow_right_of_lt_one₀ hb0 hb1 (by have := w.localDegree_pos (K := K); omega)
    rw [hres, pow_one] at hlt
    exact lt_irrefl _ hlt
  · intro h
    refine ⟨AbsoluteValue.ext fun y => ?_⟩
    change w (algebraMap K F y) = v y
    rw [apply_algebraMap w v, h, pow_one]

/-- **The fundamental identity of ramification and inertia**, read through finite places: the
local degrees of the finite places of `F` above `v` sum to `[F : K]`. -/
theorem sum_localDegree (v : FinitePlace K) :
    ∑ w ∈ placesOverFinset F v, w.localDegree K = finrank K F := by
  have : Fintype (v.maximalIdeal.asIdeal.primesOver (𝓞 F)) :=
    (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 F) v.maximalIdeal.asIdeal).fintype
  have : v.maximalIdeal.asIdeal.IsPrime := v.maximalIdeal.isPrime
  rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 F) F,
    ← Ideal.sum_ramification_inertia_eq_finrank v.maximalIdeal.asIdeal (𝓞 F)]
  refine Finset.sum_bij (fun w hw => (⟨w.maximalIdeal.asIdeal,
      w.maximalIdeal.isPrime, mem_placesOverFinset.mp hw⟩ :
      v.maximalIdeal.asIdeal.primesOver (𝓞 F)))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro w₁ h₁ w₂ h₂ h
    exact FinitePlace.maximalIdeal_injective
      (HeightOneSpectrum.asIdeal_injective (congrArg Subtype.val h))
  · intro q _
    have hq : (q : Ideal (𝓞 F)) ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver v.maximalIdeal.ne_bot q.2
    refine ⟨FinitePlace.mk ⟨(q : Ideal (𝓞 F)), q.2.1, hq⟩, ?_, ?_⟩
    · rw [mem_placesOverFinset]
      change (FinitePlace.mk _).maximalIdeal.asIdeal.LiesOver _
      rw [FinitePlace.maximalIdeal_mk]
      exact q.2.2
    · refine Subtype.ext ?_
      change (FinitePlace.mk _).maximalIdeal.asIdeal = _
      rw [FinitePlace.maximalIdeal_mk]
  · intro w hw
    rfl

/-- **The local extension formula at a finite place, in product form.** -/
theorem prod_apply_algebraMap (v : FinitePlace K) (y : K) :
    ∏ w ∈ placesOverFinset F v, w (algebraMap K F y) = v y ^ finrank K F := by
  rw [Finset.prod_congr rfl (fun w hw => by
      have : w.LiesOver v := mem_placesOverFinset.mp hw
      exact apply_algebraMap w v y), Finset.prod_pow_eq_pow_sum, sum_localDegree]

end NumberField.FinitePlace

namespace NumberField.InfinitePlace

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

variable (F) in
omit [NumberField K] in
/-- Only finitely many infinite places of `F` lie above an infinite place of `K` — there are only
finitely many infinite places at all. -/
theorem finite_placesOver (v : InfinitePlace K) : (placesOver F v).Finite := Set.toFinite _

variable (F) in
/-- The infinite places of `F` above an infinite place of `K`, as a `Finset`. -/
noncomputable def placesOverFinset (v : InfinitePlace K) : Finset (InfinitePlace F) :=
  (finite_placesOver F v).toFinset

omit [NumberField K] in
@[simp] theorem mem_placesOverFinset {v : InfinitePlace K} {w : InfinitePlace F} :
    w ∈ placesOverFinset F v ↔ w.LiesOver v := by
  rw [placesOverFinset, Set.Finite.mem_toFinset]
  exact Iff.rfl

/-- **The fundamental identity at the infinite places.** The multiplicities of the infinite
places of `F` above `v` sum to `v.mult * [F : K]`. This is Mathlib's
`NumberField.InfinitePlace.sum_inertiaDeg_eq_finrank` — the local degrees `[F_w : K_v]` of the
places above `v` sum to `[F : K]` — weighted by `mult v` through `mult_mul_finrank`. -/
theorem sum_mult (v : InfinitePlace K) :
    ∑ w ∈ placesOverFinset F v, w.mult = v.mult * finrank K F := by
  classical
  have hset : placesOverFinset F v = (placesOver F v).toFinset := by
    ext w
    rw [mem_placesOverFinset, Set.mem_toFinset]
    exact Iff.rfl
  rw [hset, ← sum_inertiaDeg_eq_finrank K F v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  have : w.LiesOver v := by rw [Set.mem_toFinset] at hw; exact hw
  -- The 4.36 completion API takes the algebra of a chosen extension explicitly.
  let := AbsoluteValue.Completion.algebraOfLiesOver v.1 w.1
  rw [inertiaDeg_eq_finrank, mult_mul_finrank]

/-- **The local extension formula at the infinite places, in product form.** -/
theorem prod_apply_algebraMap_pow_mult (v : InfinitePlace K) (y : K) :
    ∏ w ∈ placesOverFinset F v, w (algebraMap K F y) ^ w.mult
      = (v y ^ v.mult) ^ finrank K F := by
  rw [Finset.prod_congr rfl (fun w hw => by
      have : w.LiesOver v := mem_placesOverFinset.mp hw
      rw [comp_of_comap_eq (LiesOver.comap_eq w v) y]),
    Finset.prod_pow_eq_pow_sum, sum_mult, pow_mul]

end NumberField.InfinitePlace

section Examples

/-! ### Acceptance criteria -/

open NumberField.FinitePlace NumberField.InfinitePlace

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

/-- **The degenerate case.** In the trivial extension the only place above `v` is `v`, of local
degree `1`, and the identity reads `1 = [K : K]`. -/
example (v : FinitePlace K) : ∑ w ∈ placesOverFinset K v, w.localDegree K = 1 := by
  rw [sum_localDegree, Module.finrank_self]

/-- **Rejection test: the exponent in the finite formula cannot be dropped.** At a place of local
degree above `1` — a ramified place, or one of inertia degree above one — `w` does not restrict
to `v` but to a proper power of it, so the formula without the exponent is false. -/
example (w : FinitePlace F) (v : FinitePlace K) [w.LiesOver v] (h : w.localDegree K ≠ 1) :
    ¬ w.1.LiesOver v.1 := fun hlo => h ((liesOver_val_iff_localDegree_eq_one w v).mp hlo)

/-- **The `mult` on the right is not decoration.** Above a complex place the exponent is
`2 * [F : K]`, not `[F : K]`. -/
example (v : InfinitePlace K) (hv : v.IsComplex) (y : K) :
    ∏ w ∈ placesOverFinset F v, w (algebraMap K F y) ^ w.mult = v y ^ (2 * Module.finrank K F) := by
  rw [prod_apply_algebraMap_pow_mult, hv.mult_eq_two, pow_mul]

/-- **At most `[F : K]` places lie above `v`**, because each contributes a positive local degree.
This is the count the Subspace Theorem's local factors are bounded by. -/
example (v : FinitePlace K) : (placesOverFinset F v).card ≤ Module.finrank K F := by
  rw [← sum_localDegree (F := F) v]
  simpa using Finset.card_nsmul_le_sum (placesOverFinset F v) (fun w => w.localDegree K) 1
    (fun w _ => w.localDegree_pos)

end Examples

end
end IntervalSource0

-- Upstream file QuantitativeSubspace/TwistedHeight.lean
section IntervalSource1
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/








-- Used only inside proofs.



/-!
# Twisted heights

D. Roy and J. L. Thunder, *An absolute Siegel's lemma*, J. reine angew. Math. **476** (1996),
1–26, §1: for a number field `K` and `A ∈ GLₙ(K_𝔸)`, the **twisted height** of a point `x` with
coordinates in a finite extension `E` of `K` is

```text
H_A(x) = ∏_{w | ∞} ‖A_w x‖_w ^ {n_w} · ∏_{w ∤ ∞} ‖A_w x‖_w,
```

the ℓ² norm at the infinite places and the max norm at the finite ones, `A_w` the component of `A`
at the place of `K` below `w`. This file builds it in the carrier fixed by the Q2.0 decision of
`QuantitativeSubspace/README.md`, and proves that it is a height on the points of an algebraic
closure of `K`: read over a larger field it is raised to the relative degree, and it is invariant
under scaling. `NumberField.Twist.absMulHeight` is the resulting absolute twisted height.

**The carrier.** At a finite place a twist matters only through the lattice it defines, and every
lattice of `K_vⁿ` has a basis in `Kⁿ`, so a finite twist is a matrix over `K` itself, the identity
at all but finitely many places, and `‖A_w x‖_w` is read with the absolute value of `E` directly,
with no completion. At the infinite places a twist is a complex matrix for each complex embedding
`φ` of `K`, conjugate embeddings carrying conjugate matrices; a real embedding then carries a real
matrix. ES02's twisted heights (7.3) are the special case of diagonal weights composed with
`K`-rational systems of forms.

## Main definitions

* `NumberField.Twist K ι`: the data of a twist.
* `NumberField.FinitePlace.under`: the finite place of `K` below a finite place of `E`, from
  Mathlib's `HeightOneSpectrum.under`.
* `NumberField.Twist.archFactor`, `NumberField.Twist.finFactor`: the local factors, at a complex
  embedding of `E` and at a finite place of `E`.
* `NumberField.Twist.mulHeight`: the twisted height of `x : ι → E`, relative to `E`.
* `NumberField.Twist.compConst A B`: the comparison constant of RT96 Prop. 4.1, the product over
  `K` of the operator norms of `A_φ B_φ⁻¹` and the largest entries of `A_v B_v⁻¹`.
* `1 : NumberField.Twist K ι`: the trivial twist, whose height is the untwisted `H_1`.
* `NumberField.Twist.absMinimum A Ω i`: the `i`-th absolute minimum `μ_i(A)` of RT96 Def. 6.1,
  an infimum over `i` points of `Ωⁿ` linearly independent over `Ω`.

## Main results

* `NumberField.Twist.mulHeight_algebraMap`: over a finite extension `F / E` the twisted height is
  raised to the power `[F : E]` — so `H_A(x) ^ (1 / [E : ℚ])` does not depend on `E`.
* `NumberField.Twist.mulHeight_smul`: the product formula makes it invariant under scaling.
* `NumberField.Twist.mulHeight_pos`: it is positive at every nonzero point.
* `NumberField.FinitePlace.finprod_under_pow_localDegree`: the finite half of every extension
  formula for a height, the counterpart of `NumberField.prod_infinitePlace_pow_mult_eq`.
* `NumberField.Twist.mulHeight_le_compConst_pow_mul` and its absolute form
  `NumberField.Twist.absMulHeight_le_compConst_rpow_mul`: RT96 Prop. 4.1, `H_A ≤ c · H_B`.
* `NumberField.Twist.mulHeight_one_eq`: `H_1` is `NumberField.arakelovMulHeight`.
* `NumberField.Twist.compConst_rpow_neg_le_absMulHeight`: the absolute twisted height is bounded
  below by a positive constant on nonzero points.
* `NumberField.Twist.finite_setOf_mulHeight_rep_le`: Northcott's theorem over a fixed `E`.
* `NumberField.Twist.absMinimum_le_absMinimum`, `NumberField.Twist.absMinimum_pos`,
  `NumberField.Twist.exists_linearIndependent_absMulHeight_lt`: the minima increase, are positive,
  and are approached from above by independent points.

## Implementation notes

⚠ **The archimedean product is over complex embeddings, not over infinite places.** Each complex
place is counted twice, once per embedding, which is its multiplicity `2`, so the product is
RT's `∏_{w | ∞} ‖A_w x‖_w ^ {n_w}`; and the extension formula is then the count of extensions of
an embedding, `NumberField.prod_comp_eq_prod_pow`, with no choice of an embedding per place. The
compatibility `arch_conjugate` is not used by the definition; it is what makes the archimedean
factor a function of the place.

⚠ **The height of `0` is `0`**, not Mathlib's junk value `1`: every archimedean factor vanishes.
The extension formula holds there too, and every later statement is about nonzero points.

This is milestone Q2.1 of `QuantitativeSubspace/README.md` (Q2.1a, the height of a point;
Q2.1b, the comparison with the untwisted height; Q2.1c, the absolute minima).
-/



open Finset Function Module Matrix IsDedekindDomain

namespace NumberField

/-! ### The place below a finite place -/

namespace FinitePlace

variable {K E F : Type*} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
  [Field F] [NumberField F] [Algebra K F] [Algebra E F] [IsScalarTower K E F]

variable (K) in
/-- The finite place of `K` below a finite place of `E`. -/
noncomputable def under (w : FinitePlace E) : FinitePlace K :=
  FinitePlace.mk (w.maximalIdeal.under (𝓞 K))

@[simp] theorem maximalIdeal_under (w : FinitePlace E) :
    (w.under K).maximalIdeal = w.maximalIdeal.under (𝓞 K) :=
  FinitePlace.maximalIdeal_mk _

instance liesOver_under (w : FinitePlace E) : w.LiesOver (w.under K) :=
  ⟨by rw [maximalIdeal_under]; rfl⟩

/-- A finite place of `E` lies over exactly one finite place of `K`. -/
theorem eq_under {w : FinitePlace E} {v : FinitePlace K} [h : w.LiesOver v] : v = w.under K := by
  refine FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext ?_)
  change v.maximalIdeal.asIdeal = (w.under K).maximalIdeal.asIdeal
  rw [maximalIdeal_under]
  exact h.over

theorem liesOver_iff_eq_under {w : FinitePlace E} {v : FinitePlace K} :
    w.LiesOver v ↔ v = w.under K :=
  ⟨fun _ ↦ eq_under, fun h ↦ h ▸ liesOver_under w⟩

/-- The place of `K` below a place of `K` is the place itself. -/
@[simp] theorem under_self (w : FinitePlace K) : w.under K = w := by
  refine FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext ?_)
  simp only [maximalIdeal_under, HeightOneSpectrum.under_asIdeal]
  ext x
  rw [Ideal.under, Ideal.mem_comap]
  convert Iff.rfl using 2
  exact RingOfIntegers.ext rfl

omit [NumberField K] [NumberField E] [NumberField F] in
private theorem isScalarTower_ringOfIntegers : IsScalarTower (𝓞 K) (𝓞 E) (𝓞 F) :=
  IsScalarTower.of_algebraMap_eq fun x ↦ RingOfIntegers.ext <| by
    exact IsScalarTower.algebraMap_apply K E F (x : K)

theorem under_under (w : FinitePlace F) : (w.under E).under K = w.under K := by
  have := isScalarTower_ringOfIntegers (K := K) (E := E) (F := F)
  refine FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext ?_)
  simp only [maximalIdeal_under, HeightOneSpectrum.under_asIdeal]
  exact Ideal.under_under _

/-- **The finite half of every extension formula for a height.** A product over the finite places
of `F` of a local factor that reads a place `w` only through the place below it in `E`, raised to
the local degree of `w`, is the `[F : E]`-th power of the corresponding product over `E`. -/
theorem finprod_under_pow_localDegree (f : FinitePlace E → ℝ) (hf : f.HasFiniteMulSupport) :
    ∏ᶠ w : FinitePlace F, f (w.under E) ^ w.localDegree E = (∏ᶠ v, f v) ^ finrank E F := by
  classical
  set S := hf.toFinset
  set T := S.biUnion (placesOverFinset F)
  have hsub : mulSupport (fun w : FinitePlace F ↦ f (w.under E) ^ w.localDegree E) ⊆ T := by
    intro w hw
    have hS : w.under E ∈ S :=
      (Set.Finite.mem_toFinset hf).mpr fun h ↦ hw (by simp [h])
    exact Finset.mem_biUnion.mpr ⟨_, hS, mem_placesOverFinset.mpr (liesOver_under w)⟩
  have hdisj : (S : Set (FinitePlace E)).PairwiseDisjoint (placesOverFinset F) := by
    intro v₁ _ v₂ _ hne
    refine Finset.disjoint_left.mpr fun w h₁ h₂ ↦ hne ?_
    rw [mem_placesOverFinset, liesOver_iff_eq_under] at h₁ h₂
    rw [h₁, h₂]
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub,
    finprod_eq_prod_of_mulSupport_subset f (Set.Finite.coe_toFinset hf).symm.subset,
    Finset.prod_biUnion hdisj, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [Finset.prod_congr rfl fun w hw ↦ by
      rw [← eq_under (h := mem_placesOverFinset.mp hw)],
    Finset.prod_pow_eq_pow_sum, sum_localDegree]

/-- A local factor read through the place below has finite multiplicative support when the
factor below has. -/
theorem hasFiniteMulSupport_comp_under {f : FinitePlace E → ℝ} (hf : f.HasFiniteMulSupport)
    (g : FinitePlace F → ℕ) :
    (fun w : FinitePlace F ↦ f (w.under E) ^ g w).HasFiniteMulSupport :=
  (hf.biUnion fun v _ ↦ finite_placesOver F v).subset fun w hw ↦
    Set.mem_biUnion (x := w.under E) (fun h ↦ hw (by simp [h]))
      (mem_placesOver.mpr (liesOver_under w))

end FinitePlace

/-! ### Twists -/

variable (K : Type*) [Field K] [NumberField K] (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- **A twist** of `Kⁿ` in the sense of Roy–Thunder, in the carrier of the Q2.0 decision: a
complex matrix for each complex embedding of `K`, conjugate embeddings carrying conjugate
matrices, and a matrix over `K` for each finite place, the identity at all but finitely many;
all of them invertible. -/
structure Twist where
  /-- The archimedean components, one for each complex embedding. -/
  arch : (K →+* ℂ) → Matrix ι ι ℂ
  arch_det_ne_zero : ∀ φ, (arch φ).det ≠ 0
  arch_conjugate : ∀ φ, arch (ComplexEmbedding.conjugate φ) = (arch φ).map (starRingEnd ℂ)
  /-- The nonarchimedean components, one for each finite place. -/
  fin : FinitePlace K → Matrix ι ι K
  fin_det_ne_zero : ∀ v, (fin v).det ≠ 0
  finite_setOf_fin_ne_one : {v | fin v ≠ 1}.Finite

namespace Twist

variable {K ι} (A : Twist K ι)
variable {E F : Type*} [Field E] [NumberField E] [Algebra K E]
  [Field F] [NumberField F] [Algebra K F] [Algebra E F] [IsScalarTower K E F]

/-- The archimedean local factor at a complex embedding `φ` of `E`: the ℓ² norm of the point read
through `φ` and twisted by the component at the embedding of `K` below `φ`. -/
noncomputable def archFactor (φ : E →+* ℂ) (x : ι → E) : ℝ :=
  ‖(WithLp.toLp 2 (A.arch (φ.comp (algebraMap K E)) *ᵥ (φ ∘ x)) : EuclideanSpace ℂ ι)‖

/-- The nonarchimedean local factor at a finite place `w` of `E`: the max norm of the point
twisted by the component at the place of `K` below `w`. -/
noncomputable def finFactor (w : FinitePlace E) (x : ι → E) : ℝ :=
  ⨆ i, w ((((A.fin (w.under K)).map (algebraMap K E)) *ᵥ x) i)

/-- **The twisted height** of `x : ι → E`, relative to `E`: the product of the archimedean factors
over the complex embeddings of `E` and of the nonarchimedean factors over its finite places. -/
noncomputable def mulHeight (x : ι → E) : ℝ :=
  (∏ φ : E →+* ℂ, A.archFactor φ x) * ∏ᶠ w : FinitePlace E, A.finFactor w x

omit [NumberField E] in
theorem archFactor_nonneg (φ : E →+* ℂ) (x : ι → E) : 0 ≤ A.archFactor φ x := norm_nonneg _

theorem finFactor_nonneg (w : FinitePlace E) (x : ι → E) : 0 ≤ A.finFactor w x :=
  Real.iSup_nonneg fun _ ↦ apply_nonneg _ _

omit [NumberField E] in
@[simp] theorem archFactor_zero (φ : E →+* ℂ) : A.archFactor φ (0 : ι → E) = 0 := by
  have : (φ ∘ (0 : ι → E)) = 0 := funext fun _ ↦ map_zero φ
  rw [archFactor, this, Matrix.mulVec_zero]
  simp

/-! ### Reading a point over a larger field -/

omit [NumberField E] [NumberField F] in
theorem archFactor_algebraMap (φ : F →+* ℂ) (x : ι → E) :
    A.archFactor φ (algebraMap E F ∘ x) = A.archFactor (φ.comp (algebraMap E F)) x := by
  simp only [archFactor, IsScalarTower.algebraMap_eq K E F, ← RingHom.comp_assoc]
  rfl

private theorem iSup_pow {κ : Type*} [Finite κ] {a : κ → ℝ} (ha : ∀ i, 0 ≤ a i) {k : ℕ}
    (hk : 0 < k) : (⨆ i, a i) ^ k = ⨆ i, a i ^ k := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [zero_pow hk.ne']
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := a)
  refine le_antisymm ?_ (ciSup_le fun j ↦ ?_)
  · rw [← hi]
    exact Finite.le_ciSup_of_le i le_rfl
  · exact pow_le_pow_left₀ (ha j) (Finite.le_ciSup_of_le j le_rfl) k

theorem finFactor_algebraMap (w : FinitePlace F) (x : ι → E) :
    A.finFactor w (algebraMap E F ∘ x) = A.finFactor (w.under E) x ^ w.localDegree E := by
  rw [finFactor, finFactor, iSup_pow (fun _ ↦ apply_nonneg _ _) (w.localDegree_pos (K := E)),
    ← FinitePlace.under_under (K := K) (E := E) w]
  refine iSup_congr fun i ↦ ?_
  have hmap : (A.fin ((w.under E).under K)).map (algebraMap K F) =
      ((A.fin ((w.under E).under K)).map (algebraMap K E)).map (algebraMap E F) := by
    rw [Matrix.map_map, IsScalarTower.algebraMap_eq K E F]
    rfl
  rw [hmap, ← RingHom.map_mulVec]
  exact FinitePlace.apply_algebraMap w (w.under E) _

/-! ### Finiteness of the nonarchimedean support -/

/-- At a finite place of `E` where the twist is trivial and every nonzero coordinate is a unit,
the nonarchimedean factor is `1`. -/
private theorem finFactor_eq_one {w : FinitePlace E} {x : ι → E} (hx : x ≠ 0)
    (hA : A.fin (w.under K) = 1) (hw : ∀ i, x i ≠ 0 → w (x i) = 1) : A.finFactor w x = 1 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  rw [finFactor, hA, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
  · rcases eq_or_ne (x i) 0 with h | h
    · simp [h]
    · exact (hw i h).le
  · exact Finite.le_ciSup_of_le i₀ (hw i₀ hi₀).ge

theorem hasFiniteMulSupport_finFactor {x : ι → E} (hx : x ≠ 0) :
    (fun w : FinitePlace E ↦ A.finFactor w x).HasFiniteMulSupport := by
  classical
  have hbad : {w : FinitePlace E | A.fin (w.under K) ≠ 1}.Finite := by
    refine (A.finite_setOf_fin_ne_one.biUnion fun v _ ↦ FinitePlace.finite_placesOver E v).subset
      fun w hw ↦ Set.mem_biUnion hw ?_
    exact FinitePlace.mem_placesOver.mpr (FinitePlace.liesOver_under (K := K) w)
  have hcoord : ∀ i, x i ≠ 0 → (fun w : FinitePlace E ↦ w (x i)).HasFiniteMulSupport :=
    fun i h ↦ FinitePlace.hasFiniteMulSupport h
  refine (hbad.union (Set.finite_iUnion fun i : {i // x i ≠ 0} ↦ hcoord i i.2)).subset
    fun w hw ↦ ?_
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, mem_mulSupport, not_or, not_not,
    not_exists] at hcon
  exact hw (A.finFactor_eq_one hx hcon.1 fun i hi ↦ hcon.2 ⟨i, hi⟩)

/-- **The twisted height over `F` is the `[F : E]`-th power of the twisted height over `E`.** -/
theorem mulHeight_algebraMap (x : ι → E) :
    A.mulHeight (algebraMap E F ∘ x) = A.mulHeight x ^ finrank E F := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hz : (algebraMap E F ∘ (0 : ι → E)) = 0 := funext fun _ ↦ by simp
    have hpos : 0 < finrank E F := finrank_pos
    obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
    obtain ⟨ψ⟩ : Nonempty (E →+* ℂ) := inferInstance
    rw [hz, mulHeight, mulHeight, Finset.prod_eq_zero (mem_univ φ) (A.archFactor_zero φ),
      Finset.prod_eq_zero (mem_univ ψ) (A.archFactor_zero ψ), zero_mul, zero_mul, zero_pow hpos.ne']
  rw [mulHeight, mulHeight, mul_pow]
  congr 1
  · simp_rw [archFactor_algebraMap]
    exact prod_comp_eq_prod_pow (fun ψ ↦ A.archFactor ψ x)
  · simp_rw [finFactor_algebraMap]
    exact FinitePlace.finprod_under_pow_localDegree _ (A.hasFiniteMulSupport_finFactor hx)

/-! ### Scaling and positivity -/

omit [NumberField E] in
theorem archFactor_smul (φ : E →+* ℂ) (c : E) (x : ι → E) :
    A.archFactor φ (c • x) = ‖φ c‖ * A.archFactor φ x := by
  have : (φ ∘ (c • x)) = φ c • (φ ∘ x) := funext fun i ↦ by simp
  rw [archFactor, archFactor, this, Matrix.mulVec_smul, WithLp.toLp_smul, norm_smul]

theorem finFactor_smul (w : FinitePlace E) (c : E) (x : ι → E) :
    A.finFactor w (c • x) = w c * A.finFactor w x := by
  rw [finFactor, finFactor, Matrix.mulVec_smul, Real.mul_iSup_of_nonneg (apply_nonneg _ _)]
  simp

/-- **The twisted height is invariant under scaling**, by the product formula. -/
theorem mulHeight_smul (x : ι → E) {c : E} (hc : c ≠ 0) : A.mulHeight (c • x) = A.mulHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [smul_zero]
  have hprod := prod_abs_eq_one hc
  rw [← prod_embeddings_eq (fun w : InfinitePlace E ↦ w c)] at hprod
  simp only [InfinitePlace.apply] at hprod
  rw [mulHeight, mulHeight]
  simp_rw [archFactor_smul, finFactor_smul]
  rw [Finset.prod_mul_distrib,
    finprod_mul_distrib (FinitePlace.hasFiniteMulSupport hc) (A.hasFiniteMulSupport_finFactor hx)]
  calc (∏ φ : E →+* ℂ, ‖φ c‖) * (∏ φ, A.archFactor φ x) *
        ((∏ᶠ w : FinitePlace E, w c) * ∏ᶠ w, A.finFactor w x)
      = ((∏ φ : E →+* ℂ, ‖φ c‖) * ∏ᶠ w : FinitePlace E, w c) *
        ((∏ φ, A.archFactor φ x) * ∏ᶠ w, A.finFactor w x) := by ring
    _ = _ := by rw [hprod, one_mul]

omit [NumberField E] in
theorem archFactor_pos {x : ι → E} (hx : x ≠ 0) (φ : E →+* ℂ) : 0 < A.archFactor φ x := by
  refine norm_pos_iff.mpr fun h ↦ ?_
  have h' : A.arch (φ.comp (algebraMap K E)) *ᵥ (φ ∘ x) = 0 := by
    simpa using congrArg WithLp.ofLp h
  have := Matrix.eq_zero_of_mulVec_eq_zero (A.arch_det_ne_zero _) h'
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact hi (φ.injective (by simpa using congrFun this i))

theorem finFactor_pos {x : ι → E} (hx : x ≠ 0) (w : FinitePlace E) : 0 < A.finFactor w x := by
  have hdet : ((A.fin (w.under K)).map (algebraMap K E)).det ≠ 0 := by
    rw [show ((A.fin (w.under K)).map (algebraMap K E)).det = algebraMap K E (A.fin _).det from
      (RingHom.map_det _ _).symm]
    exact (map_ne_zero _).mpr (A.fin_det_ne_zero _)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp
    (fun h ↦ hx (Matrix.eq_zero_of_mulVec_eq_zero hdet h) :
      ((A.fin (w.under K)).map (algebraMap K E)) *ᵥ x ≠ 0)
  exact (FinitePlace.pos_iff.mpr hi).trans_le (Finite.le_ciSup_of_le i le_rfl)

/-- **The twisted height of a nonzero point is positive.** -/
theorem mulHeight_pos {x : ι → E} (hx : x ≠ 0) : 0 < A.mulHeight x := by
  refine mul_pos (Finset.prod_pos fun φ _ ↦ A.archFactor_pos hx φ) ?_
  rw [finprod_eq_prod_of_mulSupport_subset _
    (Set.Finite.coe_toFinset (A.hasFiniteMulSupport_finFactor hx)).symm.subset]
  exact Finset.prod_pos fun w _ ↦ A.finFactor_pos hx w

theorem mulHeight_nonneg (x : ι → E) : 0 ≤ A.mulHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · obtain ⟨φ⟩ : Nonempty (E →+* ℂ) := inferInstance
    rw [mulHeight, Finset.prod_eq_zero (mem_univ φ) (A.archFactor_zero φ), zero_mul]
  · exact (A.mulHeight_pos hx).le

@[simp] theorem mulHeight_zero : A.mulHeight (0 : ι → E) = 0 := by
  obtain ⟨φ⟩ : Nonempty (E →+* ℂ) := inferInstance
  rw [mulHeight, Finset.prod_eq_zero (mem_univ φ) (A.archFactor_zero φ), zero_mul]

/-! ### Comparison of two twists

RT96 Prop. 4.1: any two twists give comparable heights. At every place the local factor of `A` is
at most that of `B` times the size of `A_v B_v⁻¹` — its ℓ² operator norm at an archimedean place,
the largest absolute value of an entry at a finite one — and the product of these sizes over `K`,
`compConst A B`, bounds `H_A` by `H_B`. With `B = 1` this is RT's `H_A ≤ c_A H_1`, with `A = 1` it
is `H_1 ≤ c_{A⁻¹} H_A`.
-/

variable (B : Twist K ι)

/-- The archimedean comparison factor at a complex embedding `φ` of `K`: the ℓ² operator norm of
`A_φ B_φ⁻¹`. -/
noncomputable def archConst (φ : K →+* ℂ) : ℝ :=
  ‖toEuclideanCLM (𝕜 := ℂ) (A.arch φ * (B.arch φ)⁻¹)‖

/-- The nonarchimedean comparison factor at a finite place `v` of `K`: the largest absolute value
of an entry of `A_v B_v⁻¹`. -/
noncomputable def finConst (v : FinitePlace K) : ℝ :=
  ⨆ p : ι × ι, v ((A.fin v * (B.fin v)⁻¹) p.1 p.2)

/-- **The comparison constant** of RT96 Prop. 4.1, relative to `K`: `H_A ≤ c ^ [E : K] · H_B`
over every finite extension `E` of `K`. -/
noncomputable def compConst : ℝ :=
  (∏ φ : K →+* ℂ, A.archConst B φ) * ∏ᶠ v : FinitePlace K, A.finConst B v

theorem archConst_nonneg (φ : K →+* ℂ) : 0 ≤ A.archConst B φ := norm_nonneg _

theorem finConst_nonneg (v : FinitePlace K) : 0 ≤ A.finConst B v :=
  Real.iSup_nonneg fun _ ↦ apply_nonneg _ _

theorem compConst_nonneg : 0 ≤ A.compConst B :=
  mul_nonneg (prod_nonneg fun φ _ ↦ A.archConst_nonneg B φ)
    (finprod_nonneg fun v ↦ A.finConst_nonneg B v)

theorem finConst_eq_one [Nonempty ι] {v : FinitePlace K} (hA : A.fin v = 1) (hB : B.fin v = 1) :
    A.finConst B v = 1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [finConst, hA, hB, inv_one, mul_one]
  refine le_antisymm (ciSup_le fun p ↦ ?_) (Finite.le_ciSup_of_le (i, i) (by simp))
  rcases eq_or_ne p.1 p.2 with h | h <;> simp [Matrix.one_apply, h]

theorem hasFiniteMulSupport_finConst [Nonempty ι] : (A.finConst B).HasFiniteMulSupport :=
  (A.finite_setOf_fin_ne_one.union B.finite_setOf_fin_ne_one).subset fun v hv ↦ by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hv (A.finConst_eq_one B h.1 h.2)

private theorem det_mul_inv_ne_zero {R : Type*} [Field R] {M N : Matrix ι ι R} (hM : M.det ≠ 0)
    (hN : N.det ≠ 0) : (M * N⁻¹).det ≠ 0 := by
  rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv']
  exact mul_ne_zero hM (inv_ne_zero hN)

theorem archConst_pos [Nonempty ι] (φ : K →+* ℂ) : 0 < A.archConst B φ := by
  refine norm_pos_iff.mpr fun h ↦ ?_
  have h0 : A.arch φ * (B.arch φ)⁻¹ = 0 :=
    toEuclideanCLM.injective (h.trans (map_zero _).symm)
  exact det_mul_inv_ne_zero (A.arch_det_ne_zero φ) (B.arch_det_ne_zero φ)
    (by rw [h0, det_zero])

theorem finConst_pos [Nonempty ι] (v : FinitePlace K) : 0 < A.finConst B v := by
  have hC : A.fin v * (B.fin v)⁻¹ ≠ 0 := fun h ↦
    det_mul_inv_ne_zero (A.fin_det_ne_zero v) (B.fin_det_ne_zero v) (by rw [h, det_zero])
  obtain ⟨i, j, hij⟩ : ∃ i j, (A.fin v * (B.fin v)⁻¹) i j ≠ 0 := by
    by_contra! h
    exact hC (Matrix.ext fun i j ↦ h i j)
  exact (FinitePlace.pos_iff.mpr hij).trans_le (Finite.le_ciSup_of_le (i, j) le_rfl)

theorem compConst_pos [Nonempty ι] : 0 < A.compConst B := by
  refine mul_pos (prod_pos fun φ _ ↦ A.archConst_pos B φ) ?_
  rw [finprod_eq_prod_of_mulSupport_subset _
    (Set.Finite.coe_toFinset (A.hasFiniteMulSupport_finConst B)).symm.subset]
  exact prod_pos fun v _ ↦ A.finConst_pos B v

omit [NumberField E] in
/-- The local comparison at a complex embedding. -/
theorem archFactor_le (φ : E →+* ℂ) (x : ι → E) :
    A.archFactor φ x ≤ A.archConst B (φ.comp (algebraMap K E)) * B.archFactor φ x := by
  have h : A.arch (φ.comp (algebraMap K E)) *ᵥ (φ ∘ x) =
      (A.arch (φ.comp (algebraMap K E)) * (B.arch (φ.comp (algebraMap K E)))⁻¹) *ᵥ
        (B.arch (φ.comp (algebraMap K E)) *ᵥ (φ ∘ x)) := by
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul_cancel_right _ _ (B.arch_det_ne_zero _).isUnit]
  rw [archFactor, archFactor, h]
  exact ContinuousLinearMap.le_opNorm
    (toEuclideanCLM (𝕜 := ℂ) (A.arch (φ.comp (algebraMap K E)) *
      (B.arch (φ.comp (algebraMap K E)))⁻¹))
    (WithLp.toLp 2 (B.arch (φ.comp (algebraMap K E)) *ᵥ (φ ∘ x)))

omit [DecidableEq ι] in
/-- The ultrametric bound for a matrix acting on a vector, at a finite place. -/
private theorem iSup_mulVec_le [Nonempty ι] (w : FinitePlace E) (M : Matrix ι ι E) (y : ι → E) :
    ⨆ i, w ((M *ᵥ y) i) ≤ (⨆ p : ι × ι, w (M p.1 p.2)) * ⨆ j, w (y j) := by
  refine ciSup_le fun i ↦ ?_
  have hna : IsNonarchimedean (w ·) := FinitePlace.add_le w
  obtain ⟨j, -, hj⟩ := hna.finset_image_add_of_nonempty (fun j ↦ M i j * y j)
    (univ_nonempty (α := ι))
  refine hj.trans ?_
  rw [map_mul]
  exact mul_le_mul (Finite.le_ciSup_of_le (i, j) le_rfl) (Finite.le_ciSup_of_le j le_rfl)
    (apply_nonneg _ _) (Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)

/-- The local comparison at a finite place. -/
theorem finFactor_le [Nonempty ι] (w : FinitePlace E) (x : ι → E) :
    A.finFactor w x ≤ A.finConst B (w.under K) ^ w.localDegree K * B.finFactor w x := by
  have hC : (A.fin (w.under K)).map (algebraMap K E) =
      (A.fin (w.under K) * (B.fin (w.under K))⁻¹).map (algebraMap K E) *
        (B.fin (w.under K)).map (algebraMap K E) := by
    rw [← Matrix.map_mul,
      Matrix.nonsing_inv_mul_cancel_right _ _ (B.fin_det_ne_zero _).isUnit]
  have hconst : A.finConst B (w.under K) ^ w.localDegree K = ⨆ p : ι × ι,
      w (((A.fin (w.under K) * (B.fin (w.under K))⁻¹).map (algebraMap K E)) p.1 p.2) := by
    rw [finConst, iSup_pow (fun _ ↦ apply_nonneg _ _) (w.localDegree_pos (K := K))]
    exact iSup_congr fun p ↦ (FinitePlace.apply_algebraMap w (w.under K) _).symm
  rw [finFactor, finFactor, hC, ← Matrix.mulVec_mulVec, hconst]
  exact iSup_mulVec_le w _ _

/-- Comparison of finite products of nonnegative real functions with finite support. -/
theorem finprod_le_finprod_of_nonneg {α : Type*} {f g : α → ℝ}
    (hf : f.HasFiniteMulSupport) (hg : g.HasFiniteMulSupport) (h0 : ∀ a, 0 ≤ f a)
    (h : ∀ a, f a ≤ g a) : ∏ᶠ a, f a ≤ ∏ᶠ a, g a := by
  classical
  rw [finprod_eq_prod_of_mulSupport_subset f (s := hf.toFinset ∪ hg.toFinset)
      fun a ha ↦ Finset.mem_union_left _ ((Set.Finite.mem_toFinset hf).mpr ha),
    finprod_eq_prod_of_mulSupport_subset g (s := hf.toFinset ∪ hg.toFinset)
      fun a ha ↦ Finset.mem_union_right _ ((Set.Finite.mem_toFinset hg).mpr ha)]
  exact Finset.prod_le_prod₀ (fun a _ ↦ h0 a) fun a _ ↦ h a

/-- **Comparison of twisted heights** (RT96 Prop. 4.1), relative to a finite extension `E` of
`K`: `H_A(x) ≤ c ^ [E : K] · H_B(x)` with `c = compConst A B`. -/
theorem mulHeight_le_compConst_pow_mul (x : ι → E) :
    A.mulHeight x ≤ A.compConst B ^ finrank K E * B.mulHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [mulHeight_zero, mulHeight_zero, mul_zero]
  have : Nonempty ι := (Function.ne_iff.mp hx).nonempty
  have hc := A.hasFiniteMulSupport_finConst B
  have hs := FinitePlace.hasFiniteMulSupport_comp_under (F := E) hc (fun w ↦ w.localDegree K)
  calc A.mulHeight x
      ≤ (∏ φ : E →+* ℂ, A.archConst B (φ.comp (algebraMap K E)) * B.archFactor φ x) *
        ∏ᶠ w : FinitePlace E, A.finConst B (w.under K) ^ w.localDegree K * B.finFactor w x := by
        refine mul_le_mul (prod_le_prod₀ (fun φ _ ↦ A.archFactor_nonneg φ x)
          fun φ _ ↦ A.archFactor_le B φ x) ?_ (finprod_nonneg fun w ↦ A.finFactor_nonneg w x)
          (prod_nonneg fun φ _ ↦ mul_nonneg (A.archConst_nonneg B _) (B.archFactor_nonneg φ x))
        exact finprod_le_finprod_of_nonneg (A.hasFiniteMulSupport_finFactor hx)
          ((hs.union (B.hasFiniteMulSupport_finFactor hx)).subset (mulSupport_mul _ _))
          (fun w ↦ A.finFactor_nonneg w x)
          fun w ↦ A.finFactor_le B w x
    _ = A.compConst B ^ finrank K E * B.mulHeight x := by
        rw [prod_mul_distrib, finprod_mul_distrib hs (B.hasFiniteMulSupport_finFactor hx),
          prod_comp_eq_prod_pow (A.archConst B),
          FinitePlace.finprod_under_pow_localDegree _ hc, compConst, mul_pow, mulHeight]
        ring

/-! ### The trivial twist and the Arakelov height -/

/-- The trivial twist, all of whose components are the identity: its height is the untwisted
height `H_1` of RT96, the Arakelov height of `ArithmeticHeights`. -/
instance : One (Twist K ι) :=
  ⟨{ arch := fun _ ↦ 1
     arch_det_ne_zero := fun _ ↦ by simp
     arch_conjugate := fun _ ↦ by simp
     fin := fun _ ↦ 1
     fin_det_ne_zero := fun _ ↦ by simp
     finite_setOf_fin_ne_one := by simp }⟩

@[simp] theorem one_arch (φ : K →+* ℂ) : (1 : Twist K ι).arch φ = 1 := rfl

@[simp] theorem one_fin (v : FinitePlace K) : (1 : Twist K ι).fin v = 1 := rfl

omit [NumberField E] in
theorem one_archFactor (φ : E →+* ℂ) (x : ι → E) :
    (1 : Twist K ι).archFactor φ x = √(∑ i, ‖φ (x i)‖ ^ 2) := by
  simp [archFactor, EuclideanSpace.norm_eq]

theorem one_finFactor (w : FinitePlace E) (x : ι → E) :
    (1 : Twist K ι).finFactor w x = ⨆ i, w (x i) := by
  simp [finFactor]

/-- **The untwisted height is the Arakelov height**: at a nonzero point, the twisted height of the
trivial twist is `NumberField.arakelovMulHeight`. -/
theorem mulHeight_one_eq {x : ι → E} (hx : x ≠ 0) :
    (1 : Twist K ι).mulHeight x = arakelovMulHeight x := by
  rw [mulHeight, arakelovMulHeight_eq hx]
  congr 1
  · simp_rw [one_archFactor]
    have h := prod_embeddings_eq (K := E) fun v : InfinitePlace E ↦ √(∑ i, v (x i) ^ 2)
    simp only [InfinitePlace.apply] at h
    rw [h]
    refine prod_congr rfl fun v _ ↦ ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  · simp_rw [one_finFactor]

/-- **Northcott's theorem for a twisted height**, over a fixed number field `E`: there are only
finitely many points of `ℙ(Eⁿ)` of bounded twisted height. -/
theorem finite_setOf_mulHeight_rep_le (b : ℝ) :
    {P : Projectivization E (ι → E) | A.mulHeight P.rep ≤ b}.Finite := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Set.finite_empty.subset fun P _ ↦ P.rep_ne_zero (Subsingleton.elim _ _)
  refine (Projectivization.finite_setOfPred_mulHeight_le
    ((1 : Twist K ι).compConst A ^ finrank K E * b)).subset fun P hP ↦ ?_
  have h := (1 : Twist K ι).mulHeight_le_compConst_pow_mul A P.rep
  rw [mulHeight_one_eq P.rep_ne_zero] at h
  have hmk := Projectivization.mulHeight_mk P.rep_ne_zero
  rw [P.mk_rep] at hmk
  change Projectivization.mulHeight P ≤ _
  rw [hmk]
  exact (mulHeight_le_arakelovMulHeight _).trans (h.trans
    (mul_le_mul_of_nonneg_left hP (pow_nonneg ((1 : Twist K ι).compConst_nonneg A) _)))

/-! ### The absolute twisted height

For a field `Ω` algebraic over `K` — `AlgebraicClosure K`, or a number field containing `K` — the
twisted height of `x : ι → Ω` is computed over the field `K(x₀, x₁, …)` the coordinates generate,
and normalized by its degree over `ℚ`. By `mulHeight_algebraMap` any finite extension of `K`
inside `Ω` containing the coordinates gives the same value.
-/

section Absolute

open IntermediateField

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

omit [Fintype ι] [DecidableEq ι] in
/-- The field a tuple of `Ω` generates over `K` is a number field. -/
theorem numberField_adjoin_range [Finite ι] (x : ι → Ω) : NumberField (adjoin K (Set.range x)) :=
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : FiniteDimensional K (adjoin K (Set.range x)) :=
    finiteDimensional_adjoin fun y _ ↦ (Algebra.IsAlgebraic.isAlgebraic (R := K) y).isIntegral
  { to_finiteDimensional := Module.Finite.trans K _ }

/-- **The absolute twisted height** of `x : ι → Ω`: the twisted height relative to
`K(x₀, x₁, …)`, taken to the power `1 / [K(x₀, x₁, …) : ℚ]`. -/
noncomputable def absMulHeight (x : ι → Ω) : ℝ :=
  haveI := numberField_adjoin_range (K := K) x
  A.mulHeight (fun i ↦ (⟨x i, subset_adjoin K _ ⟨i, rfl⟩⟩ : adjoin K (Set.range x))) ^
    ((finrank ℚ (adjoin K (Set.range x)) : ℝ))⁻¹

private theorem rpow_inv_natCast_mul {a : ℝ} (ha : 0 ≤ a) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (a ^ n) ^ (((m * n : ℕ) : ℝ))⁻¹ = a ^ ((m : ℝ))⁻¹ := by
  rw [← Real.rpow_natCast a n, ← Real.rpow_mul ha]
  congr 1
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  push_cast
  field_simp

/-- **The absolute twisted height computed in a field of definition.** Any finite extension of
`K` inside `Ω` that contains the coordinates gives the same value. -/
theorem absMulHeight_eq_of_mem {E : IntermediateField K Ω} [NumberField E] {x : ι → Ω}
    (hx : ∀ i, x i ∈ E) :
    A.absMulHeight x = A.mulHeight (fun i ↦ (⟨x i, hx i⟩ : E)) ^ ((finrank ℚ E : ℝ))⁻¹ := by
  have hFE : adjoin K (Set.range x) ≤ E := adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hx i)
  have := numberField_adjoin_range (K := K) x
  let : Algebra (adjoin K (Set.range x)) E := (inclusion hFE).toAlgebra
  have : IsScalarTower K (adjoin K (Set.range x)) E :=
    IsScalarTower.of_algebraMap_eq fun r ↦ ((inclusion hFE).commutes r).symm
  have : IsScalarTower ℚ (adjoin K (Set.range x)) E :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (map_ratCast (inclusion hFE) r).symm
  have : Module.Finite (adjoin K (Set.range x)) E :=
    Module.Finite.of_restrictScalars_finite ℚ _ E
  have hcomp : (algebraMap (adjoin K (Set.range x)) E) ∘
      (fun i ↦ (⟨x i, subset_adjoin K _ ⟨i, rfl⟩⟩ : adjoin K (Set.range x)))
      = fun i ↦ (⟨x i, hx i⟩ : E) := rfl
  rw [absMulHeight, ← hcomp, mulHeight_algebraMap,
    ← Module.finrank_mul_finrank ℚ (adjoin K (Set.range x)) E,
    rpow_inv_natCast_mul (A.mulHeight_nonneg _)
      (Module.finrank_pos (R := ℚ) (M := adjoin K (Set.range x))).ne'
      (Module.finrank_pos (R := adjoin K (Set.range x)) (M := E)).ne']

/-- **The absolute twisted height of a point of `Kⁿ`** is its twisted height relative to `K`,
normalized by `[K : ℚ]`. -/
theorem absMulHeight_algebraMap (y : ι → K) :
    A.absMulHeight (algebraMap K Ω ∘ y) = A.mulHeight y ^ ((finrank ℚ K : ℝ))⁻¹ := by
  have := numberField_adjoin_range (K := K) (algebraMap K Ω ∘ y)
  have hx : ∀ i, (algebraMap K Ω ∘ y) i ∈ adjoin K (Set.range (algebraMap K Ω ∘ y)) :=
    fun i ↦ subset_adjoin K _ ⟨i, rfl⟩
  have : Module.Finite K (adjoin K (Set.range (algebraMap K Ω ∘ y))) :=
    Module.Finite.of_restrictScalars_finite ℚ _ _
  have hcomp : (fun i ↦ (⟨(algebraMap K Ω ∘ y) i, hx i⟩ :
      adjoin K (Set.range (algebraMap K Ω ∘ y)))) =
      algebraMap K (adjoin K (Set.range (algebraMap K Ω ∘ y))) ∘ y := rfl
  rw [A.absMulHeight_eq_of_mem hx, hcomp, mulHeight_algebraMap,
    ← Module.finrank_mul_finrank ℚ K (adjoin K (Set.range (algebraMap K Ω ∘ y))),
    rpow_inv_natCast_mul (A.mulHeight_nonneg _) (Module.finrank_pos (R := ℚ) (M := K)).ne'
      (Module.finrank_pos (R := K) (M := adjoin K (Set.range (algebraMap K Ω ∘ y)))).ne']

/-- The absolute twisted height of a nonzero point is positive. -/
theorem absMulHeight_pos {x : ι → Ω} (hx : x ≠ 0) : 0 < A.absMulHeight x := by
  have := numberField_adjoin_range (K := K) x
  refine Real.rpow_pos_of_pos (A.mulHeight_pos fun h ↦ hx (funext fun i ↦ ?_)) _
  simpa using congrArg Subtype.val (congrFun h i)

/-- **The absolute twisted height is invariant under scaling.** -/
theorem absMulHeight_smul (x : ι → Ω) {c : Ω} (hc : c ≠ 0) :
    A.absMulHeight (c • x) = A.absMulHeight x := by
  set E := adjoin K (insert c (Set.range x))
  have : NumberField E := by
    have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
    have : FiniteDimensional K E :=
      finiteDimensional_adjoin fun y _ ↦ (Algebra.IsAlgebraic.isAlgebraic (R := K) y).isIntegral
    exact { to_finiteDimensional := Module.Finite.trans K _ }
  have hcE : c ∈ E := subset_adjoin K _ (Set.mem_insert _ _)
  have hxE : ∀ i, x i ∈ E := fun i ↦ subset_adjoin K _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hcxE : ∀ i, (c • x) i ∈ E := fun i ↦ E.mul_mem hcE (hxE i)
  rw [A.absMulHeight_eq_of_mem hcxE, A.absMulHeight_eq_of_mem hxE]
  have : (fun i ↦ (⟨(c • x) i, hcxE i⟩ : E)) = (⟨c, hcE⟩ : E) • fun i ↦ ⟨x i, hxE i⟩ := rfl
  rw [this, A.mulHeight_smul _ fun h ↦ hc (congrArg Subtype.val h)]

/-- **Comparison of absolute twisted heights** (RT96 Prop. 4.1):
`H_A(x) ≤ c ^ {1 / [K : ℚ]} · H_B(x)` with `c = compConst A B`, for every point of `Ωⁿ`. -/
theorem absMulHeight_le_compConst_rpow_mul (B : Twist K ι) (x : ι → Ω) :
    A.absMulHeight x ≤ A.compConst B ^ ((finrank ℚ K : ℝ))⁻¹ * B.absMulHeight x := by
  have := numberField_adjoin_range (K := K) x
  have hx : ∀ i, x i ∈ adjoin K (Set.range x) := fun i ↦ subset_adjoin K _ ⟨i, rfl⟩
  have : Module.Finite K (adjoin K (Set.range x)) := Module.Finite.of_restrictScalars_finite ℚ _ _
  rw [A.absMulHeight_eq_of_mem hx, B.absMulHeight_eq_of_mem hx,
    ← Module.finrank_mul_finrank ℚ K (adjoin K (Set.range x)),
    ← rpow_inv_natCast_mul (A.compConst_nonneg B) (Module.finrank_pos (R := ℚ) (M := K)).ne'
      (Module.finrank_pos (R := K) (M := adjoin K (Set.range x))).ne',
    ← Real.mul_rpow (pow_nonneg (A.compConst_nonneg B) _) (B.mulHeight_nonneg _)]
  exact Real.rpow_le_rpow (A.mulHeight_nonneg _) (A.mulHeight_le_compConst_pow_mul B _)
    (by positivity)

/-- The untwisted absolute height of a nonzero point is at least `1`. -/
theorem one_le_absMulHeight_one {x : ι → Ω} (hx : x ≠ 0) : 1 ≤ (1 : Twist K ι).absMulHeight x := by
  have := numberField_adjoin_range (K := K) x
  have hxE : ∀ i, x i ∈ adjoin K (Set.range x) := fun i ↦ subset_adjoin K _ ⟨i, rfl⟩
  have hy : (fun i ↦ (⟨x i, hxE i⟩ : adjoin K (Set.range x))) ≠ 0 := fun h ↦
    hx (funext fun i ↦ by simpa using congrArg Subtype.val (congrFun h i))
  rw [absMulHeight_eq_of_mem _ hxE, mulHeight_one_eq hy]
  exact Real.one_le_rpow (one_le_arakelovMulHeight _) (by positivity)

/-- **A uniform lower bound for the absolute twisted height** (RT96 Prop. 4.1 with RT's `H_1 ≥ 1`):
`H_A(x) ≥ c ^ {-1 / [K : ℚ]}` at every nonzero point, with `c = compConst 1 A`. -/
theorem compConst_rpow_neg_le_absMulHeight {x : ι → Ω} (hx : x ≠ 0) :
    (1 : Twist K ι).compConst A ^ (-((finrank ℚ K : ℝ))⁻¹) ≤ A.absMulHeight x := by
  have : Nonempty ι := (Function.ne_iff.mp hx).nonempty
  have hc := Real.rpow_pos_of_pos ((1 : Twist K ι).compConst_pos A) ((finrank ℚ K : ℝ))⁻¹
  rw [Real.rpow_neg ((1 : Twist K ι).compConst_nonneg A), inv_le_iff_one_le_mul₀' hc]
  exact (one_le_absMulHeight_one hx).trans
    ((1 : Twist K ι).absMulHeight_le_compConst_rpow_mul A x)

theorem absMulHeight_nonneg (x : ι → Ω) : 0 ≤ A.absMulHeight x := by
  have := numberField_adjoin_range (K := K) x
  unfold absMulHeight
  exact Real.rpow_nonneg (mulHeight_nonneg _ _) _

/-! ### The absolute minima

RT96 Def. 6.1: `μ_i(A)` is the infimum of the `μ` for which there are `i` points with algebraic
coordinates, linearly independent over the algebraic closure of `K`, of twisted height at most `μ`.
Over the algebraic closure the infimum need not be attained —
Northcott's theorem needs a bound on the degree — so the minima are infima, and what replaces
attainment is `exists_linearIndependent_absMulHeight_lt`.
-/

variable (Ω) in
/-- The set whose infimum is the `i`-th absolute minimum: the `μ` for which there are `i` points of
`Ωⁿ`, linearly independent over `Ω`, of absolute twisted height at most `μ`. -/
def absMinimumSet (i : ℕ) : Set ℝ :=
  {μ | ∃ x : Fin i → ι → Ω, LinearIndependent Ω x ∧ ∀ j, A.absMulHeight (x j) ≤ μ}

variable (Ω) in
/-- **The `i`-th absolute minimum** of a twist (RT96 Def. 6.1), over `Ω`; for
`Ω = AlgebraicClosure K` this is RT's `μ_i(A)`. It is meaningful for `1 ≤ i ≤ n`: for `i = 0` the
set is all of `ℝ` and for `i > n` it is empty, and the value is the junk `0` in both cases. -/
noncomputable def absMinimum (i : ℕ) : ℝ :=
  sInf (A.absMinimumSet Ω i)

theorem mem_absMinimumSet {i : ℕ} {μ : ℝ} : μ ∈ A.absMinimumSet Ω i ↔
    ∃ x : Fin i → ι → Ω, LinearIndependent Ω x ∧ ∀ j, A.absMulHeight (x j) ≤ μ :=
  Iff.rfl

/-- Up to `i = n` there are `i` independent points: the standard basis vectors. -/
theorem absMinimumSet_nonempty {i : ℕ} (hi : i ≤ Fintype.card ι) :
    (A.absMinimumSet Ω i).Nonempty := by
  let e : Fin i ↪ ι := (Fin.castLEEmb hi).trans (Fintype.equivFin ι).symm.toEmbedding
  let x : Fin i → ι → Ω := Pi.basisFun Ω ι ∘ e
  exact ⟨∑ j, A.absMulHeight (x j), x, (Pi.basisFun Ω ι).linearIndependent.comp e e.injective,
    fun j ↦ single_le_sum (f := fun j ↦ A.absMulHeight (x j))
      (fun k _ ↦ A.absMulHeight_nonneg _) (mem_univ j)⟩

/-- Every height bound for `i ≥ 1` independent points is at least the lower bound of
`compConst_rpow_neg_le_absMulHeight`. -/
theorem compConst_rpow_neg_le_of_mem {i : ℕ} (hi : 0 < i) {μ : ℝ}
    (hμ : μ ∈ A.absMinimumSet Ω i) :
    (1 : Twist K ι).compConst A ^ (-((finrank ℚ K : ℝ))⁻¹) ≤ μ := by
  obtain ⟨x, hx, hμ⟩ := A.mem_absMinimumSet.mp hμ
  have h0 : x ⟨0, hi⟩ ≠ 0 := LinearIndependent.ne_zero ⟨0, hi⟩ hx
  exact (A.compConst_rpow_neg_le_absMulHeight h0).trans (hμ ⟨0, hi⟩)

theorem bddBelow_absMinimumSet {i : ℕ} (hi : 0 < i) : BddBelow (A.absMinimumSet Ω i) :=
  ⟨_, fun _ hμ ↦ A.compConst_rpow_neg_le_of_mem hi hμ⟩

/-- `i` independent points of height at most `μ` bound the `i`-th absolute minimum by `μ`. -/
theorem absMinimum_le {i : ℕ} (hi : 0 < i) {x : Fin i → ι → Ω} (hx : LinearIndependent Ω x)
    {μ : ℝ} (h : ∀ j, A.absMulHeight (x j) ≤ μ) : A.absMinimum Ω i ≤ μ :=
  csInf_le (A.bddBelow_absMinimumSet hi) ⟨x, hx, h⟩

/-- The first absolute minimum is at most the height of any nonzero point. -/
theorem absMinimum_one_le {x : ι → Ω} (hx : x ≠ 0) : A.absMinimum Ω 1 ≤ A.absMulHeight x :=
  A.absMinimum_le one_pos (x := fun _ ↦ x) (linearIndependent_unique_iff.mpr hx) fun _ ↦ le_rfl

/-- **Near-attainment of the absolute minima.** Above the `i`-th absolute minimum there are `i`
linearly independent points of smaller height. -/
theorem exists_linearIndependent_absMulHeight_lt {i : ℕ} (hi : i ≤ Fintype.card ι) {μ : ℝ}
    (hμ : A.absMinimum Ω i < μ) :
    ∃ x : Fin i → ι → Ω, LinearIndependent Ω x ∧ ∀ j, A.absMulHeight (x j) < μ := by
  obtain ⟨ν, ⟨x, hx, hν⟩, hνμ⟩ := exists_lt_of_csInf_lt (A.absMinimumSet_nonempty hi) hμ
  exact ⟨x, hx, fun j ↦ (hν j).trans_lt hνμ⟩

/-- **The absolute minima increase**: `μ_i(A) ≤ μ_j(A)` for `1 ≤ i ≤ j ≤ n`. -/
theorem absMinimum_le_absMinimum {i j : ℕ} (hi : 0 < i) (hij : i ≤ j)
    (hj : j ≤ Fintype.card ι) : A.absMinimum Ω i ≤ A.absMinimum Ω j := by
  refine csInf_le_csInf (A.bddBelow_absMinimumSet hi) (A.absMinimumSet_nonempty hj) ?_
  rintro μ ⟨x, hx, hμ⟩
  exact ⟨x ∘ Fin.castLE hij, hx.comp _ (Fin.castLE_injective hij), fun k ↦ hμ _⟩

/-- **A lower bound for the absolute minima**, uniform in `i`: `μ_i(A) ≥ c ^ {-1/[K:ℚ]}` with
`c = compConst 1 A`. -/
theorem compConst_rpow_neg_le_absMinimum {i : ℕ} (hi0 : 0 < i) (hi : i ≤ Fintype.card ι) :
    (1 : Twist K ι).compConst A ^ (-((finrank ℚ K : ℝ))⁻¹) ≤ A.absMinimum Ω i :=
  le_csInf (A.absMinimumSet_nonempty hi) fun _ hμ ↦ A.compConst_rpow_neg_le_of_mem hi0 hμ

/-- **The absolute minima are positive.** -/
theorem absMinimum_pos {i : ℕ} (hi0 : 0 < i) (hi : i ≤ Fintype.card ι) :
    0 < A.absMinimum Ω i :=
  have : Nonempty ι := Fintype.card_pos_iff.mp (hi0.trans_le hi)
  (Real.rpow_pos_of_pos ((1 : Twist K ι).compConst_pos A) _).trans_le
    (A.compConst_rpow_neg_le_absMinimum hi0 hi)

end Absolute

end Twist

end NumberField

end
end IntervalSource1

-- Upstream file QuantitativeSubspace/FormHeight.lean
section IntervalSource2
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.


/-!
# Twisted heights from systems of linear forms

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, §2.2, after J.-H. Evertse and H. P. Schlickewei, *A
quantitative version of the Absolute Subspace Theorem*, J. reine angew. Math. **548** (2002),
21–127, (7.3). For a number field `K`, a system `L = (L_i^{(v)})` of linear forms with
coefficients in `K`, linearly independent at every place `v` and finitely many distinct overall,
and positive weights `A_iv`, almost all `1`, the twisted height of an algebraic point `x` is

```text
H_{L,A}(x) = ∏_{w ∈ M_E} max_i ‖L_i^{(w)}(x)‖_w / A_iw,   A_iw = A_iv ^ d(w|v),
```

with `E ⊇ K` any number field containing the coordinates, `‖·‖_w` normalized, the **max norm at
every place** (RT96's ℓ² norm at the infinite places is `NumberField.Twist`), and `L^{(w)}` the
system at the place of `K` below `w`. EF13's `H_{L,c,Q}` (2.13)–(2.15) is the case
`A_iv = Q ^ c_iv`.

## Normalization

Everything is first relative to `E`, in Mathlib's normalization of places: the factor at an
infinite place `w` is raised to its multiplicity, a finite place `w` is Mathlib's absolute value
(already of local degree over `ℚ`), and the absolute height is the `[E : ℚ]`-th root, as for
`NumberField.Twist.absMulHeight`. In that normalization the weight of `(L, A)` at a place `v` of
`K` is recorded **relatively** too: `NumberField.FormWeight.arch v i` is the size `a_iv` with
`‖·‖_v`-weight `A_iv = a_iv ^ {mult v / [K : ℚ]}`, and `NumberField.FormWeight.fin v i` is `a_iv`
with `A_iv = a_iv ^ {1 / [K : ℚ]}`. So ES02's hypothesis (7.4), `A_iv = ‖α_iv‖_v`, is
`a_iv = v α_iv` read with Mathlib's absolute values. Above `v`, the weight at a finite place `w` of
`E` is `a_iv ^ (local degree of w over K)`, at an infinite place `w` it is `a_iv` with the
exponent `mult w` of the whole factor.

## Main definitions

* `NumberField.FormSystem K ι`: the forms, a matrix over `K` for each infinite and each finite
  place of `K`, invertible, finitely many distinct ones (EF13 (2.4)–(2.6)).
* `NumberField.FormWeight K ι`: positive weights, `1` at all but finitely many finite places
  (EF13 (2.7)).
* `NumberField.FormSystem.mulHeight`, `NumberField.FormSystem.absMulHeight`: the twisted height,
  relative to a number field and absolute on `Ωⁿ` for `Ω` algebraic over `K`.
* `NumberField.FormExponent K ι`, `NumberField.FormExponent.weight`: EF13's exponents `c_iv` and
  the weights `Q ^ c_iv`; `L.absMulHeight (c.weight hQ)` is EF13's `H_{L,c,Q}`.
* `NumberField.FormSystem.comp L P`: the system `L ∘ P` for `P ∈ GLₙ(K)`.
* `NumberField.FormSystem.absDet`: `Δ_L` of EF13 (2.11).
* `NumberField.FormSystem.forms`, `NumberField.FormSystem.absFormHeight`: the distinct forms
  `L_1, …, L_r` and `H_L` of EF13 (2.12).

## Main results

* `NumberField.FinitePlace.localDegree_tower`: local degrees multiply in towers.
* `NumberField.FormSystem.mulHeight_algebraMap`: over `F ⊇ E` the height is raised to `[F : E]`,
  EF13's "independent of the choice of `E`".
* `NumberField.FormSystem.mulHeight_smul`, `NumberField.FormSystem.absMulHeight_smul`: invariance
  under scaling, by the product formula.
* `NumberField.FormSystem.absMulHeight_algHom`, `NumberField.FormSystem.absMulHeight_algEquiv`:
  the absolute height is computed in any field of definition, and it is invariant under
  `Gal(Ω / K)` (EF13 Lemma 4.1, ES02 Lemma 4.1).
* `NumberField.FormSystem.absMulHeight_of_scale`,
  `NumberField.FormSystem.absMulHeight_weight_of_sub`: EF13 Lemma 7.2 (i), rescaling the weights
  place by place.
* `NumberField.FormSystem.absMulHeight_comp`, `NumberField.FormSystem.absDet_comp`: EF13 Lemma 7.3
  (i), (iv).
* `NumberField.FormSystem.absDet_le_absFormHeight`,
  `NumberField.FormSystem.absFormHeight_rpow_le_absDet`: EF13 (7.4),
  `H_L ^ {1 - C(r, n)} ≤ Δ_L ≤ H_L`. The count `C(r, n)` comes from the squared determinants,
  which depend only on the set of rows (`card_detSq_le`).
* `NumberField.FormSystem.one_le_absMulHeight` (general weights) and
  `NumberField.FormSystem.le_absMulHeight_weight` (EF13 Lemma 7.1):
  `H_{L,c,Q}(x) ≥ n⁻¹ H_L ^ {-C(r, n)} Q ^ {-θ}`, by Cramer's rule in row form
  (`mul_adjugate_apply_eq_det_updateRow`) and the product formula.

This is milestone Q2.4a of `QuantitativeSubspace/README.md`.
-/



open Finset Function Module Matrix IsDedekindDomain

namespace NumberField

namespace FinitePlace

variable {K E F : Type*} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
  [Field F] [NumberField F] [Algebra K F] [Algebra E F] [IsScalarTower K E F]

omit [NumberField K] in
/-- **Local degrees multiply in towers**: `[F_w : K_v] = [F_w : E_u] [E_u : K_v]`. -/
theorem localDegree_tower (w : FinitePlace F) :
    w.localDegree K = w.localDegree E * (w.under E).localDegree K := by
  have : IsScalarTower (𝓞 K) (𝓞 E) (𝓞 F) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ RingOfIntegers.ext <| by
      exact IsScalarTower.algebraMap_apply K E F (x : K)
  have : w.maximalIdeal.asIdeal.LiesOver (w.under E).maximalIdeal.asIdeal := liesOver_under w
  unfold localDegree
  rw [Ideal.ramificationIdx_tower (r := w.maximalIdeal.asIdeal)
      (q := (w.under E).maximalIdeal.asIdeal),
    Ideal.inertiaDeg_tower (r := w.maximalIdeal.asIdeal) (q := (w.under E).maximalIdeal.asIdeal)]
  ring

end FinitePlace

variable (K : Type*) [Field K] [NumberField K] (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- **A system of linear forms** over `K` in the sense of EF13 (2.4)–(2.6): at each place of `K`
a matrix over `K` whose rows are the forms `L_1^{(v)}, …, L_n^{(v)}`, invertible, with finitely
many distinct matrices at the finite places (the infinite places are finitely many anyway). -/
structure FormSystem where
  /-- The forms at the infinite places. -/
  arch : InfinitePlace K → Matrix ι ι K
  arch_det_ne_zero : ∀ v, (arch v).det ≠ 0
  /-- The forms at the finite places. -/
  fin : FinitePlace K → Matrix ι ι K
  fin_det_ne_zero : ∀ v, (fin v).det ≠ 0
  finite_range_fin : (Set.range fin).Finite

/-- **Weights** for a system of linear forms, in the relative normalization of the module doc:
positive reals at every place of `K` and for every index, `1` at all but finitely many finite
places (EF13 (2.7)). -/
structure FormWeight where
  /-- The weights at the infinite places. -/
  arch : InfinitePlace K → ι → ℝ
  arch_pos : ∀ v i, 0 < arch v i
  /-- The weights at the finite places. -/
  fin : FinitePlace K → ι → ℝ
  fin_pos : ∀ v i, 0 < fin v i
  finite_setOf_fin_ne_one : {v | fin v ≠ 1}.Finite

namespace FormSystem

variable {K ι} (L : FormSystem K ι) (a : FormWeight K ι)
variable {E F : Type*} [Field E] [NumberField E] [Algebra K E]
  [Field F] [NumberField F] [Algebra K F] [Algebra E F] [IsScalarTower K E F]

/-- The local factor at an infinite place `w` of `E`, before raising to `mult w`: the largest
`|L_i^{(v)}(x)|_w / a_iv`, `v` the place of `K` below `w`. -/
noncomputable def archFactor (w : InfinitePlace E) (x : ι → E) : ℝ :=
  ⨆ i, w ((((L.arch (w.comap (algebraMap K E))).map (algebraMap K E)) *ᵥ x) i) /
    a.arch (w.comap (algebraMap K E)) i

/-- The local factor at a finite place `w` of `E`: the largest `w (L_i^{(v)}(x)) / a_iv ^ e`,
`v` the place of `K` below `w` and `e` the local degree of `w` over `K`. -/
noncomputable def finFactor (w : FinitePlace E) (x : ι → E) : ℝ :=
  ⨆ i, w ((((L.fin (w.under K)).map (algebraMap K E)) *ᵥ x) i) /
    a.fin (w.under K) i ^ w.localDegree K

/-- **The twisted height** of `x : ι → E` relative to `E`. -/
noncomputable def mulHeight (x : ι → E) : ℝ :=
  (∏ w : InfinitePlace E, L.archFactor a w x ^ w.mult) * ∏ᶠ w : FinitePlace E, L.finFactor a w x

omit [NumberField E] in
theorem archFactor_nonneg (w : InfinitePlace E) (x : ι → E) : 0 ≤ L.archFactor a w x :=
  Real.iSup_nonneg fun i ↦ div_nonneg (apply_nonneg _ _) (a.arch_pos _ i).le

theorem finFactor_nonneg (w : FinitePlace E) (x : ι → E) : 0 ≤ L.finFactor a w x :=
  Real.iSup_nonneg fun i ↦ div_nonneg (apply_nonneg _ _) (pow_nonneg (a.fin_pos _ i).le _)

omit [NumberField E] in
@[simp] theorem archFactor_zero (w : InfinitePlace E) : L.archFactor a w (0 : ι → E) = 0 := by
  simp only [archFactor, Matrix.mulVec_zero, Pi.zero_apply, map_zero, zero_div,
    Real.iSup_const_zero]

@[simp] theorem mulHeight_zero : L.mulHeight a (0 : ι → E) = 0 := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  rw [mulHeight, Finset.prod_eq_zero (mem_univ w) (by simp [InfinitePlace.mult_ne_zero]),
    zero_mul]

/-! ### Reading a point over a larger field -/

omit [NumberField E] [NumberField F] in
theorem archFactor_algebraMap (w : InfinitePlace F) (x : ι → E) :
    L.archFactor a w (algebraMap E F ∘ x) = L.archFactor a (w.comap (algebraMap E F)) x := by
  have hc : (w.comap (algebraMap E F)).comap (algebraMap K E) = w.comap (algebraMap K F) := by
    rw [← InfinitePlace.comap_comp, ← IsScalarTower.algebraMap_eq]
  rw [archFactor, archFactor, hc]
  refine iSup_congr fun i ↦ ?_
  have hmap : (L.arch (w.comap (algebraMap K F))).map (algebraMap K F) =
      ((L.arch (w.comap (algebraMap K F))).map (algebraMap K E)).map (algebraMap E F) := by
    rw [Matrix.map_map, IsScalarTower.algebraMap_eq K E F]
    rfl
  rw [hmap, ← RingHom.map_mulVec, InfinitePlace.comap_apply]

private theorem iSup_pow {κ : Type*} [Finite κ] {f : κ → ℝ} (hf : ∀ i, 0 ≤ f i) {k : ℕ}
    (hk : 0 < k) : (⨆ i, f i) ^ k = ⨆ i, f i ^ k := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [zero_pow hk.ne']
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := f)
  refine le_antisymm ?_ (ciSup_le fun j ↦ ?_)
  · rw [← hi]
    exact Finite.le_ciSup_of_le i le_rfl
  · exact pow_le_pow_left₀ (hf j) (Finite.le_ciSup_of_le j le_rfl) k

theorem finFactor_algebraMap (w : FinitePlace F) (x : ι → E) :
    L.finFactor a w (algebraMap E F ∘ x) = L.finFactor a (w.under E) x ^ w.localDegree E := by
  rw [finFactor, finFactor,
    iSup_pow (fun i ↦ div_nonneg (apply_nonneg _ _) (pow_nonneg (a.fin_pos _ i).le _))
      (w.localDegree_pos (K := E)),
    ← FinitePlace.under_under (K := K) (E := E) w]
  refine iSup_congr fun i ↦ ?_
  have hmap : (L.fin ((w.under E).under K)).map (algebraMap K F) =
      ((L.fin ((w.under E).under K)).map (algebraMap K E)).map (algebraMap E F) := by
    rw [Matrix.map_map, IsScalarTower.algebraMap_eq K E F]
    rfl
  rw [hmap, ← RingHom.map_mulVec, FinitePlace.apply_algebraMap w (w.under E), div_pow,
    ← pow_mul, FinitePlace.localDegree_tower (K := K) (E := E) w,
    Nat.mul_comm (w.localDegree E)]

/-- At a finite place where the weights are `1` and every nonzero coordinate of the transformed
point is a unit, the local factor is `1`. -/
private theorem finFactor_eq_one {w : FinitePlace E} {x : ι → E}
    (hne : ((L.fin (w.under K)).map (algebraMap K E)) *ᵥ x ≠ 0)
    (ha : a.fin (w.under K) = 1)
    (hw : ∀ i, (((L.fin (w.under K)).map (algebraMap K E)) *ᵥ x) i ≠ 0 →
      w ((((L.fin (w.under K)).map (algebraMap K E)) *ᵥ x) i) = 1) :
    L.finFactor a w x = 1 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have : Nonempty ι := ⟨i₀⟩
  rw [finFactor, ha]
  simp only [Pi.one_apply, one_pow, div_one]
  refine le_antisymm (ciSup_le fun i ↦ ?_) (Finite.le_ciSup_of_le i₀ (hw i₀ hi₀).ge)
  rcases eq_or_ne ((((L.fin (w.under K)).map (algebraMap K E)) *ᵥ x) i) 0 with h | h
  · simp [h]
  · exact (hw i h).le

omit [NumberField K] [NumberField E] in
theorem mulVec_ne_zero_of_det_ne_zero {M : Matrix ι ι K} (hM : M.det ≠ 0) {x : ι → E}
    (hx : x ≠ 0) : M.map (algebraMap K E) *ᵥ x ≠ 0 := by
  have hdet : (M.map (algebraMap K E)).det ≠ 0 := by
    rw [show (M.map (algebraMap K E)).det = algebraMap K E M.det from (RingHom.map_det _ _).symm]
    exact (map_ne_zero _).mpr hM
  exact fun h ↦ hx (Matrix.eq_zero_of_mulVec_eq_zero hdet h)

theorem hasFiniteMulSupport_finFactor {x : ι → E} (hx : x ≠ 0) :
    (fun w : FinitePlace E ↦ L.finFactor a w x).HasFiniteMulSupport := by
  classical
  have hbad : {w : FinitePlace E | a.fin (w.under K) ≠ 1}.Finite := by
    refine (a.finite_setOf_fin_ne_one.biUnion fun v _ ↦ FinitePlace.finite_placesOver E v).subset
      fun w hw ↦ Set.mem_biUnion hw ?_
    exact FinitePlace.mem_placesOver.mpr (FinitePlace.liesOver_under (K := K) w)
  have hcoord : ∀ (M : Set.range L.fin) (i : ι),
      {w : FinitePlace E | ((M.1.map (algebraMap K E)) *ᵥ x) i ≠ 0 ∧
        w (((M.1.map (algebraMap K E)) *ᵥ x) i) ≠ 1}.Finite := by
    intro M i
    by_cases h : ((M.1.map (algebraMap K E)) *ᵥ x) i = 0
    · simp [h]
    · exact (FinitePlace.hasFiniteMulSupport h).subset fun w hw ↦ hw.2
  have : Finite (Set.range L.fin) := L.finite_range_fin
  refine (hbad.union (Set.finite_iUnion fun M : Set.range L.fin ↦
    Set.finite_iUnion fun i ↦ hcoord M i)).subset fun w hw ↦ ?_
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_not, not_exists,
    not_and] at hcon
  exact hw (L.finFactor_eq_one a
    (mulVec_ne_zero_of_det_ne_zero (L.fin_det_ne_zero _) hx) hcon.1
    fun i hi ↦ hcon.2 ⟨_, w.under K, rfl⟩ i hi)

/-- **The twisted height over `F` is the `[F : E]`-th power of the twisted height over `E`.** -/
theorem mulHeight_algebraMap (x : ι → E) :
    L.mulHeight a (algebraMap E F ∘ x) = L.mulHeight a x ^ finrank E F := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hz : (algebraMap E F ∘ (0 : ι → E)) = 0 := funext fun _ ↦ by simp
    rw [hz, mulHeight_zero, mulHeight_zero, zero_pow finrank_pos.ne']
  rw [mulHeight, mulHeight, mul_pow]
  congr 1
  · exact prod_infinitePlace_pow_mult_eq (fun v ↦ L.archFactor a v x)
      (fun w ↦ L.archFactor a w (algebraMap E F ∘ x))
      fun φ ↦ by rw [archFactor_algebraMap]; rfl
  · simp_rw [finFactor_algebraMap]
    exact FinitePlace.finprod_under_pow_localDegree _ (L.hasFiniteMulSupport_finFactor a hx)

/-! ### Scaling and positivity -/

omit [NumberField E] in
theorem archFactor_smul (w : InfinitePlace E) (c : E) (x : ι → E) :
    L.archFactor a w (c • x) = w c * L.archFactor a w x := by
  rw [archFactor, archFactor, Matrix.mulVec_smul,
    Real.mul_iSup_of_nonneg (apply_nonneg _ _)]
  simp [mul_div_assoc]

theorem finFactor_smul (w : FinitePlace E) (c : E) (x : ι → E) :
    L.finFactor a w (c • x) = w c * L.finFactor a w x := by
  rw [finFactor, finFactor, Matrix.mulVec_smul, Real.mul_iSup_of_nonneg (apply_nonneg _ _)]
  simp [mul_div_assoc]

/-- **The twisted height is invariant under scaling**, by the product formula. -/
theorem mulHeight_smul (x : ι → E) {c : E} (hc : c ≠ 0) :
    L.mulHeight a (c • x) = L.mulHeight a x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [smul_zero]
  have hprod := prod_abs_eq_one hc
  rw [mulHeight, mulHeight]
  simp_rw [archFactor_smul, finFactor_smul, mul_pow]
  rw [Finset.prod_mul_distrib,
    finprod_mul_distrib (FinitePlace.hasFiniteMulSupport hc) (L.hasFiniteMulSupport_finFactor a hx)]
  calc (∏ w : InfinitePlace E, w c ^ w.mult) * (∏ w, L.archFactor a w x ^ w.mult) *
        ((∏ᶠ w : FinitePlace E, w c) * ∏ᶠ w, L.finFactor a w x)
      = ((∏ w : InfinitePlace E, w c ^ w.mult) * ∏ᶠ w : FinitePlace E, w c) *
        ((∏ w, L.archFactor a w x ^ w.mult) * ∏ᶠ w, L.finFactor a w x) := by ring
    _ = _ := by rw [hprod, one_mul]

omit [NumberField E] in
theorem archFactor_pos {x : ι → E} (hx : x ≠ 0) (w : InfinitePlace E) :
    0 < L.archFactor a w x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (mulVec_ne_zero_of_det_ne_zero (L.arch_det_ne_zero
    (w.comap (algebraMap K E))) hx)
  simp only [Pi.zero_apply] at hi
  unfold archFactor
  exact (div_pos (InfinitePlace.pos_iff.mpr hi) (a.arch_pos _ i)).trans_le
    (Finite.le_ciSup_of_le i le_rfl)

theorem finFactor_pos {x : ι → E} (hx : x ≠ 0) (w : FinitePlace E) : 0 < L.finFactor a w x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (mulVec_ne_zero_of_det_ne_zero (L.fin_det_ne_zero
    (w.under K)) hx)
  simp only [Pi.zero_apply] at hi
  unfold finFactor
  exact (div_pos (FinitePlace.pos_iff.mpr hi) (pow_pos (a.fin_pos _ i) _)).trans_le
    (Finite.le_ciSup_of_le i le_rfl)

/-- **The twisted height of a nonzero point is positive.** -/
theorem mulHeight_pos {x : ι → E} (hx : x ≠ 0) : 0 < L.mulHeight a x := by
  refine mul_pos (Finset.prod_pos fun w _ ↦ pow_pos (L.archFactor_pos a hx w) _) ?_
  rw [finprod_eq_prod_of_mulSupport_subset _
    (Set.Finite.coe_toFinset (L.hasFiniteMulSupport_finFactor a hx)).symm.subset]
  exact Finset.prod_pos fun w _ ↦ L.finFactor_pos a hx w

theorem mulHeight_nonneg (x : ι → E) : 0 ≤ L.mulHeight a x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [mulHeight_zero]
  · exact (L.mulHeight_pos a hx).le

/-! ### The absolute twisted height -/

section Absolute

open IntermediateField

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- **The absolute twisted height** of `x : ι → Ω`: the twisted height relative to
`K(x₀, x₁, …)`, taken to the power `1 / [K(x₀, x₁, …) : ℚ]`. -/
noncomputable def absMulHeight (x : ι → Ω) : ℝ :=
  haveI := Twist.numberField_adjoin_range (K := K) x
  L.mulHeight a (fun i ↦ (⟨x i, subset_adjoin K _ ⟨i, rfl⟩⟩ : adjoin K (Set.range x))) ^
    ((finrank ℚ (adjoin K (Set.range x)) : ℝ))⁻¹

private theorem rpow_inv_natCast_mul {b : ℝ} (hb : 0 ≤ b) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (b ^ n) ^ (((m * n : ℕ) : ℝ))⁻¹ = b ^ ((m : ℝ))⁻¹ := by
  rw [← Real.rpow_natCast b n, ← Real.rpow_mul hb]
  congr 1
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  push_cast
  field_simp

/-- **The absolute twisted height computed in a field of definition.** -/
theorem absMulHeight_eq_of_mem {E : IntermediateField K Ω} [NumberField E] {x : ι → Ω}
    (hx : ∀ i, x i ∈ E) :
    L.absMulHeight a x = L.mulHeight a (fun i ↦ (⟨x i, hx i⟩ : E)) ^ ((finrank ℚ E : ℝ))⁻¹ := by
  have hFE : adjoin K (Set.range x) ≤ E := adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hx i)
  have := Twist.numberField_adjoin_range (K := K) x
  let : Algebra (adjoin K (Set.range x)) E := (inclusion hFE).toAlgebra
  have : IsScalarTower K (adjoin K (Set.range x)) E :=
    IsScalarTower.of_algebraMap_eq fun r ↦ ((inclusion hFE).commutes r).symm
  have : IsScalarTower ℚ (adjoin K (Set.range x)) E :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (map_ratCast (inclusion hFE) r).symm
  have : Module.Finite (adjoin K (Set.range x)) E :=
    Module.Finite.of_restrictScalars_finite ℚ _ E
  have hcomp : (algebraMap (adjoin K (Set.range x)) E) ∘
      (fun i ↦ (⟨x i, subset_adjoin K _ ⟨i, rfl⟩⟩ : adjoin K (Set.range x)))
      = fun i ↦ (⟨x i, hx i⟩ : E) := rfl
  rw [absMulHeight, ← hcomp, mulHeight_algebraMap,
    ← Module.finrank_mul_finrank ℚ (adjoin K (Set.range x)) E,
    rpow_inv_natCast_mul (L.mulHeight_nonneg a _)
      (Module.finrank_pos (R := ℚ) (M := adjoin K (Set.range x))).ne'
      (Module.finrank_pos (R := adjoin K (Set.range x)) (M := E)).ne']

/-- **The absolute twisted height through any `K`-embedding** of a number field into `Ω`. -/
theorem absMulHeight_algHom {F : Type*} [Field F] [NumberField F] [Algebra K F] (f : F →ₐ[K] Ω)
    (y : ι → F) : L.absMulHeight a (f ∘ y) = L.mulHeight a y ^ ((finrank ℚ F : ℝ))⁻¹ := by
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
  rw [L.absMulHeight_eq_of_mem a hx, hcomp, mulHeight_algebraMap, h1, pow_one, ← hKF, ← hKG, hFG]

/-- **The absolute twisted height of a point of `Kⁿ`.** -/
theorem absMulHeight_algebraMap (y : ι → K) :
    L.absMulHeight a (algebraMap K Ω ∘ y) = L.mulHeight a y ^ ((finrank ℚ K : ℝ))⁻¹ :=
  L.absMulHeight_algHom a (Algebra.ofId K Ω) y

/-- **Invariance under `K`-endomorphisms of `Ω`**: `H(σ x) = H(x)`. -/
theorem absMulHeight_comp_algHom (σ : Ω →ₐ[K] Ω) (x : ι → Ω) :
    L.absMulHeight a (σ ∘ x) = L.absMulHeight a x := by
  have := Twist.numberField_adjoin_range (K := K) x
  set y : ι → adjoin K (Set.range x) := fun i ↦ ⟨x i, subset_adjoin K _ ⟨i, rfl⟩⟩
  have hσ : (σ : Ω → Ω) ∘ x = (σ.comp (adjoin K (Set.range x)).val) ∘ y := rfl
  rw [hσ, absMulHeight_algHom, absMulHeight]

/-- **Galois invariance** (EF13 Lemma 4.1, ES02 Lemma 4.1): `H(σ x) = H(x)` for every
`K`-automorphism `σ` of `Ω`. -/
theorem absMulHeight_algEquiv (σ : Ω ≃ₐ[K] Ω) (x : ι → Ω) :
    L.absMulHeight a (σ ∘ x) = L.absMulHeight a x :=
  L.absMulHeight_comp_algHom a (σ : Ω →ₐ[K] Ω) x

/-- The absolute twisted height of a nonzero point is positive. -/
theorem absMulHeight_pos {x : ι → Ω} (hx : x ≠ 0) : 0 < L.absMulHeight a x := by
  have := Twist.numberField_adjoin_range (K := K) x
  refine Real.rpow_pos_of_pos (L.mulHeight_pos a fun h ↦ hx (funext fun i ↦ ?_)) _
  simpa using congrArg Subtype.val (congrFun h i)

theorem absMulHeight_nonneg (x : ι → Ω) : 0 ≤ L.absMulHeight a x := by
  have := Twist.numberField_adjoin_range (K := K) x
  exact Real.rpow_nonneg (L.mulHeight_nonneg a _) _

/-- **The absolute twisted height is invariant under scaling.** -/
theorem absMulHeight_smul (x : ι → Ω) {c : Ω} (hc : c ≠ 0) :
    L.absMulHeight a (c • x) = L.absMulHeight a x := by
  set E := adjoin K (insert c (Set.range x))
  have : NumberField E := by
    have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
    have : FiniteDimensional K E :=
      finiteDimensional_adjoin fun y _ ↦ (Algebra.IsAlgebraic.isAlgebraic (R := K) y).isIntegral
    exact { to_finiteDimensional := Module.Finite.trans K _ }
  have hcE : c ∈ E := subset_adjoin K _ (Set.mem_insert _ _)
  have hxE : ∀ i, x i ∈ E := fun i ↦ subset_adjoin K _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hcxE : ∀ i, (c • x) i ∈ E := fun i ↦ E.mul_mem hcE (hxE i)
  rw [L.absMulHeight_eq_of_mem a hcxE, L.absMulHeight_eq_of_mem a hxE]
  have : (fun i ↦ (⟨(c • x) i, hcxE i⟩ : E)) = (⟨c, hcE⟩ : E) • fun i ↦ ⟨x i, hxE i⟩ := rfl
  rw [this, L.mulHeight_smul a _ fun h ↦ hc (congrArg Subtype.val h)]

end Absolute

/-! ### Rescaling the weights place by place (EF13 Lemma 7.2) -/

section Rescale

open IntermediateField

variable {a b : FormWeight K ι} {s : InfinitePlace K → ℝ} {r : FinitePlace K → ℝ}

private theorem iSup_div_const {κ : Type*} (f : κ → ℝ) {t : ℝ} (ht : 0 < t) :
    (⨆ i, f i / t) = (⨆ i, f i) / t := by
  rw [div_eq_inv_mul, Real.mul_iSup_of_nonneg (inv_nonneg.mpr ht.le)]
  simp [div_eq_inv_mul]

omit [NumberField E] in
theorem archFactor_of_scale (hs : ∀ v, 0 < s v) (harch : ∀ v i, b.arch v i = a.arch v i * s v)
    (w : InfinitePlace E) (x : ι → E) :
    L.archFactor b w x = L.archFactor a w x / s (w.comap (algebraMap K E)) := by
  rw [archFactor, archFactor, ← iSup_div_const _ (hs _)]
  simp_rw [harch, div_div]

theorem finFactor_of_scale (hr : ∀ v, 0 < r v) (hfin : ∀ v i, b.fin v i = a.fin v i * r v)
    (w : FinitePlace E) (x : ι → E) :
    L.finFactor b w x = L.finFactor a w x / r (w.under K) ^ w.localDegree K := by
  rw [finFactor, finFactor, ← iSup_div_const _ (pow_pos (hr _) _)]
  simp_rw [hfin, mul_pow, div_div]

/-- **Rescaling the weights at each place by a common factor** divides the relative height by
the `[E : K]`-th power of the product of the factors. With `s_v = Q ^ {-θ_v [K:ℚ] / mult v}` and
`r_v = Q ^ {-θ_v [K:ℚ]}` this is EF13 Lemma 7.2 (i). -/
theorem mulHeight_of_scale (hs : ∀ v, 0 < s v) (hr : ∀ v, 0 < r v)
    (hrf : r.HasFiniteMulSupport) (harch : ∀ v i, b.arch v i = a.arch v i * s v)
    (hfin : ∀ v i, b.fin v i = a.fin v i * r v) (x : ι → E) :
    L.mulHeight b x =
      L.mulHeight a x / ((∏ v, s v ^ v.mult) * ∏ᶠ v, r v) ^ finrank K E := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hS : ∏ w : InfinitePlace E, s (w.comap (algebraMap K E)) ^ w.mult =
      (∏ v, s v ^ v.mult) ^ finrank K E :=
    prod_infinitePlace_pow_mult_eq s (fun w ↦ s (w.comap (algebraMap K E))) fun _ ↦ rfl
  have hR : ∏ᶠ w : FinitePlace E, r (w.under K) ^ w.localDegree K = (∏ᶠ v, r v) ^ finrank K E :=
    FinitePlace.finprod_under_pow_localDegree r hrf
  rw [mulHeight, mulHeight, mul_pow, ← hS, ← hR]
  simp_rw [L.archFactor_of_scale hs harch, L.finFactor_of_scale hr hfin, div_pow]
  rw [Finset.prod_div_distrib, finprod_div_distrib (L.hasFiniteMulSupport_finFactor a hx)
    (FinitePlace.hasFiniteMulSupport_comp_under hrf _)]
  ring

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- `(t ^ [E:K]) ^ {1/[E:ℚ]} = t ^ {1/[K:ℚ]}`. -/
theorem rpow_finrank_inv {E : Type*} [Field E] [NumberField E] [Algebra K E] {t : ℝ}
    (ht : 0 < t) : (t ^ finrank K E) ^ ((finrank ℚ E : ℝ))⁻¹ = t ^ ((finrank ℚ K : ℝ))⁻¹ := by
  have : Module.Finite K E := Module.Finite.of_restrictScalars_finite ℚ K E
  rw [← Module.finrank_mul_finrank ℚ K E, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  congr 1
  have h1 : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have h2 : (finrank K E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  push_cast
  field_simp

/-- **EF13 Lemma 7.2 (i)**, absolute form: rescaling the weights divides the absolute height by
the `[K : ℚ]`-th root of the product of the factors. -/
theorem absMulHeight_of_scale (hs : ∀ v, 0 < s v) (hr : ∀ v, 0 < r v)
    (hrf : r.HasFiniteMulSupport) (harch : ∀ v i, b.arch v i = a.arch v i * s v)
    (hfin : ∀ v i, b.fin v i = a.fin v i * r v) (x : ι → Ω) :
    L.absMulHeight b x = L.absMulHeight a x /
      ((∏ v, s v ^ v.mult) * ∏ᶠ v, r v) ^ ((finrank ℚ K : ℝ))⁻¹ := by
  have := Twist.numberField_adjoin_range (K := K) x
  have : Module.Finite K (adjoin K (Set.range x)) :=
    Module.Finite.of_restrictScalars_finite ℚ K _
  have hT : 0 < (∏ v, s v ^ v.mult) * ∏ᶠ v, r v :=
    mul_pos (Finset.prod_pos fun v _ ↦ pow_pos (hs v) _)
      (by rw [finprod_eq_prod _ hrf]; exact Finset.prod_pos fun v _ ↦ hr v)
  rw [absMulHeight, absMulHeight, L.mulHeight_of_scale hs hr hrf harch hfin,
    Real.div_rpow (L.mulHeight_nonneg a _) (pow_nonneg hT.le _), rpow_finrank_inv hT]

end Rescale

/-! ### Change of coordinates (EF13 Lemma 7.3) -/

section Comp

open IntermediateField

/-- **The system `L ∘ P`** for an invertible matrix `P` over `K`: the forms `L_i^{(v)}(P X)`. -/
noncomputable def comp (P : Matrix ι ι K) (hP : P.det ≠ 0) : FormSystem K ι where
  arch v := L.arch v * P
  arch_det_ne_zero v := by rw [det_mul]; exact mul_ne_zero (L.arch_det_ne_zero v) hP
  fin v := L.fin v * P
  fin_det_ne_zero v := by rw [det_mul]; exact mul_ne_zero (L.fin_det_ne_zero v) hP
  finite_range_fin := (L.finite_range_fin.image (· * P)).subset <| by
    rintro _ ⟨v, rfl⟩
    exact ⟨_, ⟨v, rfl⟩, rfl⟩

variable (P : Matrix ι ι K) (hP : P.det ≠ 0)

/-- **EF13 Lemma 7.3 (i)**, relative form: `H_{L ∘ P}(x) = H_L(P x)`. -/
theorem mulHeight_comp (x : ι → E) :
    (L.comp P hP).mulHeight a x = L.mulHeight a (P.map (algebraMap K E) *ᵥ x) := by
  simp only [mulHeight, archFactor, finFactor, comp, Matrix.map_mul, ← Matrix.mulVec_mulVec]

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- **EF13 Lemma 7.3 (i)**: `H_{L ∘ P}(x) = H_L(P x)` on `Ωⁿ`. -/
theorem absMulHeight_comp (x : ι → Ω) :
    (L.comp P hP).absMulHeight a x = L.absMulHeight a (P.map (algebraMap K Ω) *ᵥ x) := by
  have := Twist.numberField_adjoin_range (K := K) x
  set G := adjoin K (Set.range x)
  set y : ι → G := fun i ↦ ⟨x i, subset_adjoin K _ ⟨i, rfl⟩⟩
  have hx : x = G.val ∘ y := rfl
  have hPx : P.map (algebraMap K Ω) *ᵥ x = G.val ∘ (P.map (algebraMap K G) *ᵥ y) := by
    funext i
    simp [hx, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [hPx, absMulHeight_algHom, hx, absMulHeight_algHom, mulHeight_comp]

end Comp

/-! ### The determinant `Δ_L` -/

section Det

/-- The determinants of the system at the finite places have finite multiplicative support. -/
theorem hasFiniteMulSupport_det_fin :
    (fun v : FinitePlace K ↦ v (L.fin v).det).HasFiniteMulSupport := by
  have hfin : (Set.range fun v ↦ (L.fin v).det).Finite :=
    (L.finite_range_fin.image Matrix.det).subset <| by
      rintro _ ⟨v, rfl⟩
      exact ⟨_, ⟨v, rfl⟩, rfl⟩
  have : Finite (Set.range fun v ↦ (L.fin v).det) := hfin
  refine (Set.finite_iUnion fun d : Set.range (fun v ↦ (L.fin v).det) ↦
    (FinitePlace.hasFiniteMulSupport (K := K) (x := d.1) ?_)).subset fun v hv ↦
      Set.mem_iUnion.mpr ⟨⟨_, v, rfl⟩, hv⟩
  obtain ⟨v, hv⟩ := d.2
  rw [← hv]
  exact L.fin_det_ne_zero v

/-- The determinant of the system relative to `K`: `∏_v |det L^{(v)}|_v`, in the relative
normalization. -/
noncomputable def mulDet : ℝ :=
  (∏ v : InfinitePlace K, v (L.arch v).det ^ v.mult) * ∏ᶠ v : FinitePlace K, v (L.fin v).det

/-- **`Δ_L`** of EF13 (2.11): `∏_{v ∈ M_K} ‖det(L_1^{(v)}, …, L_n^{(v)})‖_v`. -/
noncomputable def absDet : ℝ :=
  L.mulDet ^ ((finrank ℚ K : ℝ))⁻¹

theorem mulDet_pos : 0 < L.mulDet := by
  refine mul_pos (Finset.prod_pos fun v _ ↦ pow_pos
    (InfinitePlace.pos_iff.mpr (L.arch_det_ne_zero v)) _) ?_
  rw [finprod_eq_prod _ L.hasFiniteMulSupport_det_fin]
  exact Finset.prod_pos fun v _ ↦ FinitePlace.pos_iff.mpr (L.fin_det_ne_zero v)

theorem absDet_pos : 0 < L.absDet :=
  Real.rpow_pos_of_pos L.mulDet_pos _

/-- **EF13 Lemma 7.3 (iv)**: `Δ_{L ∘ P} = Δ_L`, by the product formula for `det P`. -/
theorem mulDet_comp (P : Matrix ι ι K) (hP : P.det ≠ 0) : (L.comp P hP).mulDet = L.mulDet := by
  have hprod := prod_abs_eq_one hP
  simp only [mulDet, comp, det_mul, map_mul, mul_pow]
  rw [Finset.prod_mul_distrib, finprod_mul_distrib L.hasFiniteMulSupport_det_fin
    (FinitePlace.hasFiniteMulSupport hP)]
  calc (∏ v : InfinitePlace K, v (L.arch v).det ^ v.mult) *
        (∏ v : InfinitePlace K, v P.det ^ v.mult) *
        ((∏ᶠ v : FinitePlace K, v (L.fin v).det) * ∏ᶠ v : FinitePlace K, v P.det)
      = L.mulDet *
        ((∏ v : InfinitePlace K, v P.det ^ v.mult) * ∏ᶠ v : FinitePlace K, v P.det) := by
        rw [mulDet]; ring
    _ = L.mulDet := by rw [hprod, mul_one]

theorem absDet_comp (P : Matrix ι ι K) (hP : P.det ≠ 0) : (L.comp P hP).absDet = L.absDet := by
  rw [absDet, absDet, mulDet_comp]

end Det

/-! ### The forms of the system and `H_L` (EF13 (2.6), (2.12), (7.4)) -/

section Forms

/-- The set of all forms of the system, `{L_1, …, L_r}` of EF13 (2.6). -/
def formSet : Set (ι → K) := {f | ∃ v i, L.arch v i = f} ∪ {f | ∃ v i, L.fin v i = f}

theorem finite_formSet : L.formSet.Finite := by
  -- `rintro`, not `fun f ⟨v, i, h⟩ ↦ …`: `forms` carries this proof in its value, and a pattern
  -- lambda mints a `private` matcher that comparator cannot compare (`COMPARATOR.md`).
  refine Set.Finite.union ?_ ?_
  · refine (Set.finite_range fun p : InfinitePlace K × ι ↦ L.arch p.1 p.2).subset ?_
    rintro f ⟨v, i, h⟩
    exact ⟨(v, i), h⟩
  · have : Finite (Set.range L.fin) := L.finite_range_fin
    refine (Set.finite_iUnion fun M : Set.range L.fin ↦ Set.finite_range M.1).subset ?_
    rintro f ⟨v, i, h⟩
    exact Set.mem_iUnion.mpr ⟨⟨_, v, rfl⟩, i, h⟩

/-- The forms `L_1, …, L_r` as a finset. -/
noncomputable def forms : Finset (ι → K) := L.finite_formSet.toFinset

theorem arch_mem_forms (v : InfinitePlace K) (i : ι) : L.arch v i ∈ L.forms :=
  L.finite_formSet.mem_toFinset.mpr (Or.inl ⟨v, i, rfl⟩)

theorem fin_mem_forms (v : FinitePlace K) (i : ι) : L.fin v i ∈ L.forms :=
  L.finite_formSet.mem_toFinset.mpr (Or.inr ⟨v, i, rfl⟩)

open scoped Classical in
/-- The determinants `det(L_{i_1}, …, L_{i_n})` of `n`-tuples of forms of the system. -/
noncomputable def detSet : Finset K :=
  (Fintype.piFinset fun _ : ι ↦ L.forms).image fun M ↦ (Matrix.of M).det

open scoped Classical in
theorem det_arch_mem_detSet (v : InfinitePlace K) : (L.arch v).det ∈ L.detSet :=
  Finset.mem_image.mpr ⟨L.arch v, Fintype.mem_piFinset.mpr (L.arch_mem_forms v), rfl⟩

open scoped Classical in
theorem det_fin_mem_detSet (v : FinitePlace K) : (L.fin v).det ∈ L.detSet :=
  Finset.mem_image.mpr ⟨L.fin v, Fintype.mem_piFinset.mpr (L.fin_mem_forms v), rfl⟩

theorem le_iSup_detSet (f : K → ℝ) {d : K} (hd : d ∈ L.detSet) : f d ≤ ⨆ e : L.detSet, f e :=
  Finite.le_ciSup_of_le (f := fun e : L.detSet ↦ f e) ⟨d, hd⟩ le_rfl

theorem iSup_detSet_nonneg (f : AbsoluteValue K ℝ) : 0 ≤ ⨆ e : L.detSet, f e :=
  Real.iSup_nonneg fun _ ↦ apply_nonneg _ _

theorem hasFiniteMulSupport_iSup_detSet :
    (fun v : FinitePlace K ↦ ⨆ e : L.detSet, v e).HasFiniteMulSupport := by
  have hfin : ∀ e : {e // e ∈ L.detSet ∧ e ≠ 0},
      (fun v : FinitePlace K ↦ v e.1).HasFiniteMulSupport :=
    fun e ↦ FinitePlace.hasFiniteMulSupport e.2.2
  have : Finite {e // e ∈ L.detSet ∧ e ≠ 0} :=
    Finite.of_injective (fun e ↦ (⟨e.1, e.2.1⟩ : L.detSet)) fun a b h ↦
      Subtype.ext (by simpa using congrArg Subtype.val h)
  refine (Set.finite_iUnion fun e ↦ hfin e).subset fun v hv ↦ ?_
  by_contra hcon
  simp only [Set.mem_iUnion, not_exists, mem_mulSupport, not_not] at hcon
  have : Nonempty L.detSet := ⟨⟨_, L.det_fin_mem_detSet v⟩⟩
  refine hv (le_antisymm (ciSup_le fun e ↦ ?_) ?_)
  · rcases eq_or_ne e.1 0 with h | h
    · simp [h]
    · exact (hcon ⟨e.1, e.2, h⟩).le
  · rw [← hcon ⟨_, L.det_fin_mem_detSet v, L.fin_det_ne_zero v⟩]
    exact L.le_iSup_detSet _ (L.det_fin_mem_detSet v)

/-- `H_L` of EF13 (2.12), relative to `K`. -/
noncomputable def mulFormHeight : ℝ :=
  (∏ v : InfinitePlace K, (⨆ e : L.detSet, v e) ^ v.mult) *
    ∏ᶠ v : FinitePlace K, ⨆ e : L.detSet, v e

/-- **`H_L`** of EF13 (2.12): `∏_v max ‖det(L_{i_1}, …, L_{i_n})‖_v` over the `n`-tuples of
forms of the system. -/
noncomputable def absFormHeight : ℝ :=
  L.mulFormHeight ^ ((finrank ℚ K : ℝ))⁻¹

/-- A product over all places of local bounds `f_v ≤ g_v`. -/
private theorem prod_places_le {F : Type*} [Field F] [NumberField F] {f g : InfinitePlace F → ℝ}
    {f' g' : FinitePlace F → ℝ}
    (hf : ∀ v, 0 ≤ f v) (hf' : ∀ v, 0 ≤ f' v) (hfs : f'.HasFiniteMulSupport)
    (hgs : g'.HasFiniteMulSupport) (h : ∀ v, f v ≤ g v) (h' : ∀ v, f' v ≤ g' v) :
    (∏ v, f v ^ v.mult) * ∏ᶠ v, f' v ≤ (∏ v, g v ^ v.mult) * ∏ᶠ v, g' v :=
  mul_le_mul (Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (hf v) _)
      fun v _ ↦ pow_le_pow_left₀ (hf v) (h v) _)
    (Twist.finprod_le_finprod_of_nonneg hfs hgs hf' h')
    (finprod_nonneg hf') (Finset.prod_nonneg fun v _ ↦ pow_nonneg ((hf v).trans (h v)) _)

/-- `Δ_L ≤ H_L`, relative form. -/
theorem mulDet_le_mulFormHeight : L.mulDet ≤ L.mulFormHeight :=
  prod_places_le (fun _ ↦ apply_nonneg _ _) (fun _ ↦ apply_nonneg _ _)
    L.hasFiniteMulSupport_det_fin L.hasFiniteMulSupport_iSup_detSet
    (fun v ↦ L.le_iSup_detSet _ (L.det_arch_mem_detSet v))
    fun v ↦ L.le_iSup_detSet _ (L.det_fin_mem_detSet v)

/-- **EF13 (7.4), upper half**: `Δ_L ≤ H_L`. -/
theorem absDet_le_absFormHeight : L.absDet ≤ L.absFormHeight :=
  Real.rpow_le_rpow L.mulDet_pos.le L.mulDet_le_mulFormHeight (by positivity)

/-- `H_L ≥ 1`, relative form: the product formula for one nonzero determinant. -/
theorem one_le_mulFormHeight : 1 ≤ L.mulFormHeight := by
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace K) := inferInstance
  have hd := L.det_arch_mem_detSet v₀
  have hne := L.arch_det_ne_zero v₀
  rw [← prod_abs_eq_one hne]
  exact prod_places_le (fun _ ↦ apply_nonneg _ _) (fun _ ↦ apply_nonneg _ _)
    (FinitePlace.hasFiniteMulSupport hne) L.hasFiniteMulSupport_iSup_detSet
    (fun v ↦ L.le_iSup_detSet _ hd) fun v ↦ L.le_iSup_detSet _ hd

omit [NumberField K] in
open scoped Classical in
/-- Two injective `n`-tuples of rows with the same set of rows have the same squared
determinant. -/
theorem det_sq_eq_of_image_eq {M N : ι → ι → K} (hN : Function.Injective N)
    (h : Finset.univ.image M = Finset.univ.image N) :
    (Matrix.of N).det ^ 2 = (Matrix.of M).det ^ 2 := by
  classical
  have hex : ∀ i, ∃ j, M j = N i := fun i ↦ by
    have : N i ∈ Finset.univ.image M := h ▸ Finset.mem_image_of_mem N (Finset.mem_univ i)
    simpa using this
  choose τ hτ using hex
  have hτinj : Function.Injective τ := fun i j hij ↦ hN (by rw [← hτ, ← hτ, hij])
  set σ := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτinj)
  have hNM : Matrix.of N = (Matrix.of M).submatrix σ id := by
    ext i j
    simp [σ, ← hτ]
  rw [hNM, det_permute, mul_pow, ← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq]
  simp

open scoped Classical in
/-- The number of distinct squared nonzero determinants is at most `C(r, n)`. -/
theorem card_detSq_le :
    ((L.detSet.filter (· ≠ 0)).image (· ^ 2)).card ≤ L.forms.card.choose (Fintype.card ι) := by
  classical
  rw [← Finset.card_powersetCard]
  have hex : ∀ e : K, ∃ M : ι → ι → K, e ∈ (L.detSet.filter (· ≠ 0)).image (· ^ 2) →
      M ∈ Fintype.piFinset (fun _ : ι ↦ L.forms) ∧ (Matrix.of M).det ≠ 0 ∧
        (Matrix.of M).det ^ 2 = e := fun e ↦ by
    by_cases he : e ∈ (L.detSet.filter (· ≠ 0)).image (· ^ 2)
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hd, hd0⟩ := Finset.mem_filter.mp hd
      obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hd
      exact ⟨M, fun _ ↦ ⟨hM, hd0, rfl⟩⟩
    · exact ⟨0, fun h ↦ absurd h he⟩
  choose M hM using hex
  have hinj : ∀ {e}, e ∈ (L.detSet.filter (· ≠ 0)).image (· ^ 2) → Function.Injective (M e) :=
    fun he i j hij ↦ by
      by_contra hne
      exact (hM _ he).2.1 (Matrix.det_zero_of_row_eq hne hij)
  refine Finset.card_le_card_of_injOn (fun e ↦ Finset.univ.image (M e)) (fun e he ↦ ?_)
    fun e he e' he' hee' ↦ ?_
  · refine Finset.mem_powersetCard.mpr ⟨fun f hf ↦ ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hf
      exact Fintype.mem_piFinset.mp (hM _ he).1 i
    · rw [Finset.card_image_of_injective _ (hinj he), Finset.card_univ]
  · rw [← (hM _ he).2.2, ← (hM _ he').2.2]
    exact det_sq_eq_of_image_eq (hinj he) hee'.symm

/-- **EF13 (7.4), lower half**, relative form: `H_L ^ {1 - C(r, n)} ≤ Δ_L`. -/
theorem mulFormHeight_rpow_le_mulDet :
    L.mulFormHeight ^ ((1 : ℝ) - L.forms.card.choose (Fintype.card ι)) ≤ L.mulDet := by
  classical
  set D := (L.detSet.filter (· ≠ 0)).image (· ^ 2)
  set t := D.card
  have hD0 : ∀ e ∈ D, e ≠ 0 := fun e he ↦ by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    exact pow_ne_zero 2 (Finset.mem_filter.mp hd).2
  have hDle : ∀ (f : AbsoluteValue K ℝ), ∀ e ∈ D, f e ≤ (⨆ e : L.detSet, f e) ^ 2 :=
    fun f e he ↦ by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      rw [map_pow]
      exact pow_le_pow_left₀ (apply_nonneg _ _)
        (L.le_iSup_detSet _ (Finset.mem_filter.mp hd).1) 2
  have hmem : ∀ d, d ∈ L.detSet → d ≠ 0 → d ^ 2 ∈ D := fun d hd hd0 ↦
    Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, hd0⟩, rfl⟩
  -- the local inequality `|p| ≤ |d|² · max^{2(t-1)}` for `p = ∏ D` and `d ∈ D`
  have hloc : ∀ (f : AbsoluteValue K ℝ) {d : K}, d ∈ L.detSet → d ≠ 0 →
      f (∏ e ∈ D, e) ≤ f d ^ 2 * ((⨆ e : L.detSet, f e) ^ 2) ^ (t - 1) := fun f d hd hd0 ↦ by
    rw [← Finset.mul_prod_erase D (fun e ↦ e) (hmem d hd hd0), map_mul, map_prod, map_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∏ e ∈ D.erase (d ^ 2), f e ≤ ∏ _e ∈ D.erase (d ^ 2), (⨆ e : L.detSet, f e) ^ 2 :=
          Finset.prod_le_prod₀ (fun _ _ ↦ apply_nonneg _ _)
            fun e he ↦ hDle f e (Finset.mem_of_mem_erase he)
      _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem (hmem d hd hd0)]
  have hp : (∏ e ∈ D, e) ≠ 0 := Finset.prod_ne_zero_iff.mpr hD0
  set H := L.mulFormHeight
  have hH : 1 ≤ H := L.one_le_mulFormHeight
  have hm := L.mulDet_pos
  -- the product over the places
  have hb := L.hasFiniteMulSupport_det_fin
  have hN := L.hasFiniteMulSupport_iSup_detSet
  set S := hb.toFinset ∪ hN.toFinset
  have hS : ∀ {g : FinitePlace K → ℝ}, (∀ v, v ∉ S → g v = 1) → ∏ᶠ v, g v = ∏ v ∈ S, g v :=
    fun {g} hg ↦ finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ by
      by_contra h
      exact hv (hg v h)
  have hbS : ∀ v, v ∉ S → v (L.fin v).det = 1 := fun v hv ↦ by
    by_contra h
    exact hv (Finset.mem_union_left _ (hb.mem_toFinset.mpr h))
  have hNS : ∀ v, v ∉ S → (⨆ e : L.detSet, v e) = 1 := fun v hv ↦ by
    by_contra h
    exact hv (Finset.mem_union_right _ (hN.mem_toFinset.mpr h))
  have hprod : 1 ≤ (L.mulDet * H ^ (t - 1)) ^ 2 := by
    rw [← prod_abs_eq_one hp]
    calc (∏ v : InfinitePlace K, v (∏ e ∈ D, e) ^ v.mult) * ∏ᶠ v : FinitePlace K, v (∏ e ∈ D, e)
        ≤ (∏ v : InfinitePlace K, (v (L.arch v).det ^ 2 *
            ((⨆ e : L.detSet, v e) ^ 2) ^ (t - 1)) ^ v.mult) *
          ∏ᶠ v : FinitePlace K, (v (L.fin v).det ^ 2 * ((⨆ e : L.detSet, v e) ^ 2) ^ (t - 1)) :=
          prod_places_le (fun _ ↦ apply_nonneg _ _) (fun _ ↦ apply_nonneg _ _)
            (FinitePlace.hasFiniteMulSupport hp)
            (Set.Finite.subset S.finite_toSet fun v hv ↦ by
              by_contra h
              exact hv (by simp [hbS v h, hNS v h]))
            (fun v ↦ hloc v.1 (L.det_arch_mem_detSet v) (L.arch_det_ne_zero v))
            fun v ↦ hloc v.1 (L.det_fin_mem_detSet v) (L.fin_det_ne_zero v)
      _ = (L.mulDet * H ^ (t - 1)) ^ 2 := by
          rw [hS fun v hv ↦ by simp [hbS v hv, hNS v hv]]
          simp only [H, mulFormHeight, mulDet]
          rw [hS fun v hv ↦ hbS v hv, hS fun v hv ↦ hNS v hv]
          have harch : ∀ v : InfinitePlace K, (v (L.arch v).det ^ 2 *
              ((⨆ e : L.detSet, v e) ^ 2) ^ (t - 1)) ^ v.mult =
              (v (L.arch v).det ^ v.mult) ^ 2 * ((⨆ e : L.detSet, v e) ^ v.mult) ^ (2 * (t - 1)) :=
            fun v ↦ by ring
          rw [Finset.prod_congr rfl fun v _ ↦ harch v]
          simp only [Finset.prod_mul_distrib, Finset.prod_pow]
          ring
  have h1 : 1 ≤ L.mulDet * H ^ (t - 1) := by
    by_contra hlt
    push Not at hlt
    have := pow_lt_one₀ (by positivity) hlt (two_ne_zero)
    linarith
  have ht : t ≤ L.forms.card.choose (Fintype.card ι) := L.card_detSq_le
  have ht1 : 1 ≤ t := Finset.card_pos.mpr
    ⟨_, hmem _ (L.det_arch_mem_detSet (Classical.arbitrary _)) (L.arch_det_ne_zero _)⟩
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  calc H ^ ((1 : ℝ) - L.forms.card.choose (Fintype.card ι)) ≤ H ^ ((1 : ℝ) - t) :=
        Real.rpow_le_rpow_of_exponent_le hH (by
          have : (t : ℝ) ≤ ((L.forms.card.choose (Fintype.card ι) : ℕ) : ℝ) := by exact_mod_cast ht
          linarith)
    _ = (H ^ (t - 1))⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_neg hH0.le, Nat.cast_sub ht1]
        congr 1
        push_cast
        ring
    _ ≤ L.mulDet := by
        rw [inv_le_iff_one_le_mul₀ (pow_pos hH0 _)]
        exact h1

/-- **EF13 (7.4)**, lower half: `H_L ^ {1 - C(r, n)} ≤ Δ_L`, `r` the number of distinct forms. -/
theorem absFormHeight_rpow_le_absDet :
    L.absFormHeight ^ ((1 : ℝ) - L.forms.card.choose (Fintype.card ι)) ≤ L.absDet := by
  have hH0 : 0 ≤ L.mulFormHeight := zero_le_one.trans L.one_le_mulFormHeight
  rw [absFormHeight, absDet, ← Real.rpow_mul hH0, mul_comm, Real.rpow_mul hH0]
  exact Real.rpow_le_rpow (Real.rpow_nonneg hH0 _) L.mulFormHeight_rpow_le_mulDet (by positivity)

end Forms

/-! ### A lower bound for the twisted height (EF13 Lemma 7.1) -/

section LowerBound

omit [NumberField K] in
/-- **Cramer's rule, row form**: `(P adj B)_{ij} = det(B with row j replaced by P_i)`. -/
theorem mul_adjugate_apply_eq_det_updateRow (P B : Matrix ι ι K) (i j : ι) :
    (P * B.adjugate) i j = (B.updateRow j (P i)).det := by
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

open scoped Classical in
/-- The entries of `P B⁻¹`, for `P`, `B` with rows among the forms of the system, are
quotients of elements of `detSet` by `det B`. -/
theorem apply_mul_inv_le (f : AbsoluteValue K ℝ) {B P : Matrix ι ι K}
    (hB : ∀ i, B i ∈ L.forms) (hP : ∀ i, P i ∈ L.forms) (i j : ι) :
    f ((P * B⁻¹) i j) ≤ (⨆ e : L.detSet, f e) / f B.det := by
  have hmem : (B.updateRow j (P i)).det ∈ L.detSet := by
    refine Finset.mem_image.mpr ⟨B.updateRow j (P i), Fintype.mem_piFinset.mpr fun k ↦ ?_, rfl⟩
    rcases eq_or_ne k j with rfl | hk
    · simpa using hP i
    · simpa [hk] using hB k
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_apply,
    mul_adjugate_apply_eq_det_updateRow, smul_eq_mul, map_mul, map_inv₀, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (L.le_iSup_detSet _ hmem) (apply_nonneg _ _)

/-- The largest weight at each place, and their product `A` over the places of `K`. -/
noncomputable def _root_.NumberField.FormWeight.mulMax (a : FormWeight K ι) : ℝ :=
  (∏ v : InfinitePlace K, (⨆ i, a.arch v i) ^ v.mult) * ∏ᶠ v : FinitePlace K, ⨆ i, a.fin v i

/-- The local constant at an infinite place of `K`. -/
noncomputable def archBound (v : InfinitePlace K) : ℝ :=
  (⨆ e : L.detSet, v e) / v (L.arch v).det * ⨆ i, a.arch v i

/-- The local constant at a finite place of `K`. -/
noncomputable def finBound (v : FinitePlace K) : ℝ :=
  (⨆ e : L.detSet, v e) / v (L.fin v).det * ⨆ i, a.fin v i

variable [Nonempty ι]

omit [Fintype ι] [DecidableEq ι] in
theorem hasFiniteMulSupport_iSup_fin :
    (fun v : FinitePlace K ↦ ⨆ i, a.fin v i).HasFiniteMulSupport :=
  a.finite_setOf_fin_ne_one.subset fun v hv h ↦ hv (by simp [h])

omit [Fintype ι] [DecidableEq ι] in
theorem mulMax_pos [Finite ι] : 0 < a.mulMax := by
  refine mul_pos (Finset.prod_pos fun v _ ↦ pow_pos ?_ _) ?_
  · exact (a.arch_pos v (Classical.arbitrary ι)).trans_le
      (Finite.le_ciSup_of_le (Classical.arbitrary ι) le_rfl)
  · rw [finprod_eq_prod _ (hasFiniteMulSupport_iSup_fin a)]
    exact Finset.prod_pos fun v _ ↦ (a.fin_pos v (Classical.arbitrary ι)).trans_le
      (Finite.le_ciSup_of_le (Classical.arbitrary ι) le_rfl)

theorem hasFiniteMulSupport_finBound : (L.finBound a).HasFiniteMulSupport :=
  ((L.hasFiniteMulSupport_iSup_detSet.union L.hasFiniteMulSupport_det_fin).union
    (hasFiniteMulSupport_iSup_fin a)).subset fun v hv ↦ by
      by_contra h
      simp only [Set.mem_union, mem_mulSupport, not_or, not_not] at h
      exact hv (by simp [finBound, h.1.1, h.1.2, h.2])

omit [NumberField E] in
/-- The local bound at an infinite place of `E`. -/
theorem iSup_arch_le (v₀ : InfinitePlace K) (w : InfinitePlace E) (x : ι → E) :
    ⨆ i, w (((L.arch v₀).map (algebraMap K E) *ᵥ x) i) ≤
      Fintype.card ι * (L.archBound a (w.comap (algebraMap K E)) * L.archFactor a w x) := by
  set v := w.comap (algebraMap K E)
  set B := L.arch v
  set C := L.arch v₀ * B⁻¹
  have hy : (L.arch v₀).map (algebraMap K E) *ᵥ x =
      C.map (algebraMap K E) *ᵥ (B.map (algebraMap K E) *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul,
      Matrix.nonsing_inv_mul_cancel_right _ _ (L.arch_det_ne_zero v).isUnit]
  have hC : ∀ i j, w ((C.map (algebraMap K E)) i j) ≤ (⨆ e : L.detSet, v e) / v B.det :=
    fun i j ↦ by
      rw [Matrix.map_apply, ← InfinitePlace.comap_apply]
      exact L.apply_mul_inv_le v.1 (L.arch_mem_forms v) (L.arch_mem_forms v₀) i j
  have hBx : ∀ j, w ((B.map (algebraMap K E) *ᵥ x) j) ≤
      L.archFactor a w x * ⨆ i, a.arch v i := fun j ↦ by
    have hpos := a.arch_pos v j
    calc w ((B.map (algebraMap K E) *ᵥ x) j)
        = w ((B.map (algebraMap K E) *ᵥ x) j) / a.arch v j * a.arch v j := by field_simp
      _ ≤ L.archFactor a w x * ⨆ i, a.arch v i :=
          mul_le_mul (Finite.le_ciSup_of_le j le_rfl) (Finite.le_ciSup_of_le j le_rfl)
            hpos.le (L.archFactor_nonneg a w x)
  rw [hy]
  refine ciSup_le fun i ↦ ?_
  calc w ((C.map (algebraMap K E) *ᵥ (B.map (algebraMap K E) *ᵥ x)) i)
      ≤ ∑ j, w ((C.map (algebraMap K E)) i j) * w ((B.map (algebraMap K E) *ᵥ x) j) := by
        simp only [Matrix.mulVec, dotProduct, ← map_mul]
        exact AbsoluteValue.sum_le _ _ _
    _ ≤ ∑ _j : ι, (⨆ e : L.detSet, v e) / v B.det *
          (L.archFactor a w x * ⨆ i, a.arch v i) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul (hC i j) (hBx j) (apply_nonneg _ _)
          (div_nonneg (L.iSup_detSet_nonneg v.1) (apply_nonneg _ _))
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, archBound]
        ring

/-- The local bound at a finite place of `E`. -/
theorem iSup_fin_le (v₀ : InfinitePlace K) (w : FinitePlace E) (x : ι → E) :
    ⨆ i, w (((L.arch v₀).map (algebraMap K E) *ᵥ x) i) ≤
      L.finBound a (w.under K) ^ w.localDegree K * L.finFactor a w x := by
  set v := w.under K
  set e := w.localDegree K
  set B := L.fin v
  set C := L.arch v₀ * B⁻¹
  have hy : (L.arch v₀).map (algebraMap K E) *ᵥ x =
      C.map (algebraMap K E) *ᵥ (B.map (algebraMap K E) *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul,
      Matrix.nonsing_inv_mul_cancel_right _ _ (L.fin_det_ne_zero v).isUnit]
  have hC : ∀ i j, w ((C.map (algebraMap K E)) i j) ≤ ((⨆ e : L.detSet, v e) / v B.det) ^ e :=
    fun i j ↦ by
      rw [Matrix.map_apply, FinitePlace.apply_algebraMap w v]
      exact pow_le_pow_left₀ (apply_nonneg _ _) (L.apply_mul_inv_le v.1 (L.fin_mem_forms v)
        (L.arch_mem_forms v₀) i j) _
  have hBx : ∀ j, w ((B.map (algebraMap K E) *ᵥ x) j) ≤
      L.finFactor a w x * (⨆ i, a.fin v i) ^ e := fun j ↦ by
    have hpos := pow_pos (a.fin_pos v j) e
    calc w ((B.map (algebraMap K E) *ᵥ x) j)
        = w ((B.map (algebraMap K E) *ᵥ x) j) / a.fin v j ^ e * a.fin v j ^ e := by field_simp
      _ ≤ L.finFactor a w x * (⨆ i, a.fin v i) ^ e :=
          mul_le_mul (Finite.le_ciSup_of_le j le_rfl)
            (pow_le_pow_left₀ (a.fin_pos v j).le (Finite.le_ciSup_of_le j le_rfl) _)
            hpos.le (L.finFactor_nonneg a w x)
  have hna : IsNonarchimedean (w ·) := FinitePlace.add_le w
  rw [hy]
  refine ciSup_le fun i ↦ ?_
  obtain ⟨j, -, hj⟩ := hna.finset_image_add_of_nonempty
    (fun j ↦ (C.map (algebraMap K E)) i j * (B.map (algebraMap K E) *ᵥ x) j)
    (univ_nonempty (α := ι))
  refine hj.trans ?_
  rw [map_mul, finBound, mul_pow]
  calc w ((C.map (algebraMap K E)) i j) * w ((B.map (algebraMap K E) *ᵥ x) j)
      ≤ ((⨆ e : L.detSet, v e) / v B.det) ^ e * (L.finFactor a w x * (⨆ i, a.fin v i) ^ e) :=
        mul_le_mul (hC i j) (hBx j) (apply_nonneg _ _)
          (pow_nonneg (div_nonneg (L.iSup_detSet_nonneg v.1) (apply_nonneg _ _)) _)
    _ = _ := by ring

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
/-- The max norm of a nonzero point is `1` at all but finitely many finite places. -/
theorem hasFiniteMulSupport_iSup_apply [Finite ι] {y : ι → E} (hy : y ≠ 0) :
    (fun w : FinitePlace E ↦ ⨆ i, w (y i)).HasFiniteMulSupport := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  have : Nonempty ι := ⟨i₀⟩
  have hfin : ∀ i : {i // y i ≠ 0}, (fun w : FinitePlace E ↦ w (y i)).HasFiniteMulSupport :=
    fun i ↦ FinitePlace.hasFiniteMulSupport i.2
  refine (Set.finite_iUnion fun i ↦ hfin i).subset fun w hw ↦ ?_
  by_contra hcon
  simp only [Set.mem_iUnion, not_exists, mem_mulSupport, not_not] at hcon
  refine hw (le_antisymm (ciSup_le fun i ↦ ?_) ?_)
  · rcases eq_or_ne (y i) 0 with h | h
    · simp [h]
    · exact (hcon ⟨i, h⟩).le
  · exact (hcon ⟨i₀, hi₀⟩).ge.trans (Finite.le_ciSup_of_le i₀ le_rfl)

/-- **The lower bound for the twisted height**, relative to `E`: with
`R = ∏_v archBound_v ^ {mult v} · ∏_v finBound_v`, `1 ≤ n ^ {[E:ℚ]} R ^ {[E:K]} H_{L,a}(x)`. -/
theorem one_le_mulHeight {x : ι → E} (hx : x ≠ 0) :
    1 ≤ (Fintype.card ι : ℝ) ^ finrank ℚ E *
      ((∏ v, L.archBound a v ^ v.mult) * ∏ᶠ v, L.finBound a v) ^ finrank K E *
        L.mulHeight a x := by
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace K) := inferInstance
  set y := (L.arch v₀).map (algebraMap K E) *ᵥ x
  have hy : y ≠ 0 := mulVec_ne_zero_of_det_ne_zero (L.arch_det_ne_zero v₀) hx
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  have hFF := L.hasFiniteMulSupport_finFactor a hx
  have hFB : (fun w : FinitePlace E ↦
      L.finBound a (w.under K) ^ w.localDegree K).HasFiniteMulSupport :=
    FinitePlace.hasFiniteMulSupport_comp_under (L.hasFiniteMulSupport_finBound a) _
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hAB : ∀ v, 0 ≤ L.archBound a v := fun v ↦
    mul_nonneg (div_nonneg (L.iSup_detSet_nonneg v.1) (apply_nonneg _ _))
      (Real.iSup_nonneg fun i ↦ (a.arch_pos v i).le)
  calc (1 : ℝ) = (∏ w : InfinitePlace E, w (y i₀) ^ w.mult) * ∏ᶠ w : FinitePlace E, w (y i₀) :=
        (prod_abs_eq_one hi₀).symm
    _ ≤ (∏ w : InfinitePlace E, (⨆ i, w (y i)) ^ w.mult) * ∏ᶠ w : FinitePlace E, ⨆ i, w (y i) :=
        prod_places_le (fun _ ↦ apply_nonneg _ _) (fun _ ↦ apply_nonneg _ _)
          (FinitePlace.hasFiniteMulSupport hi₀) (hasFiniteMulSupport_iSup_apply hy)
          (fun w ↦ Finite.le_ciSup_of_le (f := fun i ↦ w (y i)) i₀ le_rfl)
          fun w ↦ Finite.le_ciSup_of_le (f := fun i ↦ w (y i)) i₀ le_rfl
    _ ≤ (∏ w : InfinitePlace E, ((Fintype.card ι : ℝ) *
          (L.archBound a (w.comap (algebraMap K E)) * L.archFactor a w x)) ^ w.mult) *
        ∏ᶠ w : FinitePlace E, L.finBound a (w.under K) ^ w.localDegree K * L.finFactor a w x :=
        prod_places_le (fun _ ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
          (fun _ ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
          (hasFiniteMulSupport_iSup_apply hy)
          ((hFB.union hFF).subset (Function.mulSupport_mul _ _))
          (fun w ↦ L.iSup_arch_le a v₀ w x) fun w ↦ L.iSup_fin_le a v₀ w x
    _ = _ := by
        have h1 : ∏ w : InfinitePlace E, (Fintype.card ι : ℝ) ^ w.mult =
            (Fintype.card ι : ℝ) ^ finrank ℚ E := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
        have h2 : ∏ w : InfinitePlace E, L.archBound a (w.comap (algebraMap K E)) ^ w.mult =
            (∏ v, L.archBound a v ^ v.mult) ^ finrank K E :=
          prod_infinitePlace_pow_mult_eq _ (fun w ↦ L.archBound a (w.comap (algebraMap K E)))
            fun _ ↦ rfl
        have h3 : ∏ᶠ w : FinitePlace E, L.finBound a (w.under K) ^ w.localDegree K =
            (∏ᶠ v, L.finBound a v) ^ finrank K E :=
          FinitePlace.finprod_under_pow_localDegree _ (L.hasFiniteMulSupport_finBound a)
        simp only [mul_pow, Finset.prod_mul_distrib]
        rw [finprod_mul_distrib hFB hFF, h1, h2, h3, mulHeight]
        ring

/-- The product of the local constants is `(H_L / Δ_L) · A`, relative to `K`. -/
theorem prod_bound_eq :
    (∏ v, L.archBound a v ^ v.mult) * ∏ᶠ v, L.finBound a v =
      L.mulFormHeight / L.mulDet * a.mulMax := by
  have hM := L.hasFiniteMulSupport_iSup_detSet
  have hD := L.hasFiniteMulSupport_det_fin
  have hA := hasFiniteMulSupport_iSup_fin a
  have hMD : (fun v : FinitePlace K ↦
      (⨆ e : L.detSet, v e) / v (L.fin v).det).HasFiniteMulSupport :=
    (hM.union hD).subset (Function.mulSupport_div _ _)
  simp only [archBound, finBound, mul_pow, div_pow, Finset.prod_mul_distrib,
    Finset.prod_div_distrib]
  rw [finprod_mul_distrib hMD hA, finprod_div_distrib hM hD, mulFormHeight, mulDet,
    FormWeight.mulMax]
  ring

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- **The lower bound for the absolute twisted height** (EF13 Lemma 7.1, general weights):
`1 ≤ n ((H_L / Δ_L) · A) ^ {1 / [K:ℚ]} · H_{L,a}(x)` for `x ≠ 0`, `A` the product over the places
of the largest weights. -/
theorem one_le_absMulHeight {x : ι → Ω} (hx : x ≠ 0) :
    1 ≤ Fintype.card ι * (L.mulFormHeight / L.mulDet * a.mulMax) ^ ((finrank ℚ K : ℝ))⁻¹ *
      L.absMulHeight a x := by
  have := Twist.numberField_adjoin_range (K := K) x
  have : Module.Finite K (IntermediateField.adjoin K (Set.range x)) :=
    Module.Finite.of_restrictScalars_finite ℚ K _
  set F := IntermediateField.adjoin K (Set.range x)
  set y : ι → F := fun i ↦ ⟨x i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  have hy : y ≠ 0 := fun h ↦ hx (funext fun i ↦ by
    have := congrArg Subtype.val (congrFun h i)
    simpa [y] using this)
  have h := L.one_le_mulHeight a hy
  rw [prod_bound_eq] at h
  have hR : 0 < L.mulFormHeight / L.mulDet * a.mulMax :=
    mul_pos (div_pos (zero_lt_one.trans_le L.one_le_mulFormHeight) L.mulDet_pos) (mulMax_pos a)
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hdF : finrank ℚ F ≠ 0 := finrank_pos.ne'
  have hH := L.mulHeight_nonneg a y
  have h' := Real.rpow_le_rpow zero_le_one h (inv_nonneg.mpr (Nat.cast_nonneg (finrank ℚ F)))
  rwa [Real.one_rpow, Real.mul_rpow (by positivity) hH,
    Real.mul_rpow (pow_nonneg hn _) (pow_nonneg hR.le _), Real.pow_rpow_inv_natCast hn hdF,
    rpow_finrank_inv hR, ← absMulHeight] at h'

end LowerBound

end FormSystem

/-! ### EF13's weights `Q ^ c_iv` -/

/-- **Exponents** `c = (c_iv)` of EF13 (2.7): reals at every place and index, `0` at all but
finitely many finite places. -/
structure FormExponent where
  /-- The exponents at the infinite places. -/
  arch : InfinitePlace K → ι → ℝ
  /-- The exponents at the finite places. -/
  fin : FinitePlace K → ι → ℝ
  finite_setOf_fin_ne_zero : {v | fin v ≠ 0}.Finite

namespace FormExponent

variable {K ι} (c : FormExponent K ι) {Q : ℝ} (hQ : 0 < Q)

/-- **The weights `Q ^ c_iv`** of EF13 (2.13), in the relative normalization of the module doc:
`Q ^ {c_iv [K:ℚ] / mult v}` at an infinite place, `Q ^ {c_iv [K:ℚ]}` at a finite one. Then
`FormSystem.absMulHeight L (c.weight hQ)` is EF13's `H_{L,c,Q}`. -/
noncomputable def weight : FormWeight K ι where
  arch v i := Q ^ (c.arch v i * finrank ℚ K / v.mult)
  arch_pos _ _ := Real.rpow_pos_of_pos hQ _
  fin v i := Q ^ (c.fin v i * finrank ℚ K)
  fin_pos _ _ := Real.rpow_pos_of_pos hQ _
  finite_setOf_fin_ne_one := c.finite_setOf_fin_ne_zero.subset fun v hv h ↦ hv <| by
    funext i
    simp [h]

end FormExponent

namespace FormSystem

variable {K ι} (L : FormSystem K ι)
variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- **EF13 Lemma 7.2 (i)**: shifting the exponents at each place by `θ_v` multiplies
`H_{L,c,Q}` by `Q ^ Θ`, `Θ = Σ_v θ_v`. -/
theorem absMulHeight_weight_of_sub {c d : FormExponent K ι} {θa : InfinitePlace K → ℝ}
    {θf : FinitePlace K → ℝ} (hθ : (Function.support θf).Finite)
    (harch : ∀ v i, d.arch v i = c.arch v i - θa v) (hfin : ∀ v i, d.fin v i = c.fin v i - θf v)
    {Q : ℝ} (hQ : 0 < Q) (x : ι → Ω) :
    L.absMulHeight (d.weight hQ) x =
      Q ^ (∑ v, θa v + ∑ᶠ v, θf v) * L.absMulHeight (c.weight hQ) x := by
  have hdK : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have hrf : (fun v ↦ Q ^ (-θf v * finrank ℚ K)).HasFiniteMulSupport :=
    hθ.subset fun v hv h ↦ hv (by simp [h])
  rw [L.absMulHeight_of_scale (a := c.weight hQ) (b := d.weight hQ)
    (s := fun v ↦ Q ^ (-θa v * finrank ℚ K / v.mult))
    (r := fun v ↦ Q ^ (-θf v * finrank ℚ K)) (fun _ ↦ Real.rpow_pos_of_pos hQ _)
    (fun _ ↦ Real.rpow_pos_of_pos hQ _) hrf
    (fun v i ↦ by
      change Q ^ _ = Q ^ _ * Q ^ _
      rw [harch, ← Real.rpow_add hQ]
      congr 1
      ring)
    (fun v i ↦ by
      change Q ^ _ = Q ^ _ * Q ^ _
      rw [hfin, ← Real.rpow_add hQ]
      congr 1
      ring)]
  have hA : ∏ v : InfinitePlace K, (Q ^ (-θa v * finrank ℚ K / v.mult)) ^ v.mult =
      Q ^ (-(∑ v, θa v) * finrank ℚ K) := by
    calc ∏ v : InfinitePlace K, (Q ^ (-θa v * finrank ℚ K / v.mult)) ^ v.mult
        = ∏ v : InfinitePlace K, Q ^ (-θa v * finrank ℚ K) :=
          Finset.prod_congr rfl fun v _ ↦ by
            rw [← Real.rpow_mul_natCast hQ.le]
            congr 1
            field_simp
      _ = _ := by
          rw [← Real.rpow_sum_of_pos hQ, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          simp only [neg_mul]
  have hB : ∏ᶠ v : FinitePlace K, Q ^ (-θf v * finrank ℚ K) =
      Q ^ (-(∑ᶠ v, θf v) * finrank ℚ K) := by
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := hθ.toFinset)
        (fun v hv ↦ by simpa using fun h ↦ hv (by simp [h])),
      finsum_eq_sum_of_support_subset _ (s := hθ.toFinset) (by simp),
      ← Real.rpow_sum_of_pos hQ, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    simp only [neg_mul]
  rw [hA, hB, ← Real.rpow_add hQ, ← Real.rpow_mul hQ.le, div_eq_mul_inv, mul_comm,
    ← Real.rpow_neg hQ.le]
  congr 2
  field_simp
  ring


section LowerBoundWeight

variable [Nonempty ι]

/-- `max_i Q ^ {f_i} = Q ^ {max_i f_i}` for `Q ≥ 1`. -/
private theorem iSup_rpow_eq {κ : Type*} [Finite κ] [Nonempty κ] {Q : ℝ} (hQ : 1 ≤ Q)
    (f : κ → ℝ) : ⨆ i, Q ^ f i = Q ^ ⨆ i, f i := by
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := f)
  refine le_antisymm (ciSup_le fun j ↦ Real.rpow_le_rpow_of_exponent_le hQ ?_) ?_
  · exact Finite.le_ciSup_of_le j le_rfl
  · rw [← hi₀]
    exact Finite.le_ciSup_of_le (f := fun i ↦ Q ^ f i) i₀ le_rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The largest exponents at the finite places vanish at all but finitely many places. -/
theorem _root_.NumberField.FormExponent.finite_support_iSup_fin (c : FormExponent K ι) :
    (Function.support fun v : FinitePlace K ↦ ⨆ i, c.fin v i).Finite :=
  c.finite_setOf_fin_ne_zero.subset fun v hv h ↦ hv (by simp [h])

omit [Fintype ι] [DecidableEq ι] in
/-- **The product of the largest weights `Q ^ c_iv`** is `Q ^ {θ [K:ℚ]}`, `θ = Σ_v max_i c_iv`. -/
theorem mulMax_weight [Finite ι] (c : FormExponent K ι) {Q : ℝ} (hQ : 1 ≤ Q) :
    (c.weight (zero_lt_one.trans_le hQ)).mulMax =
      Q ^ (((∑ v, ⨆ i, c.arch v i) + (∑ᶠ v, ⨆ i, c.fin v i)) * finrank ℚ K) := by
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hθ := c.finite_support_iSup_fin
  have hA : ∀ v : InfinitePlace K,
      (⨆ i, (c.weight hQ0).arch v i) ^ v.mult = Q ^ ((⨆ i, c.arch v i) * finrank ℚ K) := fun v ↦ by
    simp only [FormExponent.weight]
    rw [iSup_rpow_eq hQ, ← Real.rpow_mul_natCast hQ0.le]
    congr 1
    have hm : (0 : ℝ) < v.mult := Nat.cast_pos.mpr InfinitePlace.mult_pos
    simp_rw [mul_div_assoc]
    rw [← Real.iSup_mul_of_nonneg (by positivity)]
    field_simp
  have hF : ∀ v : FinitePlace K,
      ⨆ i, (c.weight hQ0).fin v i = Q ^ ((⨆ i, c.fin v i) * finrank ℚ K) := fun v ↦ by
    simp only [FormExponent.weight]
    rw [iSup_rpow_eq hQ, Real.iSup_mul_of_nonneg (by positivity)]
  rw [FormWeight.mulMax, Finset.prod_congr rfl fun v _ ↦ hA v, finprod_congr hF,
    ← Real.rpow_sum_of_pos hQ0,
    finprod_eq_prod_of_mulSupport_subset _ (s := hθ.toFinset)
      (fun v hv ↦ by simpa using fun h ↦ hv (by simp [h])),
    finsum_eq_sum_of_support_subset _ (s := hθ.toFinset) (by simp),
    ← Real.rpow_sum_of_pos hQ0, ← Real.rpow_add hQ0, add_mul, Finset.sum_mul, Finset.sum_mul]

/-- **EF13 Lemma 7.1**: `H_{L,c,Q}(x) ≥ n⁻¹ H_L ^ {-C(r, n)} Q ^ {-θ}` for `x ≠ 0` and `Q ≥ 1`,
`θ = Σ_v max_i c_iv`, `r` the number of distinct forms. -/
theorem le_absMulHeight_weight (c : FormExponent K ι) {Q : ℝ} (hQ : 1 ≤ Q) {x : ι → Ω}
    (hx : x ≠ 0) :
    (Fintype.card ι : ℝ)⁻¹ * L.absFormHeight ^ (-((L.forms.card.choose (Fintype.card ι) : ℕ) : ℝ)) *
        Q ^ (-((∑ v, ⨆ i, c.arch v i) + (∑ᶠ v, ⨆ i, c.fin v i))) ≤
      L.absMulHeight (c.weight (zero_lt_one.trans_le hQ)) x := by
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  set a := c.weight hQ0
  set C : ℝ := ((L.forms.card.choose (Fintype.card ι) : ℕ) : ℝ)
  set θ := (∑ v, ⨆ i, c.arch v i) + (∑ᶠ v, ⨆ i, c.fin v i)
  have hdK : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have h := L.one_le_absMulHeight a hx
  have hHpos : 0 < L.mulFormHeight := zero_lt_one.trans_le L.one_le_mulFormHeight
  have hH1 : 1 ≤ L.absFormHeight := Real.one_le_rpow L.one_le_mulFormHeight (by positivity)
  -- `(H_L / Δ_L · A) ^ {1/[K:ℚ]} = (H_L / Δ_L) Q ^ θ ≤ H_L ^ C Q ^ θ`
  have hsplit : (L.mulFormHeight / L.mulDet * a.mulMax) ^ ((finrank ℚ K : ℝ))⁻¹ =
      L.absFormHeight / L.absDet * Q ^ θ := by
    rw [Real.mul_rpow (div_pos hHpos L.mulDet_pos).le (mulMax_pos a).le,
      Real.div_rpow hHpos.le L.mulDet_pos.le, mulMax_weight c hQ, ← Real.rpow_mul hQ0.le,
      mul_inv_cancel_right₀ hdK]
    rfl
  have hHD : L.absFormHeight / L.absDet ≤ L.absFormHeight ^ C := by
    rw [div_le_iff₀ L.absDet_pos]
    calc L.absFormHeight = L.absFormHeight ^ C * L.absFormHeight ^ ((1 : ℝ) - C) := by
          rw [← Real.rpow_add (zero_lt_one.trans_le hH1)]
          simp
      _ ≤ L.absFormHeight ^ C * L.absDet :=
          mul_le_mul_of_nonneg_left L.absFormHeight_rpow_le_absDet (by positivity)
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hX := L.absMulHeight_nonneg a x
  have h2 : 1 ≤ Fintype.card ι * (L.absFormHeight ^ C * Q ^ θ) * L.absMulHeight a x := by
    rw [hsplit] at h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hn.le) hX)
    exact mul_le_mul_of_nonneg_right hHD (by positivity)
  have hpos : 0 < Fintype.card ι * (L.absFormHeight ^ C * Q ^ θ) := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_neg hQ0.le,
    show (Fintype.card ι : ℝ)⁻¹ * (L.absFormHeight ^ C)⁻¹ * (Q ^ θ)⁻¹ =
      (Fintype.card ι * (L.absFormHeight ^ C * Q ^ θ))⁻¹ by rw [mul_inv, mul_inv]; ring,
    inv_le_iff_one_le_mul₀ hpos, mul_comm]
  exact h2


end LowerBoundWeight

end FormSystem

end NumberField

end
end IntervalSource2

-- Upstream file QuantitativeSubspace/FormSuccessiveInfima.lean
section IntervalSource3
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




/-!
# Successive infima of a twisted height

J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*,
Ann. of Math. **177** (2013), 513–590, start of §9, and J.-H. Evertse and H. P. Schlickewei,
*A quantitative version of the Absolute Subspace Theorem*, J. reine angew. Math. **548** (2002),
21–127, Lemma 4.2 and Cor. 7.5.

For a twisted height `H = H_{L,A}` on `Ωⁿ` (`NumberField.FormSystem.absMulHeight`), EF13 puts

```text
T(λ) = span {x ∈ Ωⁿ : H(x) ≤ λ},   λ_i = inf {λ ≥ 0 : dim T(λ) ≥ i},   T_i = ⋂_{λ > λ_i} T(λ).
```

Over an algebraic closure the `λ_i` are infima, not minima. EF13 Lemma 9.1: the `T_i` are
defined over `K`, and at a jump `λ_k < λ_{k+1}` the space `T(λ)` is `T_k`, of dimension `k`, for
every `λ` strictly in between. "Defined over `K`" is ES02 Lemma 4.2, proved here for any
subspace of `Ωⁿ` stable under the `K`-endomorphisms of `Ω`: such a subspace is spanned by its
points in `Kⁿ`. The proof is ES02's, with the trace dual basis of `K(x)` in place of the inverse
of the matrix `(σ_i(ω_j))`.

## Main definitions

* `Submodule.IsDefinedOver K T`: `T ⊆ Ωⁿ` is spanned by points of `Kⁿ`.
* `NumberField.heightSpace`, `NumberField.heightInf`, `NumberField.heightFlag`: `T(λ)`, `λ_i`, `T_i`
  for any height function on `Ωⁿ`.
* `NumberField.FormSystem.infSpace`, `NumberField.FormSystem.successiveInf`,
  `NumberField.FormSystem.infFlag`: the same for the twisted height `H_{L,A}`.

## Main results

* `Submodule.mem_span_algebraMap_of_forall_algHom`, `Submodule.isDefinedOver_of_forall_algHom`:
  ES02 Lemma 4.2, for `Ω` algebraically closed and algebraic over `K`.
* `NumberField.FormSystem.infSpace_isDefinedOver`, `NumberField.FormSystem.infFlag_isDefinedOver`:
  EF13 Lemma 9.1 (i), from the Galois invariance of the height.
* `NumberField.finrank_heightSpace_of_lt`, `NumberField.heightSpace_eq_heightFlag`,
  `NumberField.finrank_heightFlag`: EF13 Lemma 9.1 (ii), ES02 Cor. 7.5.
* `NumberField.heightInf_le_of_linearIndependent`,
  `NumberField.exists_linearIndependent_of_heightInf_lt`: `λ_i` through independent points, as for
  RT96's minima.
* `NumberField.heightInf_le_mul`: `h₁ ≤ c h₂` gives `λ_i(h₁) ≤ c λ_i(h₂)`.

This is milestone Q2.4b of `QuantitativeSubspace/README.md`.
-/



open Module Submodule

namespace Submodule

section Descent

variable (K : Type*) {Ω ι : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- **A subspace of `Ωⁿ` defined over `K`**: it is spanned by points of `Kⁿ`. -/
def IsDefinedOver (T : Submodule Ω (ι → Ω)) : Prop :=
  ∃ s : Set (ι → K), span Ω ((fun y ↦ algebraMap K Ω ∘ y) '' s) = T

variable {K}

/-- The span of a set stable under a `K`-endomorphism `σ` of `Ω` is stable under `σ`. -/
theorem algHom_comp_mem_span {M : Set (ι → Ω)} (σ : Ω →ₐ[K] Ω)
    (hM : ∀ x ∈ M, (σ : Ω → Ω) ∘ x ∈ M) {x : ι → Ω} (hx : x ∈ span Ω M) :
    (σ : Ω → Ω) ∘ x ∈ span Ω M := by
  induction hx using Submodule.span_induction with
  | mem x h => exact subset_span (hM x h)
  | zero =>
    have : (σ : Ω → Ω) ∘ (0 : ι → Ω) = 0 := funext fun _ ↦ map_zero σ
    rw [this]
    exact zero_mem _
  | add x y _ _ hx hy =>
    have : (σ : Ω → Ω) ∘ (x + y) = (σ : Ω → Ω) ∘ x + (σ : Ω → Ω) ∘ y :=
      funext fun _ ↦ map_add σ _ _
    rw [this]
    exact add_mem hx hy
  | smul c x _ hx =>
    have : (σ : Ω → Ω) ∘ (c • x) = σ c • ((σ : Ω → Ω) ∘ x) := funext fun _ ↦ map_mul σ _ _
    rw [this]
    exact smul_mem _ _ hx

variable [Finite ι] [CharZero K] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω]

/-- **ES02 Lemma 4.2.** A point of a subspace `T ⊆ Ωⁿ` stable under all `K`-endomorphisms of `Ω`
is an `Ω`-combination of points of `T ∩ Kⁿ`: with `ω_j`, `ω_j^*` dual bases of `G = K(x)` for the
trace form, `x = Σ_j ω_j^* y_j` with `y_j = Tr_{G/K}(ω_j x) = Σ_σ σ(ω_j) σ(x) ∈ T`. -/
theorem mem_span_algebraMap_of_forall_algHom {T : Submodule Ω (ι → Ω)}
    (hT : ∀ σ : Ω →ₐ[K] Ω, ∀ x ∈ T, (σ : Ω → Ω) ∘ x ∈ T) {x : ι → Ω} (hx : x ∈ T) :
    x ∈ span Ω ((fun y ↦ algebraMap K Ω ∘ y) '' {y : ι → K | algebraMap K Ω ∘ y ∈ T}) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : IsAlgClosure K Ω := ⟨‹_›, ‹_›⟩
  set G := IntermediateField.adjoin K (Set.range x)
  have : FiniteDimensional K G := IntermediateField.finiteDimensional_adjoin fun y _ ↦
    (Algebra.IsAlgebraic.isAlgebraic (R := K) y).isIntegral
  let g : ι → G := fun i ↦ ⟨x i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  let b := Module.finBasis K G
  let bd := (Algebra.traceForm K G).dualBasis (traceForm_nondegenerate K G) b
  let y : Fin (finrank K G) → ι → K := fun j i ↦ Algebra.trace K G (g i * b j)
  have hy : ∀ j, algebraMap K Ω ∘ y j ∈ T := by
    intro j
    have : algebraMap K Ω ∘ y j =
        ∑ σ : G →ₐ[K] Ω, σ (b j) • ((σ.liftNormal Ω : Ω → Ω) ∘ x) := by
      ext i
      simp only [Function.comp_apply, y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [trace_eq_sum_embeddings]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hσ : σ.liftNormal Ω (x i) = σ (g i) := σ.liftNormal_commutes Ω (g i)
      rw [hσ, map_mul, mul_comm]
    rw [this]
    exact sum_mem fun σ _ ↦ smul_mem _ _ (hT _ x hx)
  have hx' : x = ∑ j, ((bd j : G) : Ω) • (algebraMap K Ω ∘ y j) := by
    ext i
    have h := congrArg (fun z : G ↦ (z : Ω)) (bd.sum_repr (g i))
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at h
    change ((g i : G) : Ω) = _
    rw [← h]
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, Algebra.smul_def,
      mul_comm]
  rw [hx']
  exact sum_mem fun j _ ↦ smul_mem _ _ (subset_span ⟨y j, hy j, rfl⟩)

/-- **ES02 Lemma 4.2**: a subspace of `Ωⁿ` stable under all `K`-endomorphisms of `Ω` is defined
over `K`. -/
theorem isDefinedOver_of_forall_algHom {T : Submodule Ω (ι → Ω)}
    (hT : ∀ σ : Ω →ₐ[K] Ω, ∀ x ∈ T, (σ : Ω → Ω) ∘ x ∈ T) : T.IsDefinedOver K := by
  refine ⟨{y | algebraMap K Ω ∘ y ∈ T}, le_antisymm ?_ fun x hx ↦
    mem_span_algebraMap_of_forall_algHom hT hx⟩
  rw [span_le]
  rintro _ ⟨y, hy, rfl⟩
  exact hy

end Descent

end Submodule

namespace NumberField

/-! ### Successive infima of any height function -/

section Generic

variable {ι : Type*} (Ω : Type*) [Field Ω] (h : (ι → Ω) → ℝ)

/-- **`T(λ)`** for a height function `h` on `Ωⁿ`: the span of the points of height at most `λ`. -/
noncomputable def heightSpace (lam : ℝ) : Submodule Ω (ι → Ω) :=
  span Ω {x | h x ≤ lam}

/-- **The `i`-th successive infimum** `inf {λ ≥ 0 : dim T(λ) ≥ i}` of a height function. It is junk
`0` for `i > n`. -/
noncomputable def heightInf (i : ℕ) : ℝ :=
  sInf {lam | 0 ≤ lam ∧ i ≤ finrank Ω (heightSpace Ω h lam)}

/-- **`T_i = ⋂_{λ > λ_i} T(λ)`** for a height function. -/
noncomputable def heightFlag (i : ℕ) : Submodule Ω (ι → Ω) :=
  ⨅ (lam : ℝ) (_ : heightInf Ω h i < lam), heightSpace Ω h lam

variable {Ω h}

theorem mem_heightSpace {x : ι → Ω} {lam : ℝ} (hx : h x ≤ lam) : x ∈ heightSpace Ω h lam :=
  subset_span hx

theorem heightSpace_mono {lam mu : ℝ} (hle : lam ≤ mu) :
    heightSpace Ω h lam ≤ heightSpace Ω h mu :=
  span_mono fun _ hx ↦ le_trans hx hle

variable (Ω h) in
/-- For `λ` beyond the heights of the unit vectors, `T(λ) = Ωⁿ`. -/
theorem exists_heightSpace_eq_top [Finite ι] :
    ∃ M, 0 ≤ M ∧ ∀ lam, M ≤ lam → heightSpace Ω h lam = ⊤ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine ⟨∑ i, |h (Pi.single i (1 : Ω))|, Finset.sum_nonneg fun i _ ↦ abs_nonneg _,
    fun lam hlam ↦ ?_⟩
  rw [eq_top_iff, ← (Pi.basisFun Ω ι).span_eq, span_le]
  rintro _ ⟨i, rfl⟩
  refine mem_heightSpace (le_trans ?_ hlam)
  rw [Pi.basisFun_apply]
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i ↦ |h (Pi.single i (1 : Ω))|)
    (fun i _ ↦ abs_nonneg _) (Finset.mem_univ i))

theorem heightInf_nonneg (i : ℕ) : 0 ≤ heightInf Ω h i :=
  Real.sInf_nonneg fun _ hl ↦ hl.1

private theorem bddBelow_heightSet (i : ℕ) :
    BddBelow {lam | 0 ≤ lam ∧ i ≤ finrank Ω (heightSpace Ω h lam)} :=
  ⟨0, fun _ hl ↦ hl.1⟩

private theorem nonempty_heightSet [Fintype ι] {i : ℕ} (hi : i ≤ Fintype.card ι) :
    {lam | 0 ≤ lam ∧ i ≤ finrank Ω (heightSpace Ω h lam)}.Nonempty := by
  obtain ⟨M, hM, hT⟩ := exists_heightSpace_eq_top Ω h
  refine ⟨M, hM, ?_⟩
  rwa [hT M le_rfl, finrank_top, Module.finrank_fintype_fun_eq_card]

/-- `λ_i ≤ λ` as soon as `dim T(λ) ≥ i`. -/
theorem heightInf_le {i : ℕ} {lam : ℝ} (h0 : 0 ≤ lam)
    (hi : i ≤ finrank Ω (heightSpace Ω h lam)) : heightInf Ω h i ≤ lam :=
  csInf_le (bddBelow_heightSet i) ⟨h0, hi⟩

/-- `dim T(λ) ≥ i` for every `λ > λ_i`. -/
theorem le_finrank_heightSpace [Fintype ι] {i : ℕ} (hi : i ≤ Fintype.card ι) {lam : ℝ}
    (hlt : heightInf Ω h i < lam) : i ≤ finrank Ω (heightSpace Ω h lam) := by
  obtain ⟨mu, ⟨_, hmu⟩, hlt'⟩ := exists_lt_of_csInf_lt (nonempty_heightSet hi) hlt
  exact hmu.trans (Submodule.finrank_mono (heightSpace_mono hlt'.le))

/-- `λ_1 ≤ λ_2 ≤ ⋯ ≤ λ_n`. -/
theorem heightInf_mono [Fintype ι] {i j : ℕ} (hij : i ≤ j) (hj : j ≤ Fintype.card ι) :
    heightInf Ω h i ≤ heightInf Ω h j :=
  csInf_le_csInf (bddBelow_heightSet i) (nonempty_heightSet hj)
    fun _ hl ↦ ⟨hl.1, hij.trans hl.2⟩

/-- `λ_i ≤ μ` when there are `i` independent points of height at most `μ ≥ 0`. -/
theorem heightInf_le_of_linearIndependent [Finite ι] {i : ℕ} {x : Fin i → ι → Ω}
    (hx : LinearIndependent Ω x) {mu : ℝ} (h0 : 0 ≤ mu) (hle : ∀ j, h (x j) ≤ mu) :
    heightInf Ω h i ≤ mu := by
  refine heightInf_le h0 ?_
  have hsub : span Ω (Set.range x) ≤ heightSpace Ω h mu :=
    span_le.mpr (by rintro _ ⟨j, rfl⟩; exact mem_heightSpace (hle j))
  calc i = finrank Ω (span Ω (Set.range x)) := by rw [finrank_span_eq_card hx, Fintype.card_fin]
    _ ≤ _ := Submodule.finrank_mono hsub

/-- For `μ > λ_i` there are `i` independent points of height at most `μ`. -/
theorem exists_linearIndependent_of_heightInf_lt [Fintype ι] {i : ℕ} (hi : i ≤ Fintype.card ι)
    {mu : ℝ} (hlt : heightInf Ω h i < mu) :
    ∃ x : Fin i → ι → Ω, LinearIndependent Ω x ∧ ∀ j, h (x j) ≤ mu := by
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent Ω {x : ι → Ω | h x ≤ mu}
  have : Finite b := hli.finite
  have : Fintype b := Fintype.ofFinite b
  have hcard : i ≤ Fintype.card b := by
    have := le_finrank_heightSpace (h := h) hi hlt
    rwa [heightSpace, ← hspan, finrank_span_set_eq_card hli, Set.toFinset_card] at this
  let e : Fin i ↪ b := (Fin.castLEEmb hcard).trans (Fintype.equivFin b).symm.toEmbedding
  exact ⟨(↑) ∘ e, hli.comp e e.injective, fun j ↦ hb (e j).2⟩

/-- **Comparing successive infima**: `h₁ ≤ c h₂` gives `λ_i(h₁) ≤ c λ_i(h₂)`. -/
theorem heightInf_le_mul [Fintype ι] {h₁ h₂ : (ι → Ω) → ℝ} {c : ℝ} (hc : 0 < c)
    (hle : ∀ x, h₁ x ≤ c * h₂ x) {i : ℕ} (hi : i ≤ Fintype.card ι) :
    heightInf Ω h₁ i ≤ c * heightInf Ω h₂ i := by
  rw [← div_le_iff₀' hc]
  refine le_of_forall_gt_imp_ge_of_dense fun mu hmu ↦ ?_
  have hmu0 : 0 ≤ mu := (heightInf_nonneg i).trans hmu.le
  rw [div_le_iff₀' hc]
  refine heightInf_le (mul_nonneg hc.le hmu0) ((le_finrank_heightSpace hi hmu).trans
    (Submodule.finrank_mono (span_mono fun x (hx : h₂ x ≤ mu) ↦ ?_)))
  exact (hle x).trans (mul_le_mul_of_nonneg_left hx hc.le)

/-- **EF13 Lemma 9.1 (ii), dimension**: `dim T(λ) = k` for `λ_k < λ < λ_{k+1}`. -/
theorem finrank_heightSpace_of_lt [Fintype ι] {k : ℕ} (hk : k < Fintype.card ι) {lam : ℝ}
    (h₁ : heightInf Ω h k < lam) (h₂ : lam < heightInf Ω h (k + 1)) :
    finrank Ω (heightSpace Ω h lam) = k := by
  refine le_antisymm ?_ (le_finrank_heightSpace hk.le h₁)
  by_contra! hlt
  exact h₂.not_ge (heightInf_le ((heightInf_nonneg k).trans h₁.le) hlt)

/-- **EF13 Lemma 9.1 (ii), ES02 Cor. 7.5**: `T(λ) = T_k` for `λ_k < λ < λ_{k+1}`. -/
theorem heightSpace_eq_heightFlag [Fintype ι] {k : ℕ} (hk : k < Fintype.card ι) {lam : ℝ}
    (h₁ : heightInf Ω h k < lam) (h₂ : lam < heightInf Ω h (k + 1)) :
    heightSpace Ω h lam = heightFlag Ω h k := by
  refine le_antisymm (le_iInf₂ fun mu hmu ↦ ?_) (iInf₂_le lam h₁)
  rcases le_total lam mu with hle | hle
  · exact heightSpace_mono hle
  · refine (eq_of_le_of_finrank_eq (heightSpace_mono hle) ?_).ge
    rw [finrank_heightSpace_of_lt hk hmu (hle.trans_lt h₂), finrank_heightSpace_of_lt hk h₁ h₂]

/-- **EF13 Lemma 9.1 (ii)**: `dim T_k = k` at a jump `λ_k < λ_{k+1}`. -/
theorem finrank_heightFlag [Fintype ι] {k : ℕ} (hk : k < Fintype.card ι)
    (hlt : heightInf Ω h k < heightInf Ω h (k + 1)) : finrank Ω (heightFlag Ω h k) = k := by
  obtain ⟨lam, h₁, h₂⟩ := exists_between hlt
  rw [← heightSpace_eq_heightFlag hk h₁ h₂, finrank_heightSpace_of_lt hk h₁ h₂]

variable {K : Type*} [Field K] [Algebra K Ω]

/-- For a height invariant under the `K`-endomorphisms of `Ω`, `T(λ)` is stable under them. -/
theorem algHom_comp_mem_heightSpace (hσ : ∀ σ : Ω →ₐ[K] Ω, ∀ x, h ((σ : Ω → Ω) ∘ x) = h x)
    (σ : Ω →ₐ[K] Ω) {lam : ℝ} {x : ι → Ω} (hx : x ∈ heightSpace Ω h lam) :
    (σ : Ω → Ω) ∘ x ∈ heightSpace Ω h lam :=
  algHom_comp_mem_span σ (fun y (hy : h y ≤ lam) ↦
    show h (σ ∘ y) ≤ lam by rwa [hσ]) hx

theorem algHom_comp_mem_heightFlag (hσ : ∀ σ : Ω →ₐ[K] Ω, ∀ x, h ((σ : Ω → Ω) ∘ x) = h x)
    (σ : Ω →ₐ[K] Ω) {i : ℕ} {x : ι → Ω} (hx : x ∈ heightFlag Ω h i) :
    (σ : Ω → Ω) ∘ x ∈ heightFlag Ω h i := by
  simp only [heightFlag, mem_iInf] at hx ⊢
  exact fun lam hl ↦ algHom_comp_mem_heightSpace hσ σ (hx lam hl)

end Generic

namespace FormSystem

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]
  (L : FormSystem K ι) (a : FormWeight K ι)
  (Ω : Type*) [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- **`T(λ)`** (EF13 §9): the subspace of `Ωⁿ` spanned by the points of height at most `λ`. -/
noncomputable abbrev infSpace (lam : ℝ) : Submodule Ω (ι → Ω) :=
  heightSpace Ω (L.absMulHeight a) lam

/-- **The `i`-th successive infimum** `λ_i = inf {λ ≥ 0 : dim T(λ) ≥ i}` (EF13 §9). It is junk
`0` for `i > n`. -/
noncomputable abbrev successiveInf (i : ℕ) : ℝ :=
  heightInf Ω (L.absMulHeight a) i

/-- **`T_i = ⋂_{λ > λ_i} T(λ)`** (EF13 §9). -/
noncomputable abbrev infFlag (i : ℕ) : Submodule Ω (ι → Ω) :=
  heightFlag Ω (L.absMulHeight a) i

variable {Ω}

/-- `T(λ)` is stable under the `K`-endomorphisms of `Ω`, by the Galois invariance of the
height. -/
theorem algHom_comp_mem_infSpace (σ : Ω →ₐ[K] Ω) {lam : ℝ} {x : ι → Ω}
    (hx : x ∈ L.infSpace a Ω lam) : (σ : Ω → Ω) ∘ x ∈ L.infSpace a Ω lam :=
  algHom_comp_mem_heightSpace (L.absMulHeight_comp_algHom a) σ hx

theorem algHom_comp_mem_infFlag (σ : Ω →ₐ[K] Ω) {i : ℕ} {x : ι → Ω}
    (hx : x ∈ L.infFlag a Ω i) : (σ : Ω → Ω) ∘ x ∈ L.infFlag a Ω i :=
  algHom_comp_mem_heightFlag (L.absMulHeight_comp_algHom a) σ hx

variable [IsAlgClosed Ω]

/-- **`T(λ)` is defined over `K`** (EF13 Lemma 9.1 (i), ES02 Cor. 7.5). -/
theorem infSpace_isDefinedOver (lam : ℝ) : (L.infSpace a Ω lam).IsDefinedOver K :=
  isDefinedOver_of_forall_algHom fun σ _ hx ↦ L.algHom_comp_mem_infSpace a σ hx

/-- **EF13 Lemma 9.1 (i)**: `T_i` is defined over `K`. -/
theorem infFlag_isDefinedOver (i : ℕ) : (L.infFlag a Ω i).IsDefinedOver K :=
  isDefinedOver_of_forall_algHom fun σ _ hx ↦ L.algHom_comp_mem_infFlag a σ hx

end FormSystem

end NumberField

end
end IntervalSource3

-- Upstream file QuantitativeSubspace/TwistedSubspaceHeight.lean
section IntervalSource4
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# Exterior powers of a twist and the twisted height of a subspace

D. Roy and J. L. Thunder, *An absolute Siegel's lemma*, J. reine angew. Math. **476** (1996),
1–26, §1–§2: a twist `A` of `Kⁿ` acts on `⋀^k Kⁿ` through the compound matrices of its
components, and the **twisted height of a subspace** `V` of dimension `k` is the twisted height,
for `⋀^k A`, of its Plücker coordinates. For `V` the whole space it is the adelic absolute value
of the determinant, `H_A(Ωⁿ) = |det A|_𝔸`.

## Main definitions

* `Matrix.compound k M`: the `k`-th compound matrix of `M`, the matrix of `⋀^k M` in the basis of
  `⋀^k (ι → R)` that the standard basis induces, indexed by the `k`-element subsets of `ι`.
* `NumberField.Twist.exteriorPower A k`: the twist `⋀^k A` of `⋀^k Kⁿ`.
* `NumberField.Twist.absDet A`: `|det A|_𝔸`, normalized absolutely.
* `NumberField.Twist.absSubspaceHeight A V`: the absolute twisted height `H_A(V)` of a subspace
  `V` of `Ωⁿ`.

## Main results

* `Matrix.compound_mulVec_plucker`: `⋀^k M` acts on Plücker coordinates as `M` acts on vectors.
* `Matrix.compound_mul`, `Matrix.compound_one`, `Matrix.compound_map`: functoriality, and
  compatibility with a ring homomorphism (complex conjugation, for `arch_conjugate`).
* `Matrix.compound_card_apply`: in top degree the compound matrix is the determinant.
* `NumberField.Twist.absSubspaceHeight_span_range`: the height of the span of `k` linearly
  independent points is the height of their Plücker coordinates — any basis computes it.
* `NumberField.Twist.absSubspaceHeight_top`: `H_A(Ωⁿ) = |det A|_𝔸`.
* `NumberField.Twist.absDet_pos`, `NumberField.Twist.absSubspaceHeight_pos`: both are positive.

## Implementation notes

The compound matrix is *defined* as the matrix of `exteriorPower.map`, so that multiplicativity
is functoriality of `⋀^k` and needs no Cauchy–Binet expansion; the minor formula is
`Matrix.compound_apply`. As in `ArithmeticHeights/Plucker.lean`, `[LinearOrder ι]` fixes which
wedge of basis vectors a `k`-element subset names. The height of a subspace is read from a chosen
representative of its Plücker point; `NumberField.Twist.absSubspaceHeight_eq` is the value on
any basis, which is the form a proof uses.

This is milestone Q2.1d of `QuantitativeSubspace/README.md`.
-/



open Finset Module Matrix exteriorPower

namespace Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The `k`-th compound matrix** of `M`: the matrix of `⋀^k M` in the basis of `⋀^k (ι → R)`
induced by the standard basis. Its entries are the `k × k` minors of `M`
(`Matrix.compound_apply`). -/
noncomputable def compound (k : ℕ) (M : Matrix ι ι R) :
    Matrix (Set.powersetCard ι k) (Set.powersetCard ι k) R :=
  LinearMap.toMatrix ((Pi.basisFun R ι).exteriorPower k) ((Pi.basisFun R ι).exteriorPower k)
    (exteriorPower.map k M.toLin')

/-- **`⋀^k M` acts on Plücker coordinates as `M` acts on vectors.** -/
theorem compound_mulVec_plucker (k : ℕ) (M : Matrix ι ι R) (v : Fin k → ι → R) :
    M.compound k *ᵥ plucker k v = plucker k fun i ↦ M *ᵥ v i := by
  simp only [plucker, Basis.equivFun_apply]
  rw [compound, LinearMap.toMatrix_mulVec_repr, map_apply_ιMulti]
  rfl

theorem compound_mul (k : ℕ) (M N : Matrix ι ι R) :
    (M * N).compound k = M.compound k * N.compound k := by
  rw [compound, compound, compound, Matrix.toLin'_mul M N, exteriorPower.map_comp,
    LinearMap.toMatrix_comp _ ((Pi.basisFun R ι).exteriorPower k)]

@[simp] theorem compound_one (k : ℕ) : (1 : Matrix ι ι R).compound k = 1 := by
  rw [compound, Matrix.toLin'_one, exteriorPower.map_id, LinearMap.toMatrix_id]

/-- The Plücker coordinates of the basis vectors named by a `k`-element subset `t`. -/
theorem plucker_basisFun (k : ℕ) (t : Set.powersetCard ι k) :
    plucker k (fun i ↦ (Pi.single (Set.powersetCard.ofFinEmbEquiv.symm t i) 1 : ι → R)) =
      Pi.single t 1 := by
  have h : ιMulti R k (fun i ↦ (Pi.single (Set.powersetCard.ofFinEmbEquiv.symm t i) 1 : ι → R)) =
      (Pi.basisFun R ι).exteriorPower k t := by
    rw [basis_apply, ιMulti_family]
    congr 1
    funext i
    simp
  rw [plucker, Basis.equivFun_apply, h, Basis.repr_self, Finsupp.single_eq_pi_single]

/-- **The entries of the compound matrix are minors**: the column at `t` is the tuple of Plücker
coordinates of the columns of `M` named by `t`. -/
theorem compound_apply (k : ℕ) (M : Matrix ι ι R) (s t : Set.powersetCard ι k) :
    M.compound k s t = plucker k (fun i ↦ M.col (Set.powersetCard.ofFinEmbEquiv.symm t i)) s := by
  have h := compound_mulVec_plucker k M
    (fun i ↦ (Pi.single (Set.powersetCard.ofFinEmbEquiv.symm t i) 1 : ι → R))
  simp only [plucker_basisFun, mulVec_single_one] at h
  exact congrFun h s

/-- **The compound matrix commutes with a ring homomorphism.** -/
theorem compound_map {S : Type*} [CommRing S] (f : R →+* S) (k : ℕ) (M : Matrix ι ι R) :
    (M.map f).compound k = (M.compound k).map f := by
  ext s t
  rw [compound_apply, map_apply, compound_apply, ← Function.comp_apply (f := f),
    ← plucker_comp_ringHom]
  rfl

/-- In top degree there is a single `k`-element subset and the compound matrix is the
determinant. -/
theorem compound_card_apply (M : Matrix ι ι R) (s t : Set.powersetCard ι (Fintype.card ι)) :
    M.compound (Fintype.card ι) s t = M.det := by
  have hst : s = t := Subtype.ext <| by
    rw [Finset.eq_univ_of_card _ (Set.powersetCard.card_eq s),
      Finset.eq_univ_of_card _ (Set.powersetCard.card_eq t)]
  subst hst
  set σ := Set.powersetCard.ofFinEmbEquiv.symm s
  have hσ : Function.Bijective σ :=
    (Fintype.bijective_iff_injective_and_card σ).mpr ⟨σ.injective, by simp⟩
  rw [compound_apply, plucker_apply, ← det_submatrix_equiv_self (Equiv.ofBijective σ hσ) M,
    ← det_transpose]
  rfl

theorem det_compound_ne_zero {K : Type*} [Field K] (k : ℕ) {M : Matrix ι ι K} (h : M.det ≠ 0) :
    (M.compound k).det ≠ 0 := by
  have h1 : M.compound k * M⁻¹.compound k = 1 := by
    rw [← compound_mul, mul_nonsing_inv _ h.isUnit, compound_one]
  exact left_ne_zero_of_mul_eq_one (by rw [← det_mul, h1, det_one])

end Matrix

namespace NumberField.Twist

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]
  (A : Twist K ι)

/-- **The exterior power `⋀^k A` of a twist**: the compound matrices of its components, a twist
of `⋀^k Kⁿ` in Plücker coordinates. -/
noncomputable def exteriorPower (k : ℕ) : Twist K (Set.powersetCard ι k) where
  arch φ := (A.arch φ).compound k
  arch_det_ne_zero φ := det_compound_ne_zero k (A.arch_det_ne_zero φ)
  arch_conjugate φ := by rw [A.arch_conjugate, compound_map]
  fin v := (A.fin v).compound k
  fin_det_ne_zero v := det_compound_ne_zero k (A.fin_det_ne_zero v)
  finite_setOf_fin_ne_one := A.finite_setOf_fin_ne_one.subset fun v hv h ↦
    hv (by simp only [h, compound_one])

@[simp] theorem exteriorPower_arch (k : ℕ) (φ : K →+* ℂ) :
    (A.exteriorPower k).arch φ = (A.arch φ).compound k := rfl

@[simp] theorem exteriorPower_fin (k : ℕ) (v : FinitePlace K) :
    (A.exteriorPower k).fin v = (A.fin v).compound k := rfl

/-- **`|det A|_𝔸`**, the adelic absolute value of the determinant of a twist, normalized
absolutely: `(∏_φ |det A_φ| · ∏_v |det A_v|_v) ^ {1/[K:ℚ]}`, the product over the complex
embeddings counting each complex place twice. -/
noncomputable def absDet : ℝ :=
  ((∏ φ : K →+* ℂ, ‖(A.arch φ).det‖) * ∏ᶠ v : FinitePlace K, v (A.fin v).det) ^
    ((finrank ℚ K : ℝ))⁻¹

theorem absDet_pos : 0 < A.absDet := by
  refine Real.rpow_pos_of_pos (mul_pos (prod_pos fun φ _ ↦
    norm_pos_iff.mpr (A.arch_det_ne_zero φ)) ?_) _
  have hf : (fun v : FinitePlace K ↦ v (A.fin v).det).HasFiniteMulSupport :=
    A.finite_setOf_fin_ne_one.subset fun v hv h ↦ hv (by simp [h])
  rw [finprod_eq_prod_of_mulSupport_subset _ (Set.Finite.coe_toFinset hf).symm.subset]
  exact prod_pos fun v _ ↦ FinitePlace.pos_iff.mpr (A.fin_det_ne_zero v)

/-- The twisted height relative to `K` of the point `1` of a one-dimensional space. -/
theorem mulHeight_const_one {κ : Type*} [Fintype κ] [DecidableEq κ] [Subsingleton κ]
    (B : Twist K κ) (s : κ) :
    B.mulHeight (fun _ ↦ (1 : K)) =
      (∏ φ : K →+* ℂ, ‖B.arch φ s s‖) * ∏ᶠ v : FinitePlace K, v (B.fin v s s) := by
  have : Unique κ := uniqueOfSubsingleton s
  rw [mulHeight]
  congr 1
  · refine prod_congr rfl fun φ _ ↦ ?_
    rw [archFactor, EuclideanSpace.norm_eq, Fintype.sum_subsingleton _ s,
      Real.sqrt_sq (norm_nonneg _)]
    simp [mulVec, dotProduct, Subsingleton.elim (default : κ) s]
  · refine finprod_congr fun v ↦ ?_
    rw [finFactor, FinitePlace.under_self, ciSup_unique]
    simp [mulVec, dotProduct, Subsingleton.elim (default : κ) s]

section Absolute

open IntermediateField

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- The absolute twisted height of a nonzero point of a one-dimensional space. -/
theorem absMulHeight_of_subsingleton {κ : Type*} [Fintype κ] [DecidableEq κ] [Subsingleton κ]
    (B : Twist K κ) {x : κ → Ω} (hx : x ≠ 0) (s : κ) :
    B.absMulHeight x = ((∏ φ : K →+* ℂ, ‖B.arch φ s s‖) *
      ∏ᶠ v : FinitePlace K, v (B.fin v s s)) ^ ((finrank ℚ K : ℝ))⁻¹ := by
  have hs : x s ≠ 0 := fun h ↦ hx (funext fun t ↦ by rwa [Subsingleton.elim t s])
  have hx1 : x = x s • (algebraMap K Ω ∘ fun _ ↦ 1) :=
    funext fun t ↦ by simp [Subsingleton.elim t s]
  rw [hx1, B.absMulHeight_smul _ hs, absMulHeight_algebraMap, mulHeight_const_one]

theorem absMulHeight_rep_mk {κ : Type*} [Fintype κ] [DecidableEq κ] (B : Twist K κ)
    {x : κ → Ω} (hx : x ≠ 0) : B.absMulHeight (Projectivization.mk Ω x hx).rep =
      B.absMulHeight x := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep Ω x hx
  rw [← ha, Units.smul_def, B.absMulHeight_smul _ a.ne_zero]

/-- **The absolute twisted height of a subspace** `V` of `Ωⁿ` (RT96 §1): the absolute twisted
height, for `⋀^k A` with `k = dim V`, of the Plücker coordinates of `V`. -/
noncomputable def absSubspaceHeight (V : Submodule Ω (ι → Ω)) : ℝ :=
  (A.exteriorPower (finrank Ω V)).absMulHeight (V.pluckerPoint rfl).rep

theorem absSubspaceHeight_pos (V : Submodule Ω (ι → Ω)) : 0 < A.absSubspaceHeight V :=
  (A.exteriorPower _).absMulHeight_pos (V.pluckerPoint rfl).rep_ne_zero

theorem absSubspaceHeight_eq_pluckerPoint {k : ℕ} {V : Submodule Ω (ι → Ω)}
    (hV : finrank Ω V = k) :
    A.absSubspaceHeight V = (A.exteriorPower k).absMulHeight (V.pluckerPoint hV).rep := by
  subst hV
  rfl

/-- **The height of a subspace is computed by any basis.** -/
theorem absSubspaceHeight_eq {k : ℕ} {V : Submodule Ω (ι → Ω)} (hV : finrank Ω V = k)
    (b : Basis (Fin k) Ω V) :
    A.absSubspaceHeight V = (A.exteriorPower k).absMulHeight (plucker k fun i ↦ (b i : ι → Ω)) := by
  have hb := plucker_ne_zero (Submodule.linearIndependent_coe_basis b)
  rw [A.absSubspaceHeight_eq_pluckerPoint hV, Submodule.pluckerPoint_eq_mk hV b hb,
    absMulHeight_rep_mk]

/-- **The height of a span**: for `k` linearly independent points, the height of the subspace
they span is the height of their Plücker coordinates. -/
theorem absSubspaceHeight_span_range {k : ℕ} {v : Fin k → ι → Ω} (hv : LinearIndependent Ω v) :
    A.absSubspaceHeight (Submodule.span Ω (Set.range v)) =
      (A.exteriorPower k).absMulHeight (plucker k v) := by
  have hV : finrank Ω (Submodule.span Ω (Set.range v)) = k := by
    rw [finrank_span_eq_card hv, Fintype.card_fin]
  rw [A.absSubspaceHeight_eq_pluckerPoint hV, Submodule.pluckerPoint_span_range hv hV,
    absMulHeight_rep_mk]

/-- **The height of the whole space is `|det A|_𝔸`** (RT96 §1). -/
theorem absSubspaceHeight_top : A.absSubspaceHeight (⊤ : Submodule Ω (ι → Ω)) = A.absDet := by
  set e := (Fintype.equivFin ι).symm
  have hv : LinearIndependent Ω (Pi.basisFun Ω ι ∘ e) :=
    (Pi.basisFun Ω ι).linearIndependent.comp e e.injective
  have hspan : Submodule.span Ω (Set.range (Pi.basisFun Ω ι ∘ e)) = ⊤ := by
    rw [Set.range_comp, e.range_eq_univ, Set.image_univ, Basis.span_eq]
  obtain ⟨s⟩ : Nonempty (Set.powersetCard ι (Fintype.card ι)) :=
    ⟨⟨Finset.univ, Finset.card_univ⟩⟩
  have : Subsingleton (Set.powersetCard ι (Fintype.card ι)) :=
    ⟨fun s t ↦ Subtype.ext <| by
      rw [Finset.eq_univ_of_card _ (Set.powersetCard.card_eq s),
        Finset.eq_univ_of_card _ (Set.powersetCard.card_eq t)]⟩
  rw [← hspan, A.absSubspaceHeight_span_range hv,
    absMulHeight_of_subsingleton _ (plucker_ne_zero hv) s, absDet]
  simp only [exteriorPower_arch, exteriorPower_fin, compound_card_apply]

end Absolute

end NumberField.Twist

end
end IntervalSource4
