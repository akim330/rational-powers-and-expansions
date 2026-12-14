import Proofs.NumberTheory.EFBaseChange
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
Adapted for Lean 4.36 from rwst/Subspace-Theorems at commit
30cdebcd87e4d990b3f08e1b3828b3bda7883c06. See Subspace-LICENSE.txt.
The original copyright and authorship are recorded at each source
boundary. The port groups imports and uses individual Lean sections.
Only the approximation-domain part of FormSystemFamily is needed.
-/

-- Upstream file DiophantineApproximation/SubspaceAffine.lean
section IntervalSource126
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs.



/-!
# The Subspace Theorem for `S`-integral points

**Layer 6.4.** For a number field `K`, a finite set `S` of finite places carried as height-one
primes of `𝓞 K`, an absolute value `w v` of a finite extension `F` over every infinite place and
every place of `S`, forms `L v i : Module.Dual F (Fⁱ)` independent over `F` at each of them, and
`ε > 0`, the points `x ≠ 0` of `Kⁱ` with **`S`-integral coordinates** and

```text
(∏_{v | ∞} (∏ᵢ ‖L_{v,i} x‖_v) ^ mult v) * ∏_{v ∈ S} ∏ᵢ ‖L_{v,i} x‖_v ≤ H(x) ^ (-ε)
```

lie in finitely many proper subspaces of `Kⁱ`. This is Bombieri–Gubler's Corollary 7.2.5, the
form every application quotes: the inequality has no local denominators, the exponent is `-ε`
rather than `-#ι - ε`, and all of the arithmetic sits in the words "`S`-integral".

It is Layer 6.3 and the dictionary of `AffineProd.lean`, and nothing else. In one direction the
`S`-part of the height dominates the height, so the affine inequality implies the projective one
and 6.3 applies. In the other — Theorem 7.2.6, proved here so that the library carries one
theorem and not two — every solution of the projective inequality is, after one scaling to an
`S`-primitive point and after enlarging the data, an `S`-integral solution of the affine one; so
the affine form is no weaker, and composing the two recovers 6.3.

## Main results

* `NumberField.exists_finset_submodule_of_integer_of_affineProd_le`: **the milestone**.
* `NumberField.exists_finset_submodule_setOf_integer_of_affineProd_le_subset`: the same read as
  an inclusion of the solution set in a finite union of proper subspaces.
* `NumberField.exists_finset_forall_exists_smul_affineProd_le`: the converse — the data of the
  affine form that catches every solution of the projective one.
* `NumberField.exists_finset_superset_forall_exists_isPrimitive_smul`: Layer 0.3's normalisation
  in the form the converse needs.
* `NumberField.approxProd_congr`: the central quantity depends on the absolute values and the
  forms only at the places it is taken over.

## Implementation notes

⚠ **The affine form is 6.3 plus the `S`-part of the height, and no new estimate.** The whole of
the forward direction is `AffineProd.lean`'s factorisation together with `H(x) ≤ Hs x`: the
`#ι` local denominators of `approxProd`, which the affine statement drops, are exactly the `#ι`
copies of the height that the exponent `-#ι - ε` carries against the affine `-ε`.

⚠ **`S`-integrality suffices forwards and does not suffice backwards.** For an `S`-integral point
`Hs x` can exceed `H(x)` — the height lost at a place of `S` the coordinates do not fill — and
then the affine inequality is *stronger* than the projective one, which is the direction the
milestone needs. The converse therefore normalises to an `S`-primitive point, where Layer 0.3
makes the two equal. This asymmetry is why Bombieri–Gubler state Corollary 7.2.5 for `S`-integers
and Theorem 7.2.6 for primitive points.

⚠ **The converse enlarges three things at once**, and each is a different layer: every infinite
place must be present and every finite place outside `S` must be harmless, which is Layer 5.1's
coordinate forms, whose local factor is at most `1`; `S` must be large enough for a primitive
multiple to exist, which is Layer 0.3's localisation; and `w` must be defined and lie over `v` at
the added places, which is Layer 0.1's fibre. The third is why the converse returns a new family
`w'` instead of reusing `w`: the affine statement asks for an absolute value of `F` at *every*
infinite place, and the projective one only on `Sinf`.

⚠ **Scaling is invisible to both statements but not to the passage between them.** The projective
inequality and the subspaces are invariant under `x ↦ c • x`; the affine inequality is not, and a
point satisfies it only after being scaled to be primitive. So the converse returns the multiple,
and the subspace it lands in is the subspace of the original point.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Corollary 7.2.5 and Theorem 7.2.6.

This is Layer 6.4 of the `DiophantineApproximation` roadmap.
-/



open Finset Height IsDedekindDomain Module

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

/-- **Every finite set of finite places is contained in one over which every nonzero point has an
`S`-primitive multiple.** This is Layer 0.3's normalisation — Bombieri–Gubler's Theorem 7.2.6 —
returning the primitivity itself rather than the height identity it implies, which is what the
converse below needs. -/
theorem exists_finset_superset_forall_exists_isPrimitive_smul {ι : Type*} [Finite ι]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ S' : Finset (HeightOneSpectrum (𝓞 K)), S ⊆ S' ∧
      ∀ x : ι → K, x ≠ 0 → ∃ c : K, c ≠ 0 ∧
        (S' : Set (HeightOneSpectrum (𝓞 K))).IsPrimitive (c • x) := by
  classical
  obtain ⟨T, hST, hTfin, hTprin⟩ :=
    exists_finite_superset_isPrincipalIdealRing (S : Set (HeightOneSpectrum (𝓞 K)))
      S.finite_toSet
  have hcoe : (hTfin.toFinset : Set (HeightOneSpectrum (𝓞 K))) = T := hTfin.coe_toFinset
  refine ⟨hTfin.toFinset, fun v hv ↦ by simpa [hTfin.mem_toFinset] using hST hv, fun x hx ↦ ?_⟩
  have : IsPrincipalIdealRing ↥(T.integer K) := hTprin
  obtain ⟨c, hc0, hprim⟩ := exists_isPrimitive_mul T hx
  refine ⟨c, hc0, ?_⟩
  rw [hcoe, show (c • x) = fun i ↦ c * x i from funext fun i ↦ by simp]
  exact hprim

variable {ι : Type*} [Fintype ι]

omit [NumberField F] in
/-- **The central quantity sees the absolute values and the forms only at the places it is taken
over.** -/
theorem approxProd_congr (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    {w w' : AbsoluteValue K ℝ → AbsoluteValue F ℝ}
    {L L' : AbsoluteValue K ℝ → ι → Dual F (ι → F)}
    (hwI : ∀ v ∈ Sinf, w' v.1 = w v.1) (hwF : ∀ v ∈ Sfin, w' v.1 = w v.1)
    (hLI : ∀ v ∈ Sinf, L' v.1 = L v.1) (hLF : ∀ v ∈ Sfin, L' v.1 = L v.1) (x : ι → K) :
    approxProd Sinf Sfin w' L' x = approxProd Sinf Sfin w L x := by
  unfold approxProd
  congr 1
  · exact Finset.prod_congr rfl fun v hv ↦ by rw [hwI v hv, hLI v hv]
  · exact Finset.prod_congr rfl fun v hv ↦ by rw [hwF v hv, hLF v hv]

open scoped Classical in
/-- **The Subspace Theorem for `S`-integral points** (Bombieri–Gubler, Corollary 7.2.5) — the
affine form, and the form every application in Layer 8 consumes. The points `x ≠ 0` of `Kⁱ` whose
coordinates are `S`-integers and whose affine product is at most `H(x) ^ (-ε)` lie in finitely
many proper subspaces of `Kⁱ`. `[Nontrivial ι]` is `n ≥ 1`, without which the statement is
false. -/
theorem exists_finset_submodule_of_integer_of_affineProd_le [Nontrivial ι]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v : InfinitePlace K, (w v.1).LiesOver v.1)
    (hwFin : ∀ v ∈ S, (w (FinitePlace.mk v).1).LiesOver (FinitePlace.mk v).1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F))
    (hLInf : ∀ v : InfinitePlace K, LinearIndependent F (L v.1))
    (hLFin : ∀ v ∈ S, LinearIndependent F (L (FinitePlace.mk v).1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 → (∀ j, x j ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) →
        affineProd S w L x ≤ mulHeight x ^ (-ε) → ∃ W ∈ T, x ∈ W := by
  obtain ⟨T, hT, hcov⟩ := exists_finset_submodule_of_approxProd_le_extension
    (Finset.univ : Finset (InfinitePlace K)) (S.image FinitePlace.mk) w
    (fun v _ ↦ hwInf v)
    (fun v hv ↦ by obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hv; exact hwFin P hP)
    L (fun v _ ↦ hLInf v)
    (fun v hv ↦ by obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hv; exact hLFin P hP) hε
  exact ⟨T, hT, fun x hx hxS hb ↦ hcov x hx (approxProd_le_of_affineProd_le S w L hx hxS hb)⟩

/-- **The affine Subspace Theorem, read as an inclusion**: the solution set is contained in a
finite union of proper subspaces. -/
theorem exists_finset_submodule_setOf_integer_of_affineProd_le_subset [Nontrivial ι]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v : InfinitePlace K, (w v.1).LiesOver v.1)
    (hwFin : ∀ v ∈ S, (w (FinitePlace.mk v).1).LiesOver (FinitePlace.mk v).1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F))
    (hLInf : ∀ v : InfinitePlace K, LinearIndependent F (L v.1))
    (hLFin : ∀ v ∈ S, LinearIndependent F (L (FinitePlace.mk v).1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      {x : ι → K | x ≠ 0 ∧ (∀ j, x j ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) ∧
          affineProd S w L x ≤ mulHeight x ^ (-ε)} ⊆ ⋃ W ∈ T, (W : Set (ι → K)) := by
  obtain ⟨T, hT, hcov⟩ := exists_finset_submodule_of_integer_of_affineProd_le S w hwInf hwFin
    L hLInf hLFin hε
  refine ⟨T, hT, fun x hxmem ↦ ?_⟩
  obtain ⟨W, hWT, hxW⟩ := hcov x hxmem.1 hxmem.2.1 hxmem.2.2
  exact Set.mem_biUnion hWT hxW

open scoped Classical in
/-- **The affine form catches every solution of the projective one** (Bombieri–Gubler, Theorem
7.2.6). Given the data of Layer 6.3 there are a larger `S`, an absolute value `w' v` of `F` over
*every* infinite place and every place of `S`, and forms `L'` independent at each of them —
agreeing with `w` and `L` where those are given — such that every solution `x` of the projective
inequality has a nonzero multiple that is `S`-primitive and solves the affine inequality. With
the milestone above this recovers Layer 6.3, so the two forms of the Subspace Theorem are
equivalent. -/
theorem exists_finset_forall_exists_smul_affineProd_le
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwI : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwF : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F))
    (hLI : ∀ v ∈ Sinf, LinearIndependent F (L v.1))
    (hLF : ∀ v ∈ Sfin, LinearIndependent F (L v.1)) (ε : ℝ) :
    ∃ (S : Finset (HeightOneSpectrum (𝓞 K))) (w' : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
        (L' : AbsoluteValue K ℝ → ι → Dual F (ι → F)),
      (∀ v : InfinitePlace K, (w' v.1).LiesOver v.1) ∧
      (∀ v ∈ S, (w' (FinitePlace.mk v).1).LiesOver (FinitePlace.mk v).1) ∧
      (∀ v : InfinitePlace K, LinearIndependent F (L' v.1)) ∧
      (∀ v ∈ S, LinearIndependent F (L' (FinitePlace.mk v).1)) ∧
      ∀ x : ι → K, x ≠ 0 →
        approxProd Sinf Sfin w L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ c : K, c ≠ 0 ∧ (S : Set (HeightOneSpectrum (𝓞 K))).IsPrimitive (c • x) ∧
          affineProd S w' L' (c • x) ≤ mulHeight (c • x) ^ (-ε) := by
  obtain ⟨S, hS₀S, hprim⟩ := exists_finset_superset_forall_exists_isPrimitive_smul
    (ι := ι) (Sfin.image FinitePlace.maximalIdeal)
  have hsub : Sfin ⊆ S.image FinitePlace.mk := fun v hv ↦
    Finset.mem_image.2 ⟨FinitePlace.maximalIdeal v,
      hS₀S (Finset.mem_image_of_mem _ hv), FinitePlace.mk_maximalIdeal v⟩
  have hext : ∀ u : AbsoluteValue K ℝ, ∃ V : AbsoluteValue F ℝ,
      (IsInfinitePlace u ∨ IsFinitePlace u) → V.LiesOver u := by
    intro u
    by_cases h : IsInfinitePlace u ∨ IsFinitePlace u
    · obtain ⟨V, hV⟩ := (finite_nonempty_setOf_liesOver (F := F) u h).2
      exact ⟨V, fun _ ↦ hV⟩
    · exact ⟨(Classical.arbitrary (InfinitePlace F)).1, fun h' ↦ absurd h' h⟩
  choose V hV using hext
  set P : Set (AbsoluteValue K ℝ) := (fun v : InfinitePlace K ↦ v.1) '' (Sinf : Set _) ∪
    (fun v : FinitePlace K ↦ v.1) '' (Sfin : Set _) with hP
  have hPI : ∀ v : InfinitePlace K, v.1 ∈ P ↔ v ∈ Sinf := by
    intro v
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨v, h, rfl⟩⟩
    rcases h with ⟨v', hv', h⟩ | ⟨u, -, h⟩
    · rwa [← Subtype.ext h]
    · exact absurd h.symm (InfinitePlace.val_ne_finitePlace_val v u)
  have hPF : ∀ v : FinitePlace K, v.1 ∈ P ↔ v ∈ Sfin := by
    intro v
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨v, h, rfl⟩⟩
    rcases h with ⟨u, -, h⟩ | ⟨v', hv', h⟩
    · exact absurd h (InfinitePlace.val_ne_finitePlace_val u v)
    · rwa [← Subtype.ext h]
  set w' : AbsoluteValue K ℝ → AbsoluteValue F ℝ := fun u ↦ if u ∈ P then w u else V u with hw'
  set L' : AbsoluteValue K ℝ → ι → Dual F (ι → F) :=
    fun u ↦ if u ∈ P then L u else fun i ↦ LinearMap.proj i with hL'
  have hw'I : ∀ v : InfinitePlace K, w' v.1 = if v ∈ Sinf then w v.1 else V v.1 :=
    fun v ↦ by simp only [hw', hPI]
  have hw'F : ∀ v : FinitePlace K, w' v.1 = if v ∈ Sfin then w v.1 else V v.1 :=
    fun v ↦ by simp only [hw', hPF]
  have hL'I : ∀ v : InfinitePlace K, L' v.1 = if v ∈ Sinf then L v.1 else
      fun i ↦ LinearMap.proj i := fun v ↦ by simp only [hL', hPI]
  have hL'F : ∀ v : FinitePlace K, L' v.1 = if v ∈ Sfin then L v.1 else
      fun i ↦ LinearMap.proj i := fun v ↦ by simp only [hL', hPF]
  have hloInf : ∀ v : InfinitePlace K, (w' v.1).LiesOver v.1 := by
    intro v
    rw [hw'I]
    split_ifs with hv
    · exact hwI v hv
    · exact hV v.1 (Or.inl v.isInfinitePlace)
  have hloFin : ∀ v : FinitePlace K, (w' v.1).LiesOver v.1 := by
    intro v
    rw [hw'F]
    split_ifs with hv
    · exact hwF v hv
    · exact hV v.1 (Or.inr v.isFinitePlace)
  refine ⟨S, w', L', hloInf, fun v _ ↦ hloFin (FinitePlace.mk v), fun v ↦ ?_,
    fun v _ ↦ ?_, fun x hx hb ↦ ?_⟩
  · rw [hL'I]
    split_ifs with hv
    · exact hLI v hv
    · exact linearIndependent_proj
  · rw [hL'F]
    split_ifs with hv
    · exact hLF _ hv
    · exact linearIndependent_proj
  · obtain ⟨c, hc0, hprimx⟩ := hprim x hx
    refine ⟨c, hc0, hprimx, ?_⟩
    rw [affineProd_le_iff_of_isPrimitive S w' L' hprimx]
    calc approxProd Finset.univ (S.image FinitePlace.mk) w' L' (c • x)
        ≤ approxProd Sinf Sfin w' L' (c • x) := by
          refine approxProd_le_approxProd_of_subset (Finset.subset_univ _) hsub w'
            (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (c • x) (fun v _ hv ↦ ?_) (fun v _ hv ↦ ?_)
          · have := hloInf v
            simp only [hL'I, hv, ↓reduceIte]
            exact prod_proj_div_iSup_le_one (w' v.1) v.1 (c • x)
          · have := hloFin v
            simp only [hL'F, hv, ↓reduceIte]
            exact prod_proj_div_iSup_le_one (w' v.1) v.1 (c • x)
      _ = approxProd Sinf Sfin w L (c • x) :=
          approxProd_congr Sinf Sfin (fun v hv ↦ by rw [hw'I]; simp [hv])
            (fun v hv ↦ by rw [hw'F]; simp [hv]) (fun v hv ↦ by rw [hL'I]; simp [hv])
            (fun v hv ↦ by rw [hL'F]; simp [hv]) (c • x)
      _ = approxProd Sinf Sfin w L x := approxProd_smul Sinf Sfin w hwI hwF L x hc0
      _ ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) := hb
      _ = mulHeight (c • x) ^ (-(Fintype.card ι : ℝ) - ε) := by
          rw [Height.mulHeight_smul_eq_mulHeight x hc0]

end NumberField

section Examples

/-! ### Acceptance criteria -/

open Height IsDedekindDomain Module NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
variable {ι : Type*} [Fintype ι]

/-- **The affine product written out.** The milestone is the statement of Bombieri–Gubler's
Corollary 7.2.5 verbatim, with no denominators and with the product over the infinite places and
`S`. -/
example [Nontrivial ι] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v : InfinitePlace K, (w v.1).LiesOver v.1)
    (hwFin : ∀ v ∈ S, (w (FinitePlace.mk v).1).LiesOver (FinitePlace.mk v).1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F))
    (hLInf : ∀ v : InfinitePlace K, LinearIndependent F (L v.1))
    (hLFin : ∀ v ∈ S, LinearIndependent F (L (FinitePlace.mk v).1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 → (∀ j, x j ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) →
        (∏ v : InfinitePlace K,
            (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j))) ^ v.mult) *
          ∏ v ∈ S, ∏ i, w (FinitePlace.mk v).1
            (L (FinitePlace.mk v).1 i fun j ↦ algebraMap K F (x j)) ≤ mulHeight x ^ (-ε) →
        ∃ W ∈ T, x ∈ W :=
  exists_finset_submodule_of_integer_of_affineProd_le S w hwInf hwFin L hLInf hLFin hε

/-- **The affine form implies Layer 6.3**, which with the milestone makes the two equivalent: the
converse produces the data and the scaling, the milestone produces the subspaces, and the
subspaces of the multiple are the subspaces of the point. -/
example [Nontrivial ι] (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwI : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwF : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F))
    (hLI : ∀ v ∈ Sinf, LinearIndependent F (L v.1))
    (hLF : ∀ v ∈ Sfin, LinearIndependent F (L v.1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 →
        approxProd Sinf Sfin w L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W := by
  obtain ⟨S, w', L', hloI, hloF, hliI, hliF, hkey⟩ :=
    exists_finset_forall_exists_smul_affineProd_le Sinf Sfin w hwI hwF L hLI hLF ε
  obtain ⟨T, hT, hcov⟩ :=
    exists_finset_submodule_of_integer_of_affineProd_le S w' hloI hloF L' hliI hliF hε
  refine ⟨T, hT, fun x hx hb ↦ ?_⟩
  obtain ⟨c, hc0, hprimx, haff⟩ := hkey x hx hb
  obtain ⟨W, hWT, hmem⟩ := hcov (c • x) (smul_ne_zero hc0 hx)
    ((Set.isPrimitive_iff _ _).mp hprimx).1 haff
  refine ⟨W, hWT, ?_⟩
  rw [← inv_smul_smul₀ hc0 x]
  exact W.smul_mem c⁻¹ hmem

end Examples

end
end IntervalSource126

-- Upstream file DiophantineApproximation/SubspaceSystem.lean
section IntervalSource127
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/








-- Used only inside proofs.





-- Used only by the acceptance criteria.



/-!
# Systems of inequalities: the form the quantitative Subspace Theorem counts

**Layer 9.1.** Let `K` be a number field, `S` a finite set of primes of `𝓞 K`, `F / K` a finite
extension, `w v` an absolute value of `F` over each place `v` of `K`, and `L v i` linear forms over
`F`, all as in the affine Subspace Theorem (Layer 6.4). The quantitative theory (Evertse, "On the
Quantitative Subspace Theorem", §2) does not count the solutions of the product inequality of 6.4
but those of a **system**

```text
|L v i (x)|_v  ≤  C v · H(x) ^ (c v i)      for every place v of S∞ ∪ S and every i,
```

in `x` with `S`-integral coordinates, where `H` is the **affine** height (`ArithmeticHeights` 0.5).
The places of the system are indexed by `InfinitePlace K ⊕ S`, and at an infinite place the local
value is `w v (·) ^ mult v`, as in `NumberField.affineProd`. Evertse's absolute values are the
`[K : ℚ]`-th roots of these and his height is the `[K : ℚ]`-th root of `mulHeightAff`, so **the
exponents `c v i` are the same numbers in both normalizations**, and only the constants change,
`C v` here being his `C v ^ [K : ℚ]`.

The two directions of "the product inequality is equivalent to finitely many systems" are
`NumberField.affineProd_le_of_mem_systemSet` — the product of the inequalities of a system is the
product inequality, with the weight `∑ c v i` as its exponent — and
`NumberField.exists_finset_forall_exists_mem_systemSet`: for `δ > 0` there are finitely many
exponent systems, each of weight at most `-δ / 2`, such that for **any** positive constants every
`S`-integral solution of `affineProd ≤ H(x) ^ (-δ)` of large enough height satisfies one of them.
Evertse's Theorem A, the Subspace Theorem for one system of weight `< 0`, is then 6.4
(`NumberField.exists_finset_submodule_of_systemWeight_neg`).

Evertse's **normalization** (2.4) is `NumberField.IsNormalizedSystem`: coefficients of height at
most `H` and degree at most `D` over `K`, at most `R` distinct forms, `∏ C v` at most
`∏ |det L v|_v ^ (1 / n)`, weight at most `-δ` with `0 < δ ≤ 1`, and `max_i c v i` equal to the
normalized local degree `s(v)` — `mult v / [K : ℚ]` at the infinite places and `0` at the finite
ones. Under it the product of a system is **Schmidt's normalized inequality**
`|L₁(x) ⋯ Lₙ(x)| ≤ |det| · H(x) ^ (-δ)` (`NumberField.affineProd_le_systemDet_mul_rpow`). A
solution is **large** (`NumberField.IsLargeSolution`) if its absolute affine height is at least
`max (2 H) (n ^ (2 n / δ))`.

## Main definitions

* `NumberField.systemPlace`, `NumberField.systemAbs`, `NumberField.systemValue`: the places of a
  system, the local size at each, and the value of a form there.
* `NumberField.systemSet`: the solutions of a system, `S`-integrality included.
* `NumberField.systemWeight`, `NumberField.systemConst`, `NumberField.systemDet`,
  `NumberField.systemExponent`: `∑ c v i`, `∏ C v`, `∏ |det L v|_v` and `s(v)`.
* `NumberField.IsNormalizedSystem`: Evertse's normalization (2.4).
* `NumberField.IsLargeSolution`: the large solutions.

## Main results

* `NumberField.affineProd_eq_prod_systemValue`: the affine quantity of 6.4 is the product of the
  local values of a system.
* `NumberField.affineProd_le_of_mem_systemSet`: a solution of a system satisfies the product
  inequality with exponent the weight.
* `NumberField.affineProd_le_systemDet_mul_rpow`: under the normalization, Schmidt's inequality.
* `NumberField.exists_finset_submodule_of_systemWeight_neg`: **Evertse's Theorem A**.
* `NumberField.exists_systemValue_le_mul_mulHeightAff`: every local value is at most a constant
  times the affine height.
* `NumberField.exists_finset_forall_exists_mem_systemSet`: **the reduction to finitely many
  systems** (Evertse, §2, "by an elementary combinatorial argument").

## Implementation notes

⚠ **The reduction is stated against the affine height, and then it needs no unit.** Evertse's
product inequality (2.2) has `H(x)` affine on the right; 6.4 has the projective height, which is
at most the affine one, so (2.2) implies 6.4's inequality but not conversely. Against the affine
height every local value is at most `A · H(x)` — a coordinate is at most the height at every place
— so the exponents `log |L v i x|_v / log H(x)` are bounded above by `2` for large `H(x)`, with no
normalization of `x`, no fundamental inequality and no independence of the forms. That is the
difference from Layer 5.1, which measured against the projective height and had to move `x` by an
`S`-unit first.

⚠ **The exponents are not bounded below, and need not be.** A form may vanish at `x`, and a value
may be as small as it likes. The reduction clamps every exponent below at `-M` with
`M = 2 · #(places × forms) + δ + 1`: if some exponent is clamped, the others are at most `2` and the
weight is at most `-δ` anyway, and if none is, the weight is the logarithm of the product. So
**vanishing forms need no separate case**, unlike 5.1's classes, which had to leave the kernels to
6.2.

⚠ **The constants are free, and the normalization of the exponents is not.** The exponent grid does
not depend on the constants, and for any `C v > 0` the level `Q₀` absorbs them; choosing
`C v = |det L v|_v ^ (1 / n)` meets the third condition of (2.4) with equality. The last condition,
`max_i c v i = s(v)`, is **not** produced and cannot be without moving the point: at a finite
place `v ∈ S` it asks `|L v i x|_v ≤ C v` for every `i`, and the `S`-integral points `p ^ (-k) · y`
violate it for every constant. It is a condition on the representative of the projective point,
achieved by an `S`-unit (5.1's Lemma 7.5.4 with the weights `s(v)`), and it is what the gap
principle (9.2) uses, through `c v i ≤ s(v)`.

⚠ **Theorem A needs `[Nontrivial ι]` and a strict weight.** For `n = 1` the only proper subspace is
`0` and the system `|x| ≤ H(x) ^ (-1)` over `ℚ` has the solution `1`; that is the rejection test
below. The small solutions — of affine height below `(∏ C v) ^ (2 n / κ)` for weight `-κ` — are
finite in number by Northcott, because the affine height of a tuple bounds the height of every
coordinate, and each contributes its own line; the large ones satisfy 6.4's inequality with
exponent `κ / 2`.

## References

J.-H. Evertse, *On the Quantitative Subspace Theorem*, Zap. Nauchn. Sem. POMI **377** (2010),
217–240; J. Math. Sci. **171** (2010), 824–837 (arXiv:1008.2268), §2, systems (2.3) and
normalization (2.4).

W. M. Schmidt, *The subspace theorem in Diophantine approximations*, Compositio Math. **69**
(1989), 121–173.

This is Layer 9.1 of the `DiophantineApproximation` roadmap.
-/



open Height IsDedekindDomain Module

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
variable {ι : Type*} [Fintype ι]

/-- **The places of a system**: the infinite places of `K` and the finite places of the primes of
`S`, as absolute values of `K`. -/
noncomputable def systemPlace (S : Finset (HeightOneSpectrum (𝓞 K))) :
    InfinitePlace K ⊕ S → AbsoluteValue K ℝ
  | .inl v => v.1
  | .inr v => (FinitePlace.mk v.1).1

/-- The multiplicity of a place of a system: `mult v` at an infinite place, `1` at a finite one. -/
noncomputable def systemMult (S : Finset (HeightOneSpectrum (𝓞 K))) : InfinitePlace K ⊕ S → ℕ
  | .inl v => v.mult
  | .inr _ => 1

/-- **The local size at a place of a system**, in Mathlib's normalization: `w v (a) ^ mult v`, so
that the product over the places of a system is the product formula's. -/
noncomputable def systemAbs (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ) (p : InfinitePlace K ⊕ S) (a : F) : ℝ :=
  w (systemPlace S p) a ^ systemMult S p

/-- **The value of the `i`-th form of a system at `x`**, measured at the place `p`. -/
noncomputable def systemValue (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ) (L : AbsoluteValue K ℝ → ι → Dual F (ι → F))
    (p : InfinitePlace K ⊕ S) (i : ι) (x : ι → K) : ℝ :=
  systemAbs S w p (L (systemPlace S p) i fun j ↦ algebraMap K F (x j))

/-- **The solutions of a system of inequalities** (Evertse's (2.3)): the points with `S`-integral
coordinates at which every form is at most `C p · H(x) ^ (c p i)` at every place of the system,
`H` being the affine height. -/
def systemSet (S : Finset (HeightOneSpectrum (𝓞 K))) (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (C : InfinitePlace K ⊕ S → ℝ)
    (c : InfinitePlace K ⊕ S → ι → ℝ) : Set (ι → K) :=
  {x | (∀ j, x j ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) ∧
    ∀ p i, systemValue S w L p i x ≤ C p * mulHeightAff x ^ c p i}

/-- **The weight of a system**, `∑ c v i` over the places and the forms. -/
noncomputable def systemWeight {S : Finset (HeightOneSpectrum (𝓞 K))}
    (c : InfinitePlace K ⊕ S → ι → ℝ) : ℝ :=
  ∑ p, ∑ i, c p i

/-- The product of the constants of a system. -/
noncomputable def systemConst {S : Finset (HeightOneSpectrum (𝓞 K))}
    (C : InfinitePlace K ⊕ S → ℝ) : ℝ :=
  ∏ p, C p

/-- **The determinant product** `∏ |det L v|_v` over the places of a system, the right-hand side
of Schmidt's normalized inequality. -/
noncomputable def systemDet (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ) (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) :
    ℝ :=
  ∏ p, systemAbs S w p (LinearMap.det (LinearMap.pi (L (systemPlace S p))))

/-- **The normalized local degree** `s(v)`: `mult v / [K : ℚ]` at an infinite place and `0` at a
finite one. The values at the infinite places sum to `1`. -/
noncomputable def systemExponent (S : Finset (HeightOneSpectrum (𝓞 K))) :
    InfinitePlace K ⊕ S → ℝ
  | .inl v => v.mult / finrank ℚ K
  | .inr _ => 0

/-- **Evertse's normalization (2.4)** of a system, with parameters `H` (heights of the
coefficients), `D` (their degrees over `K`), `R` (the number of distinct forms) and `δ`. The last
two fields together say `max_i c p i = s(p)`. -/
structure IsNormalizedSystem (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ) (L : AbsoluteValue K ℝ → ι → Dual F (ι → F))
    (C : InfinitePlace K ⊕ S → ℝ) (c : InfinitePlace K ⊕ S → ι → ℝ) (H : ℝ) (D R : ℕ)
    (δ : ℝ) : Prop where
  /-- The coefficients have absolute height at most `H`. -/
  height_le : ∀ p i j, absMulHeight₁ (L (systemPlace S p) i (Pi.basisFun F ι j)) ≤ H
  /-- The coefficients have degree at most `D` over `K`. -/
  degree_le : ∀ p i j, (minpoly K (L (systemPlace S p) i (Pi.basisFun F ι j))).natDegree ≤ D
  /-- At most `R` distinct forms occur. -/
  ncard_le : (Set.range fun q : (InfinitePlace K ⊕ S) × ι ↦ L (systemPlace S q.1) q.2).ncard ≤ R
  /-- The constants are positive. -/
  const_pos : ∀ p, 0 < C p
  /-- The product of the constants is at most `(∏ |det L v|_v) ^ (1 / n)`. -/
  const_le : systemConst C ≤ systemDet S w L ^ (Fintype.card ι : ℝ)⁻¹
  delta_pos : 0 < δ
  delta_le_one : δ ≤ 1
  /-- The weight is at most `-δ`. -/
  weight_le : systemWeight c ≤ -δ
  /-- No exponent exceeds the normalized local degree. -/
  exponent_le : ∀ p i, c p i ≤ systemExponent S p
  /-- Some exponent at every place attains it. -/
  exists_exponent_eq : ∀ p, ∃ i, c p i = systemExponent S p

/-- **A large solution** (Evertse, Theorem B): its absolute affine height `H(x) ^ (1 / [K : ℚ])`
is at least `max (2 H) (n ^ (2 n / δ))`. The quantitative Subspace Theorem counts the subspaces
of these separately from the rest (Layers 9.3 and 9.4). -/
def IsLargeSolution (H δ : ℝ) (x : ι → K) : Prop :=
  max (2 * H) ((Fintype.card ι : ℝ) ^ (2 * Fintype.card ι / δ)) ≤
    mulHeightAff x ^ ((finrank ℚ K : ℝ)⁻¹)

omit [NumberField F] [Fintype ι] in
theorem systemValue_nonneg (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ) (L : AbsoluteValue K ℝ → ι → Dual F (ι → F))
    (p : InfinitePlace K ⊕ S) (i : ι) (x : ι → K) : 0 ≤ systemValue S w L p i x :=
  pow_nonneg (apply_nonneg _ _) _

omit [NumberField F] in
/-- **The affine quantity of 6.4 is the product of the local values of a system.** -/
theorem affineProd_eq_prod_systemValue (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ) (L : AbsoluteValue K ℝ → ι → Dual F (ι → F))
    (x : ι → K) : affineProd S w L x = ∏ p, ∏ i, systemValue S w L p i x := by
  rw [affineProd, Fintype.prod_sum_type, ← Finset.prod_coe_sort S]
  congr 1
  · exact Finset.prod_congr rfl fun v _ ↦ by rw [← Finset.prod_pow]; rfl
  · exact Finset.prod_congr rfl fun v _ ↦ Finset.prod_congr rfl fun i _ ↦ (pow_one _).symm

omit [NumberField F] in
/-- **A solution of a system satisfies the product inequality**, with the product of the constants
to the power `n` in front and the weight as the exponent. This is the easy direction of the
equivalence between the product inequality and finitely many systems. -/
theorem affineProd_le_of_mem_systemSet {S : Finset (HeightOneSpectrum (𝓞 K))}
    {w : AbsoluteValue K ℝ → AbsoluteValue F ℝ} {L : AbsoluteValue K ℝ → ι → Dual F (ι → F)}
    {C : InfinitePlace K ⊕ S → ℝ} {c : InfinitePlace K ⊕ S → ι → ℝ}
    {x : ι → K} (hx : x ∈ systemSet S w L C c) :
    affineProd S w L x ≤ systemConst C ^ Fintype.card ι * mulHeightAff x ^ systemWeight c := by
  have hH := mulHeightAff_pos x
  rw [affineProd_eq_prod_systemValue]
  calc ∏ p, ∏ i, systemValue S w L p i x ≤ ∏ p, ∏ i, (C p * mulHeightAff x ^ c p i) :=
        Finset.prod_le_prod₀ (fun p _ ↦ Finset.prod_nonneg fun i _ ↦ systemValue_nonneg ..)
          fun p _ ↦ Finset.prod_le_prod₀ (fun i _ ↦ systemValue_nonneg ..) fun i _ ↦ hx.2 p i
    _ = systemConst C ^ Fintype.card ι * mulHeightAff x ^ systemWeight c := by
        rw [systemConst, systemWeight, Real.rpow_sum_of_pos hH, ← Finset.prod_pow,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Real.rpow_sum_of_pos hH]

/-- **Under Evertse's normalization a system implies Schmidt's normalized inequality**
`|L₁(x) ⋯ Lₙ(x)| ≤ |det| · H(x) ^ (-δ)`, the form in which Schmidt's quantitative theorem of 1989
is stated. -/
theorem affineProd_le_systemDet_mul_rpow [Nonempty ι] {S : Finset (HeightOneSpectrum (𝓞 K))}
    {w : AbsoluteValue K ℝ → AbsoluteValue F ℝ} {L : AbsoluteValue K ℝ → ι → Dual F (ι → F)}
    {C : InfinitePlace K ⊕ S → ℝ} {c : InfinitePlace K ⊕ S → ι → ℝ} {H : ℝ} {D R : ℕ} {δ : ℝ}
    (hN : IsNormalizedSystem S w L C c H D R δ) {x : ι → K} (hx : x ∈ systemSet S w L C c) :
    affineProd S w L x ≤ systemDet S w L * mulHeightAff x ^ (-δ) := by
  have hdet0 : 0 ≤ systemDet S w L := Finset.prod_nonneg fun p _ ↦ pow_nonneg (apply_nonneg _ _) _
  have hC0 : 0 ≤ systemConst C := Finset.prod_nonneg fun p _ ↦ (hN.const_pos p).le
  have hN0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h2 : systemConst C ^ Fintype.card ι ≤ systemDet S w L :=
    calc systemConst C ^ Fintype.card ι
        ≤ (systemDet S w L ^ (Fintype.card ι : ℝ)⁻¹) ^ Fintype.card ι :=
          pow_le_pow_left₀ hC0 hN.const_le _
      _ = systemDet S w L := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hdet0, inv_mul_cancel₀ hN0, Real.rpow_one]
  have h3 : mulHeightAff x ^ systemWeight c ≤ mulHeightAff x ^ (-δ) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_mulHeightAff x) hN.weight_le
  exact (affineProd_le_of_mem_systemSet hx).trans
    (mul_le_mul h2 h3 (Real.rpow_nonneg (mulHeightAff_pos x).le _) hdet0)

open scoped Classical in
/-- **Evertse's Theorem A: the Subspace Theorem for a system.** The nonzero solutions of a system
of negative weight lie in finitely many proper subspaces of `Kⁿ`. The solutions of large affine
height satisfy the product inequality of 6.4 with half the weight as exponent; the others are
finite in number by Northcott, and each spans a line. -/
theorem exists_finset_submodule_of_systemWeight_neg [Nontrivial ι]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v : InfinitePlace K, (w v.1).LiesOver v.1)
    (hwFin : ∀ v ∈ S, (w (FinitePlace.mk v).1).LiesOver (FinitePlace.mk v).1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F))
    (hLInf : ∀ v : InfinitePlace K, LinearIndependent F (L v.1))
    (hLFin : ∀ v ∈ S, LinearIndependent F (L (FinitePlace.mk v).1))
    {C : InfinitePlace K ⊕ S → ℝ} (hC : ∀ p, 0 ≤ C p) {c : InfinitePlace K ⊕ S → ι → ℝ}
    (hc : systemWeight c < 0) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x ∈ systemSet S w L C c, x ≠ 0 → ∃ W ∈ T, x ∈ W := by
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ systemWeight c = -κ := ⟨-systemWeight c, by linarith,
    by ring⟩
  set A : ℝ := systemConst C ^ Fintype.card ι with hAdef
  have hA0 : 0 ≤ A := pow_nonneg (Finset.prod_nonneg fun p _ ↦ hC p) _
  obtain ⟨T₁, hT₁, hcov⟩ := exists_finset_submodule_of_integer_of_affineProd_le S w hwInf hwFin
    L hLInf hLFin (half_pos hκ0)
  set B : ℝ := max 1 (A ^ (2 / κ)) with hB
  have hfin : {x : ι → K | mulHeightAff x ≤ B}.Finite :=
    (Set.Finite.pi (t := fun _ : ι ↦ {a : K | mulHeight₁ a ≤ B})
      fun _ ↦ NumberField.finite_setOfPred_mulHeight₁_le K B).subset
      fun x hx j _ ↦ (mulHeight₁_le_mulHeightAff x j).trans hx
  refine ⟨T₁ ∪ hfin.toFinset.image fun x ↦ K ∙ x, fun W hW ↦ ?_, fun x hx hx0 ↦ ?_⟩
  · rcases Finset.mem_union.1 hW with hW | hW
    · exact hT₁ W hW
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hW
    intro htop
    have h1 : finrank K (K ∙ x) ≤ 1 := by
      rcases eq_or_ne x 0 with rfl | hx
      · rw [Submodule.span_singleton_eq_bot.2 rfl, finrank_bot]; exact zero_le_one
      · exact (finrank_span_singleton hx).le
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
    exact absurd h1 (not_le.2 Fintype.one_lt_card)
  by_cases hsmall : mulHeightAff x ≤ B
  · exact ⟨K ∙ x, Finset.mem_union_right _ (Finset.mem_image.2 ⟨x, hfin.mem_toFinset.2 hsmall,
      rfl⟩), Submodule.mem_span_singleton_self x⟩
  push Not at hsmall
  have hHpos : 0 < mulHeightAff x := mulHeightAff_pos x
  have hAle : A ≤ mulHeightAff x ^ (κ / 2) :=
    calc A = (A ^ (2 / κ)) ^ (κ / 2) := by
          rw [← Real.rpow_mul hA0, div_mul_div_comm, mul_comm 2 κ, div_self (by positivity),
            Real.rpow_one]
      _ ≤ mulHeightAff x ^ (κ / 2) := Real.rpow_le_rpow (Real.rpow_nonneg hA0 _)
          ((le_max_right _ _).trans hsmall.le) (by positivity)
  obtain ⟨W, hW, hxW⟩ := hcov x hx0 hx.1 <|
    calc affineProd S w L x ≤ A * mulHeightAff x ^ systemWeight c :=
          affineProd_le_of_mem_systemSet hx
      _ ≤ mulHeightAff x ^ (κ / 2) * mulHeightAff x ^ (-κ) := by
          rw [hκ]; exact mul_le_mul_of_nonneg_right hAle (Real.rpow_nonneg hHpos.le _)
      _ = mulHeightAff x ^ (-(κ / 2)) := by rw [← Real.rpow_add hHpos]; congr 1; ring
      _ ≤ mulHeight x ^ (-(κ / 2)) :=
          Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one (one_le_mulHeight x))
            (mulHeight_le_mulHeightAff x) (by linarith)
  exact ⟨W, Finset.mem_union_left _ hW, hxW⟩

omit [Fintype ι] in
/-- **A coordinate is at most the affine height at every place of a system**, counted with its
multiplicity. -/
theorem systemPlace_pow_le_mulHeightAff [Finite ι] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (p : InfinitePlace K ⊕ S) (x : ι → K) (j : ι) :
    systemPlace S p (x j) ^ systemMult S p ≤ mulHeightAff x := by
  refine le_trans ?_ (mulHeight₁_le_mulHeightAff x j)
  rcases p with v | v
  · change v (x j) ^ v.mult ≤ mulHeight₁ (x j)
    rcases eq_or_ne (x j) 0 with h | h
    · rw [h, map_zero, zero_pow InfinitePlace.mult_ne_zero]; exact zero_le_one.trans
        (one_le_mulHeight₁ _)
    · have := prod_apply_le_mulHeight₁ {v} (∅ : Finset (FinitePlace K)) h
      rwa [Finset.prod_singleton, Finset.prod_empty, mul_one] at this
  · change FinitePlace.mk v.1 (x j) ^ 1 ≤ mulHeight₁ (x j)
    rw [pow_one]
    exact (le_max_left _ _).trans ((FinitePlace.mk v.1).max_apply_one_le_mulHeight₁ (x j))

omit [NumberField K] in
theorem systemMult_ne_zero (S : Finset (HeightOneSpectrum (𝓞 K))) (p : InfinitePlace K ⊕ S) :
    systemMult S p ≠ 0 := by
  rcases p with v | v
  · exact InfinitePlace.mult_ne_zero
  · exact one_ne_zero

omit [Fintype ι] in
open scoped Classical in
/-- **Every local value of a system is at most a constant times the affine height.** A form is a
combination of the coordinates and each coordinate is at most the height at every place; no
independence of the forms and no integrality of the point is used. -/
theorem exists_systemValue_le_mul_mulHeightAff [Finite ι] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v : InfinitePlace K, (w v.1).LiesOver v.1)
    (hwFin : ∀ v ∈ S, (w (FinitePlace.mk v).1).LiesOver (FinitePlace.mk v).1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ p i (x : ι → K), systemValue S w L p i x ≤ A * mulHeightAff x := by
  have := Fintype.ofFinite ι
  set b : InfinitePlace K ⊕ S → ι → ℝ := fun p i ↦ (∑ j, w (systemPlace S p)
    (L (systemPlace S p) i fun k ↦ if j = k then 1 else 0)) ^ systemMult S p with hb
  have hb0 : ∀ p i, 0 ≤ b p i := fun p i ↦
    pow_nonneg (Finset.sum_nonneg fun j _ ↦ apply_nonneg _ _) _
  have hlies : ∀ p : InfinitePlace K ⊕ S, (w (systemPlace S p)).LiesOver (systemPlace S p) := by
    rintro (v | v)
    · exact hwInf v
    · exact hwFin v.1 v.2
  refine ⟨1 + ∑ p, ∑ i, b p i, le_add_of_nonneg_right (Finset.sum_nonneg fun p _ ↦
    Finset.sum_nonneg fun i _ ↦ hb0 p i), fun p i x ↦ ?_⟩
  have hbA : b p i ≤ 1 + ∑ p, ∑ i, b p i := by
    refine le_add_of_nonneg_of_le zero_le_one ?_
    exact (Finset.single_le_sum (fun i _ ↦ hb0 p i) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun p ↦ ∑ i, b p i)
        (fun p _ ↦ Finset.sum_nonneg fun i _ ↦ hb0 p i) (Finset.mem_univ p))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hbA (mulHeightAff_pos x).le)
  have := hlies p
  set m := systemMult S p with hm
  have hm0 : m ≠ 0 := systemMult_ne_zero S p
  set Q := mulHeightAff x with hQ
  have hQ0 : 0 ≤ Q := (mulHeightAff_pos x).le
  set T : ℝ := Q ^ (m⁻¹ : ℝ) with hT
  have hT0 : 0 ≤ T := Real.rpow_nonneg hQ0 _
  have hcoord : ∀ j, w (systemPlace S p) (algebraMap K F (x j)) ≤ T := fun j ↦ by
    rw [AbsoluteValue.apply_algebraMap_of_liesOver (v := systemPlace S p)]
    refine (pow_le_pow_iff_left₀ (apply_nonneg _ _) hT0 hm0).1 ?_
    rw [hT, Real.rpow_inv_natCast_pow hQ0 hm0]
    exact systemPlace_pow_le_mulHeightAff S p x j
  have hsum : w (systemPlace S p) (L (systemPlace S p) i fun j ↦ algebraMap K F (x j)) ≤
      T * ∑ j, w (systemPlace S p) (L (systemPlace S p) i fun k ↦ if j = k then 1 else 0) := by
    rw [LinearMap.pi_apply_eq_sum_univ, Finset.mul_sum]
    refine (AbsoluteValue.sum_le _ _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [smul_eq_mul, map_mul]
    exact mul_le_mul_of_nonneg_right (hcoord j) (apply_nonneg _ _)
  calc systemValue S w L p i x
      ≤ (T * ∑ j, w (systemPlace S p)
          (L (systemPlace S p) i fun k ↦ if j = k then 1 else 0)) ^ m :=
        pow_le_pow_left₀ (apply_nonneg _ _) hsum _
    _ = b p i * Q := by rw [mul_pow, hT, Real.rpow_inv_natCast_pow hQ0 hm0, mul_comm]

omit [NumberField K] in
private theorem rpow_div_log_eq {Q a : ℝ} (hQ : 1 < Q) (ha : 0 < a) :
    Q ^ (Real.log a / Real.log Q) = a := by
  rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ (Real.log_pos hQ).ne',
    Real.exp_log ha]

open scoped Classical in
/-- **The reduction to finitely many systems** (Evertse, §2). For `δ > 0` there are finitely many
exponent systems `c`, each of weight at most `-δ / 2`, such that for any positive constants `C`
there is a level `Q₀` above which every `S`-integral solution of the product inequality
`affineProd ≤ H(x) ^ (-δ)` satisfies the system `(C, c)` for one of them. With 6.4 or
`NumberField.affineProd_le_of_mem_systemSet` in the other direction, the product inequality and
the systems are equivalent. The exponents are the logarithms of the local values over
`log H(x)`, clamped below and rounded up on a grid of mesh `1 / m`. -/
theorem exists_finset_forall_exists_mem_systemSet (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v : InfinitePlace K, (w v.1).LiesOver v.1)
    (hwFin : ∀ v ∈ S, (w (FinitePlace.mk v).1).LiesOver (FinitePlace.mk v).1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ 𝒞 : Finset (InfinitePlace K ⊕ S → ι → ℝ), (∀ c ∈ 𝒞, systemWeight c ≤ -δ / 2) ∧
      ∀ C : InfinitePlace K ⊕ S → ℝ, (∀ p, 0 < C p) → ∃ Q₀ : ℝ, ∀ x : ι → K,
        (∀ j, x j ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) →
        affineProd S w L x ≤ mulHeightAff x ^ (-δ) → Q₀ ≤ mulHeightAff x →
        ∃ c ∈ 𝒞, x ∈ systemSet S w L C c := by
  obtain ⟨A, hA1, hA⟩ := exists_systemValue_le_mul_mulHeightAff S w hwInf hwFin L
  set P : ℕ := Fintype.card ((InfinitePlace K ⊕ S) × ι) with hP
  set M : ℝ := 2 * P + δ + 1 with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 4 * P / δ + 1 < m := exists_nat_gt _
  have hPδ : 0 ≤ 4 * (P : ℝ) / δ := by positivity
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hPm : 2 * (P : ℝ) / m ≤ δ / 2 := by
    rw [div_le_iff₀ hm0]
    have := (div_lt_iff₀ hδ).1 (lt_of_le_of_lt (le_add_of_nonneg_right zero_le_one) hm)
    linarith
  set G : Finset ℝ := (Finset.Icc (-⌈M * m⌉) (3 * (m : ℤ))).image fun k : ℤ ↦ (k : ℝ) / m
    with hG
  set 𝒞' : Set (InfinitePlace K ⊕ S → ι → ℝ) :=
    {c | (∀ p i, c p i ∈ G) ∧ systemWeight c ≤ -δ / 2} with h𝒞'
  have h𝒞 : 𝒞'.Finite := by
    refine (Set.Finite.pi (t := fun _ ↦ Set.univ.pi fun _ : ι ↦ (G : Set ℝ))
      fun _ ↦ Set.Finite.pi fun _ ↦ G.finite_toSet).subset fun c hc ↦ ?_
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe]
    exact hc.1
  refine ⟨h𝒞.toFinset, fun c hc ↦ (h𝒞.mem_toFinset.1 hc).2, fun C hC ↦ ?_⟩
  refine ⟨max 2 (A + ∑ p, (C p)⁻¹ ^ m), fun x hxS happ hQ ↦ ?_⟩
  set Q := mulHeightAff x with hQdef
  have hCi : ∀ p, 0 ≤ (C p)⁻¹ := fun p ↦ inv_nonneg.2 (hC p).le
  have hsum0 : 0 ≤ ∑ p, (C p)⁻¹ ^ m := Finset.sum_nonneg fun p _ ↦ pow_nonneg (hCi p) _
  have hQ1 : 1 < Q := by linarith [le_max_left 2 (A + ∑ p, (C p)⁻¹ ^ m)]
  have hQ0 : 0 < Q := by linarith
  have hQA : A ≤ Q := by linarith [le_max_right 2 (A + ∑ p, (C p)⁻¹ ^ m)]
  have hQC : ∀ p, (C p)⁻¹ ≤ Q ^ ((m : ℝ)⁻¹) := fun p ↦ by
    have h : (C p)⁻¹ ^ m ≤ Q := by
      refine le_trans ?_ (le_trans (le_max_right _ _) hQ)
      refine le_add_of_nonneg_of_le (by linarith) ?_
      exact Finset.single_le_sum (fun p _ ↦ pow_nonneg (hCi p) _) (Finset.mem_univ p)
    have hm' : m ≠ 0 := by rintro rfl; norm_num at hm1
    calc (C p)⁻¹ = ((C p)⁻¹ ^ m) ^ ((m : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (hCi p) hm').symm
      _ ≤ Q ^ ((m : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg (hCi p) _) h (by positivity)
  have hq : 0 < Real.log Q := Real.log_pos hQ1
  set V : InfinitePlace K ⊕ S → ι → ℝ := fun p i ↦ systemValue S w L p i x with hV
  have hV0 : ∀ p i, 0 ≤ V p i := fun p i ↦ systemValue_nonneg ..
  set t : InfinitePlace K ⊕ S → ι → ℝ := fun p i ↦
    if V p i = 0 then -M else max (Real.log (V p i) / Real.log Q) (-M) with ht
  set c : InfinitePlace K ⊕ S → ι → ℝ := fun p i ↦ ((⌈m * t p i⌉ : ℝ) + 1) / m with hc
  have hlog2 : ∀ p i, V p i ≠ 0 → Real.log (V p i) / Real.log Q ≤ 2 := fun p i h ↦ by
    rw [div_le_iff₀ hq, ← Real.log_rpow hQ0, Real.rpow_two]
    refine Real.log_le_log ((hV0 p i).lt_of_ne' h) ?_
    calc V p i ≤ A * Q := hA p i x
      _ ≤ Q ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hQA hQ0.le
  have ht_ge : ∀ p i, -M ≤ t p i := fun p i ↦ by
    simp only [ht]; split_ifs
    · exact le_rfl
    · exact le_max_right _ _
  have ht_le : ∀ p i, t p i ≤ 2 := fun p i ↦ by
    simp only [ht]; split_ifs with h
    · linarith
    · exact max_le (hlog2 p i h) (by linarith)
  have hc_ge : ∀ p i, t p i + 1 / m ≤ c p i := fun p i ↦ by
    simp only [hc]
    rw [le_div_iff₀ hm0, add_mul, one_div_mul_cancel hm0.ne', mul_comm]
    linarith [Int.le_ceil (m * t p i)]
  have hc_le : ∀ p i, c p i ≤ t p i + 2 / m := fun p i ↦ by
    simp only [hc]
    rw [div_le_iff₀ hm0, add_mul, div_mul_cancel₀ _ hm0.ne', mul_comm (t p i)]
    linarith [Int.ceil_lt_add_one (m * t p i)]
  refine ⟨c, h𝒞.mem_toFinset.2 ⟨fun p i ↦ ?_, ?_⟩, hxS, fun p i ↦ ?_⟩
  · -- the exponents lie on the grid
    refine Finset.mem_image.2 ⟨⌈m * t p i⌉ + 1, Finset.mem_Icc.2 ⟨?_, ?_⟩, by push_cast; rfl⟩
    · have h1 := Int.le_ceil (M * m)
      have h2 := Int.le_ceil (m * t p i)
      have h3 : -(M * m) ≤ m * t p i := by nlinarith [ht_ge p i]
      have : ((-⌈M * m⌉ : ℤ) : ℝ) < ((⌈m * t p i⌉ + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this.le
    · have h1 : ⌈(m : ℝ) * t p i⌉ ≤ 2 * (m : ℤ) :=
        Int.ceil_le.2 (by push_cast; nlinarith [ht_le p i])
      have h2 : (1 : ℤ) ≤ m := by exact_mod_cast hm1
      linarith
  · -- the weight
    have hsum_t : ∑ q : (InfinitePlace K ⊕ S) × ι, t q.1 q.2 ≤ -δ := by
      by_cases hex : ∃ q : (InfinitePlace K ⊕ S) × ι, t q.1 q.2 = -M
      · obtain ⟨q₀, hq₀⟩ := hex
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q₀), hq₀]
        have h1 : ∑ q ∈ Finset.univ.erase q₀, t q.1 q.2 ≤ (Finset.univ.erase q₀).card • 2 :=
          Finset.sum_le_card_nsmul _ _ _ fun q _ ↦ ht_le q.1 q.2
        have h2 : ((Finset.univ.erase q₀).card : ℝ) ≤ P := by
          exact_mod_cast (Finset.card_erase_le).trans (Finset.card_univ).le
        rw [nsmul_eq_mul] at h1
        linarith
      · push Not at hex
        have hVne : ∀ q : (InfinitePlace K ⊕ S) × ι, V q.1 q.2 ≠ 0 := fun q h ↦
          hex q (by simp only [ht, h, ↓reduceIte])
        have hteq : ∀ q : (InfinitePlace K ⊕ S) × ι,
            t q.1 q.2 = Real.log (V q.1 q.2) / Real.log Q := fun q ↦ by
          have h := hex q
          simp only [ht, hVne q, ↓reduceIte] at h ⊢
          rcases le_total (Real.log (V q.1 q.2) / Real.log Q) (-M) with h' | h'
          · exact absurd (max_eq_right h') h
          · exact max_eq_left h'
        have hprod : affineProd S w L x = ∏ q : (InfinitePlace K ⊕ S) × ι, V q.1 q.2 := by
          rw [affineProd_eq_prod_systemValue, ← Fintype.prod_prod_type']
        have hpos : 0 < affineProd S w L x := by
          rw [hprod]; exact Finset.prod_pos fun q _ ↦ (hV0 q.1 q.2).lt_of_ne' (hVne q)
        have hlog : Real.log (affineProd S w L x) ≤ -δ * Real.log Q := by
          rw [← Real.log_rpow hQ0]; exact Real.log_le_log hpos happ
        rw [Finset.sum_congr rfl fun q _ ↦ hteq q, ← Finset.sum_div, div_le_iff₀ hq,
          ← Real.log_prod fun q _ ↦ hVne q, ← hprod]
        exact hlog
    have hsum_c : systemWeight c ≤ ∑ q : (InfinitePlace K ⊕ S) × ι, t q.1 q.2 + P * (2 / m) := by
      rw [systemWeight, ← Fintype.sum_prod_type', hP, ← Finset.card_univ, ← nsmul_eq_mul,
        ← Finset.sum_const, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun q _ ↦ hc_le q.1 q.2
    have : (P : ℝ) * (2 / m) = 2 * P / m := by ring
    linarith
  · -- the inequalities of the system
    change V p i ≤ C p * Q ^ c p i
    rcases eq_or_ne (V p i) 0 with h | h
    · rw [h]; exact mul_nonneg (hC p).le (Real.rpow_nonneg hQ0.le _)
    have hVpos : 0 < V p i := (hV0 p i).lt_of_ne' h
    have hte : Real.log (V p i) / Real.log Q ≤ t p i := by
      simp only [ht, h, ↓reduceIte]; exact le_max_left _ _
    have h1 : 1 ≤ C p * Q ^ ((m : ℝ)⁻¹) := by
      rw [← mul_inv_cancel₀ (hC p).ne']
      exact mul_le_mul_of_nonneg_left (hQC p) (hC p).le
    calc V p i ≤ (C p * Q ^ ((m : ℝ)⁻¹)) * V p i := le_mul_of_one_le_left hVpos.le h1
      _ = C p * Q ^ (Real.log (V p i) / Real.log Q + 1 / m) := by
          rw [Real.rpow_add hQ0, rpow_div_log_eq hQ1 hVpos, one_div]; ring
      _ ≤ C p * Q ^ c p i := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hQ1.le (by linarith [hc_ge p i])) (hC p).le

/-!
### Acceptance criteria

Over `ℚ` with `S = ∅`: Evertse's normalization is satisfiable, by the coordinate forms of `ℚ²`
with exponents `(1, -2)`; that system has infinitely many solutions, all on one line, so Theorem A
is not about finiteness; for `n = 1` Theorem A fails, so `[Nontrivial ι]` is load-bearing; and
with `S = {2}` a system of weight `0` has the solutions `(2 ^ k, 1)`, no two on a proper subspace,
so the strict inequality is load-bearing.
-/

section Tests

/-- The coordinate forms of `ℚⁿ`, the same at every place. -/
private noncomputable def coordForms (n : ℕ) : AbsoluteValue ℚ ℝ → Fin n → Dual ℚ (Fin n → ℚ) :=
  fun _ i ↦ LinearMap.proj i

/-- The exponents `(1, -2)` at every place. -/
private def coordExps : InfinitePlace ℚ ⊕ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) → Fin 2 → ℝ :=
  fun _ ↦ ![1, -2]

private theorem mult_rat (v : InfinitePlace ℚ) : v.mult = 1 := by
  rw [Subsingleton.elim v Rat.infinitePlace]; exact Rat.isReal_infinitePlace.mult_eq_one

private theorem notMem_empty' (v : ↥(∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))) : False :=
  Finset.notMem_empty _ v.2

/-- **Acceptance test.** Evertse's normalization (2.4) is satisfiable: the coordinate forms of
`ℚ²` with constants `1` and exponents `(1, -2)` satisfy it with `H = 1`, `D = 1`, `R = 2` and
`δ = 1`. -/
private theorem coord_isNormalized :
    IsNormalizedSystem (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) (fun v ↦ v) (coordForms 2)
      (fun _ ↦ 1) coordExps 1 1 2 1 where
  height_le p i j := by
    have h : Pi.single (M := fun _ ↦ ℚ) j 1 i = 0 ∨ Pi.single (M := fun _ ↦ ℚ) j 1 i = 1 := by
      rw [Pi.single_apply]; split_ifs <;> simp
    simp only [coordForms, LinearMap.proj_apply, Pi.basisFun_apply]
    rcases h with h | h <;> rw [h]
    · rw [absMulHeight₁_zero]
    · rw [absMulHeight₁_one]
  degree_le p i j := by rw [minpoly.eq_X_sub_C']; simp
  ncard_le := by
    classical
    have hsub : (Set.range fun q : (InfinitePlace ℚ ⊕ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))) ×
        Fin 2 ↦ coordForms 2 (systemPlace ∅ q.1) q.2) ⊆
        ((Finset.univ.image fun i : Fin 2 ↦ (LinearMap.proj i : Dual ℚ (Fin 2 → ℚ))) :
          Set (Dual ℚ (Fin 2 → ℚ))) := by
      rintro _ ⟨q, rfl⟩
      simp [coordForms]
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (by simp)
  const_pos _ := one_pos
  const_le := by
    have hdet : systemDet (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) (fun v ↦ v) (coordForms 2) = 1 :=
      Finset.prod_eq_one fun p _ ↦ by
        change systemPlace ∅ p (LinearMap.det (LinearMap.pi fun i : Fin 2 ↦
          (LinearMap.proj i : (Fin 2 → ℚ) →ₗ[ℚ] ℚ))) ^ _ = 1
        rw [LinearMap.pi_proj, LinearMap.det_id, map_one, one_pow]
    rw [hdet, Real.one_rpow]
    exact (Finset.prod_const_one).le
  delta_pos := one_pos
  delta_le_one := le_rfl
  weight_le := by
    have hcard : (1 : ℝ) ≤ Fintype.card
        (InfinitePlace ℚ ⊕ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))) := by
      exact_mod_cast Fintype.card_pos
    simp only [systemWeight, coordExps, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  exponent_le p i := by
    rcases p with v | v
    · simp only [systemExponent, mult_rat, Module.finrank_self]
      fin_cases i <;> norm_num [coordExps]
    · exact (notMem_empty' v).elim
  exists_exponent_eq p := by
    rcases p with v | v
    · exact ⟨0, by simp [systemExponent, coordExps]⟩
    · exact (notMem_empty' v).elim

/-- **Acceptance test.** The normalized system above has the infinitely many solutions `(k, 0)`,
`k ∈ ℤ` — every one on the line `x₂ = 0`, as Theorem A says. -/
example (k : ℤ) : ![(k : ℚ), 0] ∈ systemSet (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))
    (fun v ↦ v) (coordForms 2) (fun _ ↦ 1) coordExps := by
  refine ⟨fun j ↦ ?_, fun p i ↦ ?_⟩
  · fin_cases j
    · exact intCast_mem _ k
    · exact zero_mem _
  rcases p with v | v
  · fin_cases i
    · have h := systemPlace_pow_le_mulHeightAff (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))
        (.inl v) ![(k : ℚ), 0] 0
      simpa [systemValue, systemAbs, systemMult, systemPlace, coordForms, coordExps] using h
    · simp only [systemValue, systemAbs, coordForms, LinearMap.proj_apply]
      simp [systemMult, Real.rpow_nonneg (mulHeightAff_pos _).le]
  · exact (notMem_empty' v).elim

/-- **Rejection test.** For `n = 1` Theorem A is false: the system `|x| ≤ H(x) ^ (-1)` over `ℚ`
has weight `-1` and the nonzero solution `1`, which lies in no proper subspace of `ℚ¹`. So
`[Nontrivial ι]` in `NumberField.exists_finset_submodule_of_systemWeight_neg` is load-bearing. -/
example : systemWeight (fun _ _ ↦ -1 :
      InfinitePlace ℚ ⊕ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) → Fin 1 → ℝ) < 0 ∧
    ¬ ∃ T : Finset (Submodule ℚ (Fin 1 → ℚ)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x ∈ systemSet (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) (fun v ↦ v) (coordForms 1)
        (fun _ ↦ 1) (fun _ _ ↦ -1), x ≠ 0 → ∃ W ∈ T, x ∈ W := by
  refine ⟨?_, ?_⟩
  · have hcard : (1 : ℝ) ≤ Fintype.card
        (InfinitePlace ℚ ⊕ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))) := by
      exact_mod_cast Fintype.card_pos
    simp only [systemWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
      nsmul_eq_mul]
    linarith
  rintro ⟨T, hT, hcov⟩
  have h1 : (1 : Fin 1 → ℚ) = ![1] := by ext i; fin_cases i; rfl
  have hmem : (1 : Fin 1 → ℚ) ∈ systemSet (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) (fun v ↦ v)
      (coordForms 1) (fun _ ↦ 1) (fun _ _ ↦ -1) := by
    refine ⟨fun j ↦ one_mem _, fun p i ↦ ?_⟩
    rw [h1, mulHeightAff_fin_one, mulHeight₁_one, Real.one_rpow, mul_one]
    simp [systemValue, systemAbs, coordForms]
  obtain ⟨W, hW, h1W⟩ := hcov 1 hmem one_ne_zero
  refine hT W hW (eq_top_iff.2 fun y _ ↦ ?_)
  have : y = y 0 • (1 : Fin 1 → ℚ) := by ext i; fin_cases i; simp
  rw [this]
  exact W.smul_mem _ h1W

/-- The prime `2`. -/
private def twoPrime : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- The prime `2` of `𝓞 ℚ`. -/
private noncomputable def primeTwo : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.finitePlace twoPrime).maximalIdeal

private theorem mk_primeTwo_two : FinitePlace.mk primeTwo 2 = 1 / 2 := by
  rw [primeTwo, FinitePlace.mk_maximalIdeal, Rat.finitePlace_apply]
  have : padicNorm 2 (2 : ℚ) = 2⁻¹ := by exact_mod_cast padicNorm.padicNorm_p one_lt_two
  change ((padicNorm 2 (2 : ℚ) : ℚ) : ℝ) = 1 / 2
  rw [this]
  norm_num

/-- The exponents `(1, 0)` at the infinite place and `(-1, 0)` at `2`: weight `0`. -/
private def twoExps : InfinitePlace ℚ ⊕ ({primeTwo} : Finset (HeightOneSpectrum (𝓞 ℚ))) →
    Fin 2 → ℝ
  | .inl _ => ![1, 0]
  | .inr _ => ![-1, 0]

/-- The affine height of `(2 ^ k, 1)` is at most `2 ^ k`. -/
private theorem mulHeightAff_two_pow_le (k : ℕ) :
    mulHeightAff ![(2 : ℚ) ^ k, 1] ≤ 2 ^ k := by
  set y : Option (Fin 2) → ℤ := fun o ↦ o.elim 1 ![2 ^ k, 1] with hy
  have hgcd : Finset.univ.gcd y = 1 := by
    have h : Finset.univ.gcd y ∣ 1 := Finset.gcd_dvd (Finset.mem_univ none)
    rcases Int.isUnit_iff.1 (isUnit_of_dvd_one h) with h1 | h1
    · exact h1
    · have h2 := Finset.normalize_gcd (s := Finset.univ) (f := y)
      rw [h1, Int.normalize_of_nonpos (by norm_num)] at h2
      norm_num at h2
  have hcomp : (fun o : Option (Fin 2) ↦ o.elim 1 ![(2 : ℚ) ^ k, 1]) = ((↑) : ℤ → ℚ) ∘ y := by
    ext o; rcases o with _ | i
    · simp [hy]
    · fin_cases i <;> simp [hy]
  rw [mulHeightAff, hcomp, Rat.mulHeight_eq_max_abs_of_gcd_eq_one hgcd]
  have : (⨆ o, |y o|) ≤ 2 ^ k := ciSup_le fun o ↦ by
    rcases o with _ | i
    · simp [hy, one_le_pow₀ (one_le_two : (1 : ℤ) ≤ 2)]
    · fin_cases i
      · simp [hy]
      · simp [hy, one_le_pow₀ (one_le_two : (1 : ℤ) ≤ 2)]
  exact_mod_cast this

/-- **Rejection test.** A strict weight is needed in Theorem A: over `ℚ` with `S = {2}`, the
coordinate forms with exponents `(1, 0)` at `∞` and `(-1, 0)` at `2` have weight `0`, and the
points `(2 ^ k, 1)` all solve the system, but no proper subspace of `ℚ²` contains two of them. -/
example : systemWeight twoExps = 0 ∧
    ¬ ∃ T : Finset (Submodule ℚ (Fin 2 → ℚ)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x ∈ systemSet {primeTwo} (fun v ↦ v) (coordForms 2) (fun _ ↦ 1) twoExps, x ≠ 0 →
        ∃ W ∈ T, x ∈ W := by
  refine ⟨?_, ?_⟩
  · simp only [systemWeight, Fintype.sum_sum_type, twoExps, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_unique, one_smul]
    norm_num
  rintro ⟨T, hT, hcov⟩
  set x : ℕ → Fin 2 → ℚ := fun k ↦ ![(2 : ℚ) ^ k, 1] with hx
  have hmem : ∀ k, x k ∈ systemSet {primeTwo} (fun v ↦ v) (coordForms 2) (fun _ ↦ 1) twoExps := by
    intro k
    refine ⟨fun j ↦ ?_, fun p i ↦ ?_⟩
    · fin_cases j
      · have h2 : ((2 : ℤ) : ℚ) ∈ ((({primeTwo} : Finset (HeightOneSpectrum (𝓞 ℚ))) :
            Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) := intCast_mem _ 2
        rw [Int.cast_ofNat] at h2
        exact pow_mem h2 k
      · exact one_mem _
    have hH1 := one_le_mulHeightAff (x k)
    rcases p with v | v
    · fin_cases i
      · have h := systemPlace_pow_le_mulHeightAff {primeTwo} (.inl v) (x k) 0
        simpa [systemValue, systemAbs, systemMult, systemPlace, coordForms, twoExps] using h
      · simp [systemValue, systemAbs, systemMult, systemPlace, coordForms, twoExps, hx]
    · obtain ⟨P, hP⟩ := v
      obtain rfl : P = primeTwo := Finset.mem_singleton.1 hP
      fin_cases i
      · simp only [systemValue, systemAbs, systemMult, systemPlace, coordForms, twoExps, hx,
          LinearMap.proj_apply, pow_one, one_mul]
        change FinitePlace.mk primeTwo (algebraMap ℚ ℚ (2 ^ k)) ≤ mulHeightAff (x k) ^ (-1 : ℝ)
        rw [Algebra.algebraMap_self, RingHom.id_apply, map_pow, mk_primeTwo_two,
          Real.rpow_neg_one, one_div, inv_pow]
        exact inv_anti₀ (by positivity) (mulHeightAff_two_pow_le k)
      · simp [systemValue, systemAbs, systemMult, systemPlace, coordForms, twoExps, hx]
  have hx0 : ∀ k, x k ≠ 0 := fun k h ↦ by simpa [hx] using congrFun h 1
  choose W hW hxW using fun k ↦ hcov (x k) (hmem k) (hx0 k)
  obtain ⟨k, j, hkj, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ ↦ (⟨W k, hW k⟩ : T))
  have hWj : W j = W k := congrArg Subtype.val heq.symm
  have hxj : x j ∈ W k := hWj ▸ hxW j
  have hne : (2 : ℚ) ^ k - 2 ^ j ≠ 0 := sub_ne_zero.2 fun h ↦
    hkj (Nat.pow_right_injective le_rfl (by exact_mod_cast h))
  have he0 : (![1, 0] : Fin 2 → ℚ) ∈ W k := by
    have : ![1, 0] = ((2 : ℚ) ^ k - 2 ^ j)⁻¹ • (x k - x j) := by
      ext i; fin_cases i <;> simp [hx, inv_mul_cancel₀ hne]
    rw [this]; exact (W k).smul_mem _ ((W k).sub_mem (hxW k) hxj)
  have he1 : (![0, 1] : Fin 2 → ℚ) ∈ W k := by
    have : ![0, 1] = x k - (2 : ℚ) ^ k • ![1, 0] := by ext i; fin_cases i <;> simp [hx]
    rw [this]; exact (W k).sub_mem (hxW k) ((W k).smul_mem _ he0)
  refine hT (W k) (hW k) (eq_top_iff.2 fun y _ ↦ ?_)
  have : y = y 0 • ![1, 0] + y 1 • ![0, 1] := by ext i; fin_cases i <;> simp
  rw [this]
  exact (W k).add_mem ((W k).smul_mem _ he0) ((W k).smul_mem _ he1)

end Tests

end NumberField

end
end IntervalSource127

-- Upstream file DiophantineApproximation/SIntegerExtension.lean
section IntervalSource128
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.


/-!
# `S`-integers and `S`-units in an extension

For an extension `L / K` of number fields and a set `S` of primes of `𝓞 K`, take for `L` the
primes of `𝓞 L` lying over a prime of `S`, `HeightOneSpectrum.under (𝓞 K) ⁻¹' S`. An element of
`K` is an `S`-integer exactly when its image in `L` is an integer for that set, and likewise for
units; and the set is finite when `S` is. This is the passage to an extension that Layer 8.3 left
to Layer 8.4: a binary form over `K` is a product of linear forms only over a finite extension,
and its equation is solved there.

## Main results

* `NumberField.finite_preimage_under`: over a finite set of primes lie finitely many.
* `NumberField.algebraMap_mem_integer_iff`, `NumberField.map_mem_unit_iff`: `x` is an `S`-integer
  (an `S`-unit) exactly when its image is one for the primes above `S`.

## Implementation notes

⚠ **Both directions are used**, and the converse is the one that needs a prime above every prime:
Layer 8.4 descends an `L`-unit that happens to lie in `K` back to an `S`-unit of `K`. Each
direction is `FinitePlace.mk_algebraMap` — the place of `𝔓` restricted to `K` is the `e f`-th
power of the place below — and an absolute value whose positive power is at most `1` (is `1`) is
itself at most `1` (is `1`). No ramification index is computed, only its positivity.

This is part of Layer 8.4 of the `DiophantineApproximation` roadmap.
-/



open IsDedekindDomain NumberField

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]

/-- **Over a finite set of primes of `𝓞 K` lie finitely many primes of `𝓞 L`.** -/
theorem finite_preimage_under {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    (HeightOneSpectrum.under (𝓞 K) ⁻¹' S : Set (HeightOneSpectrum (𝓞 L))).Finite := by
  refine (hS.biUnion fun v _ ↦ (IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L)).preimage
    (HeightOneSpectrum.asIdeal_injective.injOn)).subset fun P hP ↦ ?_
  exact Set.mem_biUnion hP ⟨P.isPrime, ⟨rfl⟩⟩

omit [NumberField K] [NumberField L] in
/-- Above every prime of `𝓞 K` lies a prime of `𝓞 L`. -/
theorem exists_under_eq (v : HeightOneSpectrum (𝓞 K)) :
    ∃ P : HeightOneSpectrum (𝓞 L), P.under (𝓞 K) = v := by
  obtain ⟨⟨Q, hQprime, hQover⟩⟩ :=
    (inferInstance : Nonempty (Ideal.primesOver v.asIdeal (𝓞 L)))
  have hQbot : Q ≠ ⊥ := fun h => v.ne_bot (by
    rw [hQover.over, h, Ideal.under_def, ← RingHom.ker_eq_comap_bot,
      (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))])
  exact ⟨⟨Q, hQprime, hQbot⟩, HeightOneSpectrum.ext hQover.over.symm⟩

variable {L}

/-- Restricted to `K`, the place of a prime of `𝓞 L` is a positive power of the place below
it. -/
theorem exists_mk_algebraMap_eq_pow (P : HeightOneSpectrum (𝓞 L)) :
    ∃ n ≠ 0, ∀ x : K,
      FinitePlace.mk P (algebraMap K L x) = FinitePlace.mk (P.under (𝓞 K)) x ^ n := by
  have : P.asIdeal.LiesOver (P.under (𝓞 K)).asIdeal := ⟨rfl⟩
  exact ⟨_, (Nat.mul_pos (P.asIdeal.ramificationIdx_pos (𝓞 K))
    (P.asIdeal.inertiaDeg_pos (𝓞 K))).ne', FinitePlace.mk_algebraMap _ P⟩

/-- **An element of `K` is an `S`-integer exactly when its image in `L` is an integer for the
primes above `S`.** -/
theorem algebraMap_mem_integer_iff {S : Set (HeightOneSpectrum (𝓞 K))} {x : K} :
    algebraMap K L x ∈ ((HeightOneSpectrum.under (𝓞 K) :
      HeightOneSpectrum (𝓞 L) → _) ⁻¹' S).integer L ↔ x ∈ S.integer K := by
  simp only [Set.mem_integer_iff_finitePlace]
  constructor
  · intro h v hv
    obtain ⟨P, rfl⟩ := exists_under_eq L v
    obtain ⟨n, hn, hP⟩ := exists_mk_algebraMap_eq_pow (K := K) P
    have := h P hv
    rwa [hP, pow_le_one_iff_of_nonneg (apply_nonneg _ _) hn] at this
  · intro h P hP
    obtain ⟨n, -, hP'⟩ := exists_mk_algebraMap_eq_pow (K := K) P
    rw [hP']
    exact pow_le_one₀ (apply_nonneg _ _) (h _ hP)

/-- **An element of `Kˣ` is an `S`-unit exactly when its image in `Lˣ` is a unit for the primes
above `S`.** -/
theorem map_mem_unit_iff {S : Set (HeightOneSpectrum (𝓞 K))} {u : Kˣ} :
    Units.map (algebraMap K L : K →* L) u ∈ ((HeightOneSpectrum.under (𝓞 K) :
      HeightOneSpectrum (𝓞 L) → _) ⁻¹' S).unit L ↔ u ∈ S.unit K := by
  simp only [Set.mem_unit_iff_finitePlace, Units.coe_map, MonoidHom.coe_ofClass]
  constructor
  · intro h v hv
    obtain ⟨P, rfl⟩ := exists_under_eq L v
    obtain ⟨n, hn, hP⟩ := exists_mk_algebraMap_eq_pow (K := K) P
    have := h P hv
    rwa [hP, pow_eq_one_iff_of_nonneg (apply_nonneg _ _) hn] at this
  · intro h P hP
    obtain ⟨n, -, hP'⟩ := exists_mk_algebraMap_eq_pow (K := K) P
    rw [hP', h _ hP, one_pow]

end NumberField

end
end IntervalSource128

-- Upstream file DiophantineApproximation/SystemDomain.lean
section IntervalSource129
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






-- Used only inside proofs.



/-!
# From systems to approximation domains

**Milestone Q0.2c** of the `QuantitativeSubspace` roadmap. A solution `x` of a system of Layer 9.1,

```text
|L v i (x)|_v ≤ C v · H(x) ^ (c v i)   at every place v of S∞ ∪ S,   x S-integral,
```

with forms over a Galois extension `E / K`, is a point of an **approximation domain over `E`**
(Layer 4.1) at the level `Q = H(x)`:
- the forms are 6.3's conjugated system `NumberField.conjSystem`;
- the finite places are those of `E` above `S` (`NumberField.systemPlacesOver`);
- the exponents are `NumberField.conjExponent`, which is `c v i / mult v` above an infinite
  place `v` and `e f · c v i` above a prime of `S`;
- the constants are absorbed into the exponents, as `C v ≤ H(x) ^ (γ v)`.

The weight of the domain is `[E : K]` times the weight of the system
(`NumberField.approxWeight_conjExponent`), and so is the weight of the absolute values of the
exponents (`NumberField.approxAbsWeight_conjExponent`), which is what Layer 5.6's chain length
and ratio are computed from.

This replaces Layers 5.1 and 6.2 on the quantitative path. Layer 5.1 normalized a point of the
product inequality by an `S`-unit and enlarged `S` to a set `S′` with no bound on its size; a
point of a system is already `S`-integral, and measured against the affine height it needs no
normalization. Nothing here uses Northcott.

## Main definitions

* `NumberField.systemPlacesOver`: the finite places of `E` above the primes of `S`.
* `NumberField.conjExponent`: the exponents of the domain over `E`.

## Main results

* `NumberField.mem_approxDomain_conjSystem`: a point meeting the system's bounds with exponents
  `e` lies in the domain over `E` with exponents `conjExponent S e`.
* `NumberField.mem_approxDomain_conjSystem_of_mem_systemSet`: **the bridge**, for the solutions of
  a system, with the constants absorbed.
* `NumberField.approxWeight_conjExponent` and `NumberField.approxAbsWeight_conjExponent`: the two
  weights over `E` are `[E : K]` times those of the system;
  `NumberField.approxWeight_conjExponent_add` with the constants absorbed.
* `NumberField.linearIndependent_conjSystem_infinitePlace` and
  `NumberField.linearIndependent_conjSystem_systemPlacesOver`: the forms over `E` are independent
  at every place the domain reads.
* `NumberField.systemSet_compRingHom`: a system over an intermediate field `F` is the same system
  over `E`, so the Galois closure costs nothing.

## Implementation notes

⚠ **The exponents are a function of the absolute value, defined by cases, as `conjSystem` is.**
An approximation domain over `E` reads its exponents at `V.1` for places `V` of `E`, so
`conjExponent` chooses, for an absolute value of `E`, a place of `K` below it, and the evaluation
lemmas prove that the choice is the one wanted: two places of `K` below one place of `E` agree.
At an infinite place that is `AbsoluteValue.LiesOver.under_eq`; at a finite place it is that a
prime of `𝓞 E` contracts to one prime of `𝓞 K`.

⚠ **The two normalizations of the local factors cost one exponent each.** A system measures an
infinite place `v` by `|·|_v ^ mult v` and a finite one by `|·|_v`; an approximation domain over
`E` measures an infinite place `V` by `|·|_V`, which equals `|·|_v` on the conjugated forms at a
point of `Kⁱ`, and a finite place by `|·|_V = |·|_v ^ (e f)`. So the exponent is divided by
`mult v` at an infinite place and multiplied by `e f` at a finite one, and the weights come out as
`∑_{V | v} mult V = [E : K] mult v` and `∑_{V | v} e f = [E : K]`.

⚠ **The constants go into the exponents, not into the level.** A domain has no constants. With
`C v ≤ H(x) ^ (γ v)` the bound `C v H(x) ^ (c v i)` becomes `H(x) ^ (c v i + γ v)`, which raises the
weight by `#ι ∑ γ v`; the caller picks `γ` small against the weight of the system, and the
height above which `C v ≤ H(x) ^ (γ v)` holds is explicit in `C v`.

## References

J.-H. Evertse, *On the Quantitative Subspace Theorem*, Zap. Nauchn. Sem. POMI **377** (2010),
217–240 (arXiv:1008.2268), §2. E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*,
Cambridge University Press (2006), Remark 7.2.3.

[Ste26] R. Stephan, *Line counts and a census for the exceptions to `‖(3/2)^n‖ ≥ (3/4)^n`, with an
application to Waring's problem*, preprint (2026), doi:10.13140/RG.2.2.15019.20008,
§7.3, item (c): the deviation weight of the conjugate exponents.

This is milestone Q0.2c of the `QuantitativeSubspace` roadmap.
-/



open Finset Module NumberField IsDedekindDomain Height

namespace NumberField

variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
variable {ι : Type*} [Fintype ι]

/-! ### The places and the exponents over `E` -/

variable (E) in
open scoped Classical in
/-- **The finite places of `E` above the primes of `S`.** -/
noncomputable def systemPlacesOver (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Finset (FinitePlace E) :=
  S.attach.biUnion fun p ↦ FinitePlace.placesOverFinset E (FinitePlace.mk p.1)

open scoped Classical in
/-- **The exponents of the domain over `E`**: at an infinite place above `v`, the exponent of the
system at `v` divided by `mult v`; at a finite place above a prime `p` of `S`, the exponent at `p`
times the local degree; `0` elsewhere. -/
noncomputable def conjExponent (S : Finset (HeightOneSpectrum (𝓞 K)))
    (e : InfinitePlace K ⊕ S → ι → ℝ) (U : AbsoluteValue E ℝ) : ι → ℝ :=
  if h : ∃ p : InfinitePlace K × InfinitePlace E, p.2.1 = U ∧ p.2.LiesOver p.1 then
    fun i ↦ e (.inl h.choose.1) i / h.choose.1.mult
  else if h' : ∃ p : S × FinitePlace E, p.2.1 = U ∧ p.2.LiesOver (FinitePlace.mk p.1.1) then
    fun i ↦ (h'.choose.2.localDegree K : ℝ) * e (.inr h'.choose.1) i
  else 0

omit [NumberField K] [NumberField E] in
/-- Every infinite place of `E` lies over its restriction to `K`. -/
theorem InfinitePlace.liesOver_comap (V : InfinitePlace E) :
    V.LiesOver (V.comap (algebraMap K E)) :=
  ⟨AbsoluteValue.ext fun _ ↦ rfl⟩

omit [Fintype ι] in
/-- **The exponent at an infinite place above `v`.** -/
theorem conjExponent_inf (S : Finset (HeightOneSpectrum (𝓞 K)))
    (e : InfinitePlace K ⊕ S → ι → ℝ) {v : InfinitePlace K} {V : InfinitePlace E}
    (hV : V.LiesOver v) : conjExponent S e V.1 = fun i ↦ e (.inl v) i / v.mult := by
  classical
  have hex : ∃ p : InfinitePlace K × InfinitePlace E, p.2.1 = V.1 ∧ p.2.LiesOver p.1 :=
    ⟨(v, V), rfl, hV⟩
  rw [conjExponent, dite_eq_left hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  have hveq : hex.choose.1 = v := by
    refine Subtype.ext ?_
    have e1 : hex.choose.2.1.under K = hex.choose.1.1 := AbsoluteValue.LiesOver.under_eq _ _
    have e2 : V.1.under K = v.1 := AbsoluteValue.LiesOver.under_eq _ _
    rw [← e1, ← e2, h1]
  rw [hveq]

/-- A finite place of `E` lies over at most one prime of `𝓞 K`. -/
theorem eq_of_liesOver_mk {V V' : FinitePlace E} {p q : HeightOneSpectrum (𝓞 K)}
    (hp : V.LiesOver (FinitePlace.mk p)) (hq : V'.LiesOver (FinitePlace.mk q)) (hVV : V = V') :
    p = q := by
  subst hVV
  have h1 : (FinitePlace.mk p).maximalIdeal.asIdeal = V.maximalIdeal.asIdeal.under (𝓞 K) := hp.over
  have h2 : (FinitePlace.mk q).maximalIdeal.asIdeal = V.maximalIdeal.asIdeal.under (𝓞 K) := hq.over
  rw [FinitePlace.maximalIdeal_mk] at h1 h2
  exact HeightOneSpectrum.asIdeal_injective (h1.trans h2.symm)

open scoped Classical in
/-- Membership in the places above `S`. -/
theorem mem_systemPlacesOver {S : Finset (HeightOneSpectrum (𝓞 K))} {V : FinitePlace E} :
    V ∈ systemPlacesOver E S ↔ ∃ p ∈ S, V.LiesOver (FinitePlace.mk p) := by
  unfold systemPlacesOver
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨p, hp⟩, -, hV⟩
    exact ⟨p, hp, FinitePlace.mem_placesOverFinset.mp hV⟩
  · rintro ⟨p, hp, hV⟩
    exact ⟨⟨p, hp⟩, Finset.mem_attach _ _, FinitePlace.mem_placesOverFinset.mpr hV⟩

omit [Fintype ι] in
/-- **The exponent at a finite place above a prime `p` of `S`.** -/
theorem conjExponent_fin (S : Finset (HeightOneSpectrum (𝓞 K)))
    (e : InfinitePlace K ⊕ S → ι → ℝ) {p : HeightOneSpectrum (𝓞 K)} (hp : p ∈ S)
    {V : FinitePlace E} (hV : V.LiesOver (FinitePlace.mk p)) :
    conjExponent S e V.1 = fun i ↦ (V.localDegree K : ℝ) * e (.inr ⟨p, hp⟩) i := by
  classical
  have hninf : ¬ ∃ q : InfinitePlace K × InfinitePlace E, q.2.1 = V.1 ∧ q.2.LiesOver q.1 :=
    fun ⟨q, hq, _⟩ ↦ InfinitePlace.val_ne_finitePlace_val q.2 V hq
  have hex : ∃ q : S × FinitePlace E, q.2.1 = V.1 ∧ q.2.LiesOver (FinitePlace.mk q.1.1) :=
    ⟨(⟨p, hp⟩, V), rfl, hV⟩
  rw [conjExponent, dite_eq_right hninf, dite_eq_left hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  have hVeq : hex.choose.2 = V := Subtype.ext h1
  have hpeq : hex.choose.1 = ⟨p, hp⟩ := Subtype.ext (eq_of_liesOver_mk h2 hV hVeq)
  rw [hVeq, hpeq]

omit [Fintype ι] in
/-- The absolute values of the exponents over `E` are the exponents of the absolute values. -/
theorem abs_conjExponent (S : Finset (HeightOneSpectrum (𝓞 K)))
    (e : InfinitePlace K ⊕ S → ι → ℝ) (U : AbsoluteValue E ℝ) (i : ι) :
    |conjExponent S e U i| = conjExponent S (fun p i ↦ |e p i|) U i := by
  classical
  unfold conjExponent
  split_ifs
  · rw [abs_div, Nat.abs_cast]
  · rw [abs_mul, Nat.abs_cast]
  · simp

/-! ### The bridge -/

/-- `a ^ m ≤ Q ^ t` gives `a ≤ Q ^ (t / m)`. -/
private theorem le_rpow_div_of_pow_le {a Q t : ℝ} {m : ℕ} (ha : 0 ≤ a) (hQ : 0 ≤ Q) (hm : 0 < m)
    (h : a ^ m ≤ Q ^ t) : a ≤ Q ^ (t / m) := by
  have h1 := Real.rpow_le_rpow (pow_nonneg ha m) h (inv_nonneg.mpr (Nat.cast_nonneg m))
  rwa [Real.pow_rpow_inv_natCast ha hm.ne', ← Real.rpow_mul hQ, ← div_eq_mul_inv] at h1

/-- `a ≤ Q ^ t` gives `a ^ m ≤ Q ^ (m t)`. -/
private theorem pow_le_rpow_mul_of_le {a Q t : ℝ} (m : ℕ) (ha : 0 ≤ a) (hQ : 0 ≤ Q)
    (h : a ≤ Q ^ t) : a ^ m ≤ Q ^ ((m : ℝ) * t) := by
  rw [mul_comm, Real.rpow_mul hQ, Real.rpow_natCast]
  exact pow_le_pow_left₀ ha h m

open scoped Classical in
/-- **A point meeting the bounds of a system lies in the domain over `E`.** If `x` is
`S`-integral and every local value of the system at `x` is at most `Q ^ (e p i)`, then `x`, read in
`Eⁱ`, lies in the approximation domain over `E` at level `Q` with the conjugated forms, the places
above `S` and the exponents `conjExponent S e`. -/
theorem mem_approxDomain_conjSystem [IsGalois K E] {S : Finset (HeightOneSpectrum (𝓞 K))}
    {w' : AbsoluteValue K ℝ → AbsoluteValue E ℝ}
    (hwI : ∀ v : InfinitePlace K, (w' v.1).LiesOver v.1)
    (hwF : ∀ p ∈ S, (w' (FinitePlace.mk p).1).LiesOver (FinitePlace.mk p).1)
    (L : AbsoluteValue K ℝ → ι → Dual E (ι → E)) {e : InfinitePlace K ⊕ S → ι → ℝ} {Q : ℝ}
    (hQ : 0 ≤ Q) {x : ι → K}
    (hxint : ∀ j, x j ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K)
    (hx : ∀ p i, systemValue S w' L p i x ≤ Q ^ e p i) :
    (fun j ↦ algebraMap K E (x j)) ∈ approxDomain (systemPlacesOver E S)
      (conjSystem univ (S.image FinitePlace.mk) w' L) (conjExponent S e) Q := by
  have hwI' : ∀ v ∈ (univ : Finset (InfinitePlace K)), (w' v.1).LiesOver v.1 :=
    fun v _ ↦ hwI v
  have hwF' : ∀ v ∈ S.image FinitePlace.mk, (w' v.1).LiesOver v.1 := fun v hv ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    exact hwF p hp
  refine ⟨fun V i ↦ ?_, fun V hV i ↦ ?_, fun V hV j ↦ ?_⟩
  · -- an infinite place
    have hVv := InfinitePlace.liesOver_comap (K := K) V
    rw [conjSystem_apply_inf hwI' (mem_univ _) hVv i x, conjExponent_inf S e hVv]
    exact le_rpow_div_of_pow_le (apply_nonneg _ _) hQ (V.comap (algebraMap K E)).mult_pos
      (hx (.inl _) i)
  · -- a finite place above `S`
    obtain ⟨p, hp, hVp⟩ := mem_systemPlacesOver.mp hV
    rw [conjSystem_apply_fin hwF' (Finset.mem_image_of_mem _ hp) hVp i x,
      conjExponent_fin S e hp hVp]
    have h1 := hx (.inr ⟨p, hp⟩) i
    simp only [systemValue, systemAbs, systemPlace, systemMult, pow_one] at h1
    exact pow_le_rpow_mul_of_le _ (apply_nonneg _ _) hQ h1
  · -- integrality at the other finite places
    set P := V.maximalIdeal with hPdef
    have hVP : V = FinitePlace.mk P := V.mk_maximalIdeal.symm
    obtain ⟨n, -, hn⟩ := exists_mk_algebraMap_eq_pow (K := K) P
    have hq : P.under (𝓞 K) ∉ S := by
      intro hq
      refine hV (mem_systemPlacesOver.mpr ⟨_, hq, ?_⟩)
      change V.maximalIdeal.asIdeal.LiesOver (FinitePlace.mk (P.under (𝓞 K))).maximalIdeal.asIdeal
      rw [FinitePlace.maximalIdeal_mk]
      exact ⟨rfl⟩
    rw [hVP, hn]
    exact pow_le_one₀ (apply_nonneg _ _)
      ((Set.mem_integer_iff_finitePlace _ _).mp (hxint j) _ hq)

open scoped Classical in
/-- **From a system to an approximation domain over `E`** (Q0.2c). A solution `x` of the system
`|L p i (x)|_p ≤ C p · H(x) ^ (c p i)`, where `H` is the affine height, whose constants satisfy
`C p ≤ H(x) ^ (γ p)`, lies — read in `Eⁱ` — in the approximation domain over `E` at level `H(x)`
with the conjugated forms, the places above `S` and the exponents `conjExponent S (c + γ)`. -/
theorem mem_approxDomain_conjSystem_of_mem_systemSet [IsGalois K E]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {w' : AbsoluteValue K ℝ → AbsoluteValue E ℝ}
    (hwI : ∀ v : InfinitePlace K, (w' v.1).LiesOver v.1)
    (hwF : ∀ p ∈ S, (w' (FinitePlace.mk p).1).LiesOver (FinitePlace.mk p).1)
    (L : AbsoluteValue K ℝ → ι → Dual E (ι → E)) {C : InfinitePlace K ⊕ S → ℝ}
    {c : InfinitePlace K ⊕ S → ι → ℝ} {x : ι → K} (hx : x ∈ systemSet S w' L C c)
    {γ : InfinitePlace K ⊕ S → ℝ} (hC : ∀ p, C p ≤ mulHeightAff x ^ γ p) :
    (fun j ↦ algebraMap K E (x j)) ∈ approxDomain (systemPlacesOver E S)
      (conjSystem univ (S.image FinitePlace.mk) w' L)
      (conjExponent S fun p i ↦ c p i + γ p) (mulHeightAff x) := by
  have hH : 0 < mulHeightAff x := mulHeightAff_pos x
  refine mem_approxDomain_conjSystem hwI hwF L hH.le hx.1 fun p i ↦ ?_
  rw [Real.rpow_add hH, mul_comm]
  exact (hx.2 p i).trans (mul_le_mul_of_nonneg_right (hC p) (Real.rpow_nonneg hH.le _))

/-! ### The weights over `E` -/

/-- The infinite places of `E` are the union of the places above those of `K`. -/
private theorem univ_eq_biUnion_placesOverFinset_inf [DecidableEq (InfinitePlace E)] :
    (univ : Finset (InfinitePlace E))
      = (univ : Finset (InfinitePlace K)).biUnion (InfinitePlace.placesOverFinset E) := by
  ext V
  simp only [mem_univ, mem_biUnion, true_and, true_iff, InfinitePlace.mem_placesOverFinset]
  exact ⟨_, InfinitePlace.liesOver_comap V⟩

/-- The places above distinct primes of `S` are distinct. -/
private theorem pairwiseDisjoint_placesOverFinset_mk (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (S.attach : Set S).PairwiseDisjoint
      fun p ↦ FinitePlace.placesOverFinset E (FinitePlace.mk p.1) := by
  intro p _ q _ hne
  simp only [Function.onFun, Finset.disjoint_left]
  intro V hVp hVq
  rw [FinitePlace.mem_placesOverFinset] at hVp hVq
  exact hne (Subtype.ext (eq_of_liesOver_mk hVp hVq rfl))

/-- **The weight of the domain over `E` is `[E : K]` times the weight of the system.** -/
theorem approxWeight_conjExponent (S : Finset (HeightOneSpectrum (𝓞 K)))
    (e : InfinitePlace K ⊕ S → ι → ℝ) :
    approxWeight (systemPlacesOver E S) (conjExponent S e) = finrank K E * systemWeight e := by
  classical
  have hinf : ∑ V : InfinitePlace E, (V.mult : ℝ) * ∑ i, conjExponent S e V.1 i
      = finrank K E * ∑ v : InfinitePlace K, ∑ i, e (.inl v) i := by
    rw [univ_eq_biUnion_placesOverFinset_inf (K := K),
      Finset.sum_biUnion (pairwiseDisjoint_placesOverFinset_inf univ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hterm : ∀ V ∈ InfinitePlace.placesOverFinset E v,
        (V.mult : ℝ) * ∑ i, conjExponent S e V.1 i
          = (V.mult : ℝ) * ((∑ i, e (.inl v) i) / v.mult) := fun V hV ↦ by
      rw [conjExponent_inf S e (InfinitePlace.mem_placesOverFinset.mp hV), Finset.sum_div]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hsum : ∑ V ∈ InfinitePlace.placesOverFinset E v, (V.mult : ℝ)
        = v.mult * finrank K E := by
      exact_mod_cast InfinitePlace.sum_mult v
    have hv : (v.mult : ℝ) ≠ 0 := by exact_mod_cast v.mult_pos.ne'
    rw [hsum]
    field_simp
  have hfin : ∑ V ∈ systemPlacesOver E S, ∑ i, conjExponent S e V.1 i
      = finrank K E * ∑ p : S, ∑ i, e (.inr p) i := by
    unfold systemPlacesOver
    rw [Finset.sum_biUnion (pairwiseDisjoint_placesOverFinset_mk S),
      Finset.mul_sum, ← Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun ⟨p, hp⟩ _ ↦ ?_
    have hterm : ∀ V ∈ FinitePlace.placesOverFinset E (FinitePlace.mk p),
        ∑ i, conjExponent S e V.1 i = (V.localDegree K : ℝ) * ∑ i, e (.inr ⟨p, hp⟩) i :=
      fun V hV ↦ by
        rw [conjExponent_fin S e hp (FinitePlace.mem_placesOverFinset.mp hV), Finset.mul_sum]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hsum : ∑ V ∈ FinitePlace.placesOverFinset E (FinitePlace.mk p), (V.localDegree K : ℝ)
        = finrank K E := by
      exact_mod_cast FinitePlace.sum_localDegree (FinitePlace.mk p)
    rw [hsum]
  rw [approxWeight, hinf, hfin, systemWeight, Fintype.sum_sum_type, mul_add]

/-- **The weight after absorbing the constants**: raising every exponent at `p` by `γ p` raises
the weight over `E` by `[E : K] #ι ∑ γ p`. -/
theorem approxWeight_conjExponent_add (S : Finset (HeightOneSpectrum (𝓞 K)))
    (c : InfinitePlace K ⊕ S → ι → ℝ) (γ : InfinitePlace K ⊕ S → ℝ) :
    approxWeight (systemPlacesOver E S) (conjExponent S fun p i ↦ c p i + γ p)
      = finrank K E * (systemWeight c + Fintype.card ι * ∑ p, γ p) := by
  rw [approxWeight_conjExponent, systemWeight, systemWeight]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.mul_sum]

/-- **The weight of the absolute values of the exponents over `E`** is `[E : K]` times
`∑ |c p i|`, the quantity Layer 5.6's chain length and ratio are computed from. -/
theorem approxAbsWeight_conjExponent (S : Finset (HeightOneSpectrum (𝓞 K)))
    (e : InfinitePlace K ⊕ S → ι → ℝ) :
    approxAbsWeight (systemPlacesOver E S) (conjExponent S e)
      = finrank K E * ∑ p, ∑ i, |e p i| := by
  have h := approxWeight_conjExponent (E := E) S fun p i ↦ |e p i|
  rw [approxWeight, systemWeight] at h
  rw [approxAbsWeight, ← h]
  simp only [abs_conjExponent]

/-! ### The largest exponents -/

/-- **The weight of the largest exponents** of an approximation domain over `F`,
`∑_w mult w · max_i c_iw + ∑_{v ∈ Sfin} max_i c_iv`. Less the weight over `#ι`, it is the spread
`∑_v max_i (c_iv - (1/n) ∑_j c_jv)` of the centered exponents (EF13 (5.5)). -/
noncomputable def approxSupWeight {F : Type*} [Field F] [NumberField F]
    (Sfin : Finset (FinitePlace F)) (c : AbsoluteValue F ℝ → ι → ℝ) : ℝ :=
  (∑ v : InfinitePlace F, v.mult * ⨆ i, c v.1 i) + ∑ v ∈ Sfin, ⨆ i, c v.1 i

omit [Fintype ι] in
/-- **The weight of the largest exponents over `E`** is `[E : K]` times `∑_p max_i e p i`. -/
theorem approxSupWeight_conjExponent (S : Finset (HeightOneSpectrum (𝓞 K)))
    (e : InfinitePlace K ⊕ S → ι → ℝ) :
    approxSupWeight (systemPlacesOver E S) (conjExponent S e) =
      finrank K E * ∑ p, ⨆ i, e p i := by
  classical
  have hinf : ∑ V : InfinitePlace E, (V.mult : ℝ) * ⨆ i, conjExponent S e V.1 i
      = finrank K E * ∑ v : InfinitePlace K, ⨆ i, e (.inl v) i := by
    rw [univ_eq_biUnion_placesOverFinset_inf (K := K),
      Finset.sum_biUnion (pairwiseDisjoint_placesOverFinset_inf univ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hv0 : (0 : ℝ) ≤ (v.mult : ℝ)⁻¹ := by positivity
    have hterm : ∀ V ∈ InfinitePlace.placesOverFinset E v,
        (V.mult : ℝ) * ⨆ i, conjExponent S e V.1 i
          = (V.mult : ℝ) * ((⨆ i, e (.inl v) i) * (v.mult : ℝ)⁻¹) := fun V hV ↦ by
      rw [conjExponent_inf S e (InfinitePlace.mem_placesOverFinset.mp hV),
        Real.iSup_mul_of_nonneg hv0]
      simp only [div_eq_mul_inv]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hsum : ∑ V ∈ InfinitePlace.placesOverFinset E v, (V.mult : ℝ)
        = v.mult * finrank K E := by
      exact_mod_cast InfinitePlace.sum_mult v
    have hv : (v.mult : ℝ) ≠ 0 := by exact_mod_cast v.mult_pos.ne'
    rw [hsum]
    field_simp
  have hfin : ∑ V ∈ systemPlacesOver E S, ⨆ i, conjExponent S e V.1 i
      = finrank K E * ∑ p : S, ⨆ i, e (.inr p) i := by
    unfold systemPlacesOver
    rw [Finset.sum_biUnion (pairwiseDisjoint_placesOverFinset_mk S),
      Finset.mul_sum, ← Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun ⟨p, hp⟩ _ ↦ ?_
    have hterm : ∀ V ∈ FinitePlace.placesOverFinset E (FinitePlace.mk p),
        ⨆ i, conjExponent S e V.1 i = (V.localDegree K : ℝ) * ⨆ i, e (.inr ⟨p, hp⟩) i :=
      fun V hV ↦ by
        rw [conjExponent_fin S e hp (FinitePlace.mem_placesOverFinset.mp hV),
          Real.mul_iSup_of_nonneg (Nat.cast_nonneg _)]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hsum : ∑ V ∈ FinitePlace.placesOverFinset E (FinitePlace.mk p), (V.localDegree K : ℝ)
        = finrank K E := by
      exact_mod_cast FinitePlace.sum_localDegree (FinitePlace.mk p)
    rw [hsum]
  rw [approxSupWeight, hinf, hfin, Fintype.sum_sum_type, mul_add]

/-- **The weight of the deviations over `E`** is `[E : K]` times `∑_p rowDev (e p)`
([Ste26], item (c)). -/
theorem approxDevWeight_conjExponent (S : Finset (HeightOneSpectrum (𝓞 K)))
    (e : InfinitePlace K ⊕ S → ι → ℝ) :
    approxDevWeight (systemPlacesOver E S) (conjExponent S e) =
      finrank K E * ∑ p, rowDev (e p) := by
  classical
  have hinf : ∑ V : InfinitePlace E, (V.mult : ℝ) * rowDev (conjExponent S e V.1)
      = finrank K E * ∑ v : InfinitePlace K, rowDev (e (.inl v)) := by
    rw [univ_eq_biUnion_placesOverFinset_inf (K := K),
      Finset.sum_biUnion (pairwiseDisjoint_placesOverFinset_inf univ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hv0 : (0 : ℝ) ≤ (v.mult : ℝ)⁻¹ := by positivity
    have hterm : ∀ V ∈ InfinitePlace.placesOverFinset E v,
        (V.mult : ℝ) * rowDev (conjExponent S e V.1)
          = (V.mult : ℝ) * ((v.mult : ℝ)⁻¹ * rowDev (e (.inl v))) := fun V hV ↦ by
      rw [conjExponent_inf S e (InfinitePlace.mem_placesOverFinset.mp hV),
        ← rowDev_const_mul _ hv0]
      congr 2
      funext i
      rw [div_eq_mul_inv, mul_comm]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hsum : ∑ V ∈ InfinitePlace.placesOverFinset E v, (V.mult : ℝ)
        = v.mult * finrank K E := by
      exact_mod_cast InfinitePlace.sum_mult v
    have hv : (v.mult : ℝ) ≠ 0 := by exact_mod_cast v.mult_pos.ne'
    rw [hsum]
    field_simp
  have hfin : ∑ V ∈ systemPlacesOver E S, rowDev (conjExponent S e V.1)
      = finrank K E * ∑ p : S, rowDev (e (.inr p)) := by
    unfold systemPlacesOver
    rw [Finset.sum_biUnion (pairwiseDisjoint_placesOverFinset_mk S),
      Finset.mul_sum, ← Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun ⟨p, hp⟩ _ ↦ ?_
    have hterm : ∀ V ∈ FinitePlace.placesOverFinset E (FinitePlace.mk p),
        rowDev (conjExponent S e V.1) = (V.localDegree K : ℝ) * rowDev (e (.inr ⟨p, hp⟩)) :=
      fun V hV ↦ by
        rw [conjExponent_fin S e hp (FinitePlace.mem_placesOverFinset.mp hV),
          rowDev_const_mul _ (Nat.cast_nonneg _)]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hsum : ∑ V ∈ FinitePlace.placesOverFinset E (FinitePlace.mk p), (V.localDegree K : ℝ)
        = finrank K E := by
      exact_mod_cast FinitePlace.sum_localDegree (FinitePlace.mk p)
    rw [hsum]
  rw [approxDevWeight, hinf, hfin, Fintype.sum_sum_type, mul_add]

/-! ### Independence over `E` -/

open scoped Classical in
/-- The conjugated forms are independent at every infinite place of `E`. -/
theorem linearIndependent_conjSystem_infinitePlace [IsGalois K E]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {w' : AbsoluteValue K ℝ → AbsoluteValue E ℝ}
    (hwI : ∀ v : InfinitePlace K, (w' v.1).LiesOver v.1)
    {L : AbsoluteValue K ℝ → ι → Dual E (ι → E)}
    (hLI : ∀ v : InfinitePlace K, LinearIndependent E (L v.1)) (V : InfinitePlace E) :
    LinearIndependent E (conjSystem univ (S.image FinitePlace.mk) w' L V.1) :=
  linearIndependent_conjSystem_inf (fun v _ ↦ hwI v) (fun v _ ↦ hLI v) (mem_univ _)
    (InfinitePlace.liesOver_comap (K := K) V)

open scoped Classical in
/-- The conjugated forms are independent at every finite place of `E` above `S`. -/
theorem linearIndependent_conjSystem_systemPlacesOver [IsGalois K E]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {w' : AbsoluteValue K ℝ → AbsoluteValue E ℝ}
    (hwF : ∀ p ∈ S, (w' (FinitePlace.mk p).1).LiesOver (FinitePlace.mk p).1)
    {L : AbsoluteValue K ℝ → ι → Dual E (ι → E)}
    (hLF : ∀ p ∈ S, LinearIndependent E (L (FinitePlace.mk p).1))
    {V : FinitePlace E} (hV : V ∈ systemPlacesOver E S) :
    LinearIndependent E (conjSystem univ (S.image FinitePlace.mk) w' L V.1) := by
  obtain ⟨p, hp, hVp⟩ := mem_systemPlacesOver.mp hV
  refine linearIndependent_conjSystem_fin (fun v hv ↦ ?_) (fun v hv ↦ ?_)
    (Finset.mem_image_of_mem _ hp) hVp
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
    exact hwF q hq
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
    exact hLF q hq

/-! ### From an intermediate field to `E` -/

omit [NumberField E] in
open scoped Classical in
/-- **A system over an intermediate field `F` is the same system over `E`**: base-changing the
forms to `E` and extending each absolute value leaves every local value, and so the solution set,
unchanged. -/
theorem systemSet_compRingHom {F : Type*} [Field F] [Algebra K F] [Algebra F E]
    [IsScalarTower K F E] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ) (w' : AbsoluteValue K ℝ → AbsoluteValue E ℝ)
    (hw : ∀ p z, w' (systemPlace S p) (algebraMap F E z) = w (systemPlace S p) z)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (C : InfinitePlace K ⊕ S → ℝ)
    (c : InfinitePlace K ⊕ S → ι → ℝ) :
    systemSet S w' (fun u i ↦ (L u i).compRingHom (algebraMap F E)) C c = systemSet S w L C c := by
  have hval : ∀ p i (x : ι → K), systemValue S w' (fun u i ↦ (L u i).compRingHom
      (algebraMap F E)) p i x = systemValue S w L p i x := by
    intro p i x
    have hcomp : (fun j ↦ algebraMap K E (x j))
        = fun j ↦ algebraMap F E (algebraMap K F (x j)) := by
      funext j
      rw [IsScalarTower.algebraMap_apply K F E]
    simp only [systemValue, systemAbs]
    rw [hcomp, Module.Dual.compRingHom_comp, hw]
  ext x
  simp only [systemSet, Set.mem_ofPred_eq, hval]

end NumberField

end
end IntervalSource129

-- Upstream file DiophantineApproximation/SubspaceGap.lean
section IntervalSource130
noncomputable section
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/




-- Used only inside proofs.



/-!
# The gap principle

**Layer 9.2.** Evertse, "On the Quantitative Subspace Theorem", Proposition 4.1: under the
normalization (2.4) of a system (`NumberField.IsNormalizedSystem`, Layer 9.1) and for
`Q ≥ n ^ (2 n / δ)`, the solutions whose absolute affine height `H(x) ^ (1 / [K : ℚ])` lies in
`[Q, Q ^ (1 + δ / (2 n)))` lie in a **single** proper subspace of `Kⁿ`
(`NumberField.exists_submodule_ne_top_of_window`). Any `n` of them have determinant `0`
(`NumberField.det_eq_zero_of_window`): the determinant is an `S`-integer, so by the product
formula its local sizes over the places of the system multiply to at least `1`
(`NumberField.one_le_prod_systemAbs_algebraMap`), while the system bounds each of them.

## Main results

* `NumberField.systemValue_le_rpow_of_window`: in a window `[Q, b Q ^ (1 + ε)]` of heights, each
  local value is at most `C p · b ^ s(p) · Q ^ (c p i + s(p) ε)`. This is where `c p i ≤ s(p)` is
  used; `b = 2 ^ [K : ℚ]` is the second gap principle's window (Layer 9.3).
* `NumberField.prod_systemBound_le`: the product over the places of the local bounds of a window
  is at most `g ^ [K : ℚ] ∏ |det L v|_v Q ^ (-δ / 2)` — the bookkeeping shared with both forms of
  the second gap principle, over `K` and over `ℚ` (Layer 9.3).
* `NumberField.det_eq_zero_of_systemAbs_det_le`: the assembly by the product formula, shared with
  the second gap principle — local bounds `g ^ ([K : ℚ] s(p)) ∏ C p Q ^ (…)` with
  `g ^ [K : ℚ] Q ^ (-δ / 2) < 1` force the determinant to vanish.
* `NumberField.span_ne_top_of_forall_det_eq_zero`: a set any `n` of whose points are dependent
  spans a proper subspace.
* `NumberField.one_le_prod_systemAbs_algebraMap`: the product formula for a nonzero `S`-integer,
  over the places of a system.
* `NumberField.det_eq_zero_of_window`: **any `n` solutions in a window are dependent**.
* `NumberField.exists_submodule_ne_top_of_window`: **the gap principle**.
* `NumberField.exists_finset_submodule_of_chain`: a chain of windows, each covered by finitely
  many subspaces, is covered by their union — how 9.3 and 9.4 count windows.

## Implementation notes

⚠ **Leibniz instead of Hadamard, and it costs nothing.** Evertse bounds the determinant at an
infinite place by Hadamard's inequality, `n ^ (n / 2)` times the product of the row maxima. The
places here are abstract absolute values of `F` over the infinite places of `K`, with no inner
product in sight, and the Leibniz expansion gives `n!` instead. Over the infinite places the
factors multiply to `(n!) ^ [K : ℚ]`, and `Q ≥ n ^ (2 n / δ)` makes `Q ^ ([K : ℚ] δ / 2)` at
least `n ^ (n [K : ℚ])`, which beats `(n!) ^ [K : ℚ]` for `n ≥ 2`. For `n = 1` the two agree and
the strict inequality comes from the window being nonempty, which forces `Q > 1`. Evertse's
bound had room to spare; the hypothesis on `Q` is his.

⚠ **Only five fields of (2.4) are used**: the positivity of the constants and of `δ`, `∏ C p` at
most `(∏ |det L p|_p) ^ (1 / n)`, the weight at most `-δ`, and `c p i ≤ s(p)`. The heights and
degrees of the coefficients, the number of forms, `δ ≤ 1` and the attained maximum are not; they
are for the interval result that 9.4 feeds this into. Nor are the forms assumed independent:
`∏ C p > 0` forces every determinant to be nonzero.

⚠ **The window is in the absolute height**, `Q ≤ H(x) ^ (1 / [K : ℚ]) < Q ^ (1 + δ / (2 n))`, as
in the source and as in `NumberField.IsLargeSolution`; with Mathlib's `mulHeightAff` it is
`Q ^ [K : ℚ] ≤ mulHeightAff x < Q ^ ([K : ℚ] (1 + δ / (2 n)))`. The source's statement writes
`‖x‖` for `H(x)`; its proof uses `H(x)`.

## References

J.-H. Evertse, *On the Quantitative Subspace Theorem*, Zap. Nauchn. Sem. POMI **377** (2010),
217–240; J. Math. Sci. **171** (2010), 824–837 (arXiv:1008.2268), Proposition 4.1.

This is Layer 9.2 of the `DiophantineApproximation` roadmap.
-/



open Height IsDedekindDomain Module

namespace AbsoluteValue

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem apply_sign_smul (W : AbsoluteValue F ℝ) (σ : Equiv.Perm ι) (a : F) :
    W (Equiv.Perm.sign σ • a) = W a := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private theorem prod_apply_perm_le (W : AbsoluteValue F ℝ) (M : Matrix ι ι F) {r : ι → ℝ}
    (h : ∀ i j, W (M i j) ≤ r i) (σ : Equiv.Perm ι) :
    W (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ ∏ i, r i := by
  rw [apply_sign_smul, map_prod, ← Equiv.prod_comp σ r]
  exact Finset.prod_le_prod₀ (fun i _ ↦ apply_nonneg _ _) fun i _ ↦ h (σ i) i

/-- **The Leibniz bound**: a determinant whose rows are bounded by `r i` is at most `n!` times the
product of the bounds. -/
theorem apply_det_le_factorial_mul_prod (W : AbsoluteValue F ℝ) (M : Matrix ι ι F) {r : ι → ℝ}
    (h : ∀ i j, W (M i j) ≤ r i) :
    W M.det ≤ (Fintype.card ι).factorial * ∏ i, r i := by
  rw [Matrix.det_apply]
  calc W (∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm ι, W (Equiv.Perm.sign σ • ∏ i, M (σ i) i) := W.sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, ∏ i, r i :=
        Finset.sum_le_sum fun σ _ ↦ prod_apply_perm_le W M h σ
    _ = (Fintype.card ι).factorial * ∏ i, r i := by simp [Fintype.card_perm]

/-- **The ultrametric Leibniz bound**: a nonarchimedean determinant whose rows are bounded by
`r i` is at most the product of the bounds. -/
theorem apply_det_le_prod_of_isNonarchimedean {W : AbsoluteValue F ℝ}
    (hW : IsNonarchimedean (W : F → ℝ)) (M : Matrix ι ι F) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i)
    (h : ∀ i j, W (M i j) ≤ r i) : W M.det ≤ ∏ i, r i := by
  rw [Matrix.det_apply]
  exact Finset.sum_induction _ (fun y ↦ W y ≤ ∏ i, r i)
    (fun a b ha hb ↦ (hW a b).trans (max_le ha hb))
    (by simpa using Finset.prod_nonneg fun i _ ↦ hr i) fun σ _ ↦ prod_apply_perm_le W M h σ

end AbsoluteValue

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
variable {ι : Type*} [Fintype ι]

omit [NumberField F] in
theorem systemExponent_nonneg (S : Finset (HeightOneSpectrum (𝓞 K))) (p : InfinitePlace K ⊕ S) :
    0 ≤ systemExponent S p := by
  rcases p with v | v
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

/-- The normalized local degrees `s(p)` sum to `1`. -/
theorem sum_systemExponent (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∑ p, systemExponent S p = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [systemExponent, Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_div, ← Nat.cast_sum, InfinitePlace.sum_mult_eq,
    div_self (Nat.cast_ne_zero.2 Module.finrank_pos.ne')]

/-- Under the normalization, `(∏ C p) ^ n ≤ ∏ |det L p|_p`. -/
theorem systemConst_pow_le_systemDet [Nonempty ι] {S : Finset (HeightOneSpectrum (𝓞 K))}
    {w : AbsoluteValue K ℝ → AbsoluteValue F ℝ} {L : AbsoluteValue K ℝ → ι → Dual F (ι → F)}
    {C : InfinitePlace K ⊕ S → ℝ} {c : InfinitePlace K ⊕ S → ι → ℝ} {H : ℝ} {D R : ℕ} {δ : ℝ}
    (hN : IsNormalizedSystem S w L C c H D R δ) :
    systemConst C ^ Fintype.card ι ≤ systemDet S w L := by
  have hdet0 : 0 ≤ systemDet S w L := Finset.prod_nonneg fun p _ ↦ pow_nonneg (apply_nonneg _ _) _
  have hC0 : 0 ≤ systemConst C := Finset.prod_nonneg fun p _ ↦ (hN.const_pos p).le
  have hN0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  calc systemConst C ^ Fintype.card ι
      ≤ (systemDet S w L ^ (Fintype.card ι : ℝ)⁻¹) ^ Fintype.card ι :=
        pow_le_pow_left₀ hC0 hN.const_le _
    _ = systemDet S w L := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hdet0, inv_mul_cancel₀ hN0, Real.rpow_one]

/-- Under the normalization the determinant product is positive. -/
theorem systemDet_pos [Nonempty ι] {S : Finset (HeightOneSpectrum (𝓞 K))}
    {w : AbsoluteValue K ℝ → AbsoluteValue F ℝ} {L : AbsoluteValue K ℝ → ι → Dual F (ι → F)}
    {C : InfinitePlace K ⊕ S → ℝ} {c : InfinitePlace K ⊕ S → ι → ℝ} {H : ℝ} {D R : ℕ} {δ : ℝ}
    (hN : IsNormalizedSystem S w L C c H D R δ) : 0 < systemDet S w L :=
  lt_of_lt_of_le (pow_pos (Finset.prod_pos fun p _ ↦ hN.const_pos p) _)
    (systemConst_pow_le_systemDet hN)

omit [NumberField F] [Fintype ι] in
/-- **In a window of heights each local value is bounded by a power of the window's end**:
if `Q ≤ H(x) ≤ b · Q ^ (1 + ε)` then `|L p i x|_p ≤ C p · b ^ s(p) · Q ^ (c p i + s(p) ε)`. This is
where `c p i ≤ s(p)` is used: the part `c p i - s(p)` of the exponent is `≤ 0` and is bounded at
the bottom of the window, the part `s(p) ≥ 0` at the top. -/
theorem systemValue_le_rpow_of_window [Finite ι] {S : Finset (HeightOneSpectrum (𝓞 K))}
    {w : AbsoluteValue K ℝ → AbsoluteValue F ℝ} {L : AbsoluteValue K ℝ → ι → Dual F (ι → F)}
    {C : InfinitePlace K ⊕ S → ℝ} {c : InfinitePlace K ⊕ S → ι → ℝ} {x : ι → K}
    (hx : x ∈ systemSet S w L C c) {p : InfinitePlace K ⊕ S} {i : ι} (hC : 0 ≤ C p)
    (hc : c p i ≤ systemExponent S p) {Q b ε : ℝ} (hQ : 0 < Q) (hb : 0 < b)
    (hlo : Q ≤ mulHeightAff x) (hhi : mulHeightAff x ≤ b * Q ^ (1 + ε)) :
    systemValue S w L p i x ≤
      C p * b ^ systemExponent S p * Q ^ (c p i + systemExponent S p * ε) := by
  have hH := mulHeightAff_pos x
  set s := systemExponent S p
  have hs := systemExponent_nonneg S p
  refine (hx.2 p i).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  calc mulHeightAff x ^ c p i = mulHeightAff x ^ (c p i - s) * mulHeightAff x ^ s := by
        rw [← Real.rpow_add hH, sub_add_cancel]
    _ ≤ Q ^ (c p i - s) * (b * Q ^ (1 + ε)) ^ s :=
        mul_le_mul (Real.rpow_le_rpow_of_nonpos hQ hlo (by linarith))
          (Real.rpow_le_rpow hH.le hhi hs) (Real.rpow_nonneg hH.le _)
          (Real.rpow_nonneg hQ.le _)
    _ = b ^ s * Q ^ (c p i + s * ε) := by
        rw [Real.mul_rpow hb.le (Real.rpow_nonneg hQ.le _), ← Real.rpow_mul hQ.le, mul_left_comm,
          ← Real.rpow_add hQ]
        congr 2; ring

/-- **The product formula for a nonzero `S`-integer, over the places of a system**: its local
sizes at the infinite places and at `S` multiply to at least `1`. -/
theorem one_le_prod_systemAbs_algebraMap (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v : InfinitePlace K, (w v.1).LiesOver v.1)
    (hwFin : ∀ v ∈ S, (w (FinitePlace.mk v).1).LiesOver (FinitePlace.mk v).1) {a : K}
    (ha : a ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) (ha0 : a ≠ 0) :
    1 ≤ ∏ p, systemAbs S w p (algebraMap K F a) := by
  have h := mulHeight_le_prod_of_forall_mem_integer S (x := fun _ : Unit ↦ a)
    (fun h ↦ ha0 (congrFun h ())) fun _ ↦ ha
  rw [mulHeight_eq_one_of_subsingleton] at h
  simp only [ciSup_const] at h
  refine h.trans_eq ?_
  rw [Fintype.prod_sum_type, ← Finset.prod_coe_sort S]
  congr 1
  · refine Finset.prod_congr rfl fun v _ ↦ ?_
    have := hwInf v
    change v a ^ v.mult = w v.1 (algebraMap K F a) ^ v.mult
    rw [AbsoluteValue.apply_algebraMap_of_liesOver (v := v.1)]
    rfl
  · refine Finset.prod_congr rfl fun v _ ↦ ?_
    have := hwFin v.1 v.2
    change FinitePlace.mk v.1 a = w (FinitePlace.mk v.1).1 (algebraMap K F a) ^ 1
    rw [pow_one, AbsoluteValue.apply_algebraMap_of_liesOver (v := (FinitePlace.mk v.1).1)]
    rfl

/-- **The Leibniz bound at a place of a system**: a determinant whose rows have local sizes at
most `r i` has local size at most `(n!) ^ ([K : ℚ] s(p)) · ∏ r i` — the factor `n! ^ mult v` at an
infinite place, and no factor at a finite one. -/
theorem systemAbs_det_le [DecidableEq ι] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwFin : ∀ v ∈ S, (w (FinitePlace.mk v).1).LiesOver (FinitePlace.mk v).1)
    (p : InfinitePlace K ⊕ S) (M : Matrix ι ι F) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i)
    (h : ∀ i j, systemAbs S w p (M i j) ≤ r i) :
    systemAbs S w p M.det ≤
      ((Fintype.card ι).factorial : ℝ) ^ (systemExponent S p * finrank ℚ K) * ∏ i, r i := by
  rcases p with v | v
  · have hm0 : v.mult ≠ 0 := InfinitePlace.mult_ne_zero
    have hexp : systemExponent S (.inl v) * finrank ℚ K = v.mult := by
      change (v.mult : ℝ) / finrank ℚ K * finrank ℚ K = v.mult
      rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')]
    rw [hexp, Real.rpow_natCast]
    change w v.1 M.det ^ v.mult ≤ _
    set t : ι → ℝ := fun i ↦ r i ^ (v.mult⁻¹ : ℝ) with ht
    have ht0 : ∀ i, 0 ≤ t i := fun i ↦ Real.rpow_nonneg (hr i) _
    have htr : ∀ i, t i ^ v.mult = r i := fun i ↦ Real.rpow_inv_natCast_pow (hr i) hm0
    have hle : ∀ i j, w v.1 (M i j) ≤ t i := fun i j ↦
      (pow_le_pow_iff_left₀ (apply_nonneg _ _) (ht0 i) hm0).1 (by rw [htr]; exact h i j)
    calc w v.1 M.det ^ v.mult
        ≤ ((Fintype.card ι).factorial * ∏ i, t i) ^ v.mult :=
          pow_le_pow_left₀ (apply_nonneg _ _)
            ((w v.1).apply_det_le_factorial_mul_prod M hle) _
      _ = ((Fintype.card ι).factorial : ℝ) ^ v.mult * ∏ i, r i := by
          rw [mul_pow, ← Finset.prod_pow]; simp only [htr]
  · have := hwFin v.1 v.2
    have hna := isNonarchimedean_of_liesOver_finitePlace (FinitePlace.mk v.1)
      (w (FinitePlace.mk v.1).1)
    change w (FinitePlace.mk v.1).1 M.det ^ 1 ≤
      ((Fintype.card ι).factorial : ℝ) ^ ((0 : ℝ) * finrank ℚ K) * ∏ i, r i
    rw [zero_mul, Real.rpow_zero, one_mul, pow_one]
    exact AbsoluteValue.apply_det_le_prod_of_isNonarchimedean hna M hr fun i j ↦ by
      simpa [systemAbs, systemMult, systemPlace] using h i j

/-- **The matrix of the forms of a system at `n` points**: its `(i, j)` entry is the `i`-th form
at the place `p`, evaluated at the `j`-th point. -/
noncomputable def systemMatrix (S : Finset (HeightOneSpectrum (𝓞 K)))
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (y : ι → ι → K) (p : InfinitePlace K ⊕ S) :
    Matrix ι ι F :=
  Matrix.of fun i j ↦ L (systemPlace S p) i fun k ↦ algebraMap K F (y j k)

omit [NumberField F] in
/-- The determinant of the forms at `n` points is that of the forms times that of the points. -/
theorem det_systemMatrix [DecidableEq ι] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (y : ι → ι → K) (p : InfinitePlace K ⊕ S) :
    (systemMatrix S L y p).det =
      LinearMap.det (LinearMap.pi (L (systemPlace S p))) * algebraMap K F ((Pi.basisFun K ι).det y)
    := by
  have hMp : systemMatrix S L y p = LinearMap.toMatrix' (LinearMap.pi (L (systemPlace S p))) *
      ((algebraMap K F).mapMatrix (Matrix.of y)).transpose := by
    ext i j
    simp only [systemMatrix, Matrix.of_apply, Matrix.mul_apply, LinearMap.toMatrix'_apply,
      LinearMap.pi_apply, Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    conv_lhs => rw [LinearMap.pi_apply_eq_sum_univ (L (systemPlace S p) i)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_mul, mul_comm]
    congr 2
    funext l
    rw [Pi.single_apply]; exact if_congr eq_comm rfl rfl
  rw [hMp, Matrix.det_mul, LinearMap.det_toMatrix', Matrix.det_transpose, ← RingHom.map_det,
    Pi.basisFun_det_apply]

/-- **The product of the local bounds of a window** (the bookkeeping of Evertse's proofs of
Propositions 4.1 and 4.2). Under the normalization, the product over the places of
`g ^ ([K : ℚ] s(p)) · ∏ i, C p · Q ^ (c p i + s(p) δ / (2 n))` is at most
`g ^ [K : ℚ] · ∏ |det L v|_v · Q ^ (-δ / 2)`. -/
theorem prod_systemBound_le [Nonempty ι] {S : Finset (HeightOneSpectrum (𝓞 K))}
    {w : AbsoluteValue K ℝ → AbsoluteValue F ℝ} {L : AbsoluteValue K ℝ → ι → Dual F (ι → F)}
    {C : InfinitePlace K ⊕ S → ℝ} {c : InfinitePlace K ⊕ S → ι → ℝ} {H : ℝ} {D R : ℕ} {δ : ℝ}
    (hN : IsNormalizedSystem S w L C c H D R δ) {Q g : ℝ} (hQ : 1 ≤ Q) (hg : 0 < g) :
    ∏ p, (g ^ (systemExponent S p * finrank ℚ K) *
        ∏ i, (C p * Q ^ (c p i + systemExponent S p * (δ / (2 * Fintype.card ι))))) ≤
      g ^ finrank ℚ K * (systemDet S w L * Q ^ (-(δ / 2))) := by
  set n := Fintype.card ι with hn
  set d := finrank ℚ K with hd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  have hQ0 : 0 < Q := by linarith
  have hprod_r : ∏ p, ∏ i, (C p * Q ^ (c p i + systemExponent S p * (δ / (2 * n)))) =
      systemConst C ^ n * Q ^ (systemWeight c + δ / 2) := by
    have hsum : ∑ p, ∑ i, (c p i + systemExponent S p * (δ / (2 * n))) =
        systemWeight c + δ / 2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        systemWeight, ← Finset.mul_sum, ← Finset.sum_mul, sum_systemExponent]
      rw [← hn]
      field_simp
    rw [← hsum, Real.rpow_sum_of_pos hQ0, systemConst, ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Real.rpow_sum_of_pos hQ0]
  have hprod_g : ∏ p, g ^ (systemExponent S p * d) = g ^ d := by
    rw [← Real.rpow_sum_of_pos hg, ← Finset.sum_mul, sum_systemExponent, one_mul,
      Real.rpow_natCast]
  have hdet := systemDet_pos hN
  calc ∏ p, (g ^ (systemExponent S p * d) *
        ∏ i, (C p * Q ^ (c p i + systemExponent S p * (δ / (2 * n)))))
      = g ^ d * (systemConst C ^ n * Q ^ (systemWeight c + δ / 2)) := by
        rw [Finset.prod_mul_distrib, hprod_g, hprod_r]
    _ ≤ g ^ d * (systemDet S w L * Q ^ (-(δ / 2))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (systemConst_pow_le_systemDet hN)
          (Real.rpow_le_rpow_of_exponent_le hQ (by linarith [hN.weight_le]))
          (Real.rpow_nonneg hQ0.le _) hdet.le) (by positivity)

/-- **The determinant of `n` solutions vanishes once the places bound it below the product
formula** (the assembly of Evertse's proofs of Propositions 4.1 and 4.2). Under the normalization,
if at every place the determinant of the forms at the points `y j` is at most
`g ^ ([K : ℚ] s(p)) · ∏ i, C p · Q ^ (c p i + s(p) δ / (2 n))`, and
`g ^ [K : ℚ] · Q ^ (-δ / 2) < 1`, then `det (y 1, …, y n) = 0`. -/
theorem det_eq_zero_of_systemAbs_det_le [Nonempty ι] [DecidableEq ι]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v : InfinitePlace K, (w v.1).LiesOver v.1)
    (hwFin : ∀ v ∈ S, (w (FinitePlace.mk v).1).LiesOver (FinitePlace.mk v).1)
    {L : AbsoluteValue K ℝ → ι → Dual F (ι → F)} {C : InfinitePlace K ⊕ S → ℝ}
    {c : InfinitePlace K ⊕ S → ι → ℝ} {H : ℝ} {D R : ℕ} {δ : ℝ}
    (hN : IsNormalizedSystem S w L C c H D R δ) {Q g : ℝ} (hQ : 1 ≤ Q) (hg : 0 < g)
    (hlt : g ^ finrank ℚ K * Q ^ (-(δ / 2)) < 1) (y : ι → ι → K)
    (hy : ∀ j k, y j k ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K)
    (hbound : ∀ p, systemAbs S w p (systemMatrix S L y p).det ≤
      g ^ (systemExponent S p * finrank ℚ K) *
        ∏ i, C p * Q ^ (c p i + systemExponent S p * (δ / (2 * Fintype.card ι)))) :
    (Pi.basisFun K ι).det y = 0 := by
  set n := Fintype.card ι with hn
  set d := finrank ℚ K with hd
  by_contra hΔ
  set Δ := (Pi.basisFun K ι).det y with hΔdef
  have hΔint : Δ ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K := by
    rw [hΔdef, Pi.basisFun_det_apply, Matrix.det_apply]
    refine Subalgebra.sum_mem _ fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    exact Subalgebra.mul_mem _ (intCast_mem _ _) (Subalgebra.prod_mem _ fun i _ ↦ hy (σ i) i)
  have hdet := systemDet_pos hN
  have key : systemDet S w L * 1 ≤ systemDet S w L * (g ^ d * Q ^ (-(δ / 2))) := by
    calc systemDet S w L * 1
        ≤ systemDet S w L * ∏ p, systemAbs S w p (algebraMap K F Δ) :=
          mul_le_mul_of_nonneg_left (one_le_prod_systemAbs_algebraMap S w hwInf hwFin hΔint hΔ)
            hdet.le
      _ = ∏ p, systemAbs S w p (systemMatrix S L y p).det := by
          rw [systemDet, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun p _ ↦ ?_
          rw [det_systemMatrix, systemAbs, systemAbs, systemAbs, map_mul, mul_pow]
      _ ≤ ∏ p, (g ^ (systemExponent S p * d) *
            ∏ i, (C p * Q ^ (c p i + systemExponent S p * (δ / (2 * n))))) :=
          Finset.prod_le_prod₀ (fun p _ ↦ pow_nonneg (apply_nonneg _ _) _) fun p _ ↦ hbound p
      _ ≤ g ^ d * (systemDet S w L * Q ^ (-(δ / 2))) := prod_systemBound_le hN hQ hg
      _ = systemDet S w L * (g ^ d * Q ^ (-(δ / 2))) := by ring
  exact absurd hlt (not_lt.2 (le_of_mul_le_mul_left key hdet))

omit [NumberField K] in
/-- **A set any `n` of whose points are dependent spans a proper subspace.** -/
theorem span_ne_top_of_forall_det_eq_zero [DecidableEq ι] {T : Set (ι → K)}
    (hT : ∀ y : ι → ι → K, (∀ j, y j ∈ T) → (Pi.basisFun K ι).det y = 0) :
    Submodule.span K T ≠ ⊤ := fun htop ↦ by
  obtain ⟨b, hbT, hspan, hli⟩ := exists_linearIndependent K T
  let B : Basis b K (ι → K) := Basis.mk hli (by rw [Subtype.range_coe, hspan, htop])
  let e : ι ≃ b := (Pi.basisFun K ι).indexEquiv B
  have hB : ∀ j, (B.reindex e.symm) j ∈ T := fun j ↦ by
    rw [Basis.reindex_apply, Equiv.symm_symm, Basis.mk_apply]
    exact hbT (e j).2
  exact ((Pi.basisFun K ι).isUnit_det (B.reindex e.symm)).ne_zero (hT _ hB)

private theorem factorial_pow_lt {n d : ℕ} (hn : 2 ≤ n) (hd : d ≠ 0) :
    n.factorial ^ d < (n ^ n) ^ d := by
  refine Nat.pow_lt_pow_left ?_ hd
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.factorial_succ, pow_succ']
  refine Nat.mul_lt_mul_of_pos_left ?_ (by omega)
  exact (Nat.factorial_le_pow k).trans_lt (Nat.pow_lt_pow_left (by omega) (by omega))

/-- **Any `n` solutions in a window are dependent** (Evertse, proof of Proposition 4.1). Under
the normalization (2.4), if `Q ≥ n ^ (2 n / δ)` and `y 1, …, y n` are solutions of the system
whose absolute affine heights lie in `[Q, Q ^ (1 + δ / (2 n)))`, then `det (y 1, …, y n) = 0`. -/
theorem det_eq_zero_of_window [Nonempty ι] [DecidableEq ι] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v : InfinitePlace K, (w v.1).LiesOver v.1)
    (hwFin : ∀ v ∈ S, (w (FinitePlace.mk v).1).LiesOver (FinitePlace.mk v).1)
    {L : AbsoluteValue K ℝ → ι → Dual F (ι → F)} {C : InfinitePlace K ⊕ S → ℝ}
    {c : InfinitePlace K ⊕ S → ι → ℝ} {H : ℝ} {D R : ℕ} {δ : ℝ}
    (hN : IsNormalizedSystem S w L C c H D R δ) {Q : ℝ}
    (hQ : (Fintype.card ι : ℝ) ^ (2 * Fintype.card ι / δ) ≤ Q) (y : ι → ι → K)
    (hy : ∀ j, y j ∈ systemSet S w L C c)
    (hlo : ∀ j, Q ≤ mulHeightAff (y j) ^ ((finrank ℚ K : ℝ)⁻¹))
    (hhi : ∀ j, mulHeightAff (y j) ^ ((finrank ℚ K : ℝ)⁻¹) < Q ^ (1 + δ / (2 * Fintype.card ι))) :
    (Pi.basisFun K ι).det y = 0 := by
  set n := Fintype.card ι with hn
  set d := finrank ℚ K with hd
  set ε := δ / (2 * n) with hε
  have hδ := hN.delta_pos
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hd0 : 0 < d := Module.finrank_pos
  have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
  -- `Q ≥ 1`, and the window is nonempty, so `Q > 1`.
  have hQ1 : 1 ≤ Q := (Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)).trans hQ
  have hQ0 : 0 < Q := by linarith
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hQ1' : 1 < Q := by
    refine lt_of_le_of_ne hQ1 fun h ↦ ?_
    have := (hlo j₀).trans_lt (hhi j₀)
    rw [← h, Real.one_rpow] at this
    exact lt_irrefl _ this
  -- The window in `mulHeightAff`.
  set Q' := Q ^ (d : ℝ) with hQ'
  have hQ'0 : 0 < Q' := Real.rpow_pos_of_pos hQ0 _
  have hQ'1 : 1 < Q' := Real.one_lt_rpow hQ1' hd0'
  have hlo' : ∀ j, Q' ≤ mulHeightAff (y j) := fun j ↦ by
    have := Real.rpow_le_rpow hQ0.le (hlo j) hd0'.le
    rwa [Real.rpow_inv_rpow (mulHeightAff_pos _).le hd0'.ne'] at this
  have hhi' : ∀ j, mulHeightAff (y j) ≤ 1 * Q' ^ (1 + ε) := fun j ↦ by
    have := Real.rpow_le_rpow (Real.rpow_nonneg (mulHeightAff_pos _).le _) (hhi j).le hd0'.le
    rwa [Real.rpow_inv_rpow (mulHeightAff_pos _).le hd0'.ne', ← Real.rpow_mul hQ0.le, mul_comm,
      Real.rpow_mul hQ0.le, ← one_mul (Q' ^ (1 + ε))] at this
  have hfac0 : (0 : ℝ) < (n.factorial : ℕ) := by exact_mod_cast n.factorial_pos
  refine det_eq_zero_of_systemAbs_det_le S w hwInf hwFin hN hQ'1.le hfac0 ?_ y
    (fun j k ↦ (hy j).1 k) fun p ↦ ?_
  · -- `Q' ^ (δ / 2) > (n!) ^ d`.
    rw [Real.rpow_neg hQ'0.le, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hQ'0 _)]
    have hQ'δ : ((n ^ n : ℕ) : ℝ) ^ d ≤ Q' ^ (δ / 2) := by
      calc ((n ^ n : ℕ) : ℝ) ^ d = ((n : ℝ) ^ (2 * n / δ)) ^ ((d : ℝ) * (δ / 2)) := by
            have : 2 * (n : ℝ) / δ * (d * (δ / 2)) = ((n * d : ℕ) : ℝ) := by
              push_cast; field_simp
            rw [← Real.rpow_mul hn0.le, this, Real.rpow_natCast, Nat.cast_pow, ← pow_mul]
        _ ≤ Q ^ ((d : ℝ) * (δ / 2)) := Real.rpow_le_rpow (by positivity) hQ (by positivity)
        _ = Q' ^ (δ / 2) := by rw [hQ', ← Real.rpow_mul hQ0.le]
    rcases eq_or_lt_of_le (show 1 ≤ n from hn1) with h1 | h2
    · rw [← h1, Nat.factorial_one, Nat.cast_one, one_pow]
      exact Real.one_lt_rpow hQ'1 (by positivity)
    · have hlt : ((n.factorial : ℕ) : ℝ) ^ d < ((n ^ n : ℕ) : ℝ) ^ d := by
        exact_mod_cast factorial_pow_lt h2 hd0.ne'
      exact hlt.trans_le hQ'δ
  · exact systemAbs_det_le S w hwFin p (systemMatrix S L y p)
      (r := fun i ↦ C p * Q' ^ (c p i + systemExponent S p * ε))
      (fun i ↦ mul_nonneg (hN.const_pos p).le (Real.rpow_nonneg hQ'0.le _)) fun i j ↦ by
        have := systemValue_le_rpow_of_window (hy j) (hN.const_pos p).le (hN.exponent_le p i)
          hQ'0 one_pos (hlo' j) (hhi' j)
        rwa [Real.one_rpow, mul_one] at this

/-- **The gap principle** (Evertse, Proposition 4.1). Under the normalization (2.4) and for
`Q ≥ n ^ (2 n / δ)`, the solutions of the system whose absolute affine height lies in
`[Q, Q ^ (1 + δ / (2 n)))` lie in a single proper subspace of `Kⁿ`. -/
theorem exists_submodule_ne_top_of_window [Nonempty ι] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v : InfinitePlace K, (w v.1).LiesOver v.1)
    (hwFin : ∀ v ∈ S, (w (FinitePlace.mk v).1).LiesOver (FinitePlace.mk v).1)
    {L : AbsoluteValue K ℝ → ι → Dual F (ι → F)} {C : InfinitePlace K ⊕ S → ℝ}
    {c : InfinitePlace K ⊕ S → ι → ℝ} {H : ℝ} {D R : ℕ} {δ : ℝ}
    (hN : IsNormalizedSystem S w L C c H D R δ) {Q : ℝ}
    (hQ : (Fintype.card ι : ℝ) ^ (2 * Fintype.card ι / δ) ≤ Q) :
    ∃ U : Submodule K (ι → K), U ≠ ⊤ ∧ ∀ x ∈ systemSet S w L C c,
      Q ≤ mulHeightAff x ^ ((finrank ℚ K : ℝ)⁻¹) →
      mulHeightAff x ^ ((finrank ℚ K : ℝ)⁻¹) < Q ^ (1 + δ / (2 * Fintype.card ι)) → x ∈ U := by
  classical
  refine ⟨Submodule.span K {x | x ∈ systemSet S w L C c ∧
    Q ≤ mulHeightAff x ^ ((finrank ℚ K : ℝ)⁻¹) ∧
    mulHeightAff x ^ ((finrank ℚ K : ℝ)⁻¹) < Q ^ (1 + δ / (2 * Fintype.card ι))},
    span_ne_top_of_forall_det_eq_zero fun y hy ↦ det_eq_zero_of_window S w hwInf hwFin hN hQ y
      (fun j ↦ (hy j).1) (fun j ↦ (hy j).2.1) fun j ↦ (hy j).2.2,
    fun x hx hlo hhi ↦ Submodule.subset_span ⟨hx, hlo, hhi⟩⟩

private theorem exists_lt_of_chain {a : ℕ → ℝ} {t : ℝ} :
    ∀ m, a 0 ≤ t → t < a m → ∃ h < m, a h ≤ t ∧ t < a (h + 1)
  | 0, h0, hm => absurd (h0.trans_lt hm) (lt_irrefl _)
  | m + 1, h0, hm => by
    by_cases ht : t < a m
    · obtain ⟨h, hh, h1, h2⟩ := exists_lt_of_chain m h0 ht
      exact ⟨h, by omega, h1, h2⟩
    · exact ⟨m, by omega, not_lt.1 ht, hm⟩

omit [NumberField K] [Fintype ι] in
/-- **A chain of windows**, each covered by finitely many subspaces, covers its union by all of
them: if every point with `a h ≤ ht x < a (h + 1)` lies in a subspace of `T h`, then every point
with `a 0 ≤ ht x < a m` lies in one of the at most `∑_{h < m} #(T h)` subspaces of their union. -/
theorem exists_finset_submodule_of_chain {P : (ι → K) → Prop} {ht : (ι → K) → ℝ} (a : ℕ → ℝ)
    (T : ℕ → Finset (Submodule K (ι → K))) (hT : ∀ h, ∀ U ∈ T h, U ≠ ⊤)
    (hcov : ∀ h x, P x → a h ≤ ht x → ht x < a (h + 1) → ∃ U ∈ T h, x ∈ U) (m : ℕ) :
    ∃ T' : Finset (Submodule K (ι → K)), T'.card ≤ ∑ h ∈ Finset.range m, (T h).card ∧
      (∀ U ∈ T', U ≠ ⊤) ∧ ∀ x, P x → a 0 ≤ ht x → ht x < a m → ∃ U ∈ T', x ∈ U := by
  classical
  refine ⟨(Finset.range m).biUnion T, Finset.card_biUnion_le, fun U hU ↦ ?_,
    fun x hx h0 hm ↦ ?_⟩
  · obtain ⟨h, -, hU⟩ := Finset.mem_biUnion.1 hU
    exact hT h U hU
  · obtain ⟨h, hh, h1, h2⟩ := exists_lt_of_chain m h0 hm
    obtain ⟨U, hU, hxU⟩ := hcov h x hx h1 h2
    exact ⟨U, Finset.mem_biUnion.2 ⟨h, Finset.mem_range.2 hh, hU⟩, hxU⟩

end NumberField

end
end IntervalSource130
