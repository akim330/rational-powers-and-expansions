import Proofs.NumberTheory.SubspaceHeights
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.MvPolynomial
import Mathlib.NumberTheory.Height.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
Standalone adaptation for Lean 4.36.0 of selected proofs from
rwst/Subspace-Theorems at e345643c2531c6902c38d316c3490f5b55b182cc.
Original authors and licenses are indicated at each source boundary.
Changes include regrouping imports and delimiting module scopes.
-/

/-- Lean 4.36 port. The analogue in Mathlib's Height.Basic is private.
Outside the union of the supports of all nonzero coordinates, one
coordinate has value 1 and every coordinate has value at most 1.
This gives the same support conclusion without using private declarations. -/
theorem Height.finiteSupSupport {K ι : Type*} [Field K] [Height.AdmissibleAbsValues K]
    [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    (fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) =>
      ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  let _ : Nonempty ι := ⟨i⟩
  have small (j : {j // x j ≠ 0}) := Height.AdmissibleAbsValues.hasFiniteMulSupport j.property
  refine (Set.finite_iUnion small).subset ?_
  intro v hv
  by_contra out
  have unit (j : ι) (nz : x j ≠ 0) : v.val (x j) = 1 :=
    by_contra fun bad => out (Set.mem_iUnion.mpr
      ⟨⟨j, nz⟩, Function.mem_mulSupport.mpr bad⟩)
  apply Function.mem_mulSupport.mp hv
  change (⨆ j, v.val (x j)) = 1
  refine le_antisymm (ciSup_le fun j => ?_) (Finite.le_ciSup_of_le i (unit i hi).ge)
  by_cases zero : x j = 0
  · simp [zero]
  exact (unit j zero).le

-- Upstream file ArithmeticHeights/Plucker.lean
section Upstream8
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






/-!
# The Plücker point of a subspace

A `k`-dimensional subspace `V` of `ι → K` determines a point of the projective space on
`Set.powersetCard ι k → K`, the tuple of its **Plücker coordinates**: wedge a basis of `V` together
inside `⋀[K]^k (ι → K)` and read the result in the basis that the standard basis of `ι → K`
induces there. A change of basis of `V` multiplies the wedge by a determinant, hence by a unit, so
the point of projective space depends on `V` alone.

This file builds that point and proves it is an embedding of the `k`-dimensional subspaces into
projective space. Layer 3.2 defines the height of a subspace as the height of this point, and
everything the height inherits — Northcott for subspaces above all — rests on the injectivity
proved here.

## Main definitions

* `exteriorPower.plucker k v` for `v : Fin k → (ι → K)`: the coordinate tuple of the wedge
  `v 0 ∧ ⋯ ∧ v (k-1)`, indexed by the `k`-element subsets of `ι`.
* `Submodule.pluckerPoint V hV` for `hV : Module.finrank K V = k`: the induced point of
  `Projectivization K (Set.powersetCard ι k → K)`.

## Main results

* `exteriorPower.plucker_apply`: the Plücker coordinate at `s` is the maximal minor on the columns
  `s` of the matrix whose rows are the `v i`. `exteriorPower.plucker_fin_eq_det` is the top-rank
  case, where the single coordinate is the determinant, and
  `exteriorPower.plucker_one_ofSingleton` the rank-one case, where the coordinates are the
  coordinates of the vector.
* `exteriorPower.plucker_eq_zero_iff`: the coordinate tuple vanishes exactly when the family is
  linearly dependent, so a basis of `V` produces a nonzero tuple.
* `Submodule.pluckerPoint_eq_mk` and `Submodule.pluckerPoint_span_range`: the value of the Plücker
  point on *any* basis of `V`, and on any linearly independent family spanning it. This is the
  basis-independence, stated in the form that is actually used.
  `Submodule.pluckerPoint_span_singleton` is the rank-one case: the Plücker point of a line is the
  point itself.
* `Submodule.pluckerPoint_injective`: distinct subspaces of the same rank have distinct Plücker
  points.

Two lemmas are stated here because Mathlib lacks them and the proofs need them:
`exteriorPower.ιMulti_eq_zero_iff`, that over a field a wedge vanishes exactly on linearly
dependent families, and `linearIndependent_fin1`, the `Fin 1` companion of Mathlib's
`linearIndependent_fin2`.

## Implementation notes

The index type is Mathlib's `Set.powersetCard ι k`, the type of `k`-element finsets of `ι`, because
that is what `Module.Basis.exteriorPower` is indexed by; using it verbatim is what lets
`exteriorPower.plucker_apply` come out of Mathlib's `exteriorPower.ιMultiDual_apply_ιMulti` with no
index bookkeeping of our own. It is also why `[LinearOrder ι]` is a standing hypothesis: an order
on `ι` is needed to say *which* wedge of basis vectors a `k`-element subset names. A different
order changes each coordinate by a sign only, so nothing downstream depends on the choice.

The Plücker point is *not* built by `Projectivization.lift`. There is no projective space to lift
from: the data that varies is a basis of `V`, and bases do not form a projectivization. What takes
its place is `Submodule.pluckerPoint_eq_mk`, which says the value on an arbitrary basis is the
value on the chosen one, and which is the only thing a proof ever needs from well-definedness.
The definition itself picks `Module.finBasisOfFinrankEq`.

Injectivity is proved through the wedge criterion `exteriorPower.ιMulti_snoc_eq_zero_iff`: a vector
lies in the span of a linearly independent family exactly when wedging it on gives `0`. Since the
wedge of a basis of `V` is recovered from the Plücker point up to a nonzero scalar, and scaling
does not change what the criterion detects, the point determines the subspace. The criterion itself
is proved in `ExteriorAlgebra K (ι → K)`, where wedging on is multiplication.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
§2.8.4.

M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*, Springer GTM 201 (2000),
Exercise A.1.11(a)–(b).

This is Layer 3.1 of the `ArithmeticHeights` roadmap.
-/

section

open Module

section LinearIndependent

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- A one-element family is linearly independent exactly when its single vector is nonzero. This
is the `Fin 1` companion of Mathlib's `linearIndependent_fin2`, which Mathlib does not have. -/
theorem linearIndependent_fin1 {f : Fin 1 → V} : LinearIndependent K f ↔ f 0 ≠ 0 :=
  linearIndependent_unique_iff

end LinearIndependent

namespace exteriorPower

/-- `Fin k` has exactly one subset of `k` elements, and its increasing enumeration is the
identity. -/
private lemma ofFinEmbEquiv_symm_fin {k : ℕ} (s : Set.powersetCard (Fin k) k) :
    ⇑(Set.powersetCard.ofFinEmbEquiv.symm s) = (id : Fin k → Fin k) := by
  have hs : (s : Finset (Fin k)) = Finset.univ := Finset.eq_univ_of_card _ (by simp)
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  exact (Finset.orderEmbOfFin_unique _ (fun x ↦ hs ▸ Finset.mem_univ x) strictMono_id).symm

section Field

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] {k : ℕ}

/-- Over a field, the wedge of a linearly independent family is nonzero. -/
theorem ιMulti_ne_zero {v : Fin k → E} (hv : LinearIndependent K v) : ιMulti K k v ≠ 0 := by
  have h := (ιMulti_family_linearIndependent_field k hv).ne_zero
    (⟨Finset.univ, by simp⟩ : Set.powersetCard (Fin k) k)
  rwa [ιMulti_family, ofFinEmbEquiv_symm_fin, Function.comp_id] at h

/-- Over a field, a wedge of `k` vectors vanishes exactly when they are linearly dependent. -/
theorem ιMulti_eq_zero_iff (v : Fin k → E) : ιMulti K k v = 0 ↔ ¬ LinearIndependent K v :=
  ⟨fun h hv ↦ ιMulti_ne_zero hv h, AlternatingMap.map_linearDependent _ v⟩

/-- **The wedge criterion for membership in a span.** A vector lies in the span of a linearly
independent family exactly when wedging it onto that family gives `0`. -/
theorem ιMulti_snoc_eq_zero_iff {v : Fin k → E} (hv : LinearIndependent K v) (x : E) :
    ιMulti K (k + 1) (Fin.snoc v x) = 0 ↔ x ∈ Submodule.span K (Set.range v) := by
  rw [ιMulti_eq_zero_iff, linearIndependent_finSnoc]
  simp [hv]

end Field

section Snoc

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {k : ℕ}

/-- **Wedging a vector onto a wedge is multiplication in the exterior algebra.** -/
theorem coe_ιMulti_snoc (v : Fin k → M) (x : M) :
    ((ιMulti R (k + 1) (Fin.snoc v x) : ⋀[R]^(k + 1) M) : ExteriorAlgebra R M)
      = (ιMulti R k v : ExteriorAlgebra R M) * ExteriorAlgebra.ι R x := by
  have hap : Fin.append v ![x] = Fin.snoc v x := by
    rw [Fin.append_right_eq_snoc]
    simp
  rw [ιMulti_apply_coe, ιMulti_apply_coe, ← hap, ← ExteriorAlgebra.ιMulti_mul_ιMulti]
  simp [ExteriorAlgebra.ιMulti_apply]

/-- The wedge criterion sees a wedge only up to a scalar: proportional wedges give proportional
results when a further vector is wedged on. -/
theorem ιMulti_snoc_smul {c : R} {v w : Fin k → M} (h : ιMulti R k v = c • ιMulti R k w) (x : M) :
    ιMulti R (k + 1) (Fin.snoc v x) = c • ιMulti R (k + 1) (Fin.snoc w x) := by
  apply Subtype.val_injective
  rw [coe_ιMulti_snoc, SetLike.val_smul, coe_ιMulti_snoc, h, SetLike.val_smul, smul_mul_assoc]

end Snoc

section Plucker

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The **Plücker coordinates** of a family `v : Fin k → (ι → R)`: the coordinate tuple of the
wedge `v 0 ∧ ⋯ ∧ v (k-1)` in the basis of `⋀[R]^k (ι → R)` induced by the standard basis of
`ι → R`, indexed by the `k`-element subsets of `ι`. -/
noncomputable def plucker (k : ℕ) (v : Fin k → (ι → R)) : Set.powersetCard ι k → R :=
  ((Pi.basisFun R ι).exteriorPower k).equivFun (ιMulti R k v)

/-- **The Plücker coordinates are the maximal minors.** The coordinate at a `k`-element subset `s`
of `ι` is the determinant of the `k × k` matrix cut out of the rows `v` by the columns `s`, the
columns taken in the order of `ι`. -/
theorem plucker_apply (k : ℕ) (v : Fin k → (ι → R)) (s : Set.powersetCard ι k) :
    plucker k v s = (Matrix.of fun i j ↦ v i (Set.powersetCard.ofFinEmbEquiv.symm s j)).det := by
  rw [plucker, Basis.equivFun_apply, basis_repr_apply, ιMultiDual_apply_ιMulti]
  simp

/-- **The Plücker coordinates commute with a ring homomorphism.** They are determinants, so this
is `RingHom.map_det`; it is what carries the Plücker point of a subspace along a base change. -/
theorem plucker_comp_ringHom {S : Type*} [CommRing S] (f : R →+* S) (k : ℕ)
    (v : Fin k → (ι → R)) :
    plucker k (fun l ↦ f ∘ v l) = f ∘ plucker k v := by
  funext s
  rw [Function.comp_apply, plucker_apply, plucker_apply, RingHom.map_det]
  rfl

/-- The empty wedge: in rank `0` there is one Plücker coordinate and it is `1`. -/
@[simp] theorem plucker_zero (v : Fin 0 → (ι → R)) : plucker 0 v = 1 := by
  funext s
  rw [plucker_apply, Matrix.det_fin_zero, Pi.one_apply]

/-- In rank `1` the Plücker coordinate at the singleton `{i}` is the `i`-th coordinate: the
Plücker embedding extends the identity on points. -/
theorem plucker_one_ofSingleton (x : ι → R) (i : ι) :
    plucker 1 ![x] (Set.powersetCard.ofSingleton i) = x i := by
  rw [plucker_apply, Matrix.det_fin_one]
  simp [Set.powersetCard.ofSingleton, Set.powersetCard.ofFinEmbEquiv_symm_apply]

/-- In rank `1` the Plücker coordinates are the coordinates, re-indexed along
`Set.powersetCard.ofSingleton`. -/
theorem plucker_one_comp (x : ι → R) : plucker 1 ![x] ∘ Set.powersetCard.ofSingleton = x :=
  funext (plucker_one_ofSingleton x)

/-- In top rank there is one Plücker coordinate and it is the determinant. -/
theorem plucker_fin_eq_det {n : ℕ} (v : Fin n → (Fin n → R)) (s : Set.powersetCard (Fin n) n) :
    plucker n v s = (Matrix.of v).det := by
  rw [plucker_apply, ofFinEmbEquiv_symm_fin]
  rfl

/-- The Plücker coordinates determine the wedge: proportionality of the coordinate tuples is
proportionality of the wedges. -/
theorem plucker_eq_smul_iff (k : ℕ) (c : R) (v w : Fin k → (ι → R)) :
    plucker k v = c • plucker k w ↔ ιMulti R k v = c • ιMulti R k w := by
  rw [plucker, plucker, ← map_smul]
  exact (LinearEquiv.injective _).eq_iff

/-- **Scaling the vectors scales the Plücker coordinates by the product of the scalars.** The
Plücker coordinates are a multilinear function of the family, so rescaling each vector multiplies
every coordinate by the product of the scalars — the statement that a determinant is multilinear
in its rows, read on the maximal minors at once. -/
theorem plucker_smul (k : ℕ) (c : Fin k → R) (v : Fin k → (ι → R))
    (s : Set.powersetCard ι k) :
    plucker k (fun i ↦ c i • v i) s = (∏ i, c i) * plucker k v s := by
  rw [plucker, plucker,
    show ((ιMulti R k) fun i ↦ c i • v i) = (∏ i, c i) • (ιMulti R k) v from
      MultilinearMap.map_smul_univ (ιMulti R k).toMultilinearMap c v]
  simp

variable {K : Type*} [Field K] {k : ℕ} {v : Fin k → (ι → K)}

/-- Over a field, the Plücker coordinates of a family vanish exactly when it is linearly
dependent. -/
theorem plucker_eq_zero_iff (k : ℕ) (v : Fin k → (ι → K)) :
    plucker k v = 0 ↔ ¬ LinearIndependent K v := by
  rw [← ιMulti_eq_zero_iff (K := K) v, plucker,
    map_eq_zero_iff _ (LinearEquiv.injective _)]

/-- Over a field, the Plücker coordinates of a linearly independent family are not all zero. -/
theorem plucker_ne_zero (hv : LinearIndependent K v) : plucker k v ≠ 0 :=
  fun h ↦ (plucker_eq_zero_iff k v).1 h hv

/-- The Plücker coordinates of a nonzero vector, read as a one-element family, are not all zero. -/
theorem plucker_one_ne_zero {x : ι → K} (hx : x ≠ 0) : plucker 1 ![x] ≠ 0 :=
  plucker_ne_zero (linearIndependent_fin1.2 (by simpa using hx))

end Plucker

end exteriorPower

namespace Submodule

open exteriorPower

section Basis

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {κ : Type*}
  {V : Submodule R M}

/-- The family of vectors of `M` underlying a basis of a submodule is linearly independent. -/
theorem linearIndependent_coe_basis (b : Basis κ R V) : LinearIndependent R fun i ↦ ((b i : M)) :=
  b.linearIndependent.map' V.subtype V.ker_subtype

/-- The span of the vectors underlying a basis of a submodule is that submodule. -/
theorem span_range_coe_basis (b : Basis κ R V) :
    Submodule.span R (Set.range fun i ↦ ((b i : M))) = V := by
  rw [show (fun i ↦ ((b i : M))) = V.subtype ∘ ⇑b from rfl, Set.range_comp, ← Submodule.map_span,
    b.span_eq, Submodule.map_top, Submodule.range_subtype]

end Basis

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}
  {V : Submodule K (ι → K)}

/-- Two bases of the same `k`-dimensional subspace have proportional Plücker coordinates: the
scalar is the determinant of the change-of-basis matrix, and in particular a unit. -/
private lemma exists_plucker_eq_smul (hV : finrank K V = k) (b b' : Basis (Fin k) K V) :
    ∃ c : K, plucker k (fun i ↦ ((b' i : ι → K))) = c • plucker k fun i ↦ ((b i : ι → K)) := by
  have h1 : finrank K (⋀[K]^k V) = 1 := by rw [exteriorPower.finrank_eq, hV, Nat.choose_self]
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (ιMulti K k ⇑b)
    (ιMulti_ne_zero b.linearIndependent)).1 h1 (ιMulti K k ⇑b')
  refine ⟨c, (plucker_eq_smul_iff ..).2 ?_⟩
  have := congrArg (exteriorPower.map k V.subtype) hc
  rwa [map_smul, map_apply_ιMulti, map_apply_ιMulti, eq_comm] at this

/-- **The Plücker point of a `k`-dimensional subspace of `ι → K`** (Bombieri–Gubler 2.8.4;
Hindry–Silverman, Exercise A.1.11(a)–(b)): the point of projective space on the `k`-element subsets
of `ι` given by the Plücker coordinates of any basis of `V`. It does not depend on the basis; see
`Submodule.pluckerPoint_eq_mk`. -/
noncomputable def pluckerPoint (V : Submodule K (ι → K)) (hV : finrank K V = k) :
    Projectivization K (Set.powersetCard ι k → K) :=
  Projectivization.mk K (plucker k fun i ↦ (((finBasisOfFinrankEq K V hV) i : ι → K)))
    (plucker_ne_zero (linearIndependent_coe_basis _))

/-- **The Plücker point is computed by every basis, not only by the chosen one.** -/
theorem pluckerPoint_eq_mk (hV : finrank K V = k) (b : Basis (Fin k) K V)
    (hb : plucker k (fun i ↦ ((b i : ι → K))) ≠ 0) :
    pluckerPoint V hV = Projectivization.mk K (plucker k fun i ↦ ((b i : ι → K))) hb := by
  obtain ⟨c, hc⟩ := exists_plucker_eq_smul hV b (finBasisOfFinrankEq K V hV)
  refine ((Projectivization.mk_eq_mk_iff' K _ _ _ hb).2 ⟨c, hc.symm⟩)

/-- **The Plücker point of a span.** For a linearly independent family, the Plücker point of the
subspace it spans is the point defined by its Plücker coordinates. -/
theorem pluckerPoint_span_range {v : Fin k → (ι → K)} (hv : LinearIndependent K v)
    (hV : finrank K (Submodule.span K (Set.range v)) = k) :
    pluckerPoint (Submodule.span K (Set.range v)) hV =
      Projectivization.mk K (plucker k v) (plucker_ne_zero hv) := by
  have hfun : (fun i ↦ ((Basis.span hv i : ι → K))) = v :=
    funext fun i ↦ congrArg Subtype.val (Basis.span_apply hv i)
  rw [pluckerPoint_eq_mk hV (Basis.span hv) (by rw [hfun]; exact plucker_ne_zero hv)]
  simp only [hfun]

/-- Equal subspaces have equal Plücker points, whatever rank proofs they are given. -/
theorem pluckerPoint_congr {V W : Submodule K (ι → K)} (h : V = W) (hV : finrank K V = k)
    (hW : finrank K W = k) : pluckerPoint V hV = pluckerPoint W hW := by
  subst h
  rfl

/-- **The Plücker point of a line is the point itself**, re-indexed along
`Set.powersetCard.ofSingleton` (`exteriorPower.plucker_one_comp`). This is the compatibility that
makes Layer 3.2's height of a subspace agree with Mathlib's height of a point on a line. -/
theorem pluckerPoint_span_singleton {x : ι → K} (hx : x ≠ 0)
    (hV : finrank K (Submodule.span K {x}) = 1) :
    pluckerPoint (Submodule.span K {x}) hV =
      Projectivization.mk K (plucker 1 ![x]) (plucker_one_ne_zero hx) := by
  have hr : Submodule.span K (Set.range ![x]) = Submodule.span K {x} := by simp
  have hV' : finrank K (Submodule.span K (Set.range ![x])) = 1 := by rw [hr]; exact hV
  rw [← pluckerPoint_congr hr hV' hV]
  exact pluckerPoint_span_range (linearIndependent_fin1.2 (by simpa using hx)) hV'

/-- **The Plücker map is an embedding** (Hindry–Silverman, Exercise A.1.11(b)): distinct subspaces
of the same rank have distinct Plücker points. This is what Layer 3.7 turns into Northcott for
subspaces. -/
theorem pluckerPoint_injective (k : ℕ) :
    Function.Injective fun V : {V : Submodule K (ι → K) // finrank K V = k} ↦
      pluckerPoint V.1 V.2 := by
  rintro ⟨V, hV⟩ ⟨W, hW⟩ h
  set v : Fin k → (ι → K) := fun i ↦ (((finBasisOfFinrankEq K V hV) i : ι → K)) with hvdef
  set w : Fin k → (ι → K) := fun i ↦ (((finBasisOfFinrankEq K W hW) i : ι → K)) with hwdef
  have hv : LinearIndependent K v := linearIndependent_coe_basis _
  have hw : LinearIndependent K w := linearIndependent_coe_basis _
  simp only [pluckerPoint, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨c, hc⟩ := h
  have hcw : ιMulti K k v = c • ιMulti K k w := (plucker_eq_smul_iff ..).1 hc.symm
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact ιMulti_ne_zero hv (by simpa using hcw)
  have hVs : V = Submodule.span K (Set.range v) := (span_range_coe_basis _).symm
  have hWs : W = Submodule.span K (Set.range w) := (span_range_coe_basis _).symm
  refine Subtype.ext ?_
  change V = W
  rw [hVs, hWs]
  refine Submodule.ext fun x ↦ ?_
  rw [← ιMulti_snoc_eq_zero_iff hv, ← ιMulti_snoc_eq_zero_iff hw, ιMulti_snoc_smul hcw x,
    smul_eq_zero, or_iff_right hc0]

end Submodule

section Examples

open Submodule exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The Plücker point of the zero subspace is the point of the constant tuple `1`: the empty wedge
is `1`, and in rank `0` there is a single Plücker coordinate. -/
example (hV : finrank K (⊥ : Submodule K (ι → K)) = 0) :
    pluckerPoint (⊥ : Submodule K (ι → K)) hV =
      Projectivization.mk K 1 fun h ↦ one_ne_zero (congrFun h ⟨∅, by simp⟩) := by
  simp [pluckerPoint]

/-- On a line the Plücker coordinates are the coordinates of the point. -/
example : plucker 1 ![(![1, 3] : Fin 2 → ℚ)] (Set.powersetCard.ofSingleton 0) = 1 ∧
    plucker 1 ![(![1, 3] : Fin 2 → ℚ)] (Set.powersetCard.ofSingleton 1) = 3 := by
  constructor <;> rw [plucker_one_ofSingleton] <;> norm_num

/-- In top rank the single Plücker coordinate is the determinant. -/
example : plucker 2 ![(![1, 2] : Fin 2 → ℚ), ![3, 4]] ⟨Finset.univ, by simp⟩ = -2 := by
  rw [plucker_fin_eq_det, Matrix.det_fin_two_of]
  norm_num

end Examples

end
end Upstream8

-- Upstream file ArithmeticHeights/Subspace.lean
section Upstream9
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# The height of a linear subspace

Schmidt's height of a subspace `V : Submodule K (ι → K)`: the height of its Plücker point
`Submodule.pluckerPoint`, a point of `Projectivization K (Set.powersetCard ι k → K)`, in each of
the three normalizations the roadmap carries — Mathlib's sup-norm height, the Arakelov height of
Layer 0.1, and the absolute height of Layer 0.4 — with the logarithmic form of each alongside.

The definition is Bombieri–Gubler 2.8.4 and Schmidt 1967, §1. What makes it the right definition
is `Submodule.mulHeight_span_singleton`: the height of a line is the projective height of the
point that spans it.

## Main definitions

* `Submodule.mulHeight`, `Submodule.logHeight`: the height of a subspace of `ι → K`, over any
  field with `Height.AdmissibleAbsValues`.
* `Submodule.arakelovMulHeight`, `Submodule.arakelovLogHeight`: the ℓ²-at-infinity variant, over a
  number field.
* `Submodule.absMulHeight`, `Submodule.absLogHeight`: the absolute variant, over a field of
  algebraic numbers.

## Main results

* `Submodule.mulHeight_span_singleton`: `Submodule.mulHeight (span K {x}) = Height.mulHeight x`
  for `x ≠ 0`, and the same for the other three heights. This is the compatibility that fixes the
  definition; it is `exteriorPower.plucker_one_comp` of Layer 3.1 read through
  `Height.mulHeight_comp_equiv`.
* `Submodule.mulHeight_span_range`: the height of the span of a linearly independent family is
  the height of its tuple of Plücker coordinates, which by `exteriorPower.plucker_apply` is its
  tuple of maximal minors. This is the form the matrix dictionary of 3.3 consumes.
* `Submodule.mulHeight_bot` and `Submodule.mulHeight_top`: the two degenerate ranks, where the
  exterior power is a line, have height `1`.
* `Submodule.one_le_mulHeight`, and positivity and nonnegativity beside it.
* `Submodule.mulHeight_eq_mulHeight_pluckerPoint`: the definition, re-typed along any proof that
  the rank of `V` is `k`. Every proof enters through this rather than through the definition.
* `Submodule.absMulHeight_eq`: over a number field the absolute height of a subspace is the
  relative one normalized by the degree, as it is for tuples and for projective points.
* `Submodule.mulHeight_le_arakelovMulHeight`: the height of a subspace is at most its Arakelov
  height, the comparison of Layer 0.2 read at the Plücker point.

`Set.powersetCard.subsingleton_iff` and `Projectivization.mulHeight_eq_one_of_subsingleton` are
stated here because Mathlib has neither, although both are about Mathlib's own objects — the first
sits beside `Set.powersetCard.nontrivial_iff`, the second beside
`Projectivization.mulHeight`. They belong upstream rather than in this library.

## Implementation notes

The rank is not a parameter of the definition. `Submodule.mulHeight V` is
`Projectivization.mulHeight (V.pluckerPoint rfl)`, taking `k := Module.finrank K V`, so it is a
total function of `V` alone: `Submodule.mulHeight (V ⊓ W)` is well formed without producing a rank
for `V ⊓ W` first, which is what the submodularity of 3.6 needs.
`Submodule.mulHeight_eq_mulHeight_pluckerPoint` re-types it along an arbitrary
`hV : Module.finrank K V = k` — by `subst`, since `k` is a variable — and that lemma, not the
definition, is what every proof below uses.

Both degenerate cases are one argument, and neither is a computation of Plücker coordinates: for
`Module.finrank K V = 0` and for `Module.finrank K V = Fintype.card ι` the index type
`Set.powersetCard ι (Module.finrank K V)` is a subsingleton — only `∅`, only `Finset.univ` — so
every tuple over it has height `1` by the product formula. In particular `mulHeight ⊤ = 1` does
not go through `exteriorPower.plucker_fin_eq_det`, which is stated for `ι = Fin n`.

The four height families are separate sections rather than one definition parametrized by a
height, because their hypotheses differ: `Height.AdmissibleAbsValues K` for the first,
`NumberField K` for the Arakelov height, and `CharZero K` with `Algebra.IsAlgebraic ℚ K` for the
absolute one. As the roadmap's convention records, the duplication is in the statements only.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
2.8.4 for the height of a subspace and Definition 2.8.11 for its Arakelov normalization; their
`h(V)` and `h_Ar(V)` are absolute, ours relative, as everywhere in this development.
W. M. Schmidt, "On heights of algebraic subspaces and diophantine approximations", *Annals of
Mathematics* **85** (1967), 430–472, §1, where the height of a subspace is defined through its
Grassmann coordinates for the first time.

This is Layer 3.2 of the `ArithmeticHeights` roadmap.
-/

section

open Module

/-!
### Two lemmas that belong upstream

`Set.powersetCard.nontrivial_iff` is in Mathlib; its negation is not, and it is what makes the two
degenerate ranks of a subspace height degenerate. Mathlib's `Projectivization.mulHeight` has no
subsingleton lemma either, although the tuple-level `Height.mulHeight_eq_one_of_subsingleton` is
there.
-/

namespace Set.powersetCard

/-- A type of `n`-element subsets is a subsingleton exactly when there is at most one such subset:
`n = 0`, when only `∅` qualifies, or `n` at least the cardinality, when only `Finset.univ` does.
This is the negation of `Set.powersetCard.nontrivial_iff`. -/
theorem subsingleton_iff {α : Type*} [Finite α] {n : ℕ} :
    Subsingleton (Set.powersetCard α n) ↔ n = 0 ∨ Nat.card α ≤ n := by
  rw [← not_nontrivial_iff_subsingleton, nontrivial_iff]
  omega

end Set.powersetCard

namespace Projectivization

variable {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*} [Finite ι]

/-- On a subsingleton index type every point of projective space has height `1`; the projective
form of `Height.mulHeight_eq_one_of_subsingleton`. -/
@[simp]
theorem mulHeight_eq_one_of_subsingleton [Subsingleton ι] (x : Projectivization K (ι → K)) :
    mulHeight x = 1 := by
  rw [← x.mk_rep, mulHeight_mk]
  exact Height.mulHeight_eq_one_of_subsingleton _

@[simp]
theorem logHeight_eq_zero_of_subsingleton [Subsingleton ι] (x : Projectivization K (ι → K)) :
    logHeight x = 0 := by
  simp [logHeight_eq_log_mulHeight]

end Projectivization

namespace Submodule

open exteriorPower

section Degenerate

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {V : Submodule K (ι → K)}

/-- The index type of the Plücker coordinates collapses to a point exactly in the two degenerate
ranks. Every `= 1` statement below is this lemma followed by the product formula. -/
private lemma subsingleton_powersetCard_finrank
    (h : finrank K V = 0 ∨ Fintype.card ι ≤ finrank K V) :
    Subsingleton (Set.powersetCard ι (finrank K V)) :=
  Set.powersetCard.subsingleton_iff.2 (by rwa [Nat.card_eq_fintype_card])

end Degenerate

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}
  {V : Submodule K (ι → K)}

/-!
### The height of a subspace
-/

section Relative

variable [Height.AdmissibleAbsValues K]

/-- **The multiplicative height of a linear subspace of `ι → K`**: the projective height of its
Plücker point, following Schmidt. The rank is read off `V` rather than supplied, so this is a
total function of `V`. -/
noncomputable def mulHeight (V : Submodule K (ι → K)) : ℝ :=
  Projectivization.mulHeight (V.pluckerPoint rfl)

/-- **The logarithmic height of a linear subspace of `ι → K`.** -/
noncomputable def logHeight (V : Submodule K (ι → K)) : ℝ :=
  Projectivization.logHeight (V.pluckerPoint rfl)

/-- The definition, re-typed along an arbitrary proof that `V` has rank `k`. Every proof enters
through this. -/
theorem mulHeight_eq_mulHeight_pluckerPoint (hV : finrank K V = k) :
    V.mulHeight = Projectivization.mulHeight (V.pluckerPoint hV) := by
  subst hV
  rfl

/-- The logarithmic form of `Submodule.mulHeight_eq_mulHeight_pluckerPoint`. -/
theorem logHeight_eq_logHeight_pluckerPoint (hV : finrank K V = k) :
    V.logHeight = Projectivization.logHeight (V.pluckerPoint hV) := by
  subst hV
  rfl

theorem logHeight_eq_log_mulHeight (V : Submodule K (ι → K)) :
    V.logHeight = Real.log V.mulHeight :=
  Projectivization.logHeight_eq_log_mulHeight _

/-- The height of a subspace is at least `1`. -/
theorem one_le_mulHeight (V : Submodule K (ι → K)) : 1 ≤ V.mulHeight :=
  Projectivization.one_le_mulHeight _

theorem mulHeight_pos (V : Submodule K (ι → K)) : 0 < V.mulHeight :=
  Projectivization.mulHeight_pos _

theorem mulHeight_ne_zero (V : Submodule K (ι → K)) : V.mulHeight ≠ 0 :=
  Projectivization.mulHeight_ne_zero _

theorem logHeight_nonneg (V : Submodule K (ι → K)) : 0 ≤ V.logHeight :=
  Projectivization.logHeight_nonneg _

/-- The zero subspace has height `1`: its exterior power is the line spanned by the empty wedge,
whose single coordinate is indexed by `∅`. -/
@[simp]
theorem mulHeight_bot : (⊥ : Submodule K (ι → K)).mulHeight = 1 :=
  have := subsingleton_powersetCard_finrank (.inl (finrank_bot K (ι → K)))
  Projectivization.mulHeight_eq_one_of_subsingleton _

@[simp]
theorem logHeight_bot : (⊥ : Submodule K (ι → K)).logHeight = 0 := by
  rw [logHeight_eq_log_mulHeight, mulHeight_bot, Real.log_one]

/-- The whole space has height `1`: its exterior power is the line spanned by the wedge of the
standard basis, whose single coordinate is indexed by `Finset.univ`. -/
@[simp]
theorem mulHeight_top : (⊤ : Submodule K (ι → K)).mulHeight = 1 :=
  have := subsingleton_powersetCard_finrank (V := (⊤ : Submodule K (ι → K)))
    (.inr (by rw [finrank_top, finrank_fintype_fun_eq_card]))
  Projectivization.mulHeight_eq_one_of_subsingleton _

@[simp]
theorem logHeight_top : (⊤ : Submodule K (ι → K)).logHeight = 0 := by
  rw [logHeight_eq_log_mulHeight, mulHeight_top, Real.log_one]

/-- **The height of a line is the projective height of a point spanning it.** This is the
compatibility that makes the Plücker point the right carrier of the definition: in rank one the
coordinates are the coordinates of the vector itself, re-indexed along
`Set.powersetCard.ofSingleton`. -/
theorem mulHeight_span_singleton {x : ι → K} (hx : x ≠ 0) :
    (span K {x}).mulHeight = Height.mulHeight x := by
  have hV : finrank K (span K {x} : Submodule K (ι → K)) = 1 := finrank_span_singleton hx
  rw [mulHeight_eq_mulHeight_pluckerPoint hV, pluckerPoint_span_singleton hx hV,
    Projectivization.mulHeight_mk,
    ← Height.mulHeight_comp_equiv Set.powersetCard.ofSingleton (plucker 1 ![x]), plucker_one_comp]

/-- The logarithmic form of `Submodule.mulHeight_span_singleton`. -/
theorem logHeight_span_singleton {x : ι → K} (hx : x ≠ 0) :
    (span K {x}).logHeight = Height.logHeight x := by
  rw [logHeight_eq_log_mulHeight, mulHeight_span_singleton hx,
    Height.logHeight_eq_log_mulHeight]

/-- **The height of the span of a linearly independent family is the height of its tuple of
Plücker coordinates** — by `exteriorPower.plucker_apply`, of its tuple of maximal minors. This is
the form the matrix dictionary of 3.3 consumes. -/
theorem mulHeight_span_range {v : Fin k → (ι → K)} (hv : LinearIndependent K v) :
    (span K (Set.range v)).mulHeight = Height.mulHeight (plucker k v) := by
  have hV : finrank K (span K (Set.range v)) = k :=
    (finrank_span_eq_card hv).trans (Fintype.card_fin k)
  rw [mulHeight_eq_mulHeight_pluckerPoint hV, pluckerPoint_span_range hv hV,
    Projectivization.mulHeight_mk]

/-- The logarithmic form of `Submodule.mulHeight_span_range`. -/
theorem logHeight_span_range {v : Fin k → (ι → K)} (hv : LinearIndependent K v) :
    (span K (Set.range v)).logHeight = Height.logHeight (plucker k v) := by
  rw [logHeight_eq_log_mulHeight, mulHeight_span_range hv, Height.logHeight_eq_log_mulHeight]

end Relative

/-!
### The Arakelov height of a subspace

The same definition with the ℓ² norm at the archimedean places, which is the normalization the
Siegel-lemma literature states its constants in.
-/

section Arakelov

variable [NumberField K]

/-- **The multiplicative Arakelov height of a linear subspace of `ι → K`**, `H_Ar(V)` of
Bombieri–Gubler 2.8.11. -/
noncomputable def arakelovMulHeight (V : Submodule K (ι → K)) : ℝ :=
  Projectivization.arakelovMulHeight (V.pluckerPoint rfl)

/-- **The logarithmic Arakelov height of a linear subspace of `ι → K`.** -/
noncomputable def arakelovLogHeight (V : Submodule K (ι → K)) : ℝ :=
  Projectivization.arakelovLogHeight (V.pluckerPoint rfl)

theorem arakelovMulHeight_eq_arakelovMulHeight_pluckerPoint (hV : finrank K V = k) :
    V.arakelovMulHeight = Projectivization.arakelovMulHeight (V.pluckerPoint hV) := by
  subst hV
  rfl

theorem arakelovLogHeight_eq_arakelovLogHeight_pluckerPoint (hV : finrank K V = k) :
    V.arakelovLogHeight = Projectivization.arakelovLogHeight (V.pluckerPoint hV) := by
  subst hV
  rfl

theorem arakelovLogHeight_eq_log_arakelovMulHeight (V : Submodule K (ι → K)) :
    V.arakelovLogHeight = Real.log V.arakelovMulHeight :=
  Projectivization.arakelovLogHeight_eq_log_arakelovMulHeight _

theorem one_le_arakelovMulHeight (V : Submodule K (ι → K)) : 1 ≤ V.arakelovMulHeight :=
  Projectivization.one_le_arakelovMulHeight _

theorem arakelovMulHeight_pos (V : Submodule K (ι → K)) : 0 < V.arakelovMulHeight :=
  Projectivization.arakelovMulHeight_pos _

theorem arakelovMulHeight_ne_zero (V : Submodule K (ι → K)) : V.arakelovMulHeight ≠ 0 :=
  Projectivization.arakelovMulHeight_ne_zero _

theorem arakelovLogHeight_nonneg (V : Submodule K (ι → K)) : 0 ≤ V.arakelovLogHeight :=
  Projectivization.arakelovLogHeight_nonneg _

@[simp]
theorem arakelovMulHeight_bot : (⊥ : Submodule K (ι → K)).arakelovMulHeight = 1 :=
  have := subsingleton_powersetCard_finrank (.inl (finrank_bot K (ι → K)))
  Projectivization.arakelovMulHeight_eq_one_of_subsingleton _

@[simp]
theorem arakelovLogHeight_bot : (⊥ : Submodule K (ι → K)).arakelovLogHeight = 0 := by
  rw [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovMulHeight_bot, Real.log_one]

@[simp]
theorem arakelovMulHeight_top : (⊤ : Submodule K (ι → K)).arakelovMulHeight = 1 :=
  have := subsingleton_powersetCard_finrank (V := (⊤ : Submodule K (ι → K)))
    (.inr (by rw [finrank_top, finrank_fintype_fun_eq_card]))
  Projectivization.arakelovMulHeight_eq_one_of_subsingleton _

@[simp]
theorem arakelovLogHeight_top : (⊤ : Submodule K (ι → K)).arakelovLogHeight = 0 := by
  rw [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovMulHeight_top, Real.log_one]

/-- **The Arakelov height of a line is the projective Arakelov height of a point spanning it.** -/
theorem arakelovMulHeight_span_singleton {x : ι → K} (hx : x ≠ 0) :
    (span K {x}).arakelovMulHeight = NumberField.arakelovMulHeight x := by
  have hV : finrank K (span K {x} : Submodule K (ι → K)) = 1 := finrank_span_singleton hx
  rw [arakelovMulHeight_eq_arakelovMulHeight_pluckerPoint hV, pluckerPoint_span_singleton hx hV,
    Projectivization.arakelovMulHeight_mk,
    ← NumberField.arakelovMulHeight_comp_equiv Set.powersetCard.ofSingleton (plucker 1 ![x]),
    plucker_one_comp]

/-- The logarithmic form of `Submodule.arakelovMulHeight_span_singleton`. -/
theorem arakelovLogHeight_span_singleton {x : ι → K} (hx : x ≠ 0) :
    (span K {x}).arakelovLogHeight = NumberField.arakelovLogHeight x := by
  rw [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovMulHeight_span_singleton hx,
    NumberField.arakelovLogHeight_eq_log_arakelovMulHeight]

/-- **The Arakelov height of the span of a linearly independent family is the Arakelov height of
its tuple of maximal minors.** -/
theorem arakelovMulHeight_span_range {v : Fin k → (ι → K)} (hv : LinearIndependent K v) :
    (span K (Set.range v)).arakelovMulHeight = NumberField.arakelovMulHeight (plucker k v) := by
  have hV : finrank K (span K (Set.range v)) = k :=
    (finrank_span_eq_card hv).trans (Fintype.card_fin k)
  rw [arakelovMulHeight_eq_arakelovMulHeight_pluckerPoint hV, pluckerPoint_span_range hv hV,
    Projectivization.arakelovMulHeight_mk]

/-- The logarithmic form of `Submodule.arakelovMulHeight_span_range`. -/
theorem arakelovLogHeight_span_range {v : Fin k → (ι → K)} (hv : LinearIndependent K v) :
    (span K (Set.range v)).arakelovLogHeight = NumberField.arakelovLogHeight (plucker k v) := by
  rw [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovMulHeight_span_range hv,
    NumberField.arakelovLogHeight_eq_log_arakelovMulHeight]

/-- **The height of a subspace is at most its Arakelov height**, with no constant: the two
normalizations differ only at the archimedean places, where `‖·‖_∞ ≤ ‖·‖_2`. This is
`Projectivization.mulHeight_le_arakelovMulHeight` at the Plücker point, and it is what carries
Northcott for subspaces (3.7) from one normalization to the other.

The reverse bound is not stated: it carries the constant
`(Fintype.card ι).choose (finrank K V) ^ (Height.totalWeight K / 2)`, the number of Plücker
coordinates rather than the dimension of the ambient space, and nothing below needs it. -/
theorem mulHeight_le_arakelovMulHeight (V : Submodule K (ι → K)) :
    V.mulHeight ≤ V.arakelovMulHeight := by
  rw [mulHeight_eq_mulHeight_pluckerPoint (k := finrank K V) rfl,
    arakelovMulHeight_eq_arakelovMulHeight_pluckerPoint (k := finrank K V) rfl]
  exact Projectivization.mulHeight_le_arakelovMulHeight _

/-- The logarithmic form of `Submodule.mulHeight_le_arakelovMulHeight`. -/
theorem logHeight_le_arakelovLogHeight (V : Submodule K (ι → K)) :
    V.logHeight ≤ V.arakelovLogHeight := by
  rw [logHeight_eq_log_mulHeight, arakelovLogHeight_eq_log_arakelovMulHeight]
  exact Real.log_le_log (mulHeight_pos V) (mulHeight_le_arakelovMulHeight V)

end Arakelov

/-!
### The absolute height of a subspace

The variant that does not depend on the field the subspace is written over; it is the one the
literature's `h(V)` is, and one of the six Northcott statements of 3.7.
-/

section Absolute

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

/-- **The absolute multiplicative height of a linear subspace of `ι → K`**, `h(V)` of
Bombieri–Gubler 2.8.4. -/
noncomputable def absMulHeight (V : Submodule K (ι → K)) : ℝ :=
  Projectivization.absMulHeight (V.pluckerPoint rfl)

/-- **The absolute logarithmic height of a linear subspace of `ι → K`.** -/
noncomputable def absLogHeight (V : Submodule K (ι → K)) : ℝ :=
  Projectivization.absLogHeight (V.pluckerPoint rfl)

theorem absMulHeight_eq_absMulHeight_pluckerPoint (hV : finrank K V = k) :
    V.absMulHeight = Projectivization.absMulHeight (V.pluckerPoint hV) := by
  subst hV
  rfl

theorem absLogHeight_eq_absLogHeight_pluckerPoint (hV : finrank K V = k) :
    V.absLogHeight = Projectivization.absLogHeight (V.pluckerPoint hV) := by
  subst hV
  rfl

theorem absLogHeight_eq_log_absMulHeight (V : Submodule K (ι → K)) :
    V.absLogHeight = Real.log V.absMulHeight :=
  Projectivization.absLogHeight_eq_log_absMulHeight _

theorem one_le_absMulHeight (V : Submodule K (ι → K)) : 1 ≤ V.absMulHeight :=
  Projectivization.one_le_absMulHeight _

theorem absMulHeight_pos (V : Submodule K (ι → K)) : 0 < V.absMulHeight :=
  Projectivization.absMulHeight_pos _

theorem absMulHeight_ne_zero (V : Submodule K (ι → K)) : V.absMulHeight ≠ 0 :=
  Projectivization.absMulHeight_ne_zero _

theorem absLogHeight_nonneg (V : Submodule K (ι → K)) : 0 ≤ V.absLogHeight :=
  Projectivization.absLogHeight_nonneg _

@[simp]
theorem absMulHeight_bot : (⊥ : Submodule K (ι → K)).absMulHeight = 1 :=
  have := subsingleton_powersetCard_finrank (.inl (finrank_bot K (ι → K)))
  Projectivization.absMulHeight_eq_one_of_subsingleton _

@[simp]
theorem absLogHeight_bot : (⊥ : Submodule K (ι → K)).absLogHeight = 0 := by
  rw [absLogHeight_eq_log_absMulHeight, absMulHeight_bot, Real.log_one]

@[simp]
theorem absMulHeight_top : (⊤ : Submodule K (ι → K)).absMulHeight = 1 :=
  have := subsingleton_powersetCard_finrank (V := (⊤ : Submodule K (ι → K)))
    (.inr (by rw [finrank_top, finrank_fintype_fun_eq_card]))
  Projectivization.absMulHeight_eq_one_of_subsingleton _

@[simp]
theorem absLogHeight_top : (⊤ : Submodule K (ι → K)).absLogHeight = 0 := by
  rw [absLogHeight_eq_log_absMulHeight, absMulHeight_top, Real.log_one]

/-- **The absolute height of a line is the absolute height of a point spanning it.** -/
theorem absMulHeight_span_singleton {x : ι → K} (hx : x ≠ 0) :
    (span K {x}).absMulHeight = NumberField.absMulHeight x := by
  have hV : finrank K (span K {x} : Submodule K (ι → K)) = 1 := finrank_span_singleton hx
  rw [absMulHeight_eq_absMulHeight_pluckerPoint hV, pluckerPoint_span_singleton hx hV,
    Projectivization.absMulHeight_mk,
    ← NumberField.absMulHeight_comp_equiv Set.powersetCard.ofSingleton (plucker 1 ![x]),
    plucker_one_comp]

/-- The logarithmic form of `Submodule.absMulHeight_span_singleton`. -/
theorem absLogHeight_span_singleton {x : ι → K} (hx : x ≠ 0) :
    (span K {x}).absLogHeight = NumberField.absLogHeight x := by
  rw [absLogHeight_eq_log_absMulHeight, absMulHeight_span_singleton hx,
    NumberField.absLogHeight_eq_log_absMulHeight]

/-- **The absolute height of the span of a linearly independent family is the absolute height of
its tuple of maximal minors.** -/
theorem absMulHeight_span_range {v : Fin k → (ι → K)} (hv : LinearIndependent K v) :
    (span K (Set.range v)).absMulHeight = NumberField.absMulHeight (plucker k v) := by
  have hV : finrank K (span K (Set.range v)) = k :=
    (finrank_span_eq_card hv).trans (Fintype.card_fin k)
  rw [absMulHeight_eq_absMulHeight_pluckerPoint hV, pluckerPoint_span_range hv hV,
    Projectivization.absMulHeight_mk]

/-- The logarithmic form of `Submodule.absMulHeight_span_range`. -/
theorem absLogHeight_span_range {v : Fin k → (ι → K)} (hv : LinearIndependent K v) :
    (span K (Set.range v)).absLogHeight = NumberField.absLogHeight (plucker k v) := by
  rw [absLogHeight_eq_log_absMulHeight, absMulHeight_span_range hv,
    NumberField.absLogHeight_eq_log_absMulHeight]

/-- **Over a number field the absolute height of a subspace is the relative one normalized by the
degree**, exactly as for tuples and for projective points. -/
theorem absMulHeight_eq [NumberField K] (V : Submodule K (ι → K)) :
    V.absMulHeight = V.mulHeight ^ ((finrank ℚ K : ℝ))⁻¹ :=
  Projectivization.absMulHeight_eq _

/-- The logarithmic form of `Submodule.absMulHeight_eq`. -/
theorem absLogHeight_eq [NumberField K] (V : Submodule K (ι → K)) :
    V.absLogHeight = ((finrank ℚ K : ℝ))⁻¹ * V.logHeight := by
  rw [absLogHeight_eq_log_absMulHeight, absMulHeight_eq, Real.log_rpow (mulHeight_pos V),
    logHeight_eq_log_mulHeight, mul_comm]

end Absolute

end Submodule

/-!
### Worked examples
-/

section Examples

open Submodule

/-- **Acceptance test.** The height of the line `ℚ · (1, 3)` in `ℚ²` is `3`: the Plücker
coordinates of a line are the coordinates of a vector spanning it, and the projective height of
`(1, 3)` is `3`. -/
example : (span ℚ {![(1 : ℚ), 3]}).mulHeight = 3 := by
  rw [mulHeight_span_singleton (by simp), Height.mulHeight_swap,
    ← Height.mulHeight₁_eq_mulHeight, Rat.mulHeight₁_eq_max]
  norm_num

/-- **Rejection test: the height of a subspace is not monotone under inclusion.** The line above
is contained in `⊤`, whose height is `1`. So no bound on the height of a subspace of `V` in terms
of the height of `V` is available, and in particular the vectors of a basis of `V` are not bounded
by `Submodule.mulHeight V`. Layer 5 bounds the vectors it produces through the successive minima
and never through the height of the space they span. -/
example : (⊤ : Submodule ℚ (Fin 2 → ℚ)).mulHeight = 1 ∧
    (⊤ : Submodule ℚ (Fin 2 → ℚ)).mulHeight < (span ℚ {![(1 : ℚ), 3]}).mulHeight := by
  refine ⟨mulHeight_top, ?_⟩
  rw [mulHeight_top]
  rw [show (span ℚ {![(1 : ℚ), 3]}).mulHeight = 3 from by
    rw [mulHeight_span_singleton (by simp), Height.mulHeight_swap,
      ← Height.mulHeight₁_eq_mulHeight, Rat.mulHeight₁_eq_max]
    norm_num]
  norm_num

/-- **Conformance.** The two degenerate ranks of the roadmap's milestone, and the compatibility
that fixes the definition, over an arbitrary field with admissible absolute values. -/
example {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*} [Fintype ι]
    [LinearOrder ι] {x : ι → K} (hx : x ≠ 0) :
    (⊥ : Submodule K (ι → K)).mulHeight = 1 ∧ (⊤ : Submodule K (ι → K)).mulHeight = 1 ∧
      (span K {x}).mulHeight = Height.mulHeight x :=
  ⟨mulHeight_bot, mulHeight_top, mulHeight_span_singleton hx⟩

end Examples

end

end Upstream9

-- Upstream file ArithmeticHeights/Affine.lean
section Upstream10
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/



/-!
# The affine height of a tuple

Mathlib's `Height.mulHeight` is a height on *projective* space: it is invariant under scaling, and
so is a function of the line through a tuple rather than of the tuple. That is the right object
for a point of `ℙⁿ` and the wrong one for anything not homogeneous — the value `∑ i, a i * x i` of
a linear form, or the determinant of a matrix, both of which scale with the tuple. This file adds
the **affine** height, the projective height of the tuple with a coordinate `1` appended:

`Height.mulHeightAff x := Height.mulHeight fun o : Option ι ↦ o.elim 1 x`.

It is the tuple analogue of Mathlib's `Height.mulHeight₁ x = mulHeight ![x, 1]`, and agrees with it
on a one-element tuple (`Height.mulHeightAff_fin_one`). Being a normalization and not a theorem, it
is stated here in Layer 0 rather than at its first use.

`mulHeightAff` is deliberately **not** scaling-invariant, and `Height.exists_mulHeightAff_smul_ne`
records that as a theorem: over `ℚ` the tuples `![1]` and `![2]` have affine heights `1` and `2`.
That failure is the content of the definition, not a defect of it. What survives is one-sided:
the affine height dominates the projective height and the height of every single coordinate, and
is monotone under re-indexing.

## Main definitions

* `Height.mulHeightAff x` for `x : ι → K`, and `Height.logHeightAff x` its logarithm.

## Main results

* `Height.mulHeight_le_mulHeightAff` and `Height.mulHeight₁_le_mulHeightAff`: the affine height
  dominates the projective height of the tuple and the height of each coordinate. The second is
  false for `Height.mulHeight`.
* `Height.mulHeightAff_comp_le` and `Height.mulHeightAff_comp_equiv`: monotonicity under
  re-indexing, and invariance under a bijective one.
* `Height.mulHeightAff_fin_one`: on a one-element tuple the affine height is `Height.mulHeight₁`.
* `Height.exists_mulHeightAff_smul_ne`: the affine height is not scaling-invariant.

## Implementation notes

The appended coordinate is indexed by `none : Option ι` rather than by `Sum.inl` of a `Unit` or by
`Fin.succ`: `Option ι` needs no `Fintype` bookkeeping, inherits `Finite ι` by instance resolution,
and makes re-indexing along `f : ι → ι'` literally `Option.map f`.

No Arakelov analogue is defined here. Layer 0.1 already has the one-variable
`NumberField.arakelovMulHeight₁`, and no bound in the roadmap needs an affine Arakelov height of a
tuple; the Arakelov bounds that would want one carry the constant `1` and need no affine height at
all.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
§1.5, where the affine and projective heights of a point are distinguished throughout.

This is Layer 0.5 of the `ArithmeticHeights` roadmap.
-/

section

open Function Real

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι ι' : Type*}

/-- The **affine height** of a tuple: the projective height of the tuple with a coordinate `1`
appended.

Unlike `Height.mulHeight` this is not invariant under scaling
(`Height.exists_mulHeightAff_smul_ne`), and that is exactly what a bound on a non-homogeneous
quantity needs: the value `∑ i, a i * x i` of a linear form is not a function on projective
space, so no scaling-invariant quantity can bound its height. The affine height dominates the
projective height (`Height.mulHeight_le_mulHeightAff`) and the height of every single coordinate
(`Height.mulHeight₁_le_mulHeightAff`), neither of which `mulHeight` does. -/
noncomputable def mulHeightAff (x : ι → K) : ℝ := mulHeight fun o : Option ι ↦ o.elim 1 x

/-- The affine logarithmic height of a tuple. As everywhere in this development, the logarithmic
height is *defined* as the logarithm of the multiplicative one. -/
noncomputable def logHeightAff (x : ι → K) : ℝ := log (mulHeightAff x)

theorem logHeightAff_eq_log_mulHeightAff (x : ι → K) :
    logHeightAff x = log (mulHeightAff x) :=
  rfl

omit [AdmissibleAbsValues K] in
/-- The tuple whose height is `Height.mulHeightAff x` is never zero: its coordinate at `none`
is `1`. This is what makes the affine height positive with no hypothesis on `x`, and it is the
nondegeneracy that consumers of the Segre relation need. -/
theorem optionElim_one_ne_zero (x : ι → K) : (fun o : Option ι ↦ o.elim 1 x) ≠ 0 :=
  fun h ↦ one_ne_zero (congrFun h none)

section Affine

variable [Finite ι]

theorem one_le_mulHeightAff (x : ι → K) : 1 ≤ mulHeightAff x := one_le_mulHeight _

theorem mulHeightAff_pos (x : ι → K) : 0 < mulHeightAff x := mulHeight_pos _

theorem mulHeightAff_ne_zero (x : ι → K) : mulHeightAff x ≠ 0 := mulHeight_ne_zero _

theorem logHeightAff_nonneg (x : ι → K) : 0 ≤ logHeightAff x := logHeight_nonneg _

/-- The projective height of a tuple is at most its affine height. -/
theorem mulHeight_le_mulHeightAff (x : ι → K) : mulHeight x ≤ mulHeightAff x :=
  mulHeight_comp_le some fun o : Option ι ↦ o.elim 1 x

/-- The logarithmic form of `Height.mulHeight_le_mulHeightAff`. -/
theorem logHeight_le_logHeightAff (x : ι → K) : logHeight x ≤ logHeightAff x :=
  log_le_log (mulHeight_pos _) (mulHeight_le_mulHeightAff x)

/-- The affine height of a tuple dominates the affine height of each of its coordinates. This is
false for `Height.mulHeight`, which is invariant under scaling. -/
theorem mulHeight₁_le_mulHeightAff (x : ι → K) (i : ι) : mulHeight₁ (x i) ≤ mulHeightAff x := by
  have h : (![x i, 1] : Fin 2 → K) = (fun o : Option ι ↦ o.elim 1 x) ∘ ![some i, none] := by
    ext j
    fin_cases j <;> rfl
  rw [mulHeight₁_eq_mulHeight, h]
  exact mulHeight_comp_le _ _

/-- The logarithmic form of `Height.mulHeight₁_le_mulHeightAff`. -/
theorem logHeight₁_le_logHeightAff (x : ι → K) (i : ι) : logHeight₁ (x i) ≤ logHeightAff x :=
  log_le_log (mulHeight₁_pos _) (mulHeight₁_le_mulHeightAff x i)

/-- The affine height is monotone under re-indexing: the appended coordinate `1` is common to
both tuples, so re-indexing along `f` is re-indexing along `Option.map f`. -/
theorem mulHeightAff_comp_le [Finite ι'] (f : ι → ι') (x : ι' → K) :
    mulHeightAff (x ∘ f) ≤ mulHeightAff x := by
  have h : (fun o : Option ι ↦ o.elim 1 (x ∘ f))
      = (fun o : Option ι' ↦ o.elim 1 x) ∘ Option.map f := by
    funext o
    cases o <;> rfl
  rw [mulHeightAff, mulHeightAff, h]
  exact mulHeight_comp_le _ _

/-- The logarithmic form of `Height.mulHeightAff_comp_le`. -/
theorem logHeightAff_comp_le [Finite ι'] (f : ι → ι') (x : ι' → K) :
    logHeightAff (x ∘ f) ≤ logHeightAff x :=
  log_le_log (mulHeightAff_pos _) (mulHeightAff_comp_le f x)

omit [Finite ι] in
/-- The affine height does not change under a bijective re-indexing. -/
theorem mulHeightAff_comp_equiv (e : ι ≃ ι') (x : ι' → K) :
    mulHeightAff (x ∘ e) = mulHeightAff x := by
  have h : (fun o : Option ι ↦ o.elim 1 (x ∘ e))
      = (fun o : Option ι' ↦ o.elim 1 x) ∘ Equiv.optionCongr e := by
    funext o
    cases o <;> rfl
  rw [mulHeightAff, mulHeightAff, h]
  exact mulHeight_comp_equiv _ _

omit [Finite ι] in
/-- The logarithmic form of `Height.mulHeightAff_comp_equiv`. -/
theorem logHeightAff_comp_equiv (e : ι ≃ ι') (x : ι' → K) :
    logHeightAff (x ∘ e) = logHeightAff x := by
  rw [logHeightAff_eq_log_mulHeightAff, logHeightAff_eq_log_mulHeightAff, mulHeightAff_comp_equiv]

/-- The affine height of the zero tuple is `1` — not by a junk-value convention but because the
tuple whose height is taken is `(1, 0, …, 0)`. -/
@[simp]
theorem mulHeightAff_zero : mulHeightAff (0 : ι → K) = 1 := by
  have hsup (v : AbsoluteValue K ℝ) :
      (⨆ o : Option ι, v (Option.elim o 1 (0 : ι → K))) = 1 :=
    le_antisymm (ciSup_le fun o ↦ by cases o <;> simp)
      (Finite.le_ciSup_of_le none (by simp))
  rw [mulHeightAff, mulHeight_eq (optionElim_one_ne_zero (0 : ι → K))]
  simp [hsup]

@[simp]
theorem logHeightAff_zero : logHeightAff (0 : ι → K) = 0 := by
  rw [logHeightAff_eq_log_mulHeightAff, mulHeightAff_zero, log_one]

end Affine

/-- **The affine height extends Mathlib's `Height.mulHeight₁`**: on a one-element tuple the two
agree. This is the check that the appended coordinate is the right one; a definition that
appended a different constant, or that normalized by the degree, would fail it. -/
theorem mulHeightAff_fin_one (x : K) : mulHeightAff ![x] = mulHeight₁ x := by
  have h : (fun o : Option (Fin 1) ↦ o.elim 1 ![x]) ∘ finSuccEquiv 1 = ![(1 : K), x] := by
    ext j
    fin_cases j <;> rfl
  rw [mulHeightAff, ← mulHeight_comp_equiv (finSuccEquiv 1), h, mulHeight_swap,
    ← mulHeight₁_eq_mulHeight]

/-- The logarithmic form of `Height.mulHeightAff_fin_one`. -/
theorem logHeightAff_fin_one (x : K) : logHeightAff ![x] = logHeight₁ x := by
  rw [logHeightAff_eq_log_mulHeightAff, logHeight₁_eq_log_mulHeight₁, mulHeightAff_fin_one]

/-- The affine height of `![2]` over `ℚ` is `2`. -/
private lemma mulHeightAff_two : mulHeightAff (![2] : Fin 1 → ℚ) = 2 := by
  rw [show (![2] : Fin 1 → ℚ) = ![((2 : ℕ) : ℚ)] by norm_num, mulHeightAff_fin_one,
    Rat.mulHeight₁_natCast]
  norm_num

/-- **The affine height is not invariant under scaling.** Over `ℚ`, doubling the tuple `![1]`
doubles its affine height. This is the whole point of the definition: a bound on a quantity that
scales with its argument — the value of a linear form, the determinant of a matrix — cannot have
a scaling-invariant right-hand side, so `Height.mulHeight` cannot appear there and
`Height.mulHeightAff` must. -/
theorem exists_mulHeightAff_smul_ne :
    ∃ (c : ℚ) (x : Fin 1 → ℚ), c ≠ 0 ∧ mulHeightAff (c • x) ≠ mulHeightAff x := by
  refine ⟨2, ![1], two_ne_zero, ?_⟩
  have h : (2 : ℚ) • (![1] : Fin 1 → ℚ) = ![2] := by
    ext j
    fin_cases j
    norm_num
  rw [h, mulHeightAff_two, mulHeightAff_fin_one, mulHeight₁_one]
  norm_num

/-!
### Examples

The acceptance criterion the roadmap states for this milestone: the affine and projective heights
of one and the same tuple differ, so the appended coordinate is doing something.
-/

/-- Over `ℚ` the tuple `![2]` has affine height `2` and projective height `1`. A definition of
the affine height that made the two agree has appended the wrong coordinate, and a bound on a
non-homogeneous quantity stated with the projective height is refuted here. -/
example : mulHeightAff (![2] : Fin 1 → ℚ) = 2 ∧ mulHeight (![2] : Fin 1 → ℚ) = 1 :=
  ⟨mulHeightAff_two, mulHeight_eq_one_of_subsingleton _⟩

end Height

end

end Upstream10

-- Upstream file ArithmeticHeights/LinearForm.lean
section Upstream11
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






/-!
# Linear forms, sums of coordinates, and the Segre relation

Mathlib bounds the height of a sum of *field elements*, `Height.mulHeight₁_sum_le`, with the
constant `#s ^ totalWeight K`, and the height of the image of a tuple under a *linear map*,
`Height.mulHeight_linearMap_apply_le`, with the constant `Nat.card ι ^ totalWeight K`. It also has
the Segre relation `Height.mulHeight_fun_mul_eq`, that the height of the multiplication table
`fun (i, j) ↦ x i * y j` is the product of the heights. This file adds the two statements about
linear forms that those leave open, and the Arakelov form of the second.

The first is the **tuple sum bound**: if every term of a sum is an entry of one and the same tuple
`w`, read off along index maps, then the height of the tuple of sums exceeds `mulHeight w` by at
most `#s ^ totalWeight K` — a *single* height on the right, not a product of heights of the terms.
This is what `Height.mulHeight₁_sum_le` cannot say, and it is the form an iteration needs, since
it costs one additive `totalWeight K * log #s` per step rather than a multiplicative factor.

The second is the **value of a linear form**, `∑ i, a i * x i`. Its projective height is not
bounded by the projective heights of `a` and `x` in any way: scaling `a` by `c` multiplies the
value by `c` and leaves `mulHeight a` fixed. The bound that is true replaces both by the *affine*
height `Height.mulHeightAff` of Layer 0.5, and then the constant is again
`Nat.card ι ^ totalWeight K`. Both are deduced here from the tuple sum bound and the Segre
relation, applied to the multiplication table of the two affine tuples.

Finally, in the Arakelov normalization of `ArithmeticHeights.Arakelov` — the ℓ² norm at the
archimedean places — **the constant disappears**: Cauchy–Schwarz at each infinite place gives
`NumberField.arakelovMulHeight_linearMap_apply_le` with constant `1`, against
`Nat.card ι ^ totalWeight K` for the sup norm. This is the first place in the development where
the Arakelov normalization is strictly better and not merely different.

## Main results

* `Height.mulHeight_sum_comp_le` and `Height.logHeight_sum_comp_le`: the tuple sum bound, with the
  constant `#s ^ totalWeight K`; `Height.mulHeight_sum_comp_le'` is the version whose index set of
  summation may depend on the coordinate.
* `Height.mulHeight₁_sum_mul_le` and `Height.logHeight₁_sum_mul_le`: the value of a linear form
  against the affine heights of its coefficients and of the point, with the constant
  `Nat.card ι ^ totalWeight K`.
* `Height.exists_not_mulHeight_add_le`: the naive tuple analogue of `Height.mulHeight₁_sum_le`
  is false over `ℚ`, for every constant.
* `NumberField.arakelovMulHeight_linearMap_apply_le` and
  `NumberField.arakelovLogHeight_linearMap_apply_le`: the Arakelov height of the image of a tuple
  under a linear map, with constant `1`.

## Implementation notes

The local halves are separated out as `AbsoluteValue.iSup_abv_sum_comp_le'` and
`IsNonarchimedean.iSup_abv_sum_comp_le'`, following Mathlib's
`AbsoluteValue.iSup_abv_linearMap_apply_le`, so that the archimedean cost `#s` and its
disappearance at the nonarchimedean places are visible before any global product is formed.

The global step needs `Height.finiteSupSupport`, which is `private` in
`Mathlib/NumberTheory/Height/Basic.lean`; it is reached by `import all`, the way Mathlib's own
`Mathlib/NumberTheory/Height/MvPolynomial.lean` reaches it. It should be public upstream.

The affine height is a normalization and not a theorem about linear forms, so it lives in Layer
0.5, `ArithmeticHeights.Affine`, and not here. What this file uses of it is that it is not
invariant under scaling — `Height.exists_mulHeightAff_smul_ne` — which is why it and not
`Height.mulHeight` can appear on the right of a bound on a linear form's value.

The Arakelov bound is stated for a number field because `Height.AdmissibleAbsValues` records no
archimedean structure — no inner product at an archimedean place, hence no Cauchy–Schwarz.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Proposition 1.5.15 and 1.5.14 for the sum bound and the Segre relation, and Definition 2.8.1 for
the Arakelov normalization used here.

This is Layer 2.4 of the `ArithmeticHeights` roadmap.
-/

section

open Finset Function Height AdmissibleAbsValues Real

namespace AbsoluteValue

variable {K : Type*} [Field K] {α ι κ : Type*}

/-- The local form of the tuple sum bound at an arbitrary absolute value, with the index set of
the sum allowed to depend on the coordinate: if every sum has at most `n` terms, then the supremum
of `v` over the entries of `fun i ↦ ∑ a ∈ s i, w (f a i)` is at most `n` times the supremum of `v`
over the entries of `w`. -/
theorem iSup_abv_sum_comp_le' [Nonempty ι] [Finite κ] (v : AbsoluteValue K ℝ) {n : ℕ}
    {s : ι → Finset α} (hs : ∀ i, #(s i) ≤ n) (f : α → ι → κ) (w : κ → K) :
    ⨆ i, v (∑ a ∈ s i, w (f a i)) ≤ n * ⨆ k, v (w k) := by
  have hw : (0 : ℝ) ≤ ⨆ k, v (w k) := Real.iSup_nonneg_of_nonnegHomClass v _
  refine ciSup_le fun i ↦ ?_
  calc v (∑ a ∈ s i, w (f a i))
      ≤ ∑ a ∈ s i, v (w (f a i)) := v.sum_le _ _
    _ ≤ ∑ _a ∈ s i, ⨆ k, v (w k) :=
        Finset.sum_le_sum fun a _ ↦ Finite.le_ciSup_of_le (f a i) le_rfl
    _ = #(s i) * ⨆ k, v (w k) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ n * ⨆ k, v (w k) := by gcongr; exact_mod_cast hs i

/-- The local form of the tuple sum bound at an arbitrary absolute value. -/
theorem iSup_abv_sum_comp_le [Nonempty ι] [Finite κ] (v : AbsoluteValue K ℝ) (s : Finset α)
    (f : α → ι → κ) (w : κ → K) :
    ⨆ i, v (∑ a ∈ s, w (f a i)) ≤ #s * ⨆ k, v (w k) :=
  v.iSup_abv_sum_comp_le' (s := fun _ ↦ s) (fun _ ↦ le_rfl) f w

end AbsoluteValue

namespace IsNonarchimedean

variable {K : Type*} [Field K] {α ι κ : Type*}

/-- The local form of the tuple sum bound at a nonarchimedean absolute value: there the factor
`#s` disappears, because the absolute value of a sum is bounded by the maximum of the absolute
values of its terms. -/
theorem iSup_abv_sum_comp_le' [Nonempty ι] [Finite κ] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (s : ι → Finset α) (f : α → ι → κ) (w : κ → K) :
    ⨆ i, v (∑ a ∈ s i, w (f a i)) ≤ ⨆ k, v (w k) := by
  have hw : (0 : ℝ) ≤ ⨆ k, v (w k) := Real.iSup_nonneg_of_nonnegHomClass v _
  refine ciSup_le fun i ↦ (hv.apply_sum_le).trans ?_
  rcases isEmpty_or_nonempty (s i : Type _) with h | h
  · simpa using hw
  exact ciSup_le fun a ↦ Finite.le_ciSup_of_le (f a.val i) le_rfl

/-- The local form of the tuple sum bound at a nonarchimedean absolute value. -/
theorem iSup_abv_sum_comp_le [Nonempty ι] [Finite κ] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (s : Finset α) (f : α → ι → κ) (w : κ → K) :
    ⨆ i, v (∑ a ∈ s, w (f a i)) ≤ ⨆ k, v (w k) :=
  hv.iSup_abv_sum_comp_le' (fun _ ↦ s) f w

end IsNonarchimedean

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {α ι κ : Type*}

/-!
### The height of a tuple of sums of entries of a single tuple
-/

/-- **The tuple sum bound**, with the index set of summation allowed to depend on the coordinate.
If every term of the sum is an entry of one and the same tuple `w : κ → K`, read off along index
maps `f a : ι → κ`, and every sum has at most `n` terms, then the height of the resulting tuple
exceeds that of `w` by at most `n ^ totalWeight K`.

Contrast `Height.mulHeight₁_sum_le`, whose right-hand side is a *product* of the heights of the
terms; here a single `mulHeight w` suffices, which is what makes an iteration cost an additive
rather than a multiplicative constant per step. -/
theorem mulHeight_sum_comp_le' [Finite ι] [Finite κ] {n : ℕ} (hn : 0 < n) {s : ι → Finset α}
    (hs : ∀ i, #(s i) ≤ n) (f : α → ι → κ) (w : κ → K) :
    mulHeight (fun i ↦ ∑ a ∈ s i, w (f a i)) ≤ (n : ℝ) ^ totalWeight K * mulHeight w := by
  have hcard : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs1 : (1 : ℝ) ≤ (n : ℝ) ^ totalWeight K := one_le_pow₀ hcard
  rcases eq_or_ne (fun i ↦ ∑ a ∈ s i, w (f a i)) (0 : ι → K) with h0 | h0
  · rw [h0, mulHeight_zero]
    exact hs1.trans <| le_mul_of_one_le_right (by positivity) (one_le_mulHeight w)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp h0
  have hι : Nonempty ι := ⟨i₀⟩
  have hw : w ≠ 0 := by
    rintro rfl
    exact hi₀ (by simp)
  rw [mulHeight_eq h0, mulHeight_eq hw]
  have hconst : ((n : ℝ)) ^ totalWeight K
      = (Multiset.map (fun _ : AbsoluteValue K ℝ ↦ (n : ℝ)) archAbsVal).prod := by
    rw [Multiset.map_const', Multiset.prod_replicate]
    rfl
  rw [hconst, ← mul_assoc, ← Multiset.prod_map_mul]
  refine mul_le_mul ?_ ?_ ?_ ?_
  · exact Multiset.prod_map_le_prod_map₀ _ _
      (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _) fun v _ ↦ v.iSup_abv_sum_comp_le' hs f w
  · exact finprod_le_finprod₀ (finiteSupSupport h0)
      (fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
      (finiteSupSupport hw) fun v ↦
        (isNonarchimedean _ v.prop).iSup_abv_sum_comp_le' s f w
  · exact finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _
  · exact Multiset.prod_map_nonneg fun v _ ↦
      mul_nonneg (by positivity) (Real.iSup_nonneg_of_nonnegHomClass v _)

/-- **The tuple sum bound**, all the sums over the same index set. -/
theorem mulHeight_sum_comp_le [Finite ι] [Finite κ] {s : Finset α} (hs : s.Nonempty)
    (f : α → ι → κ) (w : κ → K) :
    mulHeight (fun i ↦ ∑ a ∈ s, w (f a i)) ≤ (#s : ℝ) ^ totalWeight K * mulHeight w :=
  mulHeight_sum_comp_le' hs.card_pos (s := fun _ ↦ s) (fun _ ↦ le_rfl) f w

/-- The logarithmic form of `Height.mulHeight_sum_comp_le`. -/
theorem logHeight_sum_comp_le [Finite ι] [Finite κ] {s : Finset α} (hs : s.Nonempty)
    (f : α → ι → κ) (w : κ → K) :
    logHeight (fun i ↦ ∑ a ∈ s, w (f a i)) ≤ totalWeight K * log #s + logHeight w := by
  have hcard : (0 : ℝ) < (#s : ℝ) := by exact_mod_cast hs.card_pos
  simp only [logHeight_eq_log_mulHeight]
  refine (log_le_log (mulHeight_pos _) (mulHeight_sum_comp_le hs f w)).trans_eq ?_
  rw [log_mul (by positivity) (mulHeight_ne_zero w), log_pow]

/-!
### The value of a linear form
-/

/-- **The height of the value of a linear form.** The affine height of `∑ i, a i * x i` is at
most `Nat.card ι ^ totalWeight K` times the product of the affine heights of the coefficient
tuple `a` and of the point `x`.

Both heights on the right have to be affine: scaling `a` by `c` multiplies the value by `c` and
leaves `mulHeight a` unchanged, so with projective heights the statement is false for every
constant.

The proof is the Segre relation `Height.mulHeight_fun_mul_eq` applied to the multiplication table
of the two affine tuples, followed by `Height.mulHeight_sum_comp_le'`: the pair
`![∑ i, a i * x i, 1]` reads off `Nat.card ι` entries of that table in its first coordinate and a
single entry in its second. -/
theorem mulHeight₁_sum_mul_le [Fintype ι] [Nonempty ι] (a x : ι → K) :
    mulHeight₁ (∑ i, a i * x i)
      ≤ (Nat.card ι : ℝ) ^ totalWeight K * (mulHeightAff a * mulHeightAff x) := by
  classical
  have hpos : 0 < Nat.card ι := Nat.card_pos
  set A : Option ι → K := fun o ↦ o.elim 1 a with hA
  set X : Option ι → K := fun o ↦ o.elim 1 x with hX
  set w : Option ι × Option ι → K := fun p ↦ A p.1 * X p.2 with hw
  set s : Fin 2 → Finset (Option ι) :=
    ![(Finset.univ : Finset ι).image some, {none}] with hs
  have hcard : ∀ j, #(s j) ≤ Nat.card ι := by
    intro j
    fin_cases j
    · simp [hs, Finset.card_image_of_injective _ (Option.some_injective ι),
        Nat.card_eq_fintype_card]
    · simpa [hs] using hpos.nat_succ_le
  have key : (fun j : Fin 2 ↦ ∑ o ∈ s j, w (o, o)) = ![∑ i, a i * x i, 1] := by
    ext j
    fin_cases j
    · simp [hs, hw, hA, hX, Finset.sum_image, Option.some_injective ι]
    · simp [hs, hw, hA, hX]
  have hbound := mulHeight_sum_comp_le' (K := K) hpos hcard (fun o (_ : Fin 2) ↦ (o, o)) w
  rw [key] at hbound
  rw [mulHeight₁_eq_mulHeight]
  refine hbound.trans ?_
  gcongr
  exact le_of_eq (mulHeight_fun_mul_eq (optionElim_one_ne_zero a) (optionElim_one_ne_zero x))

/-- The logarithmic form of `Height.mulHeight₁_sum_mul_le`. -/
theorem logHeight₁_sum_mul_le [Fintype ι] [Nonempty ι] (a x : ι → K) :
    logHeight₁ (∑ i, a i * x i)
      ≤ totalWeight K * log (Nat.card ι) + (logHeightAff a + logHeightAff x) := by
  have hpos : (0 : ℝ) < Nat.card ι := by exact_mod_cast Nat.card_pos (α := ι)
  simp only [logHeight₁_eq_log_mulHeight₁, logHeightAff_eq_log_mulHeightAff]
  refine (log_le_log (mulHeight₁_pos _) (mulHeight₁_sum_mul_le a x)).trans_eq ?_
  rw [log_mul (pow_ne_zero _ hpos.ne') (mul_ne_zero (mulHeightAff_ne_zero a)
      (mulHeightAff_ne_zero x)),
    log_mul (mulHeightAff_ne_zero a) (mulHeightAff_ne_zero x), log_pow]

/-!
### The naive tuple analogue of the sum bound is false
-/

/-- Any field element whose height exceeds `2 ^ totalWeight K` refutes the tuple analogue of
`Height.mulHeight₁_sum_le`: the two tuples `![x, 0]` and `![0, 1]` both have height `1`, while
their sum `![x, 1]` has height `mulHeight₁ x`. The mechanism is scaling invariance
(`Height.mulHeight_smul_eq_mulHeight`), which the left-hand side of such a bound does not enjoy,
so no choice of constant can repair the statement. -/
theorem not_mulHeight_add_le_of_lt_mulHeight₁ {x : K}
    (hx : (2 : ℝ) ^ totalWeight K < mulHeight₁ x) :
    ¬ mulHeight ((![x, 0] : Fin 2 → K) + (![0, 1] : Fin 2 → K))
        ≤ (2 : ℝ) ^ totalWeight K
            * (mulHeight (![x, 0] : Fin 2 → K) * mulHeight (![0, 1] : Fin 2 → K)) := by
  have h1 : (![x, 0] : Fin 2 → K) + (![0, 1] : Fin 2 → K) = ![x, 1] := by
    ext i
    fin_cases i <;> simp
  rw [h1, ← mulHeight₁_eq_mulHeight]
  simpa using not_le.2 hx

/-- The tuple analogue of `Height.mulHeight₁_sum_le` fails already over `ℚ`. This is why the
right-hand side of `Height.mulHeight₁_sum_mul_le` is stated with affine heights, and why
`Height.mulHeight_sum_comp_le` reads off all its summands from *one* tuple. -/
theorem exists_not_mulHeight_add_le :
    ∃ x : ℚ, ¬ mulHeight ((![x, 0] : Fin 2 → ℚ) + (![0, 1] : Fin 2 → ℚ))
      ≤ (2 : ℝ) ^ totalWeight ℚ
          * (mulHeight (![x, 0] : Fin 2 → ℚ) * mulHeight (![0, 1] : Fin 2 → ℚ)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 : ℝ) ^ totalWeight ℚ)
  have hpos : (0 : ℝ) ≤ 2 ^ totalWeight ℚ := by positivity
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero] at hn
    exact hpos.not_gt hn
  have : NeZero n := ⟨hn0⟩
  exact ⟨(n : ℚ), not_mulHeight_add_le_of_lt_mulHeight₁ (by rwa [Rat.mulHeight₁_natCast])⟩

end Height

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-!
### Linear maps in the Arakelov normalization

At an infinite place the local factor of the Arakelov height is an ℓ² norm, so Cauchy–Schwarz
bounds the local factor of `A x` by the product of those of `A` and `x` with no constant at all;
at a finite place the sup norm does the same, by the ultrametric inequality. The constant
`Nat.card ι ^ totalWeight K` of `Height.mulHeight_linearMap_apply_le` therefore disappears.
-/

omit [NumberField K] in
/-- Cauchy–Schwarz at an infinite place: the squared ℓ² norm of `A x` is at most the product of
those of `A` and `x`. This is where the cardinality of the index set is not paid. -/
private lemma sum_sq_apply_linearMap_le (v : InfinitePlace K) (A : ι' × ι → K) (x : ι → K) :
    ∑ j, v (∑ i, A (j, i) * x i) ^ 2 ≤ (∑ p, v (A p) ^ 2) * ∑ i, v (x i) ^ 2 := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc v (∑ i, A (j, i) * x i) ^ 2
      ≤ (∑ i, v (A (j, i)) * v (x i)) ^ 2 := by
        gcongr ?_ ^ 2
        refine (v.1.sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
        exact map_mul ..
    _ ≤ (∑ i, v (A (j, i)) ^ 2) * ∑ i, v (x i) ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- **The Arakelov height of the image of a tuple under a linear map**, with constant `1`. Let
`A : ι' × ι → K`, read as a linear map from `ι → K` to `ι' → K`. Then

`arakelovMulHeight (A x) ≤ arakelovMulHeight A * arakelovMulHeight x`.

Mathlib's sup-norm statement `Height.mulHeight_linearMap_apply_le` carries the constant
`Nat.card ι ^ totalWeight K`, which cannot be removed there — the affine form of that is the
second example at the end of this file; here Cauchy–Schwarz at each infinite place removes it.
No hypothesis on `A` or `x` is needed: the junk value `arakelovMulHeight 0 = 1` is at most the
right-hand side, which is at least `1`. -/
theorem arakelovMulHeight_linearMap_apply_le (A : ι' × ι → K) (x : ι → K) :
    arakelovMulHeight (fun j ↦ ∑ i, A (j, i) * x i)
      ≤ arakelovMulHeight A * arakelovMulHeight x := by
  rcases eq_or_ne (fun j ↦ ∑ i, A (j, i) * x i) (0 : ι' → K) with h0 | h0
  · rw [h0, arakelovMulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_arakelovMulHeight A) (one_le_arakelovMulHeight x)
  have hA : A ≠ 0 := by
    rintro rfl
    exact h0 (by ext j; simp)
  have hx : x ≠ 0 := by
    rintro rfl
    exact h0 (by ext j; simp)
  have hfinA : (fun v : FinitePlace K ↦ ⨆ p, v (A p)).HasFiniteMulSupport :=
    Height.finiteSupSupport hA
  have hfinx : (fun v : FinitePlace K ↦ ⨆ i, v (x i)).HasFiniteMulSupport :=
    Height.finiteSupSupport hx
  have hfin0 : (fun v : FinitePlace K ↦ ⨆ j, v (∑ i, A (j, i) * x i)).HasFiniteMulSupport :=
    Height.finiteSupSupport h0
  have hnonarch (v : FinitePlace K) :
      ⨆ j, v (∑ i, A (j, i) * x i) ≤ (⨆ p, v (A p)) * ⨆ i, v (x i) :=
    IsNonarchimedean.iSup_abv_linearMap_apply_le (v := v.1) (FinitePlace.add_le v) A x
  rw [arakelovMulHeight_eq h0, arakelovMulHeight_eq hA, arakelovMulHeight_eq hx, mul_mul_mul_comm]
  refine mul_le_mul ?_ ?_ ?_ ?_
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ ?_
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (sum_sq_apply_linearMap_le v A x) (by positivity)
  · rw [← _root_.finprod_mul_distrib hfinA hfinx]
    exact finprod_le_finprod₀ hfin0 (fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
      (hfinA.mul hfinx) hnonarch
  · exact _root_.finprod_nonneg fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
  · positivity

/-- The logarithmic form of `NumberField.arakelovMulHeight_linearMap_apply_le`: in the Arakelov
normalization a linear map costs nothing beyond the heights of the matrix and of the point. -/
theorem arakelovLogHeight_linearMap_apply_le (A : ι' × ι → K) (x : ι → K) :
    arakelovLogHeight (fun j ↦ ∑ i, A (j, i) * x i)
      ≤ arakelovLogHeight A + arakelovLogHeight x := by
  simp only [arakelovLogHeight_eq_log_arakelovMulHeight]
  refine (log_le_log (arakelovMulHeight_pos _)
    (arakelovMulHeight_linearMap_apply_le A x)).trans_eq ?_
  rw [log_mul (arakelovMulHeight_ne_zero A) (arakelovMulHeight_ne_zero x)]

end NumberField

/-!
### Examples

The tests that fix the constants: that `#s ^ totalWeight K` in the tuple sum bound and
`Nat.card ι ^ totalWeight K` in the linear-form bound are attained over `ℚ`, and that the
Arakelov constant `1` is attained too.
-/

section Examples

open Height NumberField

/-- **Sharpness of the tuple sum bound.** Over `ℚ`, reading two entries of `w = ![1, 0]` off in
each of two coordinates produces the tuple `![2, 1]` of height `2`, while `w` has height `1` and
`#s ^ totalWeight ℚ = 2`. The constant of `Height.mulHeight_sum_comp_le` is therefore attained. -/
example :
    mulHeight (fun i : Fin 2 ↦ ∑ a ∈ (Finset.univ : Finset (Fin 2)),
        (![1, 0] : Fin 2 → ℚ) (![![0, 0], ![0, 1]] a i)) = 2
      ∧ mulHeight (![1, 0] : Fin 2 → ℚ) = 1
      ∧ ((#(Finset.univ : Finset (Fin 2)) : ℝ)) ^ totalWeight ℚ = 2 := by
  have hw : totalWeight ℚ = 1 := by
    rw [NumberField.totalWeight_eq_finrank, Module.finrank_self]
  have h1 : (fun i : Fin 2 ↦ ∑ a ∈ (Finset.univ : Finset (Fin 2)),
      (![1, 0] : Fin 2 → ℚ) (![![0, 0], ![0, 1]] a i))
      = ((↑) : ℤ → ℚ) ∘ (![2, 1] : Fin 2 → ℤ) := by
    ext i
    fin_cases i <;> norm_num [Fin.sum_univ_two]
  have h2 : (![1, 0] : Fin 2 → ℚ) = ((↑) : ℤ → ℚ) ∘ (![1, 0] : Fin 2 → ℤ) := by
    ext i
    fin_cases i <;> simp
  refine ⟨?_, ?_, by rw [hw]; norm_num⟩
  · rw [h1, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide)]
    norm_num [show (⨆ i : Fin 2, |(![2, 1] : Fin 2 → ℤ) i|) = 2 from
      le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> decide)
        (Finite.le_ciSup_of_le 0 (by decide))]
  · rw [h2, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide)]
    norm_num [show (⨆ i : Fin 2, |(![1, 0] : Fin 2 → ℤ) i|) = 1 from
      le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> decide)
        (Finite.le_ciSup_of_le 0 (by decide))]

/-- **Sharpness of the linear-form bound.** Over `ℚ` with `a = x = ![1, 1]` the value is `2`, of
affine height `2`, while both affine heights on the right are `1` and
`Nat.card (Fin 2) ^ totalWeight ℚ = 2`. So the cardinality in `Height.mulHeight₁_sum_mul_le`
cannot be removed — which is exactly what Cauchy–Schwarz achieves in the Arakelov normalization,
`NumberField.arakelovMulHeight_linearMap_apply_le`. -/
example :
    mulHeight₁ (∑ i, (![1, 1] : Fin 2 → ℚ) i * (![1, 1] : Fin 2 → ℚ) i) = 2
      ∧ mulHeightAff (![1, 1] : Fin 2 → ℚ) = 1
      ∧ (Nat.card (Fin 2) : ℝ) ^ totalWeight ℚ = 2 := by
  have hw : totalWeight ℚ = 1 := by
    rw [NumberField.totalWeight_eq_finrank, Module.finrank_self]
  have haff : (fun o : Option (Fin 2) ↦ o.elim 1 (![1, 1] : Fin 2 → ℚ)) = 1 := by
    ext o
    rcases o with _ | i
    · rfl
    · fin_cases i <;> rfl
  refine ⟨?_, by rw [mulHeightAff, haff, mulHeight_one],
    by rw [hw, Nat.card_eq_fintype_card, Fintype.card_fin]; norm_num⟩
  rw [show (∑ i, (![1, 1] : Fin 2 → ℚ) i * (![1, 1] : Fin 2 → ℚ) i) = ((2 : ℕ) : ℚ) by
    norm_num [Fin.sum_univ_two]]
  rw [Rat.mulHeight₁_natCast]
  norm_num

/-- **Sharpness of the Arakelov constant.** For a one-element source the linear map is a
reindexing, so `NumberField.arakelovMulHeight_linearMap_apply_le` is an equality and the
constant `1` cannot be lowered. -/
example {K : Type*} [Field K] [NumberField K] {ι' : Type*} [Fintype ι'] (A : ι' × Fin 1 → K) :
    arakelovMulHeight (fun j ↦ ∑ i, A (j, i) * (1 : Fin 1 → K) i)
      = arakelovMulHeight A * arakelovMulHeight (1 : Fin 1 → K) := by
  have he : (fun j ↦ ∑ i, A (j, i) * (1 : Fin 1 → K) i)
      = A ∘ (Equiv.prodUnique ι' (Fin 1)).symm := by
    ext j
    simp
  rw [he, arakelovMulHeight_comp_equiv (Equiv.prodUnique ι' (Fin 1)).symm,
    arakelovMulHeight_eq_one_of_subsingleton (1 : Fin 1 → K), mul_one]

end Examples

end
end Upstream11

-- Upstream file ArithmeticHeights/Matrix.lean
section Upstream12
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/






/-!
# The height of a matrix

The height of a matrix is the height of the tuple of its **entries**. It is not the height of its
row space — the height of the tuple of maximal minors, which Bombieri–Vaaler also write `H(A)`;
that one is the height of a point of a Grassmannian and belongs to Layer 3. The classical
literature uses one symbol for both. This file uses `Matrix.mulHeight` for the first only.

The content of the file is four bounds.

* The **product bound** `Matrix.mulHeight_mul_le`, with the constant `Fintype.card n ^ totalWeight
  K` for the inner index type `n`. It is the tuple sum bound of Layer 2.4 applied to the
  multiplication table of the entries of `A` and of `B`: an entry of `A * B` is a sum of
  `Fintype.card n` entries of that one table, and the Segre relation evaluates its height.
* The **Arakelov product bound** `Matrix.arakelovMulHeight_mul_le`, with constant exactly `1`.
  Cauchy–Schwarz entry by entry produces the Frobenius norm, which is submultiplicative; the
  cardinality of the inner index type is not paid at all. This is the matrix form of
  `NumberField.arakelovMulHeight_linearMap_apply_le` and the reason Layer 0 carries two
  normalizations.
* The **determinant bound** `Matrix.mulHeight₁_det_le`. It cannot be stated with `mulHeight A` on
  the right: `A ↦ c • A` fixes the projective height of the matrix and multiplies the determinant
  by `c ^ n`, which `Matrix.exists_not_mulHeight₁_det_le` records. What is true uses the *affine*
  height of Layer 0.5, and the sharp form of it is columnwise, one affine column height per column,
  with the constant `(Fintype.card n)! ^ totalWeight K` from the Leibniz expansion.
* The action on tuples, `Matrix.mulHeight_mulVec_le`, which is Mathlib's
  `Height.mulHeight_linearMap_apply_le` read through the definition, and its Arakelov companion.

The Leibniz expansion carries the signs of the permutations, so the tuple sum bound is used here
through `Height.mulHeight_sum_sign_comp_le'`, a version whose summands may be multiplied by `±1`.
That version is deduced from the unsigned one by doubling the alphabet with a `Bool`, whose two
letters `1` and `-1` have height `1`.

## Main definitions

* `Matrix.mulHeight A` and `Matrix.logHeight A`: the height of the tuple of entries of `A`.
* `Matrix.mulHeightAff A` and `Matrix.logHeightAff A`: its affine counterpart, the height of the
  tuple of entries with a coordinate `1` appended.
* `Matrix.arakelovMulHeight A` and `Matrix.arakelovLogHeight A`: the same in the Arakelov
  normalization, over a number field.

## Main results

* `Matrix.mulHeight_transpose`, `Matrix.mulHeight_submatrix_le`,
  `Matrix.mulHeight_submatrix_equiv` and `Matrix.mulHeight_smul`: invariance under transpose, under
  re-indexing of rows and columns — in particular under row and column permutations — and under
  scaling, and the submatrix bound.
* `Matrix.mulHeight_mul_le` and `Matrix.logHeight_mul_le`: the product bound.
* `Matrix.arakelovMulHeight_mul_le` and `Matrix.arakelovLogHeight_mul_le`: the product bound in the
  Arakelov normalization, with constant `1`.
* `Matrix.mulHeight₁_det_le` and `Matrix.logHeight₁_det_le`: the determinant against the affine
  heights of the columns, and `Matrix.mulHeight₁_det_le_mulHeightAff_pow` against the affine height
  of the matrix.
* `Matrix.exists_not_mulHeight₁_det_le`: no constant bounds the height of a determinant by the
  projective height of the matrix.
* `Height.mulHeight_sum_sign_comp_le'`: the signed tuple sum bound.

## Implementation notes

`Matrix m n K` is definitionally `m → n → K`, and `Height.mulHeight` takes a tuple, so
`Matrix.mulHeight` is the height of `fun q : m × n ↦ A q.1 q.2`. Every statement about
re-indexing is then a statement about `Prod.map`, and transpose is `Equiv.prodComm`.

The finiteness hypotheses are `Finite` wherever the height alone is involved and `Fintype` only
where a matrix product or a determinant is formed.

`Height.mulHeight_sum_sign_comp_le'` belongs next to the unsigned tuple sum bound of Layer 2.4;
it is here because the determinant is the only consumer so far.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
2.9.8 for the height of a matrix and 2.8.11 for the Arakelov normalization.

This is Layer 2.5 of the `ArithmeticHeights` roadmap.
-/

section

open Finset Function Height AdmissibleAbsValues Real

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {α ι κ : Type*}

/-- The two-letter alphabet `{1, -1}` has height `1`: it is the tuple `![-1, 1]` up to the
re-indexing `finTwoEquiv` and a swap, and `mulHeight₁ (-1) = mulHeight₁ 1 = 1`. -/
private lemma mulHeight_boolSign :
    mulHeight (fun b : Bool ↦ if b then (-1 : K) else 1) = 1 := by
  have he : (fun b : Bool ↦ if b then (-1 : K) else 1) ∘ finTwoEquiv = ![(1 : K), -1] := by
    ext i
    fin_cases i <;> rfl
  rw [← mulHeight_comp_equiv finTwoEquiv, he, mulHeight_swap, ← mulHeight₁_eq_mulHeight,
    show (-1 : K) = -(1 : K) from rfl, mulHeight₁_neg, mulHeight₁_one]

/-- **The signed tuple sum bound.** `Height.mulHeight_sum_comp_le'` with each summand allowed a
sign: if in each coordinate `i` at most `n` entries of one tuple `w`, each possibly negated, are
summed, the height of the tuple of sums is at most `n ^ totalWeight K` times `mulHeight w`.

Signs cost nothing, because `v (-x) = v x` at every absolute value. Formally this is the unsigned
bound for the doubled alphabet `κ × Bool`, whose height is `mulHeight w` by the Segre relation and
`Height.mulHeight_boolSign`. The Leibniz expansion of a determinant is the intended consumer. -/
theorem mulHeight_sum_sign_comp_le' [Finite ι] [Finite κ] {n : ℕ} (hn : 0 < n)
    {s : ι → Finset α} (hs : ∀ i, #(s i) ≤ n) {ε : α → ι → K}
    (hε : ∀ a i, ε a i = 1 ∨ ε a i = -1) (f : α → ι → κ) (w : κ → K) :
    mulHeight (fun i ↦ ∑ a ∈ s i, ε a i * w (f a i)) ≤ (n : ℝ) ^ totalWeight K * mulHeight w := by
  classical
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ totalWeight K := one_le_pow₀ (by exact_mod_cast hn)
  rcases eq_or_ne w 0 with rfl | hw
  · have h0 : (fun i ↦ ∑ a ∈ s i, ε a i * (0 : κ → K) (f a i)) = (0 : ι → K) := by
      ext i
      simp
    rw [h0, mulHeight_zero, mulHeight_zero, mul_one]
    exact hn1
  have hy : (fun b : Bool ↦ if b then (-1 : K) else 1) ≠ 0 := fun h ↦ by
    simpa using congrFun h false
  have key := mulHeight_sum_comp_le' hn hs (fun a i ↦ (f a i, decide (ε a i = -1)))
    (fun q : κ × Bool ↦ w q.1 * (if q.2 then (-1 : K) else 1))
  rw [mulHeight_fun_mul_eq hw hy, mulHeight_boolSign, mul_one] at key
  refine le_trans (le_of_eq ?_) key
  congr 1
  funext i
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hd : ε a i = -1
  · rw [show decide (ε a i = -1) = true from decide_eq_true hd]
    simp [hd]
  · rw [show decide (ε a i = -1) = false from decide_eq_false hd]
    rcases hε a i with h | h
    · simp [h]
    · exact absurd h hd

end Height

namespace Matrix

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {m n p m' n' : Type*}

/-- **The height of a matrix** is the height of the tuple of its **entries** (Bombieri–Gubler
2.9.8). The height of its row space — the height of the tuple of maximal minors, `H(A)` in
Bombieri–Vaaler — is a height on a Grassmannian and is never called the height of `A` here. -/
noncomputable def mulHeight (A : Matrix m n K) : ℝ :=
  Height.mulHeight fun q : m × n ↦ A q.1 q.2

/-- The logarithmic height of a matrix. As everywhere in this development, the logarithmic height
is *defined* as the logarithm of the multiplicative one and never independently. -/
noncomputable def logHeight (A : Matrix m n K) : ℝ := log (mulHeight A)

theorem logHeight_eq_log_mulHeight (A : Matrix m n K) : logHeight A = log (mulHeight A) := rfl

theorem logHeight_eq (A : Matrix m n K) :
    logHeight A = Height.logHeight fun q : m × n ↦ A q.1 q.2 := rfl

/-- **The affine height of a matrix**: the height of the tuple of its entries with a coordinate
`1` appended, `Height.mulHeightAff` of the entries. Unlike `Matrix.mulHeight` it is not invariant
under scaling, which is exactly what a bound on the determinant needs. -/
noncomputable def mulHeightAff (A : Matrix m n K) : ℝ :=
  Height.mulHeightAff fun q : m × n ↦ A q.1 q.2

/-- The logarithmic affine height of a matrix. -/
noncomputable def logHeightAff (A : Matrix m n K) : ℝ := log (mulHeightAff A)

theorem logHeightAff_eq_log_mulHeightAff (A : Matrix m n K) :
    logHeightAff A = log (mulHeightAff A) :=
  rfl

@[simp]
theorem mulHeight_zero : mulHeight (0 : Matrix m n K) = 1 := Height.mulHeight_zero

@[simp]
theorem logHeight_zero : logHeight (0 : Matrix m n K) = 0 := by
  rw [logHeight_eq_log_mulHeight, mulHeight_zero, log_one]

theorem mulHeight_neg (A : Matrix m n K) : mulHeight (-A) = mulHeight A :=
  Height.mulHeight_neg _

theorem logHeight_neg (A : Matrix m n K) : logHeight (-A) = logHeight A := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_neg]

/-- The height of a matrix is invariant under transpose: transposing re-indexes the entries by
`Equiv.prodComm`. -/
theorem mulHeight_transpose (A : Matrix m n K) : mulHeight Aᵀ = mulHeight A :=
  Height.mulHeight_comp_equiv (Equiv.prodComm n m) fun q : m × n ↦ A q.1 q.2

theorem logHeight_transpose (A : Matrix m n K) : logHeight Aᵀ = logHeight A := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_transpose]

/-- Re-indexing rows and columns by equivalences leaves the height unchanged; taking
`e` and `e'` to be permutations, the height is invariant under row and column permutations. -/
theorem mulHeight_submatrix_equiv (A : Matrix m n K) (e : m' ≃ m) (e' : n' ≃ n) :
    mulHeight (A.submatrix e e') = mulHeight A :=
  Height.mulHeight_comp_equiv (e.prodCongr e') fun q : m × n ↦ A q.1 q.2

theorem logHeight_submatrix_equiv (A : Matrix m n K) (e : m' ≃ m) (e' : n' ≃ n) :
    logHeight (A.submatrix e e') = logHeight A := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_submatrix_equiv]

section Basic

variable [Finite m] [Finite n]

theorem one_le_mulHeight (A : Matrix m n K) : 1 ≤ mulHeight A := Height.one_le_mulHeight _

theorem mulHeight_pos (A : Matrix m n K) : 0 < mulHeight A := Height.mulHeight_pos _

theorem mulHeight_ne_zero (A : Matrix m n K) : mulHeight A ≠ 0 := Height.mulHeight_ne_zero _

theorem logHeight_nonneg (A : Matrix m n K) : 0 ≤ logHeight A := Height.logHeight_nonneg _

theorem one_le_mulHeightAff (A : Matrix m n K) : 1 ≤ mulHeightAff A :=
  Height.one_le_mulHeightAff _

theorem mulHeightAff_pos (A : Matrix m n K) : 0 < mulHeightAff A := Height.mulHeightAff_pos _

theorem mulHeightAff_ne_zero (A : Matrix m n K) : mulHeightAff A ≠ 0 :=
  Height.mulHeightAff_ne_zero _

theorem logHeightAff_nonneg (A : Matrix m n K) : 0 ≤ logHeightAff A :=
  Height.logHeightAff_nonneg _

theorem mulHeight_le_mulHeightAff (A : Matrix m n K) : mulHeight A ≤ mulHeightAff A :=
  Height.mulHeight_le_mulHeightAff _

theorem logHeight_le_logHeightAff (A : Matrix m n K) : logHeight A ≤ logHeightAff A :=
  Height.logHeight_le_logHeightAff _

/-- The affine height of a column of `A` is at most the affine height of `A`: a column is a
sub-tuple of the entries, and the appended coordinate `1` is common to both. -/
theorem mulHeightAff_col_le (A : Matrix m n K) (j : n) :
    Height.mulHeightAff (fun i ↦ A i j) ≤ mulHeightAff A :=
  Height.mulHeightAff_comp_le (fun i ↦ (i, j)) fun q : m × n ↦ A q.1 q.2

theorem mulHeight_submatrix_le [Finite m'] [Finite n'] (A : Matrix m n K) (f : m' → m)
    (g : n' → n) : mulHeight (A.submatrix f g) ≤ mulHeight A :=
  Height.mulHeight_comp_le (Prod.map f g) fun q : m × n ↦ A q.1 q.2

theorem logHeight_submatrix_le [Finite m'] [Finite n'] (A : Matrix m n K) (f : m' → m)
    (g : n' → n) : logHeight (A.submatrix f g) ≤ logHeight A :=
  Height.logHeight_comp_le (Prod.map f g) fun q : m × n ↦ A q.1 q.2

theorem mulHeight_smul (A : Matrix m n K) {c : K} (hc : c ≠ 0) : mulHeight (c • A) = mulHeight A :=
  Height.mulHeight_smul_eq_mulHeight _ hc

theorem logHeight_smul (A : Matrix m n K) {c : K} (hc : c ≠ 0) : logHeight (c • A) = logHeight A :=
  by rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_smul _ hc]

end Basic

section Mul

variable [Finite m] [Fintype n] [Finite p]

/-- **The product bound** (Bombieri–Gubler 2.9.8). An entry of `A * B` is a sum of
`Fintype.card n` entries of the multiplication table of the entries of `A` and of `B`, so the
tuple sum bound of Layer 2.4 applies with `#s = Fintype.card n`, and the Segre relation evaluates
the height of that table as `mulHeight A * mulHeight B`.

`n` must be nonempty: for `n` empty `A * B = 0` has the junk height `1` against a right-hand side
of `0`. The constant is sharp, and its exponent `totalWeight K` is needed as soon as `K` has
degree `> 1`; both are the examples at the end of this file. In the Arakelov normalization the
constant disappears entirely, `Matrix.arakelovMulHeight_mul_le`. -/
theorem mulHeight_mul_le [Nonempty n] (A : Matrix m n K) (B : Matrix n p K) :
    mulHeight (A * B) ≤ (Fintype.card n : ℝ) ^ totalWeight K * (mulHeight A * mulHeight B) := by
  have hcard : (1 : ℝ) ≤ (Fintype.card n : ℝ) ^ totalWeight K :=
    one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
  have key := Height.mulHeight_sum_comp_le' (K := K) (ι := m × p) (α := n)
    (n := Fintype.card n) Fintype.card_pos (s := fun _ ↦ (univ : Finset n))
    (fun _ ↦ le_of_eq card_univ) (fun k q ↦ ((q.1, k), (k, q.2)))
    (fun r : (m × n) × (n × p) ↦ A r.1.1 r.1.2 * B r.2.1 r.2.2)
  have hL : (fun q : m × p ↦ ∑ k ∈ (univ : Finset n), A q.1 k * B k q.2)
      = fun q : m × p ↦ (A * B) q.1 q.2 := by
    ext q
    rw [Matrix.mul_apply]
  rw [hL] at key
  have hone : (1 : ℝ) ≤ (Fintype.card n : ℝ) ^ totalWeight K * (mulHeight A * mulHeight B) :=
    hcard.trans <| le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mulHeight _) (one_le_mulHeight _))
  rcases eq_or_ne (fun q : m × n ↦ A q.1 q.2) 0 with hA | hA
  · have hAB : A * B = 0 := by
      have : A = 0 := by ext i k; exact congrFun hA (i, k)
      simp [this]
    rwa [hAB, mulHeight_zero]
  rcases eq_or_ne (fun q : n × p ↦ B q.1 q.2) 0 with hB | hB
  · have hAB : A * B = 0 := by
      have : B = 0 := by ext k j; exact congrFun hB (k, j)
      simp [this]
    rwa [hAB, mulHeight_zero]
  rwa [Height.mulHeight_fun_mul_eq hA hB] at key

/-- The logarithmic form of `Matrix.mulHeight_mul_le`. -/
theorem logHeight_mul_le [Nonempty n] (A : Matrix m n K) (B : Matrix n p K) :
    logHeight (A * B) ≤ totalWeight K * log (Fintype.card n) + (logHeight A + logHeight B) := by
  have hcard : (0 : ℝ) < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos (α := n)
  simp only [logHeight_eq_log_mulHeight]
  refine (log_le_log (mulHeight_pos _) (mulHeight_mul_le A B)).trans_eq ?_
  rw [log_mul (pow_ne_zero _ hcard.ne') (mul_ne_zero (mulHeight_ne_zero A) (mulHeight_ne_zero B)),
    log_mul (mulHeight_ne_zero A) (mulHeight_ne_zero B), log_pow]

/-- **The action on tuples**, Mathlib's `Height.mulHeight_linearMap_apply_le` read through the
definition of `Matrix.mulHeight`. Nothing is reproved here. -/
theorem mulHeight_mulVec_le [Nonempty n] (A : Matrix m n K) (x : n → K) :
    Height.mulHeight (A.mulVec x)
      ≤ (Fintype.card n : ℝ) ^ totalWeight K * mulHeight A * Height.mulHeight x := by
  have := Height.mulHeight_linearMap_apply_le (fun q : m × n ↦ A q.1 q.2) x
  rwa [Nat.card_eq_fintype_card] at this

/-- The logarithmic form of `Matrix.mulHeight_mulVec_le`. -/
theorem logHeight_mulVec_le [Nonempty n] (A : Matrix m n K) (x : n → K) :
    Height.logHeight (A.mulVec x)
      ≤ totalWeight K * log (Fintype.card n) + (logHeight A + Height.logHeight x) := by
  have hcard : (0 : ℝ) < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos (α := n)
  simp only [logHeight_eq_log_mulHeight, Height.logHeight_eq_log_mulHeight]
  refine (log_le_log (Height.mulHeight_pos _) (mulHeight_mulVec_le A x)).trans_eq ?_
  rw [mul_assoc, log_mul (pow_ne_zero _ hcard.ne')
      (mul_ne_zero (mulHeight_ne_zero A) (Height.mulHeight_ne_zero x)),
    log_mul (mulHeight_ne_zero A) (Height.mulHeight_ne_zero x), log_pow]

end Mul

section Det

variable [Fintype n] [DecidableEq n]

/-- **The height of a determinant**, from the Leibniz expansion. The determinant is a sum of
`(Fintype.card n)!` products, one entry from each column, so the signed tuple sum bound applies to
the multiplication table of the affine columns and the Segre relation of
`Height.mulHeight_fun_prod_eq` evaluates its height as the product of the affine column heights.

The right-hand side cannot be made scaling-invariant: see
`Matrix.exists_not_mulHeight₁_det_le`. -/
theorem mulHeight₁_det_le (A : Matrix n n K) :
    Height.mulHeight₁ A.det ≤ (Nat.factorial (Fintype.card n) : ℝ) ^ totalWeight K
      * ∏ j, Height.mulHeightAff fun i ↦ A i j := by
  classical
  set x : n → Option n → K := fun j o ↦ o.elim 1 fun i ↦ A i j with hxdef
  have hxne : ∀ j, x j ≠ 0 := fun j ↦ Height.optionElim_one_ne_zero _
  set w : (n → Option n) → K := fun I ↦ ∏ j, x j (I j) with hwdef
  have hwh : Height.mulHeight w = ∏ j, Height.mulHeightAff fun i ↦ A i j :=
    Height.mulHeight_fun_prod_eq hxne
  set ee : Equiv.Perm n → Fin 2 → K := fun σ ↦ ![((Equiv.Perm.sign σ : ℤ) : K), 1] with heedef
  have hee : ∀ σ i, ee σ i = 1 ∨ ee σ i = -1 := by
    intro σ i
    fin_cases i
    · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [heedef, h]
    · simp [heedef]
  set s : Fin 2 → Finset (Equiv.Perm n) := ![Finset.univ, {1}] with hsdef
  have hcard : ∀ i, #(s i) ≤ Nat.factorial (Fintype.card n) := by
    intro i
    fin_cases i
    · simp [hsdef, Finset.card_univ, Fintype.card_perm]
    · simpa [hsdef] using (Nat.factorial_pos (Fintype.card n)).nat_succ_le
  set f : Equiv.Perm n → Fin 2 → (n → Option n) :=
    fun σ ↦ ![fun j ↦ some (σ j), fun _ ↦ none] with hfdef
  have key := Height.mulHeight_sum_sign_comp_le' (K := K) (Nat.factorial_pos (Fintype.card n))
    hcard hee f w
  have hval : (fun i ↦ ∑ a ∈ s i, ee a i * w (f a i)) = ![A.det, 1] := by
    ext i
    fin_cases i
    · simp [hsdef, hwdef, hxdef, heedef, hfdef, Matrix.det_apply']
    · simp [hsdef, hwdef, hxdef, heedef, hfdef]
  rw [hval, hwh] at key
  rwa [Height.mulHeight₁_eq_mulHeight]

/-- The logarithmic form of `Matrix.mulHeight₁_det_le`. -/
theorem logHeight₁_det_le (A : Matrix n n K) :
    Height.logHeight₁ A.det ≤ totalWeight K * log (Nat.factorial (Fintype.card n))
      + ∑ j, Height.logHeightAff fun i ↦ A i j := by
  have hf : (0 : ℝ) < Nat.factorial (Fintype.card n) := by
    exact_mod_cast Nat.factorial_pos (Fintype.card n)
  simp only [Height.logHeight₁_eq_log_mulHeight₁, Height.logHeightAff_eq_log_mulHeightAff]
  rw [← log_prod fun j _ ↦ Height.mulHeightAff_ne_zero (fun i ↦ A i j)]
  refine (log_le_log (Height.mulHeight₁_pos _) (mulHeight₁_det_le A)).trans_eq ?_
  rw [log_mul (pow_ne_zero _ hf.ne')
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Height.mulHeightAff_ne_zero _), log_pow]

/-- `Matrix.mulHeight₁_det_le` with the affine height of the whole matrix in place of the affine
heights of its columns. This is the form the roadmap states, except that the height on the right
is the affine one. -/
theorem mulHeight₁_det_le_mulHeightAff_pow (A : Matrix n n K) :
    Height.mulHeight₁ A.det ≤ (Nat.factorial (Fintype.card n) : ℝ) ^ totalWeight K
      * mulHeightAff A ^ Fintype.card n := by
  refine (mulHeight₁_det_le A).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc ∏ j, Height.mulHeightAff (fun i ↦ A i j) ≤ ∏ _j : n, mulHeightAff A :=
        Finset.prod_le_prod₀ (fun j _ ↦ (Height.mulHeightAff_pos _).le)
          fun j _ ↦ mulHeightAff_col_le A j
    _ = mulHeightAff A ^ Fintype.card n := by rw [Finset.prod_const, Finset.card_univ]

/-- The logarithmic form of `Matrix.mulHeight₁_det_le_mulHeightAff_pow`. -/
theorem logHeight₁_det_le_mulHeightAff_pow (A : Matrix n n K) :
    Height.logHeight₁ A.det ≤ totalWeight K * log (Nat.factorial (Fintype.card n))
      + Fintype.card n * logHeightAff A := by
  have hf : (0 : ℝ) < Nat.factorial (Fintype.card n) := by
    exact_mod_cast Nat.factorial_pos (Fintype.card n)
  simp only [Height.logHeight₁_eq_log_mulHeight₁, logHeightAff_eq_log_mulHeightAff]
  refine (log_le_log (Height.mulHeight₁_pos _) (mulHeight₁_det_le_mulHeightAff_pow A)).trans_eq ?_
  rw [log_mul (pow_ne_zero _ hf.ne') (pow_ne_zero _ (mulHeightAff_ne_zero A)), log_pow, log_pow]

end Det

/-- **The determinant is not bounded by the projective height of the matrix.** For a `1 × 1`
matrix the index type is a subsingleton, so `mulHeight A = 1` whatever the entry is, while the
determinant is that entry. This is the same scaling obstruction as in Layer 2.4: `A ↦ c • A`
fixes `mulHeight A` and multiplies `A.det` by `c ^ n`. The affine height of
`Matrix.mulHeight₁_det_le` is what the statement needs. -/
theorem exists_not_mulHeight₁_det_le (c : ℝ) :
    ∃ A : Matrix (Fin 1) (Fin 1) ℚ, ¬ Height.mulHeight₁ A.det ≤ c * mulHeight A := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max c 1)
  have hN1 : (1 : ℝ) < N := (le_max_right c 1).trans_lt hN
  have hN0 : N ≠ 0 := by
    rintro rfl
    norm_num at hN1
  have : NeZero N := ⟨hN0⟩
  refine ⟨Matrix.of ![![(N : ℚ)]], ?_⟩
  rw [mulHeight, Height.mulHeight_eq_one_of_subsingleton, mul_one, Matrix.det_fin_one,
    show (Matrix.of ![![(N : ℚ)]] : Matrix (Fin 1) (Fin 1) ℚ) 0 0 = ((N : ℕ) : ℚ) from rfl,
    Rat.mulHeight₁_natCast]
  exact not_le.2 ((le_max_left c 1).trans_lt hN)

end Matrix

namespace Matrix

variable {K : Type*} [Field K] [NumberField K] {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

/-!
### Matrices in the Arakelov normalization

At an infinite place the local factor of the Arakelov height is the Frobenius norm of the matrix,
and Cauchy–Schwarz entry by entry makes it submultiplicative; at a finite place the sup norm is
submultiplicative by the ultrametric inequality. So the constant
`Fintype.card n ^ totalWeight K` of `Matrix.mulHeight_mul_le` disappears.
-/

/-- **The Arakelov height of a matrix**: the Arakelov height of the tuple of its entries, so the
Frobenius norm at each infinite place and the sup norm at each finite one. -/
noncomputable def arakelovMulHeight (A : Matrix m n K) : ℝ :=
  NumberField.arakelovMulHeight fun q : m × n ↦ A q.1 q.2

/-- The logarithmic Arakelov height of a matrix. -/
noncomputable def arakelovLogHeight (A : Matrix m n K) : ℝ := log (arakelovMulHeight A)

theorem arakelovLogHeight_eq_log_arakelovMulHeight (A : Matrix m n K) :
    arakelovLogHeight A = log (arakelovMulHeight A) :=
  rfl

@[simp]
theorem arakelovMulHeight_zero : arakelovMulHeight (0 : Matrix m n K) = 1 :=
  NumberField.arakelovMulHeight_zero

theorem one_le_arakelovMulHeight (A : Matrix m n K) : 1 ≤ arakelovMulHeight A :=
  NumberField.one_le_arakelovMulHeight _

theorem arakelovMulHeight_pos (A : Matrix m n K) : 0 < arakelovMulHeight A :=
  NumberField.arakelovMulHeight_pos _

theorem arakelovMulHeight_ne_zero (A : Matrix m n K) : arakelovMulHeight A ≠ 0 :=
  NumberField.arakelovMulHeight_ne_zero _

theorem arakelovLogHeight_nonneg (A : Matrix m n K) : 0 ≤ arakelovLogHeight A :=
  NumberField.arakelovLogHeight_nonneg _

theorem mulHeight_le_arakelovMulHeight (A : Matrix m n K) :
    mulHeight A ≤ arakelovMulHeight A :=
  NumberField.mulHeight_le_arakelovMulHeight _

omit [NumberField K] in
/-- Cauchy–Schwarz entry by entry at an infinite place: the squared Frobenius norm of `A * B` is
at most the product of those of `A` and of `B`. This is where the cardinality of the inner index
type is not paid. -/
private lemma sum_sq_mul_le (v : NumberField.InfinitePlace K) (A : Matrix m n K)
    (B : Matrix n p K) :
    ∑ q : m × p, v ((A * B) q.1 q.2) ^ 2
      ≤ (∑ r : m × n, v (A r.1 r.2) ^ 2) * ∑ t : n × p, v (B t.1 t.2) ^ 2 := by
  calc ∑ q : m × p, v ((A * B) q.1 q.2) ^ 2 = ∑ i, ∑ j, v ((A * B) i j) ^ 2 :=
        Fintype.sum_prod_type ..
    _ ≤ ∑ i, ∑ j, (∑ k, v (A i k) ^ 2) * ∑ k, v (B k j) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        calc v ((A * B) i j) ^ 2 = v (∑ k, A i k * B k j) ^ 2 := by rw [Matrix.mul_apply]
          _ ≤ (∑ k, v (A i k) * v (B k j)) ^ 2 := by
              gcongr ?_ ^ 2
              refine (v.1.sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
              exact map_mul ..
          _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ i, ∑ k, v (A i k) ^ 2) * ∑ j, ∑ k, v (B k j) ^ 2 := (Finset.sum_mul_sum ..).symm
    _ = (∑ r : m × n, v (A r.1 r.2) ^ 2) * ∑ t : n × p, v (B t.1 t.2) ^ 2 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        congr 1
        exact Finset.sum_comm

omit [NumberField K] [Fintype m] [Fintype p] in
/-- The ultrametric inequality at a finite place: the sup norm is submultiplicative on matrix
products. -/
private lemma iSup_mul_le [Finite m] [Finite p] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (A : Matrix m n K) (B : Matrix n p K) :
    ⨆ q : m × p, v ((A * B) q.1 q.2)
      ≤ (⨆ r : m × n, v (A r.1 r.2)) * ⨆ t : n × p, v (B t.1 t.2) := by
  have hA : (0 : ℝ) ≤ ⨆ r : m × n, v (A r.1 r.2) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hB : (0 : ℝ) ≤ ⨆ t : n × p, v (B t.1 t.2) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  rcases isEmpty_or_nonempty (m × p) with h | h
  · simpa using mul_nonneg hA hB
  refine ciSup_le fun q ↦ ?_
  rw [Matrix.mul_apply]
  refine hv.apply_sum_univ_le.trans ?_
  rcases isEmpty_or_nonempty n with hn | hn
  · simp
  refine ciSup_le fun k ↦ ?_
  rw [map_mul]
  gcongr
  · exact Finite.le_ciSup_of_le (q.1, k) le_rfl
  · exact Finite.le_ciSup_of_le (k, q.2) le_rfl

/-- **The Arakelov product bound, with constant `1`.** Against
`Fintype.card n ^ totalWeight K` for the sup-norm height of `Matrix.mulHeight_mul_le`, and with no
hypothesis on the index types at all — for `n` empty, `A * B = 0` has the junk height `1`, which
is at most the right-hand side. This is the matrix form of
`NumberField.arakelovMulHeight_linearMap_apply_le`. -/
theorem arakelovMulHeight_mul_le (A : Matrix m n K) (B : Matrix n p K) :
    arakelovMulHeight (A * B) ≤ arakelovMulHeight A * arakelovMulHeight B := by
  rcases eq_or_ne (fun q : m × p ↦ (A * B) q.1 q.2) 0 with h0 | h0
  · rw [arakelovMulHeight, h0, NumberField.arakelovMulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_arakelovMulHeight A) (one_le_arakelovMulHeight B)
  have hA : (fun r : m × n ↦ A r.1 r.2) ≠ 0 := by
    intro h
    have hA0 : A = 0 := by ext i k; exact congrFun h (i, k)
    exact h0 (funext fun q ↦ by simp [hA0])
  have hB : (fun t : n × p ↦ B t.1 t.2) ≠ 0 := by
    intro h
    have hB0 : B = 0 := by ext k j; exact congrFun h (k, j)
    exact h0 (funext fun q ↦ by simp [hB0])
  have hfinA :
      (fun v : NumberField.FinitePlace K ↦ ⨆ r : m × n, v (A r.1 r.2)).HasFiniteMulSupport :=
    Height.finiteSupSupport hA
  have hfinB :
      (fun v : NumberField.FinitePlace K ↦ ⨆ t : n × p, v (B t.1 t.2)).HasFiniteMulSupport :=
    Height.finiteSupSupport hB
  have hfin0 :
      (fun v : NumberField.FinitePlace K ↦ ⨆ q : m × p, v ((A * B) q.1 q.2)).HasFiniteMulSupport :=
    Height.finiteSupSupport h0
  rw [arakelovMulHeight, arakelovMulHeight, arakelovMulHeight,
    NumberField.arakelovMulHeight_eq h0, NumberField.arakelovMulHeight_eq hA,
    NumberField.arakelovMulHeight_eq hB, mul_mul_mul_comm]
  refine mul_le_mul ?_ ?_ ?_ ?_
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ ?_
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (sum_sq_mul_le v A B) (by positivity)
  · rw [← _root_.finprod_mul_distrib hfinA hfinB]
    exact finprod_le_finprod₀ hfin0 (fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
      (hfinA.mul hfinB) fun v ↦ iSup_mul_le (NumberField.FinitePlace.add_le v) A B
  · exact _root_.finprod_nonneg fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
  · positivity

/-- The logarithmic form of `Matrix.arakelovMulHeight_mul_le`: in the Arakelov normalization a
matrix product costs nothing beyond the two heights. -/
theorem arakelovLogHeight_mul_le (A : Matrix m n K) (B : Matrix n p K) :
    arakelovLogHeight (A * B) ≤ arakelovLogHeight A + arakelovLogHeight B := by
  simp only [arakelovLogHeight_eq_log_arakelovMulHeight]
  refine (log_le_log (arakelovMulHeight_pos _) (arakelovMulHeight_mul_le A B)).trans_eq ?_
  rw [log_mul (arakelovMulHeight_ne_zero A) (arakelovMulHeight_ne_zero B)]

/-- The action on tuples in the Arakelov normalization, from
`NumberField.arakelovMulHeight_linearMap_apply_le`. -/
theorem arakelovMulHeight_mulVec_le (A : Matrix m n K) (x : n → K) :
    NumberField.arakelovMulHeight (A.mulVec x)
      ≤ arakelovMulHeight A * NumberField.arakelovMulHeight x :=
  NumberField.arakelovMulHeight_linearMap_apply_le (fun q : m × n ↦ A q.1 q.2) x

/-- The logarithmic form of `Matrix.arakelovMulHeight_mulVec_le`. -/
theorem arakelovLogHeight_mulVec_le (A : Matrix m n K) (x : n → K) :
    NumberField.arakelovLogHeight (A.mulVec x)
      ≤ arakelovLogHeight A + NumberField.arakelovLogHeight x :=
  NumberField.arakelovLogHeight_linearMap_apply_le (fun q : m × n ↦ A q.1 q.2) x

end Matrix

/-!
### Examples

The tests that fix the constants of the product bound: that `Fintype.card n ^ totalWeight K` is
attained, that its *exponent* is needed as soon as `K` has degree `> 1` — the rejection test the
roadmap states over `ℚ(i)`, here for every number field at once — that `[Nonempty n]` cannot be
dropped, and that the Arakelov constant `1` is attained.
-/

section Examples

open Height NumberField

private def exA : Matrix (Fin 1) (Fin 2) ℚ := Matrix.of ![![1, 1]]

private def exB : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 0], ![1, 1]]

private lemma mulHeight_exA : Matrix.mulHeight exA = 1 := by
  have h : (fun q : Fin 1 × Fin 2 ↦ exA q.1 q.2) = 1 := by
    ext q
    obtain ⟨i, j⟩ := q
    fin_cases i
    fin_cases j <;> rfl
  rw [Matrix.mulHeight, h, mulHeight_one]

private lemma mulHeight_exB : Matrix.mulHeight exB = 1 := by
  have h : (fun q : Fin 2 × Fin 2 ↦ exB q.1 q.2)
      = ((↑) : ℤ → ℚ) ∘ fun q : Fin 2 × Fin 2 ↦ ![![1, 0], ![1, 1]] q.1 q.2 := by
    ext q
    obtain ⟨i, j⟩ := q
    fin_cases i <;> fin_cases j <;> rfl
  have hsup : (⨆ q : Fin 2 × Fin 2, |(![![1, 0], ![1, 1]] : Fin 2 → Fin 2 → ℤ) q.1 q.2|) = 1 :=
    le_antisymm
      (ciSup_le fun q ↦ by obtain ⟨i, j⟩ := q; fin_cases i <;> fin_cases j <;> decide)
      (Finite.le_ciSup_of_le (0, 0) (by decide))
  rw [Matrix.mulHeight, h, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hsup]
  norm_num

private lemma mulHeight_exA_mul_exB : Matrix.mulHeight (exA * exB) = 2 := by
  have h : (fun q : Fin 1 × Fin 2 ↦ (exA * exB) q.1 q.2)
      = ((↑) : ℤ → ℚ) ∘ fun q : Fin 1 × Fin 2 ↦ ![2, 1] q.2 := by
    ext q
    obtain ⟨i, j⟩ := q
    fin_cases i
    fin_cases j <;> norm_num [exA, exB, Matrix.mul_apply, Fin.sum_univ_two]
  have hsup : (⨆ q : Fin 1 × Fin 2, |(![2, 1] : Fin 2 → ℤ) q.2|) = 2 :=
    le_antisymm
      (ciSup_le fun q ↦ by
        obtain ⟨i, j⟩ := q
        fin_cases i
        fin_cases j <;> decide)
      (Finite.le_ciSup_of_le (0, 0) (by decide))
  rw [Matrix.mulHeight, h, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hsup]
  norm_num

/-- **Sharpness of the product bound over `ℚ`.** With `A = ![![1, 1]]` and
`B = ![![1, 0], ![1, 1]]` the product is `![![2, 1]]`, of height `2`, while both factors have
height `1` and `Fintype.card (Fin 2) ^ totalWeight ℚ = 2`. The constant of
`Matrix.mulHeight_mul_le` is attained. -/
example :
    Matrix.mulHeight (exA * exB) = 2 ∧ Matrix.mulHeight exA = 1 ∧ Matrix.mulHeight exB = 1
      ∧ (Fintype.card (Fin 2) : ℝ) ^ totalWeight ℚ = 2 := by
  have hw : totalWeight ℚ = 1 := by
    rw [NumberField.totalWeight_eq_finrank, Module.finrank_self]
  exact ⟨mulHeight_exA_mul_exB, mulHeight_exA, mulHeight_exB, by rw [hw]; norm_num⟩

private lemma mulHeight_map_eq {K : Type*} [Field K] [NumberField K] {m' n' : Type*} [Finite m']
    [Finite n'] (M : Matrix m' n' ℚ) :
    Matrix.mulHeight (M.map (algebraMap ℚ K)) = Matrix.mulHeight M ^ Module.finrank ℚ K := by
  have he : (fun q : m' × n' ↦ (M.map (algebraMap ℚ K)) q.1 q.2)
      = algebraMap ℚ K ∘ fun q : m' × n' ↦ M q.1 q.2 := rfl
  rw [Matrix.mulHeight, Matrix.mulHeight, he]
  exact (NumberField.mulHeight_pow_finrank _).symm

/-- **The exponent `totalWeight K` is needed.** Reading the same two matrices in a number field
`K` raises every height to the power `totalWeight K = [K : ℚ]`, so the product bound is attained
with the constant `2 ^ totalWeight K` and false with any smaller one. Over a quadratic field such
as `ℚ(i)` the absolute constant `Fintype.card (Fin 2) = 2` already fails, which is the roadmap's
`ℚ(i)` rejection test — here for every number field at once. -/
example (K : Type*) [Field K] [NumberField K] :
    Matrix.mulHeight (exA.map (algebraMap ℚ K) * exB.map (algebraMap ℚ K)) = 2 ^ totalWeight K
      ∧ Matrix.mulHeight (exA.map (algebraMap ℚ K)) = 1
      ∧ Matrix.mulHeight (exB.map (algebraMap ℚ K)) = 1 := by
  have hdeg : totalWeight K = Module.finrank ℚ K := NumberField.totalWeight_eq_finrank K
  refine ⟨?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, mulHeight_map_eq, mulHeight_exA_mul_exB, hdeg]
  · rw [mulHeight_map_eq, mulHeight_exA, one_pow]
  · rw [mulHeight_map_eq, mulHeight_exB, one_pow]

/-- **`[Nonempty n]` cannot be dropped from the product bound.** For `n` empty the product is the
zero matrix, of junk height `1`, while the right-hand side has the factor
`(Fintype.card n : ℝ) ^ totalWeight K = 0`. -/
example :
    ¬ Matrix.mulHeight ((0 : Matrix (Fin 1) (Fin 0) ℚ) * (0 : Matrix (Fin 0) (Fin 1) ℚ))
      ≤ (Fintype.card (Fin 0) : ℝ) ^ totalWeight ℚ
          * (Matrix.mulHeight (0 : Matrix (Fin 1) (Fin 0) ℚ)
              * Matrix.mulHeight (0 : Matrix (Fin 0) (Fin 1) ℚ)) := by
  have hw : totalWeight ℚ = 1 := by
    rw [NumberField.totalWeight_eq_finrank, Module.finrank_self]
  rw [Matrix.zero_mul, Matrix.mulHeight_zero, Matrix.mulHeight_zero, Matrix.mulHeight_zero, hw]
  norm_num

/-- **Sharpness of the Arakelov constant.** Multiplying by the `1 × 1` identity matrix changes
nothing, and the identity matrix has Arakelov height `1` because its index type is a
subsingleton; so `Matrix.arakelovMulHeight_mul_le` is an equality and the constant `1` cannot be
lowered. -/
example {K : Type*} [Field K] [NumberField K] {m : Type*} [Fintype m] (A : Matrix m (Fin 1) K) :
    Matrix.arakelovMulHeight (A * (1 : Matrix (Fin 1) (Fin 1) K))
      = Matrix.arakelovMulHeight A * Matrix.arakelovMulHeight (1 : Matrix (Fin 1) (Fin 1) K) := by
  have h1 : Matrix.arakelovMulHeight (1 : Matrix (Fin 1) (Fin 1) K) = 1 :=
    arakelovMulHeight_eq_one_of_subsingleton _
  rw [Matrix.mul_one, h1, mul_one]

end Examples

end

end Upstream12

-- Upstream file ArithmeticHeights/RowSpace.lean
section Upstream13
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Only the worked examples below mention `Matrix.mulHeight`, the height of the entries of
-- Layer 2.5, and they mention it in order to distinguish it from the height of the row space.


/-!
# The row space of a matrix and the height of its maximal minors

The dictionary between a matrix of full row rank and the subspace it spans: the Plücker
coordinates of the row space are the maximal minors, so the height of the row space is the height
of the tuple of minors, and left multiplication by an invertible matrix — a row operation — leaves
it unchanged. That invariance is what distinguishes the height of the row space from
`Matrix.mulHeight`, the height of the entries of Layer 2.5, and it is the reason Bombieri–Vaaler
can improve on the naïve Siegel bound.

## Main definitions

None, deliberately. The row space of `A` is `Submodule.span R (Set.range A.row)`, which is
Mathlib's `LinearMap.range A.vecMulLinear` by `range_vecMulLinear`, and the tuple of maximal minors
is `exteriorPower.plucker m A.row` of Layer 3.1. A third name for either would force every later
statement to choose between three spellings of one object.

## Main results

* `Matrix.plucker_row_eq_det_submatrix`: the Plücker coordinate of `A` at a set `s` of columns is
  the determinant of the submatrix on those columns, taken in increasing order. This is the index
  identification, and `Matrix.plucker_row_eq_det_submatrix_orderIso` restates it with
  `Finset.orderIsoOfFin` in place of `Finset.orderEmbOfFin`.
* `Matrix.plucker_row_mul`: `plucker m (U * A).row = U.det • plucker m A.row`, for *every* square
  `U` and over any commutative ring — Bombieri–Vaaler (2.5), and the quantitative form of the
  invariance.
* `Matrix.span_range_row_mul`: for `U` of unit determinant the row space itself is unchanged, whence
  `Matrix.mulHeight_span_range_row_mul` and its Arakelov and absolute companions.
* `Matrix.mulHeight_span_range_row` and `Matrix.arakelovMulHeight_span_range_row`: the height of the
  row space is the height of the tuple of maximal minors — `H(A)` and `H_Ar^row(A)` of the
  literature, neither of which is `Matrix.mulHeight A`.
* `Matrix.linearIndependent_row_iff_rank_eq` and
  `Matrix.linearIndependent_row_iff_plucker_row_ne_zero`: full row rank, in the two forms that the
  statements above take as a hypothesis.

## Implementation notes

The invariance under row operations is not a theorem about heights. `Matrix.span_range_row_mul` is
an equality of submodules, and every height statement below is one `congrArg` away from it,
because Layer 3.2 defines the height of a subspace as a function of the subspace alone. The
mathematical content sits in that span equality and, quantitatively, in `Matrix.plucker_row_mul`.

`Matrix.plucker_row_mul` needs no hypothesis on `U`, no field, and no expansion of an alternating
map along a matrix — which is fortunate, since Mathlib has no such expansion. The proof is Layer
3.1 used twice: `exteriorPower.plucker_fin_eq_det` says that the single Plücker coordinate of a
square family is its determinant, so the wedge of the rows of `U` is `U.det` times the wedge of the
standard basis; and `exteriorPower.plucker_eq_smul_iff` transports a proportionality of coordinate
tuples to one of wedges. `exteriorPower.map` then pushes the relation along `A.vecMulLinear`,
whose composition with the rows of `U` is the rows of `U * A` — by `rfl`.

## References

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Remark 2.8.7 for the dictionary, Definition 2.8.11 for the Arakelov normalization of the row-space
height, and 2.9.8 for the height of the entries, which is a different number and is Layer 2.5 here.
E. Bombieri and J. Vaaler, "On Siegel's lemma", *Inventiones Mathematicae* **73** (1983), 11–32,
equation (2.5), where the invariance is the statement that the height is intrinsic on the
Grassmannian. W. M. Schmidt, "On heights of algebraic subspaces and diophantine approximations",
*Annals of Mathematics* **85** (1967), 430–472, §1.

This is Layer 3.3 of the `ArithmeticHeights` roadmap.
-/

section

namespace Matrix

open Module Submodule exteriorPower

/-!
### The Plücker coordinates of a matrix are its maximal minors
-/

section Minors

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

/-- **The Plücker coordinates of a matrix are its maximal minors.** The coordinate at a set `s` of
`m` columns is the determinant of the submatrix on those columns, enumerated in increasing order.
The enumeration is Mathlib's `Finset.orderEmbOfFin`, the one `Set.powersetCard.ofFinEmbEquiv`
already fixes, so no later statement has to choose it again. -/
theorem plucker_row_eq_det_submatrix (A : Matrix (Fin m) ι R) (s : Set.powersetCard ι m) :
    plucker m A.row s =
      (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [plucker_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  rfl

/-- `Matrix.plucker_row_eq_det_submatrix` with `Finset.orderIsoOfFin` in place of
`Finset.orderEmbOfFin`; the two enumerations agree by `Finset.coe_orderIsoOfFin_apply`. -/
theorem plucker_row_eq_det_submatrix_orderIso (A : Matrix (Fin m) ι R)
    (s : Set.powersetCard ι m) :
    plucker m A.row s =
      (A.submatrix id fun j ↦
        (((s : Finset ι).orderIsoOfFin (Set.powersetCard.card_eq s) j : ι))).det := by
  rw [plucker_row_eq_det_submatrix]
  simp only [Finset.coe_orderIsoOfFin_apply]

end Minors

/-!
### Row operations multiply the Plücker coordinates by a determinant
-/

section RowOps

variable {R : Type*} [CommRing R] {ι : Type*} {m : ℕ}

/-- The rows of `U * A` are the rows of `U` read through `A`. -/
theorem row_mul_eq_comp (U : Matrix (Fin m) (Fin m) R) (A : Matrix (Fin m) ι R) :
    (U * A).row = ⇑A.vecMulLinear ∘ U.row :=
  rfl

/-- The rows of the identity matrix are the standard basis. -/
theorem row_one_eq_basisFun :
    (1 : Matrix (Fin m) (Fin m) R).row = ⇑(Pi.basisFun R (Fin m)) := by
  funext i j
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

/-- **The wedge of the rows of a square matrix is its determinant times the wedge of the standard
basis.** This is `exteriorPower.plucker_fin_eq_det` read through the injectivity of the coordinate
map on the top exterior power, which is a line. -/
theorem ιMulti_row_eq_det_smul (U : Matrix (Fin m) (Fin m) R) :
    ιMulti R m U.row = U.det • ιMulti R m (1 : Matrix (Fin m) (Fin m) R).row := by
  refine (plucker_eq_smul_iff ..).1 ?_
  funext s
  rw [plucker_fin_eq_det, Pi.smul_apply, plucker_fin_eq_det, smul_eq_mul,
    show of U.row = U from rfl, show of (1 : Matrix (Fin m) (Fin m) R).row = 1 from rfl,
    det_one, mul_one]

/-- **A row operation multiplies the wedge of the rows by the determinant.** -/
theorem ιMulti_row_mul (U : Matrix (Fin m) (Fin m) R) (A : Matrix (Fin m) ι R) :
    ιMulti R m (U * A).row = U.det • ιMulti R m A.row := by
  rw [row_mul_eq_comp U, ← map_apply_ιMulti, ιMulti_row_eq_det_smul U, map_smul,
    map_apply_ιMulti, ← row_mul_eq_comp 1, Matrix.one_mul]

end RowOps

section Plucker

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

/-- **A row operation multiplies the tuple of maximal minors by the determinant**
(Bombieri–Vaaler (2.5)). No hypothesis on `U` is needed: for `U` singular both sides vanish. -/
theorem plucker_row_mul (U : Matrix (Fin m) (Fin m) R) (A : Matrix (Fin m) ι R) :
    plucker m (U * A).row = U.det • plucker m A.row :=
  (plucker_eq_smul_iff ..).2 (ιMulti_row_mul U A)

end Plucker

/-!
### The row space
-/

section Span

variable {R : Type*} [CommRing R] {ι : Type*} {m : ℕ}
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Every row of `U * A` lies in the row space of `A`. -/
theorem span_range_row_mul_le (U : Matrix n n R) (A : Matrix n ι R) :
    span R (Set.range (U * A).row) ≤ span R (Set.range A.row) := by
  rw [← range_vecMulLinear A, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact ⟨U.row i, rfl⟩

/-- **A row operation does not change the row space.** Everything below about the height of a row
space is this equality followed by a `congrArg`, the height of Layer 3.2 being a function of the
subspace alone. The row index is an arbitrary finite type: Layer 5.6 multiplies by a
block-diagonal matrix whose rows are indexed by a product. -/
theorem span_range_row_mul {U : Matrix n n R} (hU : IsUnit U.det)
    (A : Matrix n ι R) :
    span R (Set.range (U * A).row) = span R (Set.range A.row) := by
  refine le_antisymm (span_range_row_mul_le U A) ?_
  calc span R (Set.range A.row)
      = span R (Set.range (U⁻¹ * (U * A)).row) := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul U hU, Matrix.one_mul]
    _ ≤ span R (Set.range (U * A).row) := span_range_row_mul_le _ _

@[simp]
theorem span_range_row_one : span R (Set.range (1 : Matrix (Fin m) (Fin m) R).row) = ⊤ := by
  rw [row_one_eq_basisFun]
  exact (Pi.basisFun R (Fin m)).span_eq

/-- A square matrix of unit determinant has the whole space as its row space. -/
theorem span_range_row_eq_top_of_isUnit {U : Matrix (Fin m) (Fin m) R} (hU : IsUnit U.det) :
    span R (Set.range U.row) = ⊤ := by
  have h := span_range_row_mul hU (1 : Matrix (Fin m) (Fin m) R)
  rwa [Matrix.mul_one, span_range_row_one] at h

end Span

/-!
### Full row rank
-/

section Rank

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {m : ℕ}

/-- **Full row rank**, in the form Mathlib's `Matrix.rank` takes. -/
theorem linearIndependent_row_iff_rank_eq (A : Matrix (Fin m) ι K) :
    LinearIndependent K A.row ↔ A.rank = m := by
  rw [rank_eq_finrank_span_row, linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin,
    Set.finrank]
  exact eq_comm

/-- **A matrix has a maximal independent family of rows, of size its rank**, spanning the same row
space: `f` picks out `R = rank A` of the rows, the submatrix on them has independent rows, and its
row space is that of `A`. This is what lets a bound in terms of the rows be paid `rank A` times
rather than once per row. -/
theorem exists_submatrix_row_linearIndependent (A : Matrix (Fin m) ι K) :
    ∃ (R : ℕ) (f : Fin R → Fin m), A.rank = R ∧
      LinearIndependent K (A.submatrix f id).row ∧
      span K (Set.range (A.submatrix f id).row) = span K (Set.range A.row) := by
  classical
  obtain ⟨b, -, -, hsp, hind⟩ :=
    exists_linearIndepOn_extension (K := K) (v := A.row) (linearIndepOn_empty K A.row)
      (Set.empty_subset (Set.univ : Set (Fin m)))
  set s : Finset (Fin m) := b.toFinset with hs
  set R : ℕ := s.card with hR
  set E : Fin R ≃ ↥b :=
    (s.orderIsoOfFin hR.symm).toEquiv.trans (Equiv.subtypeEquivRight fun x ↦ Set.mem_toFinset)
    with hE
  have hindB : LinearIndependent K (A.submatrix (fun i ↦ (E i : Fin m)) id).row :=
    hind.comp E E.injective
  have hrange : Set.range (fun i : Fin R ↦ ((E i : Fin m))) = b := by
    rw [show (fun i : Fin R ↦ ((E i : Fin m))) = Subtype.val ∘ E from rfl,
      Set.range_comp, E.range_eq_univ, Set.image_univ, Subtype.range_coe]
  have himg : Set.range (A.submatrix (fun i ↦ (E i : Fin m)) id).row = A.row '' b := by
    rw [show (A.submatrix (fun i ↦ (E i : Fin m)) id).row
        = A.row ∘ (fun i : Fin R ↦ ((E i : Fin m))) from rfl, Set.range_comp, hrange]
  have hspanB : span K (Set.range (A.submatrix (fun i ↦ (E i : Fin m)) id).row)
      = span K (Set.range A.row) := by
    rw [himg]
    refine le_antisymm (span_mono ?_) (span_le.2 ?_)
    · rintro _ ⟨x, -, rfl⟩
      exact ⟨x, rfl⟩
    · rw [← Set.image_univ]
      exact hsp
  refine ⟨R, fun i ↦ (E i : Fin m), ?_, hindB, hspanB⟩
  rw [rank_eq_finrank_span_row, ← hspanB, finrank_span_eq_card hindB, Fintype.card_fin]

/-- **Full row rank, in minors**: a matrix has independent rows exactly when some maximal minor is
nonzero. This is `exteriorPower.plucker_eq_zero_iff` of Layer 3.1, and it is what makes the height
of the row space a statement about a nonzero tuple. -/
theorem linearIndependent_row_iff_plucker_row_ne_zero [LinearOrder ι] (A : Matrix (Fin m) ι K) :
    LinearIndependent K A.row ↔ plucker m A.row ≠ 0 := by
  rw [ne_eq, plucker_eq_zero_iff, not_not]

end Rank

/-!
### The height of the row space
-/

section Height

variable {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*} [Fintype ι]
  [LinearOrder ι] {m : ℕ} {A : Matrix (Fin m) ι K} {U : Matrix (Fin m) (Fin m) K}

/-- **The height of the row space is the height of the tuple of maximal minors** (Bombieri–Gubler,
Remark 2.8.7). This is `H(A)` of Bombieri–Vaaler, and it is not `Matrix.mulHeight A`, which is the
height of the entries. -/
theorem mulHeight_span_range_row (hA : LinearIndependent K A.row) :
    (span K (Set.range A.row)).mulHeight =
      Height.mulHeight fun s : Set.powersetCard ι m ↦
        (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [Submodule.mulHeight_span_range hA]
  exact congrArg _ (funext (plucker_row_eq_det_submatrix A))

/-- The logarithmic form of `Matrix.mulHeight_span_range_row`. -/
theorem logHeight_span_range_row (hA : LinearIndependent K A.row) :
    (span K (Set.range A.row)).logHeight =
      Height.logHeight fun s : Set.powersetCard ι m ↦
        (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [Submodule.logHeight_span_range hA]
  exact congrArg _ (funext (plucker_row_eq_det_submatrix A))

/-- **The height of the row space is invariant under row operations** (Bombieri–Vaaler (2.5)): it
is a height on the Grassmannian and not a property of the matrix. -/
theorem mulHeight_span_range_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    (span K (Set.range (U * A).row)).mulHeight = (span K (Set.range A.row)).mulHeight :=
  congrArg _ (span_range_row_mul hU A)

/-- The logarithmic form of `Matrix.mulHeight_span_range_row_mul`. -/
theorem logHeight_span_range_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    (span K (Set.range (U * A).row)).logHeight = (span K (Set.range A.row)).logHeight :=
  congrArg _ (span_range_row_mul hU A)

/-- The same invariance read on the tuple of minors rather than on the subspace: a row operation
scales it by `U.det`, and the projective height does not see a scalar. -/
theorem mulHeight_plucker_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    Height.mulHeight (plucker m (U * A).row) = Height.mulHeight (plucker m A.row) := by
  rw [plucker_row_mul, Height.mulHeight_smul_eq_mulHeight _ hU.ne_zero]

/-- The logarithmic form of `Matrix.mulHeight_plucker_row_mul`. -/
theorem logHeight_plucker_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    Height.logHeight (plucker m (U * A).row) = Height.logHeight (plucker m A.row) :=
  congrArg Real.log (mulHeight_plucker_row_mul hU A)

end Height

section ArakelovHeight

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}
  {A : Matrix (Fin m) ι K} {U : Matrix (Fin m) (Fin m) K}

/-- **The Arakelov height of the row space is the Arakelov height of the tuple of maximal minors**,
`H_Ar^row(A)` of Bombieri–Gubler Definition 2.8.11, which is the normalization the Siegel-lemma
constants of Layer 5 are stated in. -/
theorem arakelovMulHeight_span_range_row (hA : LinearIndependent K A.row) :
    (span K (Set.range A.row)).arakelovMulHeight =
      NumberField.arakelovMulHeight fun s : Set.powersetCard ι m ↦
        (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [Submodule.arakelovMulHeight_span_range hA]
  exact congrArg _ (funext (plucker_row_eq_det_submatrix A))

/-- The logarithmic form of `Matrix.arakelovMulHeight_span_range_row`. -/
theorem arakelovLogHeight_span_range_row (hA : LinearIndependent K A.row) :
    (span K (Set.range A.row)).arakelovLogHeight =
      NumberField.arakelovLogHeight fun s : Set.powersetCard ι m ↦
        (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [Submodule.arakelovLogHeight_span_range hA]
  exact congrArg _ (funext (plucker_row_eq_det_submatrix A))

theorem arakelovMulHeight_span_range_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    (span K (Set.range (U * A).row)).arakelovMulHeight =
      (span K (Set.range A.row)).arakelovMulHeight :=
  congrArg _ (span_range_row_mul hU A)

theorem arakelovLogHeight_span_range_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    (span K (Set.range (U * A).row)).arakelovLogHeight =
      (span K (Set.range A.row)).arakelovLogHeight :=
  congrArg _ (span_range_row_mul hU A)

end ArakelovHeight

section AbsoluteHeight

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {ι : Type*} [Fintype ι]
  [LinearOrder ι] {m : ℕ} {A : Matrix (Fin m) ι K} {U : Matrix (Fin m) (Fin m) K}

/-- **The absolute height of the row space is the absolute height of the tuple of maximal
minors**, `H(A)` of Bombieri–Vaaler in their own normalization. -/
theorem absMulHeight_span_range_row (hA : LinearIndependent K A.row) :
    (span K (Set.range A.row)).absMulHeight =
      NumberField.absMulHeight fun s : Set.powersetCard ι m ↦
        (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [Submodule.absMulHeight_span_range hA]
  exact congrArg _ (funext (plucker_row_eq_det_submatrix A))

/-- The logarithmic form of `Matrix.absMulHeight_span_range_row`. -/
theorem absLogHeight_span_range_row (hA : LinearIndependent K A.row) :
    (span K (Set.range A.row)).absLogHeight =
      NumberField.absLogHeight fun s : Set.powersetCard ι m ↦
        (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [Submodule.absLogHeight_span_range hA]
  exact congrArg _ (funext (plucker_row_eq_det_submatrix A))

theorem absMulHeight_span_range_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    (span K (Set.range (U * A).row)).absMulHeight = (span K (Set.range A.row)).absMulHeight :=
  congrArg _ (span_range_row_mul hU A)

theorem absLogHeight_span_range_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    (span K (Set.range (U * A).row)).absLogHeight = (span K (Set.range A.row)).absLogHeight :=
  congrArg _ (span_range_row_mul hU A)

end AbsoluteHeight

end Matrix

/-!
### Worked examples
-/

section Examples

open Matrix Submodule exteriorPower

/-- **Acceptance test: the index identification.** The three maximal minors of a `2 × 3` matrix,
at the three two-element column sets. The columns of each set are taken in increasing order, so
the minor at `{1, 2}` is `0 · 3 − 2 · 1 = −2` and not its negative; a construction that enumerated
a column set in any other order is refuted here. -/
example :
    plucker 2 (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row
        ⟨{0, 1}, Set.powersetCard.mem_iff.2 (by decide)⟩ = 1 ∧
      plucker 2 (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row
        ⟨{0, 2}, Set.powersetCard.mem_iff.2 (by decide)⟩ = 3 ∧
      plucker 2 (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row
        ⟨{1, 2}, Set.powersetCard.mem_iff.2 (by decide)⟩ = -2 := by
  have h01 : ⇑(({0, 1} : Finset (Fin 3)).orderEmbOfFin (by decide)) = ![0, 1] :=
    (Finset.orderEmbOfFin_unique _ (by decide) (by decide)).symm
  have h02 : ⇑(({0, 2} : Finset (Fin 3)).orderEmbOfFin (by decide)) = ![0, 2] :=
    (Finset.orderEmbOfFin_unique _ (by decide) (by decide)).symm
  have h12 : ⇑(({1, 2} : Finset (Fin 3)).orderEmbOfFin (by decide)) = ![1, 2] :=
    (Finset.orderEmbOfFin_unique _ (by decide) (by decide)).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.plucker_row_eq_det_submatrix, h01, Matrix.det_fin_two]
    norm_num
  · rw [Matrix.plucker_row_eq_det_submatrix, h02, Matrix.det_fin_two]
    norm_num
  · rw [Matrix.plucker_row_eq_det_submatrix, h12, Matrix.det_fin_two]
    norm_num

/-- **Rejection test: the height of the entries is not a height on the Grassmannian.** A row
operation leaves the row space, and hence its height, alone, while it changes the height of the
entries: adding three times the first row of the identity to the second turns a matrix of height
`1` into one of height `3`. This is why the naïve Siegel bound, which is stated in terms of the
entries, is not invariant, and why Bombieri–Vaaler state theirs in terms of the row space. -/
example : ∃ U A : Matrix (Fin 2) (Fin 2) ℚ, IsUnit U.det ∧
    (span ℚ (Set.range (U * A).row)).mulHeight = (span ℚ (Set.range A.row)).mulHeight ∧
    Matrix.mulHeight (U * A) ≠ Matrix.mulHeight A := by
  obtain ⟨U, hUdef⟩ : ∃ U : Matrix (Fin 2) (Fin 2) ℚ, ∀ i j, U i j = ![![1, 0], ![3, 1]] i j :=
    ⟨Matrix.of ![![1, 0], ![3, 1]], fun _ _ ↦ rfl⟩
  have hU : IsUnit U.det := by
    rw [Matrix.det_fin_two]
    simp only [hUdef]
    norm_num
  have h1 : Matrix.mulHeight (1 : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by
    have hx : Matrix.mulHeight (1 : Matrix (Fin 2) (Fin 2) ℚ)
        = Height.mulHeight (((↑) : ℤ → ℚ) ∘
          fun q : Fin 2 × Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℤ) q.1 q.2) := by
      refine congrArg Height.mulHeight (funext fun q ↦ ?_)
      obtain ⟨i, j⟩ := q
      fin_cases i <;> fin_cases j <;> simp
    have hs : (⨆ q : Fin 2 × Fin 2, |(1 : Matrix (Fin 2) (Fin 2) ℤ) q.1 q.2|) = 1 := by
      refine le_antisymm (ciSup_le fun q ↦ ?_)
        (le_ciSup_of_le (Finite.bddAbove_range _) (0, 0) (by simp))
      obtain ⟨i, j⟩ := q
      fin_cases i <;> fin_cases j <;> simp
    rw [hx, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hs]
    norm_num
  have h3 : Matrix.mulHeight U = 3 := by
    have hx : Matrix.mulHeight U = Height.mulHeight (((↑) : ℤ → ℚ) ∘
        fun q : Fin 2 × Fin 2 ↦ (![![1, 0], ![3, 1]] : Matrix (Fin 2) (Fin 2) ℤ) q.1 q.2) := by
      refine congrArg Height.mulHeight (funext fun q ↦ ?_)
      obtain ⟨i, j⟩ := q
      rw [hUdef]
      fin_cases i <;> fin_cases j <;> simp
    have hs : (⨆ q : Fin 2 × Fin 2, |(![![1, 0], ![3, 1]] : Matrix (Fin 2) (Fin 2) ℤ) q.1 q.2|)
        = 3 := by
      refine le_antisymm (ciSup_le fun q ↦ ?_)
        (le_ciSup_of_le (Finite.bddAbove_range _) (1, 0) (by norm_num))
      obtain ⟨i, j⟩ := q
      fin_cases i <;> fin_cases j <;> norm_num
    rw [hx, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hs]
    norm_num
  refine ⟨U, 1, hU, Matrix.mulHeight_span_range_row_mul hU 1, ?_⟩
  rw [Matrix.mul_one, h1, h3]
  norm_num

/-- **Conformance.** The milestone's three statements: the height of the row space is the height of
the tuple of maximal minors, it is invariant under row operations, and the two Mathlib spellings of
the row space agree. -/
example {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*} [Fintype ι]
    [LinearOrder ι] {m : ℕ} (A : Matrix (Fin m) ι K) (hA : LinearIndependent K A.row)
    {U : Matrix (Fin m) (Fin m) K} (hU : IsUnit U.det) :
    (span K (Set.range A.row)).mulHeight = Height.mulHeight (plucker m A.row) ∧
      (span K (Set.range (U * A).row)).mulHeight = (span K (Set.range A.row)).mulHeight ∧
      LinearMap.range A.vecMulLinear = span K (Set.range A.row) :=
  ⟨Submodule.mulHeight_span_range hA, Matrix.mulHeight_span_range_row_mul hU A,
    range_vecMulLinear A⟩

end Examples

end

end Upstream13

-- Upstream file ArithmeticHeights/Duality.lean
section Upstream14
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





-- Used only inside proofs: the complement of a subspace and the basis it produces, the dual
-- basis, the dimension of an annihilator, and the two-sided inverse of a square matrix.





/-!
# The duality theorem for the height of a subspace

A subspace and its annihilator have the same height. This is W. M. Schmidt's theorem: the Plücker
coordinates of the annihilator are those of the subspace read at the complementary index, up to a
sign at each index and one common nonzero factor, and every height in this development is
insensitive to exactly that much — a signed reindexing and a scalar.

## Main results

* `Submodule.mulHeight_comap_piEquiv_dualAnnihilator`, with its Arakelov and absolute companions
  `Submodule.arakelovMulHeight_comap_piEquiv_dualAnnihilator` and
  `Submodule.absMulHeight_comap_piEquiv_dualAnnihilator` and every logarithmic form: **the duality
  theorem**, the height of `V` against the height of its annihilator, transported back to `ι → K`
  along the standard basis.
* `Matrix.mulHeight_ker_mulVecLin` and its five companions: **the height of a subspace is the
  height of any matrix cutting it out** (Bombieri–Gubler, Corollary 2.8.12) — the solution space of
  `A x = 0` and the row space of `A` have the same height. This is the form Layer 5 consumes.
* `Submodule.exists_plucker_eq_plucker_compl`: the coordinate statement behind both. A subspace and
  its annihilator have bases whose Plücker coordinates agree at complementary indices up to a sign
  and one common nonzero factor — Schmidt's involution `τ`.
* `Submodule.mem_comap_piEquiv_dualAnnihilator`: the transported annihilator is the orthogonal
  complement for the standard bilinear form, and
  `Submodule.eq_comap_piEquiv_dualAnnihilator_of_forall_dotProduct_eq_zero` is that reading as a
  way into the theorems above. `Submodule.comap_piEquiv_dualAnnihilator_eq_map` is the same
  subspace in the other spelling, the `map` along the inverse identification.
* `Height.mulHeight_eq_of_forall_eq_or_eq_neg` and its Arakelov and absolute companions: no height
  in this development sees a change of sign in a coordinate. These are statements about Mathlib's
  heights and belong upstream.

## Implementation notes

The annihilator lives in the dual space, so it is transported back to `ι → K` along
`Module.piEquiv ι K K`, whose value at `x` is the functional `v ↦ v ⬝ᵥ x`; the transported
annihilator is therefore the orthogonal complement of `V` for the standard bilinear form.
`Submodule.comap_piEquiv_dualAnnihilator_eq_map` turns the `comap` used here into the `map` along
the inverse equivalence, which is the other spelling in use.

⚠ The annihilator and not the orthogonal complement is what the *proof* must use, even though the
two are identified here. Over a field that is not formally real the two summands `V` and `V^⊥` can
meet — over `ℚ(i)`, the line spanned by `(1, i)` is its own orthogonal complement — so the matrix
whose rows are a basis of `V` stacked on a basis of `V^⊥` is singular, and every argument through
its determinant fails. The proof below is stated for a *complement* `W` of `V`, which always
exists, and reaches the annihilator through the dual basis.

The proof is elementary, and in particular uses neither a Laplace expansion along a block of rows
nor Jacobi's identity for the complementary minors of an inverse, neither of which Mathlib has.
Instead: let the rows of `C` be a basis of `ι → K` whose first block is a basis of `V`, and let the
rows of `D` be the dual basis read back in `ι → K`, so that `C * Dᵀ = 1`. For a set `s` of `k`
columns, multiply `C` by the matrix whose first `k` columns are the standard basis vectors at `s`
and whose remaining columns are the second block of `Dᵀ`. The product is block triangular with the
`s`-minor of the first block of `C` in one corner and an identity in the other, while the second
factor, read through the enumeration of `ι` that lists `s` and then its complement, is block
triangular with the complementary minor of the second block of `D` in one corner. Two applications
of `Matrix.det_fromBlocks_zero₁₂` and `Matrix.det_fromBlocks_zero₂₁` give the identity, and the
factor that appears is the determinant of `C` read through that enumeration, which depends on `s`
only through a permutation sign (`Matrix.det_permute'`).

## References

W. M. Schmidt, *On heights of algebraic subspaces and diophantine approximations*, Annals of
Mathematics 85 (1967), §1, equations (2) and (4), where the involution on Grassmann coordinates
that reverses the index order and attaches a sign is what makes the theorem hold in every
normalization at once. E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge
University Press (2006), Proposition 2.8.10 and Corollary 2.8.12. The underlying linear algebra is
Hindry–Silverman, *Diophantine Geometry: An Introduction*, Exercise A.1.11(c).

This is Layer 3.5 of the `ArithmeticHeights` roadmap.
-/

section

open Finset Module Set.powersetCard exteriorPower

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*}

/-- **A change of sign in a coordinate does not change the height.** Every absolute value takes
the same value at `x` and at `-x`, and the tuple is zero exactly when the original is, so both
the displayed product and the junk value are unchanged. This is the invariance that the duality
theorem of Layer 3.5 needs, the Plücker coordinates of an annihilator carrying a sign that depends
on the index. -/
theorem mulHeight_eq_of_forall_eq_or_eq_neg {x y : ι → K} (h : ∀ i, y i = x i ∨ y i = -x i) :
    mulHeight y = mulHeight x := by
  have hv (v : AbsoluteValue K ℝ) (i : ι) : v (y i) = v (x i) := by
    rcases h i with hi | hi
    · rw [hi]
    · rw [hi, v.map_neg]
  have hzero : y = 0 ↔ x = 0 := by
    simp only [funext_iff, Pi.zero_apply]
    refine ⟨fun h0 i ↦ ?_, fun h0 i ↦ ?_⟩ <;> rcases h i with hi | hi
    · rw [← hi]; exact h0 i
    · have := h0 i; rw [hi, neg_eq_zero] at this; exact this
    · rw [hi, h0 i]
    · rw [hi, h0 i, neg_zero]
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hzero.2 rfl]
  · have hy : y ≠ 0 := fun h0 ↦ hx (hzero.1 h0)
    rw [mulHeight_eq hx, mulHeight_eq hy]
    congr 1
    · exact congrArg Multiset.prod (Multiset.map_congr rfl fun v _ ↦ iSup_congr (hv v))
    · exact finprod_congr fun v ↦ iSup_congr (hv v.val)

/-- The logarithmic form of `Height.mulHeight_eq_of_forall_eq_or_eq_neg`. -/
theorem logHeight_eq_of_forall_eq_or_eq_neg {x y : ι → K} (h : ∀ i, y i = x i ∨ y i = -x i) :
    logHeight y = logHeight x := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    mulHeight_eq_of_forall_eq_or_eq_neg h]

end Height

namespace NumberField

variable {K : Type*} [Field K] {ι : Type*}

section Arakelov

variable [NumberField K] [Fintype ι]

/-- **A change of sign in a coordinate does not change the Arakelov height** either: the
archimedean factor is a sum of squares of absolute values and the finite factor a supremum of
absolute values, and neither sees a sign. -/
theorem arakelovMulHeight_eq_of_forall_eq_or_eq_neg {x y : ι → K}
    (h : ∀ i, y i = x i ∨ y i = -x i) : arakelovMulHeight y = arakelovMulHeight x := by
  have hinf (v : InfinitePlace K) (i : ι) : v (y i) = v (x i) := by
    rcases h i with hi | hi
    · rw [hi]
    · rw [hi]; exact v.1.map_neg _
  have hfin (v : FinitePlace K) (i : ι) : v (y i) = v (x i) := by
    rcases h i with hi | hi
    · rw [hi]
    · rw [hi]; simp
  have hzero : y = 0 ↔ x = 0 := by
    simp only [funext_iff, Pi.zero_apply]
    refine ⟨fun h0 i ↦ ?_, fun h0 i ↦ ?_⟩ <;> rcases h i with hi | hi
    · rw [← hi]; exact h0 i
    · have := h0 i; rw [hi, neg_eq_zero] at this; exact this
    · rw [hi, h0 i]
    · rw [hi, h0 i, neg_zero]
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hzero.2 rfl]
  · have hy : y ≠ 0 := fun h0 ↦ hx (hzero.1 h0)
    rw [arakelovMulHeight_eq hx, arakelovMulHeight_eq hy]
    congr 1
    · exact Finset.prod_congr rfl fun v _ ↦ by
        rw [Finset.sum_congr rfl fun i _ ↦ by rw [hinf v i]]
    · exact finprod_congr fun v ↦ iSup_congr (hfin v)

/-- The logarithmic form of `NumberField.arakelovMulHeight_eq_of_forall_eq_or_eq_neg`. -/
theorem arakelovLogHeight_eq_of_forall_eq_or_eq_neg {x y : ι → K}
    (h : ∀ i, y i = x i ∨ y i = -x i) : arakelovLogHeight y = arakelovLogHeight x := by
  rw [arakelovLogHeight, arakelovLogHeight, arakelovMulHeight_eq_of_forall_eq_or_eq_neg h]

end Arakelov

section Absolute

variable [CharZero K] [Finite ι]

/-- **A change of sign in a coordinate does not change the absolute height.** The coordinates of
`y` lie in the field generated by those of `x` and conversely, so the two are computed in one and
the same number field, where the relative statement applies. -/
theorem absMulHeight_eq_of_forall_eq_or_eq_neg {x y : ι → K} (h : ∀ i, y i = x i ∨ y i = -x i) :
    absMulHeight y = absMulHeight x := by
  by_cases hx : ∀ i, IsIntegral ℚ (x i)
  · have hmem (i : ι) : y i ∈ IntermediateField.adjoin ℚ (Set.range x) := by
      rcases h i with hi | hi
      · exact hi ▸ IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
      · exact hi ▸ neg_mem (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩)
    have hmemx (i : ι) : x i ∈ IntermediateField.adjoin ℚ (Set.range x) :=
      IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range x)) :=
      IntermediateField.finiteDimensional_adjoin fun z hz ↦ by
        obtain ⟨i, rfl⟩ := hz; exact hx i
    have : NumberField (IntermediateField.adjoin ℚ (Set.range x)) := {}
    rw [absMulHeight_eq_of_mem hmem, absMulHeight_eq_of_mem hmemx]
    refine congrArg (· ^ _) (Height.mulHeight_eq_of_forall_eq_or_eq_neg fun i ↦ ?_)
    rcases h i with hi | hi
    · exact Or.inl (Subtype.ext hi)
    · exact Or.inr (Subtype.ext hi)
  · have hy : ¬ ∀ i, IsIntegral ℚ (y i) := fun hy ↦ hx fun i ↦ by
      rcases h i with hi | hi
      · exact hi ▸ hy i
      · have := (hy i).neg
        rwa [hi, neg_neg] at this
    rw [absMulHeight_eq_one_of_not_isIntegral hx, absMulHeight_eq_one_of_not_isIntegral hy]

/-- The logarithmic form of `NumberField.absMulHeight_eq_of_forall_eq_or_eq_neg`. -/
theorem absLogHeight_eq_of_forall_eq_or_eq_neg {x y : ι → K} (h : ∀ i, y i = x i ∨ y i = -x i) :
    absLogHeight y = absLogHeight x := by
  rw [absLogHeight_eq_log_absMulHeight, absLogHeight_eq_log_absMulHeight,
    absMulHeight_eq_of_forall_eq_or_eq_neg h]

end Absolute

end NumberField

namespace Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {k l : ℕ}

/-- Mathlib's `Matrix.submatrix_mul_equiv`, read as a re-indexing of the inner index of a
product: with both factors square it turns a product of rectangular matrices into a product of
square ones, where `Matrix.det_mul` applies. -/
private lemma mul_eq_submatrix_mul_submatrix {m p r : Type*} [Fintype r]
    (X : Matrix m ι R) (Y : Matrix ι p R) (e : r ≃ ι) :
    X * Y = X.submatrix id e * Y.submatrix e id := by
  rw [Matrix.submatrix_mul_equiv X Y id e id, Matrix.submatrix_id_id]

variable [LinearOrder ι]

/-- The enumeration of `ι` that lists the elements of `s` in increasing order and then those of
its complement. This is the index identification the complementary-minor identity runs on; the
determinant of a matrix read through it depends on `s` only up to a sign. -/
private noncomputable def enumEquiv {s : Finset ι} (hs : s.card = k) (hsc : sᶜ.card = l) :
    Fin k ⊕ Fin l ≃ ι :=
  (Equiv.sumCongr (s.orderIsoOfFin hs).toEquiv
    ((sᶜ.orderIsoOfFin hsc).toEquiv.trans
      (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl))).trans (Equiv.sumCompl (· ∈ s))

private lemma enumEquiv_inl {s : Finset ι} (hs : s.card = k) (hsc : sᶜ.card = l) (a : Fin k) :
    enumEquiv hs hsc (Sum.inl a) = s.orderEmbOfFin hs a :=
  Finset.coe_orderIsoOfFin_apply s hs a

private lemma enumEquiv_inr {s : Finset ι} (hs : s.card = k) (hsc : sᶜ.card = l) (b : Fin l) :
    enumEquiv hs hsc (Sum.inr b) = sᶜ.orderEmbOfFin hsc b :=
  Finset.coe_orderIsoOfFin_apply sᶜ hsc b

/-- **The complementary-minor identity.** If the rows of `C` and the rows of `D` are dual to one
another for the standard bilinear form, then the maximal minor of the first block of `C` on the
columns `s` is the complementary minor of the second block of `D` times the determinant of `C`
read through the enumeration attached to `s`. This is the whole content of duality: the
`s`-dependence of the factor is a sign, by `Matrix.det_permute'`. -/
private theorem det_submatrix_inl_eq_mul (C D : Matrix (Fin k ⊕ Fin l) ι R) (hCD : C * Dᵀ = 1)
    {s : Finset ι} (hs : s.card = k) (hsc : sᶜ.card = l) :
    ((C.submatrix Sum.inl id).submatrix id (s.orderEmbOfFin hs)).det
      = (C.submatrix id (enumEquiv hs hsc)).det *
          ((D.submatrix Sum.inr id).submatrix id (sᶜ.orderEmbOfFin hsc)).det := by
  classical
  have hdual (r c : Fin k ⊕ Fin l) :
      ∑ i, C r i * D c i = (1 : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) R) r c := by
    rw [← hCD, Matrix.mul_apply]
    rfl
  set E : Matrix ι (Fin k ⊕ Fin l) R :=
    Matrix.of fun i r ↦ Sum.elim (fun a ↦ if i = s.orderEmbOfFin hs a then 1 else 0)
      (fun b ↦ D (Sum.inr b) i) r with hE
  have hCE : C * E = Matrix.fromBlocks
      ((C.submatrix Sum.inl id).submatrix id (s.orderEmbOfFin hs)) 0
      ((C.submatrix Sum.inr id).submatrix id (s.orderEmbOfFin hs)) 1 := by
    ext r c
    rcases c with a | b
    · rcases r with a' | b' <;>
        simp [Matrix.mul_apply, hE, mul_ite, Finset.sum_ite_eq' Finset.univ]
    · rcases r with a' | b' <;>
        simp [Matrix.mul_apply, hE, hdual _ (Sum.inr b), Matrix.one_apply]
  have hEσ : E.submatrix (enumEquiv hs hsc) id = Matrix.fromBlocks 1
      (Matrix.of fun a' b ↦ D (Sum.inr b) (s.orderEmbOfFin hs a')) 0
      ((D.submatrix Sum.inr id).submatrix id (sᶜ.orderEmbOfFin hsc))ᵀ := by
    ext r c
    rcases r with a' | b' <;> rcases c with a | b
    · simp only [Matrix.submatrix_apply, id_eq, enumEquiv_inl, hE, Matrix.of_apply, Sum.elim_inl,
        Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      exact if_congr ⟨fun h ↦ (s.orderEmbOfFin hs).injective h, fun h ↦ by rw [h]⟩ rfl rfl
    · simp [hE, enumEquiv_inl]
    · have hne : sᶜ.orderEmbOfFin hsc b' ≠ s.orderEmbOfFin hs a := by
        intro hcon
        have h1 : sᶜ.orderEmbOfFin hsc b' ∈ sᶜ := sᶜ.orderEmbOfFin_mem hsc b'
        rw [hcon, Finset.mem_compl] at h1
        exact h1 (s.orderEmbOfFin_mem hs a)
      simp [hE, enumEquiv_inr, hne]
    · simp [hE, enumEquiv_inr, Matrix.transpose_apply]
  have hdet : (C * E).det = ((C.submatrix Sum.inl id).submatrix id (s.orderEmbOfFin hs)).det := by
    rw [hCE, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  rw [← hdet, mul_eq_submatrix_mul_submatrix C E (enumEquiv hs hsc), Matrix.det_mul, hEσ,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_transpose]

end Matrix

namespace Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {r : Type*} [Fintype r] [DecidableEq r]

omit [Fintype ι] in
/-- Two enumerations of the column index differ by a permutation, so the determinants they
produce differ by a sign. -/
theorem det_submatrix_equiv_eq_or_eq_neg (X : Matrix r ι K) (e₁ e₂ : r ≃ ι) :
    (X.submatrix id e₁).det = (X.submatrix id e₂).det ∨
      (X.submatrix id e₁).det = -(X.submatrix id e₂).det := by
  have h : X.submatrix id e₁ = (X.submatrix id e₂).submatrix id (e₁.trans e₂.symm) := by
    ext i j
    simp
  rw [h, Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign (e₁.trans e₂.symm)) with hs | hs <;> rw [hs] <;> simp

/-- Dual rows make the enumerated determinant a unit. -/
theorem isUnit_det_submatrix_of_mul_transpose_eq_one {C D : Matrix r ι K}
    (hCD : C * Dᵀ = 1) (e : r ≃ ι) : IsUnit (C.submatrix id e).det :=
  IsUnit.of_mul_eq_one ((Dᵀ).submatrix e id).det <| by
    rw [← Matrix.det_mul, ← mul_eq_submatrix_mul_submatrix, hCD, Matrix.det_one]

omit [Fintype r] in
/-- Rows dual to a family of rows are linearly independent. -/
theorem linearIndependent_row_of_mul_transpose_eq_one {C D : Matrix r ι K}
    (hCD : C * Dᵀ = 1) : LinearIndependent K C.row := by
  refine linearIndependent_iff'.2 fun t g hg i hi ↦ ?_
  have h := congrArg (· ⬝ᵥ D.row i) hg
  simp only [sum_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul] at h
  rw [Finset.sum_congr rfl fun j _ ↦ by
    rw [show C.row j ⬝ᵥ D.row i = (C * Dᵀ) j i from rfl, hCD]] at h
  simpa [Matrix.one_apply, Finset.sum_ite_eq' t, hi] using h

/-- The two-sided form of duality of rows: the dual rows expand every vector, with the pairings
against the original rows as coefficients. -/
private lemma eq_sum_dotProduct_smul_row {C D : Matrix r ι K} (hCD : C * Dᵀ = 1)
    (hcard : Fintype.card r = Fintype.card ι) (x : ι → K) :
    x = ∑ j, (C.row j ⬝ᵥ x) • D.row j := by
  classical
  obtain ⟨e⟩ := Fintype.truncEquivOfCardEq hcard
  have hsq : (Dᵀ.submatrix e id) * (C.submatrix id e) = 1 := by
    refine mul_eq_one_comm.1 ?_
    rw [← mul_eq_submatrix_mul_submatrix, hCD]
  have hDC : Dᵀ * C = 1 := by
    have hsub : (Dᵀ * C).submatrix e e = (Dᵀ.submatrix e id) * (C.submatrix id e) := by
      ext a b
      simp [Matrix.mul_apply]
    have h : (Dᵀ * C).submatrix e e = (1 : Matrix ι ι K).submatrix e e := by
      rw [hsub, hsq, Matrix.submatrix_one_equiv]
    have h2 := congrArg (fun M ↦ M.submatrix e.symm e.symm) h
    simpa [Matrix.submatrix_submatrix] using h2
  funext i
  have hx : x i = ∑ a, (Dᵀ * C) i a * x a := by
    rw [hDC]
    simp [Matrix.one_apply, Finset.sum_ite_eq]
  rw [hx, Finset.sum_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
    Matrix.row, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- **The complementary-minor identity, for any enumeration.** If the rows of `C` and of `D` are
dual for the standard bilinear form, the Plücker coordinate at `s` of the first block of `C` is,
up to a sign, the determinant of `C` read through `e` times the Plücker coordinate at the
complement of `s` of the second block of `D`. The factor does not depend on `s`; this is the
local form of duality the twisted duality theorem runs on. -/
theorem plucker_inl_eq_or_eq_neg [LinearOrder ι] {k l : ℕ} (C D : Matrix (Fin k ⊕ Fin l) ι K)
    (hCD : C * Dᵀ = 1) (hlk : l + k = Fintype.card ι) (e : Fin k ⊕ Fin l ≃ ι)
    (s : Set.powersetCard ι k) :
    exteriorPower.plucker k (C.submatrix Sum.inl id).row s =
        (C.submatrix id e).det *
          exteriorPower.plucker l (D.submatrix Sum.inr id).row (Set.powersetCard.compl hlk s) ∨
      exteriorPower.plucker k (C.submatrix Sum.inl id).row s =
        -((C.submatrix id e).det *
          exteriorPower.plucker l (D.submatrix Sum.inr id).row (Set.powersetCard.compl hlk s)) := by
  have hs : (s : Finset ι).card = k := Set.powersetCard.card_eq s
  have hsc : ((s : Finset ι))ᶜ.card = l := by
    rw [Finset.card_compl, hs]
    omega
  rw [Matrix.plucker_row_eq_det_submatrix, Matrix.plucker_row_eq_det_submatrix,
    Matrix.det_submatrix_inl_eq_mul C D hCD hs hsc]
  rcases det_submatrix_equiv_eq_or_eq_neg C (Matrix.enumEquiv hs hsc) e with hsign | hsign
  · refine Or.inl ?_
    rw [hsign]
    rfl
  · refine Or.inr ?_
    rw [hsign, neg_mul]
    rfl

end Matrix

namespace Submodule

open Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {k l : ℕ}

/-- **The transported annihilator is the orthogonal complement.** `Module.piEquiv ι K K` sends
`x` to the functional `v ↦ v ⬝ᵥ x`, so a vector lies in the annihilator of `V` read back in
`ι → K` exactly when it is orthogonal to `V` for the standard bilinear form. -/
theorem mem_comap_piEquiv_dualAnnihilator {V : Submodule K (ι → K)} {x : ι → K} :
    x ∈ V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap ↔ ∀ v ∈ V, v ⬝ᵥ x = 0 := by
  simp only [Submodule.mem_comap, Submodule.mem_dualAnnihilator]
  refine forall₂_congr fun v _ ↦ ?_
  rw [show ((Module.piEquiv ι K K).toLinearMap x) v = Module.piEquiv ι K K x v from rfl,
    Module.piEquiv_apply_apply]
  simp [dotProduct]

omit [Fintype ι] in
/-- The two spellings of the transported annihilator: the `comap` along the identification of
`ι → K` with its dual, and the `map` along the inverse. This is Mathlib's
`Submodule.comap_equiv_eq_map_symm` in the form the roadmap pins. -/
theorem comap_piEquiv_dualAnnihilator_eq_map [Finite ι] (V : Submodule K (ι → K)) :
    V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap
      = V.dualAnnihilator.map (Module.piEquiv ι K K).symm.toLinearMap := by
  ext x
  rw [Submodule.mem_comap, Submodule.mem_map]
  refine ⟨fun h ↦ ⟨Module.piEquiv ι K K x, h, (Module.piEquiv ι K K).symm_apply_apply x⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  rwa [show (Module.piEquiv ι K K).toLinearMap ((Module.piEquiv ι K K).symm.toLinearMap y) = y from
    (Module.piEquiv ι K K).apply_symm_apply y]

/-- The span of a family is orthogonal to `x` as soon as every member is. -/
private lemma span_le_ker_piEquiv {s : Set (ι → K)} {x : ι → K} (h : ∀ v ∈ s, v ⬝ᵥ x = 0) :
    span K s ≤ LinearMap.ker (Module.piEquiv ι K K x) := by
  rw [Submodule.span_le]
  intro v hv
  simpa only [SetLike.mem_coe, LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul,
    dotProduct] using h v hv

/-- **Every subspace sits in a dual pair of matrices.** The rows of `C` are a basis of `ι → K`
whose first block is a basis of `V`; the rows of `D` are the dual basis, read back in `ι → K`
through the standard bilinear form. -/
theorem exists_dual_matrices (V : Submodule K (ι → K)) (hk : finrank K V = k)
    (hlk : l + k = Fintype.card ι) :
    ∃ C D : Matrix (Fin k ⊕ Fin l) ι K, C * Dᵀ = 1 ∧
      span K (Set.range (C.submatrix Sum.inl id).row) = V := by
  classical
  obtain ⟨W, hW⟩ := V.exists_isCompl
  have hWrank : finrank K W = l := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, hk, Module.finrank_pi] at h
    omega
  let bV := Module.finBasisOfFinrankEq K V hk
  let bW := Module.finBasisOfFinrankEq K W hWrank
  let c : Module.Basis (Fin k ⊕ Fin l) K (ι → K) :=
    (bV.prod bW).map (V.prodEquivOfIsCompl W hW)
  have hcl (a : Fin k) : c (Sum.inl a) = (bV a : ι → K) := by
    simp only [c, Module.Basis.map_apply]
    rw [show (bV.prod bW) (Sum.inl a) = ((bV a : V), (0 : W)) from
      Prod.ext (bV.prod_apply_inl_fst bW a) (bV.prod_apply_inl_snd bW a)]
    simp [V.coe_prodEquivOfIsCompl' W hW ((bV a : V), (0 : W))]
  refine ⟨Matrix.of fun r ↦ (c r), Matrix.of fun s i ↦ c.coord s (Pi.basisFun K ι i), ?_, ?_⟩
  · ext r s
    rw [Matrix.mul_apply, Matrix.one_apply]
    have : ∑ i, c r i * c.coord s (Pi.basisFun K ι i) = c.coord s (c r) := by
      conv_rhs => rw [← (Pi.basisFun K ι).sum_repr (c r)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, smul_eq_mul, Pi.basisFun_repr]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [this, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  · have hrange : Set.range ((Matrix.of fun r ↦ (c r) : Matrix (Fin k ⊕ Fin l) ι K).submatrix
        Sum.inl id).row = V.subtype '' (Set.range bV) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext fun a ↦ hcl a)
    rw [hrange, Submodule.span_image, bV.span_eq, Submodule.map_top,
      Submodule.range_subtype]

variable [LinearOrder ι]

omit [LinearOrder ι] in
/-- **The second block of the dual basis spans the orthogonal complement.** -/
theorem span_range_inr_row_eq {V : Submodule K (ι → K)} {C D : Matrix (Fin k ⊕ Fin l) ι K}
    (hCD : C * Dᵀ = 1) (hlk : l + k = Fintype.card ι)
    (hV : span K (Set.range (C.submatrix Sum.inl id).row) = V) :
    span K (Set.range (D.submatrix Sum.inr id).row)
      = V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap := by
  have hdual (r t : Fin k ⊕ Fin l) :
      C.row r ⬝ᵥ D.row t = (1 : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) K) r t := by
    rw [← hCD]
    rfl
  have hcard : Fintype.card (Fin k ⊕ Fin l) = Fintype.card ι := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx ↦ ?_
  · rintro _ ⟨b, rfl⟩
    rw [SetLike.mem_coe, mem_comap_piEquiv_dualAnnihilator]
    intro v hv
    rw [← hV] at hv
    have hker := span_le_ker_piEquiv (s := Set.range (C.submatrix Sum.inl id).row)
      (x := (D.submatrix Sum.inr id).row b) (fun y hy ↦ ?_) hv
    · simpa only [LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul, dotProduct]
        using hker
    · obtain ⟨a, rfl⟩ := hy
      rw [show (C.submatrix Sum.inl id).row a ⬝ᵥ (D.submatrix Sum.inr id).row b
        = C.row (Sum.inl a) ⬝ᵥ D.row (Sum.inr b) from rfl, hdual]
      simp
  · rw [mem_comap_piEquiv_dualAnnihilator] at hx
    have hzero (a : Fin k) : C.row (Sum.inl a) ⬝ᵥ x = 0 :=
      hx _ (hV ▸ Submodule.subset_span ⟨a, rfl⟩)
    have hmem : (∑ j, (C.row j ⬝ᵥ x) • D.row j)
        ∈ span K (Set.range (D.submatrix Sum.inr id).row) := by
      rw [Fintype.sum_sum_type]
      simp only [hzero, zero_smul, Finset.sum_const_zero, zero_add]
      exact Submodule.sum_mem _ fun b _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    rwa [← Matrix.eq_sum_dotProduct_smul_row hCD hcard x] at hmem

/-- **Plücker duality in coordinates** (W. M. Schmidt 1967, §1, equations (2) and (4)). A
subspace and its annihilator have bases whose Plücker coordinates agree at complementary indices,
up to a sign at each index and one common nonzero factor — the involution Schmidt calls `τ`.
Every height in this development is invariant under exactly that much. -/
theorem exists_plucker_eq_plucker_compl (V : Submodule K (ι → K)) (hk : finrank K V = k)
    (hlk : l + k = Fintype.card ι) :
    ∃ (v : Fin k → (ι → K)) (w : Fin l → (ι → K)) (c : K), c ≠ 0 ∧
      LinearIndependent K v ∧ LinearIndependent K w ∧
      span K (Set.range v) = V ∧
      span K (Set.range w) = V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap ∧
      ∀ s : Set.powersetCard ι k,
        exteriorPower.plucker k v s
            = c * exteriorPower.plucker l w (Set.powersetCard.compl hlk s) ∨
          exteriorPower.plucker k v s
            = -(c * exteriorPower.plucker l w (Set.powersetCard.compl hlk s)) := by
  classical
  obtain ⟨C, D, hCD, hV⟩ := exists_dual_matrices V hk hlk
  have hcard : Fintype.card (Fin k ⊕ Fin l) = Fintype.card ι := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨e₀⟩ := Fintype.truncEquivOfCardEq hcard
  have hDC : D * Cᵀ = 1 := by
    have h := congrArg Matrix.transpose hCD
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h
  refine ⟨(C.submatrix Sum.inl id).row, (D.submatrix Sum.inr id).row, (C.submatrix id e₀).det,
    (Matrix.isUnit_det_submatrix_of_mul_transpose_eq_one hCD e₀).ne_zero,
    (Matrix.linearIndependent_row_of_mul_transpose_eq_one hCD).comp _ Sum.inl_injective,
    (Matrix.linearIndependent_row_of_mul_transpose_eq_one hDC).comp _ Sum.inr_injective,
    hV, span_range_inr_row_eq hCD hlk hV, fun s ↦ ?_⟩
  have hs : (s : Finset ι).card = k := Set.powersetCard.card_eq s
  have hsc : ((s : Finset ι))ᶜ.card = l := by
    rw [Finset.card_compl, hs]
    omega
  rw [Matrix.plucker_row_eq_det_submatrix, Matrix.plucker_row_eq_det_submatrix,
    Matrix.det_submatrix_inl_eq_mul C D hCD hs hsc]
  rcases Matrix.det_submatrix_equiv_eq_or_eq_neg C (Matrix.enumEquiv hs hsc) e₀ with hsign | hsign
  · refine Or.inl ?_
    rw [hsign]
    rfl
  · refine Or.inr ?_
    rw [hsign, neg_mul]
    rfl

end Submodule

namespace Submodule

open Matrix exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The two tuples of Plücker coordinates attached to `V` and to its annihilator, with the
relation between them. This is `Submodule.exists_plucker_eq_plucker_compl` with the two ranks
existentially bound, the form the height statements consume. -/
private lemma exists_plucker_pair (V : Submodule K (ι → K)) :
    ∃ (k l : ℕ) (hlk : l + k = Fintype.card ι) (v : Fin k → (ι → K)) (w : Fin l → (ι → K))
      (c : K), c ≠ 0 ∧ LinearIndependent K v ∧ LinearIndependent K w ∧
      span K (Set.range v) = V ∧
      span K (Set.range w) = V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap ∧
      ∀ s : Set.powersetCard ι k,
        plucker k v s = c * plucker l w (Set.powersetCard.compl hlk s) ∨
          plucker k v s = -(c * plucker l w (Set.powersetCard.compl hlk s)) := by
  have hle : Module.finrank K V ≤ Fintype.card ι := by
    have h := V.finrank_le (R := K)
    rwa [Module.finrank_pi] at h
  obtain ⟨v, w, c, hc, hv, hw, hVv, hWw, hpl⟩ :=
    exists_plucker_eq_plucker_compl V (l := Fintype.card ι - Module.finrank K V) rfl (by omega)
  exact ⟨_, _, _, v, w, c, hc, hv, hw, hVv, hWw, hpl⟩

section Relative

variable [Height.AdmissibleAbsValues K]

/-- **The duality theorem** (W. M. Schmidt 1967; Bombieri–Gubler, Proposition 2.8.10): a subspace
and its annihilator have the same height, the annihilator being read back in `ι → K` along the
standard basis. By `Submodule.mem_comap_piEquiv_dualAnnihilator` the subspace on the left is the
orthogonal complement of `V` for the standard bilinear form. -/
theorem mulHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).mulHeight = V.mulHeight := by
  obtain ⟨k, l, hlk, v, w, c, hc, hv, hw, hVv, hWw, hpl⟩ := exists_plucker_pair V
  rw [← hWw, ← hVv, mulHeight_span_range hv, mulHeight_span_range hw,
    Height.mulHeight_eq_of_forall_eq_or_eq_neg hpl,
    show (fun s ↦ c * plucker l w (Set.powersetCard.compl hlk s))
      = c • (plucker l w ∘ (Set.powersetCard.compl hlk)) from rfl,
    Height.mulHeight_smul_eq_mulHeight _ hc, Height.mulHeight_comp_equiv]

/-- The logarithmic form of `Submodule.mulHeight_comap_piEquiv_dualAnnihilator`. -/
theorem logHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).logHeight = V.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    mulHeight_comap_piEquiv_dualAnnihilator]

end Relative

section Arakelov

variable [NumberField K]

/-- **The duality theorem in the Arakelov normalization** (Bombieri–Gubler, Proposition 2.8.10).
Schmidt's mechanism gives both normalizations at once: the two coordinate tuples differ by a
signed reindexing and a scalar, and no height in Layer 0 sees either. -/
theorem arakelovMulHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).arakelovMulHeight =
      V.arakelovMulHeight := by
  obtain ⟨k, l, hlk, v, w, c, hc, hv, hw, hVv, hWw, hpl⟩ := exists_plucker_pair V
  rw [← hWw, ← hVv, arakelovMulHeight_span_range hv, arakelovMulHeight_span_range hw,
    NumberField.arakelovMulHeight_eq_of_forall_eq_or_eq_neg hpl,
    show (fun s ↦ c * plucker l w (Set.powersetCard.compl hlk s))
      = c • (plucker l w ∘ (Set.powersetCard.compl hlk)) from rfl,
    NumberField.arakelovMulHeight_smul_eq _ hc, NumberField.arakelovMulHeight_comp_equiv]

/-- The logarithmic form of `Submodule.arakelovMulHeight_comap_piEquiv_dualAnnihilator`. -/
theorem arakelovLogHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).arakelovLogHeight =
      V.arakelovLogHeight := by
  rw [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovLogHeight_eq_log_arakelovMulHeight,
    arakelovMulHeight_comap_piEquiv_dualAnnihilator]

end Arakelov

section Absolute

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

/-- **The duality theorem for the absolute height.** -/
theorem absMulHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).absMulHeight =
      V.absMulHeight := by
  obtain ⟨k, l, hlk, v, w, c, hc, hv, hw, hVv, hWw, hpl⟩ := exists_plucker_pair V
  rw [← hWw, ← hVv, absMulHeight_span_range hv, absMulHeight_span_range hw,
    NumberField.absMulHeight_eq_of_forall_eq_or_eq_neg hpl,
    show (fun s ↦ c * plucker l w (Set.powersetCard.compl hlk s))
      = c • (plucker l w ∘ (Set.powersetCard.compl hlk)) from rfl,
    NumberField.absMulHeight_smul_eq _ hc (Algebra.IsAlgebraic.isAlgebraic c),
    NumberField.absMulHeight_comp_equiv]

/-- The logarithmic form of `Submodule.absMulHeight_comap_piEquiv_dualAnnihilator`. -/
theorem absLogHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).absLogHeight =
      V.absLogHeight := by
  rw [absLogHeight_eq_log_absMulHeight, absLogHeight_eq_log_absMulHeight,
    absMulHeight_comap_piEquiv_dualAnnihilator]

end Absolute

end Submodule

namespace Submodule

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-- **The orthogonal-complement form of the hypothesis.** A subspace cut out by orthogonality to
`V` for the standard bilinear form *is* the transported annihilator, so each duality theorem above
applies to it. `Submodule.comap_piEquiv_dualAnnihilator_eq_map` turns the `comap` into a `map`
along the inverse, which is the other spelling in use. -/
theorem eq_comap_piEquiv_dualAnnihilator_of_forall_dotProduct_eq_zero
    {V W : Submodule K (ι → K)} (h : ∀ x, x ∈ W ↔ ∀ v ∈ V, v ⬝ᵥ x = 0) :
    W = V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap :=
  SetLike.ext fun x ↦ (h x).trans mem_comap_piEquiv_dualAnnihilator.symm

end Submodule

namespace Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : Type*}

omit [LinearOrder ι] in
/-- **The solution space of `A x = 0` is the orthogonal complement of the row space of `A`.** -/
theorem ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator (A : Matrix m ι K) :
    LinearMap.ker A.mulVecLin =
      (Submodule.span K (Set.range A.row)).dualAnnihilator.comap
        (Module.piEquiv ι K K).toLinearMap := by
  refine Submodule.eq_comap_piEquiv_dualAnnihilator_of_forall_dotProduct_eq_zero fun x ↦ ?_
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  refine ⟨fun h v hv ↦ ?_, fun h ↦ funext fun i ↦ h _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  have hker := Submodule.span_le_ker_piEquiv (s := Set.range A.row) (x := x)
    (fun y hy ↦ by obtain ⟨i, rfl⟩ := hy; exact congrFun h i) hv
  simpa only [LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul, dotProduct] using hker

section Relative

variable [Height.AdmissibleAbsValues K]

/-- **The height of a subspace is the height of any matrix cutting it out** (Bombieri–Gubler,
Corollary 2.8.12): the solution space of `A x = 0` and the row space of `A` have the same height.
This is the form Layer 5 consumes, the right-hand side being `H(A)` of Bombieri–Vaaler. -/
theorem mulHeight_ker_mulVecLin (A : Matrix m ι K) :
    (LinearMap.ker A.mulVecLin).mulHeight = (Submodule.span K (Set.range A.row)).mulHeight := by
  rw [ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator,
    Submodule.mulHeight_comap_piEquiv_dualAnnihilator]

/-- The logarithmic form of `Matrix.mulHeight_ker_mulVecLin`. -/
theorem logHeight_ker_mulVecLin (A : Matrix m ι K) :
    (LinearMap.ker A.mulVecLin).logHeight = (Submodule.span K (Set.range A.row)).logHeight := by
  rw [ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator,
    Submodule.logHeight_comap_piEquiv_dualAnnihilator]

end Relative

section Arakelov

variable [NumberField K]

/-- **The Arakelov height of a subspace is the Arakelov height of any matrix cutting it out**
(Bombieri–Gubler, Corollary 2.8.12), `H_Ar^row(A)` of Bombieri–Vaaler. -/
theorem arakelovMulHeight_ker_mulVecLin (A : Matrix m ι K) :
    (LinearMap.ker A.mulVecLin).arakelovMulHeight =
      (Submodule.span K (Set.range A.row)).arakelovMulHeight := by
  rw [ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator,
    Submodule.arakelovMulHeight_comap_piEquiv_dualAnnihilator]

/-- The logarithmic form of `Matrix.arakelovMulHeight_ker_mulVecLin`. -/
theorem arakelovLogHeight_ker_mulVecLin (A : Matrix m ι K) :
    (LinearMap.ker A.mulVecLin).arakelovLogHeight =
      (Submodule.span K (Set.range A.row)).arakelovLogHeight := by
  rw [ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator,
    Submodule.arakelovLogHeight_comap_piEquiv_dualAnnihilator]

end Arakelov

section Absolute

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

/-- **The absolute height of a subspace is the absolute height of any matrix cutting it out.** -/
theorem absMulHeight_ker_mulVecLin (A : Matrix m ι K) :
    (LinearMap.ker A.mulVecLin).absMulHeight =
      (Submodule.span K (Set.range A.row)).absMulHeight := by
  rw [ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator,
    Submodule.absMulHeight_comap_piEquiv_dualAnnihilator]

/-- The logarithmic form of `Matrix.absMulHeight_ker_mulVecLin`. -/
theorem absLogHeight_ker_mulVecLin (A : Matrix m ι K) :
    (LinearMap.ker A.mulVecLin).absLogHeight =
      (Submodule.span K (Set.range A.row)).absLogHeight := by
  rw [ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator,
    Submodule.absLogHeight_comap_piEquiv_dualAnnihilator]

end Absolute

end Matrix

/-!
### Worked examples
-/

section Examples

open Matrix Submodule

/-- The height of the point `(1 : 3)` of the rational projective line. -/
private lemma mulHeight_one_three : Height.mulHeight ![(1 : ℚ), 3] = 3 := by
  have hx : (![(1 : ℚ), 3]) = ((↑) : ℤ → ℚ) ∘ ![(1 : ℤ), 3] := by
    funext i
    fin_cases i <;> simp
  have hs : (⨆ i, |(![(1 : ℤ), 3]) i|) = 3 := by
    refine le_antisymm (ciSup_le fun i ↦ ?_)
      (le_ciSup_of_le (Finite.bddAbove_range _) 1 (by norm_num))
    fin_cases i <;> norm_num
  rw [hx, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hs]
  norm_num

/-- The height of the point `(0 : 1)`. -/
private lemma mulHeight_zero_one : Height.mulHeight ![(0 : ℚ), 1] = 1 := by
  have hx : (![(0 : ℚ), 1]) = ((↑) : ℤ → ℚ) ∘ ![(0 : ℤ), 1] := by
    funext i
    fin_cases i <;> simp
  have hs : (⨆ i, |(![(0 : ℤ), 1]) i|) = 1 := by
    refine le_antisymm (ciSup_le fun i ↦ ?_)
      (le_ciSup_of_le (Finite.bddAbove_range _) 1 (by norm_num))
    fin_cases i <;> norm_num
  rw [hx, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hs]
  norm_num

/-- **Acceptance test: the height of a solution space, computed from the matrix.** The line
`x₀ + 3 x₁ = 0` in `ℚ²` has height `3`, the height of the single row `(1, 3)` that cuts it out —
this is Corollary 2.8.12 on the smallest case where the answer is not `1`, and it is the step
Layer 5 takes when it bounds the solutions of `A x = 0` by the height of the row space of `A`.
A duality theorem that returned the height of the entries of the *solution*, or that returned `1`,
is refuted here. -/
example :
    (LinearMap.ker (Matrix.of ![![(1 : ℚ), 3]] : Matrix (Fin 1) (Fin 2) ℚ).mulVecLin).mulHeight
      = 3 := by
  rw [Matrix.mulHeight_ker_mulVecLin]
  have hrange : Set.range (Matrix.of ![![(1 : ℚ), 3]] : Matrix (Fin 1) (Fin 2) ℚ).row
      = {![(1 : ℚ), 3]} := Set.range_unique
  have hne : ![(1 : ℚ), 3] ≠ 0 := fun h ↦ by simpa using congrFun h 0
  rw [hrange, Submodule.mulHeight_span_singleton hne, mulHeight_one_three]

/-- **Rejection test: the annihilator, not an arbitrary complement.** The line spanned by
`(0, 1)` is a complement of the line spanned by `(1, 3)` in `ℚ²`, and the two have different
heights — `1` against `3`. So the duality theorem is a statement about the annihilator and not
about complements, and the proof above may not replace the annihilator by the complement it picks
up along the way when it extends a basis. -/
example : (span ℚ {![(1 : ℚ), 3]}) ⊔ (span ℚ {![(0 : ℚ), 1]}) = ⊤ ∧
    (span ℚ {![(0 : ℚ), 1]}).mulHeight ≠ (span ℚ {![(1 : ℚ), 3]}).mulHeight := by
  constructor
  · refine Submodule.eq_top_iff'.2 fun x ↦ ?_
    have hx : x = x 0 • ![(1 : ℚ), 3] + (x 1 - 3 * x 0) • ![(0 : ℚ), 1] := by
      funext i
      fin_cases i
      · simp
      · simp
        ring
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  · have h0 : ![(0 : ℚ), 1] ≠ 0 := fun h ↦ by simpa using congrFun h 1
    have h1 : ![(1 : ℚ), 3] ≠ 0 := fun h ↦ by simpa using congrFun h 0
    rw [Submodule.mulHeight_span_singleton h0, Submodule.mulHeight_span_singleton h1,
      mulHeight_zero_one, mulHeight_one_three]
    norm_num

/-- **Acceptance test in the Arakelov normalization, the roadmap's worked case.** The plane
`x₀ + x₁ + x₂ = 0` in `ℚ³` has Arakelov height `√3`, the Arakelov height of the row `(1, 1, 1)`
that cuts it out — and Cauchy–Binet reads the same number off the Gram determinant
`det (A Aᵀ) = 3`. A duality theorem that returned `1` here has confused the Arakelov height with
the sup-norm height, which is `1` on this tuple by the product formula. -/
example :
    (LinearMap.ker
        (Matrix.of ![![(1 : ℚ), 1, 1]] : Matrix (Fin 1) (Fin 3) ℚ).mulVecLin).arakelovMulHeight
      = Real.sqrt 3 := by
  have hrange : Set.range (Matrix.of ![![(1 : ℚ), 1, 1]] : Matrix (Fin 1) (Fin 3) ℚ).row
      = {![(1 : ℚ), 1, 1]} := Set.range_unique
  have hne : ![(1 : ℚ), 1, 1] ≠ 0 := fun h ↦ by simpa using congrFun h 0
  rw [Matrix.arakelovMulHeight_ker_mulVecLin, hrange,
    Submodule.arakelovMulHeight_span_singleton hne,
    show ![(1 : ℚ), 1, 1] = 1 from by funext i; fin_cases i <;> rfl,
    NumberField.arakelovMulHeight_one, Fintype.card_fin, NumberField.totalWeight_eq_finrank,
    Module.finrank_self, Nat.cast_one, Real.sqrt_eq_rpow]
  norm_num

/-- **Rejection test: a subspace can meet its own orthogonal complement.** Over `ℂ` the line
spanned by `(1, i)` is isotropic — `1 · 1 + i · i = 0` — so it lies inside the orthogonal
complement it is supposed to be dual to, and the square matrix obtained by stacking a basis of the
line on a basis of the complement is singular. Every proof of duality that expands the determinant
of that stack therefore fails over a field that is not formally real; the proof above runs through
an arbitrary complement and the dual basis instead, and never forms the stack. -/
example : ![(1 : ℂ), Complex.I] ∈
    (Submodule.span ℂ {![(1 : ℂ), Complex.I]}).dualAnnihilator.comap
      (Module.piEquiv (Fin 2) ℂ ℂ).toLinearMap := by
  rw [Submodule.mem_comap_piEquiv_dualAnnihilator]
  intro v hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
  simp only [dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_one]
  rw [mul_assoc, Complex.I_mul_I]
  ring

/-- **Conformance.** The milestone's two statements: a subspace and its annihilator have the same
height, and the height of a subspace is the height of any matrix cutting it out. -/
example {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*} [Fintype ι]
    [LinearOrder ι] (V : Submodule K (ι → K)) {m : Type*} (A : Matrix m ι K) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).mulHeight = V.mulHeight ∧
      (LinearMap.ker A.mulVecLin).mulHeight = (span K (Set.range A.row)).mulHeight :=
  ⟨Submodule.mulHeight_comap_piEquiv_dualAnnihilator V, Matrix.mulHeight_ker_mulVecLin A⟩

end Examples

end
end Upstream14

-- Upstream file ArithmeticHeights/Extraction.lean
section Upstream15
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/





/-!
# The extraction lemma: independence over a subfield, back over the field

Let `F ⊆ K` be a finite field extension of degree `d = finrank F K`, let `V` be a `K`-vector
space, and let `f : V →ₗ[F] W` be an `F`-linear map into a vector space `W` over a third field
`E ⊇ F`. If the images `f (u i)` of a finite family `u : ι → V` are linearly independent *over
`E`*, then `u` spans a `K`-subspace of dimension at least `#ι / d`, and one can *select* from `u`
a `K`-linearly independent subfamily whose indices are controlled.

Nothing here is number theory: it is the counting that converts independence over a large field
back into independence over a small one, and a greedy selection on top of it.

## Main results

* `LinearIndependent.fintype_card_le_finrank_mul_finrank_span`: the counting half,
  `#ι ≤ finrank F K * finrank K (span K (range u))`.
* `exists_linearIndependent_comp_of_lt_finrank_span`: the selection half, under arbitrary index
  bounds. If for each `j < k` the vectors of `u : Fin n → V` with index at most `m j` span a
  `K`-subspace of dimension greater than `j`, then some subfamily `u ∘ s` with `(s j).val ≤ m j`
  is `K`-linearly independent.
* `LinearIndependent.exists_linearIndependent_comp_finrank_mul`: the packaged corollary the
  roadmap consumes. From `d * k` vectors with `E`-independent images, a `K`-linearly independent
  subfamily of size `k` whose `j`-th member sits among the first `d * j + 1`.

## Implementation notes

The counting half is one dimension count. The `K`-span `S = span K (range u)` has `F`-dimension
`d * finrank K S` by the tower law `Module.finrank_mul_finrank`, so its image under `f` is spanned
over `E` by the `finrank F S` vectors `f (b j)`, `b` an `F`-basis of `S` — the `F`-scalars of an
expansion in `b` act through `E` by the tower `F ⊆ E` — and that `E`-span must accommodate the `#ι`
independent vectors `f (u i)`.

⚠ **The conclusion of the selection half picks members of the family, not combinations of it.**
That is the whole point of the milestone and is why the greedy argument is stated rather than a
dimension count: the chosen vector is `u (s j)` and keeps whatever bound `u (s j)` arrived with,
whereas a `K`-linear combination of lattice vectors has no controlled height. The induction adds
one index at a time, choosing `i ≤ m (last k)` with `u i` outside the span of what is already
selected; such an `i` exists because that span has dimension at most `k`, while the vectors indexed
up to `m (last k)` span more than `k` dimensions by hypothesis.

⚠ **The bound function `m` need not be monotone**, and the selection half knows nothing about `F`,
`E` or `f`: it is a statement about a single field `K`. The tower enters only in the corollary,
where `m j = d * j` and the hypothesis of the selection half is supplied by the counting half
applied to the first `d * j + 1` vectors.

## References

E. Bombieri and J. D. Vaaler, *On Siegel's lemma*, Invent. Math. **73** (1983), §I.3: they pass to
the adèles at exactly this point, because over `𝓞_K` — not a principal ideal domain in general —
one cannot triangularize a sublattice to convert `d * k` vectors independent over `ℝ` into `k`
vectors independent over `K` with the successive minima still controlled. This file is the
replacement for that triangularization: with `F = ℚ`, `K` a number field of degree `d`, `V = Kᴺ`,
`E = ℝ` and `f` the mixed embedding, the corollary yields `y j := u (s j)` independent over `K`
with `s j ≤ d * j`, hence with all archimedean norms at most `λ (d * j + 1)`; since the minima are
nondecreasing, `λ (d * j + 1) ^ d ≤ ∏_{r = 1}^{d} λ (d * j + r)`, so `∏ j, H (y j) ≤ ∏ i, λ i` —
the full product Minkowski's second theorem bounds, with no loss.

E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
Definition C.2.9 and Theorem 2.9.4: their successive minima count vectors independent over `K`,
which a real convex body cannot see, and this file is the price of that difference.

This is Layer 4.4 of the `ArithmeticHeights` roadmap.
-/

section

open Module Submodule

section Selection

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Greedy selection of an independent subfamily under prescribed index bounds.** If for each
`j < k` the vectors of `u` with index at most `m j` span a subspace of dimension greater than `j`,
then there is a `K`-linearly independent subfamily `u ∘ s` of size `k` with `(s j).val ≤ m j` for
every `j`. The bound function `m` need not be monotone, and the conclusion picks *members* of the
family: `u (s j)`, never a linear combination. -/
theorem exists_linearIndependent_comp_of_lt_finrank_span
    {n : ℕ} (u : Fin n → V) {k : ℕ} (m : Fin k → ℕ)
    (hm : ∀ j : Fin k, j.val < finrank K (span K (u '' {i : Fin n | i.val ≤ m j}))) :
    ∃ s : Fin k → Fin n, LinearIndependent K (u ∘ s) ∧ ∀ j : Fin k, (s j).val ≤ m j := by
  induction k with
  | zero => exact ⟨Fin.elim0, linearIndependent_empty_type, fun j ↦ j.elim0⟩
  | succ k ih =>
    obtain ⟨s', hs'ind, hs'le⟩ := ih (m ∘ Fin.castSucc) fun j ↦ hm j.castSucc
    -- Some `u i` with `i ≤ m (last k)` avoids the span of the vectors selected so far, since that
    -- span has dimension at most `k` while the first `m (last k) + 1` vectors span more.
    have hex : ∃ i : Fin n, i.val ≤ m (Fin.last k) ∧ u i ∉ span K (Set.range (u ∘ s')) := by
      by_contra hcon
      push Not at hcon
      have hsub : span K (u '' {i : Fin n | i.val ≤ m (Fin.last k)}) ≤
          span K (Set.range (u ∘ s')) := by
        rw [span_le]
        rintro _ ⟨i, hi, rfl⟩
        exact hcon i hi
      have hfin : Module.Finite K (span K (Set.range (u ∘ s'))) :=
        FiniteDimensional.span_of_finite K (Set.finite_range _)
      have h1 : finrank K (span K (u '' {i : Fin n | i.val ≤ m (Fin.last k)})) ≤
          finrank K (span K (Set.range (u ∘ s'))) :=
        Submodule.finrank_mono hsub
      have h2 : finrank K (span K (Set.range (u ∘ s'))) ≤ k := by
        classical
        calc finrank K (span K (Set.range (u ∘ s')))
            ≤ (Set.range (u ∘ s')).toFinset.card := finrank_span_le_card _
          _ ≤ Fintype.card (Fin k) := by
              rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)
          _ = k := by simp
      have h3 := hm (Fin.last k)
      rw [Fin.val_last] at h3
      omega
    obtain ⟨i, hile, hinot⟩ := hex
    refine ⟨Fin.snoc s' i, ?_, ?_⟩
    · have hcomp : u ∘ Fin.snoc s' i = Fin.snoc (u ∘ s') (u i) := Fin.comp_snoc u s' i
      rw [hcomp]
      exact linearIndependent_finSnoc.mpr ⟨hs'ind, hinot⟩
    · intro j
      induction j using Fin.lastCases with
      | last => simpa using hile
      | cast j' => simpa using hs'le j'

end Selection

section RestrictScalars

variable {F K E V W : Type*}
variable [Field F] [Field K] [Field E]
variable [Algebra F K] [Algebra F E] [FiniteDimensional F K]
variable [AddCommGroup V] [Module F V] [Module K V] [IsScalarTower F K V]
variable [AddCommGroup W] [Module F W] [Module E W] [IsScalarTower F E W]

/-- **The counting half of the extraction lemma.** A family of vectors of a `K`-vector space whose
image under an `F`-linear map is linearly independent over a field `E ⊇ F` has size at most
`finrank F K` times the `K`-dimension of its span. With `F = ℚ`, `K` a number field, `E = ℝ` and
`f` the mixed embedding: `ℝ`-linearly independent lattice vectors of a `K`-subspace span, over
`K`, a subspace of dimension at least their number divided by the degree. -/
theorem LinearIndependent.fintype_card_le_finrank_mul_finrank_span
    (f : V →ₗ[F] W) {ι : Type*} [Fintype ι] {u : ι → V}
    (h : LinearIndependent E (f ∘ u)) :
    Fintype.card ι ≤ finrank F K * finrank K (span K (Set.range u)) := by
  classical
  set S : Submodule K V := span K (Set.range u) with hS
  have : Module.Finite K S := FiniteDimensional.span_of_finite K (Set.finite_range u)
  have : Module.Finite F S := Module.Finite.trans K S
  -- The `F`-linear restriction of `f` to `S`, whose range contains every `f (u i)`.
  let g : S →ₗ[F] W := f.comp ((S.subtype).restrictScalars F)
  let b := Module.finBasis F S
  -- Everything in the image of `g` is an `E`-combination of the `finrank F S` vectors `g (b j)`,
  -- because `F`-scalars act through `E` by the tower `F ⊆ E`.
  have hg : ∀ s : S, g s ∈ span E (Set.range (g ∘ b)) := by
    intro s
    have hsum : g s = ∑ j, b.repr s j • g (b j) := by
      conv_lhs => rw [← b.sum_repr s, map_sum]
      simp only [map_smul]
    rw [hsum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [← algebraMap_smul E (b.repr s j) (g (b j))]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hmem : ∀ i, (f ∘ u) i ∈ span E (Set.range (g ∘ b)) := by
    intro i
    have hui : u i ∈ S := subset_span (Set.mem_range_self i)
    simpa [g] using hg ⟨u i, hui⟩
  have h1 : Fintype.card ι = finrank E (span E (Set.range (f ∘ u))) :=
    (finrank_span_eq_card h).symm
  have h2 : span E (Set.range (f ∘ u)) ≤ span E (Set.range (g ∘ b)) := by
    rw [span_le]
    rintro _ ⟨i, rfl⟩
    exact hmem i
  have : Module.Finite E (span E (Set.range (g ∘ b))) :=
    FiniteDimensional.span_of_finite E (Set.finite_range _)
  have h3 : finrank E (span E (Set.range (f ∘ u))) ≤ finrank E (span E (Set.range (g ∘ b))) :=
    Submodule.finrank_mono h2
  have h4 : finrank E (span E (Set.range (g ∘ b))) ≤ finrank F S := by
    calc finrank E (span E (Set.range (g ∘ b)))
        ≤ (Set.range (g ∘ b)).toFinset.card := finrank_span_le_card _
      _ ≤ Fintype.card (Fin (finrank F S)) := by
          rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)
      _ = finrank F S := by simp
  have h5 : finrank F K * finrank K S = finrank F S := Module.finrank_mul_finrank F K S
  omega

/-- **The extraction lemma.** Let `d = finrank F K`. From `d * k` vectors of a `K`-vector space
whose images under an `F`-linear map `f` are linearly independent over `E ⊇ F`, one can select `k`
of them, linearly independent over `K`, the `j`-th chosen among the first `d * j + 1` (indices
`0, …, d * j`). Applied to vectors realizing the successive minima `λ 1 ≤ ⋯ ≤ λ (d * k)` of the
lattice of integral points of a `K`-subspace under the mixed embedding, it yields a `K`-basis of
that subspace with `j`-th height at most `λ (d * j + 1) ^ d`, whose product is at most `∏ i, λ i` —
exactly the quantity Minkowski's second theorem bounds, and the conversion Bombieri and Vaaler
perform adelically. -/
theorem LinearIndependent.exists_linearIndependent_comp_finrank_mul
    (f : V →ₗ[F] W) {k : ℕ} {u : Fin (finrank F K * k) → V}
    (h : LinearIndependent E (f ∘ u)) :
    ∃ s : Fin k → Fin (finrank F K * k), LinearIndependent K (u ∘ s) ∧
      ∀ j : Fin k, (s j).val ≤ finrank F K * j.val := by
  have hd1 : 1 ≤ finrank F K := Module.finrank_pos
  refine exists_linearIndependent_comp_of_lt_finrank_span u (fun j ↦ finrank F K * j.val) ?_
  intro j
  have hjk : j.val + 1 ≤ k := j.isLt
  have hjn : finrank F K * j.val + 1 ≤ finrank F K * k := by
    calc finrank F K * j.val + 1 ≤ finrank F K * j.val + finrank F K := by omega
      _ = finrank F K * (j.val + 1) := by rw [Nat.mul_succ]
      _ ≤ finrank F K * k := Nat.mul_le_mul_left _ hjk
  -- Restrict to the first `d * j + 1` vectors and apply the counting half.
  let e : Fin (finrank F K * j.val + 1) → Fin (finrank F K * k) :=
    fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hjn⟩
  have he : Function.Injective e := fun a b hab ↦ by simpa [e, Fin.ext_iff] using hab
  have hcount := LinearIndependent.fintype_card_le_finrank_mul_finrank_span (K := K) f
    (h.comp e he)
  have hrange : (Set.range fun i ↦ u (e i)) =
      u '' {i : Fin (finrank F K * k) | i.val ≤ finrank F K * j.val} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, Nat.lt_succ_iff.mp i.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i.val, Nat.lt_succ_of_le hi⟩, ?_⟩
      have hei : e ⟨i.val, Nat.lt_succ_of_le hi⟩ = i := Fin.ext rfl
      simpa using congrArg u hei
  rw [hrange, Fintype.card_fin] at hcount
  by_contra hcon
  push Not at hcon
  have hmul : finrank F K * finrank K (span K
      (u '' {i : Fin (finrank F K * k) | i.val ≤ finrank F K * j.val})) ≤
      finrank F K * j.val :=
    Nat.mul_le_mul_left _ hcon
  omega

end RestrictScalars

end

end Upstream15

-- Upstream file ArithmeticHeights/AdaptedBasis.lean
section Upstream16
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/







/-!
# A lattice basis adapted to a flag

Let `L` be a discrete `ℤ`-submodule of a finite-dimensional real normed space `E`, and let
`v 0, …, v (n - 1)` be `ℝ`-linearly independent vectors of `L`, with `n = finrank ℝ E`. This file
builds a `ℤ`-basis `b 0, …, b (n - 1)` of `L` adapted to the flag the `v i` span: for every `j`,
the first `j` members of `b` are a `ℤ`-basis of `L ∩ span ℝ (v 0, …, v (j - 1))`.

## Main definitions

* `ZLattice.flagPart`: the `j`-th step `L ∩ span ℝ (v 0, …, v (j - 1))` of the flag, as a
  `ℤ`-submodule. The construction below is an induction along it, and so is the basis from the
  successive minima of Layer 4.6.

## Main results

* `ZLattice.exists_basis_adapted`: the adapted basis, stated both integrally — the `ℤ`-span of the
  first `j` basis vectors is exactly the part of `L` in the span of the first `j` of the `v i` —
  and in the weaker `ℝ`-form, that the two flags of subspaces coincide.
* `ZLattice.exists_basis_mem_span_int_of_mem_span_real`: the consequence the geometry of numbers
  uses, that a lattice point in the span of the first `j` of the `v i` is an *integer* combination
  of the first `j` basis vectors.
* `ZLattice.exists_extending`: the induction step in isolation — across a saturated step of rank
  one, a single vector `y` generates the quotient, in the form `Basis.mkFinSnocOfLE` consumes.
* `ZLattice.extending_congr`: that generating vector is determined only modulo the smaller
  module, which is the freedom Layer 4.6 spends on making the new basis vector short.
* `ZLattice.discreteTopology_of_le` and `ZLattice.finrank_int_eq_finrank_real`: the two facts about
  a submodule of a discrete lattice that the construction rests on, stated at arbitrary rank — it
  is discrete, and its `ℤ`-rank is the `ℝ`-dimension of its span. Minkowski's second theorem needs
  both for the sublattices cut out by the flag.

## Implementation notes

The construction is the modern one and not Cassels': the part `flagPart L v j` of `L` in the
`j`-th subspace of the flag is saturated in `flagPart L v (j + 1)` — no nonzero multiple of a
lattice point lies in it unless the point does, because the subspaces are `ℝ`-subspaces — so the
quotient is finitely generated and torsion-free, hence free, and its rank is `1` by the
rank-nullity theorem. A generator of that quotient extends a basis of `flagPart L v j` to a basis
of `flagPart L v (j + 1)` through Mathlib's `Basis.mkFinSnocOfLE`, and `n` steps reach `L` itself.

⚠ **All the analysis is in one rank computation.** Discreteness is used twice: to know that the
parts of `L` are finitely generated over `ℤ`, which is Mathlib's
`instModuleFinite_of_discrete_submodule`, and — indispensably — for
`finrank ℤ (flagPart L v j) = finrank ℝ (span ℝ (flagPart L v j))`, which is Mathlib's
`Real.finrank_eq_int_finrank_of_discrete`. A non-discrete subgroup such as `ℤ + ℤ √2 ⊆ ℝ` is
finitely generated but has `ℤ`-rank larger than the dimension of its span, and then the quotients
above are free of rank `> 1` and no single vector extends the basis. The induction step is
therefore stated with no topology at all: it asks for the rank as a hypothesis.

⚠ **`IsZLattice ℝ L` is not needed.** The independent family already spans `E` over `ℝ`, so a
lattice that contains it spans `E`; asking for the instance would be asking for a consequence of
the hypotheses.

## References

J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Springer (1959), Chapter I,
Theorem I: for a sublattice `Λ` of a lattice `M` and a basis `a 1, …, a n` of `Λ`, a basis
`b 1, …, b n` of `M` with `a i = ∑_{j ≤ i} v i j • b j` and `v i i ≠ 0` (part B; part A is the
converse, the Hermite normal form of a sublattice). That triangular shape is the `ℝ`-form below,
and the integral form follows from it because the `b i` are a basis of `M`.

This is the lattice content of Chapter VIII, Lemma 2 — the basis such that `F x < λ i` forces `x`
to be an integer combination of `b 1, …, b (i - 1)` — which is Cassels' Theorem I of Chapter I
applied to the family of Lemma 1, the family realizing the successive minima.

This is infrastructure for Layers 4.2 and 4.6 of the `ArithmeticHeights` roadmap.
-/

section

open Module Set Submodule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace ZLattice

/-! ### Discreteness and rank -/

omit [NormedSpace ℝ E] in
/-- A `ℤ`-submodule of a discrete one is discrete: the inclusion is a continuous injection. This
is stated for a submodule of arbitrary rank, which is what the sublattices cut out by a flag of
subspaces need; Mathlib's instances for lattices assume full rank. -/
theorem discreteTopology_of_le {L N : Submodule ℤ E} [DiscreteTopology L] (h : N ≤ L) :
    DiscreteTopology N := by
  refine DiscreteTopology.of_continuous_injective (f := fun x : N ↦ (⟨(x : E), h x.2⟩ : L))
    (continuous_subtype_val.subtype_mk _) fun x y hxy ↦ ?_
  have hxy' : (x : E) = (y : E) := congrArg (fun z : L ↦ (z : E)) hxy
  exact Subtype.ext hxy'

/-- The `ℤ`-rank of a submodule of a discrete lattice is the `ℝ`-dimension of its span. This is
the step discreteness is indispensable for: `ℤ + ℤ √2` has `ℤ`-rank two inside a line. -/
theorem finrank_int_eq_finrank_real [FiniteDimensional ℝ E] {L N : Submodule ℤ E}
    [DiscreteTopology L] (h : N ≤ L) : finrank ℤ N = finrank ℝ (span ℝ (N : Set E)) := by
  have hdisc : DiscreteTopology (span ℤ (N : Set E)) := by
    rw [Submodule.span_eq]
    exact discreteTopology_of_le h
  have h2 := Real.finrank_eq_int_finrank_of_discrete hdisc
  rw [Set.finrank, Set.finrank, Submodule.span_eq] at h2
  exact h2.symm

/-! ### The flag of an independent family -/

/-- The part of a lattice `L` inside the `ℝ`-span of the first `j` members of a family `v`: the
`j`-th step of the flag along which an adapted basis is built. -/
def flagPart {n : ℕ} (L : Submodule ℤ E) (v : Fin n → E) (j : ℕ) : Submodule ℤ E :=
  L ⊓ (span ℝ (v '' {i : Fin n | (i : ℕ) < j})).restrictScalars ℤ

theorem mem_flagPart {n : ℕ} (L : Submodule ℤ E) (v : Fin n → E) (j : ℕ) {x : E} :
    x ∈ flagPart L v j ↔ x ∈ L ∧ x ∈ span ℝ (v '' {i : Fin n | (i : ℕ) < j}) :=
  Iff.rfl

theorem flagPart_le {n : ℕ} (L : Submodule ℤ E) (v : Fin n → E) (j : ℕ) : flagPart L v j ≤ L :=
  inf_le_left

theorem flagPart_zero {n : ℕ} (L : Submodule ℤ E) (v : Fin n → E) : flagPart L v 0 = ⊥ := by
  have hempty : {i : Fin n | (i : ℕ) < 0} = (∅ : Set (Fin n)) := by ext i; simp
  rw [flagPart, hempty]
  simp

theorem flagPart_mono {n : ℕ} (L : Submodule ℤ E) (v : Fin n → E) {j k : ℕ} (hjk : j ≤ k) :
    flagPart L v j ≤ flagPart L v k := by
  rintro x ⟨hxL, hxW⟩
  exact ⟨hxL, span_mono (Set.image_mono fun i hi ↦ lt_of_lt_of_le hi hjk) hxW⟩

theorem mem_flagPart_of_lt {n : ℕ} (L : Submodule ℤ E) (v : Fin n → E) (hvL : ∀ i, v i ∈ L)
    {i : Fin n} {j : ℕ} (hij : (i : ℕ) < j) : v i ∈ flagPart L v j :=
  ⟨hvL i, subset_span ⟨i, hij, rfl⟩⟩

/-- The steps of the flag span the subspaces they were cut out of: no `ℝ`-dimension is lost by
intersecting with the lattice, because the lattice already contains a spanning family. -/
theorem span_flagPart {n : ℕ} (L : Submodule ℤ E) (v : Fin n → E) (hvL : ∀ i, v i ∈ L) (j : ℕ) :
    span ℝ ((flagPart L v j : Submodule ℤ E) : Set E) = span ℝ (v '' {i : Fin n | (i : ℕ) < j}) :=
  le_antisymm (span_le.2 fun _ hx ↦ hx.2) (span_le.2 (by
    rintro _ ⟨i, hi, rfl⟩
    exact subset_span (mem_flagPart_of_lt L v hvL hi)))

/-- **The steps of the flag are saturated.** A lattice point a nonzero multiple of which lies in
`flagPart L v j` lies there itself: the `j`-th subspace is an `ℝ`-subspace, so it is closed under
dividing by a nonzero integer. -/
theorem flagPart_saturated {n : ℕ} (L : Submodule ℤ E) (v : Fin n → E) {c : ℤ} (hc : c ≠ 0)
    {j : ℕ} {z : E} (hz : z ∈ L) (hcz : c • z ∈ flagPart L v j) : z ∈ flagPart L v j := by
  rw [mem_flagPart]
  refine ⟨hz, ?_⟩
  have h1 : (c : ℝ) • z ∈ span ℝ (v '' {i : Fin n | (i : ℕ) < j}) := by
    rw [Int.cast_smul_eq_zsmul]
    exact ((mem_flagPart L v j).1 hcz).2
  have hz' : z = ((c : ℝ))⁻¹ • ((c : ℝ) • z) := by
    rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hc), one_smul]
  rw [hz']
  exact Submodule.smul_mem _ _ h1

/-- The `j`-th step of the flag has `ℤ`-rank `j`. This is where discreteness enters. -/
theorem finrank_flagPart [FiniteDimensional ℝ E] {n : ℕ} (L : Submodule ℤ E) [DiscreteTopology L]
    (v : Fin n → E) (hv : LinearIndependent ℝ v) (hvL : ∀ i, v i ∈ L) {j : ℕ} (hj : j ≤ n) :
    finrank ℤ (flagPart L v j) = j := by
  have hset : v '' {i : Fin n | (i : ℕ) < j} = Set.range (v ∘ Fin.castLE hj) := by
    rw [Set.range_comp, Fin.range_castLE]
  rw [finrank_int_eq_finrank_real (flagPart_le L v j), span_flagPart L v hvL j, hset,
    finrank_span_eq_card (hv.comp _ (Fin.castLE_injective hj)), Fintype.card_fin]

/-- The last step of the flag is the whole lattice. -/
theorem flagPart_eq_self [FiniteDimensional ℝ E] {n : ℕ} (L : Submodule ℤ E) (v : Fin n → E)
    (hn : n = finrank ℝ E) (hv : LinearIndependent ℝ v) : flagPart L v n = L := by
  have huniv : {i : Fin n | (i : ℕ) < n} = (Set.univ : Set (Fin n)) := by ext i; simp
  have hWn : span ℝ (v '' {i : Fin n | (i : ℕ) < n}) = ⊤ := by
    rw [huniv, Set.image_univ]
    exact hv.span_eq_top_of_card_eq_finrank' (by simp [hn])
  rw [flagPart, hWn, Submodule.restrictScalars_top, inf_top_eq]

/-! ### The induction step -/

omit [NormedSpace ℝ E] in
/-- **A generator of a saturated rank-one step.** If `N ≤ N'` are `ℤ`-submodules, `N'` has rank
one more than `N`, and `N` is saturated in `N'` — a point of `N'` a nonzero multiple of which lies
in `N` lies in `N` itself — then a single vector `y` of `N'` generates the quotient, in exactly
the two clauses `Basis.mkFinSnocOfLE` asks for.

No topology enters: the geometric situation supplies the rank and the saturation, and the rest is
that a finitely generated torsion-free `ℤ`-module of rank `1` is `ℤ`. -/
theorem exists_extending {N N' : Submodule ℤ E} (hle : N ≤ N') [Module.Finite ℤ N']
    (hsat : ∀ c : ℤ, c ≠ 0 → ∀ z ∈ N', c • z ∈ N → z ∈ N)
    (hrank : finrank ℤ N' = finrank ℤ N + 1) :
    ∃ y ∈ N', (∀ c : ℤ, ∀ x ∈ N, c • y + x = 0 → c = 0) ∧
      ∀ z ∈ N', ∃ c : ℤ, z + c • y ∈ N := by
  classical
  set P : Submodule ℤ N' := Submodule.comap N'.subtype N with hP
  have hPrank : finrank ℤ P = finrank ℤ N := by
    rw [hP, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq]
  have hQrank : finrank ℤ (N' ⧸ P) = 1 := by
    have h := Submodule.finrank_quotient_add_finrank (R := ℤ) P
    omega
  have htf : Module.IsTorsionFree ℤ (N' ⧸ P) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun c q hq ↦ ?_
    rcases eq_or_ne c 0 with rfl | hc
    · exact Or.inl rfl
    refine Or.inr ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective P q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hP,
      Submodule.mem_comap] at hq
    rw [Submodule.Quotient.mk_eq_zero, hP, Submodule.mem_comap]
    exact hsat c hc z z.2 (by simpa using hq)
  have hfree : Module.Free ℤ (N' ⧸ P) := Module.free_iff_isTorsionFree.2 htf
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (N' ⧸ P)) = 1 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, hQrank]
  set e : Basis (Fin 1) ℤ (N' ⧸ P) :=
    (Module.Free.chooseBasis ℤ (N' ⧸ P)).reindex (Fintype.equivFinOfCardEq hcard) with he
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective P (e 0)
  have hyN : (y : E) ∉ N := by
    intro hmem
    have : Submodule.Quotient.mk y = (0 : N' ⧸ P) :=
      (Submodule.Quotient.mk_eq_zero P).2 (by rw [hP, Submodule.mem_comap]; exact hmem)
    rw [hy] at this
    exact e.ne_zero 0 this
  have hli : ∀ c : ℤ, ∀ x ∈ N, c • (y : E) + x = 0 → c = 0 := by
    intro c x hx hcx
    by_contra hc
    refine hyN (hsat c hc _ y.2 ?_)
    rw [eq_neg_of_add_eq_zero_left hcx]
    exact neg_mem hx
  have hsp : ∀ z ∈ N', ∃ c : ℤ, z + c • (y : E) ∈ N := by
    intro z hz
    refine ⟨-(e.repr (Submodule.Quotient.mk (⟨z, hz⟩ : N')) 0), ?_⟩
    have hz' : Submodule.Quotient.mk (⟨z, hz⟩ : N')
        = e.repr (Submodule.Quotient.mk (⟨z, hz⟩ : N')) 0 • e 0 := by
      conv_lhs => rw [← e.sum_repr (Submodule.Quotient.mk (⟨z, hz⟩ : N'))]
      simp
    have hzero : Submodule.Quotient.mk
        ((⟨z, hz⟩ : N') + (-(e.repr (Submodule.Quotient.mk (⟨z, hz⟩ : N')) 0)) • y)
          = (0 : N' ⧸ P) := by
      rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, hy, neg_smul, ← hz']
      simp
    simpa [hP] using (Submodule.Quotient.mk_eq_zero P).1 hzero
  exact ⟨(y : E), y.2, hli, hsp⟩

omit [NormedSpace ℝ E] in
/-- **The generator is determined only modulo the smaller module.** Moving `y` by an element of
`N` preserves both clauses of `ZLattice.exists_extending`, so the basis vector added at each step
may be shortened before it is added. This is the whole freedom Layer 4.6 has. -/
theorem extending_congr {N N' : Submodule ℤ E} {y y' : E} (hyy' : y' - y ∈ N)
    (hli : ∀ c : ℤ, ∀ x ∈ N, c • y + x = 0 → c = 0)
    (hsp : ∀ z ∈ N', ∃ c : ℤ, z + c • y ∈ N) :
    (∀ c : ℤ, ∀ x ∈ N, c • y' + x = 0 → c = 0) ∧ ∀ z ∈ N', ∃ c : ℤ, z + c • y' ∈ N := by
  constructor
  · intro c x hx hcx
    refine hli c (c • (y' - y) + x) (N.add_mem (N.smul_mem c hyy') hx) ?_
    rw [← hcx, smul_sub]
    abel
  · intro z hz
    obtain ⟨c, hc⟩ := hsp z hz
    refine ⟨c, ?_⟩
    have heq : z + c • y' = z + c • y + c • (y' - y) := by
      rw [smul_sub]
      abel
    rw [heq]
    exact N.add_mem hc (N.smul_mem c hyy')

/-! ### The adapted basis -/

/-- **A `ℤ`-basis adapted to the flag of an independent family.** For `ℝ`-linearly independent
lattice vectors `v 0, …, v (n - 1)` spanning `E`, some `ℤ`-basis `b` of `L` has, for every `j`, its
first `j` members a `ℤ`-basis of the part of `L` in the span of `v 0, …, v (j - 1)`; in particular
the two flags of subspaces coincide.

This is Cassels' Chapter I, Theorem I, part B, in the form Chapter VIII, Lemma 2 uses it. Only
discreteness of `L` is assumed: `IsZLattice ℝ L` follows from the hypotheses on `v`. -/
theorem exists_basis_adapted [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    {n : ℕ} (hn : n = finrank ℝ E) {v : Fin n → E} (hvL : ∀ i, v i ∈ L)
    (hv : LinearIndependent ℝ v) :
    ∃ b : Basis (Fin n) ℤ L,
      (∀ j : ℕ, span ℤ ((fun i ↦ ((b i : L) : E)) '' {i : Fin n | (i : ℕ) < j}) =
          L ⊓ (span ℝ (v '' {i : Fin n | (i : ℕ) < j})).restrictScalars ℤ) ∧
      ∀ j : ℕ, span ℝ ((fun i ↦ ((b i : L) : E)) '' {i : Fin n | (i : ℕ) < j}) =
          span ℝ (v '' {i : Fin n | (i : ℕ) < j}) := by
  classical
  have key : ∀ j, j ≤ n → ∃ b : Basis (Fin j) ℤ (flagPart L v j), ∀ k, k ≤ j →
      span ℤ ((fun i ↦ ((b i : flagPart L v j) : E)) '' {i : Fin j | (i : ℕ) < k})
        = flagPart L v k := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : flagPart L v 0 = ⊥ := flagPart_zero L v
      have : Subsingleton (flagPart L v 0) := by rw [h0]; infer_instance
      refine ⟨Basis.empty _, fun k hk ↦ ?_⟩
      obtain rfl : k = 0 := Nat.le_zero.1 hk
      rw [show {i : Fin 0 | (i : ℕ) < 0} = (∅ : Set (Fin 0)) from Set.eq_empty_of_isEmpty _,
        Set.image_empty, Submodule.span_empty, h0]
    | succ j ih =>
      intro hj
      obtain ⟨b, hb⟩ := ih (Nat.le_of_succ_le hj)
      have hdisc : DiscreteTopology (flagPart L v (j + 1)) :=
        discreteTopology_of_le (flagPart_le L v (j + 1))
      have hmono : flagPart L v j ≤ flagPart L v (j + 1) := flagPart_mono L v (Nat.le_succ j)
      obtain ⟨y, hyN, hli, hsp⟩ := exists_extending hmono
        (fun c hc z hz hcz ↦ flagPart_saturated L v hc (flagPart_le L v (j + 1) hz) hcz)
        (by rw [finrank_flagPart L v hv hvL hj,
              finrank_flagPart L v hv hvL (Nat.le_of_succ_le hj)])
      refine ⟨Basis.mkFinSnocOfLE b hmono y hyN hli hsp, fun k hk ↦ ?_⟩
      have hcs : ∀ i : Fin j,
          ((Basis.mkFinSnocOfLE b hmono y hyN hli hsp (Fin.castSucc i) :
              flagPart L v (j + 1)) : E) = ((b i : flagPart L v j) : E) := by
        intro i
        simp
      rcases eq_or_lt_of_le hk with rfl | hk'
      · have huniv : {i : Fin (j + 1) | (i : ℕ) < j + 1} = (Set.univ : Set (Fin (j + 1))) := by
          ext i; simpa using i.isLt
        rw [huniv, Set.image_univ,
          show (fun i ↦ ((Basis.mkFinSnocOfLE b hmono y hyN hli hsp i :
              flagPart L v (j + 1)) : E))
            = (flagPart L v (j + 1)).subtype ∘ Basis.mkFinSnocOfLE b hmono y hyN hli hsp from rfl,
          Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_subtype_top]
      · have hkj : k ≤ j := Nat.lt_succ_iff.1 hk'
        have hset : {i : Fin (j + 1) | (i : ℕ) < k}
            = Fin.castSucc '' {i : Fin j | (i : ℕ) < k} := by
          ext i
          simp only [Set.mem_ofPred_eq, Set.mem_image]
          constructor
          · intro hi
            exact ⟨⟨i, lt_of_lt_of_le hi hkj⟩, hi, by ext; rfl⟩
          · rintro ⟨i', hi', rfl⟩
            simpa using hi'
        rw [hset, ← Set.image_comp,
          show ((fun i ↦ ((Basis.mkFinSnocOfLE b hmono y hyN hli hsp i :
              flagPart L v (j + 1)) : E)) ∘ Fin.castSucc)
            = fun i ↦ ((b i : flagPart L v j) : E) from funext hcs]
        exact hb k hkj
  obtain ⟨b, hb⟩ := key n le_rfl
  have hmin : ∀ j : ℕ, {i : Fin n | (i : ℕ) < j} = {i : Fin n | (i : ℕ) < min j n} := by
    intro j
    ext i
    simp only [Set.mem_ofPred_eq, lt_min_iff, and_iff_left i.isLt]
  have hLn : flagPart L v n = L := flagPart_eq_self L v hn hv
  have hcoe : (fun i ↦ (((b.map (LinearEquiv.ofEq _ _ hLn)) i : L) : E))
      = fun i ↦ ((b i : flagPart L v n) : E) := by
    funext i
    simp
  refine ⟨b.map (LinearEquiv.ofEq _ _ hLn), fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [hcoe, hmin j]
    exact hb _ (min_le_right j n)
  · rw [hcoe, hmin j, ← Submodule.span_span_of_tower (R := ℤ) (S := ℝ),
      hb _ (min_le_right j n)]
    exact span_flagPart L v hvL _

/-- **The integral form.** With the basis of `ZLattice.exists_basis_adapted`, a lattice point in
the `ℝ`-span of `v 0, …, v (j - 1)` is an *integer* combination of `b 0, …, b (j - 1)`. This is the
shape of Cassels' Chapter VIII, Lemma 2, and it is the shape the second theorem consumes. -/
theorem exists_basis_mem_span_int_of_mem_span_real [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] {n : ℕ} (hn : n = finrank ℝ E) {v : Fin n → E} (hvL : ∀ i, v i ∈ L)
    (hv : LinearIndependent ℝ v) :
    ∃ b : Basis (Fin n) ℤ L, ∀ (j : ℕ) (x : E), x ∈ L →
      x ∈ span ℝ (v '' {i : Fin n | (i : ℕ) < j}) →
        x ∈ span ℤ ((fun i ↦ ((b i : L) : E)) '' {i : Fin n | (i : ℕ) < j}) := by
  obtain ⟨b, hb, -⟩ := exists_basis_adapted L hn hvL hv
  exact ⟨b, fun j x hxL hxs ↦ (hb j).ge (Submodule.mem_inf.2
    ⟨hxL, (Submodule.restrictScalars_mem ℤ _ x).2 hxs⟩)⟩

end ZLattice

end
end Upstream16
