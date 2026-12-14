import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.UrysohnsLemma
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# A torus approximation lemma for simultaneous slopes

A rational-linear map on the reals killing one preserves every
integral character relation among the slopes. Its values therefore
give a point in the closure of the forward orbit modulo one. We prove
the latter implication using uniform trigonometric approximation and
a maximum argument on the compact orbit closure.
-/
noncomputable section
namespace Cobham
open Set Filter UnitAddTorus
open scoped Topology
variable {I : Type} [Fintype I]

/-- Fourier monomials convert addition of points to multiplication. -/
theorem monomial_translate (n : I → ℤ) (x y : UnitAddTorus I) :
    mFourier n (x+y) = mFourier n x * mFourier n y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply,
    zsmul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

/-- If each character trivial on a is trivial on b, the difference
of a trigonometric polynomial at displacement b can be realized as
a difference at displacement a. Solve one frequency at a time. -/
theorem translate_difference (a b : UnitAddTorus I)
    (ann : ∀ n : I → ℤ, mFourier n a = 1 → mFourier n b = 1)
    (P : C(UnitAddTorus I, ℂ)) (inSpan : P ∈ Submodule.span ℂ (Set.range mFourier)) :
    ∃ Q : C(UnitAddTorus I, ℂ), ∀ x, P (x+b) - P x = Q (x+a) - Q x := by
  induction inSpan using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨n,rfl⟩ := hg
    by_cases h : mFourier n a = 1
    · exact ⟨0,fun x => by simp [monomial_translate,ann n h]⟩
    refine ⟨((mFourier n b - 1) / (mFourier n a - 1)) • mFourier n,fun x => ?_⟩
    simp only [ContinuousMap.smul_apply,smul_eq_mul,monomial_translate]
    have nz := sub_ne_zero.mpr h
    field_simp
  | zero => exact ⟨0,fun _ => rfl⟩
  | add g h _ _ hg hh =>
    obtain ⟨G,hG⟩ := hg
    obtain ⟨H,hH⟩ := hh
    refine ⟨G+H,fun x => ?_⟩
    simp only [ContinuousMap.add_apply]
    linear_combination hG x + hH x
  | smul c g _ hg =>
    obtain ⟨G,hG⟩ := hg
    refine ⟨c • G,fun x => ?_⟩
    simp only [ContinuousMap.smul_apply,smul_eq_mul,← mul_sub,hG]

/-- Separate a putative missing coset from the closure H by a
continuous function taking values zero and one. An approximating
polynomial would give a strictly positive difference everywhere on H,
impossible at a maximizer of the real part of its transfer function. -/
theorem torus_annihilator (a b : UnitAddTorus I)
    (ann : ∀ n : I → ℤ, mFourier n a = 1 → mFourier n b = 1) :
    b ∈ closure (Set.range fun n : ℕ => n • a) := by
  let H := (AddSubgroup.zmultiples a).topologicalClosure
  rw [← closure_range_zsmul_eq_nsmul,← AddSubgroup.coe_zmultiples,
    ← AddSubgroup.topologicalClosure_coe]
  change b ∈ H
  by_contra missing
  have closed : IsClosed (H : Set (UnitAddTorus I)) := AddSubgroup.isClosed_topologicalClosure _
  have compact := closed.isCompact
  let J := (fun x => x+b) '' (H : Set (UnitAddTorus I))
  have cj : IsClosed J := (compact.image (continuous_id.add continuous_const)).isClosed
  have dis : Disjoint (H : Set (UnitAddTorus I)) J := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨y,hy,rfl⟩
    exact missing (by simpa using H.sub_mem hx hy)
  obtain ⟨g,low,high,_⟩ := exists_continuous_zero_one_of_isClosed closed cj dis
  let f : C(UnitAddTorus I,ℂ) := ⟨fun x => (g x : ℂ), by fun_prop⟩
  have dense : f ∈ (Submodule.span ℂ (Set.range mFourier)).topologicalClosure := by
    rw [span_mFourier_closure_eq_top]; trivial
  obtain ⟨P,hP,near⟩ := Metric.mem_closure_iff.mp dense (1/3) (by norm_num)
  obtain ⟨Q,hQ⟩ := translate_difference a b ann P hP
  obtain ⟨x,hx,maximum⟩ := compact.exists_isMaxOn ⟨0,H.zero_mem⟩
    (f := fun z => (Q z).re) (by fun_prop)
  have ha : a ∈ H := AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples a)
  have no : (Q (x+a)).re ≤ (Q x).re := maximum (H.add_mem hx ha)
  have err (z) : |g z - (P z).re| < 1/3 := by
    rw [dist_eq_norm] at near
    have h := (Complex.abs_re_le_norm ((f-P) z)).trans_lt
      (((f-P).norm_coe_le_norm z).trans_lt near)
    exact h
  have lo : g x = 0 := low hx
  have hi : g (x+b) = 1 := high ⟨x,hx,rfl⟩
  have eq := congrArg Complex.re (hQ x)
  rw [Complex.sub_re,Complex.sub_re] at eq
  linarith [(abs_lt.mp (err x)).1,(abs_lt.mp (err (x+b))).2]

/-- Reduce a real vector modulo one, coordinate by coordinate. -/
def phaseVector (a : I → ℝ) : UnitAddTorus I := fun i => (a i : UnitAddCircle)

/-- Reduction commutes with finite integer sums. -/
theorem frequency_one (a : I → ℝ) (n : I → ℤ) :
    mFourier n (phaseVector a) = 1 ↔
      (∑ i, n i • a i) ∈ Set.range (Int.cast : ℤ → ℝ) := by
  have id (s : Finset I) :
      (∏ i ∈ s, fourier (n i) (phaseVector a i)) =
        ((AddCircle.toCircle ((↑(∑ i ∈ s, n i • a i)) : UnitAddCircle)) : ℂ) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,AddCircle.coe_add,
        AddCircle.toCircle_add,Circle.coe_mul,AddCircle.coe_zsmul,fourier_apply]
      rfl
  change (∏ i, fourier (n i) (phaseVector a i)) = 1 ↔ _
  rw [id]
  have eq (x : UnitAddCircle) : (x.toCircle : ℂ) = 1 ↔ x = 0 := by
    change (x.toCircle : ℂ) = ((1 : Circle) : ℂ) ↔ _
    constructor
    · intro h
      apply AddCircle.injective_toCircle one_ne_zero
      rw [AddCircle.toCircle_zero]
      exact Subtype.ext h
    · rintro rfl
      rw [AddCircle.toCircle_zero]
  rw [eq, AddCircle.coe_eq_zero_iff]
  simp [Set.mem_range,zsmul_eq_mul]

/-- A rational-linear map killing one annihilates every integer.
All the character relations of the rotation therefore persist. -/
theorem linear_orbit (a : I → ℝ) (φ : ℝ →ₗ[ℚ] ℝ) (zero : φ 1 = 0) :
    phaseVector (φ ∘ a) ∈ closure (Set.range fun j : ℕ => j • phaseVector a) := by
  apply torus_annihilator
  intro n h
  rw [frequency_one] at h ⊢
  obtain ⟨z,hz⟩ := h
  refine ⟨0,?_⟩
  have id : φ (z : ℝ) = 0 := by
    simpa [zero] using (map_zsmul φ z (1 : ℝ))
  rw [hz,map_sum] at id
  simpa only [map_zsmul,Int.cast_zero,Function.comp_apply] using id.symm

#print axioms monomial_translate
#print axioms translate_difference
#print axioms torus_annihilator
#print axioms frequency_one
#print axioms linear_orbit
end Cobham
