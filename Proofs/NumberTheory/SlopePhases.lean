import Proofs.NumberTheory.TorusClosure
import Mathlib.Analysis.Real.Cardinality

/-!
# Isolating one mechanical discontinuity

The conditions below say each slope is irrational and no second slope
belongs to the rational span of one and the first. They allow rational
relations involving three or more slopes.
-/
noncomputable section
namespace Cobham
open Filter Set
open scoped Topology Classical
variable {I : Type} {a : I → ℝ}

/-- The span version includes the one-slope case explicitly. -/
def SeparateSlopes (a : I → ℝ) : Prop :=
  (∀ i, a i ∉ Submodule.span ℚ ({1} : Set ℝ)) ∧
    ∀ i j, i ≠ j → a j ∉ Submodule.span ℚ ({1,a i} : Set ℝ)

/-- Index the constant by none. Joint independence implies all the
span exclusions, by restricting to one or two other indices. -/
theorem separate_of_joint
    (h : LinearIndependent ℚ (fun i : Option I => i.elim (1 : ℝ) a)) : SeparateSlopes a := by
  constructor
  · intro i
    simpa only [Set.image_singleton,Option.elim_none,Option.elim_some] using
      h.notMem_span_image (x := some i) (s := {none}) (by simp)
  · intro i j ne
    simpa only [Set.image_insert_eq,Set.image_singleton,Option.elim_none,Option.elim_some] using
      h.notMem_span_image (x := some j) (s := {none,some i}) (by simp [ne.symm])

/-- Choose a rational-linear map vanishing on S and prescribing the
image of one independent element. No continuity of this map is used. -/
theorem prescribe {S : Set ℝ} {x : ℝ} (out : x ∉ Submodule.span ℚ S) (y : ℝ) :
    ∃ φ : ℝ →ₗ[ℚ] ℝ, (∀ z ∈ S, φ z = 0) ∧ φ x = y := by
  obtain ⟨φ,hp,e⟩ := LinearMap.exists_extend_of_notMem 0 out y
  exact ⟨φ,fun z hz => DFunLike.congr_fun hp ⟨z,Submodule.subset_span hz⟩,e⟩

/-- Avoid a countable collection of bad values at every other slope.
When inserting j we perturb the old map in a direction fixing both
one and a i. For every coordinate moved, only countably many scalar
parameters are forbidden. -/
theorem avoid_phases [Fintype I] (sep : SeparateSlopes a) (i : I) (y : ℝ)
    (bad : I → Set ℝ) (ct : ∀ j, (bad j).Countable) :
    ∃ φ : ℝ →ₗ[ℚ] ℝ, φ 1 = 0 ∧ φ (a i) = y ∧ ∀ j, i ≠ j → φ (a j) ∉ bad j := by
  suffices ∀ s : Finset I, ∃ φ : ℝ →ₗ[ℚ] ℝ, φ 1 = 0 ∧ φ (a i) = y ∧
      ∀ j ∈ s, i ≠ j → φ (a j) ∉ bad j by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨φ,z,e⟩ := prescribe (sep.1 i) y
    exact ⟨φ,z 1 rfl,e,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨φ,z,e,old⟩ := ih
    by_cases eq : i = j
    · subst j
      refine ⟨φ,z,e,fun k hk ne => old k ?_ ne⟩
      exact (Finset.mem_insert.mp hk).resolve_left ne.symm
    obtain ⟨ψ,hψ,one⟩ := prescribe (sep.2 i j eq) 1
    let fail (k : I) : Set ℝ :=
      (fun x => (x - φ (a k)) / ψ (a k)) '' bad k
    have count : (⋃ k, fail k).Countable := countable_iUnion fun k => (ct k).image _
    have ex : ∃ r : ℝ, r ∉ ⋃ k, fail k := by
      by_contra! h
      exact Set.not_countable_univ (count.mono fun r _ => h r)
    obtain ⟨r,hr⟩ := ex
    have zero := hψ 1 (Set.mem_insert _ _)
    have fixed := hψ (a i) (Set.mem_insert_of_mem _ rfl)
    refine ⟨φ + r • ψ,by simp [zero,z],by simp [fixed,e],?_⟩
    intro k hk ne
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    by_cases stop : ψ (a k) = 0
    · have prior : k ∈ s := (Finset.mem_insert.mp hk).resolve_left
        (by rintro rfl; exact one_ne_zero (one.symm.trans stop))
      simpa [stop] using old k prior ne
    intro hit
    exact hr (Set.mem_iUnion.mpr ⟨k,_,hit,by dsimp only; rw [add_sub_cancel_left,mul_div_cancel_right₀ _ stop]⟩)

/-- At the chosen phase just the floor/ceiling at (i,m) has integral
argument. For i itself this follows by applying a map sending the
irrational slope to one and the constant to zero. -/
theorem isolated_phase [Fintype I] (sep : SeparateSlopes a) (ρ : I → ℝ) (i : I) (m : ℕ) :
    ∃ φ : ℝ →ₗ[ℚ] ℝ, φ 1 = 0 ∧ ρ i + φ (a i) + m*a i = 0 ∧
      ∀ j k, (j ≠ i ∨ k ≠ m) →
        ρ j + φ (a j) + (k : ℕ)*a j ∉ Set.range (Int.cast : ℤ → ℝ) := by
  let bad (j : I) := Set.range fun p : ℕ × ℤ => (p.2 : ℝ) - ρ j - p.1*a j
  obtain ⟨φ,z,e,ok⟩ := avoid_phases sep i (-ρ i - m*a i) bad (fun _ => Set.countable_range _)
  refine ⟨φ,z,by rw [e]; ring,?_⟩
  rintro j k diff ⟨u,hu⟩
  by_cases h : j = i
  · subst j
    obtain ⟨ψ,hψ,one⟩ := prescribe (sep.1 i) 1
    have zero := hψ 1 rfl
    have eq : (u : ℝ) = k • a i - m • a i := by
      rw [hu,e,nsmul_eq_mul,nsmul_eq_mul]
      ring
    have int : ψ (u : ℝ) = 0 := by simpa [zero] using (map_zsmul ψ u (1 : ℝ))
    rw [eq,map_sub,map_nsmul,map_nsmul,one,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one] at int
    exact (diff.resolve_left (not_not.mpr rfl)) (by exact_mod_cast sub_eq_zero.mp int)
  exact ok j (Ne.symm h) ⟨(k,u),by dsimp; rw [hu]; ring⟩

/-- A neighborhood of any permitted real phase vector is reached
modulo integers. Project the whole neighborhood by the open quotient
map, then choose real representatives in that neighborhood. -/
theorem orbit_lift [Fintype I] (a : I → ℝ) (φ : ℝ →ₗ[ℚ] ℝ) (zero : φ 1 = 0)
    {P : (I → ℝ) → Prop} (near : ∀ᶠ x in 𝓝 (φ ∘ a), P x) :
    ∃ (j : ℕ) (x : I → ℝ), P x ∧ ∀ i, ∃ z : ℤ, j * a i = x i + z := by
  have op : IsOpenMap (phaseVector (I := I)) := by
    have each : IsOpenMap (fun x : ℝ => (x : UnitAddCircle)) :=
      QuotientAddGroup.isOpenMap_coe
    exact IsOpenMap.piMap (f := fun _ : I => fun x : ℝ => (x : UnitAddCircle))
      (fun _ => each) (Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)
  have nb := op.image_mem_nhds (show {x | P x} ∈ 𝓝 (φ ∘ a) from near)
  obtain ⟨_,⟨x,hx,e⟩,⟨j,rfl⟩⟩ := mem_closure_iff_nhds.mp (linear_orbit a φ zero) _ nb
  refine ⟨j,x,hx,fun i => ?_⟩
  have eq : ((↑(j • a i) : UnitAddCircle) - (x i : UnitAddCircle)) = 0 := by
    rw [AddCircle.coe_nsmul]
    exact sub_eq_zero.mpr (congrFun e.symm i)
  rw [← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff] at eq
  obtain ⟨z,hz⟩ := eq
  rw [nsmul_eq_mul,zsmul_eq_mul,mul_one] at hz
  exact ⟨z,by linarith⟩

#print axioms separate_of_joint
#print axioms prescribe
#print axioms avoid_phases
#print axioms isolated_phase
#print axioms orbit_lift
end Cobham
