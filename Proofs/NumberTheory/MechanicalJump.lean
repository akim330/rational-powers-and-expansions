import Proofs.NumberTheory.MechanicalBlocks
import Proofs.NumberTheory.SlopePhases

/-!
# Two orbit points across a single discontinuity

Fix an arbitrary finite horizon. At the chosen phase all readings
except one are continuous. Perturb the rational-linear map in both
directions, and approximate these two perturbed vectors by actual
shifts. This avoids taking one-sided limits of infinite series.
-/
noncomputable section
namespace Cobham
open Filter Set
open scoped Topology Classical

/-- Away from integral arguments, a whole neighborhood gives the
same reading, for either endpoint convention. -/
theorem reading_stable (b : Bool) {x : ℝ} (ok : x ∉ Set.range (Int.cast : ℤ → ℝ)) :
    ∀ᶠ y in 𝓝 x, reading b y = reading b x := by
  cases b with
  | false =>
    have h := Ioo_mem_nhds (Int.floor_lt_self_iff.mpr ok) (Int.lt_floor_add_one x)
    exact Eventually.mono h fun y hy => Int.floor_eq_iff.mpr ⟨hy.1.le,hy.2⟩
  | true =>
    have lt : x < ⌈x⌉ := lt_of_le_of_ne (Int.le_ceil x) (fun e => ok ⟨_,e.symm⟩)
    have h := Ioo_mem_nhds (show (⌈x⌉:ℝ)-1 < x by linarith [Int.ceil_lt_add_one x]) lt
    exact Eventually.mono h fun y hy => Int.ceil_eq_iff.mpr ⟨hy.1,hy.2.le⟩

/-- Crossing zero inside (-1,1) increases either reading by one. -/
theorem reading_jump (b : Bool) {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo (-1) 0) :
    reading b x - reading b y = 1 := by
  cases b
  · have ex := Int.floor_eq_zero_iff.mpr (show x ∈ Ico 0 1 from ⟨hx.1.le,hx.2⟩)
    have ey : ⌊y⌋ = -1 := Int.floor_eq_iff.mpr (by
      push_cast; exact ⟨hy.1.le,by linarith [hy.2]⟩)
    simp [reading,ex,ey]
  · have ex : ⌈x⌉ = 1 := Int.ceil_eq_iff.mpr (by
      push_cast; exact ⟨by linarith [hx.1],hx.2.le⟩)
    have ey := Int.ceil_eq_zero_iff.mpr (show y ∈ Ioc (-1) 0 from ⟨hy.1,hy.2.le⟩)
    simp [reading,ex,ey]

variable {I : Type} [Fintype I] {a : I → ℝ}

/-- Perturb within an arbitrary neighborhood G of the isolated point.
The functional ψ sends the chosen slope to one. Both perturbations
annihilate the constant, so both can be approximated by forward shifts. -/
theorem both_sides (sep : SeparateSlopes a) (i : I)
    (φ : ℝ →ₗ[ℚ] ℝ) (zero : φ 1 = 0)
    (P : (I → ℝ) → Prop) (stable : ∀ᶠ x in 𝓝 (φ ∘ a), P x) :
    ∃ (p q : ℕ) (x y : I → ℝ), P x ∧ P y ∧
      x i - φ (a i) ∈ Ioo 0 1 ∧ y i - φ (a i) ∈ Ioo (-1) 0 ∧
      (∀ j, ∃ z : ℤ, p*a j = x j + z) ∧ (∀ j, ∃ z : ℤ, q*a j = y j + z) := by
  obtain ⟨G,sub,op,mem⟩ := mem_nhds_iff.mp (show {x | P x} ∈ 𝓝 (φ ∘ a) from stable)
  obtain ⟨ψ,kill,one⟩ := prescribe (sep.1 i) 1
  have z : ψ 1 = 0 := kill 1 rfl
  let shift (r : ℝ) := φ + r • ψ
  have continuous : Continuous (fun r => shift r ∘ a) := by
    apply continuous_pi
    intro j
    simp only [Function.comp_apply,shift,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    fun_prop
  have atZero : shift 0 ∘ a ∈ G := by simpa [shift] using mem
  have near : ∀ᶠ r in 𝓝 (0:ℝ), shift r ∘ a ∈ G :=
    continuous.continuousAt (op.mem_nhds atZero)
  have neg : ∀ᶠ r in 𝓝 (0:ℝ), shift (-r) ∘ a ∈ G :=
    (show Tendsto (fun r : ℝ => -r) (𝓝 0) (𝓝 0) by
      simpa using (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).neg).eventually near
  have posSmall : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨r,⟨pos,lt⟩,plus,minus⟩ :=
    (posSmall.and ((near.and neg).filter_mono nhdsWithin_le_nhds)).exists
  have change (s) : (shift s ∘ a) i - φ (a i) = s := by simp [shift,one]
  have side (s : ℝ) (inside : shift s ∘ a ∈ G) (l u : ℝ) (ls : l < s) (su : s < u) :
      ∃ (p : ℕ) (x : I → ℝ), (P x ∧ x i - φ (a i) ∈ Ioo l u) ∧
        ∀ j, ∃ z : ℤ, p*a j = x j + z := by
    have cc : Continuous (fun x : I → ℝ => x i - φ (a i)) := by fun_prop
    refine orbit_lift a (shift s) (by simp [shift,zero,z]) ?_
    have m : (shift s ∘ a) i - φ (a i) ∈ Ioo l u := by rw [change]; exact ⟨ls,su⟩
    filter_upwards [op.mem_nhds inside, cc.continuousAt (isOpen_Ioo.mem_nhds m)] with x hx h
    exact ⟨sub hx,h⟩
  obtain ⟨p,x,⟨px,hx⟩,ex⟩ := side r plus 0 1 pos lt
  obtain ⟨q,y,⟨py,hy⟩,ey⟩ := side (-r) minus (-1) 0 (by linarith) (by linarith)
  exact ⟨p,q,x,y,px,py,hx,hy,ex,ey⟩

/-- The cumulative reading has one exceptional index m. After
differencing to get the digits, the first exceptional digit gains
one and the second loses one. All other components agree. -/
theorem isolated_digits (sep : SeparateSlopes a) (b : I → Bool) (ρ : I → ℝ)
    (i : I) (m H : ℕ) :
    ∃ p q : ℕ, ∀ j k, k < H →
      rotationWord (b j) (a j) (ρ j) (p+k) - rotationWord (b j) (a j) (ρ j) (q+k) =
        (if j = i ∧ k+1 = m then 1 else 0) - (if j = i ∧ k = m then 1 else 0) := by
  obtain ⟨φ,z,center,avoid⟩ := isolated_phase sep ρ i m
  let U (j : I) (k : ℕ) (x : I → ℝ) := ρ j + x j + k*a j
  let P (x : I → ℝ) := ∀ j, ∀ k ∈ Finset.range (H+1), j ≠ i ∨ k ≠ m →
    reading (b j) (U j k x) = reading (b j) (U j k (φ ∘ a))
  have stable : ∀ᶠ x in 𝓝 (φ ∘ a), P x := by
    apply eventually_all.mpr
    intro j
    apply (eventually_all_finset _).mpr
    intro k _
    by_cases h : j ≠ i ∨ k ≠ m
    · have c : Continuous (U j k) := by unfold U; fun_prop
      exact (c.continuousAt.eventually (reading_stable (b j) (avoid j k h))).mono
        fun _ e _ => e
    exact Eventually.of_forall fun _ diff => (h diff).elim
  obtain ⟨p,q,x,y,px,py,hx,hy,ex,ey⟩ := both_sides sep i φ z P stable
  have jump (j : I) (k : ℕ) (le : k ≤ H) :
      reading (b j) (U j k x) - reading (b j) (U j k y) =
        if j = i ∧ k = m then 1 else 0 := by
    split
    · next h =>
      obtain ⟨rfl,rfl⟩ := h
      apply reading_jump
      · rw [show U j k x = x j - φ (a j) by unfold U; linarith]
        exact hx
      · rw [show U j k y = y j - φ (a j) by unfold U; linarith]
        exact hy
    · next h =>
      have diff : j ≠ i ∨ k ≠ m := by tauto
      have mem := Finset.mem_range.mpr (show k < H+1 by omega)
      rw [px j k mem diff,py j k mem diff,sub_self]
  refine ⟨p,q,fun j k hk => ?_⟩
  rw [rotation_shift _ _ _ _ _ (ex j),rotation_shift _ _ _ _ _ (ey j),
    ← jump j (k+1) hk,← jump j k hk.le]
  unfold U
  ring

#print axioms reading_stable
#print axioms reading_jump
#print axioms both_sides
#print axioms isolated_digits
end Cobham
