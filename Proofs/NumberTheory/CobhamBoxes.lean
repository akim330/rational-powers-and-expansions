import Proofs.NumberTheory.CobhamSavings
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Int.Interval

/-!
# Choosing the shifts

For an arbitrary finite support, surround an inner integer cube by a
fixed margin and increase its side length until the volume at most
doubles. Each row to be replaced is indexed by the pivot coordinate
and one inner shift. The outer cube indexes all available shifts.
-/

noncomputable section
namespace Cobham
open Filter NumberField
open scoped Topology

/-- The extra width k is fixed first. The side length m can then be
chosen to make the quotient of volumes arbitrarily close to one. -/
theorem cube_ratio (k r : ℕ) : ∃ m : ℕ, 2 ≤ m ∧ (m+k)^r ≤ 2 * m^r := by
  have lim : Tendsto (fun m : ℕ => (1 + (k : ℝ) / m)^r) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))).pow r
  obtain ⟨m, hm, lt⟩ := ((eventually_ge_atTop 2).and
    (lim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))).exists
  have mp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have eq : 1 + (k : ℝ) / m = ((m : ℝ) + k) / m := by rw [add_div, div_self mp.ne']
  change (1 + (k : ℝ) / m)^r < 2 at lt
  rw [eq, div_pow, div_lt_iff₀ (pow_pos mp r)] at lt
  exact ⟨m, hm, by exact_mod_cast lt.le⟩

variable {K J : Type} [Field K] [NumberField K] [Fintype J] {r : ℕ}

/-- The outer box W supplies columns. The set U of rows to replace
is already embedded into the column type to avoid any reindexing. -/
structure Boxes (s : Savings K J r) where
  W : Finset (Fin r → ℤ)
  U : Finset (J × ↥W)
  size : 1 < W.card
  ratio : W.card ≤ 2 * U.card
  pivot : ∀ q ∈ U, q.1 = s.i
  cover : ∀ q ∈ U, ∀ j a, s.c j a ≠ 0 → q.2.val + a - s.p ∈ W

/-- Bound every coordinate of every support difference by one integer
margin. Using finite ranges avoids any growth restriction on the support. -/
theorem choose_boxes (s : Savings K J r) : Nonempty (Boxes s) := by
  classical
  let shift (j : J) (a : (s.c j).support) (l : Fin r) := (a.val l - s.p l).natAbs
  obtain ⟨d, hd⟩ := Finite.bddAbove_range
    (fun z : (Σ j, ↥(s.c j).support) × Fin r => shift z.1.1 z.1.2 z.2)
  obtain ⟨m, hm, ratio⟩ := cube_ratio (2*d) r
  let V := Finset.Icc (fun _ : Fin r => (0 : ℤ)) (fun _ => (m : ℤ)-1)
  let W := Finset.Icc (fun _ : Fin r => -(d : ℤ)) (fun _ => (m : ℤ)-1+d)
  have sub : V ⊆ W := by
    intro a ha
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp ha
    exact Finset.mem_Icc.mpr ⟨fun l => (neg_nonpos.mpr (Int.natCast_nonneg d)).trans (lo l),
      fun l => (hi l).trans (le_add_of_nonneg_right (Int.natCast_nonneg d))⟩
  let row (a : V) : J × ↥W := (s.i, ⟨a.val, sub a.property⟩)
  have inj : Function.Injective row := fun _ _ h =>
    Subtype.ext (congrArg (fun q : J × ↥W => q.2.val) h)
  let U := Finset.univ.image row
  have vcard : V.card = m^r := by simp [V, Pi.card_Icc, Int.card_Icc]
  have ucard : U.card = m^r := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_coe, vcard]
  have width : ((m : ℤ)-1+d+1 - -(d : ℤ)).toNat = m+2*d := by omega
  have wcard : W.card = (m+2*d)^r := by
    simp only [W, Pi.card_Icc, Int.card_Icc, width, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  refine ⟨⟨W, U, ?_, by rwa [wcard, ucard], ?_, ?_⟩⟩
  · rw [wcard]
    exact one_lt_pow₀ (by omega) s.rank.ne'
  · intro q hq
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hq
    rfl
  · intro q hq j a nonzero
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp z.property
    have each (l : Fin r) : -(d : ℤ) ≤ z.val l + a l - s.p l ∧
        z.val l + a l - s.p l ≤ (m : ℤ)-1+d := by
      have bound : (a l - s.p l).natAbs ≤ d :=
        hd ⟨(⟨j, ⟨a, Finsupp.mem_support_iff.mpr nonzero⟩⟩, l), rfl⟩
      have h₁ : 0 ≤ z.val l := lo l
      have h₂ : z.val l ≤ (m : ℤ)-1 := hi l
      omega
    exact Finset.mem_Icc.mpr ⟨fun l => (each l).1, fun l => (each l).2⟩

#print axioms cube_ratio
#print axioms choose_boxes

end Cobham
