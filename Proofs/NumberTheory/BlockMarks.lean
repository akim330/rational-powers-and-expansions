import Proofs.NumberTheory.DistinctTails

/-!
# Finding boundedly many branching vertices at one scale

Use length-k factors as vertices. An unmarked vertex has a unique
successor. The initial vertex and the one at a prescribed horizon
are also marked so the walk can always be stopped.
-/

noncomputable section
namespace Cobham
open scoped Classical
variable {A : Type} {w : ℕ → A} {k i j : ℕ}

/-- Comparing factors amounts to comparing letters on a half-open interval. -/
theorem factor_eq_iff : factorAt w k i = factorAt w k j ↔
    ∀ d < k, w (i+d) = w (j+d) :=
  ⟨fun h d hd => congrFun h ⟨d,hd⟩, fun h => funext fun d => h d d.isLt⟩

/-- The new symbol after a window determines its successor. -/
theorem slide_factor (same : factorAt w k i = factorAt w k j)
    (last : w (i+k) = w (j+k)) :
    factorAt w k (i+1) = factorAt w k (j+1) := by
  apply factor_eq_iff.mpr
  intro d hd
  rw [show i+1+d=i+(d+1) by omega, show j+1+d=j+(d+1) by omega]
  rcases lt_or_eq_of_le (show d+1 ≤ k by omega) with h|h
  · exact factor_eq_iff.mp same _ h
  · rwa [h]

variable [Fintype A]

/-- Extending to the right at the same position is always possible
for an infinite word, so its complexity is nondecreasing. -/
theorem complexity_mono (w : ℕ → A) : Monotone (complexity w) := by
  intro m n mn
  let cut (x : Fin n → A) (j : Fin m) := x (Fin.castLE mn j)
  have eq : Set.range (factorAt w m) = cut '' Set.range (factorAt w n) := by
    rw [← Set.range_comp]
    rfl
  unfold complexity
  rw [eq]
  exact Set.ncard_image_le

omit [Fintype A] in
/-- Choose k between twice and three times the working scale. The
input bound is needed at a single length only. -/
theorem spare_scale (w : ℕ → A) (C n : ℕ) (pos : 0 < n)
    (few : complexity w (3*n) ≤ C*n) :
    ∃ k, 2*n ≤ k ∧ k < 3*n ∧ complexity w (k+1) ≤ complexity w k + C := by
  by_contra! bad
  have grow (i : ℕ) (hi : i ≤ n) : (C+1)*i ≤ complexity w (2*n+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := bad (2*n+i) (by omega) (by omega)
      rw [Nat.mul_succ, show 2*n+i.succ=2*n+i+1 by omega]
      have := ih (by omega)
      omega
  have h := grow n le_rfl
  rw [show 2*n+n=3*n by omega, Nat.add_mul, one_mul] at h
  omega

/-- Each branching vertex costs at least one extra length-(k+1)
factor. Choose a representative edge for each vertex and project the
remaining edges. Marking this projection covers all branching. -/
theorem mark_vertices (w : ℕ → A) (C k H : ℕ)
    (few : complexity w (k+1) ≤ complexity w k + C) :
    ∃ M : Set (Fin k → A), M.ncard ≤ C+2 ∧ factorAt w k 0 ∈ M ∧
      factorAt w k H ∈ M ∧ ∀ i j, factorAt w k i ∉ M →
        factorAt w k i = factorAt w k j → w (i+k) = w (j+k) := by
  let V := Set.range (factorAt w k)
  let E := Set.range (factorAt w (k+1))
  let cut (x : Fin (k+1) → A) (r : Fin k) := x r.castSucc
  have occ (v : V) : ∃ i, factorAt w k i = v.val := v.property
  choose index hi using occ
  let edge (v : V) := factorAt w (k+1) (index v)
  have left (v : V) : cut (edge v) = v.val := hi v
  have inj : Function.Injective edge := by
    intro v u h
    exact Subtype.ext ((left v).symm.trans ((congrArg cut h).trans (left u)))
  have sub : Set.range edge ⊆ E := by
    rintro _ ⟨v,rfl⟩
    exact Set.mem_range_self _
  let B := cut '' (E \ Set.range edge)
  have cb : B.ncard ≤ C := by
    refine (Set.ncard_image_le (f := cut) (s := E \ Set.range edge) (Set.toFinite _)).trans ?_
    rw [Set.ncard_sdiff sub (Set.toFinite _), Set.ncard_range_of_injective inj, Nat.card_coe_set_eq]
    exact Nat.sub_le_iff_le_add.mpr (by simpa [add_comm, E, V, complexity] using few)
  let M := insert (factorAt w k 0) (insert (factorAt w k H) B)
  refine ⟨M, ?_, Set.mem_insert _ _, Set.mem_insert_of_mem _ (Set.mem_insert _ _), ?_⟩
  · exact (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
      ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ cb)))
  have ordinary (a : ℕ) (ha : factorAt w k a ∉ M) :
      factorAt w (k+1) a ∈ Set.range edge := by
    by_contra missed
    exact ha (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      ⟨factorAt w (k+1) a, ⟨Set.mem_range_self _,missed⟩, rfl⟩))
  intro i j out same
  obtain ⟨a,ha⟩ := ordinary i out
  obtain ⟨b,hb⟩ := ordinary j (same ▸ out)
  have eq : a = b := Subtype.ext (by rw [← left, ← left, ha, hb]; exact same)
  subst b
  exact congrFun (ha.symm.trans hb) (Fin.last k)

#print axioms factor_eq_iff
#print axioms slide_factor
#print axioms complexity_mono
#print axioms spare_scale
#print axioms mark_vertices
end Cobham
