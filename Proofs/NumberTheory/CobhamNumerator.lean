import Proofs.NumberTheory.CobhamProducts

/-!
# The product saved by the translated forms

For each row first multiply across the places. The integer translate
then disappears by the product formula, while a changed row earns the
prescribed discount at the distinguished place. The number of changed
rows compensates for the height cost of every column of the larger box.
-/

noncomputable section
namespace Cobham
open NumberField Height Filter Real Module
open scoped Classical

/-- The box inequality in multiplicative form. There are d coordinates
per outer shift and one replacement per inner shift. Even a single
inner shift then leaves the claimed factor exp(-n). -/
theorem box_saving (d w m : ℕ) (size : 1 < w) (ratio : w ≤ 2 * m)
    {H n : ℝ} (hn : 0 ≤ n) (hh : 0 ≤ H) :
    exp (-(2 * (d : ℝ) * H + 1) * n) ^ m * exp (H * n) ^ (d * w) ≤ exp (-n) := by
  have rm : (w : ℝ) ≤ 2 * m := by exact_mod_cast ratio
  have pm : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have bound : (d : ℝ) * w * H * n ≤ (d : ℝ) * (2*m) * H * n := by gcongr
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_le_exp, Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_right pm hn]

/-- A finite distinguished place contributes one copy of z. Every other
factor is one. The infinite case already accounts for its multiplicity. -/
theorem discount_at_place {K : Type} [Field K] [NumberField K] (S : Finset (FinitePlace K)) (v : AbsoluteValue K ℝ)
    (sel : (∃ w : InfinitePlace K, v = w.val) ∨ (∃ w ∈ S, v = w.val))
    {z : ℝ} (zn : 0 ≤ z) (zs : z ≤ 1) :
    restricted S (fun u => if v = u then z else 1) ≤ z := by
  rcases sel with ⟨w,rfl⟩ | ⟨w,mem,rfl⟩
  · exact restricted_discount S w zn zs
  · have inf (a : InfinitePlace K) : (if w.val = a.val then z else 1) = 1 :=
      ite_eq_right (different_places a w).symm
    have fin (a : FinitePlace K) : (if w.val = a.val then z else 1) =
        if w = a then z else 1 := by
      by_cases e : w = a
      · simp [e]
      · simp [e,show w.val ≠ a.val from fun h => e (Subtype.ext h)]
    unfold restricted
    simp only [inf,one_pow,Finset.prod_const_one,one_mul,fin,Finset.prod_ite_eq,mem,
      ite_true,le_refl]

namespace Boxes
variable {K J : Type} [Field K] [NumberField K] [Fintype J] {r : ℕ} {s : Savings K J r}
    (B : Boxes s)

/-- The place-dependent forms, fixed before n. At every place except v
we keep the unmodified list of coordinate projections. -/
def forms (u : AbsoluteValue K ℝ) : J × ↥B.W → Dual K (J × ↥B.W → K) :=
  if s.v = u then B.row else fun q => LinearMap.proj q

/-- Independence holds at all absolute values, hence on both selected
finite and infinite sets of places. -/
theorem forms_independent (u : AbsoluteValue K ℝ) : LinearIndependent K (B.forms u) := by
  unfold forms
  split
  · exact B.row_independent
  · exact coordinate_duals

/-- Product of the local sizes of a single row before normalization. -/
def rowSize (n : ℕ) (q : J × ↥B.W) :=
  restricted s.S (fun u => u (B.forms u q (B.vector n)))

/-- Each restricted product is nonnegative, even when a form vanishes. -/
theorem rowSize_nonneg (n : ℕ) (q : J × ↥B.W) : 0 ≤ B.rowSize n q :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => pow_nonneg (apply_nonneg _ _) _)
    (Finset.prod_nonneg fun _ _ => apply_nonneg _ _)

/-- Each bound uses the height of the *original* coordinate, independent
of how far it has been shifted in the lattice. -/
theorem rowSize_bound :
    ∀ᶠ n in s.F, ∀ q : J × ↥B.W, B.rowSize n q ≤
      (if q ∈ B.U then expRate s n else 1) * exp (s.H * s.N n) := by
  filter_upwards [B.row_gain] with n gain
  intro q
  let z := if q ∈ B.U then expRate s n else 1
  have zn : 0 ≤ z := by unfold z expRate; split <;> positivity
  have zs : z ≤ 1 := by
    unfold z expRate
    split
    · apply exp_le_one_iff.mpr
      have := s.hn
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
    · exact le_rfl
  let f (u : AbsoluteValue K ℝ) := if s.v = u then z else 1
  let g (u : AbsoluteValue K ℝ) := u (B.vector n q)
  have ref : restricted s.S g ≤ exp (s.H * s.N n) := by
    unfold g vector
    rw [translate_product s.S s.nt s.units]
    have h := exp_le_exp.mpr (s.coords q.1 n).1
    rw [logHeight₁_eq_log_mulHeight₁, exp_log (mulHeight₁_pos _)] at h
    exact (restricted_le_height _ _).trans h
  have h : B.rowSize n q ≤ restricted s.S (fun u => f u * g u) := by
    apply restricted_mono _ (fun _ => apply_nonneg _ _)
    intro u _
    by_cases eq : s.v = u
    · subst u
      simp only [forms, f, ite_true, g, z]
      exact gain q
    · simp [f, g, forms, eq]
  rw [restricted_mul] at h
  have nonneg : 0 ≤ restricted s.S g :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => pow_nonneg (apply_nonneg _ _) _)
      (Finset.prod_nonneg fun _ _ => apply_nonneg _ _)
  exact h.trans (mul_le_mul (discount_at_place s.S s.v s.selected zn zs) ref nonneg zn)

/-- Multiplying all rows gives an exponential saving at every index in
one set of the ultrafilter. It is independent of the size of the support. -/
theorem numerator_bound :
    ∀ᶠ n in s.F, (∏ q, B.rowSize n q) ≤ exp (-(s.N n : ℝ)) := by
  filter_upwards [B.rowSize_bound] with n bound
  refine (Finset.prod_le_prod₀ (fun q _ => B.rowSize_nonneg n q) (fun q _ => bound q)).trans ?_
  have eq : (∏ q : J × ↥B.W, if q ∈ B.U then expRate s n else 1) = expRate s n ^ B.U.card := by
    rw [← Finset.prod_filter (fun q => q ∈ B.U) (fun _ => expRate s n)]
    simp
  rw [Finset.prod_mul_distrib, eq, Finset.prod_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_coe]
  exact box_saving _ _ _ B.size B.ratio (Nat.cast_nonneg _) s.hn

#print axioms discount_at_place
#print axioms forms_independent
#print axioms rowSize_nonneg
#print axioms rowSize_bound
#print axioms numerator_bound

end Boxes

#print axioms box_saving

end Cobham
