import Proofs.NumberTheory.CobhamRows

/-!
# Product identities for the number-field Subspace Theorem

The factors are nonnegative. All equalities are algebraic and remain
valid even if some form vanishes. In particular we never take the log
of a linear form before establishing nonvanishing.
-/

noncomputable section
namespace Cobham
open NumberField Height Real
open scoped Classical

variable {K I : Type} [Field K] [NumberField K] [Fintype I] (S : Finset (FinitePlace K))

/-- Monotonicity on nonnegative real inputs, with the complex-place
multiplicities kept on both sides. -/
theorem restricted_mono {f g : AbsoluteValue K ℝ → ℝ}
    (pos : ∀ u, 0 ≤ f u) (le : ∀ u, IsPlace u → f u ≤ g u) :
    restricted S f ≤ restricted S g := by
  have inf (v : InfinitePlace K) := le v.val (.inl ⟨v,rfl⟩)
  have fin (v : FinitePlace K) := le v.val (.inr ⟨v,rfl⟩)
  exact mul_le_mul
    (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (pos _) _)
      fun v _ => pow_le_pow_left₀ (pos _) (inf v) _)
    (Finset.prod_le_prod₀ (fun _ _ => pos _) fun v _ => fin v)
    (Finset.prod_nonneg fun _ _ => pos _)
    (Finset.prod_nonneg fun v _ => pow_nonneg ((pos _).trans (inf v)) _)

/-- Exchange the products over places and over forms. -/
theorem restricted_prod (f : I → AbsoluteValue K ℝ → ℝ) :
    restricted S (fun u => ∏ i, f i u) = ∏ i, restricted S (f i) := by
  unfold restricted
  rw [Finset.prod_mul_distrib]
  simp_rw [← Finset.prod_pow]
  congr 1 <;> exact Finset.prod_comm

/-- Multiply a family of reference values by local correction factors. -/
theorem restricted_mul (f g : AbsoluteValue K ℝ → ℝ) :
    restricted S (fun u => f u * g u) = restricted S f * restricted S g := by
  simp only [restricted, mul_pow, Finset.prod_mul_distrib]
  exact mul_mul_mul_comm _ _ _ _

/-- Each row contributes exactly one copy of the common local divisor. -/
theorem restricted_div (f g : AbsoluteValue K ℝ → ℝ) :
    restricted S (fun u => f u / g u) = restricted S f / restricted S g := by
  simp only [restricted, div_pow, Finset.prod_div_distrib]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- A constant factor contributes once for each prime and once for
each embedding, counting conjugate pairs with multiplicity. -/
theorem restricted_exp (R : ℝ) :
    restricted S (fun _ => exp R) =
      exp (↑((∑ w : InfinitePlace K, w.mult) + S.card) * R) := by
  rw [restricted, Finset.prod_pow_eq_pow_sum, Finset.prod_const, ← pow_add, exp_nat_mul]

/-- The ordinary value of two at an infinite place distinguishes it
from every finite place, where the ultrametric inequality gives at most one. -/
theorem different_places (v : InfinitePlace K) (w : FinitePlace K) : v.val ≠ w.val := by
  intro eq
  have bound : w.val (1+1) ≤ max (w.val 1) (w.val 1) := w.add_le 1 1
  rw [← eq, map_one, max_self] at bound
  have two : v.val (1+1) = 2 := by
    rw [one_add_one_eq_two]
    change v 2 = 2
    simpa using v.map_natCast 2
  linarith

/-- A discount at a single infinite place is counted at least once.
For complex places its square is even smaller. -/
theorem restricted_discount (v : InfinitePlace K) {z : ℝ}
    (pos : 0 ≤ z) (small : z ≤ 1) :
    restricted S (fun u => if v.val = u then z else 1) ≤ z := by
  have inf (w : InfinitePlace K) :
      (if v.val = w.val then z else 1) ^ w.mult = if v = w then z ^ w.mult else 1 := by
    by_cases eq : v = w
    · simp [eq]
    · have h : v.val ≠ w.val := fun e => eq (Subtype.ext e)
      simp [eq, h]
  have fin (w : FinitePlace K) : (if v.val = w.val then z else (1 : ℝ)) = 1 :=
    ite_eq_right (different_places v w)
  unfold restricted
  simp_rw [inf, fin]
  rw [Fintype.prod_ite_eq v (fun w => z ^ w.mult), Finset.prod_const_one, mul_one]
  simpa using pow_le_pow_of_le_one pos small (show 1 ≤ v.mult from InfinitePlace.mult_pos)

/-- The local sup norm in the Subspace Theorem, in the exact iSup
convention of Mathlib's projective multiplicative height. -/
def supSize (x : I → K) (u : AbsoluteValue K ℝ) : ℝ := ⨆ i, u (x i)

/-- Integral coordinates outside S make the restricted denominator
at least the full height. For this application every coordinate is
eventually nonzero, so each finite-place product has finite support. -/
theorem height_le_restricted [Nonempty I] (x : I → K)
    (nz : ∀ i, x i ≠ 0) (integral : ∀ i, ∀ v ∉ S, v (x i) ≤ 1) :
    mulHeight x ≤ restricted S (supSize x) := by
  have ne : x ≠ 0 := fun h => nz (Classical.arbitrary I) (congrFun h _)
  have pos (u : AbsoluteValue K ℝ) : 0 ≤ supSize x u :=
    Finite.le_ciSup_of_le (Classical.arbitrary I) (apply_nonneg _ _)
  let g (v : FinitePlace K) := supSize x v.val
  have supp : Function.HasFiniteMulSupport g :=
    Function.HasFiniteMulSupport.iSup (f := fun i (v : FinitePlace K) => v (x i))
      (fun i => FinitePlace.hasFiniteMulSupport (nz i))
  let T := S ∪ supp.toFinset
  have subset : Function.mulSupport g ⊆ ↑T :=
    fun _ h => Finset.mem_union.mpr (.inr (supp.mem_toFinset.mpr h))
  rw [NumberField.mulHeight_eq ne, restricted]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun v _ => pow_nonneg (pos v.val) _)
  change (∏ᶠ v, g v) ≤ ∏ v ∈ S, g v
  rw [finprod_eq_prod_of_mulSupport_subset _ subset]
  exact Finset.prod_le_prod_of_subset_of_le_one₀ Finset.subset_union_left
    (fun v _ => pos v.val) (fun v _ out => ciSup_le fun i => integral i v out)

/-- The relative approximation product for forms with coefficients
in K and all infinite places. This is the identity-extension case of
the external theorem. We state the formula locally to work with the
pinned Mathlib alone. -/
def approximation (L : AbsoluteValue K ℝ → I → Module.Dual K (I → K)) (x : I → K) : ℝ :=
  restricted S (fun u => ∏ i, u (L u i x) / supSize x u)

/-- Separate the product of the unnormalized rows from the common
sup-norm divisor, which occurs once per coordinate. -/
theorem approximation_eq (L : AbsoluteValue K ℝ → I → Module.Dual K (I → K)) (x : I → K) :
    approximation S L x =
      (∏ i, restricted S (fun u => u (L u i x))) / restricted S (supSize x) ^ Fintype.card I := by
  rw [approximation, restricted_prod S (fun i u => u (L u i x) / supSize x u)]
  simp_rw [restricted_div S (fun u => u (L u _ x)) (supSize x)]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]

#print axioms approximation_eq
#print axioms restricted_mono
#print axioms restricted_prod
#print axioms restricted_mul
#print axioms restricted_div
#print axioms restricted_exp
#print axioms different_places
#print axioms restricted_discount
#print axioms height_le_restricted

end Cobham
