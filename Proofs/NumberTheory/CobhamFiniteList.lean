import Proofs.NumberTheory.CobhamStatements

/-!
# The finite-coordinate hypotheses of Theorem 2.1

The scale index k and the scale N k are separate. The variables are
indexed by A and the coordinates by I. A Laurent polynomial is a
finitely supported coefficient function on A → ℤ, the full exponent
lattice. Neither the variables nor the coordinates depend on B.
-/

noncomputable section
namespace Cobham
open Filter NumberField Height Asymptotics

variable {K I A : Type} [Field K] [Fintype I] [Fintype A]

/-- The first m terms as an element of the field, starting at index
zero. The length-zero prefix contributes zero. -/
def prefixValue (t : K) (u : ℕ → K) (m : ℕ) : K :=
  ∑ j ∈ Finset.range m, u j * t ^ j

/-- Substitution of the powers t^(ℓ a k) in the monomial with index d
gives the exponent ∑ a, d a * ℓ a k. Both factors may be negative. -/
def lengthMap (ℓ : A → ℕ → ℤ) : (A → ℤ) →ₗ[ℤ] (ℕ → ℤ) where
  toFun d k := ∑ a, d a * ℓ a k
  map_add' d e := by ext k; simp [add_mul, Finset.sum_add_distrib]
  map_smul' z d := by ext k; simp [Finset.mul_sum, mul_assoc]

/-- A tuple has one arbitrary Laurent polynomial for each coordinate.
The coefficient of a missing monomial is zero by the Finsupp convention. -/
abbrev LaurentTuple (K I A : Type) [Field K] := I → ((A → ℤ) →₀ K)

/-- The right hand side of (2.1) at scale N k. The finite support
sum is evaluated at t with the integer exponent map above. -/
def combination (t : K) (b : I → ℕ → K) (ℓ : A → ℕ → ℤ)
    (Q : LaurentTuple K I A) (k : ℕ) : K :=
  ∑ i, evaluate t (lengthMap ℓ) (Q i) k * b i k

/-- For each requested positive integer precision B, a finite family
is fixed first. Beyond a cutoff depending on B the tuple and the length
of the prefix can both change with k. In particular a single template
need not work at all scales. -/
def LaurentPrefixes (t : K) (u : ℕ → K) (N : ℕ → ℕ) (b : I → ℕ → K)
    (ℓ : A → ℕ → ℤ) : Prop :=
  ∀ B : ℕ, 1 ≤ B → ∃ T : Finset (LaurentTuple K I A),
    ∀ᶠ k in atTop, ∃ Q ∈ T, ∃ m ≥ B * N k,
      prefixValue t u m = combination t b ℓ Q k

/-- Exact asymptotic assumptions of Theorem 2.1. The height here is
the absolute logarithmic height, as in the manuscript. The fixed set S
of prime denominators is common to every scale and every coordinate. -/
structure FiniteList [NumberField K] (t : K) (u : ℕ → K)
    (N : ℕ → ℕ) (b : I → ℕ → K) (ℓ : A → ℕ → ℤ) : Prop where
  increasing : StrictMono N
  positive : ∀ k, 0 < N k
  height : ∀ i, (fun k => absLogHeight₁ (b i k)) =O[atTop] (fun k => (N k : ℝ))
  integral : ∃ S : Finset (FinitePlace K), ∀ i k, ∀ v ∉ S, v (b i k) ≤ 1
  lengths : ∀ a, (fun k => (ℓ a k : ℝ)) =O[atTop] (fun k => (N k : ℝ))
  prefixes : LaurentPrefixes t u N b ℓ

/-- After enlarging the constant to pay for the finitely many initial
indices, a big-O bound holds at every index. Positivity of the scales
is what permits this adjustment. -/
theorem all_scales {N : ℕ → ℕ} (pos : ∀ k, 0 < N k) {f : ℕ → ℝ}
    (h : f =O[atTop] (fun k => (N k : ℝ))) :
    ∃ M : ℕ, ∀ k, |f k| ≤ M * (N k : ℝ) := by
  obtain ⟨C, bound⟩ := h.bound
  obtain ⟨k₀, hk⟩ := eventually_atTop.1 bound
  obtain ⟨D, early⟩ := ((Set.finite_Iio k₀).image (fun k => |f k|)).exists_le
  obtain ⟨M, hm⟩ := exists_nat_gt (max C D)
  refine ⟨M, fun k => ?_⟩
  by_cases late : k₀ ≤ k
  · have hb := hk k late
    simp only [Real.norm_eq_abs, Nat.abs_cast] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hm.le) (Nat.cast_nonneg _))
  · have hp : (1 : ℝ) ≤ N k := by exact_mod_cast pos k
    have le : |f k| ≤ D := early _ ⟨k, lt_of_not_ge late, rfl⟩
    exact le.trans (((le_max_right _ _).trans hm.le).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hp))

/-- Internal relative-height bounds. The proof works with the relative
logarithmic height so that each place is counted with its integral
multiplicity. All constants are fixed before B. -/
structure ListBounds [NumberField K] (N : ℕ → ℕ) (b : I → ℕ → K)
    (ℓ : A → ℕ → ℤ) : Prop where
  large : ∀ k, k+1 ≤ N k
  height : ∃ H : ℝ, 0 ≤ H ∧ ∀ i k, logHeight₁ (b i k) ≤ H * N k
  integral : ∃ S : Finset (FinitePlace K), ∀ i k, ∀ v ∉ S, v (b i k) ≤ 1
  lengths : ∀ a, ∃ M : ℕ, ∀ k, (ℓ a k).natAbs ≤ M * N k

/-- Convert the exact asymptotic statement, including the absolute
height normalization, into uniform linear estimates. No restriction on
the rate of growth of the subsequence is required. -/
theorem FiniteList.bounds [NumberField K] {t : K} {u : ℕ → K}
    {N : ℕ → ℕ} {b : I → ℕ → K} {ℓ : A → ℕ → ℤ} (h : FiniteList t u N b ℓ) :
    ListBounds N b ℓ := by
  refine ⟨fun k => ?_, ?_, h.integral, fun a => ?_⟩
  · have first : 1 ≤ N 0 := h.positive 0
    exact (Nat.add_le_add_left first k).trans (by simpa using h.increasing.add_le_nat k 0)
  · choose M hm using fun i => all_scales h.positive (h.height i)
    obtain ⟨d, hd⟩ := Finite.bddAbove_range M
    have deg : (0 : ℝ) < Module.finrank ℚ K := by
      exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
    refine ⟨(d : ℝ) * Module.finrank ℚ K, by positivity, fun i k => ?_⟩
    have hi := (le_abs_self _).trans (hm i k)
    rw [absLogHeight₁_eq, div_le_iff₀ deg] at hi
    rw [mul_right_comm (d : ℝ)]
    have le : (M i : ℝ) ≤ d := by exact_mod_cast hd (Set.mem_range_self i)
    exact hi.trans (by gcongr)
  · obtain ⟨M,hM⟩ := all_scales h.positive (h.lengths a)
    refine ⟨M, fun k => ?_⟩
    have le : ((ℓ a k).natAbs : ℝ) ≤ M * (N k : ℝ) := by simpa using hM k
    exact_mod_cast le

#print axioms all_scales
#print axioms FiniteList.bounds

end Cobham
