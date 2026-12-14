import Proofs.NumberTheory.CobhamScalarExtension
import Proofs.NumberTheory.CobhamLaurentPlaces

/-!
# Field descent and genuine convergence in all contracting completions

An algebraic complex value can first be adjoined to the coefficient
field. The Laurent estimates force all embeddings over that field to
coincide on the value. After descending to the coefficient field itself,
apply the same estimates there, including at nonarchimedean places.
-/

noncomputable section
namespace Cobham
open Filter NumberField
open scoped Topology
variable {K I A D : Type} [Field K] [Fintype I] [Fintype A] [Fintype D]

/-- The norm in the completion is exactly the absolute value used to
state the tail estimates. This works with no prior topology on K. -/
theorem norm_in_completion (v : AbsoluteValue K ℝ) (z : K) :
    ‖algebraMap K v.Completion z‖ = v z := by
  rw [AbsoluteValue.Completion.algebraMap_def, AbsoluteValue.Completion.norm_coe]
  rfl

/-- Bounded normalized tails imply convergence to the specified value,
including convergence of the unordered series used by HasSum. Finiteness
of the alphabet gives an absolutely summable geometric majorant, while
the exact finite remainder identity identifies the limit. -/
theorem hasSum_of_bounded_tails (v : AbsoluteValue K ℝ) {t x : K} (nt : t ≠ 0)
    (small : v t < 1) (w : ℕ → D) (f : D → K)
    (bound : ∃ M : ℝ, ∀ m, v (tails t⁻¹ f w x m) ≤ M) :
    HasSum (fun j => algebraMap K v.Completion (f (w j) * t ^ j))
      (algebraMap K v.Completion x) := by
  obtain ⟨C,hC⟩ := Finite.bddAbove_range (fun a => v (f a))
  have maj := (summable_geometric_of_lt_one (v.nonneg _) small).mul_left C
  have absSum : Summable (fun j => ‖algebraMap K v.Completion (f (w j) * t ^ j)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ maj
    intro j
    rw [norm_in_completion, map_mul, map_pow]
    exact mul_le_mul_of_nonneg_right (hC (Set.mem_range_self (w j))) (pow_nonneg (v.nonneg _) _)
  rw [hasSum_iff_tendsto_nat_of_summable_norm absSum, tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨M,hM⟩ := bound
  have decay : Tendsto (fun m : ℕ => v t ^ m * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (v.nonneg _) small).mul_const M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds decay
    (fun _ => norm_nonneg _) ?_
  intro m
  dsimp only
  rw [norm_sub_rev, ← map_sum, ← map_sub, norm_in_completion]
  change v (x - prefixValue t (f ∘ w) m) ≤ _
  rw [prefix_error nt, map_mul, map_pow]
  exact mul_le_mul_of_nonneg_left (hM m) (pow_nonneg (v.nonneg _) _)

variable [NumberField K] {t : K} {x : ℂ} {N : ℕ → ℕ} {b : I → ℕ → K} {ℓ : A → ℕ → ℤ}

/-- Descend an algebraic value from E = K(x) to K. Every K-embedding
of E fixes each digit and t. Its infinite place has bounded normalized
tails by the theorem for Laurent combinations in E. Consequently the
generator x has a unique conjugate, and separability gives degree one. -/
theorem laurent_descent (data : ListBounds N b ℓ) (ι : K →+* ℂ)
    (nt : t ≠ 0) (small : ‖ι t‖ < 1) (w : ℕ → D) (f : D → K)
    (sum : HasSum (fun j => ι (f (w j)) * ι t ^ j) x)
    (prefixes : LaurentPrefixes t (f ∘ w) N b ℓ) (alg : IsAlgebraic ℚ x) :
    ∃ y : K, ι y = x := by
  classical
  let _ : Algebra K ℂ := ι.toAlgebra
  let E := IntermediateField.adjoin K {x}
  let _ : FiniteDimensional K E :=
    IntermediateField.adjoin.finiteDimensional (alg.tower_top K).isIntegral
  let _ : NumberField E := NumberField.of_module_finite K E
  let φ := E.val
  let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
  let a := algebraMap K E t
  let g (d : D) := algebraMap K E (f d)
  have ne : a ≠ 0 := (map_ne_zero_iff _ (algebraMap K E).injective).mpr nt
  have high : ‖φ a‖ < 1 := by
    rw [show φ a = ι t from φ.commutes t]
    exact small
  have lifted : HasSum (fun j => φ (g (w j)) * φ a ^ j) (φ y) := by
    simp only [g, a, φ.commutes]
    exact sum
  have bounded (v : InfinitePlace E) (big : 1 < v a⁻¹) :
      ∃ M : ℝ, ∀ m, v (tails a⁻¹ g w y m) ≤ M := by
    have vt : v a < 1 := by
      rw [map_inv₀] at big
      exact (one_lt_inv₀ (v.val.pos_iff.mpr ne)).mp big
    exact laurent_tails (data.extend_field (E := E)) φ.toRingHom ne high w g lifted
      (prefixes.map (algebraMap K E)) v.val (.inl ⟨v,rfl⟩) vt
  have large : 1 < ‖φ a⁻¹‖ := by
    rw [map_inv₀, norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr ((map_ne_zero_iff φ φ.injective).mpr ne))).mpr high
  have unique (ψ : E →ₐ[K] ℂ) : ψ = φ := by
    apply IntermediateField.adjoin_algHom_ext K
    intro z hz
    obtain rfl : z = x := Set.mem_singleton_iff.mp hz
    have base : ψ a⁻¹ = φ a⁻¹ := by
      rw [map_inv₀, map_inv₀]
      exact congrArg Inv.inv ((ψ.commutes t).trans (φ.commutes t).symm)
    exact equal_of_bounded ψ.toRingHom φ.toRingHom a⁻¹ y g w base
      (fun d => (ψ.commutes (f d)).trans (φ.commutes (f d)).symm) large bounded
  have dim : Module.finrank K E = 1 := by
    rw [← AlgHom.card K E ℂ]
    exact Fintype.card_eq_one_iff.mpr ⟨φ, unique⟩
  have trivial : E = ⊥ := IntermediateField.finrank_eq_one_iff.mp dim
  have mem : x ∈ E := IntermediateField.mem_adjoin_simple_self K x
  rw [trivial, IntermediateField.mem_bot] at mem
  exact mem

/-- Theorem 2.1 for an arbitrary number field with a chosen complex
embedding. It is enough that K contain the multiplier and the digits.
The indices I and A are arbitrary finite types, possibly empty. -/
theorem finite_list_criterion (ι : K →+* ℂ) (nt : t ≠ 0) (small : ‖ι t‖ < 1)
    (u : ℕ → K) (digits : (Set.range u).Finite)
    (sum : HasSum (fun j => ι (u j) * ι t ^ j) x)
    (h : FiniteList t u N b ℓ) (alg : IsAlgebraic ℚ x) :
    ∃ y : K, ι y = x ∧ ∀ v : AbsoluteValue K ℝ, IsPlace v → v t < 1 →
      HasSum (fun j => algebraMap K v.Completion (u j * t ^ j))
        (algebraMap K v.Completion y) := by
  -- Take the actual digit range, so no injectivity or occurrence
  -- assumption about an auxiliary alphabet is needed.
  classical
  let D := Set.range u
  let _ : Fintype D := digits.fintype
  let w (j : ℕ) : D := ⟨u j, Set.mem_range_self j⟩
  let f : D → K := Subtype.val
  obtain ⟨y, hy⟩ := laurent_descent h.bounds ι nt small w f sum h.prefixes alg
  refine ⟨y, hy, fun v hv vt => ?_⟩
  have lifted : HasSum (fun j => ι (f (w j)) * ι t ^ j) (ι y) := by rw [hy]; exact sum
  exact hasSum_of_bounded_tails v nt vt w f
    (laurent_tails h.bounds ι nt small w f lifted h.prefixes v hv vt)

#print axioms norm_in_completion
#print axioms hasSum_of_bounded_tails
#print axioms laurent_descent
#print axioms finite_list_criterion

end Cobham
