import Proofs.NumberTheory.CobhamAgreement

/-!
# Theorem 2.1 of Papers/cobham.tex in the manuscript's notation

Here D is the given finite set of complex algebraic digits, F is exactly
ℚ(t,D), and the word takes values in D. The multiplier t is the reciprocal
of the algebraic base. The length of a prefix and the choice of tuple
may depend on both the requested precision B and the current scale.
-/

noncomputable section
namespace Cobham
open Filter NumberField Asymptotics

variable {I A : Type} [Fintype I] [Fintype A]

/-- Written as a product, a Laurent monomial takes the value
∏ a, (t ^ ℓ a k) ^ d a. Its exponent after collecting powers is
lengthMap ℓ d k. There is no lower bound on any exponent. -/
theorem monomial_substitution {K : Type} [Field K] {t : K} (nt : t ≠ 0)
    (ℓ : A → ℕ → ℤ) (d : A → ℤ) (k : ℕ) :
    (∏ a, (t ^ ℓ a k) ^ d a) = t ^ lengthMap ℓ d k := by
  classical
  change _ = t ^ (∑ a, d a * ℓ a k)
  generalize (Finset.univ : Finset A) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s out ih =>
    rw [Finset.prod_insert out, Finset.sum_insert out, ih, zpow_add₀ nt,
      mul_comm (d a), zpow_mul]

/-- In expanded form this is the full right side of (2.1). A finitely
supported function on A → ℤ represents a Laurent polynomial precisely
by assigning the coefficient of each integer exponent vector. -/
theorem combination_eq {K : Type} [Field K] {t : K} (nt : t ≠ 0)
    (b : I → ℕ → K) (ℓ : A → ℕ → ℤ) (Q : LaurentTuple K I A) (k : ℕ) :
    combination t b ℓ Q k =
      ∑ i, (∑ d ∈ (Q i).support, Q i d * ∏ a, (t ^ ℓ a k) ^ d a) * b i k := by
  simp only [combination, evaluate, monomial_substitution nt]

/-- A finite set of algebraic numbers generates a number field. We
construct its NumberField instance so the theorem below needs no extra
field, degree, integrality, or embedding hypothesis. -/
theorem generatedField (t : ℂ) (D : Set ℂ) (ht : IsAlgebraic ℚ t)
    (fd : D.Finite) (hd : ∀ d ∈ D, IsAlgebraic ℚ d) :
    NumberField (IntermediateField.adjoin ℚ (insert t D)) := by
  let _ : Finite (insert t D : Set ℂ) := fd.insert t
  have integral : ∀ z ∈ insert t D, IsIntegral ℚ z := by
    intro z hz
    rcases hz with rfl | mem
    · exact ht.isIntegral
    · exact (hd z mem).isIntegral
  let _ := IntermediateField.finiteDimensional_adjoin integral
  exact NumberField.of_module_finite ℚ _

/-- **Theorem 2.1 (a finite list of coordinates).** The data b and ℓ
are fixed before B, and both satisfy the original big-O assumptions.
A finite set of Laurent tuples can be chosen separately for each B.
If the complex value x is algebraic, it belongs to F, and for every
contracting finite or infinite place the same element of F is the sum
in that completion. The existential witness hx records membership in F
so that the same x can be used in each completion map. -/
theorem theorem_2_1 (D : Set ℂ) (fd : D.Finite) (hd : ∀ d ∈ D, IsAlgebraic ℚ d)
    (w : ℕ → D) {t : ℂ} (ht : IsAlgebraic ℚ t) (nt : t ≠ 0) (small : ‖t‖ < 1)
    (N : ℕ → ℕ) (inc : StrictMono N) (pos : ∀ k, 0 < N k) :
    let F := IntermediateField.adjoin ℚ (insert t D)
    letI : NumberField F := generatedField t D ht fd hd
    let τ : F := ⟨t, IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)⟩
    let u : ℕ → F := fun j =>
      ⟨(w j).val, IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (w j).property)⟩
    ∀ (b : I → ℕ → F) (ℓ : A → ℕ → ℤ),
      (∀ i, (fun k => absLogHeight₁ (b i k)) =O[atTop] (fun k => (N k : ℝ))) →
      (∃ S : Finset (FinitePlace F), ∀ i k, ∀ v ∉ S, v (b i k) ≤ 1) →
      (∀ a, (fun k => (ℓ a k : ℝ)) =O[atTop] (fun k => (N k : ℝ))) →
      (∀ B : ℕ, 1 ≤ B → ∃ T : Finset (LaurentTuple F I A),
        ∀ᶠ k in atTop, ∃ Q ∈ T, ∃ m ≥ B * N k,
          (∑ j ∈ Finset.range m, u j * τ ^ j) =
            ∑ i, (∑ d ∈ (Q i).support, Q i d * ∏ a, (τ ^ ℓ a k) ^ d a) * b i k) →
      let x := ∑' j : ℕ, (w j).val * t ^ j
      IsAlgebraic ℚ x → ∃ hx : x ∈ F, ∀ v : AbsoluteValue F ℝ, IsPlace v → v τ < 1 →
        HasSum (fun j => algebraMap F v.Completion (u j * τ ^ j))
          (algebraMap F v.Completion (⟨x,hx⟩ : F)) := by
  classical
  intro F τ u b ℓ heights integral linear representations x alg
  let _ : NumberField F := generatedField t D ht fd hd
  have nz : τ ≠ 0 := fun eq => nt (congrArg Subtype.val eq)
  have prefixes : LaurentPrefixes τ u N b ℓ := by
    intro B hb
    obtain ⟨T, ready⟩ := representations B hb
    refine ⟨T, ?_⟩
    filter_upwards [ready] with k hk
    obtain ⟨Q, mem, m, size, eq⟩ := hk
    exact ⟨Q, mem, m, size, (combination_eq nz b ℓ Q k).symm ▸ eq⟩
  have data : FiniteList τ u N b ℓ := ⟨inc, pos, heights, integral, linear, prefixes⟩
  let _ : Fintype D := fd.fintype
  have range : (Set.range u).Finite := by
    let lift (d : D) : F := ⟨d.val, IntermediateField.subset_adjoin ℚ _
      (Set.mem_insert_of_mem _ d.property)⟩
    apply (Set.finite_range lift).subset
    rintro _ ⟨j, rfl⟩
    exact ⟨w j, rfl⟩
  have big : 1 < ‖t⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr nt)).mpr small
  have series : HasSum (fun j => (w j).val * t ^ j) x := by
    have sm := series_summable w (fun d => d.val) big
    rw [inv_inv] at sm
    exact sm.hasSum
  obtain ⟨y, eq, agree⟩ := finite_list_criterion F.val.toRingHom nz small u range series data alg
  have hy : (y : ℂ) = x := eq
  have hx : x ∈ F := hy ▸ y.property
  have same : (⟨x,hx⟩ : F) = y := Subtype.ext hy.symm
  refine ⟨hx, ?_⟩
  rw [same]
  exact agree

#print axioms monomial_substitution
#print axioms combination_eq
#print axioms generatedField
#print axioms theorem_2_1

end Cobham
