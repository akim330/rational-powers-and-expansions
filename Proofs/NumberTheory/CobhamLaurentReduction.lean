import Proofs.NumberTheory.CobhamFiniteList

/-!
# Clearing arbitrary Laurent tuples

First adjoin the scale as an extra exponent. In the lattice reconstructed
by prepare_coordinates every old exponent is a new exponent plus a fixed
integer along the ultrafilter. Thus an old Laurent polynomial evaluates
to an element of the new coefficient algebra. The denominator fixed by
the choice of coordinates then clears *all* Laurent tuples, even ones
chosen later and involving negative powers.
-/

noncomputable section
namespace Cobham
open Filter

variable {K A I J : Type} [Field K] [Fintype A] [Fintype I] [Fintype J]

/-- The extra generator is indexed by none. It records the actual scale
so that the quotient exponent lattice has positive rank. -/
def withScale (N : ℕ → ℕ) (ℓ : A → ℕ → ℤ) (i : Option A) (k : ℕ) : ℤ :=
  i.elim (N k : ℤ) (fun a => ℓ a k)

/-- Every fixed integer combination has absolute size O(N). A bound
on the absolute values suffices, including when signs change with k. -/
theorem signed_linear {N : ℕ → ℕ} {ℓ : A → ℕ → ℤ}
    (h : ∀ a, ∃ M : ℕ, ∀ k, (ℓ a k).natAbs ≤ M * N k)
    (d : Option A → ℤ) :
    ∃ M : ℕ, ∀ k, (lengthMap (withScale N ℓ) d k).natAbs ≤ M * N k := by
  choose C hc using h
  have term (i : Option A) (k : ℕ) : (withScale N ℓ i k).natAbs ≤ i.elim 1 C * N k := by
    cases i with
    | none => simp [withScale]
    | some a => exact hc a k
  refine ⟨∑ i, (d i).natAbs * i.elim 1 C, fun k => ?_⟩
  rw [Finset.sum_mul]
  change (∑ i, d i * withScale N ℓ i k).natAbs ≤ _
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Int.natAbs_mul, mul_assoc]
  exact Nat.mul_le_mul_left _ (term i k)

/-- Inclusion of the original exponent lattice, with zero coefficient
on the scale generator. -/
theorem include_length (N : ℕ → ℕ) (ℓ : A → ℕ → ℤ) (d : A → ℤ) :
    lengthMap (withScale N ℓ) (fun i => i.elim 0 d) = lengthMap ℓ d := by
  ext k
  change (∑ i : Option A, i.elim (0 : ℤ) d * withScale N ℓ i k) = ∑ a, d a * ℓ a k
  simp [Fintype.sum_option, withScale]

/-- The coefficient vector supported at none recovers the scale. -/
theorem scale_length (N : ℕ → ℕ) (ℓ : A → ℕ → ℤ) :
    lengthMap (withScale N ℓ) (fun i => i.elim 1 (fun _ => 0)) = fun k => (N k : ℤ) := by
  ext k
  change (∑ i : Option A, i.elim (1 : ℤ) (fun _ => 0) * withScale N ℓ i k) = _
  simp [Fintype.sum_option, withScale]

section Algebra
variable (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω]

/-- A single common D clears x and each bᵢ. For any coefficients
zᵢ in R, subtract the sum of their cleared coordinate vectors from
the vector for x. The new coefficients remain in R. -/
theorem clear_linear (R : Subalgebra K Ω) (D : Ω) (b : Option I → Ω) (h : J → Ω)
    (values : ∀ i, ∃ c : J → Ω, (∀ j, c j ∈ R) ∧ D * b i = ∑ j, c j * h j)
    (z : I → Ω) (hz : ∀ i, z i ∈ R) :
    ∃ c : J → Ω, (∀ j, c j ∈ R) ∧
      D * (b none - ∑ i, z i * b (some i)) = ∑ j, c j * h j := by
  choose a ha eq using values
  refine ⟨fun j => a none j - ∑ i, z i * a (some i) j,
    fun j => R.sub_mem (ha _ _) (R.sum_mem fun i _ => R.mul_mem (hz i) (ha _ _)), ?_⟩
  rw [mul_sub, eq, Finset.mul_sum]
  simp only [mul_left_comm D (z _), eq, Finset.mul_sum, sub_mul, Finset.sum_mul,
    Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp only [mul_assoc]

end Algebra

variable {r : ℕ} (F : Ultrafilter ℕ) (t : K) (L : (Fin r → ℤ) →ₗ[ℤ] (ℕ → ℤ))

/-- Every old monomial differs from a new one by a scalar t^k.
Thus finite sums of them belong to the new algebra of germs. -/
theorem laurent_mem (nt : t ≠ 0) (ℓ : A → ℕ → ℤ)
    (rep : ∀ d, ∃ a, ∃ z : ℤ, ∀ᶠ k in F, lengthMap ℓ d k - L a k = z)
    (P : (A → ℤ) →₀ K) :
    Germ.ofFun (evaluate t (lengthMap ℓ) P) ∈
      Algebra.adjoin K (Set.range fun a => powers F t (L a)) := by
  let R := Algebra.adjoin K (Set.range fun a => powers F t (L a))
  let h : (ℕ → K) →+* Germ (F : Filter ℕ) K := Germ.coeRingHom _
  have monomial (d : A → ℤ) : powers F t (lengthMap ℓ d) ∈ R := by
    obtain ⟨a,z,hz⟩ := rep d
    have eq : powers F t (lengthMap ℓ d) =
        algebraMap K (Germ (F : Filter ℕ) K) (t ^ z) * powers F t (L a) := by
      apply Germ.coe_eq.mpr
      filter_upwards [hz] with k hk
      change t ^ lengthMap ℓ d k = t ^ z * t ^ L a k
      rw [← zpow_add₀ nt, ← hk, sub_add_cancel]
    rw [eq]
    exact R.mul_mem (R.algebraMap_mem _) (Algebra.subset_adjoin (Set.mem_range_self a))
  have expand : evaluate t (lengthMap ℓ) P =
      ∑ d ∈ P.support, fun k => P d * t ^ lengthMap ℓ d k := by
    ext k
    simp only [evaluate, Finset.sum_apply]
  change h (evaluate t (lengthMap ℓ) P) ∈ R
  rw [expand, map_sum]
  exact R.sum_mem fun d _ => R.mul_mem (R.algebraMap_mem (P d)) (monomial d)

/-- Express an arbitrary cleared error at the actual indices as a
fixed Laurent form in the selected coordinates. There is one polynomial
per selected coordinate and the tuple is fixed along the ultrafilter. -/
theorem clear_laurent (nt : t ≠ 0) (ℓ : A → ℕ → ℤ)
    (rep : ∀ d, ∃ a, ∃ z : ℤ, ∀ᶠ k in F, lengthMap ℓ d k - L a k = z)
    (D : ℕ → K) (b : Option I → ℕ → K) (pick : J → Option I)
    (values : ∀ i, ∃ c : J → Germ (F : Filter ℕ) K,
      (∀ j, c j ∈ Algebra.adjoin K (Set.range fun a => powers F t (L a))) ∧
      Germ.ofFun D * Germ.ofFun (b i) = ∑ j, c j * Germ.ofFun (b (pick j)))
    (Q : LaurentTuple K I A) :
    ∃ c : J → ((Fin r → ℤ) →₀ K), ∀ᶠ k in F,
      D k * (b none k - combination t (fun i => b (some i)) ℓ Q k) =
        ∑ j, evaluate t L (c j) k * b (pick j) k := by
  let R := Algebra.adjoin K (Set.range fun a => powers F t (L a))
  let h : (ℕ → K) →+* Germ (F : Filter ℕ) K := Germ.coeRingHom _
  let z (i : I) := evaluate t (lengthMap ℓ) (Q i)
  obtain ⟨a, ha, eq⟩ := clear_linear K R (h D) (fun i => h (b i)) (fun j => h (b (pick j)))
    values (fun i => h (z i)) (fun i => laurent_mem F t L nt ℓ rep (Q i))
  choose c hc using fun j => polynomial_representation F t L nt (a j) (ha j)
  have germ : h (D * (b none - ∑ i, z i * b (some i))) =
      h (∑ j, evaluate t L (c j) * b (pick j)) := by
    simp only [map_mul, map_sub, map_sum, eq]
    exact Finset.sum_congr rfl fun j _ => congrArg (fun y => y * h (b (pick j))) (hc j).symm
  refine ⟨c, ?_⟩
  filter_upwards [Germ.coe_eq.mp germ] with k hk
  simpa only [Finset.sum_apply, Pi.mul_apply, Pi.sub_apply, combination, z] using hk

#print axioms signed_linear
#print axioms include_length
#print axioms scale_length
#print axioms clear_linear
#print axioms laurent_mem
#print axioms clear_laurent

end Cobham
