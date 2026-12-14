import Proofs.NumberTheory.CobhamCoordinates
import Proofs.NumberTheory.CobhamSeparation

/-!
# From germs to Laurent polynomials at actual indices

The coefficient algebra is the span of its monomials, including negative
powers. Thus membership in the algebra supplies a fixed, finitely supported
coefficient vector. The height estimate is uniform in n for each such
vector. It will be applied to the common denominator before choosing B.
-/

noncomputable section
namespace Cobham
open Filter NumberField Height

variable {K A I J : Type} [Field K] [AddCommGroup A]
    (F : Ultrafilter ℕ) (t : K) (L : A →ₗ[ℤ] (ℕ → ℤ))

/-- A fixed Laurent polynomial evaluated on the varying powers specified
by L. Indexing by a finitely supported function groups like terms. -/
def evaluate (p : A →₀ K) (n : ℕ) : K :=
  ∑ a ∈ p.support, p a * t ^ L a n

/-- The coefficient algebra is the span of the indicated monomials
because multiplication of monomials corresponds to addition in A. -/
theorem polynomial_representation (nt : t ≠ 0) (g : Germ (F : Filter ℕ) K)
    (hg : g ∈ Algebra.adjoin K (Set.range fun a => powers F t (L a))) :
    ∃ p : A →₀ K, Germ.ofFun (l := (F : Filter ℕ)) (evaluate t L p) = g := by
  let m (a : A) := powers F t (L a)
  let M : Submonoid (Germ (F : Filter ℕ) K) :=
    { carrier := Set.range m
      one_mem' := by
        refine ⟨0, ?_⟩
        apply Germ.coe_eq.mpr
        exact Eventually.of_forall fun n => by simp
      mul_mem' := by
        rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
        refine ⟨a+b, ?_⟩
        apply Germ.coe_eq.mpr
        exact Eventually.of_forall fun n => by simp [zpow_add₀ nt] }
  change g ∈ (Algebra.adjoin K (M : Set _)).toSubmodule at hg
  rw [Algebra.adjoin_eq_span, M.closure_eq] at hg
  change g ∈ Submodule.span K (Set.range m) at hg
  obtain ⟨p, hp⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  refine ⟨p, ?_⟩
  let h : (ℕ → K) →+* Germ (F : Filter ℕ) K := Germ.coeRingHom _
  have eq : evaluate t L p = ∑ a ∈ p.support, fun n => p a * t ^ L a n := by
    ext n
    simp only [evaluate, Finset.sum_apply]
  change h (evaluate t L p) = g
  rw [eq, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hp
  change _ = p a • m a
  rfl

/-- Fixed Laurent evaluations cost at most a constant times the scale.
The coefficient bound may depend on the polynomial. The estimate also
covers the zero polynomial and zero entries of any other evaluation. -/
theorem evaluation_height [NumberField K] (N : ℕ → ℕ) (pos : ∀ n, 1 ≤ N n)
    (bound : ∀ a, ∃ C : ℕ, ∀ n, (L a n).natAbs ≤ C * N n) (p : A →₀ K) :
    ∃ H : ℝ, ∀ n, logHeight₁ (evaluate t L p n) ≤ H * N n := by
  choose C hc using bound
  let cost (a : A) := logHeight₁ (p a) + (C a : ℝ) * logHeight₁ t
  let fixed := (totalWeight K : ℝ) * Real.log p.support.card
  refine ⟨|fixed| + ∑ a ∈ p.support, cost a, fun n => ?_⟩
  have hn : (1 : ℝ) ≤ N n := by exact_mod_cast pos n
  unfold evaluate
  refine (logHeight₁_sum_le p.support (fun a => p a * t ^ L a n)).trans ?_
  rw [add_mul, Finset.sum_mul]
  refine add_le_add ((le_abs_self fixed).trans (le_mul_of_one_le_right (abs_nonneg _) hn)) ?_
  apply Finset.sum_le_sum
  intro a _
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_zpow]
  have len : ((L a n).natAbs : ℝ) ≤ C a * (N n : ℝ) := by exact_mod_cast hc a n
  unfold cost
  rw [add_mul, mul_right_comm (C a : ℝ)]
  exact add_le_add (le_mul_of_one_le_right (zero_le_logHeight₁ _) hn)
    (mul_le_mul_of_nonneg_right len (zero_le_logHeight₁ t))

/-- Exponent combinations evaluated on the length sequences. The zero
and addition laws hold pointwise, so the lattice construction applies. -/
def exponent_map [Fintype I] (e : I → ℕ → ℕ) : (I → ℤ) →ₗ[ℤ] (ℕ → ℤ) where
  toFun a n := ∑ i, a i * (e i n : ℤ)
  map_add' a b := by ext n; simp [add_mul, Finset.sum_add_distrib]
  map_smul' z a := by ext n; simp [Finset.mul_sum, mul_assoc]

/-- Each fixed integer combination of the length sequences remains
bounded by a linear function of the scale, even after a basis change. -/
theorem exponent_bound [Fintype I] (e : I → ℕ → ℕ) (N : ℕ → ℕ)
    (short : ∀ i n, e i n ≤ N n) (a : I → ℤ) :
    ∃ C : ℕ, ∀ n, (exponent_map e a n).natAbs ≤ C * N n := by
  refine ⟨∑ i, (a i).natAbs, fun n => ?_⟩
  rw [Finset.sum_mul]
  change (∑ i, a i * (e i n : ℤ)).natAbs ≤ _
  have h := Finset.abs_sum_le_sum_abs (fun i => a i * (e i n : ℤ)) Finset.univ
  zify
  refine h.trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast short i n) (abs_nonneg _)

/-- An original length is a lifted lattice exponent up to a fixed
integer. The corresponding shift in the word expression is thus a
scalar times one monomial, even if the integer is negative. -/
theorem shift_mem (nt : t ≠ 0) (e : ℕ → ℕ) (a : A) (k : ℤ)
    (eq : ∀ᶠ n in F, (e n : ℤ) - L a n = k) :
    Germ.ofFun (l := (F : Filter ℕ)) (fun n => t ^ e n) ∈
      Algebra.adjoin K (Set.range fun i => powers F t (L i)) := by
  let R := Algebra.adjoin K (Set.range fun i => powers F t (L i))
  have repr : Germ.ofFun (l := (F : Filter ℕ)) (fun n => t ^ e n) =
      algebraMap K (Germ (F : Filter ℕ) K) (t ^ k) * powers F t (L a) := by
    apply Germ.coe_eq.mpr
    filter_upwards [eq] with n hn
    change t ^ e n = t ^ k * t ^ L a n
    rw [← zpow_add₀ nt, ← hn, sub_add_cancel, zpow_natCast]
  rw [repr]
  exact R.mul_mem (R.algebraMap_mem _) (Algebra.subset_adjoin (Set.mem_range_self a))

/-- Clearing the coordinates with D also clears every template with
the same D. The head contributes its fixed coefficient vector and the
tail contributes its vector multiplied by the head's shift. -/
theorem clear_template {Ω : Type} [Field Ω] [Algebra K Ω] [Fintype J]
    (R : Subalgebra K Ω) (D : Ω) (b : I → Ω) (z : I → Ω) (h : J → Ω)
    (values : ∀ i, ∃ c : J → Ω, (∀ j, c j ∈ R) ∧ D * b i = ∑ j, c j * h j)
    (shifts : ∀ i, z i ∈ R) (l : List I) :
    ∃ c : J → Ω, (∀ j, c j ∈ R) ∧ D * expression b z l = ∑ j, c j * h j := by
  induction l with
  | nil => exact ⟨fun _ => 0, fun _ => R.zero_mem, by simp [expression]⟩
  | cons i l ih =>
    obtain ⟨a, ha, ea⟩ := values i
    obtain ⟨c, hc, ec⟩ := ih
    refine ⟨fun j => a j + z i * c j, fun j => R.add_mem (ha j) (R.mul_mem (shifts i) (hc j)), ?_⟩
    rw [expression, mul_add, mul_left_comm D, ea, ec, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Here the extra coordinate indexed by none is the proposed value x.
Subtract the cleared template from that coordinate and pass from equality
of germs to equality of ordinary values on a set in the ultrafilter.
Each resulting coefficient is a Laurent polynomial fixed for that list. -/
theorem clear_residual [Fintype J] (nt : t ≠ 0) (D : ℕ → K) (b : Option I → ℕ → K)
    (z : I → ℕ → K) (pick : J → Option I)
    (values : ∀ i, ∃ c : J → Germ (F : Filter ℕ) K,
      (∀ j, c j ∈ Algebra.adjoin K (Set.range fun a => powers F t (L a))) ∧
      Germ.ofFun D * Germ.ofFun (b i) = ∑ j, c j * Germ.ofFun (b (pick j)))
    (shifts : ∀ i, Germ.ofFun (z i) ∈ Algebra.adjoin K (Set.range fun a => powers F t (L a)))
    (l : List I) :
    ∃ c : J → (A →₀ K), ∀ᶠ n in F,
      D n * (b none n - expression (fun i => b (some i) n) (fun i => z i n) l) =
        ∑ j, evaluate t L (c j) n * b (pick j) n := by
  let R := Algebra.adjoin K (Set.range fun i => powers F t (L i))
  let h : (ℕ → K) →+* Germ (F : Filter ℕ) K := Germ.coeRingHom _
  obtain ⟨a, ha, ea⟩ := values none
  obtain ⟨d, hd, ed⟩ := clear_template R (h D) (fun i => h (b (some i)))
    (fun i => h (z i)) (fun j => h (b (pick j))) (fun i => values (some i)) shifts l
  have coeff (j : J) := polynomial_representation F t L nt (a j - d j) (R.sub_mem (ha j) (hd j))
  choose c hc using coeff
  let f (m : List I) (n : ℕ) := expression (fun i => b (some i) n) (fun i => z i n) m
  have hf (m : List I) : h (f m) = expression (fun i => h (b (some i))) (fun i => h (z i)) m := by
    induction m with
    | nil => rfl
    | cons i m ih => rw [expression, ← ih]; rfl
  have eq : h (D * (b none - f l)) = h (∑ j, evaluate t L (c j) * b (pick j)) := by
    rw [map_mul, map_sub, hf, mul_sub, ed, map_sum]
    change Germ.ofFun D * Germ.ofFun (b none) - _ = _
    rw [ea, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul]
    change _ = Germ.ofFun (evaluate t L (c j)) * Germ.ofFun (b (pick j))
    rw [hc, sub_mul]
    rfl
  refine ⟨c, ?_⟩
  filter_upwards [Germ.coe_eq.mp eq] with n hn
  simpa only [Finset.sum_apply, Pi.mul_apply, Pi.sub_apply, f] using hn

#print axioms polynomial_representation
#print axioms evaluation_height
#print axioms exponent_bound
#print axioms shift_mem
#print axioms clear_template
#print axioms clear_residual

end Cobham
