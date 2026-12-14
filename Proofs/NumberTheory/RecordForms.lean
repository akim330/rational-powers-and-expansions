import Proofs.NumberTheory.RecordPlaces

/-!
# Variable records in the moving-power argument

The extra coordinate p*g(0) is allowed to vary with the record.
The denominator and the entire expression may be shifted by the
same negative power to normalize the estimate at infinity.
-/
noncomputable section
namespace CriticalArc.Records
open NumberField _root_.Height Filter Cobham
open scoped Classical
variable {A J : Type} [Fintype A] [Fintype J] (t : ℚ) (N : ℕ → ℕ)

/-- A fixed set of indices for all scales. The index none is the
initial integer, while every other index evaluates a dictionary word. -/
def coordinates (z : ℕ → ℤ) (f : A → ℚ) (U : J → ℕ → List A)
    (i : Option J) (k : ℕ) : ℚ := i.elim (z k : ℚ) (fun j => value f t (U j k))

omit [Fintype J] in
/-- Height and integrality follow from the word estimates and the
separate initial height bound. No prefix length has been chosen yet. -/
theorem coordinate_bounds (nt : t ≠ 0) (z : ℕ → ℤ) (f : A → ℚ)
    (U : J → ℕ → List A) (C : ℕ) (short : ∀ j k, (U j k).length ≤ C*N k)
    (R : ℝ) (nn : 0 ≤ R) (bound : ∀ k, logHeight₁ (z k : ℚ) ≤ R*N k) :
    ∃ (S : Finset (FinitePlace ℚ)) (H : ℝ), (∀ a ∉ S, a t = 1) ∧ 0 ≤ H ∧
      ∀ i k, logHeight₁ (coordinates t z f U i k) ≤ H*N k ∧
        ∀ v ∉ S, v (coordinates t z f U i k) ≤ 1 := by
  obtain ⟨h,hn,hb⟩ := word_height t f
  obtain ⟨S,units⟩ := word_places t 0 nt f
  refine ⟨S,max R (h*C),fun a ha => (units _ ha).1,nn.trans (le_max_left _ _),?_⟩
  rintro (_ | j) k
  · exact ⟨(bound k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      fun v _ => integral v _⟩
  · refine ⟨(hb (U j k)).trans ?_,fun v hv => (units _ hv).2.2 _⟩
    have len : ((U j k).length : ℝ) ≤ C*(N k : ℝ) := by exact_mod_cast short j k
    refine (mul_le_mul_of_nonneg_left len hn).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- The opposite of a natural linear exponent is one of the generators.
Keeping the field generic fixes the algebra instance on germs. -/
theorem negative_shift {K : Type} [Field K] (F : Ultrafilter ℕ) (s : K) (a : ℕ) :
    germMap F K (fun k => s^(-((a*N k : ℕ) : ℤ))) ∈ movingRing F s N := by
  apply Algebra.subset_adjoin
  exact ⟨⟨fun k => -((a*N k : ℕ) : ℤ),a,fun k => by rw [Int.natAbs_neg,Int.natAbs_natCast]⟩,rfl⟩

omit [Fintype A] in
/-- An arbitrary record at each k has the same fixed number of pieces
at a given precision. The negative power is an allowed multiplier in
the algebra, since its exponent is linear in the working scale. -/
theorem record_mem (F : Ultrafilter ℕ) (z : ℕ → ℤ) (w : ℕ → ℕ → A)
    (f : A → ℚ) (U : J → ℕ → List A) (C B r a : ℕ)
    (short : ∀ j k, (U j k).length ≤ C*N k) (m : ℕ → ℕ)
    (paths : ∀ᶠ k in F, m k ≤ B*N k ∧ Route (w k) (fun j => U j k) 0 (m k) r) :
    germMap F ℚ (fun k => binomials t U Finset.univ k * (t^(-((a*N k : ℕ) : ℤ)) *
      ((z k : ℚ) + prefixValue t (f ∘ w k) (m k)))) ∈
      Submodule.span (movingRing F t N)
        (Set.range fun i => germMap F ℚ (coordinates t z f U i)) := by
  let h := germMap F ℚ
  let R := movingRing F t N
  let D := binomials t U Finset.univ
  let M := Submodule.span R (Set.range fun i => h (coordinates t z f U i))
  have entry (i) : h (coordinates t z f U i) ∈ M :=
    Submodule.subset_span (Set.mem_range_self _)
  have initial : h (D * fun k => (z k : ℚ)) ∈ M := by
    rw [map_mul]
    exact M.smul_mem (⟨h D,binomials_mem F t N U C short _⟩ : R) (entry none)
  have clear (j : J) : ∃ E : ℕ → ℚ, h E ∈ R ∧ ∀ k, D k = E k*(1-t^(U j k).length) := by
    refine ⟨binomials t U (Finset.univ.erase j),binomials_mem F t N U C short _,fun k => ?_⟩
    exact (Finset.prod_erase_mul _ _ (Finset.mem_univ _)).symm
  have prefixMem := varying_route_mem F t N w f U M D (fun j => entry (some j))
    clear B r (fun _ => 0) m (paths.mono fun _ h => ⟨Nat.zero_le _,h⟩)
  simp only [prefixValue,Finset.range_zero,Finset.sum_empty,sub_zero] at prefixMem
  let shift (k : ℕ) := t^(-((a*N k : ℕ) : ℤ))
  have allowed : h shift ∈ R := negative_shift N F t a
  let P (k : ℕ) := prefixValue t (f ∘ w k) (m k)
  have eq : (fun k => D k * (shift k * ((z k : ℚ) + P k))) =
      shift * (D * (fun k => (z k : ℚ)) + (fun k => D k * P k)) := by
    ext k
    simp only [Pi.add_apply,Pi.mul_apply]
    ring
  change h (fun k => D k * (shift k * ((z k : ℚ) + P k))) ∈ M
  rw [eq,map_mul,map_add]
  exact M.smul_mem (⟨h shift,allowed⟩ : R) (M.add_mem initial prefixMem)

#print axioms coordinate_bounds
#print axioms negative_shift
#print axioms record_mem
end CriticalArc.Records
