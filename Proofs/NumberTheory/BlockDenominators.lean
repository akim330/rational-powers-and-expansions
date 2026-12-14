import Proofs.NumberTheory.BlockEvaluation

/-!
# Common denominators for simultaneous prefixes

Each slot in the combined dictionary contributes one binomial.
An individual step needs just its own binomial. All remaining factors
are valid scalars in the algebra of moving powers.
-/
noncomputable section
namespace Cobham
open Filter NumberField Height
open scoped Classical
variable {A I J K : Type} [Field K] [Fintype I] [Fintype J]
    (F : Ultrafilter ℕ) (t : K) (N : ℕ → ℕ)

/-- Clear one copy of every geometric denominator in a finite set
of slots. The product over an empty set equals one. -/
def binomials (U : J → ℕ → List A) (s : Finset J) (k : ℕ) :=
  ∏ j ∈ s, (1-t^(U j k).length)

omit [Fintype J] in
/-- Any subproduct is a legitimate moving coefficient. -/
theorem binomials_mem (U : J → ℕ → List A) (C : ℕ)
    (short : ∀ j k, (U j k).length ≤ C*N k) (s : Finset J) :
    germMap F K (binomials t U s) ∈ movingRing F t N := by
  let R := movingRing F t N
  have id : binomials t U s = ∏ j ∈ s, (1 - (fun k => t ^ (U j k).length) : ℕ → K) := by
    ext k
    simp [binomials, Finset.prod_apply]
  rw [id,map_prod]
  apply R.prod_mem
  intro j _
  rw [map_sub,map_one]
  exact R.sub_mem R.one_mem (offset_mem F t N _ C (Eventually.of_forall (short j)))

/-- At each contracting place the denominator stays in a compact
interval of positive reals. Neither endpoint depends on the lengths. -/
theorem binomials_bounds (U : J → ℕ → List A) (pos : ∀ j k, 0 < (U j k).length)
    (v : AbsoluteValue K ℝ) (small : v t < 1) :
    ∃ c C : ℝ, 0 < c ∧ ∀ k, c ≤ v (binomials t U Finset.univ k) ∧
      v (binomials t U Finset.univ k) ≤ C := by
  have p := sub_pos.mpr small
  refine ⟨∏ _ : J, (1-v t), ∏ _ : J, (1+v t), Finset.prod_pos (fun _ _ => p), fun k => ?_⟩
  have power (j : J) : v (t^(U j k).length) ≤ v t := by
    rw [map_pow]
    simpa using pow_le_pow_of_le_one (v.nonneg _) small.le (show 1 ≤ _ from pos j k)
  rw [binomials,map_prod]
  constructor
  · apply Finset.prod_le_prod₀ (fun _ _ => p.le)
    intro j _
    have h := map_add_le_add v (1-t^(U j k).length) (t^(U j k).length)
    rw [sub_add_cancel,map_one] at h
    linarith [power j]
  · apply Finset.prod_le_prod₀ (fun _ _ => v.nonneg _)
    intro j _
    refine (map_sub_le_add v _ _).trans ?_
    rw [map_one]
    exact add_le_add le_rfl (power j)

/-- The vector has one fixed coordinate x and one coordinate per
component and dictionary slot. Digit weights are folded into f. -/
def blockVector (x : K) (f : I → A → K) (U : I × J → ℕ → List A)
    (q : Option (I × J)) (k : ℕ) : K :=
  q.elim x fun a => value (f a.1) t (U a k)

omit [Fintype J] in
/-- A finite union of prime exceptions and a maximum of height slopes
work for the entire vector, including when there are no components. -/
theorem block_bounds [NumberField K] [Fintype A] (x : K) (nt : t ≠ 0)
    (f : I → A → K) (U : I × J → ℕ → List A)
    (C : ℕ) (large : ∀ k, k+1 ≤ N k) (short : ∀ q k, (U q k).length ≤ C*N k) :
    ∃ (S : Finset (FinitePlace K)) (H : ℝ), (∀ a ∉ S, a t = 1) ∧ 0 ≤ H ∧
      ∀ q k, logHeight₁ (blockVector t x f U q k) ≤ H*N k ∧
        ∀ a ∉ S, a (blockVector t x f U q k) ≤ 1 := by
  choose h hn hh using fun i => word_height t (f i)
  obtain ⟨M,hM⟩ := Finite.bddAbove_range h
  obtain ⟨S₀,hs⟩ := word_places t x nt (fun _ : Unit => (0 : K))
  choose T ht using fun i => word_places t x nt (f i)
  let S := S₀ ∪ Finset.univ.biUnion T
  let H := max (logHeight₁ x) (M*C)
  refine ⟨S,H,fun a ha => (hs a (fun e => ha (Finset.mem_union_left _ e))).1,
    (zero_le_logHeight₁ _).trans (le_max_left _ _), ?_⟩
  rintro (_ | ⟨i,j⟩) k
  · have p : 1 ≤ N k := (Nat.succ_pos k).trans_le (large k)
    exact ⟨(le_mul_of_one_le_right (zero_le_logHeight₁ x) (by exact_mod_cast p)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)),
      fun a ha => (hs a (fun e => ha (Finset.mem_union_left _ e))).2.1⟩
  · refine ⟨(hh i (U (i,j) k)).trans ?_, fun a ha =>
      (ht i a (fun e => ha (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_univ _,e⟩)))).2.2 _⟩
    have size : ((U (i,j) k).length : ℝ) ≤ C * (N k : ℝ) := by exact_mod_cast short (i,j) k
    refine (mul_le_mul_of_nonneg_left size (hn i)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (hM (Set.mem_range_self i))
      (Nat.cast_nonneg _)).trans (le_max_right _ _)) (Nat.cast_nonneg _)

/-- Each component may stop at its own cut. The cleared sum belongs
to the same span, since the entry for a cut needs no other denominator. -/
theorem combined_mem (x : K) (w : I → ℕ → A) (f : I → A → K)
    (U : I × J → ℕ → List A) (C B r : ℕ)
    (short : ∀ q k, (U q k).length ≤ C*N k) (m : I → ℕ → ℕ)
    (paths : ∀ i, ∀ᶠ k in F, m i k ≤ B*N k ∧
      Route (w i) (fun q => U (i,q) k) 0 (m i k) r) :
    germMap F K (fun k => binomials t U Finset.univ k *
      (x - ∑ i, prefixValue t (f i ∘ w i) (m i k))) ∈
      Submodule.span (movingRing F t N)
        (Set.range fun q => germMap F K (blockVector t x f U q)) := by
  let h := germMap F K
  let D := binomials t U Finset.univ
  let R := movingRing F t N
  let b := blockVector t x f U
  let M := Submodule.span R (Set.range fun q => h (b q))
  have entry (q) : h (b q) ∈ M := Submodule.subset_span (Set.mem_range_self q)
  have first : h (D * (fun _ => x)) ∈ M := by
    rw [map_mul]
    exact M.smul_mem (⟨h D,binomials_mem F t N U C short _⟩ : R) (entry none)
  let p (i : I) (k : ℕ) := prefixValue t (f i ∘ w i) (m i k)
  have term (i : I) : h (D * p i) ∈ M := by
    have clear (j : J) : ∃ E : ℕ → K, h E ∈ R ∧
        ∀ k, D k = E k * (1-t^(U (i,j) k).length) := by
      refine ⟨binomials t U (Finset.univ.erase (i,j)),binomials_mem F t N U C short _,fun k => ?_⟩
      exact (Finset.prod_erase_mul _ _ (Finset.mem_univ (i,j))).symm
    have mem := route_mem F t N (w i) (f i) (fun j => U (i,j)) M D
      (fun j => entry (some (i,j))) clear B r (fun _ => 0) (m i)
      ((paths i).mono fun _ hk => ⟨Nat.zero_le _,hk⟩)
    simp only [prefixValue, Finset.range_zero, Finset.sum_empty, sub_zero] at mem
    exact mem
  have id : (fun k => D k * (x - ∑ i, p i k)) =
      D * (fun _ => x) - ∑ i, D * p i := by
    ext k
    simp only [Pi.sub_apply,Pi.mul_apply,Finset.sum_apply,mul_sub,Finset.mul_sum]
  change h (fun k => D k * (x - ∑ i, p i k)) ∈ M
  rw [id,map_sub,map_sum]
  exact M.sub_mem first (M.sum_mem fun i _ => term i)

#print axioms binomials_mem
#print axioms binomials_bounds
#print axioms block_bounds
#print axioms combined_mem
end Cobham
