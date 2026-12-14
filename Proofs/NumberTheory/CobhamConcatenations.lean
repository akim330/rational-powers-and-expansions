import Proofs.NumberTheory.CobhamCriterion

/-!
# Lemma 2.2. Concatenated words give a finite list of Laurent coordinates

A finite type I indexes the list, padding a shorter list by empty words.
At scale k, U i k is a finite word, and the corresponding coordinate and
variable exponent are its value and its length. A list of indices may
use the same entry any number of times. The construction produces one
fixed Laurent tuple for each list of indices, independently of k.
-/

noncomputable section
namespace Cobham
open Filter NumberField Height Asymptotics

variable {K I D : Type} [Field K] [Fintype I]

/-- Adding a single monomial changes the evaluation by that term.
The coefficient at the exponent may already be nonzero. -/
theorem evaluate_insert (t : K) (ℓ : I → ℕ → ℤ) (k : ℕ)
    (P : (I → ℤ) →₀ K) (d : I → ℤ) (c : K) :
    evaluate t (lengthMap ℓ) (Finsupp.single d c + P) k =
      c * t ^ lengthMap ℓ d k + evaluate t (lengthMap ℓ) P k := by
  let h (a : I → ℤ) (y : K) := y * t ^ lengthMap ℓ a k
  change (Finsupp.single d c + P).sum h = h d c + P.sum h
  rw [Finsupp.sum_add_index' (fun a => zero_mul _) (fun a => fun _ _ => add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _)]

/-- The offset d counts earlier template occurrences. Consuming letter i
increments its coordinate in d and contributes the monomial for the old
offset to polynomial i. Starting with d = 0 gives the required tuple. -/
theorem template_tuple {t : K} (nt : t ≠ 0) (b : I → ℕ → K) (ℓ : I → ℕ → ℤ)
    (l : List I) (d : I → ℤ) :
    ∃ Q : LaurentTuple K I I, ∀ k, t ^ lengthMap ℓ d k *
      expression (fun i => b i k) (fun i => t ^ ℓ i k) l = combination t b ℓ Q k := by
  classical
  induction l generalizing d with
  | nil => exact ⟨fun _ => 0, by simp [expression, combination, evaluate]⟩
  | cons i l ih =>
    let e : I → ℤ := Pi.single i 1
    obtain ⟨Q, hQ⟩ := ih (d + e)
    refine ⟨fun j => Finsupp.single d (if j = i then 1 else 0) + Q j, fun k => ?_⟩
    have he : lengthMap ℓ e k = ℓ i k := by
      change ∑ j, e j * ℓ j k = _
      simp [e, Pi.single_apply]
    rw [expression, mul_add, ← mul_assoc, ← zpow_add₀ nt, ← he, ← Pi.add_apply, ← map_add, hQ]
    simp only [combination, evaluate_insert, add_mul, Finset.sum_add_distrib]
    congr 1
    simp [ite_mul]

/-- An initial word has the same value as its corresponding finite
series sum. The two finite remainder identities have the same tail. -/
theorem value_prefix {t : K} (nt : t ≠ 0) (w : ℕ → D) (f : D → K)
    (p : List D) (first : Begins w p) :
    prefixValue t (f ∘ w) p.length = value f t p := by
  have h := residual t⁻¹ 0 (inv_ne_zero nt) w f p first
  rw [inv_inv] at h
  exact sub_right_injective ((prefix_error nt 0 w f p.length).trans h.symm)

variable [NumberField K] [Fintype D]

/-- **Lemma 2.2 (concatenations).** The same list U at each scale works
for every precision. Each permitted template is bounded in length by
a constant depending on B, even though the choice of template can vary
with the scale. -/
theorem lemma_2_2 {t : K} (nt : t ≠ 0) (w : ℕ → D) (f : D → K)
    (N : ℕ → ℕ) (inc : StrictMono N) (pos : ∀ k, 0 < N k)
    (U : I → ℕ → List D)
    (short : ∀ i, (fun k => ((U i k).length : ℝ)) =O[atTop] (fun k => (N k : ℝ)))
    (lists : ∀ B : ℕ, 1 ≤ B → ∃ C : ℕ, ∀ᶠ k in atTop, ∃ l : List I, l.length ≤ C ∧
      let V := l.flatMap (fun i => U i k)
      B*N k ≤ V.length ∧ Begins w V) :
    FiniteList t (f ∘ w) N (fun i k => value f t (U i k))
      (fun i k => ((U i k).length : ℤ)) := by
  classical
  let b (i : I) (k : ℕ) := value f t (U i k)
  let ℓ (i : I) (k : ℕ) := ((U i k).length : ℤ)
  refine ⟨inc, pos, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨H, _, hH⟩ := word_height t f
    have deg : (0 : ℝ) < Module.finrank ℚ K := by
      exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
    apply IsBigO.trans _ (short i)
    apply IsBigO.of_bound (H / Module.finrank ℚ K)
    filter_upwards with k
    rw [absLogHeight₁_eq, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (zero_le_logHeight₁ _) deg.le), Real.norm_natCast, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hH _) deg.le
  · obtain ⟨S, hS⟩ := word_places t 0 nt f
    exact ⟨S, fun i k v out => (hS v out).2.2 _⟩
  · intro i
    simpa only [Int.cast_natCast] using short i
  · intro B hb
    obtain ⟨C, hC⟩ := lists B hb
    choose Q hQ using fun l : List I => template_tuple nt b ℓ l 0
    -- The image of all templates of length at most C remains finite,
    -- even if several templates produce identical Laurent tuples.
    refine ⟨((List.finite_length_le I C).image Q).toFinset, ?_⟩
    filter_upwards [hC] with k hk
    obtain ⟨l, hl, size, first⟩ := hk
    refine ⟨Q l, ((List.finite_length_le I C).image Q).mem_toFinset.mpr ⟨l, hl, rfl⟩, _, size, ?_⟩
    rw [value_prefix nt w f _ first, expansion]
    have eq := hQ l k
    simp only [map_zero, Pi.zero_apply, zpow_zero, one_mul] at eq
    simpa only [b, ℓ, zpow_natCast] using eq

#print axioms evaluate_insert
#print axioms template_tuple
#print axioms value_prefix
#print axioms lemma_2_2

end Cobham
