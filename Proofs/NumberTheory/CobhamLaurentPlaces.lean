import Proofs.NumberTheory.CobhamLaurentReduction

/-!
# The two-place argument for Theorem 2.1

A finite collection of choices for each B suffices. Along one fixed
ultrafilter extending the filter at infinity we can fix one tuple for
that B. No single set of indices needs to work for every B at once.
-/

noncomputable section
namespace Cobham
open Filter NumberField Height

variable {K I A D : Type} [Field K] [Fintype I] [Fintype A] [Fintype D]

omit [Fintype D] in
/-- Strip exactly m digits. The algebraic remainder is the multiplier
to the m-th power times the m-th normalized tail. This uses only finite
sums, with no appeal to a choice of topology. -/
theorem prefix_error {t : K} (nt : t ≠ 0) (x : K) (w : ℕ → D) (f : D → K) (m : ℕ) :
    x - prefixValue t (f ∘ w) m = t ^ m * tails t⁻¹ f w x m := by
  induction m with
  | zero => simp [prefixValue, tails]
  | succ m ih =>
    rw [prefixValue, Finset.sum_range_succ, ← sub_sub, ← prefixValue, ih,
      Function.comp_apply, tails, pow_succ, mul_assoc, mul_inv_cancel_left₀ nt]
    ring

variable [NumberField K] {t x : K} {N : ℕ → ℕ} {b : I → ℕ → K} {ℓ : A → ℕ → ℤ}

/-- General Laurent combinations cannot have exponentially small
errors of arbitrarily high order at v and a uniform positive error at u.
The reduction below has no restriction on the coefficients or degrees
as B varies. The scale, lattice and common denominator all precede B. -/
theorem no_laurent_separation (data : ListBounds N b ℓ)
    (v : InfinitePlace K) (u : AbsoluteValue K ℝ) (place : IsPlace u)
    (nt : t ≠ 0) (small : v t < 1) (other : u t < 1)
    (F : Ultrafilter ℕ) (free : (F : Filter ℕ) ≤ atTop)
    (C δ : ℝ) (cn : 0 ≤ C) (dp : 0 < δ)
    (forms : ∀ B : ℕ, 1 ≤ B → ∃ Q : LaurentTuple K I A, ∀ᶠ k in F,
      v (x - combination t b ℓ Q k) ≤ C * (v t) ^ (B*N k) ∧
      δ ≤ u (x - combination t b ℓ Q k)) : False := by
  classical
  obtain ⟨H, hn, heights⟩ := data.height
  obtain ⟨S, outside⟩ := data.integral
  -- Enlarge the exceptional set once for the fixed elements t and x.
  obtain ⟨S₀, h₀⟩ := word_places t x nt (fun _ : Unit => (0 : K))
  let E := lengthMap (withScale N ℓ)
  let blocks (i : Option I) (k : ℕ) := i.elim x (fun a => b a k)
  obtain ⟨r, P, sep, rep, J, fj, pick, _, ⟨den, hd, nd, values⟩, escape⟩ :=
    prepare_coordinates F v.val t nt small E blocks
  let L := E.comp P
  have linear (a) : ∃ M : ℕ, ∀ k, (L a k).natAbs ≤ M * N k :=
    signed_linear data.lengths (P a)
  have scale : ∃ a, ∃ z : ℤ, ∀ᶠ k in F, (N k : ℤ) - L a k = z := by
    have h := rep (fun i => i.elim 1 (fun _ => 0))
    unfold E at h
    rw [scale_length] at h
    exact h
  have old (d : A → ℤ) : ∃ a, ∃ z : ℤ, ∀ᶠ k in F, lengthMap ℓ d k - L a k = z := by
    have h := rep (fun i => i.elim 0 d)
    unfold E at h
    rw [include_length] at h
    exact h
  obtain ⟨p, he⟩ := polynomial_representation F t L nt den hd
  let denom := evaluate t L p
  have nz : ∀ᶠ k in F, denom k ≠ 0 := by
    rw [Ultrafilter.eventually_not]
    exact fun h => nd (he.symm.trans (Germ.coe_eq.mpr h))
  have pos (k) : 1 ≤ N k := (Nat.succ_pos k).trans_le (data.large k)
  apply no_prepared_forms
  refine PreparedForms.witness v u place t nt small other (S₀ ∪ S)
    (fun a ha => (h₀ a (fun e => ha (Finset.mem_union_left _ e))).1)
    C (max (logHeight₁ x) H) δ cn (hn.trans (le_max_right _ _)) dp F free N data.large
    r L linear scale sep (blocks ∘ pick) ?_ denom nz
    (evaluation_height t L N pos linear p) ?_ escape
  · intro j k
    simp only [Function.comp_apply]
    cases pick j with
    | none =>
      refine ⟨?_, fun a ha => (h₀ a (fun e => ha (Finset.mem_union_left _ e))).2.1⟩
      exact (le_mul_of_one_le_right (zero_le_logHeight₁ x) (by exact_mod_cast pos k)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
    | some i =>
      exact ⟨(heights i k).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)),
        fun a ha => outside i k a (fun e => ha (Finset.mem_union_right _ e))⟩
  · intro B hb
    obtain ⟨Q, estimates⟩ := forms B hb
    rw [← he] at values
    obtain ⟨c, identity⟩ := clear_laurent F t L nt ℓ old denom blocks pick values Q
    refine ⟨c, fun k => x - combination t b ℓ Q k, ?_⟩
    filter_upwards [estimates, identity] with k hk id
    exact ⟨hk.1, hk.2, id⟩

/-- If the proposed value belongs to K, all normalized tails are bounded
at every contracting place. A failure would provide the forbidden pair
of estimates. Each prefix length is chosen after its scale and can be
arbitrarily larger than B times the scale. -/
theorem laurent_tails (data : ListBounds N b ℓ) (ι : K →+* ℂ)
    (nt : t ≠ 0) (small : ‖ι t‖ < 1) (w : ℕ → D) (f : D → K)
    (sum : HasSum (fun j => ι (f (w j)) * ι t ^ j) (ι x))
    (prefixes : LaurentPrefixes t (f ∘ w) N b ℓ)
    (u : AbsoluteValue K ℝ) (place : IsPlace u) (other : u t < 1) :
    ∃ M : ℝ, ∀ m, u (tails t⁻¹ f w x m) ≤ M := by
  by_contra fail
  have big : 1 < ‖ι t⁻¹‖ := by
    rw [map_inv₀, norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr ((map_ne_zero_iff ι ι.injective).mpr nt))).mpr small
  have ub : 1 < u t⁻¹ := by
    rw [map_inv₀]
    exact (one_lt_inv₀ (u.pos_iff.mpr nt)).mpr other
  obtain ⟨C, cn, upper⟩ := original_bound ι t⁻¹ x w f big (by simpa only [map_inv₀, inv_inv] using sum)
  obtain ⟨δ, dp, J, lower⟩ := separated_tail u t⁻¹ x w f ub fail
  let F := hyperfilter ℕ
  have free : (F : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  let v := InfinitePlace.mk ι
  refine no_laurent_separation (x := x) data v u place nt small other F free C δ cn dp ?_
  intro B hb
  obtain ⟨T, choices⟩ := prefixes B hb
  have pick : ∀ᶠ k in F, ∃ Q ∈ (T : Set (LaurentTuple K I A)), ∃ m ≥ B*N k,
      prefixValue t (f ∘ w) m = combination t b ℓ Q k := choices.filter_mono free
  obtain ⟨Q, _, good⟩ := (Ultrafilter.eventually_exists_mem_iff T.finite_toSet).mp pick
  refine ⟨Q, ?_⟩
  filter_upwards [good, (eventually_ge_atTop J).filter_mono free] with k h high
  obtain ⟨m, hm, eq⟩ := h
  rw [← eq, prefix_error nt]
  constructor
  · rw [map_mul, map_pow, mul_comm]
    exact mul_le_mul (upper m) (pow_le_pow_of_le_one (apply_nonneg v _) small.le hm)
      (pow_nonneg (apply_nonneg _ _) _) cn
  · have size : J ≤ m := high.trans ((Nat.le_succ k).trans ((data.large k).trans
      ((Nat.le_mul_of_pos_left (N k) hb).trans hm)))
    simpa only [inv_inv] using lower m size

#print axioms prefix_error
#print axioms no_laurent_separation
#print axioms laurent_tails

end Cobham
