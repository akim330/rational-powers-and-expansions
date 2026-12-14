import Proofs.NumberTheory.DistinctTails
import Proofs.NumberTheory.MovingPowers
import Proofs.NumberTheory.CobhamCriterion
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Criteria for finite tails

First handle repeated tails over the complex numbers, without a
complexity hypothesis. In the other direction, combine local bounds
with the distinct-state estimate. This works with the original finite
list of Theorem 2.1 and also with variable powers after clearing a
denominator bounded above and away from zero at contracting places.
-/

noncomputable section
namespace Cobham
open Filter NumberField Height

variable {A K I J : Type} [Fintype A] [Field K] [Fintype I] [Fintype J]

/-- The actual series starting at j, with the leading term unscaled.
The multiplier t is the reciprocal of the expansion base. -/
def tailSeries (t : ℂ) (f : A → ℂ) (w : ℕ → A) (j : ℕ) : ℂ :=
  ∑' k : ℕ, f (w (j+k)) * t ^ k

/-- The finite recurrence in the field agrees with every shifted
complex series after applying the specified embedding. -/
theorem tailSeries_eq (ι : K →+* ℂ) {t : K} (nt : t ≠ 0) (small : ‖ι t‖ < 1)
    (f : A → K) (w : ℕ → A) {x : K}
    (sum : HasSum (fun j => ι (f (w j)) * ι t ^ j) (ι x)) :
    tailSeries (ι t) (ι ∘ f) w = ι ∘ tails t⁻¹ f w x := by
  have ne := (map_ne_zero_iff ι ι.injective).mpr nt
  have big : 1 < ‖(ι t)⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr ne)).mpr small
  funext i
  induction i with
  | zero => simpa [tailSeries, tails] using sum.tsum_eq
  | succ i ih =>
    have sm := series_summable (fun j => w (i+j)) (ι ∘ f) big
    rw [inv_inv] at sm
    have expand : tailSeries (ι t) (ι ∘ f) w i =
        ι (f (w i)) + ι t * tailSeries (ι t) (ι ∘ f) w (i+1) := by
      unfold tailSeries
      rw [sm.tsum_eq_zero_add, ← tsum_mul_left]
      simp only [Function.comp_apply, Nat.add_zero, pow_zero, mul_one]
      congr 1
      apply tsum_congr
      intro j
      rw [pow_succ, show i+(j+1) = i+1+j by omega]
      ring
    rw [Function.comp_apply, tails, map_mul, map_inv₀, map_sub,
      ← Function.comp_apply (f := ι), ← ih, expand, add_sub_cancel_left, inv_mul_cancel_left₀ ne]

omit [Fintype A] in
/-- A repeated state eliminates the tail from two finite equations.
The result uses only the digits which actually occur, even when the
coding identifies letters or the declared alphabet has unused letters. -/
theorem field_of_finite_tails {t x : ℂ} (nt : t ≠ 0) (small : ‖t‖ < 1)
    (f : A → ℂ) (w : ℕ → A) (fin : (Set.range (tails t⁻¹ f w x)).Finite) :
    x ∈ IntermediateField.adjoin ℚ (insert t (Set.range (f ∘ w))) := by
  classical
  let L := IntermediateField.adjoin ℚ (insert t (Set.range (f ∘ w)))
  have ht : t ∈ L := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
  have mem (n : ℕ) : prefixValue t (f ∘ w) n ∈ L := by
    exact L.sum_mem fun i _ => L.mul_mem
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_range_self i)))
      (L.pow_mem ht i)
  let T := tails t⁻¹ f w x
  let _ : Fintype (Set.range T) := fin.fintype
  obtain ⟨i,j,ne,same⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i => (⟨T i, Set.mem_range_self i⟩ : Set.range T))
  have eq : tails t⁻¹ f w x i = tails t⁻¹ f w x j := congrArg Subtype.val same
  have nz : t ^ i - t ^ j ≠ 0 := by
    intro h
    have e := congrArg norm (sub_eq_zero.mp h)
    rw [norm_pow, norm_pow] at e
    exact ne ((pow_right_strictAnti₀ (norm_pos_iff.mpr nt) small).injective e)
  have hi := prefix_error nt x w f i
  have hj := prefix_error nt x w f j
  rw [eq] at hi
  have solve : tails t⁻¹ f w x j =
      (prefixValue t (f ∘ w) j - prefixValue t (f ∘ w) i) / (t ^ i - t ^ j) := by
    rw [eq_div_iff nz, mul_comm, sub_mul, ← hi, ← hj]
    ring
  rw [show x = prefixValue t (f ∘ w) j + t ^ j * tails t⁻¹ f w x j by
    rw [← hj, add_sub_cancel], solve]
  exact L.add_mem (mem j) (L.mul_mem (L.pow_mem ht j)
    (L.div_mem (L.sub_mem (mem j) (mem i)) (L.sub_mem (L.pow_mem ht i) (L.pow_mem ht j))))

variable [NumberField K] {N : ℕ → ℕ} {b : I → ℕ → K} {ℓ : J → ℕ → ℤ} {t x : K}

/-- A subsequence of subexponential complexity, written in the
equivalent form which rules out every uniform exponential lower bound
on a fixed positive power of the block count. -/
def slowFactors (w : ℕ → A) : Prop :=
  ∀ (r : ℝ), 1 < r → ∀ (d : ℕ) (C : ℝ), ∃ n : ℕ, C * ((complexity w n : ℝ)+1)^d < r^n

/-- Use the new counting bound for an arbitrary algebraic recurrence
once all contracting places have supplied bounded normalized tails. -/
theorem finite_series_of_bounds (ι : K →+* ℂ) (nt : t ≠ 0) (small : ‖ι t‖ < 1)
    (f : A → K) (w : ℕ → A) (slow : slowFactors w)
    (sum : HasSum (fun j => ι (f (w j)) * ι t ^ j) (ι x))
    (bounded : ∀ u : AbsoluteValue K ℝ, IsPlace u → u t < 1 →
      ∃ M : ℝ, ∀ j, u (tails t⁻¹ f w x j) ≤ M) :
    (Set.range (tailSeries (ι t) (ι ∘ f) w)).Finite := by
  rw [tailSeries_eq ι nt small f w sum, Set.range_comp]
  apply Set.Finite.image
  by_contra inf
  let v := InfinitePlace.mk ι
  have big : 1 < v t⁻¹ := by
    rw [map_inv₀]
    exact (one_lt_inv₀ (v.val.pos_iff.mpr nt)).mpr small
  have atPlace (u : AbsoluteValue K ℝ) (hu : IsPlace u) (large : 1 < u t⁻¹) :
      ∃ M : ℝ, ∀ j, u (tails t⁻¹ f w x j) ≤ M := by
    rw [map_inv₀] at large
    exact bounded u hu ((one_lt_inv₀ (u.pos_iff.mpr nt)).mp large)
  obtain ⟨C, lower⟩ := exponential_of_infinite_tails (T := tails t⁻¹ f w x)
    (w := w) (f := f) (fun _ => rfl) v big
    (fun u => atPlace u.val (.inl ⟨u,rfl⟩)) (fun u => atPlace u.val (.inr ⟨u,rfl⟩)) inf
  obtain ⟨n, hn⟩ := slow _ big (Module.finrank ℚ K) C
  exact hn.not_ge (lower n)

/-- Under the original hypotheses of Theorem 2.1, adding only slow
factor growth gives the full equivalence for the actual complex sums.
Here b and ℓ are the fixed coordinate and exponent data of that theorem. -/
theorem finite_list_tail_iff (ι : K →+* ℂ) (nt : t ≠ 0) (small : ‖ι t‖ < 1)
    (f : A → K) (w : ℕ → A) (slow : slowFactors w) (data : FiniteList t (f ∘ w) N b ℓ) :
    IsAlgebraic ℚ (tailSeries (ι t) (ι ∘ f) w 0) ↔
      (Set.range (tailSeries (ι t) (ι ∘ f) w)).Finite := by
  let z := tailSeries (ι t) (ι ∘ f) w 0
  have ne := (map_ne_zero_iff ι ι.injective).mpr nt
  have big : 1 < ‖(ι t)⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr ne)).mpr small
  have sum : HasSum (fun j => ι (f (w j)) * ι t ^ j) z := by
    have sm := series_summable w (ι ∘ f) big
    simpa [z, tailSeries] using sm.hasSum
  constructor
  · intro alg
    obtain ⟨y, eq⟩ := laurent_descent data.bounds ι nt small w f sum data.prefixes alg
    rw [← eq] at sum
    exact finite_series_of_bounds ι nt small f w slow sum
      (laurent_tails data.bounds ι nt small w f sum data.prefixes)
  · intro fin
    have same : tailSeries (ι t) (ι ∘ f) w = tails (ι t)⁻¹ (ι ∘ f) w z :=
      tailSeries_eq (RingHom.id ℂ) ne small (ι ∘ f) w (x := z) sum
    rw [same] at fin
    have mem := field_of_finite_tails ne small (ι ∘ f) w fin
    apply mem_algebraicClosure_iff.mp
    refine IntermediateField.adjoin_le_iff.mpr ?_ mem
    rintro a (rfl | ⟨i,rfl⟩)
    · exact mem_algebraicClosure_iff.mpr
        (IsAlgebraic.algHom ι.toRatAlgHom (Algebra.IsAlgebraic.isAlgebraic t))
    · exact mem_algebraicClosure_iff.mpr
        (IsAlgebraic.algHom ι.toRatAlgHom (Algebra.IsAlgebraic.isAlgebraic (f (w i))))

/-- For each precision choose a prefix and a scalar clearing factor.
Both the factor and the cleared prefix can use new powers. The upper
and lower local bounds are required only at contracting places and may
depend on the precision. Products of a bounded number of terms 1-t^l
with l positive have this property. -/
def MovingPrefixes (F : Ultrafilter ℕ) (t : K) (u : ℕ → K) (N : ℕ → ℕ)
    (b : I → ℕ → K) : Prop :=
  ∀ B : ℕ, 1 ≤ B → ∃ (m : ℕ → ℕ) (D : ℕ → K),
    (∀ᶠ k in F, B * N k ≤ m k) ∧
    Germ.ofFun D ∈ movingRing F t N ∧
    Germ.ofFun (fun k => D k * prefixValue t u (m k)) ∈
      Submodule.span (movingRing F t N)
        (Set.range fun i => Germ.ofFun (l := (F : Filter ℕ)) (b i)) ∧
    ∀ v : AbsoluteValue K ℝ, IsPlace v → v t < 1 →
      ∃ c C : ℝ, 0 < c ∧ ∀ᶠ k in F, c ≤ v (D k) ∧ v (D k) ≤ C

omit [Fintype I] [NumberField K] in
/-- Adjoin the constant x to the list before subtracting a cleared
prefix. The new coordinate is scaled by exactly the same factor D. -/
private theorem moving_error {Ω : Type} [Field Ω] [Algebra K Ω] (R : Subalgebra K Ω)
    (b : I → Ω) {D x y : Ω} (hD : D ∈ R)
    (hy : y ∈ Submodule.span R (Set.range b)) :
    D * x - y ∈ Submodule.span R (Set.range fun i : Option I => i.elim x b) := by
  let M := Submodule.span R (Set.range fun i : Option I => i.elim x b)
  have inc : Submodule.span R (Set.range b) ≤ M := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨some i,rfl⟩
  have hx : x ∈ M := Submodule.subset_span ⟨none,rfl⟩
  exact M.sub_mem (M.smul_mem (⟨D,hD⟩ : R) hx) (inc hy)

/-- The base field here already contains the proposed value x, as in
the agreement step of the proof. The hypotheses do not fix a finite
set of exponent sequences before the precision. -/
theorem moving_prefix_tails (F : Ultrafilter ℕ) (free : (F : Filter ℕ) ≤ atTop)
    (ι : K →+* ℂ) (nt : t ≠ 0) (small : ‖ι t‖ < 1)
    (f : A → K) (w : ℕ → A) (slow : slowFactors w)
    (sum : HasSum (fun j => ι (f (w j)) * ι t ^ j) (ι x))
    (large : ∀ k, k+1 ≤ N k)
    (height : ∃ H : ℝ, 0 ≤ H ∧ ∀ i k, logHeight₁ (b i k) ≤ H * N k)
    (integral : ∃ S : Finset (FinitePlace K), ∀ i k, ∀ a ∉ S, a (b i k) ≤ 1)
    (data : MovingPrefixes F t (f ∘ w) N b) :
    (Set.range (tailSeries (ι t) (ι ∘ f) w)).Finite := by
  classical
  refine finite_series_of_bounds ι nt small f w slow sum ?_
  intro u place other
  by_contra fail
  let v := InfinitePlace.mk ι
  have big : 1 < ‖ι t⁻¹‖ := by
    rw [map_inv₀, norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr ((map_ne_zero_iff ι ι.injective).mpr nt))).mpr small
  have ub : 1 < u t⁻¹ := by
    rw [map_inv₀]
    exact (one_lt_inv₀ (u.pos_iff.mpr nt)).mpr other
  obtain ⟨C,cn,upper⟩ := original_bound ι t⁻¹ x w f big (by simpa only [map_inv₀, inv_inv] using sum)
  obtain ⟨δ,dp,J,lower⟩ := separated_tail u t⁻¹ x w f ub fail
  obtain ⟨H,hn,hb⟩ := height
  obtain ⟨S,hs⟩ := integral
  obtain ⟨S₀,h₀⟩ := word_places t x nt f
  let a (i : Option I) (k : ℕ) := i.elim x (fun j => b j k)
  refine no_moving_separation F t N free large v u place nt small other (S₀ ∪ S)
    (fun p hp => (h₀ p (fun e => hp (Finset.mem_union_left _ e))).1)
    (max (logHeight₁ x) H) (hn.trans (le_max_right _ _)) a ?_ ?_
  · intro i k
    cases i with
    | none =>
      refine ⟨?_, fun p hp => (h₀ p (fun e => hp (Finset.mem_union_left _ e))).2.1⟩
      have pos : 1 ≤ N k := (Nat.succ_pos k).trans_le (large k)
      exact (le_mul_of_one_le_right (zero_le_logHeight₁ x) (by exact_mod_cast pos)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
    | some i =>
      exact ⟨(hb i k).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)),
        fun p hp => hs i k p (fun e => hp (Finset.mem_union_right _ e))⟩
  intro B hB
  obtain ⟨m,D,late,hd,mem,localSize⟩ := data B hB
  obtain ⟨_,V,_,atV⟩ := localSize v.val (.inl ⟨v,rfl⟩) small
  obtain ⟨U,_,up,atU⟩ := localSize u place other
  let y (k : ℕ) := D k * (x - prefixValue t (f ∘ w) (m k))
  refine ⟨y,V*C,U*δ,mul_pos up dp,?_,?_⟩
  · have eq : y = D * (fun _ => x) - (fun k => D k * prefixValue t (f ∘ w) (m k)) := by
      ext k
      simp only [y, mul_sub, Pi.sub_apply, Pi.mul_apply]
    rw [eq]
    let h : (ℕ → K) →+* Germ (F : Filter ℕ) K := Germ.coeRingHom _
    change h _ ∈ _
    rw [map_sub, map_mul]
    have l := moving_error (movingRing F t N) (fun i => h (b i)) (x := h (fun _ => x)) hd mem
    have same : (fun i : Option I => i.elim (h (fun _ => x)) (fun j => h (b j))) =
        (fun i => h (a i)) := by funext i; cases i <;> rfl
    rw [same] at l
    exact l
  filter_upwards [late,atV,atU,(eventually_ge_atTop J).filter_mono free] with k high hv hu hk
  have jm : J ≤ m k := hk.trans ((Nat.le_succ k).trans ((large k).trans
    ((Nat.le_mul_of_pos_left (N k) hB).trans high)))
  unfold y
  rw [prefix_error nt, map_mul, map_mul u]
  constructor
  · rw [mul_assoc]
    refine mul_le_mul hv.2 ?_ (apply_nonneg _ _) ((apply_nonneg _ _).trans hv.2)
    rw [map_mul, map_pow, mul_comm]
    exact mul_le_mul (upper _) (pow_le_pow_of_le_one (apply_nonneg v _) small.le high)
      (pow_nonneg (apply_nonneg _ _) _) cn
  · exact mul_le_mul hu.1 (by simpa only [inv_inv] using lower (m k) jm) dp.le (apply_nonneg _ _)

#print axioms tailSeries_eq
#print axioms field_of_finite_tails
#print axioms finite_series_of_bounds
#print axioms finite_list_tail_iff
#print axioms moving_prefix_tails

end Cobham
