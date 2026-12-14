import Proofs.NumberTheory.MechanicalJump
import Proofs.NumberTheory.WeightedTails

/-!
# Algebraic linear independence for different Sturmian slopes

Use the mechanical definition, allowing either floor or ceiling at
each slope and an arbitrary real intercept. The stronger pairwise
hypothesis suffices. We also state the jointly independent case.
-/
noncomputable section
namespace Cobham
open scoped Classical
variable {I : Type} [Fintype I] {a : I → ℝ} {β : ℂ}

/-- One pair of shifts which agree on the first n letters, then
differ by (+1,-1) in component i, then agree on d further letters. -/
theorem isolated_pair (sep : SeparateSlopes a) (b : I → Bool) (ρ : I → ℝ)
    (i : I) (n d : ℕ) :
    let w (j : I) := rotationWord (b j) (a j) (ρ j)
    ∃ p q : ℕ,
      sliceWord (parallel w) p n = sliceWord (parallel w) q n ∧
      (∀ j, w j (p+n) - w j (q+n) = if j=i then 1 else 0) ∧
      (∀ j, w j (p+n+1) - w j (q+n+1) = if j=i then -1 else 0) ∧
      sliceWord (parallel w) (p+n+2) d = sliceWord (parallel w) (q+n+2) d := by
  intro w
  obtain ⟨p,q,h⟩ := isolated_digits sep b ρ i (n+1) (n+2+d)
  refine ⟨p,q,segment_of_factor (factor_eq_iff.mpr ?_),?_,?_,
    segment_of_factor (factor_eq_iff.mpr ?_)⟩
  · intro k hk
    funext j
    apply sub_eq_zero.mp
    simpa only [show k+1 ≠ n+1 by omega,show k ≠ n+1 by omega,and_false,
      ite_false,sub_zero,parallel,w] using h j k (by omega)
  · intro j
    simpa [w] using h j n (by omega)
  · intro j
    rw [Nat.add_assoc p,Nat.add_assoc q]
    by_cases e : j = i <;> simpa [e,w] using h j (n+1) (by omega)
  · intro k hk
    funext j
    change w j (p+n+2+k) = w j (q+n+2+k)
    rw [show p+n+2+k = p+(n+2+k) by omega,show q+n+2+k = q+(n+2+k) by omega]
    apply sub_eq_zero.mp
    simpa only [show n+2+k+1 ≠ n+1 by omega,show n+2+k ≠ n+1 by omega,and_false,
      ite_false,sub_zero,parallel,w] using h j (n+2+k) (by omega)

/-- Weighted difference when exactly one coordinate changes. -/
theorem one_change (c : I → ℂ) (i : I) (x y : I → ℤ) (e : ℤ)
    (same : ∀ j, x j - y j = if j=i then e else 0) :
    (∑ j, c j * x j) - (∑ j, c j * y j) = c i * e := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub,← Int.cast_sub,same]
  simp

/-- Finite range first forces equality at the initial match. The two
exceptional digits then create a state difference β(1-β)cᵢ. An
arbitrarily long following match multiplies it by an unbounded power,
which contradicts finite range unless cᵢ is zero. -/
theorem zero_coeff_of_states (sep : SeparateSlopes a) (b : I → Bool) (ρ : I → ℝ)
    (big : 1 < ‖β‖) (c : I → ℂ) (T : ℕ → ℂ) (fin : (Set.range T).Finite)
    (step : ∀ k, T (k+1) = β * (T k -
      ∑ j, c j * (rotationWord (b j) (a j) (ρ j) k : ℂ))) (i : I) : c i = 0 := by
  let w (j : I) := rotationWord (b j) (a j) (ρ j)
  let W := parallel w
  let g (x : I → ℤ) := ∑ j, c j * x j
  have recT : ∀ k, T (k+1) = β * (T k - g (W k)) := step
  obtain ⟨n,det⟩ := determined_of_finite big recT fin
  obtain ⟨M,bound⟩ := (fin.image (fun z => ‖z‖)).bddAbove
  have bounded (k) : ‖T k‖ ≤ M := bound ⟨_,Set.mem_range_self k,rfl⟩
  by_contra ne
  have nz := norm_pos_iff.mp (zero_lt_one.trans big)
  have diff : 1 - β ≠ 0 := sub_ne_zero.mpr (by
    intro h
    rw [← h,norm_one] at big
    exact lt_irrefl _ big)
  have pos := norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero nz diff) ne)
  obtain ⟨d,large⟩ := pow_unbounded_of_one_lt ((M+M)/‖β*(1-β)*c i‖) big
  obtain ⟨p,q,first,plus,minus,last⟩ := isolated_pair sep b ρ i n d
  have rise : g (W (p+n)) - g (W (q+n)) = c i := by
    simpa using one_change c i (W (p+n)) (W (q+n)) 1 plus
  have fall : g (W (p+n+1)) - g (W (q+n+1)) = -c i := by
    simpa using one_change c i (W (p+n+1)) (W (q+n+1)) (-1) minus
  -- Shift equality through the entire initial matching segment.
  have matchEnd : T (p+n) = T (q+n) := by
    apply sub_eq_zero.mp
    rw [ArnouxRauzy.matched_growth recT n p q first,det p q first,sub_self,mul_zero]
  have e : T (p+n+2) - T (q+n+2) = β*(1-β)*c i := by
    rw [recT (p+n+1),recT (q+n+1),recT (p+n),recT (q+n),matchEnd]
    linear_combination -β^2 * rise - β * fall
  have h := (norm_sub_le (T (p+n+2+d)) (T (q+n+2+d))).trans
    (add_le_add (bounded _) (bounded _))
  rw [ArnouxRauzy.matched_growth recT d (p+n+2) (q+n+2) last,e,norm_mul,norm_pow] at h
  exact h.not_gt ((div_lt_iff₀ pos).mp large)


/-- The digit series as a complex value with leading exponent zero. -/
def slopeValue (β : ℂ) (a ρ : ℝ) (b : Bool) :=
  tailSeries β⁻¹ (fun z : ℤ => (z : ℂ)) (rotationWord b a ρ) 0

/-- No nonzero algebraic coefficient vector can give an algebraic sum.
All components have complexity bounded by n+2 at the same lengths. -/
theorem sturmian_coefficients (sep : SeparateSlopes a) (domain : ∀ i, a i ∈ Set.Ioo (0:ℝ) 1)
    (b : I → Bool) (ρ : I → ℝ) (alg : IsAlgebraic ℚ β) (big : 1 < ‖β‖)
    (c : I → ℂ) (hc : ∀ i, IsAlgebraic ℚ (c i))
    (sum : IsAlgebraic ℚ (∑ i, c i * slopeValue β (a i) (ρ i) (b i))) :
    ∀ i, c i = 0 := by
  let w (i : I) := rotationWord (b i) (a i) (ρ i)
  let f (_ : I) (z : ℤ) := (z : ℂ)
  have fin (i) : (Set.range (w i)).Finite :=
    (Set.finite_Icc (0:ℤ) 1).subset (Set.range_subset_iff.mpr
      (binary_readings (b i) (ρ i) (domain i).1.le (domain i).2.le))
  have few : CommonLinear w :=
    ⟨3,fun L => ⟨L+1,by omega,fun i => (rotation_complexity (b i) (a i) (ρ i) _).trans
      (by omega)⟩⟩
  have hd (i z) : IsAlgebraic ℚ (f i z) :=
    mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).intCast_mem z)
  have finite := (weighted_tail_iff alg big w fin few f hd c hc).mp sum
  exact zero_coeff_of_states sep b ρ big c _ finite (weighted_step big w fin f c)

/-- **Corollary 6.1.** Linear independence over the algebraic numbers,
with the constant 1 explicitly included. Endpoint conventions can
vary independently with the slopes. -/
theorem sturmian_pairwise (sep : SeparateSlopes a) (domain : ∀ i, a i ∈ Set.Ioo (0:ℝ) 1)
    (b : I → Bool) (ρ : I → ℝ) (alg : IsAlgebraic ℚ β) (big : 1 < ‖β‖) :
    LinearIndependent (algebraicClosure ℚ ℂ) (fun j : Option I =>
      j.elim (1:ℂ) (fun i => slopeValue β (a i) (ρ i) (b i))) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g rel
  let c (i : I) := (g (some i) : ℂ)
  have hc (i) : IsAlgebraic ℚ (c i) := mem_algebraicClosure_iff.mp (g (some i)).property
  rw [Fintype.sum_option] at rel
  have zero : (g none : ℂ) + ∑ i, c i * slopeValue β (a i) (ρ i) (b i) = 0 := by
    simp only [Option.elim_none,Option.elim_some,Algebra.smul_def,mul_one] at rel
    exact rel
  have sum : IsAlgebraic ℚ (∑ i, c i * slopeValue β (a i) (ρ i) (b i)) := by
    rw [eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact zero :
      (∑ i, c i * slopeValue β (a i) (ρ i) (b i)) + (g none : ℂ) = 0)]
    exact mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).neg_mem (g none).property)
  have vanish := sturmian_coefficients sep domain b ρ alg big c hc sum
  rintro (_ | i)
  · apply Subtype.ext
    simp only [vanish,zero_mul,Finset.sum_const_zero,add_zero] at zero
    exact zero
  · exact Subtype.ext (vanish i)

/-- The requested joint independence version, including arbitrary
intercepts and either mechanical convention. -/
theorem sturmian_independence
    (joint : LinearIndependent ℚ (fun i : Option I => i.elim (1:ℝ) a))
    (domain : ∀ i, a i ∈ Set.Ioo (0:ℝ) 1) (b : I → Bool) (ρ : I → ℝ)
    (alg : IsAlgebraic ℚ β) (big : 1 < ‖β‖) :
    LinearIndependent (algebraicClosure ℚ ℂ) (fun j : Option I =>
      j.elim (1:ℂ) (fun i => slopeValue β (a i) (ρ i) (b i))) :=
  sturmian_pairwise (separate_of_joint joint) domain b ρ alg big

#print axioms isolated_pair
#print axioms one_change
#print axioms zero_coeff_of_states
#print axioms sturmian_coefficients
#print axioms sturmian_pairwise
#print axioms sturmian_independence
end Cobham
