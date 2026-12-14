import Proofs.NumberTheory.FiniteTails

/-!
# Greedy expansions in an arbitrary real algebraic base

The input may equal one. Digits are floors of the scaled remainders
T i = β r i. Their complexity counts actual integer words, without
rounding the base or replacing it by its algebraic conjugates.
-/
noncomputable section
namespace Cobham
open Filter
open scoped Classical Topology

variable {A B : Type}

/-- Identifying letters cannot increase factor complexity. The source
alphabet may be infinite provided the actual range is finite. -/
theorem complexity_map (w : ℕ → A) (finite : (Set.range w).Finite) (f : A → B) (n : ℕ) :
    complexity (f ∘ w) n ≤ complexity w n := by
  let X := Set.range w
  let _ : Fintype X := finite.fintype
  have fin : (Set.range (factorAt w n)).Finite := by
    refine (Set.finite_range (fun p : Fin n → X => fun j => (p j).val)).subset ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨fun j => ⟨_, Set.mem_range_self (i+j.val)⟩,rfl⟩
  let g (p : Fin n → A) := f ∘ p
  have eq : factorAt (f ∘ w) n = g ∘ factorAt w n := rfl
  unfold complexity
  rw [eq,Set.range_comp]
  exact Set.ncard_image_le fin

/-- An unbounded ambient alphabet is harmless when only finitely many
symbols occur. Restriction to the actual range preserves every block. -/
theorem finite_alphabet_iff {β : ℂ} (alg : IsAlgebraic ℚ β) (big : 1 < ‖β‖)
    (w : ℕ → A) (finite : (Set.range w).Finite) (few : LowComplexity w)
    (f : A → ℂ) (hd : ∀ a, IsAlgebraic ℚ (f a)) :
    IsAlgebraic ℚ (tailSeries β⁻¹ f w 0) ↔ (Set.range (tailSeries β⁻¹ f w)).Finite := by
  let X := Set.range w
  let _ : Fintype X := finite.fintype
  let toX (a : A) : X := if h : a ∈ X then ⟨a,h⟩ else ⟨_,Set.mem_range_self 0⟩
  let u (i : ℕ) : X := ⟨_, Set.mem_range_self i⟩
  have eq : u = toX ∘ w := by
    funext i
    simp only [Function.comp_apply,toX,dite_eq_left (show w i ∈ X from Set.mem_range_self i)]
    rfl
  have h : LowComplexity u := by
    obtain ⟨C,hC⟩ := few
    refine ⟨C,fun L => ?_⟩
    obtain ⟨n,hn,hp⟩ := hC L
    exact ⟨n,hn,by rw [eq]; exact (complexity_map w finite toX n).trans hp⟩
  exact finite_tail_iff alg big u h (fun a => f a.val) (fun a => hd _)

/-- Failure of divergence to infinity gives a common integer bound
for the complexity ratios at arbitrarily large positive lengths. -/
theorem low_of_not_superlinear (w : ℕ → A)
    (h : ¬ Tendsto (fun n => (complexity w n : ℝ) / n) atTop atTop) : LowComplexity w := by
  rw [tendsto_atTop_atTop] at h
  push Not at h
  obtain ⟨r,hr⟩ := h
  obtain ⟨C,hC⟩ := exists_nat_gt r
  refine ⟨C,fun L => ?_⟩
  obtain ⟨n,hn,few⟩ := hr (L+1)
  have pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine ⟨n,by omega,?_⟩
  exact_mod_cast ((div_lt_iff₀ pos).mp (few.trans hC)).le

/-- An expanding recurrence with a bounded state sequence has that
sequence as its actual tails. This version permits an integer alphabet
indexed by all of ℤ. -/
theorem series_of_states {β : ℂ} (big : 1 < ‖β‖) (T : ℕ → ℂ) (w : ℕ → A) (f : A → ℂ)
    (step : ∀ i, T (i+1) = β * (T i - f (w i))) {M : ℝ} (bound : ∀ i, ‖T i‖ ≤ M)
    (finite : (Set.range w).Finite) : tailSeries β⁻¹ f w = T := by
  have ne : β ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans big)
  have small : ‖β⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ big
  funext i
  let a (j : ℕ) := w (i+j)
  have recT (n) : tails β f a (T i) n = T (i+n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [tails,ih,← Nat.add_assoc,step]
  obtain ⟨C,hC⟩ := (finite.image (fun x => ‖f x‖)).bddAbove
  have summable : Summable (fun j => f (a j) * β⁻¹ ^ j) := by
    apply Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg _) small).mul_left C)
    intro j
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right (hC ⟨_,Set.mem_range_self (i+j),rfl⟩) (by positivity)
  have lim : Tendsto (fun n => prefixValue β⁻¹ (f ∘ a) n) atTop (𝓝 (T i)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have decay := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (norm_nonneg _) small).mul_const M
    rw [zero_mul] at decay
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds decay
      (fun _ => norm_nonneg _) ?_
    intro n
    dsimp only
    rw [norm_sub_rev,prefix_error (inv_ne_zero ne),inv_inv,recT,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (bound _) (by positivity)
  exact tendsto_nhds_unique summable.hasSum.tendsto_sum_nat lim

/-- When the ratios fail to diverge, boundedness of the greedy
remainders identifies the scaled remainders with the actual series.
The criterion then gives finite range before using determinism. -/
theorem greedy_states {β y : ℝ} (alg : IsAlgebraic ℚ β) (big : 1 < β)
    (hy : IsAlgebraic ℚ y) (lo : 0 ≤ y) (hi : y ≤ 1)
    (r : ℕ → ℝ) (init : r 0 = y) (step : ∀ i, r (i+1) = β*r i - ⌊β*r i⌋)
    (fail : ¬ Tendsto (fun n => (complexity (fun i => ⌊β*r i⌋) n : ℝ) / n) atTop atTop) :
    (Set.range r).Finite := by
  let d (i : ℕ) := ⌊β*r i⌋
  have bp := zero_lt_one.trans big
  have rem (i : ℕ) : 0 ≤ r i ∧ r i ≤ 1 := by
    cases i with
    | zero => rw [init]; exact ⟨lo,hi⟩
    | succ i =>
      rw [step]
      exact ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  let T (i : ℕ) := β * r i
  have bounds (i) : 0 ≤ T i ∧ T i ≤ β :=
    ⟨mul_nonneg bp.le (rem i).1,mul_le_of_le_one_right bp.le (rem i).2⟩
  have fin : (Set.range d).Finite := by
    refine (Set.finite_Icc 0 ⌊β⌋).subset ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨Int.floor_nonneg.mpr (bounds i).1,Int.floor_mono (bounds i).2⟩
  have recurrence (i) : T (i+1) = β * (T i - ⌊T i⌋) := by unfold T; rw [step]
  let S (i : ℕ) := (T i : ℂ)
  have large : 1 < ‖(β : ℂ)‖ := by rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos bp]
  have eq : tailSeries (β : ℂ)⁻¹ (fun z : ℤ => (z : ℂ)) d = S := by
    refine series_of_states large S d _ ?_ (M := β) ?_ fin
    · intro i
      simp only [S,recurrence,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_intCast]
      rfl
    · intro i
      rw [show S i = (T i : ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (bounds i).1]
      exact (bounds i).2
  have ba : IsAlgebraic ℚ (β : ℂ) := alg.algHom Complex.ofRealHom.toRatAlgHom
  have ya : IsAlgebraic ℚ (y : ℂ) := hy.algHom Complex.ofRealHom.toRatAlgHom
  have iff' := finite_alphabet_iff ba large d fin (low_of_not_superlinear d fail)
    (fun z => (z : ℂ)) (fun z => mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).intCast_mem z))
  rw [eq] at iff'
  have state : (Set.range S).Finite := by
    apply iff'.mp
    simp only [S,T,init,Complex.ofReal_mul]
    exact mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).mul_mem
      (mem_algebraicClosure_iff.mpr ba) (mem_algebraicClosure_iff.mpr ya))
  have realfin : (Set.range T).Finite := by
    refine (state.image Complex.re).subset ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨_,Set.mem_range_self i,rfl⟩
  refine (realfin.image (fun z => β⁻¹*z)).subset ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨_,Set.mem_range_self i,inv_mul_cancel_left₀ bp.ne' (r i)⟩

/-- **Corollary 5.1.** The parameter r is the greedy remainder
sequence. The first digit is floor(β y), including at the start y = 1. -/
theorem greedy_dichotomy {β y : ℝ} (alg : IsAlgebraic ℚ β) (big : 1 < β)
    (hy : IsAlgebraic ℚ y) (lo : 0 ≤ y) (hi : y ≤ 1)
    (r : ℕ → ℝ) (init : r 0 = y) (step : ∀ i, r (i+1) = β*r i - ⌊β*r i⌋) :
    let d (i : ℕ) := ⌊β*r i⌋
    (∃ i p : ℕ, 0 < p ∧ ∀ k : ℕ, d (i+k+p) = d (i+k)) ∨
      Tendsto (fun n => (complexity d n : ℝ) / n) atTop atTop := by
  intro d
  refine or_iff_not_imp_right.mpr fun fail => ?_
  have fin := greedy_states alg big hy lo hi r init step fail
  exact digits_periodic_of_finite r (fun z => β*z - ⌊β*z⌋) (fun z => ⌊β*z⌋) step fin

#print axioms greedy_states

#print axioms complexity_map
#print axioms finite_alphabet_iff
#print axioms low_of_not_superlinear
#print axioms series_of_states
#print axioms greedy_dichotomy
end Cobham
