import Proofs.NumberTheory.CobhamTransfer
import Mathlib.NumberTheory.Height.NumberField

/-!
# Turning an expanding tail into finite number-field inequalities

A failure of the agreement principle in the two applications gives
`Cobham.Disagreement`. This file discards the infinite word. It produces
a fixed pair of contracting places and bounded-height coordinates
working simultaneously at arbitrary requested precisions. The final
exclusion of those finite data is the Subspace Theorem argument.
-/

noncomputable section
namespace Cobham
open NumberField Height

variable {A K : Type} [Field K]

/-- Removing an actual prefix in the field leaves precisely the
scaled algebraic tail. The statement uses no infinite sums. -/
theorem residual (β x : K) (ne : β ≠ 0) (w : ℕ → A) (f : A → K)
    (p : List A) (first : Begins w p) :
    x - value f β⁻¹ p = β⁻¹ ^ p.length * tails β f w x p.length := by
  -- Prove the same identity at an arbitrary offset so that the
  -- induction can remove the leading letter at every step.
  suffices ∀ i : ℕ, (∀ j (hj : j < p.length), p[j] = w (i + j)) →
      tails β f w x i - value f β⁻¹ p =
        β⁻¹ ^ p.length * tails β f w x (i + p.length) by
    simpa [tails] using this 0 (by simpa [Begins] using first)
  clear first
  induction p with
  | nil => simp [value]
  | cons a p ih =>
    intro i read
    have head : a = w i := read 0 (by simp)
    have next := ih (i+1) (fun j hj => by
      rw [show i+1+j = i+(j+1) by omega]
      exact read (j+1) (by simp [hj]))
    have one : tails β f w x i - f a = β⁻¹ * tails β f w x (i+1) := by
      rw [head, tails, inv_mul_cancel_left₀ ne]
    rw [List.length_cons, value, ← sub_sub, one, ← mul_sub, next, pow_succ',
      show i+1+p.length = i+(p.length+1) by omega, mul_assoc]

/-- The normalized tails at the original embedding are genuine sums
of shifted series. This is essential because the other absolute
values need not be continuous for that embedding. -/
private theorem embedded_tails [Fintype A] (ι : K →+* ℂ) (β x : K)
    (w : ℕ → A) (f : A → K) (large : 1 < ‖ι β‖)
    (sum : HasSum (fun j => ι (f (w j)) * (ι β)⁻¹ ^ j) (ι x)) (i : ℕ) :
    ι (tails β f w x i) = ∑' j : ℕ, ι (f (w (i+j))) * (ι β)⁻¹ ^ j := by
  have ne : ι β ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans large)
  induction i with
  | zero => simpa [tails] using sum.tsum_eq.symm
  | succ i ih =>
    have sm := series_summable (fun j => w (i+j)) (fun a => ι (f a)) large
    have expand : (∑' j : ℕ, ι (f (w (i+j))) * (ι β)⁻¹ ^ j) =
        ι (f (w i)) + (ι β)⁻¹ * ∑' j : ℕ, ι (f (w (i+1+j))) * (ι β)⁻¹ ^ j := by
      rw [sm.tsum_eq_zero_add, ← tsum_mul_left]
      simp only [Nat.add_zero, pow_zero, mul_one]
      congr 1
      apply tsum_congr
      intro j
      rw [pow_succ, show i+(j+1) = i+1+j by omega]
      ring
    rw [tails, map_mul, map_sub, ih, expand, add_sub_cancel_left, mul_inv_cancel_left₀ ne]

/-- A single geometric bound controls every shifted sum at the original
absolute value. The constant is fixed before any block is chosen. -/
theorem original_bound [Fintype A] (ι : K →+* ℂ) (β x : K) (w : ℕ → A)
    (f : A → K) (large : 1 < ‖ι β‖)
    (sum : HasSum (fun j => ι (f (w j)) * (ι β)⁻¹ ^ j) (ι x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖ι (tails β f w x i)‖ ≤ C := by
  obtain ⟨M, digits⟩ := Finite.bddAbove_range (fun a => ‖ι (f a)‖)
  have small : ‖(ι β)⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ large
  let g := hasSum_geometric_of_lt_one (norm_nonneg _) small
  refine ⟨max 0 (M * (1-‖(ι β)⁻¹‖)⁻¹), le_max_left _ _, fun i => ?_⟩
  rw [embedded_tails ι β x w f large sum]
  apply le_trans _ (le_max_right _ _)
  apply tsum_of_norm_bounded (g.mul_left M)
  intro j
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (digits (Set.mem_range_self _)) (by positivity)

/-- At a place where the normalized tails escape every bound, the
unscaled residual stays away from zero after a fixed cutoff. Subtract
the geometric digit allowance D and then the adjusted tail norm grows
by at least the factor v β. The proof works at finite places too. -/
theorem separated_tail [Fintype A] (v : AbsoluteValue K ℝ) (β x : K)
    (w : ℕ → A) (f : A → K) (big : 1 < v β)
    (unbounded : ¬ ∃ C : ℝ, ∀ i, v (tails β f w x i) ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ J : ℕ, ∀ i ≥ J, δ ≤ v (β⁻¹ ^ i * tails β f w x i) := by
  let r := v β
  have rp : 0 < r := zero_lt_one.trans big
  obtain ⟨M, digits⟩ := Finite.bddAbove_range (fun a => v (f a))
  have mn : 0 ≤ M := (v.nonneg _).trans (digits (Set.mem_range_self (w 0)))
  -- D is chosen so r * (D - M) = D.
  let D := r * M / (r-1)
  have pos : 0 < r-1 := sub_pos.mpr big
  have dn : 0 ≤ D := by unfold D; positivity
  have balance : (r-1) * D = r * M := mul_div_cancel₀ _ pos.ne'
  let t := tails β f w x
  have step (i : ℕ) : r * (v (t i) - D) ≤ v (t (i+1)) - D := by
    have diff : v (t i) ≤ v (t i - f (w i)) + M := by
      simpa only [sub_add_cancel] using
        (map_add_le_add v (t i - f (w i)) (f (w i))).trans
          (add_le_add le_rfl (digits (Set.mem_range_self (w i))))
    change _ ≤ v (β * (t i - f (w i))) - D
    rw [map_mul]
    change _ ≤ r * _ - D
    linarith [mul_le_mul_of_nonneg_left diff rp.le]
  push Not at unbounded
  obtain ⟨J, escape⟩ := unbounded (D+1)
  refine ⟨(r⁻¹)^J, by positivity, J, fun i hi => ?_⟩
  have growing : (r⁻¹)^J ≤ (r⁻¹)^i * (v (t i) - D) := by
    induction i, hi using Nat.le_induction with
    | base =>
      have start : D + 1 < v (t J) := escape
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    | succ k _ ih =>
      refine ih.trans ?_
      rw [pow_succ, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← div_eq_inv_mul, le_div_iff₀ rp, mul_comm]
      exact step k
  rw [map_mul, map_pow, map_inv₀]
  exact growing.trans (mul_le_mul_of_nonneg_left (sub_le_self _ dn) (by positivity))

section Coordinates
variable [NumberField K] [Fintype A]

/-- Finite word values have logarithmic height at most a constant
times their length, by Horner evaluation. The field degree is already
included in Mathlib's relative logarithmic height. -/
theorem word_height (t : K) (f : A → K) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ p : List A, logHeight₁ (value f t p) ≤ H * p.length := by
  obtain ⟨M, bound⟩ := Finite.bddAbove_range (fun a => logHeight₁ (f a))
  let H := max 0 ((totalWeight K : ℝ) * Real.log 2 + M + logHeight₁ t)
  refine ⟨H, le_max_left _ _, fun p => ?_⟩
  induction p with
  | nil => simp [value]
  | cons a p ih =>
    rw [value, List.length_cons, Nat.cast_succ]
    refine (logHeight₁_add_le _ _).trans ?_
    have lower : (totalWeight K : ℝ) * Real.log 2 + M + logHeight₁ t ≤ H := le_max_right _ _
    linarith [logHeight₁_mul_le t (value f t p), bound (Set.mem_range_self a)]

/-- The set of prime denominators is fixed independently of the words.
We enlarge it to include the nonunit primes of the base so negative
shifts are also integral outside this set. -/
theorem word_places (t x : K) (nt : t ≠ 0) (f : A → K) :
    ∃ S : Finset (FinitePlace K), ∀ u ∉ S, u t = 1 ∧ u x ≤ 1 ∧
      ∀ p : List A, u (value f t p) ≤ 1 := by
  classical
  have exceptional (y : K) : {u : FinitePlace K | 1 < u y}.Finite := by
    by_cases hy : y = 0
    · simp [hy, not_lt_of_ge (zero_le_one : (0 : ℝ) ≤ 1)]
    · exact (FinitePlace.hasFiniteMulSupport hy).subset
        (fun u hu => Function.mem_mulSupport.mpr (ne_of_gt hu))
  let S := Function.mulSupport (fun u : FinitePlace K => u t) ∪ {u : FinitePlace K | 1 < u x} ∪
      ⋃ a, {u : FinitePlace K | 1 < u (f a)}
  have fs : S.Finite := ((FinitePlace.hasFiniteMulSupport nt).union
    (exceptional x)).union (Set.finite_iUnion fun a => exceptional (f a))
  refine ⟨fs.toFinset, fun u hu => ?_⟩
  have out : u ∉ S := fun h => hu (fs.mem_toFinset.mpr h)
  have unit : u t = 1 := by
    by_contra ne
    exact out (Or.inl (Or.inl (Function.mem_mulSupport.mpr ne)))
  refine ⟨unit, le_of_not_gt (fun h => out (Or.inl (Or.inr h))), fun p => ?_⟩
  induction p with
  | nil => simp [value]
  | cons a p ih =>
    have small : u (f a) ≤ 1 := le_of_not_gt fun h => out (Or.inr (Set.mem_iUnion.mpr ⟨a,h⟩))
    rw [value]
    refine (u.add_le _ _).trans (max_le small ?_)
    rwa [map_mul, unit, one_mul]

end Coordinates

/-- A counterexample formulated using only a bounded number of
coordinates and finite sums in K. The infinite stream and the
recurrence no longer appear. For each B the words l range over
a fixed finite collection because I and the bound cost B are fixed.
The common nonzero t contracts at both places, even when the second
place is finite. The algebraic exclusion of this configuration is
the precise remaining goal, not an assumption in any proof here. -/
inductive SeparatedPrefixes : Prop where
  | witness {K I : Type} [Field K] [NumberField K] [Fintype I]
      (v : InfinitePlace K) (u : AbsoluteValue K ℝ)
      (place : (∃ a : InfinitePlace K, u = a.val) ∨ (∃ b : FinitePlace K, u = b.val))
      (t x : K) (nt : t ≠ 0) (small : v t < 1) (other : u t < 1)
      (S : Finset (FinitePlace K)) (units : ∀ a ∉ S, a t = 1 ∧ a x ≤ 1)
      (C H δ : ℝ) (cn : 0 ≤ C) (hn : 0 ≤ H) (dp : 0 < δ) (cost : ℕ → ℕ)
      (data : ∀ cutoff : ℕ, ∃ n ≥ cutoff, ∃ (b : I → K) (e : I → ℕ),
        (∀ i, e i ≤ n ∧ logHeight₁ (b i) ≤ H * n ∧ ∀ a ∉ S, a (b i) ≤ 1) ∧
        ∀ B : ℕ, 1 ≤ B → B ≤ n → ∃ l : List I, l.length ≤ cost B ∧
          let y := x - expression b (fun i => t ^ e i) l
          v y ≤ C * (v t) ^ (B*n) ∧ δ ≤ u y) :
      SeparatedPrefixes

/-- Choose the place of disagreement and retain the same lower bound
for all long words. At each scale all coordinates and lengths are fixed
before B, so the resulting assertion is uniform in the requested depth. -/
theorem separation (bad : Disagreement) : SeparatedPrefixes := by
  classical
  cases bad with
  | @witness K A I field nf fa fi ι β x f w present large sum failure =>
    -- Negating boundedness yields one place at which every proposed
    -- bound fails. Keep its type to certify it is a number-field place.
    have choosePlace : ∃ u : AbsoluteValue K ℝ,
        ((∃ a : InfinitePlace K, u = a.val) ∨ (∃ b : FinitePlace K, u = b.val)) ∧
        1 < u β ∧ ¬ ∃ M : ℝ, ∀ i, u (tails β f w x i) ≤ M := by
      by_contra no
      exact failure ⟨fun v hv => by_contra fun h => no ⟨v.val, .inl ⟨v, rfl⟩, hv, h⟩,
        fun v hv => by_contra fun h => no ⟨v.val, .inr ⟨v, rfl⟩, hv, h⟩⟩
    obtain ⟨u, hu, ub, escape⟩ := choosePlace
    let v := InfinitePlace.mk ι
    have vb : 1 < v β := large
    have ne : β ≠ 0 := u.pos_iff.mp (zero_lt_one.trans ub)
    have small : v β⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ vb
    have other : u β⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ ub
    obtain ⟨δ, dp, J, lower⟩ := separated_tail u β x w f ub escape
    obtain ⟨C, cn, upper⟩ := original_bound ι β x w f large sum
    obtain ⟨H, hn, heights⟩ := word_height β⁻¹ f
    obtain ⟨S, outside⟩ := word_places β⁻¹ x (inv_ne_zero ne) f
    obtain ⟨cost, ready⟩ := present
    refine SeparatedPrefixes.witness (I := I) v u hu β⁻¹ x (inv_ne_zero ne) small other
      S (fun a ha => ⟨(outside a ha).1, (outside a ha).2.1⟩) C H δ cn hn dp cost ?_
    intro cutoff
    obtain ⟨n, size, blocks, short, templates⟩ := ready (max cutoff J)
    refine ⟨n, (le_max_left _ _).trans size, fun i => value f β⁻¹ (blocks i),
      fun i => (blocks i).length, ?_, ?_⟩
    · intro i
      refine ⟨short i, (heights _).trans ?_, fun a ha => (outside a ha).2.2 _⟩
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast short i) hn
    intro B pos fits
    obtain ⟨l, costBound, enough, first⟩ := templates B fits
    refine ⟨l, costBound, ?_⟩
    -- Convert the template into a prefix once, then use the same
    -- residual identity at both places with their different estimates.
    dsimp only
    rw [← expansion, residual β x ne w f _ first]
    constructor
    · rw [map_mul, map_pow, mul_comm]
      exact mul_le_mul (upper _) (pow_le_pow_of_le_one (apply_nonneg v _) small.le enough)
        (pow_nonneg (apply_nonneg v _) _) cn
    · apply lower
      exact ((le_max_right _ _).trans size).trans
        ((Nat.le_mul_of_pos_left n pos).trans enough)

#print axioms residual
#print axioms original_bound
#print axioms separated_tail
#print axioms word_height
#print axioms word_places
#print axioms separation

end Cobham
