import Proofs.NumberTheory.ArnouxRauzy
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact equality of early Arnoux--Rauzy tails from bounds at expanding places

Given bounded tails at the places where the base expands, the recurrence
bounds all other local sizes. For an early pair agreeing for n symbols, the
original Archimedean place contributes exponential decay while all remaining
factors together cost at most a polynomial. The number-field product formula
then forces equality and the combinatorial reduction forces constant digits.

No transcendence or Subspace Theorem hypothesis is used in this file.
-/

namespace ArnouxRauzy

open NumberField Function Filter Topology

section Bounds

variable {A K : Type} [Field K]

/-- The difference of two tails whose first n letters agree is multiplied
by β^n after n steps. This identity has no division, so it works before
we know that the base is nonzero. -/
theorem matched_growth {w : ℕ → A} {f : A → K} {β : K} {T : ℕ → K}
    (step : ∀ i, T (i+1) = β * (T i - f (w i))) (n i j : ℕ)
    (matchWord : segment w i n = segment w j n) :
    T (i+n) - T (j+n) = β ^ n * (T i - T j) := by
  induction n generalizing i j with
  | zero => simp
  | succ n ih =>
    rw [segment, segment, List.cons_eq_cons] at matchWord
    rw [show i+(n+1) = i+1+n by omega, show j+(n+1) = j+1+n by omega,
      ih (i+1) (j+1) matchWord.2, step i, step j, matchWord.1, pow_succ]
    ring

variable [Fintype A] [NumberField K]

/-! ## Non-Archimedean factors -/

/-- Elements of a number field have norm above one at only finitely
many finite places. The zero case needs separate treatment, since the
support of the local norms relative to one is then the full set. -/
private theorem large_places (x : K) : {u : FinitePlace K | 1 < u x}.Finite := by
  by_cases hx : x = 0
  · simp [hx, not_lt_of_ge (zero_le_one : (0 : ℝ) ≤ 1)]
  · exact (FinitePlace.hasFiniteMulSupport hx).subset
      fun u hu => mem_mulSupport.mpr (ne_of_gt hu)

/-- The ultrametric inequality also controls a difference, since
negating a field element does not change its local norm. -/
private theorem finite_sub (u : FinitePlace K) (x y : K) : u (x-y) ≤ max (u x) (u y) := by
  rw [sub_eq_add_neg]
  simpa only [map_neg_eq_map] using u.add_le x (-y)

omit [Fintype A] in
/-- At a finite place where β has norm at most one, a common bound
for the first state and the digit norms persists at all future times. -/
private theorem finite_induction {w : ℕ → A} {f : A → K} {β : K} {T : ℕ → K}
    (step : ∀ i, T (i+1) = β * (T i - f (w i))) (u : FinitePlace K) (small : u β ≤ 1)
    (C : ℝ) (start : u (T 0) ≤ C) (letters : ∀ a, u (f a) ≤ C) :
    ∀ i, u (T i) ≤ C := by
  intro i
  induction i with
  | zero => exact start
  | succ i ih =>
    rw [step, map_mul]
    exact (mul_le_of_le_one_left (apply_nonneg _ _) small).trans
      ((finite_sub u _ _).trans (max_le ih (letters _)))

/-- The entire finite-place product for any nonzero difference is bounded
by one number D. Outside the finitely many places charging a denominator
of a digit, β, or T 0, the ultrametric bound is one. At those exceptional
places one uses the given bound precisely when the base expands. -/
theorem finite_product {w : ℕ → A} {f : A → K} {β : K} {T : ℕ → K}
    (step : ∀ i, T (i+1) = β * (T i - f (w i)))
    (finite : ∀ u : FinitePlace K, 1 < u β → ∃ C : ℝ, ∀ i, u (T i) ≤ C) :
    ∃ D : ℝ, ∀ i j, T i - T j ≠ 0 →
      (∏ᶠ u : FinitePlace K, u (T i - T j)) ≤ D := by
  classical
  -- The exceptional set is fixed before choosing either index.
  let S := {u : FinitePlace K | 1 < u β} ∪ {u : FinitePlace K | 1 < u (T 0)} ∪
    ⋃ a, {u : FinitePlace K | 1 < u (f a)}
  have sf : S.Finite :=
    ((large_places β).union (large_places (T 0))).union (Set.finite_iUnion fun a =>
      large_places (f a))
  have localBound (u : FinitePlace K) : ∃ C : ℝ, (u ∉ S → C = 1) ∧ ∀ i, u (T i) ≤ C := by
    by_cases us : u ∈ S
    · have bound : ∃ C : ℝ, ∀ i, u (T i) ≤ C := by
        by_cases exp : 1 < u β
        · exact finite u exp
        · obtain ⟨M, hM⟩ := Finite.bddAbove_range fun a => u (f a)
          exact ⟨max (u (T 0)) M, finite_induction step u (le_of_not_gt exp) _
            (le_max_left _ _) fun a => (hM (Set.mem_range_self a)).trans (le_max_right _ _)⟩
      obtain ⟨C, hc⟩ := bound
      exact ⟨C, fun bad => (bad us).elim, hc⟩
    · have small : u β ≤ 1 := le_of_not_gt fun h => us (Or.inl (Or.inl h))
      have start : u (T 0) ≤ 1 := le_of_not_gt fun h => us (Or.inl (Or.inr h))
      have letters (a : A) : u (f a) ≤ 1 :=
        le_of_not_gt fun h => us (Or.inr (Set.mem_iUnion.mpr ⟨a, h⟩))
      exact ⟨1, fun _ => rfl, finite_induction step u small 1 start letters⟩
  choose C outside bound using localBound
  have support : HasFiniteMulSupport C := by
    refine sf.subset ?_
    exact fun u hu => by_contra fun bad => (mem_mulSupport.mp hu) (outside u bad)
  refine ⟨∏ᶠ u, C u, fun i j ne => ?_⟩
  exact finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport ne)
    (fun u => apply_nonneg _ _) support
    (fun u => (finite_sub u _ _).trans (max_le (bound u i) (bound u j)))

/-! ## Archimedean factors -/

/-- Simultaneously bound every Archimedean size by C(i+1). When the
base does not expand, each step adds at most one digit bound. This
also covers the conjugates of modulus exactly one. -/
private theorem arch_growth {w : ℕ → A} {f : A → K} {β : K} {T : ℕ → K}
    (step : ∀ i, T (i+1) = β * (T i - f (w i)))
    (arch : ∀ u : InfinitePlace K, 1 < u β → ∃ C : ℝ, ∀ i, u (T i) ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : InfinitePlace K, ∀ i : ℕ, u (T i) ≤ C * (i+1 : ℝ) := by
  have localBound (u : InfinitePlace K) : ∃ C : ℝ, ∀ i : ℕ, u (T i) ≤ C * (i+1 : ℝ) := by
    by_cases exp : 1 < u β
    · obtain ⟨C, hc⟩ := arch u exp
      have pos := (apply_nonneg u _).trans (hc 0)
      exact ⟨C, fun i => (hc i).trans (le_mul_of_one_le_right pos (by simp))⟩
    obtain ⟨M, hM⟩ := Finite.bddAbove_range fun a => u (f a)
    let C := max (u (T 0)) M
    refine ⟨C, fun i => ?_⟩
    induction i with
    | zero => simp [C]
    | succ i ih =>
      have digit : u (f (w i)) ≤ C := (hM (Set.mem_range_self (w i))).trans (le_max_right _ _)
      rw [step, map_mul, Nat.cast_succ]
      calc
        _ ≤ u (T i - f (w i)) :=
          mul_le_of_le_one_left (apply_nonneg _ _) (le_of_not_gt exp)
        _ ≤ u (T i) + u (f (w i)) := map_sub_le_add u.val _ _
        _ ≤ C * (i+1 : ℝ) + C := add_le_add ih digit
        _ = _ := by ring
  choose c hc using localBound
  obtain ⟨C, upper⟩ := Finite.bddAbove_range c
  exact ⟨max 0 C, le_max_left _ _, fun u i => (hc u i).trans
    (mul_le_mul_of_nonneg_right ((upper (Set.mem_range_self u)).trans (le_max_right _ _))
      (by positivity))⟩

omit [Fintype A] in
/-- Pay for a matching block at the distinguished embedding, using an
arbitrary upper bound R for the differences. Only v needs control of
the ending pair. Thus this estimate also works for very late matches
whose values are bounded in terms of the number of distinct states. -/
theorem matched_product {w : ℕ → A} {f : A → K} {β : K} {T : ℕ → K}
    (step : ∀ i, T (i+1) = β * (T i - f (w i))) (v : InfinitePlace K) (big : 1 < v β)
    {n i j : ℕ} (matchWord : segment w i n = segment w j n) {R : ℝ}
    (diff : ∀ u : InfinitePlace K, u (T i - T j) ≤ R)
    (ending : v (T (i+n) - T (j+n)) ≤ R) :
    v β ^ n * (∏ u : InfinitePlace K, u (T i - T j) ^ u.mult) ≤
       R ^ Module.finrank ℚ K := by
  classical
  -- Unlike the other places, v pays for the entire expanding factor.
  have stronger : v β ^ n * v (T i - T j) ≤ R := by
    rw [← map_pow, ← map_mul, ← matched_growth step n i j matchWord]
    exact ending
  let weight (u : InfinitePlace K) : ℝ := if u = v then v β ^ n else 1
  have prod_weight : (∏ u, weight u) = v β ^ n := by simp [weight]
  rw [← prod_weight, ← Finset.prod_mul_distrib,
    ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀
  · intro u _
    have posWeight : 0 ≤ weight u := by
      unfold weight
      split
      · exact pow_nonneg (apply_nonneg _ _) _
      · exact zero_le_one
    exact mul_nonneg posWeight (pow_nonneg (apply_nonneg _ _) _)
  intro u _
  by_cases same : u = v
  · subst u
    simp only [weight, ite_true]
    have extra : v β ^ n ≤ (v β ^ n) ^ v.mult :=
      le_self_pow₀ (one_le_pow₀ big.le) InfinitePlace.mult_ne_zero
    refine (mul_le_mul_of_nonneg_right extra (pow_nonneg (apply_nonneg _ _) _)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg (apply_nonneg _ _) _)
      (apply_nonneg _ _)) stronger _
  · simp only [weight, ite_eq_right same, one_mul]
    exact pow_le_pow_left₀ (apply_nonneg _ _) (diff u) _

omit [Fintype A] in
/-- Charge one copy of the expanding factor at v to the Archimedean
product. Every local factor is now bounded by a power of a linear
function of n. The exponent is exactly the degree of the number field,
since complex embeddings have multiplicity two in the product formula. -/
private theorem arch_product {w : ℕ → A} {f : A → K} {β : K} {T : ℕ → K}
    (step : ∀ i, T (i+1) = β * (T i - f (w i))) (v : InfinitePlace K) (big : 1 < v β)
    {C : ℝ} (pos : 0 ≤ C)
    (bound : ∀ u : InfinitePlace K, ∀ i : ℕ, u (T i) ≤ C * (i+1 : ℝ))
    (n : ℕ) (hn : 1 ≤ n) (i j : ℕ) (hi : i ≤ 4*n) (hj : j ≤ 4*n)
    (matchWord : segment w i n = segment w j n) :
    v β ^ n * (∏ u : InfinitePlace K, u (T i - T j) ^ u.mult) ≤
       (12*C*n) ^ Module.finrank ℚ K := by
  classical
  -- Both the original starting indices and the indices after consuming
  -- the matching blocks are at most 5*n. Each individual size is ≤ 6Cn.
  have oneBound (u : InfinitePlace K) (k : ℕ) (hk : k ≤ 5*n) :
      u (T k) ≤ 6*C*n := by
    have len : (k : ℝ)+1 ≤ 6*(n : ℝ) := by exact_mod_cast (show k+1 ≤ 6*n by omega)
    calc
      _ ≤ C * (k+1 : ℝ) := bound u k
      _ ≤ C * (6*n) := mul_le_mul_of_nonneg_left len pos
      _ = _ := by ring
  have diff (u : InfinitePlace K) (p q : ℕ) (hp : p ≤ 5*n) (hq : q ≤ 5*n) :
      u (T p - T q) ≤ 12*C*n := by
    have triangle : u (T p - T q) ≤ u (T p) + u (T q) := map_sub_le_add u.val _ _
    linarith [oneBound u p hp, oneBound u q hq]
  exact matched_product step v big matchWord (fun u => diff u i j (by omega) (by omega))
    (diff v _ _ (by omega) (by omega))

/-- For a fixed ratio r > 1, the exponential eventually exceeds the
polynomial even after the finite-place constant D is included. -/
private theorem eventually_larger (r C D : ℝ) (big : 1 < r) (degree : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n ∧ (12*C*n) ^ degree * D < r ^ n := by
  have tends := (tendsto_pow_const_div_const_pow_of_one_lt degree big).const_mul
    ((12*C)^degree * D)
  rw [mul_zero] at tends
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 1, tends.eventually_lt_const zero_lt_one] with n hn lt
  refine ⟨hn, ?_⟩
  have pos : 0 < r := zero_lt_one.trans big
  apply (div_lt_one (pow_pos pos n)).mp
  rw [mul_pow]
  convert lt using 1
  ring

/-- The product formula prevents two early equal blocks from having
different tail values once their length exceeds a fixed threshold N.
The threshold is independent of the pair of starting positions. -/
theorem agreement_of_places {w : ℕ → A} {f : A → K} {β : K} {T : ℕ → K}
    (step : ∀ i, T (i+1) = β * (T i - f (w i)))
    (v : InfinitePlace K) (big : 1 < v β)
    (arch : ∀ u : InfinitePlace K, 1 < u β → ∃ C : ℝ, ∀ i, u (T i) ≤ C)
    (finite : ∀ u : FinitePlace K, 1 < u β → ∃ C : ℝ, ∀ i, u (T i) ≤ C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i ≤ 4*n, ∀ j ≤ 4*n,
      segment w i n = segment w j n → T i = T j := by
  obtain ⟨D, localProd⟩ := finite_product step finite
  obtain ⟨C, pos, localBound⟩ := arch_growth step arch
  obtain ⟨N, hN⟩ := eventually_larger (v β) C D big (Module.finrank ℚ K)
  refine ⟨N, fun n hn i hi j hj matchWord => ?_⟩
  by_contra different
  have ne := sub_ne_zero.mpr different
  obtain ⟨size, exceeds⟩ := hN n hn
  have archUpper := arch_product step v big pos localBound n size i j hi hj matchWord
  have all := mul_le_mul archUpper (localProd i j ne)
    (finprod_nonneg fun u => apply_nonneg _ _) (by positivity)
  -- Reassociate before replacing the product of absolute values by one.
  rw [mul_assoc, NumberField.prod_abs_eq_one ne, mul_one] at all
  exact exceeds.not_ge all

end Bounds

/-- For every Arnoux--Rauzy word, a nonconstant digit assignment cannot
satisfy the given local boundedness conditions at all expanding places.
The proof combines the product formula with the exact word identities.
No restriction is imposed on the gaps between directive letters. -/
theorem constant_of_places {A K : Type} [Fintype A] [DecidableEq A] [Field K] [NumberField K]
    {d w : ℕ → A} (hw : InShift d w)
    (often : ∀ b N, ∃ k ≥ N, d k = b) (f : A → K) (β : K) (T : ℕ → K)
    (step : ∀ i, T (i+1) = β * (T i - f (w i)))
    (v : InfinitePlace K) (big : 1 < v β)
    (arch : ∀ u : InfinitePlace K, 1 < u β → ∃ C : ℝ, ∀ i, u (T i) ≤ C)
    (finite : ∀ u : FinitePlace K, 1 < u β → ∃ C : ℝ, ∀ i, u (T i) ≤ C) :
    ∀ a b : A, f a = f b := by
  have ne : β ≠ 0 := InfinitePlace.pos_iff.mp (zero_lt_one.trans big)
  obtain ⟨N, agree⟩ := agreement_of_places step v big arch finite
  -- Translate the forward recurrence into the inverse-base convention
  -- used by the finite prefix maps in the substitution proof.
  refine constant_of_agreement hw often f (inv_ne_zero ne) T ?_ N agree
  intro i
  rw [step, inv_mul_cancel_left₀ ne]
  exact (add_sub_cancel _ _).symm

#print axioms matched_growth
#print axioms finite_product
#print axioms matched_product
#print axioms agreement_of_places
#print axioms constant_of_places

end ArnouxRauzy
