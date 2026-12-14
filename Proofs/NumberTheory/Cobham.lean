import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite steps in the algebraic-base Cobham argument

The manuscript in Papers/cobham.tex uses two different scales. A selected
iterate j fixes all the letter blocks. A second iterate k can subsequently
request an arbitrarily long prefix in terms of those same blocks. We check
the selection, the substitution identities, and the triangular minor used
when shifting a linear form. The number-field Subspace Theorem and the
asymptotic Diophantine argument are outside this file.
-/

namespace Cobham

open Finset

/-! ## Choosing the iterates before choosing the desired precision -/

/-- If N grows at least as fast as ρ^j, the normalized lengths N(j)/r^j
attain their minimum on every tail for 1 < r < ρ. At the minimizing j
we can demand any further number of steps k without changing j. -/
theorem scale (N : ℕ → ℕ) {r ρ : ℝ} (hr : 1 < r) (hρ : r < ρ)
    (growth : ∀ i : ℕ, ρ ^ i ≤ (N i : ℝ)) (start : ℕ) :
    ∃ j ≥ start, ∀ k : ℕ, r ^ k * N j ≤ (N (j + k) : ℝ) := by
  have rp : 0 < r := by linarith
  have ratio : 1 < ρ / r := (one_lt_div rp).mpr hρ
  -- The normalized size tends to infinity. Truncate the minimization at
  -- an index after which even the lower bound beats the starting value.
  let size (i : ℕ) : ℝ := (N i : ℝ) / r ^ i
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (size start) ratio
  have inside : start ∈ Icc start (start + b) := mem_Icc.mpr ⟨le_rfl, by omega⟩
  obtain ⟨j, hj, least⟩ := exists_min_image _ size ⟨start, inside⟩
  have lower := (mem_Icc.mp hj).1
  refine ⟨j, lower, fun k => ?_⟩
  have cmp : size j ≤ size (j + k) := by
    by_cases h : j + k ≤ start + b
    · exact least _ (mem_Icc.mpr ⟨by omega, h⟩)
    · calc
        size j ≤ size start := least _ inside
        _ ≤ (ρ / r) ^ b := hb.le
        _ ≤ (ρ / r) ^ (j + k) := pow_le_pow_right₀ ratio.le (by omega)
        _ ≤ size (j + k) := by
          rw [div_pow]
          exact div_le_div_of_nonneg_right (growth _) (by positivity)
  -- Cancel r^j only after recording that it is strictly positive.
  have cross := (div_le_div_iff₀ (pow_pos rp j) (pow_pos rp (j + k))).mp cmp
  rw [pow_add] at cross
  apply le_of_mul_le_mul_right _ (pow_pos rp j)
  exact (show r ^ k * (N j : ℝ) * r ^ j = (N j : ℝ) * (r ^ j * r ^ k) by ring).le.trans cross

section Words

variable {A : Type*}

/-- The k-th substitution on one letter. Applying this function to each
symbol and concatenating extends the substitution to a word. Empty
images are legitimate and contribute no letters. -/
def block (σ : A → List A) : ℕ → A → List A
  | 0, a => [a]
  | j + 1, a => (σ a).flatMap (block σ j)

/-- Splitting an iterate first at k and then at j gives the prefix
decomposition in the paper, with exactly the same order of the blocks. -/
theorem decompose (σ : A → List A) (p : List A) (j k : ℕ) :
    p.flatMap (block σ (j + k)) = (p.flatMap (block σ k)).flatMap (block σ j) := by
  have one (a : A) : block σ (j + k) a = (block σ k a).flatMap (block σ j) := by
    induction k generalizing a with
    | zero => simp [block]
    | succ k ih =>
      rw [Nat.add_succ, block, block, List.flatMap_assoc]
      exact List.flatMap_congr fun b _ => ih b
  rw [List.flatMap_assoc]
  exact List.flatMap_congr fun a _ => one a

/-- Every block in a concatenation is at most as long as the whole.
The chosen prefix contains every active letter, including those whose
iterates may have much slower growth than the longest block. -/
private theorem length_le_total (f : A → List A) {a : A} {p : List A} (ha : a ∈ p) :
    (f a).length ≤ (p.flatMap f).length := by
  induction p with
  | nil => simp at ha
  | cons b q ih =>
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp ha with h | h
    · subst b
      omega
    · exact (ih h).trans (Nat.le_add_left _ _)

/-- Start with a finite prefix p containing all symbols. Given a lower
bound ρ^i for the length of its i-th iterate, there are arbitrarily late
j for which every letter block has length at most n, yet a prefix of
length at least r^k n uses just the blocks specified by the k-th iterate
of p. The matrix bound giving ρ^i is explained in the paper. -/
theorem prefix_scales (σ : A → List A) (p : List A) (covers : ∀ a, a ∈ p)
    {r ρ : ℝ} (hr : 1 < r) (hρ : r < ρ)
    (growth : ∀ i : ℕ, ρ ^ i ≤ ((p.flatMap (block σ i)).length : ℝ)) (start : ℕ) :
    ∃ j ≥ start, let n := (p.flatMap (block σ j)).length
                 (∀ a, (block σ j a).length ≤ n) ∧
                 ∀ k : ℕ, r ^ k * n ≤
                   (((p.flatMap (block σ k)).flatMap (block σ j)).length : ℝ) := by
  obtain ⟨j, hj, hk⟩ := scale (fun i => (p.flatMap (block σ i)).length) hr hρ growth start
  refine ⟨j, hj, fun a => length_le_total _ (covers a), fun k => ?_⟩
  rw [← decompose]
  exact hk k

variable {K : Type*} [CommSemiring K]

/-- Read a word with weights starting at exponent zero. The digit map
may send distinct symbols to the same value. -/
def value (digit : A → K) (t : K) : List A → K
  | [] => 0
  | a :: w => digit a + t * value digit t w

/-- Appending a word shifts its starting exponent by the previous length. -/
private theorem value_append (digit : A → K) (t : K) (u v : List A) :
    value digit t (u ++ v) = value digit t u + t ^ u.length * value digit t v := by
  induction u with
  | nil => simp [value]
  | cons a u ih =>
    rw [List.cons_append, value, ih, value, List.length_cons, pow_succ]
    ring

/-- A finite linear expression in the block values b. Its coefficients
are products and sums of the length weights z. In particular, fixing
the template word fixes this expression for every choice of blocks. -/
def expression (b z : A → K) : List A → K
  | [] => 0
  | a :: w => b a + z a * expression b z w

/-- The algebraic expression for a prefix uses one entry per block
and as shift variables only the weights of the entire blocks. The index
type I can include a special entry for an initial partial block, even
when the original alphabet A has no symbol for that entry. -/
theorem expansion {I : Type*} (digit : A → K) (t : K) (blocks : I → List A) (p : List I) :
    value digit t (p.flatMap blocks) =
      expression (fun a => value digit t (blocks a)) (fun a => t ^ (blocks a).length) p := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [List.flatMap_cons, value_append, ih, expression]

end Words

/-! ## From a growing incidence eigenvalue to a fixed list of words -/

section Morphisms

variable {A K : Type*} [NormedField K]

/-- In the occurrence matrix a row is the multiset of symbols of σ a.
Summing their weights therefore expresses the eigenvector equation
directly, without choosing numbers for the symbols of the alphabet. -/
def Eigenweight (σ : A → List A) (e : A → K) (μ : K) : Prop :=
  ∀ a, ((σ a).map e).sum = μ * e a

/-- An eigenweight multiplies by μ on one substitution, so it multiplies
by μ^j on each j-th letter block. The inner induction distributes the
sum across concatenated images, including empty ones. -/
private theorem iterated_weight {σ : A → List A} {e : A → K} {μ : K}
    (eig : Eigenweight σ e μ) (j : ℕ) (a : A) :
    ((block σ j a).map e).sum = μ ^ j * e a := by
  induction j generalizing a with
  | zero => simp [block]
  | succ j ih =>
    have concat (w : List A) :
        ((w.flatMap (block σ j)).map e).sum = μ ^ j * (w.map e).sum := by
      induction w with
      | nil => simp
      | cons x w hw =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, ih, hw,
          List.map_cons, List.sum_cons, mul_add]
    rw [block, concat, eig, pow_succ, mul_assoc]

/-- At a letter with maximal nonzero weight, the norm of the block
sum gives the lower bound on N used by the scale argument. -/
theorem incidence_growth [Fintype A] {σ : A → List A} {e : A → K} {μ : K}
    (eig : Eigenweight σ e μ) (nz : ∃ a, e a ≠ 0) (p : List A)
    (covers : ∀ a, a ∈ p) (j : ℕ) :
    ‖μ‖ ^ j ≤ ((p.flatMap (block σ j)).length : ℝ) := by
  obtain ⟨b, hb⟩ := nz
  obtain ⟨a, _, largest⟩ := exists_max_image univ (fun i => ‖e i‖) ⟨b, mem_univ _⟩
  have pos : 0 < ‖e a‖ := (norm_pos_iff.mpr hb).trans_le (largest b (mem_univ b))
  -- Bound any word by its length times the largest letter norm.
  have bound (w : List A) : ‖(w.map e).sum‖ ≤ w.length * ‖e a‖ := by
    induction w with
    | nil => simp
    | cons x w ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      refine (norm_add_le _ _).trans ?_
      exact (add_le_add (largest x (mem_univ x)) ih).trans (by rw [add_mul, one_mul, add_comm])
  have main := bound (block σ j a)
  rw [iterated_weight eig, norm_mul, norm_pow] at main
  have len := length_le_total (block σ j) (covers a)
  exact (le_of_mul_le_mul_right main pos).trans (by exact_mod_cast len)

/-- A finite prefix agrees with the given stream at every position it
covers. This includes the empty prefix. -/
def Begins (w : ℕ → A) (v : List A) : Prop :=
  ∀ i : ℕ, ∀ hi : i < v.length, v[i] = w i

/-- The word is unchanged by substitution if substituted prefixes are
prefixes again and their lengths are unbounded. The second condition
will follow from the eigenvalue, so only the first one is needed here. -/
private theorem iterate_prefix {σ : A → List A} {w : ℕ → A}
    (fixed : ∀ v, Begins w v → Begins w (v.flatMap σ))
    {p : List A} (hp : Begins w p) (j : ℕ) : Begins w (p.flatMap (block σ j)) := by
  induction j with
  | zero =>
    have ident (v : List A) : v.flatMap (block σ 0) = v := by
      induction v <;> simp [block, *]
    rwa [ident]
  | succ j ih =>
    have step : block σ 1 = σ := by
      funext a
      rw [block]
      generalize σ a = v
      induction v <;> simp [block, *]
    rw [Nat.add_comm, decompose, step]
    exact fixed _ ih

/-- Formal morphic input to the concatenation lemma of the paper.
For each precision B the same template works at arbitrarily large
scales n. The blocks at each such scale are chosen once for all B.
In particular the quantifier over B follows the choice of the blocks.
No lower bound is required for a single specified block. -/
theorem morphic_prefixes [Fintype A] {σ : A → List A} {w : ℕ → A}
    (fixed : ∀ v, Begins w v → Begins w (v.flatMap σ)) (occurs : ∀ a, ∃ i, w i = a)
    {e : A → K} {μ : K} (eig : Eigenweight σ e μ)
    (nz : ∃ a, e a ≠ 0) (big : 1 < ‖μ‖) :
    ∃ template : ℕ → List A, ∀ cutoff : ℕ, ∃ n ≥ cutoff, ∃ blocks : A → List A,
      (∀ a, (blocks a).length ≤ n) ∧ ∀ B : ℕ,
      Begins w ((template B).flatMap blocks) ∧ B * n ≤ ((template B).flatMap blocks).length := by
  classical
  -- Take a prefix long enough to include one occurrence of each letter.
  choose atLetter hit using occurs
  let m := univ.sup atLetter + 1
  let p := List.ofFn (fun i : Fin m => w i)
  have hp : Begins w p := by
    intro i hi
    simp only [p, List.getElem_ofFn]
  have covers (a : A) : a ∈ p := by
    have lt : atLetter a < m := Nat.lt_succ_of_le (le_sup (mem_univ a))
    exact List.mem_ofFn.mpr ⟨⟨atLetter a, lt⟩, hit a⟩
  obtain ⟨r, hr, hρ⟩ := exists_between big
  -- The extra iteration count is a function of B alone, independent
  -- of all choices made when selecting a scale.
  choose k hk using fun B : ℕ => pow_unbounded_of_one_lt (B : ℝ) hr
  refine ⟨fun B => p.flatMap (block σ (k B)), fun cutoff => ?_⟩
  obtain ⟨start, hstart⟩ := pow_unbounded_of_one_lt (cutoff : ℝ) big
  have growth := incidence_growth eig nz p covers
  obtain ⟨j, late, sizes, enough⟩ := prefix_scales σ p covers hr hρ growth start
  have high := hstart.le.trans ((pow_le_pow_right₀ big.le late).trans (growth j))
  refine ⟨(p.flatMap (block σ j)).length, by exact_mod_cast high, block σ j,
    sizes, fun B => ⟨?_, ?_⟩⟩
  · rw [← decompose]
    exact iterate_prefix fixed hp _
  · have sufficient := (mul_le_mul_of_nonneg_right (hk B).le
      (Nat.cast_nonneg (α := ℝ) (p.flatMap (block σ j)).length)).trans (enough (k B))
    exact_mod_cast sufficient

end Morphisms

/-! ## Independence of the shifted forms

The set I indexes the shifts in the small box. Sort I by the exponents
of the shifts at one sufficiently late scale. The columns on which we
replace a coordinate form have the same labels I. All remaining columns
are indexed by J and can have arbitrary coefficients in those rows.
-/

section Shifts

variable {G E I J : Type*} [AddCommGroup G] [Field E] [LinearOrder I]

/-- If p is a least-weight exponent for a nonzero coefficient, shifting
the coefficient array by u i - p places that coefficient in column i.
The entry in column j then comes from the exponent p + u j - u i. -/
def pivotMatrix (u : I → G) (c : G → E) (p : G) : Matrix I I E :=
  Matrix.of fun i j => c (p + u j - u i)

/-- The replaced minor is triangular. Additivity lets us compare the
weights before and after the translation, even for negative exponents. -/
theorem pivot_triangular (u : I → G) (c : G → E) (p : G) (weight : G →+ ℤ)
    (ordered : StrictMono (fun i => weight (u i)))
    (least : ∀ g, c g ≠ 0 → weight p ≤ weight g) :
    (pivotMatrix u c p).IsUpperTriangular := by
  intro i j hj
  change c (p + u j - u i) = 0
  by_contra nonzero
  have bound := least _ nonzero
  rw [map_sub, map_add] at bound
  have lt : weight (u j) < weight (u i) := ordered hj
  omega

/-- The full family stays independent after replacing the selected
coordinate forms, regardless of coefficients on untouched columns.
The lower identity block is the collection of those untouched forms. -/
theorem independent_shifts [Fintype I] [Fintype J] [DecidableEq J]
    (u : I → G) (c : G → E) (p : G) (weight : G →+ ℤ)
    (ordered : StrictMono (fun i => weight (u i)))
    (least : ∀ g, c g ≠ 0 → weight p ≤ weight g) (present : c p ≠ 0)
    (other : Matrix I J E) :
    LinearIndependent E
      (Matrix.fromBlocks (pivotMatrix u c p) other 0 (1 : Matrix J J E)).row := by
  apply Matrix.linearIndependent_rows_of_det_ne_zero
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  apply (pivot_triangular u c p weight ordered least).det_ne_zero_iff.mpr
  intro i
  change c (p + u i - u i) ≠ 0
  rwa [add_sub_cancel_right]

end Shifts

/-- Sum the logarithms of all local factors. The old contribution is
bounded per coordinate, while one saving accrues per shift. The box
ratio makes the resulting bound independent of the number of shifts,
even when the requested precision changes the size of the box. -/
theorem product_estimate {I : Type*} [Fintype I] (d v : ℕ)
    (boxes : v ≤ 2 * Fintype.card I)
    (n C A L old : ℝ) (hn : 0 ≤ n) (hC : 0 ≤ C)
    (before : old ≤ d * v * C * n)
    (cost : I → ℝ) (saving : ∀ i, cost i ≤ (L - A) * n)
    (precision : 2 * d * C + L + 1 ≤ A) :
    old + ∑ i, cost i ≤ -(Fintype.card I : ℝ) * n := by
  have size : (v : ℝ) ≤ 2 * (Fintype.card I : ℝ) := by exact_mod_cast boxes
  have budget : old ≤ (d : ℝ) * (2 * (Fintype.card I : ℝ)) * C * n :=
    before.trans (by gcongr)
  have total : ∑ i, cost i ≤ (Fintype.card I : ℝ) * ((L - A) * n) := by
    simpa only [sum_const, card_univ, nsmul_eq_mul] using
      (sum_le_sum (s := univ) (fun i _ => saving i))
  -- Factor out the cardinality and the scale before using the single
  -- precision inequality. This also handles a zero scale or empty box.
  calc
    _ ≤ (d : ℝ) * (2 * (Fintype.card I : ℝ)) * C * n +
        (Fintype.card I : ℝ) * ((L - A) * n) := add_le_add budget total
    _ = (2 * d * C + L - A) * (Fintype.card I : ℝ) * n := by ring
    _ ≤ (-1 : ℝ) * (Fintype.card I : ℝ) * n := by gcongr; linarith
    _ = _ := by ring

#print axioms scale
#print axioms decompose
#print axioms prefix_scales
#print axioms expansion
#print axioms incidence_growth
#print axioms morphic_prefixes
#print axioms pivot_triangular
#print axioms independent_shifts
#print axioms product_estimate

end Cobham
