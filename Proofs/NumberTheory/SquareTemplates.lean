import Proofs.NumberTheory.CobhamConcatenations
import Mathlib.Data.Nat.Sqrt

/-!
# A quadratic-growth obstruction to literal prefix templates

The word marking the squares is 11 followed by (00)^i 1 for i ≥ 1.
Two squares near the start of a long factor have a gap too small
to be repeated later. Thus a bounded list of short templates can
spell only a bounded multiple of the scale, even if the bound on
the number of pieces is chosen after the desired precision.
-/
noncomputable section
namespace Cobham.Squares
open List Filter Asymptotics
open scoped Classical

/-- Index zero is marked, as is index one. The first two marks
form the exceptional initial seed of this depth-two word. -/
def word (n : ℕ) : Bool := decide (∃ m : ℕ, m^2 = n)

/-- Occurrence starting at the absolute position a. -/
def occurs (a : ℕ) (U : List Bool) : Prop :=
  ∀ i (hi : i < U.length), U[i] = word (a+i)

/-- Both pieces of an occurrence lie at their prescribed positions. -/
theorem split {a : ℕ} {U V : List Bool} (h : occurs a (U ++ V)) :
    occurs a U ∧ occurs (a+U.length) V := by
  constructor
  · intro i hi
    have e := h i (by rw [length_append]; omega)
    rw [getElem_append_left hi] at e
    exact e
  · intro i hi
    have e := h (U.length+i) (by rw [length_append]; omega)
    rw [getElem_append_right (by omega),← Nat.add_assoc] at e
    simpa using e

/-- A square inside one occurrence shifts to a square at the
corresponding offset in every other occurrence. -/
theorem transfer {a b : ℕ} {U : List Bool} (first : occurs a U) (next : occurs b U)
    (m : ℕ) (lo : a ≤ m^2) (hi : m^2 < a + U.length) :
    ∃ r : ℕ, r^2 = b+(m^2-a) := by
  have h : word (a+(m^2-a)) = word (b+(m^2-a)) :=
    (first _ (by omega)).symm.trans (next _ (by omega))
  rw [Nat.add_sub_of_le lo] at h
  have marked : word (m^2) = true := decide_eq_true (show ∃ r : ℕ, r^2 = m^2 from ⟨m,rfl⟩)
  exact of_decide_eq_true (h.symm.trans marked)

/-- In a prefix of length L any repeated factor is short. Starting
at a, the next two squares lie within 4√L + 4 digits. Their images
cannot both be squares because square gaps strictly increase. -/
theorem repeat_bound {a b L : ℕ} {U : List Bool} (first : occurs a U)
    (next : occurs b U) (later : a < b) (le : a ≤ L) :
    U.length ≤ 4*L.sqrt+4 := by
  by_contra! long
  let m := a.sqrt+1
  have lo : a < m^2 := Nat.lt_succ_sqrt' a
  have hi : (m+1)^2 < a+U.length := by
    unfold m
    nlinarith [Nat.sqrt_le' a, Nat.sqrt_le_sqrt le]
  have larger : m^2 ≤ (m+1)^2 := Nat.pow_le_pow_left (Nat.le_succ _) 2
  obtain ⟨u,hu⟩ := transfer first next m lo.le (larger.trans_lt hi)
  obtain ⟨v,hv⟩ := transfer first next (m+1) (lo.le.trans larger) hi
  have mlt : m < u := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have uv : u < v := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    have : m^2 < (m+1)^2 := by nlinarith
    omega
  have eq : v^2 + m^2 = u^2 + (m+1)^2 := by
    have : a ≤ (m+1)^2 := by nlinarith
    omega
  nlinarith [Nat.pow_le_pow_left uv 2]

variable {I : Type}

/-- Charge a template's last occurrence to its own length. Every
earlier occurrence is short by the square gap estimate, even when
the number of intervening templates is unbounded. -/
theorem total_bound [DecidableEq I] (U : I → List Bool) (l : List I) {a L : ℕ}
    (h : occurs a (l.flatMap U)) (size : a+(l.flatMap U).length ≤ L) :
    (l.flatMap U).length ≤ (∑ i ∈ l.toFinset, (U i).length) + l.length*(4*L.sqrt+4) := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih =>
    rw [flatMap_cons] at h size ⊢
    rw [length_append] at size ⊢
    obtain ⟨first,rest⟩ := split h
    have tail := ih rest (by omega)
    rw [length_cons,add_mul,one_mul,toFinset_cons]
    by_cases mem : i ∈ l
    · have small : (U i).length ≤ 4*L.sqrt+4 := by
        by_cases empty : (U i).length = 0
        · omega
        obtain ⟨s,r,eq⟩ := append_of_mem mem
        rw [eq,flatMap_append,flatMap_cons] at rest
        exact repeat_bound first (split (split rest).2).1 (by omega) (by omega)
      rw [Finset.insert_eq_of_mem (mem_toFinset.mpr mem)]
      omega
    · rw [Finset.sum_insert (by simpa using mem : i ∉ l.toFinset)]
      omega

/-- Even a list of C pieces whose total length is bounded by D*N
cannot gain a whole extra scale from repeated pieces once N is large.
Squaring here removes the square root without any rounding assumption. -/
theorem square_loss (N L C D : ℕ) (pos : 0 < N) (size : L ≤ D*N)
    (lost : N ≤ C*(4*L.sqrt+4)) : N ≤ 32*C^2*(D+1) := by
  have h : (4*L.sqrt+4)^2 ≤ 32*(D+1)*N := by
    nlinarith [Nat.sqrt_le' L, sq_nonneg ((L.sqrt : ℤ)-1)]
  have aux := Nat.mul_le_mul_left (C^2) h
  have n := Nat.pow_le_pow_left lost 2
  rw [mul_pow] at n
  exact Nat.le_of_mul_le_mul_right (by nlinarith : N*N ≤ 32*C^2*(D+1)*N) pos

/-- In the exact notation of the concatenation lemma, no fixed
finite family of linearly bounded words works for every precision.
Only the literal spelling hypothesis is negated here. -/
theorem no_templates [Fintype I] (N : ℕ → ℕ) (inc : StrictMono N) (pos : ∀ k, 0 < N k)
    (U : I → ℕ → List Bool)
    (short : ∀ i, (fun k => ((U i k).length : ℝ)) =O[atTop] (fun k => (N k : ℝ))) :
    ¬ (∀ B : ℕ, 1 ≤ B → ∃ C : ℕ, ∀ᶠ k in atTop, ∃ l : List I, l.length ≤ C ∧
      let V := l.flatMap (fun i => U i k)
      B*N k ≤ V.length ∧ Begins word V) := by
  classical
  intro lists
  have bound (i : I) : ∃ M : ℕ, ∀ k, (U i k).length ≤ M*N k := by
    obtain ⟨M,hM⟩ := all_scales pos (short i)
    refine ⟨M,fun k => ?_⟩
    have e := hM k
    rw [abs_of_nonneg (by positivity)] at e
    exact_mod_cast e
  choose M hM using bound
  let D := ∑ i, M i
  obtain ⟨C,late⟩ := lists (D+1) (by omega)
  obtain ⟨k,large,l,cl,fit,pre⟩ :=
    ((inc.tendsto_atTop.eventually (eventually_gt_atTop (32*C^2*(C*D+1)))).and late).exists
  let W (i : I) := U i k
  let V := l.flatMap W
  have single (i : I) : (W i).length ≤ D*N k :=
    (hM i k).trans (Nat.mul_le_mul_right _ (Finset.single_le_sum
      (f := M) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
  have rough (r : List I) : (r.flatMap W).length ≤ r.length*(D*N k) := by
    induction r with
    | nil => simp
    | cons i r ih =>
      rw [flatMap_cons,length_append,length_cons,add_mul,one_mul,add_comm (_*_)]
      exact Nat.add_le_add (single i) ih
  have size : V.length ≤ C*D*N k := by
    rw [mul_assoc]
    exact (rough l).trans (Nat.mul_le_mul_right _ cl)
  have start : occurs 0 V := by
    intro i hi
    rw [Nat.zero_add]
    exact pre _ hi
  have total := total_bound W l start (show 0+V.length ≤ V.length by omega)
  have once : (∑ i ∈ l.toFinset, (W i).length) ≤ D*N k := by
    unfold D
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum fun i _ => hM i k).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  have budget := Nat.mul_le_mul_right (4*V.length.sqrt+4) cl
  change (D+1)*N k ≤ V.length at fit
  rw [add_mul,one_mul] at fit
  change V.length ≤ _ + l.length*(4*V.length.sqrt+4) at total
  exact large.not_ge (square_loss _ _ _ _ (pos k) size (by omega))

#print axioms repeat_bound
#print axioms total_bound
#print axioms no_templates
end Cobham.Squares
