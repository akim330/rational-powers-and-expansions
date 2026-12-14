import Proofs.NumberTheory.RecordMatches

/-!
# Quantitative sampling inside finite records

For a candidate integer complexity slope B, use the geometric grid
k, kR³, kR⁶, ... with R = B+1. The second matched start is at most
R times the tested length. Its logarithmic height scale therefore
increases by at least R², which bounds interval occupancy independently
of the number of weight tuples. All estimates here are finite.
-/
noncomputable section
namespace CriticalArc.Records
open Finset
open scoped Classical

/-- The first grid length is k. Subsequent lengths are integers
without rounding errors in ratios between adjacent samples. -/
def grid (k R i : ℕ) := k * (R^3)^i

/-- The gap between two sampled starts survives the factor of R
lost by choosing an arbitrary occurrence in a pigeonhole window. -/
theorem grid_separation {k R i j u v : ℕ} (pos : 0 < R) (lt : i < j)
    (hu : u ≤ R * grid k R i) (hv : grid k R j ≤ v) : R^2 * u ≤ v := by
  calc
    R^2*u ≤ R^2*(R*grid k R i) := Nat.mul_le_mul_left _ hu
    _ = grid k R (i+1) := by unfold grid; rw [pow_succ]; ring
    _ ≤ grid k R j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) lt)
    _ ≤ v := hv

/-- All integer lifts are selected from the same record. In
particular out-of-range, padded factors cannot enter the matching. -/
theorem steering_grid {p q k R T : ℕ} {x M : ℝ} (hq : 2 ≤ q) (hp : q < p)
    (hc : p.Coprime q) (g : ℕ → ℤ) (A : Finset ℕ) (rp : 0 < R)
    (bounded : ∀ n ≤ T, |x*((p : ℝ)/q)^n-g n| ≤ M)
    (room : ∀ n ∈ A, (R+1)*grid k R n ≤ T)
    (low : ∀ n ∈ A, (recordFactors (digit p q g) T (grid k R n)).card ≤ (R-1)*grid k R n) :
    let b := (p : ℝ)/q
    ∃ i j : ℕ → ℕ,
      (∀ n ∈ A, grid k R n ≤ i n ∧ i n < j n ∧ j n ≤ R*grid k R n ∧
        q^grid k R n ∣ (g (j n)-g (i n)).natAbs ∧
        |x*(b^(j n)-b^(i n))-((g (j n) : ℝ)-g (i n))| ≤ 2*M/b^grid k R n) ∧
      ∀ r ∈ A, ∀ s ∈ A, r < s → R^2*j r ≤ j s := by
  intro b
  have h (n : ℕ) (hn : n ∈ A) : ∃ i j, grid k R n ≤ i ∧ i < j ∧ j ≤ R*grid k R n ∧
      q^grid k R n ∣ (g j-g i).natAbs ∧ |x*(b^j-b^i)-((g j : ℝ)-g i)| ≤ 2*M/b^grid k R n := by
    have eq : grid k R n + (R-1)*grid k R n = R*grid k R n := by
      rw [Nat.add_comm,← Nat.succ_mul,show (R-1).succ = R by omega]
    have size := room n hn
    rw [Nat.succ_mul] at size
    obtain ⟨i,j,hi,lt,hj,hd,hs⟩ := steering_match hq hp hc g (by rw [eq]; exact size) bounded (low n hn)
    exact ⟨i,j,hi,lt,eq ▸ hj,hd,hs⟩
  choose! i j select using h
  refine ⟨i,j,select,?_⟩
  intro r hr s hs lt
  exact grid_separation rp lt (select r hr).2.2.1
    ((select s hs).1.trans (select s hs).2.1.le)

/-- A half-open interval of multiplicative width ω contains at
most one sampled scale, including the exact boundary case. -/
theorem interval_card {A : Finset ℕ} {ω : ℝ} (w : ℕ → ℝ)
    (hω : 0 ≤ ω) (sep : ∀ r ∈ A, ∀ s ∈ A, r < s → ω*w r ≤ w s) (a : ℝ) :
    (A.filter fun i => a ≤ w i ∧ w i < ω*a).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro i hi j hj
  obtain ⟨hi,lo,up⟩ := mem_filter.mp hi
  obtain ⟨hj,lo',up'⟩ := mem_filter.mp hj
  rcases lt_trichotomy i j with lt | eq | lt
  · exact False.elim (up'.not_ge ((mul_le_mul_of_nonneg_left lo hω).trans (sep _ hi _ hj lt)))
  · exact eq
  · exact False.elim (up.not_ge ((mul_le_mul_of_nonneg_left lo' hω).trans (sep _ hj _ hi lt)))

/-- If no increasing triple occurs, only the least and greatest
elements can be present. The empty set requires no endpoints. -/
theorem two_of_no_triple (A : Finset ℕ)
    (no : ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, i < j → j < k → False) : A.card ≤ 2 := by
  rcases A.eq_empty_or_nonempty with e | h
  · simp [e]
  have sub : A ⊆ {A.min' h,A.max' h} := by
    intro j hj
    rcases (A.min'_le j hj).eq_or_lt with e | lt
    · exact mem_insert.mpr (Or.inl e.symm)
    rcases (A.le_max' j hj).eq_or_lt with e | gt
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr e))
    exact False.elim (no _ (A.min'_mem h) _ hj _ (A.max'_mem h) lt gt)
  exact (card_le_card sub).trans card_le_two

/-- Count the union of all interval and exceptional subspace hits.
The type W may be any space of labels. We only ask that no single
label contains an increasing triple of indices of A. -/
theorem cover_count {W : Type*} (A : Finset ℕ) (spaces : Finset W) (cuts : Finset ℝ)
    (hits : W → ℕ → Prop) (w : ℕ → ℝ) {ω : ℝ} (hω : 0 ≤ ω)
    (sep : ∀ r ∈ A, ∀ s ∈ A, r < s → ω*w r ≤ w s)
    (sparse : ∀ V ∈ spaces, ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A,
      i < j → j < k → hits V i → hits V j → hits V k → False)
    (cover : ∀ i ∈ A, (∃ V ∈ spaces, hits V i) ∨ ∃ a ∈ cuts, a ≤ w i ∧ w i < ω*a) :
    A.card ≤ spaces.card*2 + cuts.card := by
  let bad (V : W) := A.filter (hits V)
  let short (a : ℝ) := A.filter fun i => a ≤ w i ∧ w i < ω*a
  have union : A ⊆ spaces.biUnion bad ∪ cuts.biUnion short := by
    intro i hi
    rcases cover i hi with ⟨V,hV,h⟩ | ⟨a,ha,h⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨V,hV,mem_filter.mpr ⟨hi,h⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hi,h⟩⟩)
  have bnd (V : W) (hv : V ∈ spaces) : (bad V).card ≤ 2 := by
    apply two_of_no_triple
    intro i hi j hj k hk ij jk
    obtain ⟨hi,ui⟩ := mem_filter.mp hi
    obtain ⟨hj,uj⟩ := mem_filter.mp hj
    obtain ⟨hk,uk⟩ := mem_filter.mp hk
    exact sparse V hv i hi j hj k hk ij jk ui uj uk
  refine (card_le_card union).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · exact card_biUnion_le.trans ((sum_le_sum bnd).trans (by simp))
  · exact card_biUnion_le.trans ((sum_le_sum (fun a _ => interval_card w hω sep a)).trans (by simp))

#print axioms steering_grid
#print axioms cover_count
end CriticalArc.Records
