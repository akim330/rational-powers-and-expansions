import Proofs.NumberTheory.RecordFactors
import Mathlib.Order.Interval.Finset.Nat

/-!
# Two occurrences inside a finite record

This is the finite part of the quantitative argument. Look only at
starts k through k+B, far from the initial digit. A repeated block
gives an exact remainder identity and an exponentially small value
of a linear form. For integer lifts there is an additional divisibility.
Nothing here invokes a quantitative Subspace Theorem.
-/
noncomputable section
namespace CriticalArc.Records
open Cobham
open scoped Classical
variable {T k B : ℕ} {β M x : ℝ}

/-- Use B+1 candidate starts. All of their factors lie inside the
record even when the last one ends at the very last allowed index. -/
theorem match_inside (d : ℕ → ℤ) (room : k+B+k ≤ T)
    (few : (recordFactors d T k).card ≤ B) :
    ∃ i j, k ≤ i ∧ i < j ∧ j ≤ k+B ∧ Agree d i j k := by
  let I := Finset.Icc k (k+B)
  have count : (recordFactors d T k).card < I.card := by
    unfold I
    rw [Nat.card_Icc]
    omega
  have cover : Set.MapsTo (factorAt d k) (↑I) (↑(recordFactors d T k)) := by
    intro i hi
    have h := Finset.mem_Icc.mp (show i ∈ I from hi)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩
  obtain ⟨i,hi,j,hj,ne,same⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to count cover
  obtain ⟨il,ir⟩ := Finset.mem_Icc.mp hi
  obtain ⟨jl,jr⟩ := Finset.mem_Icc.mp hj
  rcases ne.lt_or_gt with h | h
  · exact ⟨i,j,il,h,jr,fun n hn => congrFun same ⟨n,hn⟩⟩
  · exact ⟨j,i,jl,h,ir,fun n hn => congrFun same.symm ⟨n,hn⟩⟩

/-- Along equal factors the subtracted digit contributions cancel.
The readout may rescale the digit, as happens for rational steering. -/
theorem propagate (d : ℕ → ℤ) (y : ℕ → ℝ) (readout : ℤ → ℝ)
    (step : ∀ n < T, y (n+1) = β*y n - readout (d n))
    {i j : ℕ} (lt : i < j) (inside : j+k ≤ T) (same : Agree d i j k) :
    y (j+k)-y (i+k) = β^k*(y j-y i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (by omega) (fun a ha => same a (by omega))
    rw [← Nat.add_assoc,← Nat.add_assoc,step (j+k) (by omega),step (i+k) (by omega),
      same k (by omega),sub_sub_sub_cancel_right,← mul_sub,prev,pow_succ',mul_assoc]

/-- The finite record has T letters and T+1 remainders, so both
endpoint errors in the matched pair enjoy the prescribed bound. -/
theorem small_form (d : ℕ → ℤ) (y G : ℕ → ℝ) (readout : ℤ → ℝ)
    (step : ∀ n < T, y (n+1) = β*y n - readout (d n))
    (expand : ∀ n ≤ T, y n = x*β^n - G n)
    (bounded : ∀ n ≤ T, |y n| ≤ M) (pos : 0 < β)
    {i j : ℕ} (lt : i < j) (inside : j+k ≤ T) (same : Agree d i j k) :
    |x*(β^j-β^i)-(G j-G i)| ≤ 2*M/β^k := by
  have e : x*(β^j-β^i)-(G j-G i) = y j-y i := by
    rw [expand j (by omega),expand i (by omega)]
    ring
  rw [e,le_div_iff₀ (pow_pos pos _),mul_comm,← abs_of_pos (pow_pos pos k),← abs_mul,
    ← propagate d y readout step lt inside same,two_mul]
  exact (abs_sub _ _).trans (add_le_add (bounded _ inside) (bounded _ (by omega)))

/-- Actual steering letters give the small form with an integral
third coordinate. Its divisibility also holds for composite q. -/
theorem steering_match {p q : ℕ} (hq : 2 ≤ q) (hp : q < p) (hc : p.Coprime q)
    (g : ℕ → ℤ) (room : k+B+k ≤ T)
    (rem : ∀ n ≤ T, |x*((p : ℝ)/q)^n - g n| ≤ M)
    (few : (recordFactors (digit p q g) T k).card ≤ B) :
    let b := (p : ℝ)/q
    ∃ i j, k ≤ i ∧ i < j ∧ j ≤ k+B ∧ q^k ∣ (g j-g i).natAbs ∧
      |x*(b^j-b^i)-((g j : ℝ)-g i)| ≤ 2*M/b^k := by
  intro b
  let y (n : ℕ) := x*b^n-g n
  have qp : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have pp : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have step (n : ℕ) (_ : n < T) :
      y (n+1) = b*y n - (digit p q g n : ℝ)/q := by
    unfold y b digit
    push_cast
    rw [pow_succ]
    field_simp
    ring
  obtain ⟨i,j,lo,lt,hi,same⟩ := match_inside _ room few
  exact ⟨i,j,lo,lt,hi,same.dvd hc,small_form (digit p q g) y (fun n => g n)
    (fun z => (z : ℝ)/q) step (fun _ _ => rfl) rem (div_pos pp qp) lt (by omega) same⟩

/-- Horner evaluation of the first n greedy digits. The recurrence
keeps every coefficient integral before evaluating at the real base. -/
def horner (β : ℝ) (d : ℕ → ℤ) : ℕ → ℝ
  | 0 => 0
  | n+1 => β * horner β d n + d n

/-- In any real base, the analogous greedy approximation is nonzero
whenever the recorded remainders have no collision. -/
theorem greedy_match (big : 1 < β) (y : ℕ → ℝ) (init : y 0 = x)
    (step : ∀ n < T, y (n+1) = β*y n - ⌊β*y n⌋)
    (bounded : ∀ n ≤ T, |y n| ≤ 1)
    (distinct : ∀ i j, i < j → j ≤ T → y i ≠ y j) (room : k+B+k ≤ T)
    (few : (recordFactors (fun n => ⌊β*y n⌋) T k).card ≤ B) :
    let G := horner β (fun n => ⌊β*y n⌋)
    ∃ i j, k ≤ i ∧ i < j ∧ j ≤ k+B ∧
      0 < |x*(β^j-β^i)-(G j-G i)| ∧ |x*(β^j-β^i)-(G j-G i)| ≤ 2/β^k := by
  intro G
  have expand (n : ℕ) (hn : n ≤ T) : y n = x*β^n-G n := by
    induction n with
    | zero => simp [init,G,horner]
    | succ n ih =>
      rw [step n hn,pow_succ]
      unfold G at ih ⊢
      rw [horner]
      linear_combination β * ih (by omega)
  obtain ⟨i,j,lo,lt,hi,same⟩ := match_inside _ room few
  refine ⟨i,j,lo,lt,hi,?_,?_⟩
  · have e : x*(β^j-β^i)-(G j-G i) = y j-y i := by
      rw [expand j (by omega),expand i (by omega)]
      ring
    rw [e]
    exact abs_pos.mpr (sub_ne_zero.mpr (distinct i j lt (by omega)).symm)
  · simpa only [mul_one] using small_form (fun n => ⌊β*y n⌋) y G (fun z => z)
      step expand bounded (by linarith) lt (by omega) same

#print axioms match_inside
#print axioms propagate
#print axioms small_form
#print axioms steering_match
#print axioms greedy_match
end CriticalArc.Records
