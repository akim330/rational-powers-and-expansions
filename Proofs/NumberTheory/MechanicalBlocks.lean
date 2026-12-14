import Proofs.NumberTheory.GreedyComplexity
import Mathlib.Order.Interval.Set.Card

/-!
# Mechanical blocks, with both endpoint conventions

For a fixed length n the n+1 cumulative integer readings are
nondecreasing as functions of phase, each with total variation one
on a unit interval. Their sum thus gives an integer label taking
at most n+2 values, sufficient for the common complexity hypothesis.
-/
noncomputable section
namespace Cobham
open scoped Classical

/-- False chooses the lower mechanical word, true the upper. -/
def reading (upper : Bool) (x : ℝ) : ℤ := if upper then ⌈x⌉ else ⌊x⌋

/-- The digit at k is the change in the rounded reading from k to k+1. -/
def rotationWord (upper : Bool) (a ρ : ℝ) (k : ℕ) : ℤ :=
  reading upper (ρ + (k+1 : ℕ)*a) - reading upper (ρ + k*a)

/-- Both rounding functions are monotone. -/
theorem reading_mono (b) : Monotone (reading b) := by
  cases b
  · exact Int.floor_mono
  · exact Int.ceil_mono

/-- Integer phase changes cancel between consecutive readings. -/
theorem reading_shift (b) (x : ℝ) (z : ℤ) : reading b (x+z) = reading b x + z := by
  cases b
  · exact Int.floor_add_intCast x z
  · exact Int.ceil_add_intCast x z

/-- Changing the phase by one increments the reading by exactly one. -/
theorem reading_one (b) (x : ℝ) : reading b (x+1) = reading b x + 1 := by
  simpa using reading_shift b x 1

/-- Translating a mechanical word shifts the phase by j*a modulo one.
The representative x may be negative. -/
theorem rotation_shift (b) (a ρ x : ℝ) (j : ℕ) (eq : ∃ z : ℤ, j*a = x+z) (k : ℕ) :
    rotationWord b a ρ (j+k) = reading b (ρ + x + (k+1 : ℕ)*a) -
      reading b (ρ + x + k*a) := by
  obtain ⟨z,hz⟩ := eq
  have align (l : ℕ) : ρ + (j+l : ℕ)*a = ρ + x + l*a + z := by
    push_cast
    rw [add_mul,hz]
    ring
  rw [rotationWord, Nat.add_assoc, align,align,reading_shift,reading_shift,
    add_sub_add_right_eq_sub]

/-- On the open slope interval (0,1) both conventions give binary
digits. The endpoints are allowed in this elementary bound. -/
theorem binary_readings (b) {a : ℝ} (ρ : ℝ) (lo : 0 ≤ a) (hi : a ≤ 1) (k : ℕ) :
    rotationWord b a ρ k ∈ Set.Icc (0 : ℤ) 1 := by
  have l := reading_mono b (show ρ+k*a ≤ ρ+(k+1 : ℕ)*a by push_cast; linarith)
  have h := reading_mono b (show ρ+(k+1 : ℕ)*a ≤ ρ+k*a+1 by push_cast; linarith)
  rw [reading_one] at h
  rw [rotationWord,Set.mem_Icc]
  omega

/-- Sum the n+1 cumulative readings, using the fractional part of the
phase. Equal sums imply equal readings, since all coordinates vary in
the same direction. -/
theorem rotation_complexity (b : Bool) (a ρ : ℝ) (n : ℕ) :
    complexity (rotationWord b a ρ) n ≤ n+2 := by
  let D (x : ℝ) (k : ℕ) := reading b (ρ+x+k*a)
  let label (x : ℝ) := ∑ k ∈ Finset.range (n+1), D x k
  have mono {x y : ℝ} (xy : x ≤ y) (k) : D x k ≤ D y k :=
    reading_mono b (by linarith)
  have inc : Monotone label := fun _ _ h => Finset.sum_le_sum fun k _ => mono h k
  have width : label 1 = label 0 + (n+1 : ℕ) := by
    have eq (k) : D 1 k = D 0 k + 1 := by
      unfold D
      rw [show ρ+1+k*a=ρ+0+k*a+1 by ring,reading_one]
    simp [label,eq,Finset.sum_add_distrib]
  have determine {x y : ℝ} (xy : x ≤ y) (h : label x = label y) (k : ℕ) (hk : k ≤ n) :
      D x k = D y k := by
    by_contra ne
    exact (show label x < label y from Finset.sum_lt_sum (fun j _ => mono xy j)
      ⟨k,Finset.mem_range.mpr (by omega),lt_of_le_of_ne (mono xy k) ne⟩).ne h
  let u := rotationWord b a ρ
  let x (j : ℕ) := Int.fract ((j : ℝ)*a)
  have word (j k : ℕ) : u (j+k) = D (x j) (k+1) - D (x j) k :=
    rotation_shift b a ρ (x j) j ⟨⌊j*a⌋,(Int.fract_add_floor _).symm⟩ k
  have same (i j) (h : label (x i) = label (x j)) : factorAt u n i = factorAt u n j := by
    have eq (k) (hk : k ≤ n) : D (x i) k = D (x j) k := by
      rcases le_total (x i) (x j) with le|le
      · exact determine le h k hk
      · exact (determine le h.symm k hk).symm
    exact factor_eq_iff.mpr fun k hk => by
      rw [word,word,eq (k+1) hk,eq k hk.le]
  let X := Set.range (factorAt u n)
  have rep (p : X) : ∃ i, factorAt u n i = p.val := p.property
  choose index hi using rep
  let g (p : X) := label (x (index p))
  have inj : Function.Injective g := by
    intro p q e
    exact Subtype.ext ((hi p).symm.trans ((same _ _ e).trans (hi q)))
  have sub : Set.range g ⊆ Set.Icc (label 0) (label 1) := by
    rintro _ ⟨p,rfl⟩
    exact ⟨inc (Int.fract_nonneg _),inc (Int.fract_lt_one _).le⟩
  have count := Set.ncard_le_ncard sub
  rw [Set.ncard_range_of_injective inj,Nat.card_coe_set_eq,width,
    Set.ncard_Icc,Int.card_Icc] at count
  change X.ncard ≤ n+2
  omega

#print axioms reading_mono
#print axioms reading_shift
#print axioms reading_one
#print axioms rotation_shift
#print axioms binary_readings
#print axioms rotation_complexity
end Cobham
