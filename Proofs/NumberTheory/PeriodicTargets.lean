import Proofs.NumberTheory.PeriodicFactors
import Proofs.NumberTheory.PeriodicScales
import Proofs.NumberTheory.RecordComplexity

/-!
# Escapes from a periodic family of enlarged arcs

Choose a bounded lift even at a missed target. Good positions in
the same phase then share one interval. A linear factor bound in the
presence of at most E misses contradicts the uniform record threshold.
-/
noncomputable section
namespace CriticalArc
open CriticalArc.Uniform Records Real
open scoped Classical
variable {p q D : ℕ}

/-- The residue in Fin D keeps the list of arcs exactly D entries long. -/
def phase (pd : 0 < D) (j : ℕ) : Fin D := ⟨j%D,Nat.mod_lt _ pd⟩

/-- Count both endpoints of the time interval. InArc uses an integral
translate of the original closed real interval and thus allows wrapping. -/
def misses (p q : ℕ) (pd : 0 < D) (s w : Fin D → ℝ) (x : ℝ) (L : ℕ) : Finset ℕ :=
  (Finset.range (L+1)).filter fun j =>
    ¬ InArc (s (phase pd j)) (w (phase pd j)) (x * ((p : ℝ)/q)^j)

/-- Move each left endpoint into [0,1) independently. At a miss use
the floor of the orbit point, whose remainder is in [0,1). -/
theorem bounded_lift (z s w : ℝ) (small : w ≤ 1) :
    ∃ g : ℤ, |z-g| ≤ 2 ∧ (InArc s w z →
      Int.fract s ≤ z-g ∧ z-g ≤ Int.fract s + w) := by
  by_cases hit : InArc s w z
  · obtain ⟨b,lo,hi⟩ := hit
    have fit : Int.fract s ≤ z - (↑(b+⌊s⌋ : ℤ) : ℝ) ∧
        z - (↑(b+⌊s⌋ : ℤ) : ℝ) ≤ Int.fract s + w := by
      rw [Int.cast_add,Int.fract]
      constructor <;> linarith
    refine ⟨_,abs_le.mpr ?_,fun _ => fit⟩
    constructor <;> linarith [Int.fract_nonneg s,Int.fract_lt_one s,fit.1,fit.2]
  · refine ⟨⌊z⌋,?_,fun h => (hit h).elim⟩
    change |Int.fract z| ≤ 2
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    linarith [Int.fract_lt_one z]

/-- With at most E misses, all lift errors together have at most
(D+E)(n+1) factors. Only the first L+1 points enter the count. -/
theorem lift_count (hq : 2 ≤ q) (hp : q < p) (pd : 0 < D) (s w : Fin D → ℝ)
    (x : ℝ) (L n : ℕ) (narrow : ∀ i, w i ≤ width p n) :
    ∃ g : ℕ → ℤ, (∀ j ≤ L, |x*((p : ℝ)/q)^j-g j| ≤ 2) ∧
      (recordFactors (digit p q g) L n).card ≤
        (D+(misses p q pd s w x L).card)*(n+1) := by
  let z (j : ℕ) := x*((p : ℝ)/q)^j
  choose g bound used using fun j => bounded_lift (z j) (s (phase pd j)) (w (phase pd j))
    ((narrow _).trans (width_bounds hq hp n).2.le)
  refine ⟨g,fun j _ => bound j,?_⟩
  let bad := misses p q pd s w x L
  have good (j) (le : j ≤ L) (ok : j ∉ bad) :
      InArc (s (phase pd j)) (w (phase pd j)) (z j) := by
    by_contra fail
    exact ok (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),fail⟩)
  refine periodic_count (y := fun i => z i-g i) hq hp pd
    (fun i _ => remainder_step (by omega) x g i) bad ?_
  intro i j hi hj oi oj eq
  have left := used i (good i hi oi)
  have right := used j (good j hj oj)
  have same : phase pd i = phase pd j := Fin.ext eq
  rw [same] at left
  exact abs_sub_le_iff.mpr (by constructor <;>
    linarith [left.1,left.2,right.1,right.2,narrow (phase pd j)])

/-- **FLP Theorem 1.3.** The constants precede X, the multiplier
and the D arcs. Each allowed width may be chosen independently.
The count is strictly greater than the prescribed number E. -/
theorem periodic_targets (hq : 2 ≤ q) (hp : q < p) (hc : p.Coprime q)
    {ε : ℝ} (ep : 0 < ε) (E : ℕ) (pd : 0 < D) :
    ∃ C X₀ : ℝ, 0 < C ∧ 1 < X₀ ∧ ∀ X ≥ X₀, ∀ ξ : ℝ, X⁻¹ ≤ |ξ| → |ξ| ≤ X →
      ∀ s w : Fin D → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1/(p : ℝ) + X^(-ε)) →
      E < (misses p q pd s w ξ ⌈C*log X⌉₊).card := by
  have pp : 1 < p := by omega
  obtain ⟨K,kp,lower⟩ := record_threshold hq hp hc (slope_pos pp ep)
    (show (0:ℝ) < 2 by norm_num) ((D+E)*2)
  obtain ⟨C,X₀,cp,high,scales⟩ := periodic_scales pp ep K kp
  refine ⟨C,X₀,cp,high,fun X hx ξ lo hi s w widths => ?_⟩
  obtain ⟨n,hn,room,start,stop,narrow⟩ := scales X hx
  obtain ⟨g,rem,few⟩ := lift_count hq hp pd s w ξ ⌈C*log X⌉₊ n
    (fun i => (widths i).2.trans narrow)
  have many := lower _ hn _ room ξ g (start.trans lo) (hi.trans stop) rem
  by_contra! bad
  apply many.not_ge
  rw [Nat.mul_assoc]
  exact few.trans (Nat.mul_le_mul (Nat.add_le_add_left bad D) (by omega))

#print axioms bounded_lift
#print axioms lift_count
#print axioms periodic_targets
end CriticalArc
