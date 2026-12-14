import Proofs.NumberTheory.BlockDenominators
import Proofs.NumberTheory.UniformEscape
import Mathlib.NumberTheory.Height.NumberField

/-!
# Rational evaluations of lift errors

The product formula finds a contracting finite place of q/p. Integral
lifts cost nothing there. At infinity we use the actual absolute value
on the rationals. An initial lift of varying height is a separate
coordinate of the moving linear form.
-/
noncomputable section
namespace CriticalArc.Records
open NumberField _root_.Height Real Cobham

variable {p q : ℕ}

/-- Natural and signed integers lie in the valuation ring at every finite place. -/
theorem integral (v : FinitePlace ℚ) (z : ℤ) : v (z : ℚ) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := v.val) (by simp) (map_one _)
    (fun x => by simp) v.add_le

theorem natural (v : FinitePlace ℚ) (n : ℕ) : v (n : ℚ) ≤ 1 := by
  simpa using integral v (n : ℤ)

/-- Some finite absolute value detects a prime of q. Bézout then
makes p a unit at that same place, without choosing a prime explicitly. -/
theorem contracting (hq : 2 ≤ q) (hc : p.Coprime q) :
    ∃ v : FinitePlace ℚ, v ((q : ℚ)/p) < 1 := by
  have gt : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have existsQ : ∃ v : FinitePlace ℚ, v (q : ℚ) < 1 := by
    by_contra! h
    have all (v : FinitePlace ℚ) : v (q : ℚ) = 1 := le_antisymm (natural v q) (h v)
    have prod := NumberField.prod_abs_eq_one (show (q : ℚ) ≠ 0 by exact_mod_cast
      (show q ≠ 0 by omega))
    simp only [all,finprod_one,mul_one,InfinitePlace.map_natCast] at prod
    have many : 1 < ∏ w : InfinitePlace ℚ, (q : ℝ) ^ w.mult := by
      rw [← Finset.prod_const_one (s := (Finset.univ : Finset (InfinitePlace ℚ))) (M := ℝ)]
      exact Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => zero_lt_one)
        (fun w _ => one_lt_pow₀ gt InfinitePlace.mult_pos.ne')
        ⟨InfinitePlace.mk (Rat.castHom ℂ),Finset.mem_univ _⟩
    exact many.ne prod.symm
  obtain ⟨v,small⟩ := existsQ
  have unit : v (p : ℚ) = 1 := by
    apply (natural v p).antisymm
    obtain ⟨a,b,bez⟩ := hc.isCoprime
    have eq : (a : ℚ) * p + (b : ℚ) * q = 1 := by exact_mod_cast bez
    have le := v.add_le ((a : ℚ)*p) ((b : ℚ)*q)
    rw [eq,map_one,map_mul,map_mul] at le
    have bound (z : ℤ) (n : ℕ) : v (z : ℚ) * v (n : ℚ) ≤ v (n : ℚ) :=
      mul_le_of_le_one_left (apply_nonneg _ _) (integral _ _)
    exact ((le_max_iff.mp le).resolve_right
      (not_le.mpr ((bound b q).trans_lt small))).trans (bound a p)
  exact ⟨v,by rw [map_div₀,unit,div_one]; exact small⟩

/-- At a rational infinite place the norm can be read in the reals.
This avoids treating the real multiplier as a number-field element. -/
theorem real_eval (v : InfinitePlace ℚ) (x : ℚ) : v x = |(x : ℝ)| := by
  simp

/-- Height of an integral initial coordinate, also covering zero. -/
theorem initial_height (z : ℤ) (R : ℝ) (nn : 0 ≤ R)
    (bound : |(z : ℝ)| ≤ exp R) : logHeight₁ (z : ℚ) ≤ R := by
  rw [Rat.logHeight₁_eq_log_max,Rat.num_intCast,Rat.den_intCast]
  refine (log_le_iff_le_exp (by positivity)).mpr ?_
  rw [Nat.cast_max,Nat.cast_one]
  exact max_le (by simpa using bound) (one_le_exp_iff.mpr nn)

/-- The telescoping identity over the rationals. Only this rational
expression will be evaluated at the finite absolute value. -/
theorem telescope (hp : 0 < p) (g : ℕ → ℤ) (m : ℕ) :
    (p : ℚ) * g 0 + prefixValue ((q : ℚ)/p) (fun j => (digit p q g j : ℚ)) m =
      (p : ℚ) * ((q : ℚ)/p)^m * g m := by
  induction m with
  | zero => simp [prefixValue]
  | succ m ih =>
    rw [prefixValue,Finset.sum_range_succ,← prefixValue,← add_assoc,ih,pow_succ,digit]
    push_cast
    have non : (p : ℚ) ≠ 0 := by positivity
    field_simp
    ring

/-- The same error is a bounded real linear combination of two
successive remainders. -/
theorem remainder_step (hq : 0 < q) (x : ℝ) (g : ℕ → ℤ) (i : ℕ) :
    (digit p q g i : ℝ) =
    p * (x * ((p : ℝ)/q)^i - g i) - q * (x * ((p : ℝ)/q)^(i+1) - g (i+1)) := by
  rw [digit,pow_succ]
  push_cast
  field_simp
  ring

#print axioms contracting
#print axioms real_eval
#print axioms initial_height
#print axioms telescope
#print axioms remainder_step
end CriticalArc.Records
