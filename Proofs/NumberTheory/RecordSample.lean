import Proofs.NumberTheory.RecordBudget

/-!
# A single counting theorem for both types of matches

A sample consists of two starts i < j and the integral difference D
at length k. Scales need not be consecutive. Their grid order is used
only to separate later lengths from earlier second starts.
-/
noncomputable section
namespace CriticalArc.Records
open NumberField Real Finset Filter _root_.Height
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-- Fixed data, independent of every multiplier, digit word and grid.
The envelope e gives a log bound per unit of length at each place. -/
structure Scheme (K : Type) [Field K] [NumberField K] where
  /-- Embedding that provides the lower estimate for the early error. -/
  f : K →+* ℂ
  /-- The base as an element of the field. -/
  b : K
  /-- Expansion at the given embedding. -/
  big : 1 < ‖f b‖
  /-- Finite support of the non-unit places of the base. -/
  S : Finset (FinitePlace K)
  /-- Linear log bound for the last coordinate. -/
  e : AbsoluteValue K ℝ → ℝ
  /-- Net saving after the difference and triangle costs. -/
  ε : ℝ
  /-- Common coefficient for height and spread estimates. -/
  A : ℝ
  /-- Strict saving is necessary for the domain cover. -/
  ep : 0 < ε
  /-- Normalization of the saving for the interval theorem. -/
  eu : ε ≤ 1
  /-- This also permits absorbing the input height into A times j. -/
  ap : 1 ≤ A
  /-- Entrywise control of the last weight. -/
  bound : ∀ v : InfinitePlace K, |e v.1| ≤ A
  /-- One third each for the two costs and for the residual saving. -/
  negative : mass S e ≤ -(3*ε)

namespace Scheme

variable (p : Scheme K)

/-- A positive upper bound for the cost per unit of the gap. -/
def price := max 1 (mass p.S (fun v => max 0 (log (v p.b))))

/-- Cost of estimating a nonzero error from below at the chosen place. -/
def cost := log 8 + log ‖p.f p.b‖ + 2*(totalWeight K * log 2) + 2*p.A+2*logHeight₁ p.b

/-- A match at length k. The type carries no assumption about
exceptional subspaces, domain membership or the number of matches. -/
structure Match (x : K) (y : AbsoluteValue K ℝ → K) (R k i j : ℕ) (D : K) : Prop where
  /-- The early start is beyond the sampled length. -/
  start : k ≤ i
  /-- The second start is inside the pigeonhole window. -/
  stop : j ≤ R*k
  /-- Uniform growth of the arithmetic difference. -/
  height : logHeight₁ D ≤ p.A*j
  /-- Nonvanishing comes from height or from distinct remainders. -/
  ne : x*(p.b^j-p.b^i)-D ≠ 0
  /-- The error is small at the designated embedding. -/
  small : ‖p.f x*(p.f p.b^j-p.f p.b^i)-p.f D‖ ≤ min 1 (‖p.f p.b‖-1)
  /-- Local bounds at all the other embeddings as well. -/
  bounds : LocalBounds p.S y p.b D ((k:ℝ) • p.e) i j

/-- Thresholds on the grid ratio for the two determinant estimates.
They involve only fixed data, including the expanding base. -/
def Ready (R : ℕ) : Prop :=
  1 ≤ (R : ℝ) ∧ mass p.S (fun _ => log 2) ≤ p.ε*R ∧
  p.cost < (R : ℝ)^2*log ‖p.f p.b‖ ∧
  (log 2 + log ‖p.f p.b‖)*p.price ≤ (R : ℝ)^2*(p.ε*log ‖p.f p.b‖)

/-- Each right hand side grows without bound. -/
theorem ready_eventually : ∀ᶠ R : ℕ in atTop, p.Ready R := by
  have grow := tendsto_natCast_atTop_atTop (R := ℝ)
  have square := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp grow
  have lp := Real.log_pos p.big
  filter_upwards [grow.eventually_ge_atTop 1,
    (grow.const_mul_atTop p.ep).eventually_ge_atTop (mass p.S (fun _ => log 2)),
    (square.atTop_mul_const lp).eventually_gt_atTop p.cost,
    (square.atTop_mul_const (mul_pos p.ep lp)).eventually_ge_atTop
      ((log 2 + log ‖p.f p.b‖)*p.price)] with R h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

variable {p} {x : K} {y : AbsoluteValue K ℝ → K} {R k i j : ℕ} {D : K}

/-- Propagate the fixed bound on the envelope to its multiple
at the sampled length. -/
theorem Match.envelope (h : p.Match x y R k i j D) (v : InfinitePlace K) :
    |((k:ℝ) • p.e) v.1| ≤ p.A*j := by
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,Nat.abs_cast,mul_comm]
  exact mul_le_mul (p.bound v) (by exact_mod_cast (h.start.trans h.bounds.before.le))
    (Nat.cast_nonneg _) (zero_le_one.trans p.ap)

/-- Entry of the log level in the interval theorem is j, while the
negative term is proportional to k. Normalizing costs at most R. -/
theorem Match.normalize (h : p.Match x y R k i j D) (ready : p.Ready R)
    {a : ℝ} (ha : a ≤ -(p.ε*k)) : a/j ≤ -(p.ε/R) := by
  have jp : 0 < (j : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt h.bounds.before)
  have rp := zero_lt_one.trans_le ready.1
  rw [← neg_div,div_le_div_iff₀ jp rp]
  have le : (j : ℝ) ≤ R*(k:ℝ) := by exact_mod_cast h.stop
  linarith [mul_le_mul_of_nonneg_right ha rp.le,mul_le_mul_of_nonneg_left le p.ep.le]

/-- The long-gap form always has sufficient signed saving. -/
theorem Match.long_saving (h : p.Match x y R k i j D) (ready : p.Ready R) :
    approxWeight p.S (longWeights p.b ((k:ℝ) • p.e) i j) ≤ -(p.ε/R) := by
  rw [long_mass _ h.bounds.nonzero h.bounds.units,map_smul,smul_eq_mul]
  apply h.normalize ready
  linarith [mul_le_mul_of_nonneg_left p.negative (Nat.cast_nonneg (α := ℝ) k),
    mul_nonneg p.ep.le (Nat.cast_nonneg (α := ℝ) k)]

/-- The difference form pays at most two thirds of the available
saving, including a triangle cost at every selected finite place. -/
theorem Match.short_saving (h : p.Match x y R k i j D) (ready : p.Ready R)
    (rk : R ≤ k) (short : ((j:ℝ)-i)*p.price < p.ε*k) :
    approxWeight p.S (shortWeights p.b ((k:ℝ) • p.e) i j) ≤ -(p.ε/R) := by
  rw [short_mass _ h.bounds.nonzero h.bounds.units,map_smul,smul_eq_mul]
  apply h.normalize ready
  have ij : (i : ℝ) ≤ j := by exact_mod_cast h.bounds.before.le
  have pay := (mul_le_mul_of_nonneg_left (le_max_right 1
    (mass p.S (fun v => max 0 (log (v p.b))))) (sub_nonneg.mpr ij)).trans short.le
  linarith [ready.2.1, mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr rk) p.ep.le,
    mul_le_mul_of_nonneg_left p.negative (Nat.cast_nonneg (α := ℝ) k)]

/-- The lower estimate on the first error already suffices at the
next first start. This also gives the inequality for the line test. -/
theorem Match.gap (h : p.Match x y R k i j D) (ready : p.Ready R)
    (hx : logHeight₁ x ≤ j) {l : ℕ} (sep : R^2*j ≤ l) :
    8*‖p.f p.b‖^j < ‖p.f x*(p.f p.b^j-p.f p.b^i)-p.f D‖*‖p.f p.b‖^l := by
  have jp : 0 < (j : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt h.bounds.before)
  apply early_uniform p.f p.big h.bounds.before h.ne
    (hx.trans (le_mul_of_one_le_left jp.le p.ap)) h.height
  change p.cost*j < _
  have le : (R:ℝ)^2*j ≤ l := by exact_mod_cast sep
  linarith [mul_lt_mul_of_pos_right ready.2.2.1 jp,
    mul_le_mul_of_nonneg_right le (log_pos p.big).le]

/-- For the plane test a long gap in the last row must beat the
second row's entire exponent by a factor two after exponentiation. -/
theorem Match.apart (h : p.Match x y R k i j D) (ready : p.Ready R)
    (long : p.ε*k ≤ ((j:ℝ)-i)*p.price) {u v : ℕ}
    (vp : 0 < v) (sep : R^2*v ≤ k) :
    2*‖p.f p.b‖^i*‖p.f p.b‖^v ≤ ‖p.f p.b‖^u*‖p.f p.b‖^j := by
  have b := zero_lt_one.trans p.big
  have lp := log_pos p.big
  have pp : 0 < p.price := zero_lt_one.trans_le (le_max_left _ _)
  have vs : 1 ≤ (v:ℝ) := by exact_mod_cast vp
  have le : (R:ℝ)^2*v ≤ k := by exact_mod_cast sep
  have chain : (log 2 + log ‖p.f p.b‖)*v*p.price ≤
      ((j:ℝ)-i)*p.price*log ‖p.f p.b‖ := by
    have a := mul_le_mul_of_nonneg_right ready.2.2.2 (Nat.cast_nonneg (α := ℝ) v)
    have c := mul_le_mul_of_nonneg_right le (mul_pos p.ep lp).le
    linarith [mul_le_mul_of_nonneg_right long lp.le]
  rw [mul_right_comm ((j:ℝ)-i) p.price] at chain
  have step := le_of_mul_le_mul_right chain pp
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow,log_pow,log_pow,log_pow]
  linarith [le_mul_of_one_le_right (log_nonneg (by norm_num : (1:ℝ) ≤ 2)) vs,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) u) lp.le]

#print axioms Match.apart
#print axioms Match.short_saving
end Scheme
end CriticalArc.Records
