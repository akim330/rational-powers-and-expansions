import Proofs.NumberTheory.RecordSample
import Proofs.NumberTheory.RecordCount
import Proofs.NumberTheory.RecordWindow
import Proofs.NumberTheory.RecordPlaces

/-!
# Building the common envelope in a normal number field

At each expanding infinite place transport the actual input back by
the corresponding field automorphism. This does not change its height.
A small positive allowance at every infinite place absorbs both the
constant in the matching estimate and the polynomial growth of the
other conjugates. One expanding place alone more than pays for it.
-/
noncomputable section
namespace CriticalArc.Records
open NumberField Real _root_.Height Module Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-- Extend data on the infinite places by zero. Existence of an
infinite representative is used only for this definition. -/
def infinityOnly {B : Type} [Zero B] (g : InfinitePlace K → B) (v : AbsoluteValue K ℝ) :=
  if h : ∃ w : InfinitePlace K, w.1 = v then g h.choose else 0

/-- An infinite place is uniquely identified by its absolute value. -/
theorem infinity_eval {B : Type} [Zero B] (g : InfinitePlace K → B) (v : InfinitePlace K) :
    infinityOnly g v.1 = g v := by
  have h : ∃ w : InfinitePlace K, w.1 = v.1 := ⟨v,rfl⟩
  rw [infinityOnly,dite_eq_left h,show h.choose = v from Subtype.ext h.choose_spec]

/-- The finite places are disjoint from the infinite places. -/
theorem finite_eval {B : Type} [Zero B] (g : InfinitePlace K → B) (v : FinitePlace K) :
    infinityOnly g v.1 = 0 := by
  rw [infinityOnly,dite_eq_right]
  rintro ⟨w,eq⟩
  exact InfinitePlace.val_ne_finitePlace_val w v eq

/-- Cost of the integral difference at all places combined. -/
def differenceCost (b : K) := (finrank ℚ K : ℝ)*(log 3+1+logHeight₁ b)

/-- If the inputs have height at most j and the local errors are
at most exp j, the integral difference has height at most a fixed
multiple of j. This avoids a separate estimate for digit polynomials. -/
theorem difference_height {y : AbsoluteValue K ℝ → K} {b D : K} {i j : ℕ}
    (ij : i < j) (input : ∀ v, logHeight₁ (y v) ≤ j)
    (integral : ∀ v : FinitePlace K, v D ≤ 1)
    (error : ∀ v : InfinitePlace K, v (D-y v.1*(b^j-b^i)) ≤ exp j) :
    logHeight₁ D ≤ differenceCost b * j := by
  have jp : 1 ≤ (j : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt ij)
  have nn := zero_le_logHeight₁ b
  let B := (log 3+1+logHeight₁ b)*j
  have ln := log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
  have bp : 0 ≤ B := by unfold B; positivity
  have atArch (v : InfinitePlace K) : log⁺ (v D) ≤ B := by
    have base (n : ℕ) (le : n ≤ j) : v (b^n) ≤ exp (j*logHeight₁ b) := by
      rw [map_pow]
      have h := pow_le_pow_left₀ (v.1.nonneg b) (v.apply_le_exp_logHeight₁ b) n
      rw [← exp_nat_mul] at h
      exact h.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast le) nn))
    have first := (v.apply_le_exp_logHeight₁ (y v.1)).trans (exp_le_exp.mpr (input _))
    have second := (v.1.sub_le_add (b^j) (b^i)).trans (add_le_add (base j le_rfl) (base i ij.le))
    have ex := Real.one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg (α := ℝ) j) nn)
    have size : v D ≤ exp B := by
      have tri := v.1.add_le (D-y v.1*(b^j-b^i)) (y v.1*(b^j-b^i))
      rw [sub_add_cancel,map_mul] at tri
      apply (tri.trans (add_le_add (error v) (mul_le_mul first second
        (v.1.nonneg _) (exp_pos _).le))).trans
      calc
        _ ≤ exp (log 3 + (j:ℝ) + j*logHeight₁ b) := by
          rw [exp_add,exp_add,exp_log (by norm_num : (0:ℝ) < 3)]
          linarith [le_mul_of_one_le_right (exp_pos (j:ℝ)).le ex]
        _ ≤ exp B := exp_le_exp.mpr (by unfold B; linarith [le_mul_of_one_le_right ln jp])
    exact (posLog_le_posLog (neg_one_lt_zero.le.trans (v.1.nonneg _)) size).trans_eq
      (by rw [posLog_apply,log_exp,max_eq_right bp])
  have fin (v : FinitePlace K) : log⁺ (v D) = 0 :=
    (posLog_eq_zero_iff _).mpr (by rw [abs_of_nonneg (show 0 ≤ v D from v.1.nonneg _)]; exact integral v)
  rw [NumberField.logHeight₁_eq]
  simp only [fin,finsum_zero,add_zero]
  refine (sum_le_sum (s := univ) fun v _ => mul_le_mul_of_nonneg_left (atArch v)
    (Nat.cast_nonneg v.mult)).trans_eq ?_
  rw [← sum_mul,← Nat.cast_sum,InfinitePlace.sum_mult_eq]
  unfold B differenceCost
  ring

/-- A positive log allowance paid at each infinite place. -/
def slack (K : Type) [Field K] [NumberField K] (β : ℝ) :=
  min 1 (log β / (finrank ℚ K + (3 : ℝ)))

/-- Every expanding embedding earns the full saving. At the others
we allow a small amount of growth. -/
def envelope (b : K) (β : ℝ) := infinityOnly fun v : InfinitePlace K =>
  slack K β - if 1 < v b then log β else 0

/-- Sum the multiplicities and keep just the distinguished expanding
place in the negative contribution. All finite terms vanish. -/
theorem envelope_mass (S : Finset (FinitePlace K)) (f : K →+* ℂ) {b : K}
    (big : 1 < ‖f b‖) :
    mass S (envelope b ‖f b‖) ≤ -(3*slack K ‖f b‖) := by
  let w := InfinitePlace.mk f
  let g (v : InfinitePlace K) := if 1 < v b then log ‖f b‖ else 0
  have lp := log_pos big
  have lower : log ‖f b‖ ≤ ∑ v : InfinitePlace K, (v.mult : ℝ)*g v := by
    have h := single_le_sum (f := fun v : InfinitePlace K => (v.mult : ℝ)*g v)
      (fun v _ => mul_nonneg (Nat.cast_nonneg _) (by unfold g; split <;> positivity))
      (mem_univ w)
    have eq : g w = log ‖f b‖ := ite_eq_left big
    rw [eq] at h
    exact (le_mul_of_one_le_left lp.le (by exact_mod_cast (InfinitePlace.mult_pos (w := w)))).trans h
  have upper := (le_div_iff₀ (by positivity : 0 < (finrank ℚ K : ℝ)+3)).mp
    (show slack K ‖f b‖ ≤ _ from min_le_right _ _)
  change (∑ v : InfinitePlace K, (v.mult : ℝ)*envelope b ‖f b‖ v.1) +
    ∑ v ∈ S, envelope b ‖f b‖ v.1 ≤ _
  simp only [envelope,infinity_eval,finite_eval,sum_const_zero,add_zero,mul_sub,
    sum_sub_distrib,← sum_mul,← Nat.cast_sum,InfinitePlace.sum_mult_eq]
  unfold g at lower
  linarith

/-- Assemble the fixed numerical data from the base and its embedding. -/
def scheme (f : K →+* ℂ) (b : K) (big : 1 < ‖f b‖) : Scheme K :=
  have nb : b ≠ 0 := fun h => by norm_num [h] at big
  let S := (FinitePlace.hasFiniteMulSupport nb).toFinset
  let A := max (1+log ‖f b‖) (differenceCost b)
  have lp := Real.log_pos big
  have sp : 0 < slack K ‖f b‖ := by unfold slack; positivity
  have su : slack K ‖f b‖ ≤ 1 := min_le_left _ _
  { f := f
    b := b
    big := big
    S := S
    e := envelope b ‖f b‖
    ε := slack K ‖f b‖
    A := A
    ep := sp
    eu := su
    ap := (show 1 ≤ 1+log ‖f b‖ by linarith).trans (le_max_left _ _)
    bound := by
      intro v
      rw [envelope,infinity_eval]
      apply le_trans _ (le_max_left _ _)
      rw [abs_le]
      split <;> constructor <;> linarith
    negative := envelope_mass S f big }

/-- Passing back through an automorphism realizes the required input at
an arbitrary infinite place, including a non-real place. -/
theorem transport (F : IntermediateField ℚ ℂ) [NumberField F] [Normal ℚ F]
    (v : InfinitePlace F) (x : F) :
    ∃ y : F, v.embedding y = (x : ℂ) ∧ logHeight₁ y = logHeight₁ x := by
  let σ := v.embedding.toRatAlgHom
  let a := σ.restrictNormal' F
  let y := a.symm x
  refine ⟨y,?_,?_⟩
  · have eq : (↑(a y) : ℂ) = v.embedding y := σ.restrictNormal_commutes F y
    rw [← eq, show a y = x from a.apply_symm_apply x]
  · have eq : absLogHeight₁ y = absLogHeight₁ x := absLogHeight₁_comp a.symm.toAlgHom x
    rw [absLogHeight₁_eq,absLogHeight₁_eq] at eq
    exact (div_left_inj₀ (by exact_mod_cast (finrank_pos (R := ℚ) (M := F)).ne' :
      (finrank ℚ F : ℝ) ≠ 0)).mp eq

#print axioms transport
#print axioms difference_height
#print axioms envelope_mass
end CriticalArc.Records

end

/-!
# Number fields and conjugates of the digit polynomials

We work in a single finite normal field containing the input field
and the base. No normality hypothesis is made on the input field.
Under a nonexpanding embedding the Horner recurrence increases the
absolute value by at most the digit bound at each step.
-/
noncomputable section
namespace CriticalArc.Records
open NumberField _root_.Height Real

/-- Take the compositum with the field generated by the base before
taking the normal closure. Since the ambient field is complex, all
minimal polynomials split there, even though ℂ/ℚ is not algebraic. -/
theorem normal_over (F : IntermediateField ℚ ℂ) [NumberField F]
    {β : ℂ} (alg : IsIntegral ℚ β) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ Normal ℚ K ∧ F ≤ K ∧ β ∈ K := by
  let B := IntermediateField.adjoin ℚ {β}
  have : FiniteDimensional ℚ B := IntermediateField.adjoin.finiteDimensional alg
  let E := F ⊔ B
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_sup F B
  let K := IntermediateField.normalClosure ℚ E ℂ
  have h : IsNormalClosure ℚ E K := Algebra.IsAlgebraic.isNormalClosure_normalClosure
    (F := ℚ) (K := E) (L := ℂ) (fun _ => IsAlgClosed.splits _)
  have le : E ≤ K := IntermediateField.le_normalClosure E
  exact ⟨K,NumberField.of_module_finite ℚ K,IsNormalClosure.normal (K := E),
    (show F ≤ E from le_sup_left).trans le, (show B ≤ E from le_sup_right).trans le <|
      IntermediateField.subset_adjoin ℚ {β} (Set.mem_singleton β)⟩

/-- The form of the Pisot or Salem condition used here. The minpoly
is over ℚ, so this includes integral rational bases as well. -/
def SmallConjugates (β : ℝ) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ (β:ℂ)) = 0 → 1 < ‖z‖ → z = (β:ℂ)

variable {K : IntermediateField ℚ ℂ}

/-- An expanding embedding has to give the original positive base. -/
theorem fixes_base {β : ℝ} {b : K} (eq : (b:ℂ) = (β:ℂ))
    (small : SmallConjugates β) (v : InfinitePlace K) (big : 1 < v b) :
    v.embedding b = (b:ℂ) := by
  rw [eq]
  apply small
  · rw [← eq]
    change Polynomial.aeval (v.embedding.toRatAlgHom b) (minpoly ℚ (K.val b)) = 0
    rw [minpoly.algHom_eq K.val K.val.injective,Polynomial.aeval_algHom_apply,
      minpoly.aeval,map_zero]
  · rwa [v.norm_embedding_eq]

/-- Evaluate the first n digits without leaving the coefficient field. -/
def digitsAt {L : Type} [Field L] (b : L) (d : ℕ → ℤ) : ℕ → L
  | 0 => 0
  | n+1 => b * digitsAt b d n + d n

/-- Evaluation commutes with any change of embedding. -/
theorem map_digits {L M : Type} [Field L] [Field M] (f : L →+* M)
    (b : L) (d : ℕ → ℤ) (n : ℕ) : f (digitsAt b d n) = digitsAt (f b) d n := by
  induction n with
  | zero => simp [digitsAt]
  | succ n ih => rw [digitsAt,map_add,map_mul,map_intCast,ih,digitsAt]

/-- Identify the real recurrence from the matching theorem. -/
theorem digits_real (β : ℝ) (d : ℕ → ℤ) (n : ℕ) :
    digitsAt (β:ℂ) d n = (horner β d n : ℂ) := by
  induction n with
  | zero => simp [digitsAt,horner]
  | succ n ih => simp [digitsAt,horner,ih]

/-- Digit evaluations at an algebraic integer remain integral. -/
theorem digits_integral {b : K} (hb : IsIntegral ℤ b) (d : ℕ → ℤ) (n : ℕ) :
    IsIntegral ℤ (digitsAt b d n) := by
  induction n with
  | zero => exact isIntegral_zero
  | succ n ih => exact (hb.mul ih).add (isIntegral_intCast _)

/-- Every algebraic integer is in every finite valuation ring. -/
theorem integral_bound [NumberField K] {D : K} (h : IsIntegral ℤ D) (v : FinitePlace K) : v D ≤ 1 := by
  refine AbsoluteValue.le_one_of_isIntegral (w := v.1)
    (AbsoluteValue.isNonarchimedean_of_natCast_le_one ?_) (fun n => v.apply_intCast_le_one n) h
  intro n
  change v (n : K) ≤ 1
  simpa using v.apply_intCast_le_one (n : ℤ)

/-- The growth is linear at the unit circle, including conjugates
of modulus exactly one. Only the first T digit bounds are used. -/
theorem digits_tame {b : K} {d : ℕ → ℤ} {C : ℝ} {T : ℕ}
    (v : InfinitePlace K) (small : v b ≤ 1)
    (digits : ∀ n < T, |(d n:ℝ)| ≤ C) (n : ℕ) (hn : n ≤ T) :
    v (digitsAt b d n) ≤ C*n := by
  induction n with
  | zero => simp [digitsAt]
  | succ n ih =>
    rw [digitsAt,Nat.cast_succ,mul_add,mul_one]
    have hd : v (d n : K) ≤ C := by
      rw [← v.norm_embedding_eq,map_intCast,Complex.norm_intCast]
      simpa using digits n hn
    refine (v.1.add_le _ _).trans (add_le_add ?_ hd)
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.1.nonneg _) small).trans (ih (by omega))

/-- Greedy remainders stay between zero and one, allowing an initial
value of one. Hence the absolute digit size is at most the base. -/
theorem greedy_bounds {β : ℝ} (big : 1 < β) (y : ℕ → ℝ) {T : ℕ}
    (init : y 0 ∈ Set.Icc (0:ℝ) 1)
    (step : ∀ n < T, y (n+1) = β*y n - ⌊β*y n⌋) :
    (∀ n ≤ T, |y n| ≤ 1) ∧ (∀ n < T, |(⌊β*y n⌋:ℝ)| ≤ β) := by
  have rem (n : ℕ) (hn : n ≤ T) : 0 ≤ y n ∧ y n ≤ 1 := by
    cases n with
    | zero => exact init
    | succ n =>
      rw [step n hn]
      exact ⟨sub_nonneg.mpr (Int.floor_le _),by linarith [Int.lt_floor_add_one (β*y n)]⟩
  constructor
  · intro n hn
    rw [abs_of_nonneg (rem n hn).1]
    exact (rem n hn).2
  · intro n hn
    have bp := zero_lt_one.trans big
    have pos := Int.floor_nonneg.mpr (mul_nonneg bp.le (rem n hn.le).1)
    rw [abs_of_nonneg (by exact_mod_cast pos : (0:ℝ) ≤ (⌊β*y n⌋:ℝ))]
    exact (Int.floor_le _).trans (mul_le_of_le_one_right bp.le (rem n hn.le).2)

#print axioms normal_over
#print axioms fixes_base
#print axioms digits_tame
end CriticalArc.Records

end

/-!
# From actual algebraic approximations to a complexity gain

The fixed field is normal so each infinite place can use a conjugate
of the input. Only the elementary estimates in Evidence are required
of the two digit models. The input, coefficients, lifts and record
itself may change with the length.
-/
noncomputable section
namespace CriticalArc.Records
open NumberField _root_.Height Real Filter Finset Module
open scoped Classical

variable {F : IntermediateField ℚ ℂ} [NumberField F]

/-- A match in the original absolute value, plus integrality and
the effect of changing embeddings on the digit polynomial. -/
structure Evidence (b x D : F) (C : ℝ) (T R k i j : ℕ) : Prop where
  /-- The first start and the second start fit the prescribed window. -/
  start : k ≤ i
  /-- The occurrences differ. -/
  before : i < j
  /-- Upper bound from the number of candidate starts. -/
  stop : j ≤ R*k
  /-- The difference of the lifts is integral at every finite place. -/
  integral : ∀ v : FinitePlace F, v D ≤ 1
  /-- The first match in a determinant comparison must have nonzero error. -/
  ne : x*(b^j-b^i)-D ≠ 0
  /-- Exponential gain in the chosen absolute value. -/
  approx : ‖(x:ℂ)*((b:ℂ)^j-(b:ℂ)^i)-(D:ℂ)‖ ≤ C/‖(b:ℂ)‖^k
  /-- The lift difference has the same value at all expanding embeddings. -/
  fixed : ∀ v : InfinitePlace F, 1 < v b → v.embedding b = (b:ℂ) ∧ v.embedding D = (D:ℂ)
  /-- At every other embedding the digit polynomial grows at most linearly. -/
  tame : ∀ v : InfinitePlace F, v b ≤ 1 → v D ≤ C*T

/-- One coefficient per infinite place, chosen only once per record. -/
theorem coefficients [Normal ℚ F] (b x : F) :
    ∃ y : AbsoluteValue F ℝ → F, (∀ v, logHeight₁ (y v) ≤ logHeight₁ x) ∧
      (∀ v : FinitePlace F, y v.1 = 0) ∧
      (∀ v : InfinitePlace F, 1 < v b → v.embedding (y v.1) = (x:ℂ)) ∧
      (∀ v : InfinitePlace F, v b ≤ 1 → y v.1 = 0) := by
  choose z hz he using fun v : InfinitePlace F => transport F v x
  let g (v : InfinitePlace F) := if 1 < v b then z v else 0
  refine ⟨infinityOnly g,?_,finite_eval g,?_,?_⟩
  · intro v
    by_cases h : ∃ w : InfinitePlace F, w.1 = v
    · obtain ⟨w,rfl⟩ := h
      rw [infinity_eval]
      unfold g
      split
      · exact (he w).le
      · rw [logHeight₁_zero]; exact zero_le_logHeight₁ _
    · rw [infinityOnly,dite_eq_right h,logHeight₁_zero]
      exact zero_le_logHeight₁ _
  · intro v hv
    rw [infinity_eval,show g v = z v from ite_eq_left hv,hz]
  · intro v hv
    rw [infinity_eval]
    exact ite_eq_right (not_lt.mpr hv)

/-- Convert the original estimates to the envelope, using the same
input coefficient across all samples at a place. -/
theorem Evidence.toMatch {b x D : F} {C : ℝ} {T R k i j : ℕ}
    (e : Evidence b x D C T R k i j) (big : 1 < ‖(b:ℂ)‖)
    {y : AbsoluteValue F ℝ → F}
    (hy : ∀ v, logHeight₁ (y v) ≤ logHeight₁ x)
    (fin : ∀ v : FinitePlace F, y v.1 = 0)
    (active : ∀ v : InfinitePlace F, 1 < v b → v.embedding (y v.1) = (x:ℂ))
    (other : ∀ v : InfinitePlace F, v b ≤ 1 → y v.1 = 0)
    (height : logHeight₁ x ≤ k) (ct : C ≤ C*T)
    (absorbed : C*T ≤ exp (slack F ‖(b:ℂ)‖*k))
    (tiny : C/‖(b:ℂ)‖^k ≤ min 1 (‖(b:ℂ)‖-1)) :
    (scheme F.val.toRingHom b big).Match x y R k i j D := by
  let β := ‖(b:ℂ)‖
  have bp : 0 < β := zero_lt_one.trans big
  have nb : b ≠ 0 := fun h => by norm_num [h] at big
  have kj : (k:ℝ) ≤ j := by exact_mod_cast e.start.trans e.before.le
  have arch (v : InfinitePlace F) :
      v (D-y v.1*(b^j-b^i)) ≤ exp (((k:ℝ) • envelope b β) v.1) := by
    rw [Pi.smul_apply,smul_eq_mul,envelope,infinity_eval]
    by_cases h : 1 < v b
    · obtain ⟨vb,vd⟩ := e.fixed v h
      rw [ite_eq_left h,← InfinitePlace.norm_embedding_eq,map_sub,map_mul,map_sub,map_pow,map_pow,
        vb,vd,active v h,norm_sub_rev,mul_sub (k:ℝ),exp_sub,mul_comm (k:ℝ) (slack F β),
        exp_nat_mul,exp_log bp]
      exact e.approx.trans (div_le_div_of_nonneg_right (ct.trans absorbed) (by positivity))
    · rw [ite_eq_right h,other v (not_lt.mp h),zero_mul,sub_zero,sub_zero,mul_comm (k:ℝ)]
      exact (e.tame v (not_lt.mp h)).trans absorbed
  have dh := difference_height e.before (fun v => (hy v).trans (height.trans kj)) e.integral
    (fun v => (arch v).trans (exp_le_exp.mpr (by
      rw [Pi.smul_apply,smul_eq_mul,envelope,infinity_eval]
      have le : slack F β ≤ 1 := min_le_left _ _
      have h : (if 1 < v b then log β else 0) ≥ 0 := by
        split
        · exact log_nonneg big.le
        · exact le_rfl
      exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith)).trans kj)))
  refine ⟨e.start,e.stop,dh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Nat.cast_nonneg _)),e.ne,e.approx.trans tiny,nb,e.before,?_,e.integral,
    fun v _ => fin v,?_,arch⟩
  · intro v hv
    by_contra ne
    exact hv ((FinitePlace.hasFiniteMulSupport nb).mem_toFinset.mpr
      (Function.mem_mulSupport.mpr ne))
  · intro v _
    change ((k:ℝ) • envelope b β) v.1 = 0
    rw [Pi.smul_apply,envelope,finite_eval,smul_zero]

/-- The constants at the remaining embeddings and in the original
matching error can both be absorbed beyond one fixed threshold. -/
theorem absorb_errors {β C ε a : ℝ} (big : 1 < β) (cp : 0 < C) (ep : 0 < ε) (ap : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ T k : ℕ, n ≤ T → n ≤ k → (T:ℝ)^a ≤ k →
      C*T ≤ exp (ε*k) ∧ C/β^k ≤ min 1 (β-1) := by
  have pos : 0 < min 1 (β-1) := lt_min zero_lt_one (sub_pos.mpr big)
  have h := power_margin ap (by positivity : 0 < 2/ε)
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨m,hm⟩ := eventually_atTop.1 (h.and (grow.eventually_ge_atTop C))
  filter_upwards [eventually_ge_atTop m,
    (tendsto_pow_atTop_atTop_of_one_lt big).eventually_ge_atTop (C/min 1 (β-1))]
    with n hn bn
  intro T k nt nk tk
  obtain ⟨ht,hc⟩ := hm T (hn.trans nt)
  change C ≤ (T:ℝ) at hc
  rw [rpow_zero,mul_one,div_mul_eq_mul_div,div_le_iff₀ ep] at ht
  have tp := cp.trans_le hc
  constructor
  · rw [← log_le_iff_le_exp (by positivity),log_mul cp.ne' tp.ne']
    linarith [log_le_log cp hc,mul_le_mul_of_nonneg_left tk ep.le]
  · rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ pos).mp (bn.trans (pow_le_pow_right₀ big.le nk))

/-- Uniform gain whenever a low count in a fitting window supplies
Evidence. The cutoff P absorbs extra model-specific height costs,
including the numerator bound in rational steering. -/
theorem gain_of_evidence [Normal ℚ F] {b : F} (big : 1 < ‖(b:ℂ)‖)
    {a u H C : ℝ} (ha : 0 < a) (au : a < u) (hu : u < 1) (cp : 0 < C)
    (P : ℝ) (family : ℕ → Set (ℕ → ℤ))
    (witness : ∀ T : ℕ, 1 ≤ T → ∀ d ∈ family T, ∃ x : F, absLogHeight₁ x ≤ H*(T:ℝ)^a ∧
      ∀ R k : ℕ, 1 ≤ R → P*(T:ℝ)^a ≤ k → (R+1)*k ≤ T →
        (recordFactors d T k).card ≤ (R-1)*k → ∃ i j D, Evidence b x D C T R k i j) :
    Gain family a u := by
  let p := scheme F.val.toRingHom b big
  obtain ⟨c,J,hc,hj,count⟩ := p.count_matches
  let h := max 1 (H*finrank ℚ F)
  let W := max 1 (max P (J*h))
  have ww : 1 ≤ W := le_max_left _ _
  have wh : J*h ≤ W := (le_max_right _ _).trans (le_max_right _ _)
  have wp : P ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have wpos := zero_lt_one.trans_le ww
  apply window_gain ha au hu hc wpos
  have sp : 0 < slack F ‖(b:ℂ)‖ := p.ep
  filter_upwards [count,absorb_errors big cp sp ha,eventually_ge_atTop 1] with R bound absorb rp
  intro T tp d hd m N sizes room few
  obtain ⟨x,hx,low⟩ := witness T tp d hd
  obtain ⟨y,hy,fin,active,other⟩ := coefficients b x
  let U := h*(T:ℝ)^a
  have ta := Real.one_le_rpow (by exact_mod_cast tp : 1 ≤ (T:ℝ)) ha.le
  have tn := zero_le_one.trans ta
  have hr : 1 ≤ (R:ℝ) := by exact_mod_cast rp
  have up : 1 ≤ U := one_le_mul_of_one_le_of_one_le (le_max_left _ _) ta
  have hu' : logHeight₁ x ≤ U := by
    rw [absLogHeight₁_eq,div_le_iff₀ (by exact_mod_cast (finrank_pos (R := ℚ) (M := F)) :
      0 < (finrank ℚ F : ℝ))] at hx
    rw [mul_right_comm] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) tn)
  have large (l : ℕ) (hl : l ∈ range N) : J*R*U ≤ grid m R l := by
    apply le_trans _ (sizes l hl)
    calc
      J*R*U = J*h*R*(T:ℝ)^a := by unfold U; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right wh (Nat.cast_nonneg _)) tn
  have all (l : ℕ) (hl : l ∈ range N) :
      ∃ i j D, p.Match x y R (grid m R l) i j D := by
    let k := grid m R l
    have wr := le_mul_of_one_le_right wpos.le hr
    obtain ⟨i,j,z,e⟩ := low R k rp ((mul_le_mul_of_nonneg_right (wp.trans wr) tn).trans
      (sizes l hl)) (room l hl) (few l hl)
    have rk : R ≤ k := by
      have le := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) R) ww
      exact_mod_cast (le.trans (le_mul_of_one_le_right ((Nat.cast_nonneg R).trans le) ta)).trans
        (sizes l hl)
    have tk := (le_mul_of_one_le_left tn (ww.trans wr)).trans (sizes l hl)
    have rt := rk.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos R)).trans (room l hl))
    obtain ⟨margin,tiny⟩ := absorb T k rt rk tk
    have ht := hu'.trans ((le_mul_of_one_le_left (zero_le_one.trans up)
      (one_le_mul_of_one_le_of_one_le hj hr)).trans (large l hl))
    exact ⟨i,j,z,e.toMatch big hy fin active other ht
      (le_mul_of_one_le_right cp.le (by exact_mod_cast tp)) margin tiny⟩
  choose! i j z good using all
  rw [← card_range N]
  refine bound U up x y hu' (fun v => (hy v).trans hu') (range N) (grid m R) i j z large good ?_
  intro l hl t _ lt
  exact grid_separation rp lt (good l hl).stop le_rfl

#print axioms gain_of_evidence
end CriticalArc.Records

end

/-!
# The finite-record theorems

The field and height constant precede the length quantifier. The input
and lifts can vary for every record. Only the first T letters of a
stream enter recordFactors, and the last lift is at position T.
-/
noncomputable section
namespace CriticalArc.Records
open NumberField Real Filter Finset
open scoped Classical

/-- The steering family uses the absolute height of the actual complex
number. No choice of representation or embedding affects the allowance. -/
def steeringWords (F : IntermediateField ℚ ℂ) (p q : ℕ) (M H a : ℝ)
    (T : ℕ) : Set (ℕ → ℤ) :=
  {d | ∃ (x : ℝ) (g : ℕ → ℤ), (x:ℂ) ∈ F ∧ x ≠ 0 ∧
    absLogHeight₁ (x:ℂ) ≤ H*(T:ℝ)^a ∧ (∀ n ≤ T, |x*((p:ℝ)/q)^n-g n| ≤ M) ∧
    d = digit p q g}

/-- Greedy remainders include the initial condition and the endpoint.
The digit recurrence and distinctness are only required through T. -/
def greedyWords (F : IntermediateField ℚ ℂ) (β H a : ℝ) (T : ℕ) : Set (ℕ → ℤ) :=
  {d | ∃ y : ℕ → ℝ, (y 0:ℂ) ∈ F ∧ y 0 ∈ Set.Icc (0:ℝ) 1 ∧
    absLogHeight₁ (y 0:ℂ) ≤ H*(T:ℝ)^a ∧
    (∀ n < T, y (n+1) = β*y n - ⌊β*y n⌋) ∧
    (∀ i j, i < j → j ≤ T → y i ≠ y j) ∧ d = fun n => ⌊β*y n⌋}

variable {K : IntermediateField ℚ ℂ} [NumberField K]

omit [NumberField K] in
/-- Casting one of the integer lift differences to the working field
is compatible with the absolute value used in the real recurrence. -/
theorem error_norm {x b D : K} {t β z : ℝ}
    (hx : (x:ℂ) = (t:ℂ)) (hb : (b:ℂ) = (β:ℂ)) (hd : (D:ℂ) = (z:ℂ)) (i j : ℕ) :
    ‖(x:ℂ)*((b:ℂ)^j-(b:ℂ)^i)-(D:ℂ)‖ = |t*(β^j-β^i)-z| := by
  rw [hx,hb,hd,← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_sub,
    ← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

/-- In the rational case every embedding fixes the base. The height
cutoff enforces nonvanishing even when q is composite. -/
theorem steering_evidence {p q R k T : ℕ} (hq : 2 ≤ q) (hp : q < p)
    (hc : p.Coprime q) {t M : ℝ} {x : K} (hx : (x:ℂ) = (t:ℂ)) (nx : x ≠ 0)
    (g : ℕ → ℤ) (rem : ∀ n ≤ T, |t*((p:ℝ)/q)^n-g n| ≤ M)
    (height : absLogHeight₁ x < k*log q)
    (rp : 1 ≤ R) (room : (R+1)*k ≤ T)
    (few : (recordFactors (digit p q g) T k).card ≤ (R-1)*k) :
    ∃ i j D, Evidence (F := K) ((p:K)/(q:K)) x D (2*M) T R k i j := by
  have eq : k+(R-1)*k = R*k := by
    rw [Nat.add_comm,← Nat.succ_mul,show (R-1).succ = R by omega]
  rw [Nat.succ_mul,← eq] at room
  obtain ⟨i,j,lo,lt,hi,_,err⟩ := steering_match hq hp hc g room rem few
  let b := (p:K)/q
  have lq := Real.log_pos (by exact_mod_cast (show 1 < q by omega) : (1:ℝ) < q)
  have cast : (b:ℂ) = Complex.ofReal ((p:ℝ)/q) := by
    change K.val ((p:K)/q) = _
    simp
  have vb (v : InfinitePlace K) : v.embedding b = (b:ℂ) := by
    rw [cast]
    simp [b]
  have norm : ‖(b:ℂ)‖ = (p:ℝ)/q := by rw [cast,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have cost := height.trans_le (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (lo.trans lt.le)) lq.le)
  refine ⟨i,j,((g j-g i:ℤ):K),lo,lt,hi.trans_eq eq,
    fun v => v.apply_intCast_le_one _,steering_nonzero hq hp hc nx lt cost _,?_,?_,?_⟩
  · have vd : (((g j-g i:ℤ):K):ℂ) = Complex.ofReal ((g j:ℝ)-(g i:ℝ)) := by
      change K.val ((g j-g i:ℤ):K) = _
      simp
    change ‖(x:ℂ)*((b:ℂ)^j-(b:ℂ)^i)-(((g j-g i:ℤ):K):ℂ)‖ ≤ 2*M/‖(b:ℂ)‖^k
    rw [error_norm hx cast vd,norm]
    exact err
  · intro v _
    refine ⟨vb v,?_⟩
    change _ = K.val ((g j-g i:ℤ):K)
    simp
  · intro v small
    have big : 1 < v b := by
      rw [← v.norm_embedding_eq,vb,norm]
      exact (one_lt_div (by exact_mod_cast (show 0 < q by omega) : (0:ℝ) < q)).mpr
        (by exact_mod_cast hp)
    exact (big.not_ge small).elim

/-- A repeated greedy factor gives an integral Horner difference.
The other expanding embeddings see the identical digit polynomial. -/
theorem greedy_evidence {b x : K} {β : ℝ} (hb : (b:ℂ) = (β:ℂ)) (big : 1 < β)
    (alg : IsIntegral ℤ b) (small : SmallConjugates β)
    {T R k : ℕ} (y : ℕ → ℝ) (hx : (x:ℂ) = (y 0:ℂ)) (init : y 0 ∈ Set.Icc (0:ℝ) 1)
    (step : ∀ n < T, y (n+1) = β*y n - ⌊β*y n⌋)
    (distinct : ∀ i j, i < j → j ≤ T → y i ≠ y j)
    (rp : 1 ≤ R) (room : (R+1)*k ≤ T)
    (few : (recordFactors (fun n => ⌊β*y n⌋) T k).card ≤ (R-1)*k) :
    ∃ i j D, Evidence b x D (2*β) T R k i j := by
  have eq : k+(R-1)*k = R*k := by
    rw [Nat.add_comm,← Nat.succ_mul,show (R-1).succ = R by omega]
  rw [Nat.succ_mul,← eq] at room
  obtain ⟨rem,dig⟩ := greedy_bounds big y init step
  obtain ⟨i,j,lo,lt,hi,ne,err⟩ := greedy_match big y rfl step rem distinct room few
  let d (n : ℕ) := ⌊β*y n⌋
  let D := digitsAt b d j - digitsAt b d i
  have vd : (D:ℂ) = ((horner β d j-horner β d i:ℝ):ℂ) := by
    change K.val.toRingHom (digitsAt b d j - digitsAt b d i) = _
    rw [map_sub,map_digits,map_digits,show K.val.toRingHom b = (β:ℂ) from hb,
      digits_real,digits_real,Complex.ofReal_sub]
  have hn := error_norm hx hb vd i j
  have bp := zero_lt_one.trans big
  refine ⟨i,j,D,lo,lt,hi.trans_eq eq,
    integral_bound ((digits_integral alg d j).sub (digits_integral alg d i)),?_,?_,?_,?_⟩
  · intro zero
    have eq0 := congrArg K.val zero
    rw [map_sub,map_mul,map_sub,map_pow,map_pow,map_zero] at eq0
    have pos : 0 < ‖K.val x*(K.val b^j-K.val b^i)-K.val D‖ := ne.trans_eq hn.symm
    rw [eq0,norm_zero] at pos
    exact lt_irrefl _ pos
  · rw [hn,hb,Complex.norm_real,Real.norm_of_nonneg bp.le]
    exact err.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · intro v h
    have fixed := fixes_base hb small v h
    refine ⟨fixed,?_⟩
    rw [vd]
    unfold D
    rw [map_sub,map_digits,map_digits,fixed,hb,digits_real,digits_real,Complex.ofReal_sub]
  · intro v h
    have h1 (n : ℕ) (hn : n ≤ T) : v (digitsAt b d n) ≤ β*T :=
      (digits_tame v h dig n hn).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) bp.le)
    exact (v.1.sub_le_add _ _).trans ((add_le_add (h1 j (by omega)) (h1 i (by omega))).trans_eq
      (by ring))

/-- The quantitative steering bound for arbitrary admissible lifts.
The fixed number field is allowed to have complex places. -/
theorem steering_gain (F : IntermediateField ℚ ℂ) [NumberField F]
    {p q : ℕ} (hq : 2 ≤ q) (hp : q < p) (hc : p.Coprime q)
    {M H a u : ℝ} (mp : 0 < M) (_hh : 0 < H) (ha : 0 < a) (au : a < u) (hu : u < 1) :
    Gain (steeringWords F p q M H a) a u := by
  obtain ⟨E,nf,norm,le,_⟩ := normal_over F (β := 0) isIntegral_zero
  let b := (p:E)/q
  have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have big : 1 < ‖(b:ℂ)‖ := by
    have cast : (b:ℂ) = Complex.ofReal ((p:ℝ)/q) := by
      change E.val ((p:E)/q) = _
      simp
    rw [cast,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact (one_lt_div qp).mpr (by exact_mod_cast hp)
  let P := (H+1)/log q
  apply gain_of_evidence (H := H) (C := 2*M) big ha au hu (by positivity) P
  rintro T tp _ ⟨t,g,tf,nt,ht,rem,rfl⟩
  let x : E := ⟨t,le tf⟩
  have hx : absLogHeight₁ x ≤ H*(T:ℝ)^a := by
    rw [← absLogHeight₁_comp E.val x]
    exact ht
  have nx : x ≠ 0 := fun z => nt (Complex.ofReal_eq_zero.mp
    (show (t:ℂ) = 0 from (congrArg E.val z).trans (map_zero _)))
  refine ⟨x,hx,?_⟩
  intro R k rp size room few
  have lq := Real.log_pos (by exact_mod_cast (show 1 < q by omega) : (1:ℝ) < q)
  have tp' : 0 < (T:ℝ) := by exact_mod_cast tp
  have cost : absLogHeight₁ x < k*log q := by
    unfold P at size
    rw [div_mul_eq_mul_div,div_le_iff₀ lq] at size
    linarith [Real.rpow_pos_of_pos tp' a]
  exact steering_evidence hq hp hc (show (x:ℂ) = (t:ℂ) from rfl) nx g rem cost rp room few

/-- The quantitative greedy bound, including bases with conjugates
on the unit circle. The original field need not contain the base. -/
theorem greedy_gain (F : IntermediateField ℚ ℂ) [NumberField F]
    {β H a u : ℝ} (big : 1 < β) (alg : IsIntegral ℤ (β:ℂ)) (small : SmallConjugates β)
    (ha : 0 < a) (au : a < u) (hu : u < 1) :
    Gain (greedyWords F β H a) a u := by
  obtain ⟨E,nf,norm,le,mem⟩ := normal_over F (β := (β:ℂ)) alg.tower_top
  let b : E := ⟨(β:ℂ),mem⟩
  have eq : (b:ℂ) = (β:ℂ) := rfl
  have bp := zero_lt_one.trans big
  have grow : 1 < ‖(b:ℂ)‖ := by rw [eq,Complex.norm_real,Real.norm_of_nonneg bp.le]; exact big
  have integral : IsIntegral ℤ b := by
    apply (isIntegral_algebraMap_iff (A := E) (B := ℂ)).mp
    exact alg
  apply gain_of_evidence (H := H) (C := 2*β) grow ha au hu (by positivity) 1
  rintro T tp _ ⟨y,mem,init,ht,step,distinct,rfl⟩
  let x : E := ⟨(y 0:ℂ),le mem⟩
  refine ⟨x,?_,?_⟩
  · rw [← absLogHeight₁_comp E.val x]
    exact ht
  · intro R k rp _ room few
    exact greedy_evidence eq big integral small y rfl init step distinct rp room few

#print axioms steering_gain
#print axioms greedy_gain
end CriticalArc.Records

end

/-!
# Passing a finite power-window gain to an infinite word

The consequences use arbitrarily late strict inequalities. This also
covers unbounded ratios, where a real-valued limsup would lose the
information. No density assertion about successful lengths is needed.
-/
noncomputable section
namespace CriticalArc.Records
open Cobham Real Filter Finset
open scoped Classical

/-- The finite-record count is a lower bound on the full complexity.
Bounded integer digits ensure the ncard of the range is meaningful. -/
theorem count_le_infinite (d : ℕ → ℤ) {M : ℝ} (bound : ∀ n, |(d n:ℝ)| ≤ M)
    (T k : ℕ) : (recordFactors d T k).card ≤ complexity d k := by
  obtain ⟨Z,hZ⟩ := exists_nat_gt M
  let A := ↥(Finset.Icc (-(Z:ℤ)) (Z:ℤ))
  have letters (n : ℕ) : d n ∈ Finset.Icc (-(Z:ℤ)) (Z:ℤ) := by
    exact mem_Icc.mpr (by exact_mod_cast abs_le.mp ((bound n).trans hZ.le))
  have fin : (Set.range (factorAt d k)).Finite := by
    refine (Set.finite_range (fun x : Fin k → A => fun j => (x j).val)).subset ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨fun j => ⟨_,letters (i+j.val)⟩,rfl⟩
  have sub : ↑(recordFactors d T k) ⊆ Set.range (factorAt d k) := by
    intro z hz
    obtain ⟨i,_,e⟩ := mem_image.mp hz
    exact ⟨i,e⟩
  simpa only [Set.ncard_coe_finset,complexity] using Set.ncard_le_ncard sub fin

/-- Positive limsup in the natural normalization, and unbounded
limsup for every smaller log exponent. Both statements are phrased
without requiring the existence of a finite limit superior. -/
def InfiniteGain (d : ℕ → ℤ) : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
    c < (complexity d k:ℝ)*log (log k)/(k*√(log k))) ∧
  (∀ η : ℝ, η < 1/2 → ∀ B : ℝ, ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
    B < (complexity d k:ℝ)/(k*(log k)^η))

/-- Any positive lower limsup at the square-root scale beats every
fixed smaller log power. The variable of the little-o estimate is log k. -/
theorem log_powers (d : ℕ → ℤ)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
      c < (complexity d k:ℝ)*log (log k)/(k*√(log k))) : InfiniteGain d := by
  refine ⟨h,?_⟩
  obtain ⟨c,cp,hit⟩ := h
  intro η less B N
  let D := max 1 B
  have dp : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have grow := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall := (isLittleO_log_rpow_atTop (sub_pos.mpr less)).bound (div_pos cp dp)
  obtain ⟨m,hm⟩ := eventually_atTop.1
    ((grow.eventually hsmall).and (grow.eventually_gt_atTop 1))
  obtain ⟨k,hk,high⟩ := hit (max (max N 1) m)
  obtain ⟨low,kl⟩ := hm k (by omega)
  change 1 < log k at kl
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have lp := zero_lt_one.trans kl
  have ll := log_pos kl
  change ‖log (log k)‖ ≤ c/D*‖(log k)^(1/2-η)‖ at low
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ll,abs_of_pos (rpow_pos_of_pos lp _),
    rpow_sub lp,← Real.sqrt_eq_rpow] at low
  rw [lt_div_iff₀ (by positivity)] at high
  refine ⟨k,by omega,(le_max_right 1 B).trans_lt ((lt_div_iff₀ (by positivity)).mpr ?_)⟩
  apply lt_of_mul_lt_mul_right _ ll.le
  have pay : D*log (log k)*(log k)^η ≤ c*√(log k) := by
    field_simp at low
    linarith
  linarith [mul_le_mul_of_nonneg_left pay kp.le]

/-- The successful length tends to infinity since it is at least T^a.
For large T the loss on replacing log log T by log log k is at most
a factor of two, even for a very small positive a. -/
theorem Gain.infinite {family : ℕ → Set (ℕ → ℤ)} {a b M : ℝ}
    (gain : Gain family a b) (ha : 0 < a) (hb : b < 1) (d : ℕ → ℤ)
    (letters : ∀ n, |(d n:ℝ)| ≤ M) (member : ∀ᶠ T : ℕ in atTop, d ∈ family T) :
    InfiniteGain d := by
  obtain ⟨c,cp,hit⟩ := gain
  apply log_powers
  refine ⟨c/2,by positivity,?_⟩
  intro N
  have nat := tendsto_natCast_atTop_atTop (R := ℝ)
  have grow := Real.tendsto_log_atTop.comp nat
  have both : ∀ᶠ T : ℕ in atTop, d ∈ family T ∧ 1 < (T:ℝ) ∧
      (N:ℝ) ≤ (T:ℝ)^a ∧ max 1 (-(2*log a)) ≤ log (log T) :=
    member.and ((nat.eventually_gt_atTop 1).and
      (((tendsto_rpow_atTop ha).comp nat |>.eventually_ge_atTop N).and
        ((Real.tendsto_log_atTop.comp grow).eventually_ge_atTop _)))
  obtain ⟨T,ok,mem,tp,nt,limit⟩ := (hit.and both).exists
  obtain ⟨k,lo,hi,win⟩ := ok d mem
  have pp := zero_lt_one.trans tp
  have tk := log_pos tp
  have kp : 0 < (k:ℝ) := (rpow_pos_of_pos pp a).trans_le lo
  have kt := hi.trans ((rpow_le_rpow_of_exponent_le tp.le hb.le).trans_eq (rpow_one _))
  have ll := log_le_log (rpow_pos_of_pos pp a) lo
  rw [log_rpow pp] at ll
  have lp := (mul_pos ha tk).trans_le ll
  have l := log_le_log (mul_pos ha tk) ll
  rw [log_mul ha.ne' tk.ne'] at l
  have half : log (log T) ≤ 2*log (log k) := by linarith [(max_le_iff.mp limit).2]
  have den := zero_lt_one.trans_le (max_le_iff.mp limit).1
  have high := win.trans_le (Nat.cast_le (α := ℝ) |>.mpr (count_le_infinite d letters T k))
  rw [div_lt_iff₀ den] at high
  refine ⟨k,by exact_mod_cast nt.trans lo,(lt_div_iff₀ (by positivity)).mpr ?_⟩
  have root := Real.sqrt_le_sqrt (log_le_log kp kt)
  linarith [mul_le_mul_of_nonneg_left root (mul_pos cp kp).le,
    mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α := ℝ) (complexity d k))]

#print axioms Gain.infinite
end CriticalArc.Records

end

/-!
# Infinite steering words and greedy expansions

Fixing the input permits a constant height bound times T^(1/3).
We take the upper endpoint T^(2/3) and then forget the window.
-/
noncomputable section
namespace CriticalArc.Records
open NumberField Real Filter

/-- Any real algebraic number is contained in a fixed complex number
field. This field is chosen before varying the record length. -/
theorem input_field {x : ℝ} (alg : IsAlgebraic ℚ x) :
    ∃ F : IntermediateField ℚ ℂ, NumberField F ∧ (x:ℂ) ∈ F := by
  let F := IntermediateField.adjoin ℚ {(x:ℂ)}
  have : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional
    (alg.algHom Complex.ofRealHom.toRatAlgHom).isIntegral
  exact ⟨F,NumberField.of_module_finite ℚ F,IntermediateField.subset_adjoin ℚ _
    (Set.mem_singleton _)⟩

/-- A single positive allowance works at all positive lengths. -/
theorem fixed_height (x : ℝ) {T : ℕ} (tp : 1 ≤ T) :
    absLogHeight₁ (x:ℂ) ≤ (|absLogHeight₁ (x:ℂ)|+1)*(T:ℝ)^(1/3:ℝ) :=
  (show absLogHeight₁ (x:ℂ) ≤ |absLogHeight₁ (x:ℂ)|+1 by linarith [le_abs_self (absLogHeight₁ (x:ℂ))]).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (by exact_mod_cast tp) (by norm_num)))

/-- Both strict subsequence lower bounds for any fixed algebraic
nonzero real multiplier and any infinite bounded-remainder lift. -/
theorem steering_infinite {p q : ℕ} (hq : 2 ≤ q) (hp : q < p) (hc : p.Coprime q)
    {x M : ℝ} (alg : IsAlgebraic ℚ x) (nx : x ≠ 0) (mp : 0 < M)
    (g : ℕ → ℤ) (rem : ∀ n, |x*((p:ℝ)/q)^n-g n| ≤ M) : InfiniteGain (digit p q g) := by
  obtain ⟨F,nf,mem⟩ := input_field alg
  let H := |absLogHeight₁ (x:ℂ)|+1
  have gain := steering_gain F hq hp hc mp (H := H) (a := 1/3) (u := 2/3)
    (by unfold H; positivity) (by norm_num) (by norm_num) (by norm_num)
  apply gain.infinite (by norm_num) (by norm_num) _ (M := ((p:ℝ)+q)*M)
  · intro i
    exact bounded_letters (digit p q g) _ (i+1) (fun j _ => rem j)
      (fun j _ => remainder_step (by omega : 0 < q) x g j) i (by omega)
  · filter_upwards [eventually_ge_atTop 1] with T tp
    exact ⟨x,g,mem,nx,fixed_height x tp,fun n _ => rem n,rfl⟩

/-- Equality of any two remainders propagates indefinitely by
determinism, and would make the digit sequence eventually periodic. -/
theorem distinct_of_aperiodic {β : ℝ} (y : ℕ → ℝ)
    (step : ∀ n, y (n+1) = β*y n - ⌊β*y n⌋)
    (aper : ¬ ∃ m p : ℕ, 0 < p ∧ ∀ n ≥ m, ⌊β*y (n+p)⌋ = ⌊β*y n⌋)
    {i j : ℕ} (lt : i < j) : y i ≠ y j := by
  intro eq
  apply aper
  refine ⟨i,j-i,by omega,?_⟩
  have repeatEq (k : ℕ) : y (j+k) = y (i+k) := by
    induction k with
    | zero => exact eq.symm
    | succ k ih =>
      rw [← Nat.add_assoc,← Nat.add_assoc,step,step (i+k),ih]
  intro n hn
  have h : y (n+(j-i)) = y n := by
    convert repeatEq (n-i) using 2 <;> omega
  rw [h]

/-- Both strict subsequence lower bounds for non-eventually-periodic
greedy expansions of a fixed algebraic input. -/
theorem greedy_infinite {β : ℝ} (big : 1 < β) (alg : IsIntegral ℤ (β:ℂ))
    (small : SmallConjugates β) (y : ℕ → ℝ)
    (init : y 0 ∈ Set.Icc (0:ℝ) 1) (input : IsAlgebraic ℚ (y 0))
    (step : ∀ n, y (n+1) = β*y n - ⌊β*y n⌋)
    (aper : ¬ ∃ m p : ℕ, 0 < p ∧ ∀ n ≥ m, ⌊β*y (n+p)⌋ = ⌊β*y n⌋) :
    InfiniteGain (fun n => ⌊β*y n⌋) := by
  obtain ⟨F,nf,mem⟩ := input_field input
  have gain := greedy_gain F big alg small (H := |absLogHeight₁ (y 0:ℂ)|+1)
    (a := 1/3) (u := 2/3) (by norm_num) (by norm_num) (by norm_num)
  apply gain.infinite (by norm_num) (by norm_num) _ (M := β)
  · intro i
    exact (greedy_bounds big y (T := i+1) init (fun j _ => step j)).2 i (by omega)
  · filter_upwards [eventually_ge_atTop 1] with T tp
    exact ⟨y,mem,init,fixed_height _ tp,fun n _ => step n,
      fun i j lt _ => distinct_of_aperiodic y step aper lt,rfl⟩

#print axioms steering_infinite
#print axioms greedy_infinite
end CriticalArc.Records
