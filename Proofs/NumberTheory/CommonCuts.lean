import Proofs.NumberTheory.BlockDenominators
import Proofs.NumberTheory.TailCriterion

/-!
# Comparison with a common cut

Compress each component separately. At a contracting place the total
correction from the common cut to the individual endpoints is of the
same order as the power at the cut. This lets us use the combined
recurrence without requiring that all the endpoints coincide.
-/
noncomputable section
namespace Cobham
open Filter NumberField
variable {I A K : Type} [Fintype I] [Fintype A] [Field K]

/-- Letterwise parallel reading and summation keep all coefficients
inside the individual digit assignments. -/
def parallel (w : I → ℕ → A) (j : ℕ) (i : I) := w i j
def combine (f : I → A → K) (a : I → A) := ∑ i, f i (a i)

/-- A finite alphabet bounds every finite evaluation at any contracting
place by a geometric series, including non-Archimedean places. -/
theorem value_bound (f : A → K) (t : K) (v : AbsoluteValue K ℝ) (small : v t < 1) :
    ∃ L : ℝ, ∀ V : List A, v (value f t V) ≤ L := by
  obtain ⟨M,hm⟩ := Finite.bddAbove_range fun a => v (f a)
  let L := max 0 M / (1-v t)
  have pos := sub_pos.mpr small
  have eq : L * (1-v t) = max 0 M := div_mul_cancel₀ _ pos.ne'
  refine ⟨L,fun V => ?_⟩
  induction V with
  | nil => rw [value,map_zero]; exact div_nonneg (le_max_left _ _) pos.le
  | cons a V ih =>
    rw [value]
    refine (map_add_le_add v _ _).trans ?_
    rw [map_mul]
    linarith [mul_le_mul_of_nonneg_left ih (v.nonneg t),
      (hm (Set.mem_range_self a)).trans (le_max_right 0 M)]

/-- The discrepancy is a sum of finite blocks all beginning at the
same exponent l. The bound does not depend on any later endpoints. -/
theorem cut_bound (w : I → ℕ → A) (f : I → A → K)
    (t : K) (v : AbsoluteValue K ℝ) (small : v t < 1) :
    ∃ L : ℝ, ∀ (l : ℕ) (m : I → ℕ), (∀ i, l ≤ m i) →
      v ((∑ i, prefixValue t (f i ∘ w i) (m i)) -
        prefixValue t (combine f ∘ parallel w) l) ≤ L * v t ^ l := by
  choose c h using fun i => value_bound (f i) t v small
  refine ⟨∑ i, c i,fun l m hm => ?_⟩
  have sum : prefixValue t (combine f ∘ parallel w) l =
      ∑ i, prefixValue t (f i ∘ w i) l := by
    simp only [prefixValue,Function.comp_apply,combine,parallel,Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [sum,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (v.sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have cut := block_split (f i) t (w i) l (m i-l)
  rw [Nat.add_sub_of_le (hm i)] at cut
  rw [cut,add_sub_cancel_left,map_mul,map_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (h i _) (pow_nonneg (v.nonneg _) _)

/-- Fix the common scales before the precision. The assumed block
counts refer to the original individual words, with no joint bound. -/
def commonScales (w : I → ℕ → A) (C : ℕ) (N : ℕ → ℕ) : Prop :=
  (∀ k, k+1 ≤ N k) ∧ ∀ i k, complexity (w i) (3*N k) ≤ C*N k

variable [NumberField K] {t x : K} {C : ℕ} {N : ℕ → ℕ}

/-- The arithmetic step for several words. Work in a number field
containing the proposed sum. Failure at one place supplies a lower
bound for every sufficiently late common cut. -/
theorem common_tails_bounded (ι : K →+* ℂ) (nt : t ≠ 0) (small : ‖ι t‖ < 1)
    (w : I → ℕ → A) (f : I → A → K) (good : commonScales w C N)
    (sum : HasSum (fun j => ι (combine f (parallel w j)) * ι t ^ j) (ι x))
    (u : AbsoluteValue K ℝ) (place : IsPlace u) (other : u t < 1) :
    ∃ M : ℝ, ∀ j, u (tails t⁻¹ (combine f) (parallel w) x j) ≤ M := by
  classical
  by_contra fail
  let F := hyperfilter ℕ
  have free : (F : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  let v := InfinitePlace.mk ι
  let g := combine f ∘ parallel w
  let T := tails t⁻¹ (combine f) (parallel w) x
  have big : 1 < ‖ι t⁻¹‖ := by
    rw [map_inv₀, norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr ((map_ne_zero_iff ι ι.injective).mpr nt))).mpr small
  have ub : 1 < u t⁻¹ := by
    rw [map_inv₀]
    exact (one_lt_inv₀ (u.pos_iff.mpr nt)).mpr other
  obtain ⟨H,_,hv⟩ := original_bound ι t⁻¹ x (parallel w) (combine f) big
    (by simpa only [map_inv₀,inv_inv] using sum)
  obtain ⟨δ,dp,J,hu⟩ := separated_tail u t⁻¹ x (parallel w) (combine f) ub fail
  obtain ⟨L,lv⟩ := cut_bound w f t v.val small
  obtain ⟨R,ru⟩ := cut_bound w f t u other
  -- At the second place the correction is eventually below δ/2.
  have decay := (tendsto_pow_atTop_nhds_zero_of_lt_one (u.nonneg t) other).const_mul R
  rw [mul_zero] at decay
  obtain ⟨cut,hcut⟩ := eventually_atTop.mp (decay.eventually_lt_const (half_pos dp))
  choose blocks size parts using fun i k =>
    compress (w i) C (N k) ((Nat.succ_pos k).trans_le (good.1 k)) (good.2 i k)
  let U (q : I × BlockKey C A) (k : ℕ) := blocks q.1 k q.2
  have short (q k) : (U q k).length ≤ (C+1)*N k := (size q.1 k q.2).2
  have pos (q k) : 0 < (U q k).length := (size q.1 k q.2).1
  let D := binomials t U Finset.univ
  obtain ⟨_,V,_,atV⟩ := binomials_bounds t U pos v.val small
  obtain ⟨W,_,wp,atU⟩ := binomials_bounds t U pos u other
  obtain ⟨S,h,units,hn,bound⟩ := block_bounds t N x nt f U (C+1) good.1 short
  refine no_moving_separation F t N free good.1 v u place nt small other S units h hn
    (blockVector t x f U) bound ?_
  intro B hB
  have late : ∀ᶠ k in F, B ≤ N k :=
    ((eventually_ge_atTop B).filter_mono free).mono fun k hk =>
      hk.trans ((Nat.le_succ k).trans (good.1 k))
  choose m hm using fun i => choose_offsets F (late.mono fun k hk => parts i k B hk)
  let P (k : ℕ) := ∑ i, prefixValue t (f i ∘ w i) (m i k)
  refine ⟨fun k => D k * (x - P k), V*(H+L), W*(δ/2), mul_pos wp (half_pos dp),
    combined_mem F t N x w f U (C+1) (B+(C+1)) (2*(B*(C+2))) short m
      (fun i => (hm i).mono fun _ a => a.2), ?_⟩
  filter_upwards [eventually_all.mpr hm,
    (eventually_ge_atTop (max J cut)).filter_mono free] with k ok high
  let l := B*N k
  have le : k ≤ l := (Nat.le_succ k).trans ((good.1 k).trans (Nat.le_mul_of_pos_left _ hB))
  have after (i) : l ≤ m i k := (ok i).1
  have err : x - prefixValue t g l = t^l * T l := prefix_error nt x _ _ l
  have low : δ ≤ u (x - prefixValue t g l) := by
    rw [err]
    simpa only [inv_inv] using hu l ((le_max_left _ _).trans (high.trans le))
  have smallU : u (P k - prefixValue t g l) < δ/2 :=
    (ru l (fun i => m i k) after).trans_lt (hcut l ((le_max_right _ _).trans (high.trans le)))
  have lower : δ/2 ≤ u (x - P k) := by
    have tri := map_add_le_add u (x - P k) (P k - prefixValue t g l)
    rw [sub_add_sub_cancel] at tri
    linarith
  have upper : v (x-P k) ≤ (H+L) * v t ^ l := by
    have tri := map_sub_le_add v.val (x-prefixValue t g l) (P k-prefixValue t g l)
    rw [sub_sub_sub_cancel_right] at tri
    refine tri.trans ?_
    rw [add_mul,err,map_mul,map_pow,mul_comm]
    exact add_le_add (mul_le_mul_of_nonneg_right (hv l) (pow_nonneg (apply_nonneg _ _) _))
      (lv l (fun i => m i k) after)
  rw [map_mul, map_mul u, mul_assoc]
  exact ⟨mul_le_mul (atV k).2 upper (apply_nonneg _ _)
    ((apply_nonneg _ _).trans (atV k).2),
    mul_le_mul (atU k).1 lower (half_pos dp).le (apply_nonneg _ _)⟩

#print axioms value_bound
#print axioms cut_bound
#print axioms common_tails_bounded
end Cobham
