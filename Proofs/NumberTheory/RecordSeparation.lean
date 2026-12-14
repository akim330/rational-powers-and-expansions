import Proofs.NumberTheory.RecordEstimates
import Proofs.NumberTheory.RecordForms

/-!
# A sequence of low-complexity lift records is impossible

All records use one fixed finite alphabet, after padding beyond their
last actual error. Compression is applied before choosing the precision.
At each fixed precision the chosen prefix eventually lies inside the
actual record, so no estimate uses an artificial digit.
-/
noncomputable section
namespace CriticalArc.Records
open NumberField _root_.Height Real Filter Cobham
open scoped Classical

variable {p q : ℕ}

/-- Scale N k grows at least as fast as k+1. The true record length
must dominate (k+1) times that scale. This is why a variable family of
prefix lengths can still be chosen after the dictionary. -/
theorem no_records {A : Type} [Fintype A] (hq : 2 ≤ q) (hp : q < p) (hc : p.Coprime q)
    (w : ℕ → ℕ → A) (f : A → ℚ) (N L : ℕ → ℕ) (x : ℕ → ℝ) (g : ℕ → ℕ → ℤ)
    (M R : ℝ) (nn : 0 ≤ R) (a C : ℕ)
    (large : ∀ k, k+1 ≤ N k) (room : ∀ k, (k+1)*N k ≤ L k)
    (few : ∀ k, complexity (w k) (3*N k) ≤ C*N k)
    (trueDigits : ∀ k j, j < L k → f (w k j) = (digit p q (g k) j : ℚ))
    (start : ∀ k, logHeight₁ ((p : ℚ)*g k 0) ≤ R*N k)
    (low : ∀ k, ((q : ℝ)/p)^(a*N k) ≤ |x k|)
    (rem : ∀ k j, j ≤ L k → |x k*((p : ℝ)/q)^j-g k j| ≤ M) : False := by
  have pp : 0 < p := by omega
  have qp : 0 < q := by omega
  let t := (q : ℚ)/p
  have nt : t ≠ 0 := by unfold t; positivity
  let r := (q : ℝ)/p
  have rp : 0 < r := by unfold r; positivity
  have small : r < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hp)
  let F := hyperfilter ℕ
  have free : (F : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  let u := InfinitePlace.mk (Rat.castHom ℂ)
  have realSmall : u t < 1 := by
    rw [real_eval]
    simp only [t,Rat.cast_div,Rat.cast_natCast]
    change |r| < 1
    rwa [abs_of_pos rp]
  obtain ⟨v,finiteSmall⟩ := contracting hq hc
  let z (k : ℕ) := (p : ℤ) * g k 0
  have hz (k : ℕ) : (z k : ℚ) = (p : ℚ)*g k 0 := by simp [z]
  choose blocks size paths using fun k =>
    compress (w k) C (N k) ((Nat.succ_pos k).trans_le (large k)) (few k)
  let U (j : BlockKey C A) (k : ℕ) := blocks k j
  have short (j k) : (U j k).length ≤ (C+1)*N k := (size k j).2
  have pos (j k) : 0 < (U j k).length := (size k j).1
  let D := binomials t U Finset.univ
  obtain ⟨_,V,_,atV⟩ := binomials_bounds t U pos v.val finiteSmall
  obtain ⟨W,_,wp,atU⟩ := binomials_bounds t U pos u.val realSmall
  obtain ⟨S,H,units,hn,bounds⟩ := coordinate_bounds t N nt z f U (C+1) short
    R nn (fun k => by rw [hz];exact start k)
  have decay := (tendsto_pow_atTop_nhds_zero_of_lt_one rp.le small).mul_const M
  rw [zero_mul] at decay
  obtain ⟨cut,negligible⟩ := eventually_atTop.mp
    (decay.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num))
  refine no_separation_at F t N free large v.val (.inr ⟨v,rfl⟩) u.val (.inl ⟨u,rfl⟩)
    nt finiteSmall realSmall S units H hn (coordinates t z f U) bounds ?_
  intro B hB
  let b := B+a
  have late : ∀ᶠ k in F, b ≤ N k :=
    ((eventually_ge_atTop b).filter_mono free).mono fun k hk =>
      hk.trans ((Nat.le_succ k).trans (large k))
  obtain ⟨m,ok⟩ := choose_offsets F (late.mono fun k hk => paths k b hk)
  let P (k : ℕ) := prefixValue t (f ∘ w k) (m k)
  let Y (k : ℕ) := t^(-((a*N k : ℕ) : ℤ)) * ((z k : ℚ) + P k)
  refine ⟨fun k => D k * Y k,V,W*(1/2),mul_pos wp (by norm_num),
    record_mem t N F z w f U (C+1) (b+(C+1)) (2*(b*(C+2))) a short m
      (ok.mono fun _ h => h.2),?_⟩
  filter_upwards [ok,(eventually_ge_atTop (max (b+(C+1)) cut)).filter_mono free]
    with k good high
  have fit : m k ≤ L k := good.2.1.trans
    ((Nat.mul_le_mul_right _ (by omega : b+(C+1) ≤ k+1)).trans (room k))
  have far : B*N k + a*N k ≤ m k := by rw [← Nat.add_mul]; exact good.1
  have cost : r^(m k-a*N k)*M ≤ 1/2 := by
    have le := Nat.le_mul_of_pos_left (N k) hB
    have := large k
    exact (negligible _ (by omega)).le
  have eq : P k = prefixValue t (fun j => (digit p q (g k) j : ℚ)) (m k) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.comp_apply,trueDigits k j ((Finset.mem_range.mp hj).trans_le fit)]
  have evalY : Y k = t^(-((a*N k : ℕ) : ℤ)) * ((p : ℚ)*t^(m k)*g k (m k)) := by
    unfold Y
    rw [eq,hz,telescope pp]
  have est := prefix_estimates hq hp v finiteSmall u (g k) far (low k) (rem k _ fit) cost
  rw [map_mul v.val (D k) (Y k),map_mul u.val (D k) (Y k),evalY]
  exact ⟨mul_le_mul (atV k).2 est.1 (apply_nonneg _ _) ((apply_nonneg _ _).trans (atV k).2),
    mul_le_mul (atU k).1 est.2 (by norm_num) (apply_nonneg _ _)⟩

#print axioms no_records
end CriticalArc.Records
