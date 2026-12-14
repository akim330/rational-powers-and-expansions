import Proofs.NumberTheory.RecordComplexity

/-!
# Two asymptotic consequences for rational powers

The first result turns the discrete logarithmic escape count into
the real logarithm bound with one constant for all multipliers.
The second specializes the finite-record threshold to an infinite
word, with no integrality condition on the multiplier.
-/
noncomputable section
namespace CriticalArc
open Real Filter Cobham
open scoped Classical
variable {p q : ℕ}

/-- The truncations in the integer logarithm lose at most log(BH).
Once N ≥ (BH)² this is at most half the available logarithm. -/
theorem discrete_log_lower {B H N : ℕ} (bp : 1 < B) (hp : 0 < H)
    (big : (B*H)^2 ≤ N) :
    (2*log B)⁻¹ * log N ≤ (Nat.log B (N/H) : ℝ) := by
  have bl : 1 < (B : ℝ) := by exact_mod_cast bp
  have lp := log_pos bl
  have nb : 0 < B := by omega
  have pn : 0 < N := lt_of_lt_of_le (by positivity) big
  let k := Nat.log B (N/H)
  have next : N < B^(k+1)*H := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_pow_succ_log_self bp _)
  have nle : (N : ℝ) ≤ (B : ℝ) ^ k * ((B : ℝ)*H) := by
    rw [← mul_assoc,← pow_succ]
    exact_mod_cast next.le
  have nlo : ((B : ℝ)*H)^2 ≤ N := by exact_mod_cast big
  have h := log_le_log (by positivity) nle
  have h' := log_le_log (by positivity) nlo
  rw [log_mul (by positivity) (by positivity),log_pow] at h
  rw [log_pow,Nat.cast_ofNat] at h'
  rw [inv_mul_le_iff₀ (by positivity)]
  change _ ≤ _ * (k : ℝ)
  linarith

/-- **FLP Corollary 1.2.** The same positive c works for all nonzero
real multipliers. The threshold may depend on the multiplier and is
uniform over every real left endpoint, which gives the stated infimum. -/
theorem logarithmic_lower (hq : 2 ≤ q) (hp : q < p) (hc : p.Coprime q) :
    ∃ c : ℝ, 0 < c ∧ ∀ ξ : ℝ, ξ ≠ 0 → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s : ℝ,
      c * log N ≤ (((Finset.range N).filter fun j =>
        ¬ InArc s (1/(p : ℝ)) (ξ * ((p : ℝ)/q)^j)).card : ℝ) := by
  obtain ⟨B,bp,many⟩ := Uniform.logarithmic_escapes hq hp hc
  have lp := log_pos (show 1 < (B : ℝ) by exact_mod_cast bp)
  refine ⟨(2*log B)⁻¹,by positivity,fun ξ ne => ?_⟩
  obtain ⟨H,pos,counts⟩ := many ξ ne
  refine ⟨max H ((B*H)^2),fun N large s => ?_⟩
  obtain ⟨S,card,all⟩ := counts N (le_trans (le_max_left _ _) large) s
  refine (discrete_log_lower bp pos (le_trans (le_max_right _ _) large)).trans ?_
  rw [← card]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro j hj
  obtain ⟨_,lt,miss⟩ := all j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,miss⟩

/-- A fixed nonzero multiplier lies in an exponential height window
for every n ≥ 1. The threshold can therefore be applied with L = K n. -/
theorem infinite_remainders (hq : 2 ≤ q) (hp : q < p) (hc : p.Coprime q)
    {M : ℝ} (mp : 0 < M) {ξ : ℝ} (ne : ξ ≠ 0) (g : ℕ → ℤ)
    (rem : ∀ j, |ξ*((p : ℝ)/q)^j-g j| ≤ M) :
    Tendsto (fun n => (complexity (digit p q g) n : ℝ)/n) atTop atTop := by
  let H := |log (|ξ|)| + 1
  have pos : 0 < H := by unfold H;positivity
  -- The range of the infinite factor map is finite by the common
  -- integer digit bound. This matters since ncard alone cannot express it.
  obtain ⟨Z,hZ⟩ := exists_nat_gt (((p : ℝ)+q)*M)
  let d := digit p q g
  let A := ↥(Finset.Icc (-(Z : ℤ)) (Z : ℤ))
  have bound (i : ℕ) : d i ∈ Finset.Icc (-(Z : ℤ)) (Z : ℤ) := by
    have h : |(d i : ℝ)| ≤ Z := (Records.bounded_letters d _ (i+1) (fun j _ => rem j)
      (fun a _ => Records.remainder_step (by omega : 0 < q) ξ g a) i (by omega)).trans hZ.le
    exact Finset.mem_Icc.mpr (by exact_mod_cast abs_le.mp h)
  apply tendsto_atTop.2
  intro b
  obtain ⟨C,cb⟩ := exists_nat_gt b
  obtain ⟨K,kp,threshold⟩ := record_threshold hq hp hc pos mp C
  filter_upwards [eventually_ge_atTop K] with n hn
  have large : (1 : ℝ) ≤ n := by exact_mod_cast kp.trans hn
  have le : |log (|ξ|)| ≤ H*n := (show |log (|ξ|)| ≤ H by unfold H;linarith).trans
    (le_mul_of_one_le_right pos.le large)
  have low : exp (-H*n) ≤ |ξ| := (le_log_iff_exp_le (abs_pos.mpr ne)).mp
    (by linarith [(abs_le.mp le).1])
  have high := (log_le_iff_le_exp (abs_pos.mpr ne)).mp (abs_le.mp le).2
  have many := threshold n hn (K*n) le_rfl ξ g low high (fun i _ => rem i)
  have fin : (Set.range (factorAt d n)).Finite := by
    refine (Set.finite_range (fun x : Fin n → A => fun j => (x j).val)).subset ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨fun j => ⟨_,bound (i+j.val)⟩,rfl⟩
  have sub : ↑(recordFactors d (K*n) n) ⊆ Set.range (factorAt d n) := by
    intro z hz
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp hz
    exact ⟨i,e⟩
  have h := Set.ncard_le_ncard sub fin
  rw [Set.ncard_coe_finset] at h
  refine cb.le.trans ((le_div_iff₀ (zero_lt_one.trans_le large)).mpr ?_)
  exact_mod_cast many.le.trans h

#print axioms discrete_log_lower
#print axioms logarithmic_lower
#print axioms infinite_remainders
end CriticalArc
