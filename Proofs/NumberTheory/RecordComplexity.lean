import Proofs.NumberTheory.RecordFactors
import Proofs.NumberTheory.RecordSeparation

/-!
# Superlinear complexity of bounded-remainder records

The uniform statement fixes a proposed complexity slope C and obtains
one threshold K on both n and L/n. The limit formulation then applies
to any sequence tending to infinity, allowing repeated lengths, varying
multipliers and a new arbitrary choice of integral lifts at each index.
-/
noncomputable section
namespace CriticalArc
open Real Filter Cobham Records
open scoped Classical
variable {p q : ℕ}

/-- A uniform form of Theorem 1.4. There is no arithmetic restriction
on the varying real input, and the bound includes both endpoint lifts. -/
theorem record_threshold (hq : 2 ≤ q) (hp : q < p) (hc : p.Coprime q)
    {H M : ℝ} (pos : 0 < H) (mp : 0 < M) (C : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ n ≥ K, ∀ L ≥ K*n, ∀ (x : ℝ) (g : ℕ → ℤ),
      exp (-H*n) ≤ |x| → |x| ≤ exp (H*n) →
      (∀ j ≤ L, |x*((p : ℝ)/q)^j-g j| ≤ M) →
      C*n < (recordFactors (digit p q g) L n).card := by
  by_contra! bad
  have pp : 0 < p := by omega
  have qp : 0 < q := by omega
  choose n hn L hL x g lo hi rem few using fun k : ℕ =>
    bad (3*(k+1)) (by omega)
  let N (k : ℕ) := n k / 3
  have large (k) : k+1 ≤ N k := by unfold N; have := hn k;omega
  have nearby (k) : n k ≤ 5*N k := by unfold N; have := hn k;omega
  have fit (k) : n k ≤ L k :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < 3*(k+1))).trans (hL k)
  have room (k) : (k+1)*N k ≤ L k :=
    (Nat.mul_le_mul (show k+1 ≤ 3*(k+1) by omega) (Nat.div_le_self (n k) 3)).trans (hL k)
  obtain ⟨R,rpos,rbound⟩ := start_bound pp pos mp
  obtain ⟨a,scale⟩ := shift_rate (show 0 < (q : ℝ)/p by positivity)
    ((div_lt_one (by positivity)).mpr (by exact_mod_cast hp)) pos
  obtain ⟨Z,hZ⟩ := exists_nat_gt (((p : ℝ)+q)*M)
  have bounded (k j : ℕ) (hj : j < L k) : |(digit p q (g k) j : ℝ)| ≤ Z := by
    exact (bounded_letters (digit p q (g k)) _ _ (rem k)
      (fun i _ => remainder_step qp (x k) (g k) i) j hj).trans hZ.le
  choose w digits counts using fun k => padded _ _ (bounded k)
  let A := ↥(Finset.Icc (-(Z : ℤ)) (Z : ℤ))
  let f (z : A) := (z.val : ℚ)
  have compressed (k) : complexity (w k) (3*N k) ≤ ((C+1)*5)*N k := by
    have posn : 0 < n k := by have := hn k; omega
    have div : 3*N k ≤ n k := by unfold N;omega
    refine (complexity_mono _ div).trans ((counts k _ posn (fit k)).trans ?_)
    rw [mul_assoc]
    exact (Nat.add_le_add_right (few k) _).trans
      (by rw [← Nat.succ_mul];exact Nat.mul_le_mul_left _ (nearby k))
  refine no_records hq hp hc w f N L x g M R rpos a _ large room compressed
    (fun k j h => congrArg (fun z : ℤ => (z : ℚ)) (digits k j h)) ?_
    (fun k => (scale _ _ (nearby k)).trans (lo k)) rem
  intro k
  refine rbound _ _ (show 1 ≤ N k by have := large k; omega) (nearby k) (x k) _ (hi k) ?_
  simpa using rem k 0 (Nat.zero_le _)

/-- **FLP Theorem 1.4.** Count all length-n windows, overlaps
included. Both lengths may vary along any sequence. -/
theorem bounded_remainders (hq : 2 ≤ q) (hp : q < p) (hc : p.Coprime q)
    {H M : ℝ} (pos : 0 < H) (mp : 0 < M)
    (n L : ℕ → ℕ) (x : ℕ → ℝ) (g : ℕ → ℕ → ℤ)
    (large : Tendsto n atTop atTop)
    (long : Tendsto (fun k => (L k : ℝ)/n k) atTop atTop)
    (low : ∀ k, exp (-H*n k) ≤ |x k|) (high : ∀ k, |x k| ≤ exp (H*n k))
    (rem : ∀ k, ∀ j ≤ L k, |x k*((p : ℝ)/q)^j-g k j| ≤ M) :
    Tendsto (fun k => ((recordFactors (digit p q (g k)) (L k) (n k)).card : ℝ) / n k)
      atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨C,cb⟩ := exists_nat_gt b
  obtain ⟨K,kp,thresh⟩ := record_threshold hq hp hc pos mp C
  filter_upwards [large.eventually (eventually_ge_atTop K),
    long.eventually (eventually_ge_atTop (K : ℝ))] with k hk hl
  have np : (0 : ℝ) < n k := by exact_mod_cast (show 0 < n k by omega)
  have len : K*n k ≤ L k := by exact_mod_cast (le_div_iff₀ np).mp hl
  have count := thresh _ hk _ len _ (g k) (low k) (high k) (rem k)
  exact cb.le.trans ((le_div_iff₀ np).mpr (by exact_mod_cast count.le))

#print axioms recordFactors
#print axioms record_threshold
#print axioms bounded_remainders
end CriticalArc
