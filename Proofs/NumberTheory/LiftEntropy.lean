import Proofs.NumberTheory.LiftCovers

/-!
# Simultaneous bounds over all bounded-remainder lifts

Entropy is the infimum of the logarithmic factor counts divided
by length, with the index shifted by one to exclude length zero.
A single good length puts the multiplier in one of countably many
null sets at any exponent strictly above the claimed bound.
-/
noncomputable section
namespace CriticalArc.Entropy
open Filter Metric MeasureTheory Real Cobham
open scoped Topology ENNReal NNReal Classical
variable {p q : ℕ} {h : ℝ}

/-- Infimum over all positive factor lengths. Only finite-alphabet
words are used in the dimension estimate, as proved below. -/
def entropy (w : ℕ → ℤ) :=
  ⨅ n : ℕ, Real.log (complexity w (n+1)) / ((n+1 : ℕ) : ℝ)

/-- The existence of even one low-entropy lift suffices. Neither
the lift nor a common bound on the remainders is fixed in advance. -/
def exceptional (p q : ℕ) (h : ℝ) : Set ℝ :=
  {x | ∃ (g : ℕ → ℤ) (M : ℝ),
    (∀ n, |x*((p : ℝ)/q)^n-g n| ≤ M) ∧ entropy (digit p q g) ≤ h}

/-- Finiteness of the alphabet gives a genuine finite dictionary,
so the Set.ncard convention for infinite sets cannot mask a problem. -/
theorem finite_factors (hq : 0 < q) {x M : ℝ} (g : ℕ → ℤ)
    (bounded : ∀ n, |x*((p : ℝ)/q)^n-g n| ≤ M) (k : ℕ) :
    (Set.range (factorAt (digit p q g) k)).Finite := by
  let y (n : ℕ) := x*((p : ℝ)/q)^n-g n
  have step (n : ℕ) : (digit p q g n : ℝ) = p*y n-q*y (n+1) := by
    have qp : 0 < (q : ℝ) := by exact_mod_cast hq
    unfold digit y
    push_cast
    rw [pow_succ]
    field_simp
    ring
  obtain ⟨R,hr⟩ := exists_nat_gt (((p : ℝ)+q)*M)
  have mem (j : ℕ) : digit p q g j ∈ Finset.Icc (-(R : ℤ)) R := by
    have h := Records.bounded_letters (p := p) (q := q) (digit p q g) y (j+1)
      (fun i _ => bounded i) (fun i _ => step i) j (Nat.lt_succ_self _)
    exact Finset.mem_Icc.mpr (by exact_mod_cast abs_le.mp (h.trans hr.le))
  let A := ↥(Finset.Icc (-(R : ℤ)) R)
  refine (Set.finite_range (fun v : Fin k → A => fun i => (v i).val)).subset ?_
  rintro _ ⟨n,rfl⟩
  exact ⟨fun i => ⟨_,mem (n+i.val)⟩,rfl⟩

/-- Above h/log β the countable union over dictionaries, lengths,
initial values and integer remainder bounds still has measure zero. -/
theorem null_above (hq : 0 < q) (big : 1 < (p : ℝ)/q)
    {d : ℝ} (hd : 0 ≤ d) (rate : h < d * Real.log ((p : ℝ)/q)) :
    μH[d] (exceptional p q h) = 0 := by
  let valid (k : ℕ) (D : Finset (Fin k → ℤ)) :=
    0 < k ∧ Real.log D.card < d * (k * Real.log ((p : ℝ)/q))
  let cover := ⋃ (k : ℕ) (D : Finset (Fin k → ℤ)) (_ : valid k D)
    (M : ℕ) (z : ℤ), represented p q M z D
  have null : μH[d] cover = 0 := by
    apply measure_iUnion_null
    intro k
    apply measure_iUnion_null
    intro D
    apply measure_iUnion_null
    intro ok
    apply measure_iUnion_null
    intro M
    exact measure_iUnion_null fun z => represented_null hq big M z D ok.1 hd ok.2
  refine measure_mono_null ?_ null
  rintro x ⟨g,M,bounded,low⟩
  obtain ⟨n,good⟩ := exists_lt_of_ciInf_lt (low.trans_lt rate)
  let k := n+1
  let fin := finite_factors hq g bounded k
  have card : complexity (digit p q g) k = fin.toFinset.card :=
    Set.ncard_eq_toFinset_card _ fin
  have pos : 0 < k := Nat.succ_pos _
  have ok : valid k fin.toFinset := by
    refine ⟨pos,?_⟩
    rw [← card,mul_left_comm, mul_comm (k : ℝ)]
    exact (div_lt_iff₀ (show 0 < (k : ℝ) by positivity)).mp good
  obtain ⟨N,hN⟩ := exists_nat_gt M
  refine Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨fin.toFinset,Set.mem_iUnion.mpr
    ⟨ok,Set.mem_iUnion.mpr ⟨N,Set.mem_iUnion.mpr ⟨g 0,g,rfl,fun i => (bounded i).trans hN.le,?_⟩⟩⟩⟩⟩
  exact fun i => fin.mem_toFinset.mpr ⟨i,rfl⟩

/-- The simultaneous Hausdorff dimension estimate. The same proof
also works when p and q have a common divisor. -/
theorem dimension (hq : 0 < q) (hp : q < p) (h : ℝ) :
    dimH (exceptional p q h) ≤ min 1 (ENNReal.ofReal (h / Real.log ((p : ℝ)/q))) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have big : 1 < (p : ℝ)/q := (one_lt_div hq').mpr (by exact_mod_cast hp)
  refine le_min ((dimH_mono (Set.subset_univ _)).trans_eq Real.dimH_univ) ?_
  apply dimH_le
  intro d full
  by_contra bad
  have rate : h < (d : ℝ)*Real.log ((p : ℝ)/q) := by
    by_contra! le
    apply bad
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (Real.log_pos big)).mpr le)
  exact ENNReal.zero_ne_top ((null_above hq big d.coe_nonneg rate).symm.trans full)

/-- In particular the set admitting any subexponential lift word
has Hausdorff dimension zero. -/
theorem dimension_zero (hq : 0 < q) (hp : q < p) :
    dimH (exceptional p q 0) = 0 := by
  apply le_antisymm _ bot_le
  simpa using dimension hq hp 0

#print axioms null_above
#print axioms dimension
#print axioms dimension_zero
end CriticalArc.Entropy
