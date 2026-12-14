import Proofs.NumberTheory.RecordFactors

/-!
# Counting factors in periodic arcs with exceptions

Starting remainders need only be compared inside a single phase.
Along two good windows of that phase, corresponding points remain
within the allowed width even as the centers vary. Ranking by the
sum of all prefix counts thus yields at most n+1 possible factors.
A missed endpoint spoils at most n+1 windows, including windows in
which it supplies the final lift.
-/
noncomputable section
namespace CriticalArc.Records
open CriticalArc.Uniform Cobham
open scoped Classical
variable {d : ℕ → ℤ} {y : ℕ → ℝ} {p q n L D : ℕ}

/-- A rank tie determines every prefix count and then each individual
letter. The comparison uses only n+1 synchronized pairs of lifts. -/
theorem window_rank (hq : 2 ≤ q) (hp : q < p)
    (step : ∀ i < L, (d i : ℝ) = p * y i - q * y (i+1)) (i j : ℕ)
    (hi : i+n ≤ L) (hj : j+n ≤ L)
    (span : ∀ a ≤ n, |y (i+a)-y (j+a)| ≤ width p n) (order : y i ≤ y j)
    (k : ℕ) (hk : k ≤ n) :
    rank d i k ≤ rank d j k ∧ rank d j k ≤ rank d i k + k ∧
    (rank d i k = rank d j k → count d i k = count d j k ∧ Agree d i j k) := by
  induction k with
  | zero => simp [rank,count,Agree]
  | succ k ih =>
    have pp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have cmp := compare_windows hq hp step (k+1) i j (by omega) (by omega) hk
      (fun a ha => span a (ha.trans hk)) ((sub_nonpos.mpr order).trans (tol_pos pp _).le)
    have prev := ih (by omega)
    simp only [rank,Nat.cast_succ]
    refine ⟨by omega,by omega,fun same => ?_⟩
    obtain ⟨last,matchOld⟩ := prev.2.2 (by omega)
    refine ⟨by omega,fun a ha => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with lt | rfl
    · exact matchOld _ lt
    · have eq : count d i (a+1) = count d j (a+1) := by omega
      rw [count_succ,count_succ (d := d) j] at eq
      omega

/-- Choose a representative start for each factor. The rank map on
those representatives is injective into an interval of n+1 integers. -/
theorem one_phase (hq : 2 ≤ q) (hp : q < p)
    (step : ∀ i < L, (d i : ℝ) = p * y i - q * y (i+1))
    (S : Finset ℕ) (fits : ∀ i ∈ S, i+n ≤ L)
    (span : ∀ i ∈ S, ∀ j ∈ S, ∀ a ≤ n, |y (i+a)-y (j+a)| ≤ width p n) :
    (S.image (factorAt d n)).card ≤ n+1 := by
  by_cases nonempty : S.Nonempty
  · obtain ⟨b,hb,first⟩ := Finset.exists_min_image S y nonempty
    let r (i : ℕ) := rank d i n
    have cmp (i) (hi : i ∈ S) (j) (hj : j ∈ S) (le : y i ≤ y j) :=
      window_rank hq hp step i j (fits i hi) (fits j hj) (span i hi j hj) le n le_rfl
    let T := S.image (factorAt d n)
    have pick : ∀ z ∈ T, ∃ i ∈ S, factorAt d n i = z := fun _ hz => Finset.mem_image.mp hz
    choose! pos mem eq using pick
    have inj : Set.InjOn (fun z => r (pos z)) ↑T := by
      intro x hx z hz tie
      have ix := mem x hx
      have iz := mem z hz
      rw [← eq x hx,← eq z hz]
      rcases le_total (y (pos x)) (y (pos z)) with le | le
      · exact factor_eq_iff.mpr (((cmp _ ix _ iz le).2.2 tie).2)
      · exact (factor_eq_iff.mpr (((cmp _ iz _ ix le).2.2 tie.symm).2)).symm
    have maps : Set.MapsTo (fun z => r (pos z)) ↑T ↑(Finset.Icc (r b) (r b + n)) := by
      intro x hx
      have ix := mem x hx
      have c := cmp b hb _ ix (first _ ix)
      exact Finset.mem_Icc.mpr ⟨c.1,c.2.1⟩
    refine (Finset.card_le_card_of_injOn _ maps inj).trans ?_
    rw [Int.card_Icc]
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]

/-- Explicit sets of possible good and spoiled factors avoid assigning
a unique offending index when a window contains several exceptions. -/
theorem periodic_count (hq : 2 ≤ q) (hp : q < p) (pd : 0 < D)
    (step : ∀ i < L, (d i : ℝ) = p * y i - q * y (i+1))
    (bad : Finset ℕ)
    (span : ∀ i j, i ≤ L → j ≤ L → i ∉ bad → j ∉ bad → i%D = j%D →
      |y i-y j| ≤ width p n) :
    (recordFactors d L n).card ≤ (D+bad.card)*(n+1) := by
  let S (b : ℕ) := (Finset.range (L+1-n)).filter fun i =>
    i%D=b ∧ ∀ j ≤ n, i+j ∉ bad
  let good (b : ℕ) := (S b).image (factorAt d n)
  let lost (e : ℕ) := (Finset.range (n+1)).image (fun j => factorAt d n (e-j))
  have fits (b i) (hi : i ∈ S b) : i+n ≤ L := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    omega
  have bound (b) : (good b).card ≤ n+1 := by
    apply one_phase hq hp step (S b) (fits b)
    intro i hi j hj a ha
    obtain ⟨ei,gi⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨ej,gj⟩ := (Finset.mem_filter.mp hj).2
    apply span _ _ (by have := fits _ _ hi;omega) (by have := fits _ _ hj;omega)
      (gi a ha) (gj a ha)
    rw [Nat.add_mod,Nat.add_mod j,ei,ej]
  have cover : recordFactors d L n ⊆ (Finset.range D).biUnion good ∪ bad.biUnion lost := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    by_cases clean : ∀ j ≤ n, i+j ∉ bad
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨i%D,Finset.mem_range.mpr (Nat.mod_lt _ pd),Finset.mem_image.mpr
          ⟨i,Finset.mem_filter.mpr ⟨hi,rfl,clean⟩,rfl⟩⟩)
    · push Not at clean
      obtain ⟨a,ha,miss⟩ := clean
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i+a,miss,Finset.mem_image.mpr ⟨a,Finset.mem_range.mpr (by omega),by simp⟩⟩)
  refine (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Nat.add_mul]
  refine Nat.add_le_add (Finset.card_biUnion_le.trans ?_) (Finset.card_biUnion_le.trans ?_)
  · simpa using (Finset.sum_le_sum (s := Finset.range D) (fun i _ => bound i))
  · have h (e : ℕ) : (lost e).card ≤ n+1 :=
      Finset.card_image_le.trans (Finset.card_range _).le
    simpa using (Finset.sum_le_sum (s := bad) (fun e _ => h e))

#print axioms window_rank
#print axioms one_phase
#print axioms periodic_count
end CriticalArc.Records
