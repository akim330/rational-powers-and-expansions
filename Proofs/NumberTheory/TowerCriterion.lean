import Proofs.NumberTheory.TowerCuts

/-!
# A finite algebraicity test for two nonempty replacement blocks

The rational functions of t associated to the two periodic blocks
must coincide. Necessity uses the three late cuts and descent. For
sufficiency, every complete prefix fixes their common value, so the
partial sums along those prefixes converge to that value.
-/
noncomputable section
namespace Cobham.BinaryTower
open List Filter
open scoped Topology
variable {t β : ℂ} {d : ℕ → ℂ} {τ : Bool → List ℂ}

/-- All output letters lie in the finite union of the two given blocks. -/
theorem output_finite (ne : ∀ a, τ a ≠ []) (hd : Output τ d) : (Set.range d).Finite := by
  refine (Set.finite_iUnion (fun a => List.finite_toSet (τ a))).subset ?_
  rintro _ ⟨i,rfl⟩
  have le := (grows (i+1)).trans (nonerasing_length ne _)
  have hit : d i ∈ (prefixWord (i+1)).flatMap τ :=
    List.mem_iff_getElem.mpr ⟨i,le,hd _ i le⟩
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hit
  exact Set.mem_iUnion.mpr ⟨a,ha⟩

/-- When the tail is determined by n letters, the two level n+1
blocks and the following layer all start at exactly the same state. -/
theorem common_of_local (ne : ∀ a, τ a ≠ []) (hd : Output τ d)
    (nt : t ≠ 0) (sm : ‖t‖ < 1) (localRule : LocallyDetermined t d) :
    ∃ z, ∀ b, act t (τ b) z = z := by
  obtain ⟨n,rule⟩ := localRule
  let k := n+1
  let X := before τ k
  let Y := X ++ piece τ k false
  let Z := before τ (k+1)
  have eq : Z = Y ++ piece τ k true := before_step τ k
  have len : n ≤ (piece τ n true).length := (Nat.le_succ n).trans (piece_lengths τ ne n).2
  obtain ⟨a,b,c⟩ := starts τ hd n
  have xy : digitTails t d X.length = digitTails t d Y.length :=
    rule _ _ (same_cut _ _ _ a b n len)
  have yz : digitTails t d Y.length = digitTails t d Z.length :=
    rule _ _ (same_cut _ _ _ b c n len)
  have both : Begins d (Y ++ piece τ k true) := eq ▸ (show Begins d Z from hd _)
  have first : Begins d (X ++ piece τ k false) := begins_shorter both ⟨_,rfl⟩
  have fin := output_finite ne hd
  refine ⟨digitTails t d Y.length,descend τ ne nt sm _ k ?_⟩
  intro bit
  cases bit with
  | false => exact (at_cut nt sm fin _ _ first).symm.trans xy
  | true =>
    have h := at_cut nt sm fin _ _ both
    rw [← eq,← yz] at h
    exact h.symm

/-- The value of infinite periodic repetition of the block, written as
a quotient of two finite expressions. -/
def periodic (t : ℂ) (U : List ℂ) := value id t U / (1-t^U.length)

/-- A nonempty block has one fixed point, its periodic value. -/
theorem fixed_iff (sm : ‖t‖ < 1) {U : List ℂ} (nonempty : U ≠ []) (z : ℂ) :
    act t U z = z ↔ periodic t U = z := by
  have nz : 1-t^U.length ≠ 0 := sub_ne_zero.mpr fun e => by
    have h := congrArg norm e
    rw [norm_one,norm_pow] at h
    exact (pow_lt_one₀ (norm_nonneg _) sm (length_pos_of_ne_nil nonempty).ne').ne h.symm
  rw [periodic,div_eq_iff nz,act]
  constructor <;> intro h <;> linear_combination h

/-- If every block fixes z, every concatenation fixes z. Taking
arbitrarily long complete prefixes identifies the infinite series. -/
theorem sum_of_fixed (ne : ∀ a, τ a ≠ []) (hd : Output τ d)
    (nt : t ≠ 0) (sm : ‖t‖ < 1) (z : ℂ) (h : ∀ b, act t (τ b) z = z) :
    digitTails t d 0 = z := by
  have word (p : List Bool) : act t (p.flatMap τ) z = z := by
    induction p with
    | nil => simp [act,value]
    | cons a p ih => rw [flatMap_cons,act_append,ih,h]
  let D := Set.range d
  let _ : Fintype D := (output_finite ne hd).fintype
  let w (i : ℕ) : D := ⟨d i,Set.mem_range_self i⟩
  have sum : HasSum (fun j => d j * t^j) (digitTails t d 0) :=
    tail_hasSum nt sm (Subtype.val : D → ℂ) w
  let N (i : ℕ) := (before τ i).length
  have grow : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun i => (grows i).trans (nonerasing_length ne _)) tendsto_id
  have decay := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one sm).comp grow).mul_const z
  have lim := (sum.tendsto_sum_nat.comp grow).add decay
  rw [zero_mul,add_zero] at lim
  refine tendsto_nhds_unique lim ?_
  have constant : (fun i => prefixValue t (id ∘ d) (N i) + t^(N i)*z) = fun _ => z := by
    funext i
    unfold N
    rw [value_prefix nt d id (before τ i) (hd i)]
    exact word _
  change Tendsto (fun i => prefixValue t (id ∘ d) (N i) + t^(N i)*z) atTop (𝓝 z)
  rw [constant]
  exact tendsto_const_nhds

/-- A finite block with algebraic entries has algebraic periodic value. -/
theorem periodic_algebraic (alg : IsAlgebraic ℚ t) (U : List ℂ)
    (digits : ∀ z ∈ U, IsAlgebraic ℚ z) : IsAlgebraic ℚ (periodic t U) := by
  have mem : IsAlgebraic ℚ (value id t U) := by
    induction U with
    | nil => rw [value]; exact isAlgebraic_zero
    | cons a u ih =>
      rw [value,id_eq]
      exact (digits a (by simp)).add (alg.mul (ih (fun z hz => digits z (mem_cons_of_mem _ hz))))
  rw [periodic,div_eq_mul_inv]
  exact mem.mul ((isAlgebraic_one.sub (alg.pow U.length)).inv)

/-- Explicit classification for arbitrary algebraic digit blocks.
When their periodic values differ, the tower sum is transcendental. -/
theorem algebraic_iff (ne : ∀ a, τ a ≠ []) (digits : ∀ a z, z ∈ τ a → IsAlgebraic ℚ z)
    (hd : Output τ d) (alg : IsAlgebraic ℚ β) (big : 1 < ‖β‖) :
    IsAlgebraic ℚ (digitTails β⁻¹ d 0) ↔
      periodic β⁻¹ (τ false) = periodic β⁻¹ (τ true) := by
  have nt := inv_ne_zero (norm_pos_iff.mp (zero_lt_one.trans big))
  have sm : ‖β⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ big
  constructor
  · intro h
    have criterion := finite_tails τ ne digits hd alg big
    obtain ⟨z,fixed⟩ := common_of_local ne hd nt sm (criterion.2.1.mp (criterion.1.mp h))
    exact ((fixed_iff sm (ne false) z).mp (fixed false)).trans
      ((fixed_iff sm (ne true) z).mp (fixed true)).symm
  · intro eq
    have h (a) : act β⁻¹ (τ a) (periodic β⁻¹ (τ false)) = periodic β⁻¹ (τ false) := by
      apply (fixed_iff sm (ne a) _).mpr
      cases a
      · rfl
      · exact eq.symm
    rw [sum_of_fixed ne hd nt sm _ h]
    exact periodic_algebraic alg.inv _ (digits false)

#print axioms common_of_local
#print axioms sum_of_fixed
#print axioms algebraic_iff
end Cobham.BinaryTower
