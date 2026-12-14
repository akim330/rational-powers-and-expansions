import Proofs.NumberTheory.TowerCriterion
import Mathlib.Data.Nat.Digits.Defs

/-!
# A word test in integer bases

For conventional digits the equality of periodic values reduces to
UV = VU. Comparing finite strings of exactly the same length avoids
any convention about the two representations of a radix endpoint.
-/
noncomputable section
namespace Cobham.BinaryTower
open List
variable {t : ℂ} {b : ℕ}

/-- Cross-multiplying periodic values compares the two possible
orders of the blocks, for any contracting complex argument. -/
theorem periodic_orders (sm : ‖t‖ < 1) {U V : List ℂ} (u : U ≠ []) (v : V ≠ []) :
    periodic t U = periodic t V ↔ value id t (U ++ V) = value id t (V ++ U) := by
  have denom (W : List ℂ) (ne : W ≠ []) : 1-t^W.length ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have h' := congrArg norm h
    rw [norm_one,norm_pow] at h'
    exact (pow_lt_one₀ (norm_nonneg _) sm (length_pos_of_ne_nil ne).ne').ne h'.symm
  rw [periodic,periodic,div_eq_div_iff (denom U u) (denom V v),block_append,block_append]
  constructor <;> intro h <;> linear_combination h

/-- Include leading zeros, and use the actual complex digits of
the original series without a shift of the radix point. -/
def radixWord (U : List ℕ) : List ℂ := U.map (fun i : ℕ => (i : ℂ))

/-- The finite integer encoding is little-endian in Mathlib.
Reverse the string and account for the digit at exponent zero. -/
theorem radix_scale (hb : 1 < b) (U : List ℕ) :
    (b : ℂ)^U.length * value id (b : ℂ)⁻¹ (radixWord U) =
      (b : ℂ) * (Nat.ofDigits b U.reverse : ℕ) := by
  have nb : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  induction U with
  | nil => simp [radixWord,value]
  | cons a U ih =>
    rw [Nat.ofDigits_reverse_cons,length_cons,pow_succ]
    change (b : ℂ)^U.length * b * (a + (b : ℂ)⁻¹ * value id (b : ℂ)⁻¹ (radixWord U)) = _
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
    rw [mul_add,mul_assoc ((b : ℂ)^U.length) (b : ℂ) (_ * _),mul_inv_cancel_left₀ nb,ih]
    ring

/-- Equal lengths suffice for uniqueness even with leading zeros. -/
theorem radix_injective (hb : 1 < b) {U V : List ℕ}
    (len : U.length = V.length) (u : ∀ a ∈ U, a < b) (v : ∀ a ∈ V, a < b)
    (same : value id (b : ℂ)⁻¹ (radixWord U) = value id (b : ℂ)⁻¹ (radixWord V)) :
    U = V := by
  have nb : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have eq := radix_scale hb U
  rw [len,same,radix_scale hb V] at eq
  have digits : Nat.ofDigits b U.reverse = Nat.ofDigits b V.reverse := by
    exact_mod_cast (mul_left_cancel₀ nb eq).symm
  have rev := Nat.ofDigits_inj_of_len_eq hb (by simpa only [length_reverse] using len)
    (by simpa only [mem_reverse] using u) (by simpa only [mem_reverse] using v) digits
  simpa using congrArg List.reverse rev

/-- For every integer base at least two, the tower value for
ordinary nonempty digit blocks is algebraic exactly when the
two concatenations are identical as literal finite words. -/
theorem radix_algebraic_iff (hb : 1 < b) (τ : Bool → List ℕ) (ne : ∀ a, τ a ≠ [])
    (digits : ∀ a z, z ∈ τ a → z < b) {d : ℕ → ℂ} (hd : Output (radixWord ∘ τ) d) :
    IsAlgebraic ℚ (digitTails (b : ℂ)⁻¹ d 0) ↔
      τ false ++ τ true = τ true ++ τ false := by
  have ne' (a) : (radixWord ∘ τ) a ≠ [] := by
    change (τ a).map (fun i : ℕ => (i : ℂ)) ≠ []
    exact fun h => ne a (List.map_eq_nil_iff.mp h)
  have alg (a) (z : ℂ) (hz : z ∈ (radixWord ∘ τ) a) : IsAlgebraic ℚ z := by
    change z ∈ (τ a).map (fun i : ℕ => (i : ℂ)) at hz
    obtain ⟨n,_,rfl⟩ := mem_map.mp hz
    exact isAlgebraic_natCast n
  have big : 1 < ‖(b : ℂ)‖ := by rw [Complex.norm_natCast]; exact_mod_cast hb
  have sm : ‖(b : ℂ)⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ big
  rw [algebraic_iff ne' alg hd (isAlgebraic_natCast b) big,
    periodic_orders sm (ne' false) (ne' true)]
  simp only [Function.comp_apply,radixWord,← map_append]
  have valid (a c : Bool) : ∀ z ∈ τ a ++ τ c, z < b :=
    fun z hz => (mem_append.mp hz).elim (digits a z) (digits c z)
  constructor
  · exact radix_injective hb (by simp [Nat.add_comm]) (valid false true) (valid true false)
  · intro h
    rw [h]

#print axioms periodic_orders
#print axioms radix_injective
#print axioms radix_algebraic_iff
end Cobham.BinaryTower
