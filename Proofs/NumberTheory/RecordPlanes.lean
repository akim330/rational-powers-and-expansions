import Proofs.NumberTheory.RecordGrid
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Removing exceptional lines and planes from a geometric sample

Subtract the target relation from the last coordinate and divide
each row by its first entry. For the three-coordinate system the
new rows are (1,z,w). Two much smaller errors cannot cancel the
product of the first error and the difference of the last two z's.
This avoids estimating a normal vector to the plane.
-/
noncomputable section
namespace CriticalArc.Records
open Matrix
variable {K : Type} [Field K]

/-- A proper subspace containing all rows of a square matrix forces
its determinant to vanish, by surjectivity of multiplication by a unit. -/
theorem zero_det {n : ℕ} (V : Submodule K (Fin n → K)) (proper : V ≠ ⊤)
    (M : Matrix (Fin n) (Fin n) K) (rows : ∀ i, M i ∈ V) : M.det = 0 := by
  by_contra h
  apply proper
  apply top_unique
  intro y _
  have unit := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr h)
  obtain ⟨z,rfl⟩ := (Matrix.vecMul_surjective_iff_isUnit.mpr unit) y
  change z ᵥ* M ∈ V
  rw [Matrix.vecMul_eq_sum]
  exact V.sum_mem fun i _ => V.smul_mem _ (rows i)

/-- In dimension two, distinct normalized errors already rule out
a common line. The target x need not lie in the coordinate field. -/
theorem no_line (f : K →+* ℂ) (x : ℂ) (V : Submodule K (Fin 2 → K)) (proper : V ≠ ⊤)
    {a b c d : K} (u : ![a,b] ∈ V) (v : ![c,d] ∈ V)
    (small : ‖x*f c-f d‖*‖f a‖ < ‖x*f a-f b‖*‖f c‖) : False := by
  have h := zero_det V proper !![a,b;c,d] (by intro i; fin_cases i; exact u; exact v)
  rw [Matrix.det_fin_two_of] at h
  have eq : (x*f c-f d)*f a = (x*f a-f b)*f c := by
    have e := congrArg f h
    rw [map_sub,map_mul,map_mul,map_zero] at e
    linear_combination -e
  rw [← norm_mul,← norm_mul,eq] at small
  exact lt_irrefl _ small

/-- The first error cannot be balanced by the two smaller errors.
Each of the two coefficients multiplying them is bounded by two. -/
theorem impossible_triangle {z₁ z₂ z₃ w₁ w₂ w₃ : ℂ}
    (z1 : ‖z₁‖ ≤ 1) (z2 : ‖z₂‖ ≤ 1) (z3 : 2*‖z₃‖ ≤ ‖z₂‖)
    (small : 4*(‖w₂‖+‖w₃‖) < ‖w₁‖*‖z₂‖)
    (eq : w₁*(z₂-z₃) = w₂*(z₁-z₃)-w₃*(z₁-z₂)) : False := by
  have left : ‖z₂‖ ≤ 2*‖z₂-z₃‖ := by
    linarith [norm_sub_norm_le z₂ z₃]
  have r : ‖z₁-z₃‖ ≤ 2 := by linarith [norm_sub_le z₁ z₃]
  have s : ‖z₁-z₂‖ ≤ 2 := by linarith [norm_sub_le z₁ z₂]
  have h := norm_sub_le (w₂*(z₁-z₃)) (w₃*(z₁-z₂))
  rw [← eq,norm_mul,norm_mul,norm_mul] at h
  linarith [mul_le_mul_of_nonneg_left left (norm_nonneg w₁),
    mul_le_mul_of_nonneg_left r (norm_nonneg w₂),mul_le_mul_of_nonneg_left s (norm_nonneg w₃)]

/-- Normalizing a row by a nonzero coordinate preserves membership
and leaves the other two coordinates as ratios. -/
theorem normalize_row (V : Submodule K (Fin 3 → K)) {a b c : K} (ha : a ≠ 0)
    (mem : ![a,b,c] ∈ V) : ![1,b/a,c/a] ∈ V := by
  have eq : a⁻¹ • ![a,b,c] = ![1,b/a,c/a] := by
    ext j
    fin_cases j <;> simp [ha,div_eq_mul_inv,mul_comm]
  exact eq ▸ V.smul_mem a⁻¹ mem

/-- The normalized error at a row with coordinates (1,z,u). -/
def residual (f : K →+* ℂ) (x : ℂ) (z u : K) := x*(1-f z)-f u

/-- Three normalized long-gap points are excluded from every
proper plane under the indicated two elementary separation estimates. -/
theorem no_plane (f : K →+* ℂ) (x : ℂ)
    (V : Submodule K (Fin 3 → K)) (proper : V ≠ ⊤)
    {a b c d e g : K} (u : ![1,a,b] ∈ V) (v : ![1,c,d] ∈ V) (w : ![1,e,g] ∈ V)
    (z1 : ‖f a‖ ≤ 1) (z2 : ‖f c‖ ≤ 1) (z3 : 2*‖f e‖ ≤ ‖f c‖)
    (small : 4*(‖residual f x c d‖+‖residual f x e g‖) < ‖residual f x a b‖*‖f c‖) :
    False := by
  have h := zero_det V proper !![1,a,b;1,c,d;1,e,g] (by
    intro i
    fin_cases i
    · exact u
    · exact v
    · exact w)
  have h' := congrArg f h
  rw [Matrix.det_fin_three] at h'
  change f (1*c*g-1*d*e-a*1*g+a*d*1+b*1*e-b*c*1) = f 0 at h'
  simp only [map_sub,map_mul,map_add,map_one,map_zero] at h'
  apply impossible_triangle z1 z2 z3 small
  unfold residual
  linear_combination h'

/-- In the long-gap system the first coordinate is b^j, the
second b^i, and the third the integral difference D. Dividing by
the first scales the error by exactly ‖b‖^j. -/
theorem residual_norm (f : K →+* ℂ) (x : ℂ) {b : K} (nb : f b ≠ 0) (i j : ℕ) (D : K) :
    ‖residual f x (b^i/b^j) (D/b^j)‖ =
      ‖x*(f b^j-f b^i)-f D‖/‖f b‖^j := by
  rw [← norm_pow,← norm_div,residual,map_div₀,map_div₀,map_pow,map_pow]
  congr 1
  field_simp

/-- Quantitative separation for the actual three-coordinate rows.
The lower estimate at the first point is used only in the product
with b raised to the second starting position. This avoids bounds
on the coefficients of the exceptional plane itself. -/
theorem powers_no_plane (f : K →+* ℂ) (x : ℂ) {b : K} (hb : 1 < ‖f b‖)
    (V : Submodule K (Fin 3 → K)) (proper : V ≠ ⊤)
    {i j k l u v : ℕ} {D E F : K}
    (first : ![b^j,b^i,D] ∈ V) (second : ![b^l,b^k,E] ∈ V) (third : ![b^v,b^u,F] ∈ V)
    (ij : i ≤ j) (kl : k ≤ l) (lv : l ≤ v)
    (apart : 2*‖f b‖^u*‖f b‖^l ≤ ‖f b‖^k*‖f b‖^v)
    (large : 8*‖f b‖^j < ‖x*(f b^j-f b^i)-f D‖*‖f b‖^k)
    (small : ‖x*(f b^l-f b^k)-f E‖ ≤ 1)
    (later : ‖x*(f b^v-f b^u)-f F‖ ≤ 1) : False := by
  have bp := zero_lt_one.trans hb
  have nb := norm_pos_iff.mp bp
  have bn : b ≠ 0 := fun h => nb (by rw [h,map_zero])
  apply no_plane f x V proper (normalize_row V (pow_ne_zero _ bn) first)
    (normalize_row V (pow_ne_zero _ bn) second) (normalize_row V (pow_ne_zero _ bn) third)
  · rw [map_div₀,norm_div,map_pow,map_pow,norm_pow,norm_pow,div_le_one (by positivity)]
    exact pow_le_pow_right₀ hb.le ij
  · rw [map_div₀,norm_div,map_pow,map_pow,norm_pow,norm_pow,div_le_one (by positivity)]
    exact pow_le_pow_right₀ hb.le kl
  · simp only [map_div₀,norm_div,map_pow,norm_pow]
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    exact apart
  · simp only [residual_norm f x nb,map_div₀,norm_div,map_pow,norm_pow]
    have late : ‖x*(f b^v-f b^u)-f F‖/‖f b‖^v ≤ 1/‖f b‖^l :=
      div_le_div₀ (by norm_num) later (by positivity) (pow_le_pow_right₀ hb.le lv)
    have now := div_le_div_of_nonneg_right small (pow_nonneg bp.le l)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add now late) (by norm_num)) ?_
    rw [div_mul_div_comm]
    field_simp
    <;> linarith

/-- Line exclusion for the difference-of-powers system. Only the
early nonzero error, the real base size and the growth of the
second starting position enter the estimate. -/
theorem powers_no_line (f : K →+* ℂ) (x : ℂ) {b : K} (hb : 1 < ‖f b‖)
    (V : Submodule K (Fin 2 → K)) (proper : V ≠ ⊤)
    {i j k l : ℕ} {D E : K}
    (first : ![b^j-b^i,D] ∈ V) (second : ![b^l-b^k,E] ∈ V)
    (ij : i ≤ j) (kl : k < l)
    (large : 2*‖f b‖^j < ‖x*(f b^j-f b^i)-f D‖*‖f b‖^k)
    (small : ‖x*(f b^l-f b^k)-f E‖ ≤ ‖f b‖-1) : False := by
  apply no_line f x V proper first second
  simp only [map_sub,map_pow]
  have sp := norm_sub_le (f b^j) (f b^i)
  rw [norm_pow,norm_pow] at sp
  have left : ‖f b^j - f b^i‖ ≤ 2*‖f b‖^j := by linarith [pow_le_pow_right₀ hb.le ij]
  have lb := norm_sub_norm_le (f b^l) (f b^k)
  rw [norm_pow,norm_pow] at lb
  have step := pow_le_pow_right₀ hb.le kl
  rw [pow_succ] at step
  have right : ‖f b‖^k*(‖f b‖-1) ≤ ‖f b^l - f b^k‖ := by linarith
  calc
    _ ≤ (‖f b‖-1)*(2*‖f b‖^j) := mul_le_mul small left (norm_nonneg _) (by linarith)
    _ < (‖f b‖-1)*(‖x*(f b^j-f b^i)-f D‖*‖f b‖^k) :=
      mul_lt_mul_of_pos_left large (by linarith)
    _ = ‖x*(f b^j-f b^i)-f D‖*(‖f b‖^k*(‖f b‖-1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left right (norm_nonneg _)

#print axioms powers_no_line
#print axioms powers_no_plane
#print axioms no_line
#print axioms no_plane
end CriticalArc.Records
