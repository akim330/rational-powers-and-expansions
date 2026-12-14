import Proofs.NumberTheory.CobhamPivot

/-!
# A single form with a saving that pays for a box of translates

The rate is in units of the actual scale N n. It is chosen using only
the number of coordinates and their common height bound, before either
the support or the size of the enlarged box is known.
-/

noncomputable section
namespace Cobham
open Filter NumberField Height Real

/-- The map b supplies the columns before shifts. The pivot coefficient
c i p is nonzero, and the last bound compares the normalized form with
the i-th coordinate at the one place v where forms will be replaced. -/
structure Savings (K J : Type) [Field K] [NumberField K] [Fintype J] (r : ℕ) where
  /-- The saving may occur at infinity or at one of the selected finite places. -/
  v : AbsoluteValue K ℝ
  t : K
  nt : t ≠ 0
  S : Finset (FinitePlace K)
  /-- Membership makes the saving count in the restricted product. -/
  selected : (∃ w : InfinitePlace K, v = w.val) ∨ (∃ w ∈ S, v = w.val)
  units : ∀ a ∉ S, a t = 1
  H : ℝ
  hn : 0 ≤ H
  F : Ultrafilter ℕ
  N : ℕ → ℕ
  large : ∀ n, n+1 ≤ N n
  rank : 0 < r
  L : (Fin r → ℤ) →ₗ[ℤ] (ℕ → ℤ)
  linear : ∀ a, ∃ M : ℕ, ∀ n, (L a n).natAbs ≤ M * N n
  sep : ∀ a b, a ≠ b → ∀ k : ℤ, ¬ ∀ᶠ n in F, L a n - L b n = k
  b : J → ℕ → K
  coords : ∀ j n, logHeight₁ (b j n) ≤ H * N n ∧ ∀ a ∉ S, a (b j n) ≤ 1
  escape : ∀ (W : Type) [Fintype W] (a : W → Fin r → ℤ), Function.Injective a →
    ∀ T : Finset (Submodule K (J × W → K)), (∀ P ∈ T, P ≠ ⊤) →
      ∀ᶠ n in F, ∀ P ∈ T, (fun q : J × W => t ^ L (a q.2) n * b q.1 n) ∉ P
  c : J → ((Fin r → ℤ) →₀ K)
  i : J
  p : Fin r → ℤ
  pivot : c i p ≠ 0
  least : ∀ᶠ n in F, ∀ j a, c j a ≠ 0 → L p n ≤ L a n
  gain : ∀ᶠ n in F, v (t ^ (-L p n) * ∑ j, evaluate t L (c j) n * b j n) ≤
    exp (-(2 * Fintype.card J * H + 1) * N n) * v (b i n)

variable {K I : Type} [Field K]

/-- Apply avoidance to one coordinate hyperplane. This proves the
nonvanishing needed to divide by that coordinate for the height estimate. -/
theorem coordinate_nonzero {F : Ultrafilter ℕ} (X : ℕ → I → K)
    (avoid : ∀ T : Finset (Submodule K (I → K)), (∀ P ∈ T, P ≠ ⊤) →
      ∀ᶠ n in F, ∀ P ∈ T, X n ∉ P) (i : I) : ∀ᶠ n in F, X n i ≠ 0 := by
  let P := LinearMap.ker (LinearMap.proj i : (I → K) →ₗ[K] K)
  have ne : P ≠ ⊤ := by
    intro eq
    have inside : (fun _ => (1 : K)) ∈ P := by rw [eq]; trivial
    exact one_ne_zero (LinearMap.mem_ker.mp inside)
  filter_upwards [avoid {P} (by simpa)] with n hn
  exact fun zero => hn P (Finset.mem_singleton_self _) (LinearMap.mem_ker.mpr zero)

/-- The extra generator N cannot be constant on a set in F, so the
lattice has a direction in which a box has at least two points. -/
theorem rank_positive {F : Ultrafilter ℕ} (free : (F : Filter ℕ) ≤ atTop)
    {N : ℕ → ℕ} (large : ∀ n, n+1 ≤ N n) {r : ℕ}
    (L : (Fin r → ℤ) →ₗ[ℤ] (ℕ → ℤ))
    (scale : ∃ d, ∃ k : ℤ, ∀ᶠ n in F, (N n : ℤ) - L d n = k) : 0 < r := by
  by_contra! small
  obtain ⟨d,k,eq⟩ := scale
  have zero : d = 0 := funext fun i => by have := i.isLt; omega
  obtain ⟨n, hn, high⟩ := (eq.and ((eventually_ge_atTop k.toNat).filter_mono free)).exists
  rw [zero, map_zero, Pi.zero_apply] at hn
  have := large n
  omega

/-- Use the second place to control the pivot before normalizing at v.
The saving includes one additional height H for the cost of dividing
by b i. The two remaining copies per coordinate allow a doubling of
the box cardinality. -/
theorem savings_of_prepared (bad : PreparedForms) :
    ∃ (K J : Type) (_ : Field K) (_ : NumberField K) (_ : Fintype J) (r : ℕ),
      Nonempty (Savings K J r) := by
  classical
  cases bad with
  | @witness K J field nf fj v u place t nt small other S units C H δ cn hn dp
      F free N large r L linear scale sep b coords D nz height forms escape =>
    obtain ⟨d, hd⟩ := height
    let M := (H + d + 1) / -log (u t)
    let G := 2 * (Fintype.card J : ℝ) * H + 1
    obtain ⟨B, hB, budget⟩ := choose_precision (v.val.pos_iff.mpr nt) small M d (G + H)
    obtain ⟨c, y, eq⟩ := forms B hB
    have present : ∀ᶠ n in F, (∑ j, evaluate t L (c j) n * b j n) ≠ 0 := by
      filter_upwards [nz, eq] with n hn he
      rw [← he.2.2]
      exact mul_ne_zero hn (u.pos_iff.mp (dp.trans_le he.2.1))
    obtain ⟨p, ⟨i, hi⟩, least⟩ := least_term t L c b present
    have nonzero : ∀ᶠ n in F, b i n ≠ 0 := by
      have h := coordinate_nonzero _ (escape Unit (fun _ => 0)
        (fun _ _ _ => Subsingleton.elim _ _)) (i, ())
      simpa using h
    refine ⟨K, J, field, nf, fj, r, ⟨⟨v.val,t,nt,S,Or.inl ⟨v,rfl⟩,units,H,hn,F,N,large,
      rank_positive free large L scale,L,linear,sep,b,coords,escape,c,i,p,hi,least,?_⟩⟩⟩
    filter_upwards [eq, least, nz, nonzero, absorb_constant free large C,
      absorb_constant free large (mass u c / δ)] with n he hl hD hb hc cost
    have hu : IsPlace u := place
    have hv : IsPlace v.val := Or.inl ⟨v, rfl⟩
    have hp : (L p n : ℝ) ≤ M * N n := by
      refine pivot_bound dp (neg_pos.mpr (log_neg (u.pos_iff.mpr nt) other))
        ((div_lt_iff₀ dp).mp cost) ?_
      rw [neg_neg]
      refine (mul_le_mul (local_lower hu hD (hd n)) he.2.1 dp.le (apply_nonneg _ _)).trans ?_
      rw [← map_mul, he.2.2]
      exact least_estimate u nt other L c b p n _ (fun j => local_upper hu (coords j n).1) hl
    rw [← he.2.2]
    refine (normalized_estimate v.val nt small budget (local_upper hv (hd n))
      hc.le he.1 hp).trans ?_
    have low := local_lower hv hb (coords i n).1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left low (exp_pos _).le)
    change exp (-(G + H) * (N n : ℝ)) ≤ exp (-G * N n) * exp (-(H * N n))
    rw [← exp_add]
    exact le_of_eq (congrArg exp (by ring))

#print axioms coordinate_nonzero
#print axioms rank_positive
#print axioms savings_of_prepared

end Cobham
