import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Exponents modulo constant sequences

This is a filter version of the first step of §3. Index the chosen scales by ℕ.
An ultrafilter F extending atTop keeps arbitrarily large indices and makes
every finite choice (template, minimum, or bounded integer) constant on a
set belonging to F. The results here work for any F. Two exponents differing
by a constant on such a set give monomials proportional by a fixed scalar.

We quotient the *coefficient lattice* by exactly these constant relations.
A splitting over ℤ lifts a basis of the quotient to integer combinations of
the old exponents. This avoids successive extractions of subsequences.
-/

namespace Cobham
open Filter Topology
open scoped QuotientGroup

variable {I : Type} (F : Ultrafilter ℕ) (E : (I → ℤ) →ₗ[ℤ] (ℕ → ℤ))

/-- E evaluates a vector of integer coefficients as a sequence of exponents.
The relations are precisely the vectors which evaluate to constants along F.
These constants need not vanish, since t raised to a fixed power is in the
coefficient field. -/
def constantRelations : Submodule ℤ (I → ℤ) where
  carrier := {a | ∃ k : ℤ, ∀ᶠ n in F, E a n = k}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k+l, ?_⟩
    filter_upwards [hk, hl] with n ha hb
    simp [ha, hb]
  smul_mem' := by
    rintro z a ⟨k, hk⟩
    refine ⟨z*k, ?_⟩
    filter_upwards [hk] with n ha
    rw [map_smul, Pi.smul_apply, ha, zsmul_eq_mul, Int.cast_id]

/-- If a nonzero multiple has fixed value along F, use any one index
with that value and cancel the multiplier at each other such index.
This does not require the fixed value to be divisible a priori. -/
theorem quotient_torsion_free :
    Module.IsTorsionFree ℤ ((I → ℤ) ⧸ constantRelations F E) := by
  let R := constantRelations F E
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro z x hx
  by_cases hz : z = 0
  · exact Or.inl hz
  right
  obtain ⟨a, rfl⟩ := R.mkQ_surjective x
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨k, hk⟩ := hx
  obtain ⟨j, hj⟩ := hk.exists
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨E a j, ?_⟩
  filter_upwards [hk] with n hn
  apply mul_left_cancel₀ hz
  rw [map_smul, Pi.smul_apply, zsmul_eq_mul, Int.cast_id] at hn hj
  exact hn.trans hj.symm

/-- Choose representatives L for all exponent classes in one integral
basis. Every old exponent differs from a lifted exponent by a constant.
Different indices in the new lattice always give distinct classes.
The quantitative bounds pass to L because its outputs are fixed integer
coefficient vectors for E. -/
theorem exponent_lattice [Finite I] :
    ∃ (r : ℕ) (L : (Fin r → ℤ) →ₗ[ℤ] (I → ℤ)),
      (∀ b, ∃ a, ∃ k : ℤ, ∀ᶠ n in F, E b n - E (L a) n = k) ∧
      (∀ a b, a ≠ b → ∀ k : ℤ, ¬ ∀ᶠ n in F, E (L a) n - E (L b) n = k) := by
  let R := constantRelations F E
  let Q := (I → ℤ) ⧸ R
  let _ : Module.IsTorsionFree ℤ Q := quotient_torsion_free F E
  -- Finite generation and torsion-freeness give freeness over the PID ℤ.
  let basis := (Module.finBasis ℤ Q).equivFun
  obtain ⟨s, hs⟩ := Module.projective_lifting_property R.mkQ LinearMap.id R.mkQ_surjective
  let L := s.comp basis.symm.toLinearMap
  have lift (a) : R.mkQ (L a) = basis.symm a :=
    DFunLike.congr_fun hs (basis.symm a)
  have iffEq (a b : I → ℤ) : R.mkQ a = R.mkQ b ↔
      ∃ k : ℤ, ∀ᶠ n in F, E a n - E b n = k := by
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    change (∃ k : ℤ, ∀ᶠ n in F, E (a - b) n = k) ↔ _
    simp
  refine ⟨_, L, fun b => ⟨basis (R.mkQ b), (iffEq _ _).mp ?_⟩, ?_⟩
  · rw [lift, basis.symm_apply_apply]
  · intro a b ne k fixed
    have eq := (iffEq (L a) (L b)).mpr ⟨k, fixed⟩
    rw [lift, lift] at eq
    exact ne (basis.symm.injective eq)

/-- A nonnegative integer gap with no constant value along F tends to
infinity there. Otherwise a finite interval would contain the gap
on a set in F, and one value in that interval would recur along F. -/
theorem gap_limit {g : ℕ → ℤ} (pos : ∀ᶠ n in F, 0 ≤ g n)
    (varies : ∀ k : ℤ, ¬ ∀ᶠ n in F, g n = k) :
    Tendsto (fun n => (g n).toNat) F atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  by_contra fail
  have low := Ultrafilter.eventually_not.mpr fail
  have hit : ∀ᶠ n in F, ∃ k ∈ Set.Icc (0 : ℤ) (b : ℤ), g n = k := by
    filter_upwards [low, pos] with n hn hp
    exact ⟨g n, ⟨hp, by omega⟩, rfl⟩
  obtain ⟨k, _, fixed⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Icc _ _)).mp hit
  exact varies k fixed


variable {K J : Type} [Field K] (v : AbsoluteValue K ℝ) {t : K}

/-- A nonzero finite Laurent sum cannot vanish along F if no two exponents
differ by a constant along F. Pick a least exponent among the terms with
nonzero coefficient. After division by this power, the sum of the absolute
values of all the other terms tends to zero. The proof works for finite
and infinite places alike, without completing the field. -/
theorem laurent_nonzero (nt : t ≠ 0) (small : v t < 1)
    (s : Finset J) (e : J → ℕ → ℤ) (c : J → K)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ k : ℤ, ¬ ∀ᶠ n in F, e i n - e j n = k)
    (nz : ∃ i ∈ s, c i ≠ 0) :
    ∀ᶠ n in F, (∑ i ∈ s, c i * t ^ e i n) ≠ 0 := by
  classical
  let T := s.filter (fun i => c i ≠ 0)
  obtain ⟨j, hj, cj⟩ := nz
  have nonempty : T.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, cj⟩⟩
  -- The same pivot p works on a set belonging to F by finiteness of T.
  have choose : ∀ᶠ n in F, ∃ p ∈ (T : Set J), ∀ i ∈ T, e p n ≤ e i n :=
    Eventually.of_forall fun n => T.exists_min_image (fun i => e i n) nonempty
  obtain ⟨p, hp, least⟩ := (Ultrafilter.eventually_exists_mem_iff T.finite_toSet).mp choose
  obtain ⟨ps, cp⟩ := Finset.mem_filter.mp (show p ∈ T from hp)
  let term (i : J) (n : ℕ) := c i * t ^ (e i n - e p n)
  have decay (i : J) (hi : i ∈ T.erase p) :
      Tendsto (fun n => v (term i n)) F (𝓝 0) := by
    obtain ⟨ne, hi⟩ := Finset.mem_erase.mp hi
    have pos : ∀ᶠ n in F, 0 ≤ e i n - e p n :=
      least.mono fun n hn => sub_nonneg.mpr (hn i hi)
    have gap := gap_limit F (g := fun n => e i n - e p n) pos
      (sep i (Finset.mem_filter.mp hi).1 p ps ne)
    have decayPow := (tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg t) small).comp gap
    have lim := decayPow.const_mul (v (c i))
    rw [mul_zero] at lim
    apply lim.congr'
    filter_upwards [pos] with n h
    simp only [term, Function.comp_apply, map_mul, map_zpow₀, ← zpow_natCast, Int.toNat_of_nonneg h]
  have lim := tendsto_finsetSum (f := fun i n => v (term i n))
    (a := fun _ => 0) (T.erase p) decay
  rw [Finset.sum_const_zero] at lim
  -- At a zero of the normalized sum the other terms must have combined
  -- absolute value at least that of c p, contradicting this strict bound.
  filter_upwards [lim.eventually (gt_mem_nhds (v.pos_iff.mpr cp))] with n hlt
  intro zero
  have eq : ∑ i ∈ T, term i n = 0 := by
    calc
      _ = ∑ i ∈ s, term i n := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i hi out
        have hc : c i = 0 := by
          by_contra ne
          exact out (Finset.mem_filter.mpr ⟨hi, ne⟩)
        simp [term, hc]
      _ = (∑ i ∈ s, c i * t ^ e i n) / t ^ e p n := by
        simp only [term, zpow_sub₀ nt, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
      _ = 0 := by rw [zero, zero_div]
  rw [← T.add_sum_erase (fun i => term i n) hp] at eq
  have pivot : term p n = c p := by simp [term]
  rw [pivot] at eq
  have bound := v.sum_le (T.erase p) (fun i => term i n)
  rw [eq_neg_of_add_eq_zero_left eq, v.map_neg] at hlt
  exact (not_lt_of_ge bound) hlt

#print axioms quotient_torsion_free
#print axioms exponent_lattice
#print axioms gap_limit
#print axioms laurent_nonzero

end Cobham
