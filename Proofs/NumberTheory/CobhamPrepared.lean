import Proofs.NumberTheory.CobhamLaurent
import Proofs.NumberTheory.CobhamTargets
import Mathlib.Data.Set.Finite.List

/-!
# The remaining arithmetic configuration in the two conjectures

This file joins the word, place, lattice and coordinate arguments. A
counterexample would yield finite Laurent forms with an arbitrarily
strong approximation at one place and a uniform lower bound at another
after dividing out the same fixed denominator. Every finite lattice box
would give vectors escaping every fixed finite union of proper subspaces.
The missing step is to force one such cover from the estimates.
-/

noncomputable section
namespace Cobham
open Filter NumberField Height

/-- All data through the denominator are fixed before choosing B. Only
the finitely supported coefficients and the residual y may depend on B.
The subspace avoidance conclusion quantifies over all finite boxes,
including a box chosen after the supports are known. All occurrences of
"eventually" refer to the *same* ultrafilter extending atTop. The index n
is separate from the actual scale N n. -/
inductive PreparedForms : Prop where
  | witness {K J : Type} [Field K] [NumberField K] [Fintype J]
      (v : InfinitePlace K) (u : AbsoluteValue K ℝ)
      (place : (∃ a : InfinitePlace K, u = a.val) ∨ (∃ a : FinitePlace K, u = a.val))
      (t : K) (nt : t ≠ 0) (small : v t < 1) (other : u t < 1)
      (S : Finset (FinitePlace K)) (units : ∀ a ∉ S, a t = 1)
      (C H δ : ℝ) (cn : 0 ≤ C) (hn : 0 ≤ H) (dp : 0 < δ)
      (F : Ultrafilter ℕ) (free : (F : Filter ℕ) ≤ atTop)
      (N : ℕ → ℕ) (large : ∀ n, n + 1 ≤ N n)
      (r : ℕ) (L : (Fin r → ℤ) →ₗ[ℤ] (ℕ → ℤ))
      (linear : ∀ a, ∃ M : ℕ, ∀ n, (L a n).natAbs ≤ M * N n)
      (scale : ∃ d, ∃ k : ℤ, ∀ᶠ n in F, (N n : ℤ) - L d n = k)
      (sep : ∀ a b, a ≠ b → ∀ k : ℤ, ¬ ∀ᶠ n in F, L a n - L b n = k)
      (b : J → ℕ → K)
      (coords : ∀ j n, logHeight₁ (b j n) ≤ H * N n ∧ ∀ a ∉ S, a (b j n) ≤ 1)
      (D : ℕ → K) (nz : ∀ᶠ n in F, D n ≠ 0)
      (height : ∃ H' : ℝ, ∀ n, logHeight₁ (D n) ≤ H' * N n)
      (forms : ∀ B : ℕ, 1 ≤ B → ∃ (c : J → ((Fin r → ℤ) →₀ K)) (y : ℕ → K),
        ∀ᶠ n in F, v (y n) ≤ C * (v t) ^ (B * N n) ∧ δ ≤ u (y n) ∧
          D n * y n = ∑ j, evaluate t L (c j) n * b j n)
      (escape : ∀ (W : Type) [Fintype W] (a : W → Fin r → ℤ), Function.Injective a →
        ∀ T : Finset (Submodule K (J × W → K)), (∀ P ∈ T, P ≠ ⊤) →
          ∀ᶠ n in F, ∀ P ∈ T, (fun i : J × W => t ^ L (a i.2) n * b i.1 n) ∉ P) :
      PreparedForms

/-- Start with the two-place estimates. Index the arbitrary large scales
by a separate natural number. Include the scale as a length generator and
the proposed value as a coordinate. The extra constant 1 of the manuscript
is unnecessary here since nonvanishing at u precludes an empty expansion. -/
theorem prepare_forms (bad : SeparatedPrefixes) : PreparedForms := by
  classical
  cases bad with
  | @witness K I field nf fi v u place t x nt small other S units C H δ cn hn dp cost data =>
    let F := hyperfilter ℕ
    have free : (F : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
    -- Select the coordinates before precision. Separate the shared bounds
    -- from the subsequent universal quantifier over B.
    choose N large rest using fun n => data (n + 1)
    choose b e coord fits using rest
    let lengths (i : Option I) (n : ℕ) := i.elim (N n) (e n)
    let blocks (i : Option I) (n : ℕ) := i.elim x (b n)
    have short (i n) : lengths i n ≤ N n := by
      cases i with
      | none => exact le_rfl
      | some i => exact (coord n i).1
    let E := exponent_map lengths
    obtain ⟨r, P, sep, rep, J, fj, pick, _, ⟨den, hd, nd, values⟩, escape⟩ :=
      prepare_coordinates F v.val t nt small E blocks
    let L := E.comp P
    have linear (a) : ∃ M : ℕ, ∀ n, (L a n).natAbs ≤ M * N n :=
      exponent_bound lengths N short (P a)
    -- A unit coefficient vector recovers the chosen generator, hence
    -- each original power is a fixed multiple of a lattice monomial.
    have represent (i : Option I) :
        ∃ a, ∃ k : ℤ, ∀ᶠ n in F, (lengths i n : ℤ) - L a n = k := by
      obtain ⟨a, k, eq⟩ := rep (Pi.single i 1)
      refine ⟨a, k, ?_⟩
      filter_upwards [eq] with n hn
      have one : E (Pi.single i 1) n = (lengths i n : ℤ) := by
        change ∑ j, (Pi.single i 1 : Option I → ℤ) j * (lengths j n : ℤ) = _
        simp [Pi.single_apply]
      rw [one] at hn
      exact hn
    obtain ⟨p, he⟩ := polynomial_representation F t L nt den hd
    let D := evaluate t L p
    have nz : ∀ᶠ n in F, D n ≠ 0 := by
      rw [Ultrafilter.eventually_not]
      intro zero
      exact nd (he.symm.trans (Germ.coe_eq.mpr zero))
    have pos (n) : 1 ≤ N n := by have := large n; omega
    refine PreparedForms.witness v u place t nt small other S (fun a ha => (units a ha).1)
      C (max (logHeight₁ x) H) δ cn (hn.trans (le_max_right _ _)) dp F free N large r L linear (represent none) sep (blocks ∘ pick) ?_
      D nz (evaluation_height t L N pos linear p) ?_ escape
    · intro j n
      change logHeight₁ (blocks (pick j) n) ≤ max (logHeight₁ x) H * N n ∧ ∀ a ∉ S, a (blocks (pick j) n) ≤ 1
      cases pick j with
      | none =>
        refine ⟨?_, fun a ha => (units a ha).2⟩
        exact (le_mul_of_one_le_right (zero_le_logHeight₁ x) (by exact_mod_cast pos n)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
      | some i =>
        exact ⟨(coord n i).2.1.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)), (coord n i).2.2⟩
    · intro B hB
      have ready : ∀ᶠ n in F, ∃ l ∈ {l : List I | l.length ≤ cost B},
          let y := x - expression (b n) (fun i => t ^ e n i) l
          v y ≤ C * (v t) ^ (B*N n) ∧ δ ≤ u y := by
        filter_upwards [(eventually_ge_atTop B).filter_mono free] with n le
        exact fits n B hB (le.trans (Nat.le_succ n |>.trans (large n)))
      obtain ⟨l, _, estimates⟩ :=
        (Ultrafilter.eventually_exists_mem_iff (List.finite_length_le I (cost B))).mp ready
      have shifts (i : I) : Germ.ofFun (fun n => t ^ e n i) ∈
          Algebra.adjoin K (Set.range fun a => powers F t (L a)) := by
        obtain ⟨a,k,eq⟩ := represent (some i)
        exact shift_mem F t L nt (fun n => e n i) a k eq
      rw [← he] at values
      obtain ⟨c, identity⟩ := clear_residual F t L nt D blocks
        (fun i n => t ^ e n i) pick values shifts l
      refine ⟨c, fun n => x - expression (b n) (fun i => t ^ e n i) l, ?_⟩
      filter_upwards [estimates, identity] with n h id
      exact ⟨h.1, h.2, id⟩

/-- Any failure of the three mathematical conclusions forces the same
arithmetic configuration. No Subspace Theorem is assumed. -/
theorem prepared_reduction
    (bad : ¬ (GeneralizedCobham ∧ ArnouxTranscendence ∧ LetterIndependence)) :
    PreparedForms :=
  prepare_forms (joint_reduction bad)

#print axioms prepare_forms
#print axioms prepared_reduction

end Cobham
