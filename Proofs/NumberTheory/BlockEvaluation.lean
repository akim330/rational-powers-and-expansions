import Proofs.NumberTheory.BlockCompression
import Proofs.NumberTheory.MovingPowers

/-!
# Evaluating compressed routes

A segment commuting with U represents the same geometric quotient
as U. We work directly with the cross-multiplied identity, including
zero-length steps. A common clearing factor can contain factors from
several component words at once.
-/
noncomputable section
namespace Cobham
open Filter
variable {A I K : Type} [Field K]

/-- Concatenation shifts the contribution from the second word by
the length of the first, also when that first word is empty. -/
theorem block_append (f : A → K) (t : K) (a b : List A) :
    value f t (a ++ b) = value f t a + t ^ a.length * value f t b := by
  induction a with
  | nil => simp [value]
  | cons x a ih =>
    rw [List.cons_append, value, ih, value, List.length_cons, pow_succ]
    ring

/-- The numerical prefix ending at i+d splits at i. -/
theorem block_split (f : A → K) (t : K) (w : ℕ → A) (i d : ℕ) :
    prefixValue t (f ∘ w) (i+d) = prefixValue t (f ∘ w) i +
      t ^ i * value f t (sliceWord w i d) := by
  induction d generalizing i with
  | zero => simp [value, sliceWord, ArnouxRauzy.segment]
  | succ d ih =>
    rw [show i+(d+1)=i+1+d by omega, ih, prefixValue, Finset.sum_range_succ,
      ← prefixValue, pow_succ, Function.comp_apply]
    change _ = _ + _ * (f (w i) + t * value f t (sliceWord w (i+1) d))
    ring

/-- Clear exactly one binomial. This identity treats complete arcs
and variable short returns uniformly, with no uniqueness assumption. -/
theorem block_identity (f : A → K) (t : K) (w : ℕ → A) {i j : ℕ} (le : i ≤ j)
    {V : List A} (eq : sliceWord w i (j-i) ++ V = V ++ sliceWord w i (j-i)) :
    (1-t^V.length) * (prefixValue t (f ∘ w) j - prefixValue t (f ∘ w) i) =
      (t^i-t^j) * value f t V := by
  have h := congrArg (value f t) eq
  rw [block_append, block_append, slice_size] at h
  have split := block_split f t w i (j-i)
  rw [Nat.add_sub_of_le le] at split
  have powers : t^j = t^i * t^(j-i) := by rw [← pow_add,Nat.add_sub_of_le le]
  rw [split,powers]
  linear_combination t^i * h

variable (F : Ultrafilter ℕ) (t : K) (N : ℕ → ℕ)

/-- Select an integer sequence from eventual witnesses, assigning
zero at the unused indices. -/
theorem choose_offsets {p : ℕ → ℕ → Prop} (h : ∀ᶠ k in F, ∃ j, p k j) :
    ∃ j : ℕ → ℕ, ∀ᶠ k in F, p k (j k) := by
  classical
  let j (k : ℕ) := if e : ∃ a, p k a then e.choose else 0
  exact ⟨j,h.mono fun k hk => by simp only [j,dite_eq_left hk]; exact hk.choose_spec⟩

/-- Cutting off an offset outside a large set makes its bound global
without changing the power in the field of germs. -/
theorem offset_mem (d : ℕ → ℕ) (B : ℕ) (short : ∀ᶠ k in F, d k ≤ B*N k) :
    Germ.ofFun (fun k => t ^ d k) ∈ movingRing F t N := by
  let e : linearPowers N := ⟨fun k => (min (d k) (B*N k) : ℕ),
    B, fun k => min_le_right (d k) (B*N k)⟩
  apply Algebra.subset_adjoin
  refine ⟨e,Germ.coe_eq.mpr ?_⟩
  filter_upwards [short] with k hk
  change t ^ ((min (d k) (B*N k) : ℕ) : ℤ) = _
  rw [min_eq_left hk,zpow_natCast]

/-- Record the germ homomorphism once so that finite sums and
products of sequences can be manipulated by ordinary ring lemmas. -/
abbrev germMap (K : Type) [Field K] : (ℕ → K) →+* Germ (F : Filter ℕ) K :=
  Germ.coeRingHom _

/-- The factor D includes the binomial for every slot. When clearing
a single term, all other factors form a permissible scalar E. The word may vary with the scale k,
which lets this argument handle finite records as well. -/
theorem varying_route_mem [Fintype I] (w : ℕ → ℕ → A) (f : A → K) (U : I → ℕ → List A)
    (M : Submodule (movingRing F t N) (Germ (F : Filter ℕ) K)) (D : ℕ → K)
    (entries : ∀ q, germMap F K (fun k => value f t (U q k)) ∈ M)
    (clear : ∀ q, ∃ E : ℕ → K, germMap F K E ∈ movingRing F t N ∧
      ∀ k, D k = E k * (1-t^(U q k).length))
    (B r : ℕ) (i m : ℕ → ℕ)
    (path : ∀ᶠ k in F, i k ≤ m k ∧ m k ≤ B*N k ∧ Route (w k) (fun q => U q k) (i k) (m k) r) :
    germMap F K (fun k => D k * (prefixValue t (f ∘ w k) (m k) -
      prefixValue t (f ∘ w k) (i k))) ∈ M := by
  let h := germMap F K
  let P (k : ℕ) := prefixValue t (f ∘ w k)
  let R := movingRing F t N
  induction r generalizing i with
  | zero =>
    have eq : h (fun k => D k * (P k (m k) - P k (i k))) = h 0 := by
      apply Germ.coe_eq.mpr
      filter_upwards [path] with k hk
      have same : i k = m k := hk.2.2
      simp [same]
    exact eq.symm ▸ (show h 0 ∈ M by rw [map_zero]; exact M.zero_mem)
  | succ r ih =>
    have choices : ∀ᶠ k in F, ∃ j, i k ≤ j ∧ j ≤ m k ∧ (∃ q, sliceWord (w k) (i k) (j-i k) ++
        U q k = U q k ++ sliceWord (w k) (i k) (j-i k)) ∧
        Route (w k) (fun q => U q k) j (m k) r := path.mono fun _ a => a.2.2
    obtain ⟨j,chosen⟩ := choose_offsets F choices
    have tail := ih j (by
      filter_upwards [chosen,path] with k hk ha
      exact ⟨hk.2.1,ha.2.1,hk.2.2.2⟩)
    obtain ⟨q,comm⟩ := Ultrafilter.eventually_exists_iff.mp
      (chosen.mono fun _ hk => hk.2.2.1)
    obtain ⟨E,mem,eq⟩ := clear q
    have mi := offset_mem F t N i B (path.mono fun _ a => a.1.trans a.2.1)
    have mj := offset_mem F t N j B (by
      filter_upwards [chosen,path] with k hk ha
      exact hk.2.1.trans ha.2.1)
    let s := E * ((fun k => t ^ i k) - (fun k => t ^ j k))
    have ms : h s ∈ R := by
      rw [show h s = h E * (h (fun k => t ^ i k) - h (fun k => t ^ j k)) by
        unfold s; rw [map_mul,map_sub]]
      exact R.mul_mem mem (R.sub_mem mi mj)
    let V (k : ℕ) := value f t (U q k)
    have head : h (s * V) ∈ M := by
      rw [map_mul]
      exact M.smul_mem (⟨h s,ms⟩ : R) (entries q)
    have id : h (fun k => D k * (P k (m k) - P k (i k))) =
        h (fun k => D k * (P k (m k) - P k (j k))) + h (s * V) := by
      rw [← map_add]
      apply Germ.coe_eq.mpr
      filter_upwards [comm,chosen] with k hc hj
      simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,s,V,P,eq]
      linear_combination E k * block_identity f t (w k) hj.1 hc
    exact id.symm ▸ M.add_mem tail head

/-- Specialization to one fixed infinite word. -/
theorem route_mem [Fintype I] (w : ℕ → A) (f : A → K) (U : I → ℕ → List A)
    (M : Submodule (movingRing F t N) (Germ (F : Filter ℕ) K)) (D : ℕ → K)
    (entries : ∀ q, germMap F K (fun k => value f t (U q k)) ∈ M)
    (clear : ∀ q, ∃ E : ℕ → K, germMap F K E ∈ movingRing F t N ∧
      ∀ k, D k = E k * (1-t^(U q k).length))
    (B r : ℕ) (i m : ℕ → ℕ)
    (path : ∀ᶠ k in F, i k ≤ m k ∧ m k ≤ B*N k ∧ Route w (fun q => U q k) (i k) (m k) r) :
    germMap F K (fun k => D k * (prefixValue t (f ∘ w) (m k) -
      prefixValue t (f ∘ w) (i k))) ∈ M :=
  varying_route_mem F t N (fun _ => w) f U M D entries clear B r i m path

#print axioms varying_route_mem
#print axioms block_append
#print axioms block_split
#print axioms block_identity
#print axioms choose_offsets
#print axioms offset_mem
#print axioms route_mem

end Cobham
