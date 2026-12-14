import Proofs.NumberTheory.FiniteTails

/-!
# Tree extension graphs force transcendence

Represent a vertex by its entire left or right extension and an edge
by the two-sided extension. For a fixed middle word these are in
bijection with the customary letters and pairs of letters. We use
the finite tree criterion of SimpleGraph.isTree_iff_connected_and_card.
Connectivity is expressed by the absence of a nonconstant two-coloring
which agrees across every edge.
-/
noncomputable section
namespace Cobham
open scoped Classical
variable {A : Type} {w : ℕ → A}

/-- Vertex and edge counts use the whole language, with each factor
appearing just once, regardless of its number of occurrences. -/
def factors (w : ℕ → A) [Fintype A] (n : ℕ) : Finset (Fin n → A) :=
  (Set.toFinite (Set.range (factorAt w n))).toFinset

/-- The center of a left vertex aP starts one step later, that of a
right vertex Pb starts at the same position, and that of an edge aPb
starts one step later. The offset is zero or one in these three uses. -/
def center {n m : ℕ} (off : ℕ) (le : off+n ≤ m) (x : Fin m → A) (r : Fin n) :=
  x ⟨off+r.val,by omega⟩

/-- A cut has the same truth value on each pair joined by an edge.
The right vertices must then all have that value. Every left vertex
has an incident edge since the word extends indefinitely to the right. -/
def extensionConnected (w : ℕ → A) (n : ℕ) (p : Fin n → A) : Prop :=
  ∀ L R : (Fin (n+1) → A) → Prop,
    (∀ a, factorAt w n (a+1) = p →
      (L (factorAt w (n+1) a) ↔ R (factorAt w (n+1) (a+1)))) →
    ∀ i j, factorAt w n i = p → factorAt w n j = p →
      R (factorAt w (n+1) i) → R (factorAt w (n+1) j)

/-- The tree condition at every factor, including the empty word.
The numerical equality counts vertices in the two disjoint parts
separately. It is a local condition on a single extension graph. -/
def Dendric [Fintype A] (w : ℕ → A) : Prop :=
  ∀ n, ∀ p ∈ factors w n, extensionConnected w n p ∧
    ((factors w (n+2)).filter (fun e => center (n := n) 1 (by omega) e = p)).card + 1 =
    ((factors w (n+1)).filter (fun a => center (n := n) 1 (by omega) a = p)).card +
    ((factors w (n+1)).filter (fun b => center (n := n) 0 (by omega) b = p)).card

/-- Strip endpoint letters. Every shorter factor counted this way
is an actual factor, so the fiber counts partition the longer list. -/
theorem center_count [Fintype A] (w : ℕ → A) {n m off : ℕ} (le : off+n ≤ m) :
    (∑ p ∈ factors w n, ((factors w m).filter
      (fun x => center off le x = p)).card) = complexity w m := by
  have maps : Set.MapsTo (center (A := A) off le) (factors w m) (factors w n) := by
    intro x hx
    obtain ⟨i,rfl⟩ := (show x ∈ Set.range (factorAt w m) by simpa [factors] using hx)
    simp only [factors,Finset.mem_coe,Set.Finite.mem_toFinset]
    exact ⟨i+off,by funext r; simp [factorAt,center,add_assoc]⟩
  rw [← Finset.card_eq_sum_card_fiberwise maps]
  exact (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm

/-- Summing edges plus one equals summing both vertex counts. Thus the
first difference of the complexity is constant across all lengths. -/
theorem Dendric.difference [Fintype A] (h : Dendric w) (n : ℕ) :
    complexity w (n+2) + complexity w n = complexity w (n+1) + complexity w (n+1) := by
  have eq := Finset.sum_congr (s₁ := factors w n) rfl (fun p hp => (h n p hp).2)
  simp only [Finset.sum_add_distrib,center_count,Finset.sum_const,
    smul_eq_mul,mul_one] at eq
  have card : (factors w n).card = complexity w n := by
    exact (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm
  rwa [card] at eq

/-- A coarse upper bound avoids subtraction at length zero. The bound
needed for the arithmetic theorem holds at all positive lengths. -/
theorem Dendric.low [Fintype A] (h : Dendric w) : LowComplexity w := by
  have step (n) : complexity w (n+1) ≤ complexity w n + complexity w 1 := by
    induction n with
    | zero => exact Nat.le_add_left _ _
    | succ n ih =>
      change complexity w (n+2) ≤ complexity w (n+1) + _
      have := h.difference n
      omega
  have bound (n) : complexity w n ≤ complexity w 0 + complexity w 1*n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ]; have := step n; omega
  refine ⟨complexity w 0 + complexity w 1,fun L => ⟨L+1,by omega,?_⟩⟩
  rw [Nat.add_mul]
  exact (bound _).trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _)

/-- Equal segment lists give equal indexed blocks, including length
zero. This converts between the two representations in the library. -/
theorem factor_of_segment {i j n : ℕ} (eq : sliceWord w i n = sliceWord w j n) :
    factorAt w n i = factorAt w n j := by
  induction n generalizing i j with
  | zero => funext r; exact Fin.elim0 r
  | succ n ih =>
    change w i :: sliceWord w (i+1) n = w j :: sliceWord w (j+1) n at eq
    rw [List.cons_eq_cons] at eq
    apply factor_eq_iff.mpr
    rintro (_|r) hr
    · exact eq.1
    · simpa [Nat.add_assoc, Nat.add_comm 1] using
        factor_eq_iff.mp (ih eq.2) r (by omega)

/-- Color each extension by reachability from i. Equality of right
vertices gives a step, and equality of left vertices gives a step
between the following positions. Thus the coloring agrees on edges. -/
theorem Dendric.chains [Fintype A] (h : Dendric w) : connectedExtensions w := by
  intro n i j equal
  let reach := Relation.ReflTransGen (extensionStep w n) i
  let L (x : Fin (n+1) → A) := ∃ a, factorAt w (n+1) a = x ∧ reach (a+1)
  let R (x : Fin (n+1) → A) := ∃ a, factorAt w (n+1) a = x ∧ reach a
  have right (a) (r : R (factorAt w (n+1) a)) : reach a := by
    obtain ⟨b,eq,e⟩ := r
    exact e.tail (.inl (segment_of_factor eq))
  have mem : factorAt w n i ∈ factors w n := by
    simp only [factors,Set.Finite.mem_toFinset]
    exact Set.mem_range_self _
  refine right j ((h n _ mem).1 L R ?_ i j rfl (factor_of_segment equal).symm
    ⟨i,rfl,Relation.ReflTransGen.refl⟩)
  intro a _
  constructor
  · rintro ⟨b,eq,e⟩
    exact ⟨a+1,rfl,e.tail (.inr ⟨b,a,rfl,rfl,segment_of_factor eq⟩)⟩
  · exact fun r => ⟨a,rfl,right _ r⟩

/-- **Corollary 5.2.** The tree condition on the factor language
suffices for any point, with no assumption on tilings or on directive
sequences. The coding must differ at two occurring letters. -/
theorem dendric_transcendence [Fintype A] (h : Dendric w) (f : A → ℂ)
    (digits : ∀ a, IsAlgebraic ℚ (f a)) (diff : ∃ i j, f (w i) ≠ f (w j))
    {β : ℂ} (alg : IsAlgebraic ℚ β) (big : 1 < ‖β‖) :
    Transcendental ℚ (∑' j, f (w j) * β⁻¹ ^ j) := by
  intro bad
  have fin := (finite_tail_iff alg big w h.low f digits).mp
    (by simpa [tailSeries] using bad)
  have nt := inv_ne_zero (norm_pos_iff.mp (zero_lt_one.trans big))
  have sm : ‖β⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ big
  rw [tail_recurrence nt sm f w,inv_inv] at fin
  obtain ⟨i,j,ne⟩ := diff
  exact ne (constant_of_connected_tails (w := w) (f := f) big (fun _ => rfl) fin h.chains i j)

#print axioms center_count
#print axioms Dendric.difference
#print axioms Dendric.low
#print axioms factor_of_segment
#print axioms Dendric.chains
#print axioms dendric_transcendence
end Cobham
