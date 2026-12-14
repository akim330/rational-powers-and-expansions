import Proofs.NumberTheory.TailCriterion

/-!
# Two consequences of finite tail range

The deterministic application uses only the recurrence. The second
application expresses extension graph connectivity using chains of
occurrences, so no free group or return word machinery is required.
-/

namespace Cobham
open ArnouxRauzy Filter

variable {A : Type} {w : ℕ → A}

/-- State equality propagates for any deterministic digit rule. With
finite range a state has to recur. The positive period is the distance
between two occurrences, and the initial index may be zero. -/
theorem digits_periodic_of_finite {E : Type} (T : ℕ → E) (next : E → E) (digit : E → A)
    (step : ∀ i, T (i+1) = next (T i)) (fin : (Set.range T).Finite) :
    ∃ i p : ℕ, 0 < p ∧ ∀ k : ℕ, digit (T (i+k+p)) = digit (T (i+k)) := by
  classical
  let _ : Fintype (Set.range T) := fin.fintype
  obtain ⟨a,b,ne,same⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i => (⟨T i, Set.mem_range_self i⟩ : Set.range T))
  have rep : ∃ i j, i < j ∧ T i = T j := by
    have eq : T a = T b := congrArg Subtype.val same
    rcases ne.lt_or_gt with h | h
    · exact ⟨a,b,h,eq⟩
    · exact ⟨b,a,h,eq.symm⟩
  obtain ⟨i,j,lt,h⟩ := rep
  refine ⟨i,j-i,by omega,fun k => congrArg digit ?_⟩
  induction k with
  | zero => simpa [Nat.add_sub_of_le lt.le] using h.symm
  | succ k ih =>
    rw [show i+k.succ+(j-i) = (i+k+(j-i))+1 by omega, show i+k.succ = (i+k)+1 by omega,
      step, step, ih]

/-- For greedy digits T is the scaled remainder β r, so the digit is
its floor. No uniqueness claim is made for other digit systems. -/
theorem greedy_periodic_of_finite (β : ℝ) (T : ℕ → ℝ)
    (step : ∀ i, T (i+1) = β * (T i - ⌊T i⌋)) (fin : (Set.range T).Finite) :
    ∃ i p : ℕ, 0 < p ∧ ∀ k : ℕ, ⌊T (i+k+p)⌋ = ⌊T (i+k)⌋ :=
  digits_periodic_of_finite T (fun z => β * (z - ⌊z⌋)) Int.floor step fin

/-- One step between occurrences of a factor P. Either both copies
have the same right extension Pb or they have a common left extension
aP. In the latter case both displayed positions must have predecessors. -/
def extensionStep (w : ℕ → A) (n i j : ℕ) : Prop :=
  ArnouxRauzy.segment w i (n+1) = ArnouxRauzy.segment w j (n+1) ∨
    ∃ a b, i = a+1 ∧ j = b+1 ∧
      ArnouxRauzy.segment w a (n+1) = ArnouxRauzy.segment w b (n+1)

/-- The incidence-chain formulation includes n = 0. In a recurrent
language each edge aPb has a representative occurrence. A path in its
extension graph gives this chain, using a shared right extension to
connect even a copy of P at the very start of the word. -/
def connectedExtensions (w : ℕ → A) : Prop :=
  ∀ n i j, ArnouxRauzy.segment w i n = ArnouxRauzy.segment w j n →
    Relation.ReflTransGen (extensionStep w n) i j

variable {β : ℂ} {T : ℕ → ℂ} {f : A → ℂ}

/-- Equal initial letters cause the difference to expand by β on each
step. In a finite range all nonzero differences have bounded inverse
norm as well as bounded norm. This works for a singleton range too. -/
theorem determined_of_finite (big : 1 < ‖β‖)
    (step : ∀ i, T (i+1) = β * (T i - f (w i))) (fin : (Set.range T).Finite) :
    ∃ n, ∀ i j, ArnouxRauzy.segment w i n = ArnouxRauzy.segment w j n → T i = T j := by
  -- Bound the ratio directly, including harmless zero denominators.
  let S := Set.range T
  let _ : Fintype S := fin.fintype
  let ratio (q : S × S × S × S) :=
    ‖(q.1.val - q.2.1.val) / (q.2.2.1.val - q.2.2.2.val)‖
  obtain ⟨M,upper⟩ := Finite.bddAbove_range ratio
  obtain ⟨n,high⟩ := pow_unbounded_of_one_lt M big
  refine ⟨n,fun i j same => ?_⟩
  by_contra ne
  let s (k : ℕ) : S := ⟨T k,Set.mem_range_self k⟩
  have h : ‖(T (i+n) - T (j+n)) / (T i - T j)‖ ≤ M :=
    upper (Set.mem_range_self (s (i+n),s (j+n),s i,s j))
  rw [matched_growth step n i j same, mul_div_cancel_right₀ _ (sub_ne_zero.mpr ne), norm_pow] at h
  exact high.not_ge h

/-- The edge equation makes the memory shorten by one letter at a
time. After descending to length zero, all states are equal, hence
the coding is constant on the actual letters of the word. -/
theorem constant_of_connected_tails (big : 1 < ‖β‖)
    (step : ∀ i, T (i+1) = β * (T i - f (w i))) (fin : (Set.range T).Finite)
    (conn : connectedExtensions w) : ∀ i j, f (w i) = f (w j) := by
  have all : ∀ i j, T i = T j := by
    obtain ⟨n,det⟩ := determined_of_finite big step fin
    induction n with
    | zero => exact fun i j => det i j rfl
    | succ n ih =>
      apply ih
      intro i j same
      have edge (a b) (h : extensionStep w n a b) : T a = T b := by
        rcases h with h | ⟨p,q,rfl,rfl,h⟩
        · exact det a b h
        · have eq := det p q h
          rw [ArnouxRauzy.segment, ArnouxRauzy.segment, List.cons_eq_cons] at h
          rw [step, step, eq, h.1]
      have chain := conn n i j same
      clear same
      induction chain with
      | refl => rfl
      | tail _ h e => exact e.trans (edge _ _ h)
  intro i j
  have ne : β ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans big)
  have eq := all (i+1) (j+1)
  rw [step, step, all i j, mul_right_inj' ne, sub_right_inj] at eq
  exact eq

#print axioms digits_periodic_of_finite
#print axioms greedy_periodic_of_finite
#print axioms determined_of_finite
#print axioms constant_of_connected_tails

end Cobham
