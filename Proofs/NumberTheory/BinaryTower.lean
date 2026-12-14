import Proofs.NumberTheory.MorphicBlockImages

/-!
# Nonempty block images of 01 φ(01) φ²(01) ...

Here φ(0) = 100 and φ(1) = 1001. A marker z sent to z01 turns
the concatenation into a fixed point. Its output is a single initial
zero. Removing that zero preserves the criterion for the actual digits.
No assertion about irrationality exponents is needed or made.
-/

noncomputable section
namespace Cobham
open List

/-- Shifting by one deletes just one tail and changes the series by
an invertible algebraic affine map. Rebuild the field statement on the
shifted alphabet, since the deleted digit may occur only once. -/
theorem shifted_criterion {d : ℕ → ℂ} {β : ℂ} (alg : IsAlgebraic ℚ β) (big : 1 < ‖β‖)
    (fin : (Set.range d).Finite) (first : IsAlgebraic ℚ (d 0))
    (orig : TailCriterion β⁻¹ d) :
    TailCriterion β⁻¹ (fun i => d (i+1)) := by
  let u := fun i => d (i+1)
  let t := β⁻¹
  have nb := norm_pos_iff.mp (zero_lt_one.trans big)
  have nt := inv_ne_zero nb
  have sm : ‖β⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ big
  have fu : (Set.range u).Finite := fin.subset fun _ ⟨i,e⟩ => ⟨i+1,e⟩
  have shift (i : ℕ) : digitTails t u i = digitTails t d (i+1) := by
    unfold digitTails tailSeries
    exact tsum_congr fun k => by simp only [u,id_eq,show i+k+1=i+1+k by omega]
  have step : digitTails t d 1 = β*(digitTails t d 0 - d 0) := by
    unfold t
    rw [digit_recurrence nt sm fin,inv_inv]
    rfl
  have eq : IsAlgebraic ℚ (digitTails t u 0) ↔ (Set.range (digitTails t u)).Finite := by
    constructor
    · intro hx
      rw [shift,Nat.zero_add,step] at hx
      have recovered := (alg.inv.mul hx).add first
      rw [inv_mul_cancel_left₀ nb,sub_add_cancel] at recovered
      exact (orig.1.mp recovered).subset fun _ ⟨i,e⟩ => ⟨i+1,(shift i).symm.trans e⟩
    · intro states
      have all : (Set.range (digitTails t d)).Finite := by
        refine (states.insert (digitTails t d 0)).subset ?_
        rintro _ ⟨(_ | i),rfl⟩
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨i,shift i⟩
      rw [shift,Nat.zero_add,step]
      exact alg.mul ((orig.1.mpr all).sub first)
  exact ⟨eq,digit_local_iff nt sm fu,fun h => digit_agreement nt sm fu (eq.mp h)⟩

namespace BinaryTower

/-- False and true denote the letters zero and one. -/
def φ : Bool → List Bool
  | false => [true,false,false]
  | true => [true,false,false,true]

/-- The n-th generation, including the original seed at n = 0. -/
def layer : ℕ → List Bool
  | 0 => [false,true]
  | n+1 => (layer n).flatMap φ

/-- The concatenation through generation n-1, before a coding. -/
def prefixWord : ℕ → List Bool
  | 0 => []
  | n+1 => prefixWord n ++ layer n

/-- The desired infinite output is specified using only the literal
finite concatenations and the two given replacement blocks. -/
def Output (τ : Bool → List ℂ) (d : ℕ → ℂ) : Prop :=
  ∀ n, Begins d ((prefixWord n).flatMap τ)

theorem grows (n : ℕ) : n ≤ (prefixWord n).length := by
  have pos (k : ℕ) : 0 < (layer k).length := by
    induction k with
    | zero => decide
    | succ k ih =>
      exact ih.trans_le (nonerasing_length (τ := φ) (by intro a;cases a <;> decide) _)
  induction n with
  | zero => omega
  | succ n ih =>
    rw [prefixWord,length_append]
    have := pos n
    omega

theorem nested (i j : ℕ) (ij : i ≤ j) : prefixWord i <+: prefixWord j := by
  induction j,ij using Nat.le_induction with
  | base => exact ⟨[],List.append_nil _⟩
  | succ j _ ih => exact ih.trans ⟨layer j,rfl⟩

/-- The finite prefixes exhaust one and only one infinite block image. -/
theorem output_unique (τ : Bool → List ℂ) (ne : ∀ a, τ a ≠ []) : ∃! d, Output τ d :=
  stream_of_chain (fun n => (prefixWord n).flatMap τ)
    (fun i j le => (nested i j le).flatMap τ)
    (fun i => ⟨i+1,(grows _).trans (nonerasing_length ne _)⟩)

/-- Removing the first seed leaves the image of the preceding prefix. -/
theorem peel (n : ℕ) : prefixWord (n+1) = [false,true] ++ (prefixWord n).flatMap φ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [prefixWord,layer,ih]
    conv_rhs => rw [prefixWord,flatMap_append]
    rw [List.append_assoc]

/-- The additional letter none is a marker, occurring once, at time zero. -/
def σ : Option Bool → List (Option Bool)
  | none => [none,some false,some true]
  | some b => (φ b).map some

def marked (n : ℕ) := (none : Option Bool) :: (prefixWord n).map some

/-- Substitution commutes with adding a marker and advancing one level. -/
theorem next_marked (n : ℕ) : (marked n).flatMap σ = marked (n+1) := by
  simp only [marked,flatMap_cons,flatMap_map,σ,peel n,map_append,map_flatMap]
  rfl

/-- Read the fixed point from the nested marked prefixes. All three
letters are present at level one, so the growth witness is genuine. -/
theorem marked_point :
    ∃ w, (∀ n, Begins w (marked n)) ∧
      (∀ u, Begins w u → Begins w (u.flatMap σ)) ∧ ∀ a, ∃ i, w i = a := by
  have directed (i j : ℕ) (le : i ≤ j) : marked i <+: marked j := by
    obtain ⟨r,h⟩ := (nested i j le).map some
    exact ⟨r,by simp only [marked,cons_append,h]⟩
  have long (i) : i < (marked i).length := by
    simp only [marked,length_cons,length_map]
    exact Nat.lt_succ_of_le (grows i)
  obtain ⟨w,hw,_⟩ := stream_of_chain marked directed (fun i => ⟨i,long i⟩)
  refine ⟨w,hw,fun u hu => ?_,fun a => ?_⟩
  · have sub := (begins_order hu (hw u.length) (long _).le).flatMap σ
    rw [next_marked] at sub
    exact begins_shorter (hw _) sub
  · apply occurs_in_prefix (hw 1)
    rcases a with _ | (_ | _) <;> decide

/-- The two actual letters have weights 1 and √2, and the marker
also has weight 1. The eigenvalue is 2 + √2. -/
theorem expansion :
    ∃ (e : Option Bool → ℂ) (μ : ℂ), Eigenweight σ e μ ∧ (∃ a, e a ≠ 0) ∧ 1 < ‖μ‖ := by
  let r : ℝ := Real.sqrt 2
  let e (a : Option Bool) : ℂ := if a = some true then r else 1
  have sq : (r : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  refine ⟨e,((2+r : ℝ) : ℂ),?_,⟨none,one_ne_zero⟩,?_⟩
  · rintro (_ | (_ | _)) <;> simp [σ,φ,e]
    · ring
    · ring
    · linear_combination -sq
  · have rp : 0 < r := Real.sqrt_pos.mpr (by norm_num)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < 2+r)]
    linarith

set_option maxHeartbeats 650000 in
/-- Give the marker an output block of one zero, then shift it away.
The ranges of the two genuine blocks need not be disjoint. -/
theorem finite_tails (τ : Bool → List ℂ) (ne : ∀ a, τ a ≠ [])
    (digits : ∀ a z, z ∈ τ a → IsAlgebraic ℚ z)
    {d : ℕ → ℂ} (hd : Output τ d) {β : ℂ} (alg : IsAlgebraic ℚ β) (big : 1 < ‖β‖) :
    TailCriterion β⁻¹ d := by
  let f : Option Bool → List ℂ := fun a => a.elim [0] τ
  let x : ℕ → ℂ := fun i => Nat.casesOn i 0 d
  obtain ⟨w,hw,fixed,occ⟩ := marked_point
  obtain ⟨e,μ,eig,nz,high⟩ := expansion
  have long (i) : i ≤ (marked i).length := by
    simp only [marked,length_cons,length_map];exact (grows i).trans (Nat.le_succ _)
  have output : BlockImage f w x := by
    intro u hu
    apply begins_shorter _ ((begins_order hu (hw _) (long _)).flatMap f)
    have ev (n) : (marked n).flatMap f = 0 :: (prefixWord n).flatMap τ := by
      rw [marked,flatMap_cons,flatMap_map]
      rfl
    rw [ev]
    rintro (_ | i) hi
    · rfl
    · exact hd u.length i (Nat.lt_of_succ_lt_succ hi)
  have hn (a) : f a ≠ [] := by cases a with
    | none => simp [f]
    | some a => exact ne a
  have ha (a z) (hz : z ∈ f a) : IsAlgebraic ℚ z := by
    cases a with
    | none =>
      have zero : z = 0 := List.mem_singleton.mp hz
      rw [zero]
      exact isAlgebraic_zero
    | some a => exact digits a z hz
  obtain ⟨fin,all,_,ok⟩ := block_image_tails_of_weight fixed occ eig nz high f hn ha output alg big
  have step : (fun i => x (i+1)) = d := rfl
  have done := shifted_criterion alg big fin (all 0) ok
  rwa [step] at done

#print axioms output_unique
#print axioms marked_point
#print axioms expansion
#print axioms finite_tails
end BinaryTower
end Cobham
