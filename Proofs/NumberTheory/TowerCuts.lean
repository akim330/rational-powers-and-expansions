import Proofs.NumberTheory.BinaryTower
import Proofs.NumberTheory.CobhamConcatenations

/-!
# Detecting the exceptional values of the binary tower

At level n the two consecutive images of 0 and 1 are followed by
the next layer. All three starts share a prefix growing with n.
Local determination therefore forces the two affine maps to fix
the same state. This can be pulled back one generation at a time.
-/
noncomputable section
namespace Cobham.BinaryTower
open List
variable {t : ℂ} {d : ℕ → ℂ} (τ : Bool → List ℂ)

/-- Affine action of a finite block on the tail following it. -/
def act (t : ℂ) (U : List ℂ) (z : ℂ) := value id t U + t^U.length * z

theorem act_append (U V : List ℂ) (z : ℂ) :
    act t (U ++ V) z = act t U (act t V z) := by
  simp only [act,block_append,length_append,pow_add]
  ring

/-- Reading any finite word is injective since the base is nonzero. -/
theorem act_injective (nt : t ≠ 0) (U : List ℂ) : Function.Injective (act t U) := by
  intro x y h
  exact mul_left_cancel₀ (pow_ne_zero U.length nt) (add_left_cancel h)

/-- Splitting at the start and end of U identifies its affine action
with the movement between the two actual normalized tail values. -/
theorem at_cut (nt : t ≠ 0) (sm : ‖t‖ < 1) (fin : (Set.range d).Finite)
    (x U : List ℂ) (pre : Begins d (x ++ U)) :
    digitTails t d x.length = act t U (digitTails t d (x ++ U).length) := by
  have one (p : List ℂ) (h : Begins d p) :
      digitTails t d 0 = act t p (digitTails t d p.length) := by
    have err := prefix_error nt (digitTails t d 0) d id p.length
    rw [value_prefix nt d id p h] at err
    unfold act
    conv_rhs => rhs; rhs; rw [digit_recurrence nt sm fin]
    exact sub_eq_iff_eq_add'.mp err
  apply act_injective nt x
  rw [← act_append,← one _ pre,← one _ (begins_shorter pre ⟨U,rfl⟩)]

/-- A shared list after two cuts gives equality of their indexed factors. -/
theorem same_cut (x y P : List ℂ) (hx : Begins d (x ++ P)) (hy : Begins d (y ++ P))
    (n : ℕ) (long : n ≤ P.length) : factorAt d n x.length = factorAt d n y.length := by
  have read (a : List ℂ) (ha : Begins d (a ++ P)) (i : Fin n) :
      factorAt d n a.length i = P[i.val]'(i.isLt.trans_le long) := by
    unfold factorAt
    rw [← ha _ (by rw [length_append];omega),List.getElem_append_right (by omega)]
    simp
  exact funext fun i => (read x hx i).trans (read y hy i).symm

/-- Level-n images after applying the two output blocks. -/
def piece (n : ℕ) (b : Bool) := (block φ n b).flatMap τ

/-- Full output before the start of level n. -/
def before (n : ℕ) := (prefixWord n).flatMap τ

theorem next_zero (n : ℕ) :
    piece τ (n+1) false = piece τ n true ++ (piece τ n false ++ piece τ n false) := by
  simp [piece,block,φ]

theorem next_one (n : ℕ) :
    piece τ (n+1) true = piece τ (n+1) false ++ piece τ n true := by
  simp [piece,block,φ]

/-- Despite the differing recursion conventions, expanding the seed
n times produces exactly the n-th generation of the tower. -/
theorem layer_eq (n : ℕ) :
    layer n = [false,true].flatMap (block φ n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have one : block φ 1 = φ := by funext b; cases b <;> rfl
    rw [layer,ih,Nat.add_comm n 1,decompose,one]

theorem before_step (n : ℕ) :
    before τ (n+1) = (before τ n ++ piece τ n false) ++ piece τ n true := by
  simp [before,prefixWord,layer_eq,piece]

theorem piece_lengths (ne : ∀ a, τ a ≠ []) (n : ℕ) :
    0 < (piece τ n false).length ∧ n+1 ≤ (piece τ n true).length := by
  induction n with
  | zero =>
    simpa [piece,block] using And.intro (length_pos_of_ne_nil (ne false)) (Nat.succ_le_iff.mpr (length_pos_of_ne_nil (ne true)))
  | succ n ih =>
    rw [next_one,next_zero]
    simp only [length_append]
    omega

/-- If two successive image maps fix z, their parents do as well.
From the word 1001 cancel 100, then cancel 1 in the word 100. A
strict contraction cannot have a two-cycle of distinct points. -/
theorem descend (ne : ∀ a, τ a ≠ []) (nt : t ≠ 0) (sm : ‖t‖ < 1) (z : ℂ) (n : ℕ)
    (fixed : ∀ b, act t (piece τ n b) z = z) : ∀ b, act t (τ b) z = z := by
  induction n with
  | zero => simpa [piece,block] using fixed
  | succ n ih =>
    have h := fixed true
    rw [next_one,act_append] at h
    have one := act_injective nt (piece τ (n+1) false) (h.trans (fixed false).symm)
    have h' := fixed false
    rw [next_zero,act_append,act_append] at h'
    have twice := act_injective nt (piece τ n true) (h'.trans one.symm)
    apply ih
    intro b
    cases b with
    | true => exact one
    | false =>
      let U := piece τ n false
      have nz : 1 + t^U.length ≠ 0 := by
        intro eq
        have e : t^U.length = -1 := by linear_combination eq
        have h := congrArg norm e
        rw [norm_pow,norm_neg,norm_one] at h
        exact (pow_lt_one₀ (norm_nonneg _) sm (piece_lengths τ ne n).1.ne').ne h
      apply sub_eq_zero.mp
      apply mul_left_cancel₀ nz
      rw [mul_zero]
      change (1+t^U.length)*(act t U z-z) = 0
      change act t U (act t U z) = z at twice
      unfold act at *
      linear_combination twice

/-- Any sufficiently late level has three starts sharing the same
long initial word. The third start is the start of the next layer. -/
theorem starts (hd : Output τ d) (n : ℕ) :
    let k := n+1
    let P := piece τ n true
    let X := before τ k
    let Y := X ++ piece τ k false
    Begins d (X ++ P) ∧ Begins d (Y ++ P) ∧ Begins d (before τ (k+1) ++ P) := by
  intro k P X Y
  have left (j : ℕ) : Begins d (before τ (j+1) ++ piece τ j true) := by
    have h : Begins d (before τ (j+1+1)) := hd _
    rw [before_step τ (j+1),next_zero] at h
    refine begins_shorter h ⟨(piece τ j false ++ piece τ j false) ++ piece τ (j+1) true,?_⟩
    simp only [append_assoc]
  refine ⟨left n,?_,?_⟩
  · have h : Begins d (before τ (k+1)) := hd _
    rw [before_step τ k,show piece τ k true = _ from next_one τ n] at h
    refine begins_shorter h ⟨(piece τ n false ++ piece τ n false) ++ P,?_⟩
    simp only [Y,X,P,k,next_zero,append_assoc]
  · have h := left k
    rw [show piece τ k true = _ from next_one τ n] at h
    refine begins_shorter h ⟨(piece τ n false ++ piece τ n false) ++ P,?_⟩
    simp only [P,next_zero,append_assoc]

#print axioms at_cut
#print axioms descend
#print axioms starts
end Cobham.BinaryTower
