import Proofs.NumberTheory.RecordSample
import Proofs.NumberTheory.DomainUniform

/-!
# Counting matches without a subspace hypothesis

The two sizes of gap give complementary subsets of the grid. The
base, field and envelope are fixed before the constants. All other
parameters, in particular the heights and the local input coefficients,
may vary with the record. Membership of the approximation domains and
the determinant exclusions are consequences of the match estimates.
-/
noncomputable section
namespace CriticalArc.Records.Scheme
open NumberField _root_.Height Filter Real Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-- A separated finite collection of matches. H bounds the input and
its conjugates. The starts, lengths and differences need satisfy the
conditions only at indices in Z. -/
def Count (p : Scheme K) (C J : ℝ) (R : ℕ) : Prop :=
  ∀ H : ℝ, 1 ≤ H → ∀ (x : K) (y : AbsoluteValue K ℝ → K),
    logHeight₁ x ≤ H → (∀ v, logHeight₁ (y v) ≤ H) →
  ∀ (Z : Finset ℕ) (k i j : ℕ → ℕ) (D : ℕ → K),
    (∀ a ∈ Z, J*R*H ≤ k a) →
    (∀ a ∈ Z, p.Match x y R (k a) (i a) (j a) (D a)) →
    (∀ a ∈ Z, ∀ b ∈ Z, a < b → R^2*j a ≤ k b) →
    (Z.card : ℝ) ≤ C*R^2*log R

/-- Uniform finite bound for both systems combined. This proof uses
one common cover per dimension, even when every sample has a different
tuple of weights. -/
theorem count_matches (p : Scheme K) :
    ∃ C J : ℝ, 0 < C ∧ 1 ≤ J ∧ ∀ᶠ R : ℕ in atTop, p.Count C J R := by
  obtain ⟨C₃,J₃,c₃,_,dom₃⟩ := uniform_domains p.S (n := 3) (D := allowance p.S p.b p.A 3)
    (F := entries p.S 3) (by decide) p.ep p.eu (le_max_left _ _) (by unfold entries; positivity)
  obtain ⟨C₂,J₂,c₂,_,dom₂⟩ := uniform_domains p.S (n := 2) (D := allowance p.S p.b p.A 2)
    (F := entries p.S 2) (by decide) p.ep p.eu (le_max_left _ _) (by unfold entries; positivity)
  let J := max 1 (max J₃ J₂)
  have j1 : 1 ≤ J := le_max_left _ _
  refine ⟨C₃+C₂,J,add_pos c₃ c₂,j1,?_⟩
  filter_upwards [p.ready_eventually,dom₃,dom₂] with R ready long short
  intro H hp x y hx hy Z k i j D sizes data sep
  have hh := zero_lt_one.trans_le hp
  have rp := zero_lt_one.trans_le ready.1
  have ap := zero_le_one.trans p.ap
  have jk (a : ℕ) (ha : a ∈ Z) : k a ≤ j a :=
    (data a ha).start.trans (data a ha).bounds.before.le
  have rle (a : ℕ) (ha : a ∈ Z) : R ≤ k a := by
    have hr := le_mul_of_one_le_left rp.le j1
    exact_mod_cast (hr.trans (le_mul_of_one_le_right (rp.le.trans hr) hp)).trans (sizes a ha)
  have input (a : ℕ) (ha : a ∈ Z) : logHeight₁ x ≤ j a :=
    hx.trans ((le_mul_of_one_le_left hh.le (one_le_mul_of_one_le_of_one_le j1 ready.1)).trans
      ((sizes a ha).trans (Nat.cast_le.mpr (jk a ha))))
  have large {J' : ℝ} (hJ : J' ≤ J) (a : ℕ) (ha : a ∈ Z) :
      0 < j a ∧ J'*R*H ≤ j a :=
    ⟨Nat.zero_lt_of_lt (data a ha).bounds.before,
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJ rp.le) hh.le).trans
        ((sizes a ha).trans (Nat.cast_le.mpr (jk a ha)))⟩
  have js (a : ℕ) (ha : a ∈ Z) (b : ℕ) (hb : b ∈ Z) (ab : a < b) :
      R^2*j a ≤ j b := (sep a ha b hb ab).trans (jk b hb)
  have early (a : ℕ) (ha : a ∈ Z) (b : ℕ) (hb : b ∈ Z) (ab : a < b) :=
    (data a ha).gap ready (input a ha) ((sep a ha b hb ab).trans (data b hb).start)
  have budget (a : ℕ) (ha : a ∈ Z) :=
    both_budgets ap (data a ha).bounds (data a ha).envelope
  let wide (a : ℕ) := p.ε*k a ≤ ((j a:ℝ)-i a)*p.price
  let L := Z.filter wide
  let U := Z.filter (fun a => ¬wide a)
  have lz : L ⊆ Z := filter_subset _ _
  have uz : U ⊆ Z := filter_subset _ _
  have n₃ : (L.card : ℝ) ≤ C₃*R^2*log R := by
    apply long H hp (longForms y) (long_independent y) (long_height p.S hh.le hy)
      L (fun a => ![p.b^j a,p.b^i a,D a]) j
      (fun a => longWeights p.b ((k a : ℝ) • p.e) (i a) (j a))
      (fun a ha => large ((le_max_left _ _).trans (le_max_right _ _)) a (lz ha))
      (fun a ha => (data a (lz ha)).long_saving ready)
      (fun a ha => (budget a (lz ha)).1)
      (fun a ha => (data a (lz ha)).bounds.long_domain)
      (fun a ha b hb => js a (lz ha) b (lz hb))
    intro V proper a ha b hb c hc ab bc first second third
    have ma := data a (lz ha)
    have mb := data b (lz hb)
    have mc := data c (lz hc)
    have le : j b ≤ j c := (Nat.le_mul_of_pos_left _ (pow_pos (by exact_mod_cast rp : 0 < R) 2)).trans
      (js b (lz hb) c (lz hc) bc)
    exact powers_no_plane p.f (p.f x) p.big V proper first second third
      ma.bounds.before.le mb.bounds.before.le le
      (mc.apart ready (mem_filter.mp hc).2 (Nat.zero_lt_of_lt mb.bounds.before)
        (sep b (lz hb) c (lz hc) bc))
      (early a (lz ha) b (lz hb) ab) (le_min_iff.mp mb.small).1 (le_min_iff.mp mc.small).1
  have n₂ : (U.card : ℝ) ≤ C₂*R^2*log R := by
    apply short H hp (shortForms y) (short_independent y) (short_height p.S hh.le hy)
      U (fun a => ![p.b^j a-p.b^i a,D a]) j
      (fun a => shortWeights p.b ((k a : ℝ) • p.e) (i a) (j a))
      (fun a ha => large ((le_max_right _ _).trans (le_max_right _ _)) a (uz ha))
      (fun a ha => (data a (uz ha)).short_saving ready (rle a (uz ha))
        (lt_of_not_ge (mem_filter.mp ha).2))
      (fun a ha => (budget a (uz ha)).2)
      (fun a ha => (data a (uz ha)).bounds.short_domain)
      (fun a ha b hb => js a (uz ha) b (uz hb))
    intro V proper a ha b hb c hc ab bc first second third
    have ma := data a (uz ha)
    have mb := data b (uz hb)
    exact powers_no_line p.f (p.f x) p.big V proper first second ma.bounds.before.le
      mb.bounds.before ((mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 8)
        (by positivity)).trans_lt (early a (uz ha) b (uz hb) ab)) (le_min_iff.mp mb.small).2
  have count : L.card + U.card = Z.card := card_filter_add_card_filter_not ..
  rw [← count,Nat.cast_add]
  linarith

#print axioms count_matches
end CriticalArc.Records.Scheme
