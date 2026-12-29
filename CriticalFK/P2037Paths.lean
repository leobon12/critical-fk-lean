import CriticalFK.P1862One
import CriticalFK.P229Clock

/-! P2037, part 6 (nothing random): the addresses of a tour. `Path P a b`: b lies below a, and all addresses on the way (without a) have the property P.
`fresh_unique`: a caller is entered only once. `all_later`: every later jump of a visit is the birth of a child. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2037
open K13 P1862 P1832

inductive Path (P : S12.Address → Prop) (a : S12.Address) : S12.Address → Prop
  | refl : Path P a a
  | step {b : S12.Address} (i : ℕ) : Path P a b → P (kid b i) → Path P a (kid b i)

section
variable {P : S12.Address → Prop} {a b c : S12.Address}

theorem Path.trans (h : Path P a b) (h' : Path P b c) : Path P a c := by
  induction h' with
  | refl => exact h
  | step i _ hP ih => exact .step i ih hP

theorem Path.head (h : Path P a b) : a = b ∨ ∃ i, P (kid a i) ∧ Path P (kid a i) b := by
  induction h with
  | refl => exact .inl rfl
  | step i _ hP ih =>
    rcases ih with rfl | ⟨j, h1, h2⟩
    · exact .inr ⟨i, hP, .refl⟩
    · exact .inr ⟨j, h1, .step i h2 hP⟩

/-- Two addresses below one: one is below the other, or they are split. -/
theorem Path.two (hb : Path P c b) (ha : Path P c a) :
    Path P a b ∨ Path P b a ∨ ∃ d i j, i ≠ j ∧ Path P c d ∧ P (kid d i) ∧ P (kid d j) ∧ Path P (kid d i) a ∧ Path P (kid d j) b := by
  induction hb with
  | refl => exact .inr (.inl ha)
  | @step b i hb hP ih =>
    rcases ih with h | h | ⟨d, k, l, h1, h2, h3, h4, h5, h6⟩
    · exact .inl (.step i h hP)
    · rcases h.head with rfl | ⟨j, h1, h2⟩
      · exact .inl (.step i .refl hP)
      · by_cases hij : j = i
        · subst hij; exact .inr (.inl h2)
        · exact .inr (.inr ⟨b, j, i, hij, hb, h1, hP, h2, .refl⟩)
    · exact .inr (.inr ⟨d, k, l, h1, h2, h3, h4, h5, .step i h6 hP⟩)
end

abbrev Below := Path fun _ => True

theorem below_root (a : S12.Address) : Below [] a ∨ Below [0] a :=
  address_cases (fun a => Below [] a ∨ Below [0] a) (.inl .refl) (.inr .refl) (fun _ i h => h.imp (.step i · trivial) (.step i · trivial)) a

variable {r : Tour} {V : S12.Address → Visit}

/-- The visit goes on in the caller of its parent. -/
abbrev Run (V : S12.Address → Visit) := Path fun a => (V a).fresh = false

theorem fresh_of (hV : IsTour r.2 V) {a : S12.Address} (h : (V a).fresh = true) :
    (V a).start = 0 ∧ (V a).goal = 0 ∧ reg r (V a) = region r (V a).caller := by
  rcases (begun hV a).2 with ⟨-, h1, h2, h3⟩ | ⟨h1, -⟩
  · exact ⟨h1, h2, by rw [reg, h3]; rfl⟩
  · rw [h] at h1; cases h1

theorem entrance (hV : IsTour r.2 V) (a : S12.Address) : ∃ b, (V b).fresh = true ∧ Run V b a := by
  refine address_cases (fun a => ∃ b, (V b).fresh = true ∧ Run V b a) ⟨_, hV.blue.fresh, .refl⟩ ⟨_, hV.red.fresh, .refl⟩ (fun a i ⟨b, h1, h2⟩ => ?_) a
  cases h : (V (kid a i)).fresh
  · exact ⟨b, h1, .step i h2 h⟩
  · exact ⟨_, h, .refl⟩

theorem kid_run (hV : IsTour r.2 V) {a : S12.Address} {i : ℕ} (h : (V (kid a i)).fresh = false) : ∃ e, (V a).Cut r.2.1 i e ∧
    (V (kid a i)).caller = (V a).caller ∧ (V (kid a i)).start = e.1 ∧
    Stay (marks r (V a).caller) (height r (V a).caller) (filling r (V a).caller) (V a).goal e (V (kid a i)).goal := by
  obtain ⟨e, he, hc⟩ := hV.children a i
  obtain ⟨k, hk⟩ := step (begun hV a) he hc
  rcases hk.kind with ⟨h1, -⟩ | ⟨-, h1, h2, -, h3, h4⟩
  · rw [h] at h1; cases h1
  · refine ⟨e, he, h1, h2, ?_⟩
    rw [h4]
    exact Nat.sInf_mem (s := {i | Stay _ _ _ (V a).goal e i}) h3

theorem run_caller (hV : IsTour r.2 V) {a b : S12.Address} (h : Run V a b) : (V b).caller = (V a).caller := by
  induction h with
  | refl => rfl
  | step i _ hP ih => obtain ⟨e, -, h1, -⟩ := kid_run hV hP; exact h1.trans ih

theorem run_start (hV : IsTour r.2 V) {a b : S12.Address} (h : Run V a b) : (V a).start ≤ (V b).start := by
  induction h with
  | refl => exact le_rfl
  | step i _ hP ih => obtain ⟨e, h0, -, h1, -⟩ := kid_run hV hP; exact ih.trans (h1 ▸ h0.1.2.le)

theorem below_reg (G : Good r) (hV : IsTour r.2 V) {a b : S12.Address} (h : Below a b) : reg r (V b) ⊆ reg r (V a) := by
  induction h with
  | refl => exact subset_rfl
  | step i _ _ ih => obtain ⟨e, k, h⟩ := kid_step hV _ i; exact (h.sub G (begun hV _)).trans ih

/-- The pieces of one branch are disjoint. -/
def Apart (r : Tour) : Prop := ∀ n, Met r.2.1 n → ∀ i e e' k k', Piece (marks r n) (height r n) (filling r n) i e k →
  Piece (marks r n) (height r n) (filling r n) i e' k' → e ≠ e' → Disjoint (S10.childDomain k) (S10.childDomain k')

theorem cut_ne {σ : Slice} {W : Visit} {i j : ℕ} {e e' : ℝ≥0 × S07.Side} (h : W.Cut σ i e) (h' : W.Cut σ j e') (hij : i ≠ j) : e ≠ e' := fun he => by
  subst he
  exact hij (by exact_mod_cast h.2.1.symm.trans h'.2.1)

theorem kids_apart (G : Good r) (hA : Apart r) (hV : IsTour r.2 V) (a : S12.Address) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (reg r (V (kid a i))) (reg r (V (kid a j))) := by
  obtain ⟨e, he, hc⟩ := hV.children a i
  obtain ⟨e', he', hc'⟩ := hV.children a j
  have hB := begun hV a
  obtain ⟨k, h⟩ := step hB he hc
  obtain ⟨k', h'⟩ := step hB he' hc'
  rw [h.place, h'.place]
  have hd := hA _ hB.1 _ _ _ _ _ h.piece h'.piece (cut_ne he he' hij)
  have s1 := ((G.pieces _ hB.1).sub _ _ _ h.piece).1
  have s2 := ((G.pieces _ hB.1).sub _ _ _ h'.piece).1
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
  exact disjoint_left.1 hd hz (inj G hB.1 (s2 hw) (s1 hz) e ▸ hw)

/-- **A caller is entered only once.** -/
theorem fresh_unique (G : Good r) (hA : Apart r) (hV : IsTour r.2 V) {a b : S12.Address} (ha : (V a).fresh = true) (hb : (V b).fresh = true)
    (h : (V a).caller = (V b).caller) : a = b := by
  have ra := (fresh_of hV ha).2.2
  have rb := (fresh_of hV hb).2.2
  rw [← h] at rb
  have hne : (region r (V a).caller).Nonempty := ⟨_, mem_image_of_mem _ (Metric.mem_ball_self one_pos)⟩
  -- nothing below a kid has the whole region
  have key : ∀ {x y : S12.Address}, reg r (V x) = region r (V a).caller → reg r (V y) = region r (V a).caller → (V x).caller = (V a).caller → Below x y → x = y := by
    intro x y hx hy hc hxy
    rcases hxy.head with e | ⟨i, -, h2⟩
    · exact e
    obtain ⟨e, k, hs⟩ := kid_step hV x i
    have hB := begun hV x
    refine absurd (Subset.antisymm ((hs.sub G hB).trans hx.subset) (hy ▸ below_reg G hV h2)) ?_
    rw [← hc]; exact hs.ne G hB
  have two : ∀ {c : S12.Address}, Below c a → Below c b → a = b := by
    intro c h1 h2
    rcases h2.two h1 with h | h' | ⟨d, i, j, hij, -, -, -, h3, h4⟩
    · exact key ra rb rfl h
    · exact (key rb ra h.symm h').symm
    · have := kids_apart G hA hV d hij
      have h5 := below_reg G hV h3
      have h6 := below_reg G hV h4
      rw [ra] at h5; rw [rb] at h6
      obtain ⟨z, hz⟩ := hne
      exact absurd (h6 hz) (disjoint_left.1 this (h5 hz))
  have hd : ∀ {x y : S12.Address}, Below [] x → Below [0] y → reg r (V x) = region r (V a).caller → reg r (V y) = region r (V a).caller → False := by
    intro x y h1 h2 hx hy
    have h5 := below_reg G hV h1
    have h6 := below_reg G hV h2
    rw [hx, reg_enters hV.blue] at h5; rw [hy, reg_enters hV.red] at h6
    obtain ⟨z, hz⟩ := hne
    exact disjoint_left.1 (root_two G hV.roots).disj (h5 hz) (h6 hz)
  rcases below_root a with h1 | h1 <;> rcases below_root b with h2 | h2
  · exact two h1 h2
  · exact (hd h1 h2 ra rb).elim
  · exact (hd h2 h1 rb ra).elim
  · exact two h1 h2

/-- Only finitely many jumps are larger than a positive number. -/
theorem finite_large {v : S07.CornerPath} (hv : S07.CornerRegular v) {s : ℝ} (hs : 0 < s) :
    {l | S07.IsJump v l ∧ s < |S07.sideJump v l.2 l.1|}.Finite := by
  have h : ∀ a : S07.Side, {t : ℝ≥0 | S07.IsJump v (t, a) ∧ s < |S07.sideJump v a t|}.Finite := fun a =>
    (MoT.Pf.S27_F1.finite_jumps (P164.coord_cadlag a v.2) hs v.1.toNNReal).subset fun t ht => by
      have h1 : t ≤ v.1.toNNReal := by
        have := ht.1.2.1.le
        rw [← ENNReal.coe_toNNReal hv.2.1.ne] at this; exact_mod_cast this
      exact ⟨h1, ht.2⟩
  refine (((h .left).image fun t => (t, S07.Side.left)).union ((h .right).image fun t => (t, S07.Side.right))).subset ?_
  rintro ⟨t, a⟩ ht
  cases a
  · exact .inl ⟨t, ht, rfl⟩
  · exact .inr ⟨t, ht, rfl⟩

/-- **Every later jump is the birth of a child.** -/
theorem all_later (hV : IsTour r.2 V) {a : S12.Address} (hR : S07.CornerRegular ((V a).path r.2.1)) {e : ℝ≥0 × S07.Side} (he : (V a).Later r.2.1 e) :
    ∃ i, (V a).Cut r.2.1 i e := by
  have hf : {l | (V a).Later r.2.1 l ∧ (V a).size r.2.1 e < (V a).size r.2.1 l}.Finite :=
    (finite_large hR (abs_pos.2 he.1.2.2)).subset fun l hl => ⟨hl.1.1, hl.2⟩
  obtain ⟨N, hN⟩ := hf.exists_encard_eq_coe
  obtain ⟨j, hj, -⟩ := hV.children a N
  refine ⟨N, ?_⟩
  obtain ⟨h1, h2, h3⟩ := hj
  rcases lt_trichotomy ((V a).size r.2.1 j) ((V a).size r.2.1 e) with hl | hl | hl
  · exfalso
    have hs : {l | (V a).Later r.2.1 l ∧ (V a).size r.2.1 e < (V a).size r.2.1 l} ⊂ {l | (V a).Later r.2.1 l ∧ (V a).size r.2.1 j < (V a).size r.2.1 l} :=
      ⟨fun l hl' => ⟨hl'.1, hl.trans hl'.2⟩, fun hs => lt_irrefl _ (hs ⟨he, hl⟩).2⟩
    have := hf.encard_lt_encard hs
    rw [h2, hN] at this
    exact lt_irrefl _ this
  · obtain rfl := h3 e he hl.symm
    exact ⟨h1, h2, h3⟩
  · exfalso
    have hs : {l | (V a).Later r.2.1 l ∧ (V a).size r.2.1 j < (V a).size r.2.1 l} ⊂ {l | (V a).Later r.2.1 l ∧ (V a).size r.2.1 e < (V a).size r.2.1 l} :=
      ⟨fun l hl' => ⟨hl'.1, hl.trans hl'.2⟩, fun hs => lt_irrefl _ (hs ⟨h1, hl⟩).2⟩
    have := (Set.finite_of_encard_eq_coe h2).encard_lt_encard hs
    rw [h2, hN] at this
    exact lt_irrefl _ this

end CriticalFK.P2037
#print axioms CriticalFK.P2037.fresh_unique
#print axioms CriticalFK.P2037.all_later
