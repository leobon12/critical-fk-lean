import CriticalFK.P2037Paths
import CriticalFK.P2037Split
import CriticalFK.P1552Route

/-! P2037, part 7 (nothing random): **every time of a branch belongs to exactly one address** (`coverings_of`), if every caller has times of separation. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2037
open K13 P1862 P1832 S07 P1552

/-- Every caller of the tour has times of separation. -/
abbrev Splits (r : Tour) (τ : ℕ → ℕ → ℕ → ℝ≥0) : Prop := ∀ n, Met r.2.1 n → Split (marks r n) (height r n) (filling r n) (τ n)

/-- The targets i and j are not separated at the time t. -/
def Same (f : ℕ → ℕ → ℝ≥0) (t : ℝ≥0) (i j : ℕ) : Prop := i = j ∨ t < f i j

section Split
variable {m : S10.MarkSample} {c : ℝ} {J : Fld dWin} {f : ℕ → ℕ → ℝ≥0} (S : Split m c J f)
include S

theorem Split.same_symm {t : ℝ≥0} {i j : ℕ} (h : Same f t i j) : Same f t j i := h.imp Eq.symm fun h => S.symm i j ▸ h

/-- Separation is an ultrametric. -/
theorem Split.same_trans {t : ℝ≥0} {i j k : ℕ} (h : Same f t i j) (h' : Same f t j k) : Same f t i k := by
  rcases h with rfl | h
  · exact h'
  rcases h' with rfl | h'
  · exact .inr h
  by_cases hik : i = k
  · exact .inl hik
  by_cases hij : i = j
  · subst hij; exact .inr h'
  by_cases hjk : j = k
  · subst hjk; exact .inr h
  refine .inr (lt_of_not_ge fun hle => ?_)
  obtain ⟨σ, hσ⟩ := S.apart i k hik
  have h1 := ((S.agree i j hij _ (hle.trans_lt h) _ le_rfl).2 σ).2 (S.pos i k hik)
  have h2 := ((S.agree j k hjk _ (hle.trans_lt h') _ le_rfl).2 σ).2 (S.pos i k hik)
  exact hσ (h1.2.trans h2.2)

omit S in
theorem not_same {i j : ℕ} (hij : i ≠ j) : ¬Same f (f i j) i j := fun h => h.elim hij (lt_irrefl _)
end Split

theorem Same.mono {f : ℕ → ℕ → ℝ≥0} {t s : ℝ≥0} {i j : ℕ} (h : Same f t i j) (hs : s ≤ t) : Same f s i j := h.imp_right hs.trans_lt

variable {r : Tour} {V : S12.Address → Visit} {τ : ℕ → ℕ → ℕ → ℝ≥0}

theorem piece_image (n j : ℕ) (σ : S07.Side) (q : ℝ≥0) :
    piece r.2 n j σ q = (quantum r.2.1 n).embed '' pieceB (br (marks r n) (height r n) (filling r n) j) σ q := by
  unfold piece pieceB
  rw [branch_eq]
  cases jumpComponent (br (marks r n) (height r n) (filling r n) j) q σ with
  | none => exact (image_empty _).symm
  | some k => rfl

/-- **Two branches of a caller agree exactly before their separation.** -/
theorem agree_iff (G : Good r) (S : Splits r τ) {n : ℕ} (hn : Met r.2.1 n) {i j : ℕ} {t : ℝ≥0} : Agree r.2 n i j t ↔ Same (τ n) t i j := by
  constructor
  · intro h
    by_contra hs
    have hij : i ≠ j := fun e => hs (.inl e)
    have hle : τ n i j ≤ t := le_of_not_gt fun e => hs (.inr e)
    obtain ⟨σ, hσ⟩ := (S n hn).apart i j hij
    have h1 := (((h _ hle).2 σ).2 ((S n hn).pos i j hij)).2
    rw [piece_image, piece_image] at h1
    exact hσ (((inj G hn).image_eq_image_iff ((S n hn).inside _ _ _) ((S n hn).inside _ _ _)).1 h1)
  · rintro (rfl | h)
    · exact agree_refl _ _ _ _
    · by_cases hij : i = j
      · subst hij; exact agree_refl _ _ _ _
      intro q hq
      obtain ⟨h1, h2⟩ := (S n hn).agree i j hij t h q hq
      refine ⟨congrArg (quantum r.2.1 n).embed h1, fun σ => ⟨(h2 σ).1, fun h0 => ⟨((h2 σ).2 h0).1, ?_⟩⟩⟩
      rw [piece_image, piece_image, ((h2 σ).2 h0).2]

/-- **Which address covers which time.** -/
theorem covers_iff (G : Good r) (S : Splits r τ) {n : ℕ} (hn : Met r.2.1 n) {j : ℕ} {u : ℝ≥0} {b : S12.Address} :
    Covers r.2 V n j u b ↔ (V b).caller = n ∧ (V b).start ≤ u ∧ (u : ℝ≥0∞) < life r.2 n j ∧ Same (τ n) u (V b).goal j := by
  constructor
  · rintro ⟨h1, h2, t, h3, h4, h5, h6⟩
    exact ⟨h1, h2, lt_trans (by exact_mod_cast h3) h5, ((agree_iff G S hn).1 h6).mono h3.le⟩
  · rintro ⟨h1, h2, h3, h4⟩
    by_cases hg : (V b).goal = j
    · obtain ⟨t, h5, h6⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h3
      exact ⟨h1, h2, t, by exact_mod_cast h5, by rw [hg]; exact h6, h6, by rw [hg]; exact agree_refl _ _ _ _⟩
    · obtain ⟨t, h5, h6⟩ := exists_between (h4.resolve_left hg)
      have a1 := (S n hn).life _ _ hg
      have a2 := (S n hn).life _ _ (Ne.symm hg)
      rw [(S n hn).symm] at a2
      exact ⟨h1, h2, t, h5, lt_trans (by exact_mod_cast h6) a1, lt_trans (by exact_mod_cast h6) a2, (agree_iff G S hn).2 (.inr h6)⟩

/-- One step in the same caller: the start of the kid is the separation of the two goals. -/
theorem kid_split (S : Splits r τ) (hV : IsTour r.2 V) {a : S12.Address} {i : ℕ} (h : (V (kid a i)).fresh = false) :
    (V a).goal ≠ (V (kid a i)).goal ∧ (V (kid a i)).start = τ (V a).caller (V a).goal (V (kid a i)).goal ∧ (V a).start < (V (kid a i)).start := by
  obtain ⟨e, h1, -, h3, h4⟩ := kid_run hV h
  obtain ⟨h5, h6⟩ := (S _ (begun hV a).1).of_stay _ _ _ h1.1.1 h4
  exact ⟨h5, h3.trans h6.symm, h3 ▸ h1.1.2⟩

/-- Goals below a visit of the same caller stay with it. -/
theorem run_same (S : Splits r τ) (hV : IsTour r.2 V) {a b : S12.Address} (h : Run V a b) : Same (τ (V a).caller) (V a).start (V a).goal (V b).goal := by
  have hS := S _ (begun hV a).1
  induction h with
  | refl => exact .inl rfl
  | @step b i hb hP ih =>
    obtain ⟨-, h2, h3⟩ := kid_split S hV hP
    rw [run_caller hV hb] at h2
    exact hS.same_trans ih (.inr (((run_start hV hb).trans_lt h3).trans_eq h2))

/-- **Two addresses of one caller are separated before both have begun.** -/
theorem run_unique (S : Splits r τ) (hV : IsTour r.2 V) {a b c : S12.Address} {u : ℝ≥0} (ha : Run V c a) (hb : Run V c b) (h1 : (V a).start ≤ u)
    (h2 : (V b).start ≤ u) (h : Same (τ (V c).caller) u (V a).goal (V b).goal) : a = b := by
  have hS := S _ (begun hV c).1
  -- one below the other
  have one : ∀ {x y : S12.Address}, Run V c x → Run V x y → (V y).start ≤ u → Same (τ (V c).caller) u (V x).goal (V y).goal → x = y := by
    intro x y hx hxy hy hs
    rcases hxy.head with e | ⟨i, hf, hi⟩
    · exact e
    exfalso
    obtain ⟨g1, g2, -⟩ := kid_split S hV hf
    have g3 := run_same S hV hi
    have g4 := (run_start hV hi).trans hy
    rw [run_caller hV (hx.step i hf)] at g3
    rw [run_caller hV hx] at g2
    refine not_same (f := τ (V c).caller) g1 ?_
    rw [← g2]
    exact hS.same_trans (hs.mono g4) (hS.same_symm g3)
  -- split at d
  have two : ∀ {d x y : S12.Address} {i j : ℕ}, Run V c d → (V (kid d i)).fresh = false → (V (kid d j)).fresh = false → Run V (kid d i) x →
      Run V (kid d j) y → (V x).start ≤ u → Same (τ (V c).caller) u (V x).goal (V y).goal → (V (kid d i)).start < (V (kid d j)).start → False := by
    intro d x y i j hd fi fj hx hy su hs hlt
    obtain ⟨g1, g2, -⟩ := kid_split S hV fi
    obtain ⟨-, k2, -⟩ := kid_split S hV fj
    have g3 := run_same S hV hx
    have k3 := run_same S hV hy
    rw [run_caller hV (hd.step i fi)] at g3
    rw [run_caller hV (hd.step j fj)] at k3
    rw [run_caller hV hd] at g2 k2
    refine not_same (f := τ (V c).caller) g1 ?_
    rw [← g2]
    have q1 : Same (τ (V c).caller) (V (kid d i)).start (V d).goal (V (kid d j)).goal := .inr (hlt.trans_eq k2)
    exact hS.same_trans (hS.same_trans (hS.same_trans q1 (k3.mono hlt.le)) (hS.same_symm (hs.mono ((run_start hV hx).trans su)))) (hS.same_symm g3)
  rcases hb.two ha with h' | h' | ⟨d, i, j, hij, hd, fi, fj, h3, h4⟩
  · exact one ha h' h2 h
  · exact (one hb h' h1 (hS.same_symm h)).symm
  · exfalso
    rcases lt_trichotomy (V (kid d i)).start (V (kid d j)).start with hl | hl | hl
    · exact two hd fi fj h3 h4 h1 h hl
    · obtain ⟨e, he, -, e1, -⟩ := kid_run hV fi
      obtain ⟨e', he', -, e2, -⟩ := kid_run hV fj
      refine cut_ne he he' hij (Prod.ext (e1.symm.trans (hl.trans e2)) ?_)
      have ht : e.1 = e'.1 := e1.symm.trans (hl.trans e2)
      have hc := ((S _ (begun hV d).1).corner (V d).goal).2.2.2.2.2.2 e.1
      have n1 := he.1.1.2.2
      have n2 := he'.1.1.2.2
      obtain ⟨t, s⟩ := e
      obtain ⟨t', s'⟩ := e'
      obtain rfl : t = t' := ht
      cases s <;> cases s'
      · rfl
      · exact (hc.elim n1 n2).elim
      · exact (hc.elim n2 n1).elim
      · rfl
    · exact two hd fj fi h4 h3 h2 (hS.same_symm h) hl

/-- Go down towards the target j. -/
theorem exists_cover (G : Good r) (S : Splits r τ) (hV : IsTour r.2 V) {n j : ℕ} {u : ℝ≥0} (hn : Met r.2.1 n) (hu : (u : ℝ≥0∞) < life r.2 n j) :
    ∀ (N : ℕ) (b : S12.Address), (V b).caller = n → (V b).start ≤ u → Same (τ n) (V b).start (V b).goal j → (V b).goal ≤ j →
      ((Finset.range j).filter fun k => (V b).start < τ n k j).card ≤ N → ∃ b, Covers r.2 V n j u b := by
  have hS := S n hn
  intro N
  induction N with
  | zero =>
    intro b h1 h2 h3 h4 h5
    refine ⟨b, (covers_iff G S hn).2 ⟨h1, h2, hu, .inl ?_⟩⟩
    by_contra hg
    have : (V b).goal ∈ (Finset.range j).filter fun k => (V b).start < τ n k j :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_of_le_of_ne h4 hg), h3.resolve_left hg⟩
    exact absurd (Finset.card_pos.2 ⟨_, this⟩) (by omega)
  | succ N ih =>
    intro b h1 h2 h3 h4 h5
    by_cases hs : Same (τ n) u (V b).goal j
    · exact ⟨b, (covers_iff G S hn).2 ⟨h1, h2, hu, hs⟩⟩
    have hg : (V b).goal ≠ j := fun e => hs (.inl e)
    have hle : τ n (V b).goal j ≤ u := le_of_not_gt fun e => hs (.inr e)
    have hlt := h3.resolve_left hg
    obtain ⟨σ, j1, j2, j3⟩ := hS.stay _ _ hg
    have hB := begun hV b
    have hL : (V b).Later r.2.1 (τ n (V b).goal j, σ) := ⟨by subst h1; exact j1, hlt⟩
    have hR : CornerRegular ((V b).path r.2.1) := (S _ hB.1).corner (V b).goal
    obtain ⟨i, hi⟩ := all_later hV hR hL
    obtain ⟨e, he, k, hk, hW⟩ := hV.children b i
    obtain rfl := cut_unique hi he
    have hst : (V b).Stays r.2.1 (τ n (V b).goal j, σ) j := stays_iff.2 (by rw [h1]; exact j3)
    have hneg : ¬0 < sideJump ((V b).path r.2.1) σ (τ n (V b).goal j) := by subst h1; exact not_lt.2 j2.le
    dsimp only at hW
    rw [ite_eq_right hneg, ite_eq_left ⟨j, hst⟩] at hW
    have g0 : (V (kid b i)).goal = sInf {i | (V b).Stays r.2.1 (τ n (V b).goal j, σ) i} := by rw [hW]
    have s0 : (V (kid b i)).start = τ n (V b).goal j := by rw [hW]
    have g1 : (V (kid b i)).goal ≤ j := g0 ▸ Nat.sInf_le hst
    have g2 : (V b).Stays r.2.1 (τ n (V b).goal j, σ) (V (kid b i)).goal := by
      rw [g0]; exact Nat.sInf_mem (s := {i | (V b).Stays r.2.1 (τ n (V b).goal j, σ) i}) ⟨j, hst⟩
    have g3 := stays_iff.1 g2
    rw [h1] at g3
    obtain ⟨g4, g5⟩ := hS.of_stay _ _ _ j1 g3
    refine ih (kid b i) (by rw [hW]; exact h1) (s0 ▸ hle) ?_ g1 ?_
    · by_cases hj : (V (kid b i)).goal = j
      · exact .inl hj
      · rw [s0]
        refine .inr ?_
        have := hS.later _ _ _ g4 hg hj g5
        exact lt_of_eq_of_lt (Eq.symm g5) this
    · refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ⟨fun k hk => ?_, fun hsub => ?_⟩) h5)
      · obtain ⟨m1, m2⟩ := Finset.mem_filter.1 hk
        rw [s0] at m2
        exact Finset.mem_filter.2 ⟨m1, hlt.trans m2⟩
      · have := hsub (Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_of_le_of_ne h4 hg), hlt⟩)
        have := (Finset.mem_filter.1 this).2
        rw [s0] at this
        exact lt_irrefl _ this

/-- **Every time of a branch belongs to exactly one address**: one sample, nothing random. -/
theorem coverings_of (G : Good r) (S : Splits r τ) (hV : IsTour r.2 V) {w : Full} (hw : w.2 = r.2) : Coverings w V := by
  have hA : Apart r := fun n hn => (S n hn).disj
  refine ⟨?_, ?_⟩ <;> rw [hw]
  · rintro n ⟨a, rfl⟩ j u hu
    obtain ⟨b, h1, h2⟩ := entrance hV a
    obtain ⟨f1, f2, -⟩ := fresh_of hV h1
    have hn := (begun hV a).1
    refine exists_cover G S hV hn hu _ b (run_caller hV h2).symm (f1 ▸ zero_le) ?_ (f2 ▸ Nat.zero_le _) le_rfl
    rw [f1, f2]
    by_cases hj : 0 = j
    · exact .inl hj
    · exact .inr ((S _ hn).pos _ _ hj)
  · intro n j u b b' hb hb'
    have hn : Met r.2.1 n := hb.1 ▸ (begun hV b).1
    obtain ⟨h1, h2, -, h3⟩ := (covers_iff G S hn).1 hb
    obtain ⟨k1, k2, -, k3⟩ := (covers_iff G S hn).1 hb'
    obtain ⟨c, c1, c2⟩ := entrance hV b
    obtain ⟨c', d1, d2⟩ := entrance hV b'
    have e1 := run_caller hV c2
    have e2 := run_caller hV d2
    obtain rfl := fresh_unique G hA hV c1 d1 (by rw [← e1, ← e2, h1, k1])
    refine run_unique S hV c2 d2 h2 k2 ?_
    rw [← e1, h1]
    exact (S n hn).same_trans h3 ((S n hn).same_symm k3)

end CriticalFK.P2037
#print axioms CriticalFK.P2037.coverings_of
