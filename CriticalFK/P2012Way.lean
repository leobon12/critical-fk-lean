import CriticalFK.P2012Pos

/-! P2012: the way round the pinches. In a window every place of the contour which is not in the far set `Z` can be joined to every other one in the
closed disc without `Z`: labels just below an enclosed tip are connected and are no points outside of the window (`Good.off`), and at every time
one side is enclosed (`Window.side`). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2012
open S07 S09

variable {β : CriticalBranch} {t₁ t₂ : ℝ≥0} {lo hi : Side → ℝ}

/-- Heights which are lower than everything left and right of `p` in the window are left out. -/
def Low (β : CriticalBranch) (lo hi : Side → ℝ) (a : Side) (p h : ℝ) : Prop :=
  (∃ d ∈ Icc (lo a) p, ht β a d < h) ∧ (∃ d ∈ Icc p (hi a), ht β a d < h) ∧ h < ht β a p

theorem Low.enc {a : Side} {p h : ℝ} (H : Low β lo hi a p h) : Enc β lo hi a p := by
  obtain ⟨⟨d, hd, h1⟩, ⟨d', hd', h2⟩, h3⟩ := H
  exact ⟨⟨d, hd, h1.trans h3⟩, d', hd', h2.trans h3⟩

/-- Heights between a bound and the height of an enclosed position. -/
theorem Enc.low {a : Side} {p : ℝ} (H : Enc β lo hi a p) {b : ℝ} (hb : b < ht β a p) : ∃ h, Low β lo hi a p h ∧ b < h := by
  obtain ⟨⟨d, hd, h1⟩, d', hd', h2⟩ := H
  obtain ⟨h, h3, h4⟩ := exists_between (max_lt (max_lt h1 h2) hb)
  obtain ⟨h5, h7⟩ := max_lt_iff.1 h3
  obtain ⟨h5, h6⟩ := max_lt_iff.1 h5
  exact ⟨h, ⟨⟨d, hd, h5⟩, ⟨d', hd', h6⟩, h4⟩, h7⟩

theorem Low.up {a : Side} {p h h' : ℝ} (H : Low β lo hi a p h) (h1 : h ≤ h') (h2 : h' < ht β a p) : Low β lo hi a p h' := by
  obtain ⟨⟨d, hd, k1⟩, ⟨d', hd', k2⟩, h3⟩ := H
  exact ⟨⟨d, hd, k1.trans_le h1⟩, ⟨d', hd', k2.trans_le h1⟩, h2⟩

/-- Joined in `V`. -/
def Con (V : Set ℂ) (x y : ℂ) : Prop := ∃ T ⊆ V, IsPreconnected T ∧ x ∈ T ∧ y ∈ T

theorem Con.symm {V : Set ℂ} {x y : ℂ} (h : Con V x y) : Con V y x := by
  obtain ⟨T, h1, h2, h3, h4⟩ := h; exact ⟨T, h1, h2, h4, h3⟩
theorem Con.trans {V : Set ℂ} {x y z : ℂ} (h : Con V x y) (h' : Con V y z) : Con V x z := by
  obtain ⟨T, h1, h2, h3, h4⟩ := h
  obtain ⟨T', h1', h2', h3', h4'⟩ := h'
  exact ⟨T ∪ T', union_subset h1 h1', h2.union y h4 h3' h2', .inl h3, .inr h4'⟩

/-- What is avoided: only points outside of the window and pieces of other times. -/
structure Avoid (X : S48.StepData) (t₁ t₂ : ℝ≥0) (lo hi : Side → ℝ) (Z : Set ℂ) : Prop where
  good : ∀ a r, r ∈ Icc 0 (en X.branch a) → Good X.branch lo hi a r → S09.branchPoint X.branch a r ∉ Z
  tip : ∀ t a p, t₁ < t → t < t₂ → Tip X.branch t a p → (∀ a, All X.branch lo hi a t) → S09.branchPoint X.branch a p ∉ Z
  ball : ∀ j c, X.piece j = some c → t₁ < c.time → c.time < t₂ → Disjoint (X.map j '' Metric.ball 0 1) Z

variable (W : Window β t₁ t₂ lo hi) (hb : LabelInput β)

theorem B_eq (hb : LabelInput β) {a : Side} {p q h : ℝ} (hp : p ∈ Icc 0 (en β a)) (hq : q ∈ Icc 0 (en β a)) (h0 : 0 ≤ h)
    (H : ∀ s ∈ Icc (min p q) (max p q), h ≤ ht β a s) : S09.B β a p h = S09.B β a q h := by
  rcases le_total p q with h1 | h1
  · rw [min_eq_left h1, max_eq_right h1] at H; exact P187.transmit hb a hp.1 h1 hq.2 h0 H
  · rw [min_eq_right h1, max_eq_left h1] at H; exact (P187.transmit hb a hq.1 h1 hp.2 h0 H).symm

include W hb

/-- A label below an enclosed position is a good position. -/
theorem Low.good {a : Side} {p h : ℝ} (H : Low β lo hi a p h) : 0 ≤ h ∧ p ∈ Icc 0 (en β a) ∧
    ∃ r ∈ Icc 0 p, S09.B β a p h = branchPoint β a r ∧ ht β a r = h ∧ (∀ s ∈ Icc r p, h ≤ ht β a s) ∧ Good β lo hi a r := by
  obtain ⟨⟨d, hd, h1⟩, ⟨d', hd', h2⟩, h3⟩ := H
  obtain ⟨b1, b2, b3⟩ := W.bounds hb a
  have hd0 : 0 ≤ ht β a d := ht_nonneg hb a (by linarith [hd.1])
  have h0 : 0 ≤ h := by linarith
  have hp : p ∈ Icc 0 (en β a) := ⟨by linarith [hd.1, hd.2], by linarith [hd'.1, hd'.2]⟩
  obtain ⟨r, hr⟩ := P183.choices_nonempty hb a hp.1 hp.2 h0 h3.le
  have e := P183.point_eq_B hb a hr
  obtain ⟨r0, r1, -, r2, r3⟩ := hr
  have hdr : d < r := by
    by_contra hc
    have := r3 d ⟨not_lt.1 hc, hd.2⟩
    unfold ht at h1; linarith
  refine ⟨h0, hp, r, ⟨r0, r1⟩, e.symm, r2, r3, ⟨⟨d, ⟨hd.1, hdr.le⟩, by unfold ht at *; rw [r2]; exact h1⟩, d', ⟨r1.trans hd'.1, hd'.2⟩, by unfold ht at *; rw [r2]; exact h2⟩, ?_⟩
  intro t ht'
  obtain ⟨s, hs, s1, s2⟩ := P184.exists_first_hit (f := ht β a) (u := p) (w := d') (h := h) hd'.1
    ((ht_cont hb a).mono (Icc_subset_Icc hp.1 (by linarith [hd'.2]))) h3.le h2.le
  have hrm : r ∈ Icc 0 (en β a) := ⟨r0, r1.trans hp.2⟩
  have hsm : s ∈ Icc 0 (en β a) := ⟨by linarith [hs.1, hp.1], by linarith [hs.2, hd'.2]⟩
  refine ⟨s, ⟨hrm, hsm, r2.trans s1.symm, fun q hq => ?_⟩, fun hs' => ?_⟩
  · rw [min_eq_left (r1.trans hs.1), max_eq_right (r1.trans hs.1)] at hq
    unfold ht at *
    rw [r2]
    rcases le_total q p with h4 | h4
    exacts [r3 q ⟨hq.1, h4⟩, s2 q ⟨h4, hq.2⟩]
  · have hrp : r < p := lt_of_le_of_ne r1 (by rintro rfl; unfold ht at *; linarith)
    have hps : p < s := lt_of_le_of_ne hs.1 (by rintro rfl; unfold ht at *; linarith)
    have hba := P183.before_le_after (branchPath β) a t
    have e1 : r = bef β a t ∧ s = aft β a t := by
      rcases ht'.2 with g | g <;> rcases hs'.2 with g' | g' <;> constructor <;> linarith
    obtain ⟨e1, e2⟩ := e1
    have hB : bef β a t < aft β a t := by linarith
    have c0 := P228.height_param hb.1 (a := a) ht'.1 (r := 0) ⟨le_rfl, zero_le_one⟩
    have c1 := P228.height_param hb.1 (a := a) ht'.1 (r := 1) ⟨zero_le_one, le_rfl⟩
    have hx : (p - bef β a t) / (aft β a t - bef β a t) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    have c2 := P228.height_param hb.1 (a := a) ht'.1 hx
    have e3 : (1 - (p - bef β a t) / (aft β a t - bef β a t)) * bef β a t + (p - bef β a t) / (aft β a t - bef β a t) * aft β a t = p := by
      have : aft β a t - bef β a t ≠ 0 := by linarith
      field_simp; ring
    unfold bef aft at *
    rw [e3] at c2
    simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at c0 c1
    rw [← e1, r2] at c0
    rw [← e2] at c1
    unfold ht at *
    rw [s1] at c1
    rw [← c0, ← c1] at c2
    linarith [c2, h3]

theorem Window.time {a : Side} {r : ℝ} (h1 : lo a < r) (h2 : r < hi a) : ∃ t : ℝ≥0, t₁ < t ∧ t < t₂ ∧ (t : ℝ≥0∞) < (branchPath β).1 ∧
    bef β a t ≤ r ∧ r ≤ aft β a t := by
  obtain ⟨b1, b2, b3⟩ := W.bounds hb a
  obtain ⟨t, k1, k2, k3⟩ := P489.exists_time hb.1 (a := a) (u := r) (by linarith) (by unfold en at b3; linarith)
  have hbt : t₁ < t := by
    by_contra hc
    rcases lt_or_eq_of_le (not_lt.1 hc) with h | rfl
    · have := P183.after_lt_before (branchPath β) a h
      have := (W.lo a).1; linarith
    · have := (W.lo a).2; linarith
  refine ⟨t, hbt, ?_, k1, k2, k3⟩
  rcases W.hi with ⟨-, h⟩ | ⟨h, -⟩
  · by_contra hc
    rcases lt_or_eq_of_le (not_lt.1 hc) with h' | rfl
    · have := P183.after_lt_before (branchPath β) a h'
      have := (h a).2; linarith
    · have := (h a).1; linarith
  · exact_mod_cast k1.trans_le h

end CriticalFK.P2012
