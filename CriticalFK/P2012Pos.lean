import CriticalFK.P2012Ball
import CriticalFK.P183Finite

/-! P2012: positions on the completed contour. When are two positions the same point (`meet`, `polar`)? A window of times without jumps at its
ends (`Window`); a position which is enclosed by lower positions in the window (`Enc`) is no point of a position outside of the window (`Good.off`). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2012
open S07 S09

variable {β : CriticalBranch}

abbrev ht (β : CriticalBranch) (a : Side) (r : ℝ) : ℝ := contourHeight (branchPath β) a r
abbrev en (β : CriticalBranch) (a : Side) : ℝ := contourEnd (branchPath β) a
abbrev bef (β : CriticalBranch) (a : Side) (t : ℝ≥0) : ℝ := contourBefore (branchPath β) a t
abbrev aft (β : CriticalBranch) (a : Side) (t : ℝ≥0) : ℝ := contourAfter (branchPath β) a t

/-- Two positions of one side with the same height and nothing lower between them. -/
def Lk (β : CriticalBranch) (a : Side) (r s : ℝ) : Prop :=
  r ∈ Icc 0 (en β a) ∧ s ∈ Icc 0 (en β a) ∧ ht β a r = ht β a s ∧ ∀ q ∈ Icc (min r s) (max r s), ht β a r ≤ ht β a q

/-- One of the two positions of the tip at the time `t`. -/
def Tip (β : CriticalBranch) (t : ℝ≥0) (a : Side) (p : ℝ) : Prop :=
  (t : ℝ≥0∞) < (branchPath β).1 ∧ (p = bef β a t ∨ p = aft β a t)

theorem Lk.link {a : Side} {r s : ℝ} (h : Lk β a r s) :
    DirectLink (branchPath β) ⟨(a, r), h.1⟩ ⟨(a, s), h.2.1⟩ := ⟨rfl, h.2.2.1, h.2.2.2⟩

theorem Lk.of {a : Side} {r s : ℝ} {h1 : r ∈ Icc 0 (en β a)} {h2 : s ∈ Icc 0 (en β a)}
    (h : DirectLink (branchPath β) ⟨(a, r), h1⟩ ⟨(a, s), h2⟩) : Lk β a r s := ⟨h1, h2, h.2.1, h.2.2⟩

theorem Lk.symm {a : Side} {r s : ℝ} (h : Lk β a r s) : Lk β a s r := .of (P183.link_symm h.link)
theorem Lk.trans {a : Side} {r s q : ℝ} (h : Lk β a r s) (h' : Lk β a s q) : Lk β a r q := .of (P183.link_trans h.link h'.link)
theorem Lk.refl {a : Side} {r : ℝ} (h : r ∈ Icc 0 (en β a)) : Lk β a r r := .of (P183.link_refl ⟨(a, r), h⟩)

section
variable (hb : LabelInput β)
include hb

theorem ht_cont (a : Side) : ContinuousOn (ht β a) (Icc 0 (en β a)) := (hb.2.2.2 a).1
theorem ht_nonneg (a : Side) {r : ℝ} (h : 0 ≤ r) : 0 ≤ ht β a r := P183.height_nonneg hb.1 a h

theorem tip_mem {t : ℝ≥0} {a : Side} {p : ℝ} (h : Tip β t a p) : 1 ≤ p ∧ p < en β a := by
  rcases h.2 with rfl | rfl
  · exact P183.coordinate_mem hb a false h.1
  · exact P183.coordinate_mem hb a true h.1

theorem tip_pt {t : ℝ≥0} {a : Side} {p : ℝ} (h : Tip β t a p) : branchPoint β a p = β.exploration.geometry.trunk t := by
  rcases h.2 with rfl | rfl
  · rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with h0 | h0
    · subst h0
      have h1 := P183.point_state hb a true h.1 (by simp)
      simp only [stateCoordinate, ite_true] at h1
      rw [← h1]; congr 1
      exact (P183.no_duration_zero _ a).1.trans (P183.no_duration_zero _ a).2.symm
    · have h1 := P183.point_state hb a false h.1 fun _ => h0
      simpa only [stateCoordinate, Bool.false_eq_true, ite_false] using h1
  · have h1 := P183.point_state hb a true h.1 (by simp)
    simpa only [stateCoordinate, ite_true] using h1

theorem tip_pos {t : ℝ≥0} {a : Side} {p : ℝ} (h : Tip β t a p) : 0 < ht β a p := by
  have h1 := tip_mem hb h
  exact P183.tip_height_pos hb.1 (fun a => (hb.2.2.2 a).1) (t := t) (u := ⟨(a, p), ⟨by linarith, h1.2.le⟩⟩) h

theorem Lk.pt {a : Side} {r s : ℝ} (h : Lk β a r s) : branchPoint β a r = branchPoint β a s := by
  rw [P489.point_occ h.1, P489.point_occ h.2.1]
  exact (hb.2.1 _ _).2 (.rel _ _ (.inl h.link))

variable (hP : Polarity (branchPath β))
include hP

/-- **When two positions are the same point.** -/
theorem meet {a a' : Side} {r s : ℝ} (hr : r ∈ Icc 0 (en β a)) (hs : s ∈ Icc 0 (en β a'))
    (h : branchPoint β a r = branchPoint β a' s) :
    (a = a' ∧ Lk β a r s) ∨ (ht β a r = 0 ∧ ht β a' s = 0) ∨
      ∃ t p q, Tip β t a p ∧ Tip β t a' q ∧ Lk β a p r ∧ Lk β a' q s := by
  rw [P489.point_occ hr, P489.point_occ hs] at h
  rcases (P183.contact_invariant hb.1 (fun a => (hb.2.2.2 a).1) hP.1 ((hb.2.1 _ _).1 h)).2.2 with h1 | h1 | ⟨t, ⟨p, h2, h3⟩, q, h4, h5⟩
  · obtain rfl : a = a' := h1.1
    exact .inl ⟨rfl, .of h1⟩
  · exact .inr (.inl h1)
  · obtain ⟨⟨a₁, p⟩, hp⟩ := p
    obtain ⟨⟨a₂, q⟩, hq⟩ := q
    obtain rfl : a₁ = a := h3.1
    obtain rfl : a₂ = a' := h5.1
    exact .inr (.inr ⟨t, p, q, h2, h4, .of h3, .of h5⟩)

/-- **At one time only one place of the contour is linked to something else.** -/
theorem polar {t : ℝ≥0} {a a' : Side} {p q r s : ℝ} (hp : Tip β t a p) (hq : Tip β t a' q) (h1 : Lk β a p r) (h2 : Lk β a' q s)
    (n1 : ¬ Tip β t a r) (n2 : ¬ Tip β t a' s) : a = a' ∧ Lk β a p q := by
  have key : ∀ {a : Side} {p r : ℝ}, Tip β t a p → (h : Lk β a p r) → ¬ IsTargetCopy (branchPath β) ⟨(a, r), h.2.1⟩ := by
    intro a p r hp h hT
    have h3 := P183.target_height hb.1 hT
    have h4 := tip_pos hb hp
    have h5 := h.2.2.1
    change contourHeight _ a r = 0 at h3
    unfold ht at h4 h5; linarith
  have inc : ∀ {a : Side} {p r : ℝ}, Tip β t a p → Lk β a p r → ¬ Tip β t a r → NontrivialIncident (branchPath β) a t :=
    fun {a p r} hp h hn => ⟨⟨(a, p), h.1⟩, ⟨(a, r), h.2.1⟩, rfl, hp, h.link, hn, key hp h⟩
  have i1 := inc hp h1 n1
  have i2 := inc hq h2 n2
  have e : a = a' := by
    cases a <;> cases a'
    · rfl
    · exact absurd ⟨i1, i2⟩ (hP.2.1 t)
    · exact absurd ⟨i2, i1⟩ (hP.2.1 t)
    · rfl
  subst e
  exact ⟨rfl, .of (hP.2.2 t _ _ _ _ hp hq h1.link h2.link n1 (key hp h1) n2 (key hq h2))⟩

end

/-- Times `t₁ < t₂` without jumps at `t₁` and `t₂`, and their positions. The second time may be the lifetime. -/
structure Window (β : CriticalBranch) (t₁ t₂ : ℝ≥0) (lo hi : Side → ℝ) : Prop where
  lt : t₁ < t₂
  live : (t₁ : ℝ≥0∞) < (branchPath β).1
  lo : ∀ a, lo a = bef β a t₁ ∧ lo a = aft β a t₁
  hi : ((t₂ : ℝ≥0∞) < (branchPath β).1 ∧ ∀ a, hi a = bef β a t₂ ∧ hi a = aft β a t₂) ∨ ((branchPath β).1 ≤ t₂ ∧ ∀ a, hi a = en β a)

/-- Enclosed by lower positions of the window. -/
def Enc (β : CriticalBranch) (lo hi : Side → ℝ) (a : Side) (r : ℝ) : Prop :=
  (∃ d ∈ Icc (lo a) r, ht β a d < ht β a r) ∧ ∃ d ∈ Icc r (hi a), ht β a d < ht β a r

/-- Not in the window. -/
def Out (β : CriticalBranch) (lo hi : Side → ℝ) (a : Side) (r : ℝ) : Prop := r ∈ Icc 0 (en β a) ∧ (r ≤ lo a ∨ hi a ≤ r)

def Good (β : CriticalBranch) (lo hi : Side → ℝ) (a : Side) (r : ℝ) : Prop :=
  Enc β lo hi a r ∧ ∀ t, Tip β t a r → ∃ s, Lk β a r s ∧ ¬ Tip β t a s

variable {t₁ t₂ : ℝ≥0} {lo hi : Side → ℝ} (W : Window β t₁ t₂ lo hi) (hb : LabelInput β)
include W hb

theorem Window.bounds (a : Side) : 1 ≤ lo a ∧ lo a < hi a ∧ hi a ≤ en β a := by
  have h1 := tip_mem hb (t := t₁) (a := a) (p := lo a) ⟨W.live, .inl (W.lo a).1⟩
  refine ⟨h1.1, ?_, ?_⟩
  · rcases W.hi with ⟨-, h⟩ | ⟨-, h⟩
    · rw [(W.lo a).2, (h a).1]; exact P183.after_lt_before _ a W.lt
    · rw [h a]; exact h1.2
  · rcases W.hi with ⟨h, h'⟩ | ⟨-, h⟩
    · exact (tip_mem hb (t := t₂) (a := a) (p := hi a) ⟨h, .inl (h' a).1⟩).2.le
    · exact (h a).le

theorem Window.tip {t : ℝ≥0} {a : Side} {p : ℝ} (h : Tip β t a p) : (lo a < p ∧ p < hi a) ↔ (t₁ < t ∧ t < t₂) := by
  have b0 := P183.before_le_after (branchPath β) a t
  have b1 : bef β a t ≤ p ∧ p ≤ aft β a t := by rcases h.2 with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra hc
      rcases lt_or_eq_of_le (not_lt.1 hc) with h3 | h3
      · have := P183.after_lt_before (branchPath β) a h3
        have := (W.lo a).1; linarith [b1.2]
      · subst h3; have := (W.lo a).2; linarith [b1.2]
    · by_contra hc
      rcases W.hi with ⟨-, h'⟩ | ⟨h', -⟩
      · rcases lt_or_eq_of_le (not_lt.1 hc) with h3 | h3
        · have := P183.after_lt_before (branchPath β) a h3
          have := (h' a).2; linarith [b1.1]
        · subst h3; have := (h' a).1; linarith [b1.1]
      · exact absurd (h.1.trans_le h') (not_lt.2 (by exact_mod_cast not_lt.1 hc))
  · rintro ⟨h1, h2⟩
    constructor
    · have := P183.after_lt_before (branchPath β) a h1
      have := (W.lo a).2; linarith [b1.1]
    · rcases W.hi with ⟨-, h'⟩ | ⟨-, h'⟩
      · have := P183.after_lt_before (branchPath β) a h2
        have := (h' a).1; linarith [b1.2]
      · rw [h' a]; exact (tip_mem hb h).2

omit W hb in
theorem Enc.link {a : Side} {r s : ℝ} (h : Enc β lo hi a r) (h' : Lk β a r s) : lo a < s ∧ s < hi a := by
  obtain ⟨⟨d, hd, h1⟩, d', hd', h2⟩ := h
  constructor
  · by_contra hc
    have := h'.2.2.2 d ⟨min_le_of_right_le (by linarith [hd.1]), le_max_of_le_left hd.2⟩
    linarith
  · by_contra hc
    have := h'.2.2.2 d' ⟨min_le_of_left_le hd'.1, le_max_of_le_right (by linarith [hd'.2])⟩
    linarith

/-- A position in the window which is not enclosed is linked to a position outside. -/
theorem Window.linked {a : Side} {p : ℝ} (h1 : lo a < p) (h2 : p < hi a) (h : ¬ Enc β lo hi a p) :
    ∃ s, Out β lo hi a s ∧ Lk β a p s := by
  obtain ⟨b1, b2, b3⟩ := W.bounds hb a
  have hp : 0 ≤ ht β a p := ht_nonneg hb a (by linarith)
  have hm : p ∈ Icc 0 (en β a) := ⟨by linarith, by linarith⟩
  unfold Enc at h
  rw [not_and_or] at h
  push Not at h
  rcases h with h | h
  · obtain ⟨s, hs, e, k⟩ := P183.exists_last_hit (f := ht β a) (w := 0) (v := lo a) (h := ht β a p) (by linarith)
      ((ht_cont hb a).mono (Icc_subset_Icc le_rfl (by linarith))) ((P183.height_zero _ a).trans_le hp) (h _ ⟨le_rfl, h1.le⟩)
    refine ⟨s, ⟨⟨hs.1, by linarith [hs.2]⟩, .inl hs.2⟩, hm, ⟨hs.1, by linarith [hs.2]⟩, e.symm, fun q hq => ?_⟩
    rw [min_eq_right (by linarith [hs.2]), max_eq_left (by linarith [hs.2])] at hq
    rcases le_total q (lo a) with h3 | h3
    · exact k q ⟨hq.1, h3⟩
    · exact h q ⟨h3, hq.2⟩
  · obtain ⟨s, hs, e, k⟩ := P184.exists_first_hit (f := ht β a) b3
      ((ht_cont hb a).mono (Icc_subset_Icc (by linarith) le_rfl)) (h _ ⟨h2.le, le_rfl⟩) ((P183.height_end hb.1 a).trans_le hp)
    refine ⟨s, ⟨⟨by linarith [hs.1], hs.2⟩, .inr hs.1⟩, hm, ⟨by linarith [hs.1], hs.2⟩, e.symm, fun q hq => ?_⟩
    rw [min_eq_left (by linarith [hs.1]), max_eq_right (by linarith [hs.1])] at hq
    rcases le_total q (hi a) with h3 | h3
    · exact h q ⟨hq.1, h3⟩
    · exact k q ⟨h3, hq.2⟩

theorem Window.out_tip {t : ℝ≥0} {a : Side} {s : ℝ} (h : Out β lo hi a s) (h1 : t₁ < t) (h2 : t < t₂) : ¬ Tip β t a s := fun h' => by
  have := (W.tip hb h').2 ⟨h1, h2⟩
  rcases h.2 with h3 | h3 <;> linarith

variable (hP : Polarity (branchPath β))
include hP

/-- **A good position is no point of a position outside.** -/
theorem Good.off {a a' : Side} {r s : ℝ} (hr : r ∈ Icc 0 (en β a)) (h : Good β lo hi a r) (hs : Out β lo hi a' s) :
    branchPoint β a r ≠ branchPoint β a' s := by
  intro he
  have lk : a = a' → Lk β a r s → False := by
    rintro rfl h1
    have := h.1.link h1
    rcases hs.2 with h3 | h3 <;> linarith
  rcases meet hb hP hr hs.1 he with ⟨e, h1⟩ | ⟨h1, -⟩ | ⟨t, p, q, hp, hq, h1, h2⟩
  · exact lk e h1
  · obtain ⟨⟨d, hd, h3⟩, -⟩ := h.1
    have := ht_nonneg hb a (r := d) (by linarith [(W.bounds hb a).1, hd.1])
    linarith
  · have ht := (W.tip hb hp).1 (h.1.link h1.symm)
    have n2 := W.out_tip hb hs ht.1 ht.2
    obtain ⟨s', h3, n1⟩ : ∃ s', Lk β a p s' ∧ ¬ Tip β t a s' := by
      by_cases hc : Tip β t a r
      · obtain ⟨s', h3, h4⟩ := h.2 t hc
        exact ⟨s', h1.trans h3, h4⟩
      · exact ⟨r, h1, hc⟩
    obtain ⟨rfl, h4⟩ := polar hb hP hp hq h3 h2 n1 n2
    exact lk rfl (h1.symm.trans (h4.trans h2))

/-- All positions of the tip on one side are enclosed. -/
def All (β : CriticalBranch) (lo hi : Side → ℝ) (a : Side) (t : ℝ≥0) : Prop := Enc β lo hi a (bef β a t) ∧ Enc β lo hi a (aft β a t)

omit W hb hP in
theorem All.enc {a : Side} {t : ℝ≥0} (h : All β lo hi a t) {p : ℝ} (hp : Tip β t a p) : Enc β lo hi a p := by
  rcases hp.2 with rfl | rfl
  exacts [h.1, h.2]

/-- Two different places of the tip are not both open to the outside. -/
theorem Window.one {t : ℝ≥0} (h1 : t₁ < t) (h2 : t < t₂) {a a' : Side} {p q : ℝ} (hp : Tip β t a p) (hq : Tip β t a' q)
    (n1 : ¬ Enc β lo hi a p) (n2 : ¬ Enc β lo hi a' q) : a = a' ∧ Lk β a p q := by
  obtain ⟨r, hr, h3⟩ := W.linked hb ((W.tip hb hp).2 ⟨h1, h2⟩).1 ((W.tip hb hp).2 ⟨h1, h2⟩).2 n1
  obtain ⟨s, hs, h4⟩ := W.linked hb ((W.tip hb hq).2 ⟨h1, h2⟩).1 ((W.tip hb hq).2 ⟨h1, h2⟩).2 n2
  exact polar hb hP hp hq h3 h4 (W.out_tip hb hr h1 h2) (W.out_tip hb hs h1 h2)

/-- **At every time in the window one side is enclosed.** -/
theorem Window.side {t : ℝ≥0} (h1 : t₁ < t) (h2 : t < t₂) (hl : (t : ℝ≥0∞) < (branchPath β).1) : ∃ a, All β lo hi a t := by
  by_contra hc
  push Not at hc
  have key : ∀ a, ∃ p, Tip β t a p ∧ ¬ Enc β lo hi a p := fun a => by
    have := hc a
    unfold All at this
    rw [not_and_or] at this
    rcases this with h | h
    exacts [⟨_, ⟨hl, .inl rfl⟩, h⟩, ⟨_, ⟨hl, .inr rfl⟩, h⟩]
  obtain ⟨p, hp, n1⟩ := key .left
  obtain ⟨q, hq, n2⟩ := key .right
  exact absurd (W.one hb hP h1 h2 hp hq n1 n2).1 (by simp)

/-- The tip is no point outside, if both sides are enclosed. -/
theorem Window.tip_off {t : ℝ≥0} (h1 : t₁ < t) (h2 : t < t₂) {a : Side} {p : ℝ} (hp : Tip β t a p)
    (hA : ∀ a, All β lo hi a t) {a' : Side} {s : ℝ} (hs : Out β lo hi a' s) : branchPoint β a p ≠ branchPoint β a' s := by
  intro he
  have hm := tip_mem hb hp
  have n := W.out_tip hb hs h1 h2
  have off : ∀ q, Tip β t a' q → ¬ Lk β a' q s := fun q hq h3 => by
    have := ((hA a').enc hq).link h3
    rcases hs.2 with h4 | h4 <;> linarith
  rcases meet hb hP ⟨by linarith, hm.2.le⟩ hs.1 he with ⟨rfl, h3⟩ | ⟨h3, -⟩ | ⟨t', p', q, hp', hq, h3, h4⟩
  · exact off p hp h3
  · exact absurd h3 (tip_pos hb hp).ne'
  · have e : t' = t := hP.1 a t' t ⟨⟨(a, p'), h3.1⟩, ⟨(a, p), h3.2.1⟩, rfl, rfl, hp', hp, h3.link⟩
    subst e
    exact off q hq h4

end CriticalFK.P2012
