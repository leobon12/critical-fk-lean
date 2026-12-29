import CriticalFK.P2012Pos

/-! P2012: near and far positions have no common point (`Field.clear`). The regular record gives on every half of every side a deep place between
the near window and the outside, except for one protected half; there the way to the outside leads through a gate, the aperture of the disk in use
(or the old boundary), which the heights cross once. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2012
open S07 S09

/-- Heights of a regular record in the limit. `z`: heights at the base; `k = v`, `Δ = D` in the unit of the disk; `[s₁,s₂]` the near times;
`P` the protected half (`false`: the past) with the gate from the deep end `g₀` to the high end `g₁`. -/
structure Field (β : CriticalBranch) (t₁ t₂ s₁ s₂ : ℝ≥0) (lo hi n₁ n₂ z : Side → ℝ) (k Δ : ℝ) (P : Option (Side × Bool)) (g₀ g₁ : ℝ) : Prop where
  lab : LabelInput β
  pol : Polarity (branchPath β)
  win : Window β t₁ t₂ lo hi
  k_pos : 0 < k
  room : 20 * k < Δ
  live : (s₂ : ℝ≥0∞) < (branchPath β).1
  le : s₁ ≤ s₂
  first : ∀ a, n₁ a = bef β a s₁ ∧ n₁ a = aft β a s₁
  last : ∀ a, n₂ a = bef β a s₂ ∧ n₂ a = aft β a s₂
  lo_lt : ∀ a, lo a < n₁ a
  lt_hi : ∀ a, n₂ a < hi a
  osc : ∀ a, ∀ r ∈ Icc (n₁ a) (n₂ a), |ht β a r - z a| ≤ k
  left : ∀ a, P ≠ some (a, false) → ∃ d ∈ Icc (lo a) (n₁ a), ht β a d ≤ z a - 10 * Δ
  right : ∀ a, P ≠ some (a, true) → ∃ d ∈ Icc (n₂ a) (hi a), ht β a d ≤ z a - 10 * Δ
  gate_left : ∀ a, P = some (a, false) → 0 ≤ g₀ ∧ g₀ < g₁ ∧ g₁ ≤ lo a ∧ ht β a g₀ ≤ z a - 10 * Δ ∧ (∀ r ∈ Icc g₁ (lo a), z a + 10 * Δ ≤ ht β a r) ∧
    ∀ t p, Tip β t a p → ¬ (g₀ < p ∧ p < g₁)
  gate_right : ∀ a, P = some (a, true) → g₀ ≤ en β a ∧ g₁ < g₀ ∧ hi a ≤ g₁ ∧ ht β a g₀ ≤ z a - 10 * Δ ∧ (∀ r ∈ Icc (hi a) g₁, z a + 10 * Δ ≤ ht β a r) ∧
    ∀ t p, Tip β t a p → ¬ (g₁ < p ∧ p < g₀)

/-- A place of the gate on the side `a`. -/
def Gate (P : Option (Side × Bool)) (g₀ g₁ : ℝ) (a : Side) (r : ℝ) : Prop := (∃ b, P = some (a, b)) ∧ r ∈ uIcc g₀ g₁

/-- The far positions: outside of the window, but not in the gate at a height within `m` of the label. -/
def Far (β : CriticalBranch) (lo hi z : Side → ℝ) (P : Option (Side × Bool)) (g₀ g₁ m : ℝ) (a : Side) (r : ℝ) : Prop :=
  Out β lo hi a r ∧ (Gate P g₀ g₁ a r → m ≤ |ht β a r - z a|)

/-- Seen from the near window at a height within `4 k` of the base. -/
def Vis (β : CriticalBranch) (n₁ n₂ z : Side → ℝ) (k : ℝ) (a : Side) (r : ℝ) : Prop :=
  r ∈ Icc 0 (en β a) ∧ |ht β a r - z a| ≤ 4 * k ∧ ∃ q ∈ Icc (n₁ a) (n₂ a), ∀ x ∈ Icc (min r q) (max r q), ht β a r ≤ ht β a x

/-- The arc of the gate within `l` of the label. -/
def Arc (β : CriticalBranch) (z : Side → ℝ) (P : Option (Side × Bool)) (g₀ g₁ l : ℝ) (a : Side) (r : ℝ) : Prop :=
  r ∈ Icc 0 (en β a) ∧ Gate P g₀ g₁ a r ∧ |ht β a r - z a| ≤ l

variable {β : CriticalBranch} {t₁ t₂ s₁ s₂ : ℝ≥0} {lo hi n₁ n₂ z : Side → ℝ} {k Δ : ℝ} {P : Option (Side × Bool)} {g₀ g₁ : ℝ}

theorem Vis.link {a : Side} {r s : ℝ} (h : Vis β n₁ n₂ z k a r) (h' : Lk β a r s) : Vis β n₁ n₂ z k a s := by
  obtain ⟨h1, h2, q, hq, h3⟩ := h
  refine ⟨h'.2.1, h'.2.2.1 ▸ h2, q, hq, fun x hx => ?_⟩
  rw [← h'.2.2.1]
  rcases le_total x r with g | g
  · rcases min_le_iff.1 hx.1 with g' | g'
    · exact h'.2.2.2 x ⟨min_le_of_right_le g', le_max_of_le_left g⟩
    · exact h3 x ⟨min_le_of_right_le g', le_max_of_le_left g⟩
  · rcases le_max_iff.1 hx.2 with g' | g'
    · exact h'.2.2.2 x ⟨min_le_of_left_le g, le_max_of_le_right g'⟩
    · exact h3 x ⟨min_le_of_left_le g, le_max_of_le_right g'⟩

variable (F : Field β t₁ t₂ s₁ s₂ lo hi n₁ n₂ z k Δ P g₀ g₁)
include F

theorem Field.n_le (a : Side) : n₁ a ≤ n₂ a := by
  rw [(F.first a).2, (F.last a).2]
  rcases lt_or_eq_of_le F.le with h | h
  · exact (P183.after_lt_before _ a h).le.trans (P183.before_le_after _ a _)
  · rw [h]

theorem Field.high (a : Side) : 10 * Δ ≤ z a := by
  have hb := F.lab
  have h1 := F.win.bounds hb a
  have h2 := F.lo_lt a
  have h3 := F.n_le a
  by_cases h : P = some (a, false)
  · obtain ⟨d, hd, h4⟩ := F.right a (by rw [h]; simp)
    have := ht_nonneg hb a (r := d) (by linarith [hd.1]); linarith
  · obtain ⟨d, hd, h4⟩ := F.left a h
    have := ht_nonneg hb a (r := d) (by linarith [hd.1]); linarith

/-- A position in the gate which is the tip is one of its ends; so it is not near the label. -/
theorem Field.no_tip {a : Side} {t : ℝ≥0} {p l : ℝ} (hp : Tip β t a p) (hg : Gate P g₀ g₁ a p) (hl : |ht β a p - z a| ≤ l) (hl' : l < 10 * Δ) : False := by
  obtain ⟨⟨b, hb⟩, hr⟩ := hg
  have hl := abs_le.1 hl
  cases b
  · obtain ⟨-, k2, k3, k4, k5, k6⟩ := F.gate_left a hb
    rw [uIcc_of_le k2.le] at hr
    rcases eq_or_lt_of_le hr.1 with rfl | h1
    · linarith
    rcases eq_or_lt_of_le hr.2 with rfl | h2
    · linarith [k5 p ⟨le_rfl, k3⟩]
    · exact k6 t p hp ⟨h1, h2⟩
  · obtain ⟨-, k2, k3, k4, k5, k6⟩ := F.gate_right a hb
    rw [uIcc_of_ge k2.le] at hr
    rcases eq_or_lt_of_le hr.2 with rfl | h1
    · linarith
    rcases eq_or_lt_of_le hr.1 with rfl | h2
    · linarith [k5 _ ⟨k3, le_rfl⟩]
    · exact k6 t p hp ⟨h2, h1⟩

/-- What is seen from the near window lies in the window or in the gate. -/
theorem Field.vis_out {a : Side} {r : ℝ} (h : Vis β n₁ n₂ z k a r) (ho : Out β lo hi a r) : Gate P g₀ g₁ a r := by
  obtain ⟨h1, h2, q, hq, h3⟩ := h
  have h2 := abs_le.1 h2
  have r1 := F.k_pos
  have r2 := F.room
  have l1 := F.lo_lt a
  have l2 := F.lt_hi a
  have l3 := F.n_le a
  rcases ho.2 with g | g
  · rw [min_eq_left (by linarith [hq.1]), max_eq_right (by linarith [hq.1])] at h3
    by_cases hP : P = some (a, false)
    · obtain ⟨-, k2, k3, k4, k5, -⟩ := F.gate_left a hP
      refine ⟨⟨_, hP⟩, ?_⟩
      rw [uIcc_of_le k2.le]
      constructor
      · by_contra hc
        linarith [h3 g₀ ⟨(not_le.1 hc).le, by linarith [hq.1]⟩]
      · by_contra hc
        linarith [k5 r ⟨(not_le.1 hc).le, g⟩]
    · obtain ⟨d, hd, h4⟩ := F.left a hP
      linarith [h3 d ⟨g.trans hd.1, hd.2.trans hq.1⟩]
  · rw [min_eq_right (by linarith [hq.2]), max_eq_left (by linarith [hq.2])] at h3
    by_cases hP : P = some (a, true)
    · obtain ⟨-, k2, k3, k4, k5, -⟩ := F.gate_right a hP
      refine ⟨⟨_, hP⟩, ?_⟩
      rw [uIcc_of_ge k2.le]
      constructor
      · by_contra hc
        linarith [k5 r ⟨g, (not_le.1 hc).le⟩]
      · by_contra hc
        linarith [h3 g₀ ⟨by linarith [hq.2], (not_le.1 hc).le⟩]
    · obtain ⟨d, hd, h4⟩ := F.right a hP
      linarith [h3 d ⟨hq.2.trans hd.1, hd.2.trans g⟩]

/-- What is linked to the arc of the gate lies in the window or in the gate. -/
theorem Field.arc_out {a : Side} {r s l : ℝ} (h : Arc β z P g₀ g₁ l a r) (hl : l < 10 * Δ) (h' : Lk β a r s) (ho : Out β lo hi a s) :
    Gate P g₀ g₁ a s := by
  obtain ⟨h1, ⟨⟨b, hP⟩, hr⟩, h2⟩ := h
  have h2 := abs_le.1 h2
  have e := h'.2.2.1
  have hk := h'.2.2.2
  have l1 := F.lo_lt a
  have l2 := F.lt_hi a
  have l3 := F.n_le a
  refine ⟨⟨b, hP⟩, ?_⟩
  cases b
  · obtain ⟨-, k2, k3, k4, k5, -⟩ := F.gate_left a hP
    rw [uIcc_of_le k2.le] at hr ⊢
    rcases ho.2 with g | g
    · constructor
      · by_contra hc
        linarith [hk g₀ ⟨min_le_of_right_le (not_le.1 hc).le, le_max_of_le_left hr.1⟩]
      · by_contra hc
        linarith [k5 s ⟨(not_le.1 hc).le, g⟩]
    · obtain ⟨d, hd, h4⟩ := F.right a (by rw [hP]; simp)
      linarith [hk d ⟨min_le_of_left_le (by linarith [hr.2, hd.1]), le_max_of_le_right (hd.2.trans g)⟩]
  · obtain ⟨-, k2, k3, k4, k5, -⟩ := F.gate_right a hP
    rw [uIcc_of_ge k2.le] at hr ⊢
    rcases ho.2 with g | g
    · obtain ⟨d, hd, h4⟩ := F.left a (by rw [hP]; simp)
      linarith [hk d ⟨min_le_of_right_le (g.trans hd.1), le_max_of_le_left (by linarith [hr.1, hd.2])⟩]
    · constructor
      · by_contra hc
        linarith [k5 s ⟨g, (not_le.1 hc).le⟩]
      · by_contra hc
        linarith [hk g₀ ⟨min_le_of_left_le hr.2, le_max_of_le_right (not_le.1 hc).le⟩]

/-- The near times are the times of the near positions. -/
theorem Field.near_iff {a : Side} {t : ℝ≥0} {p : ℝ} (hp : Tip β t a p) : p ∈ Icc (n₁ a) (n₂ a) ↔ s₁ ≤ t ∧ t ≤ s₂ := by
  have b0 := P183.before_le_after (branchPath β) a t
  have b1 : bef β a t ≤ p ∧ p ≤ aft β a t := by rcases hp.2 with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
  have f1 := F.first a
  have f2 := F.last a
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> by_contra hc
    · linarith [P183.after_lt_before (branchPath β) a (not_le.1 hc), f1.1, b1.2]
    · linarith [P183.after_lt_before (branchPath β) a (not_le.1 hc), f2.2, b1.1]
  · rintro ⟨h1, h2⟩
    constructor
    · rcases lt_or_eq_of_le h1 with h | rfl
      · linarith [P183.after_lt_before (branchPath β) a h, f1.2, b1.1]
      · linarith [f1.1, b1.1]
    · rcases lt_or_eq_of_le h2 with h | rfl
      · linarith [P183.after_lt_before (branchPath β) a h, f2.1, b1.2]
      · linarith [f2.2, b1.2]

/-- A near position of the tip, or a place in the window seen from the near positions: then the tip is linked to something else. -/
theorem Field.vis_tip {a : Side} {t : ℝ≥0} {p : ℝ} (hp : Tip β t a p) (h : Vis β n₁ n₂ z k a p) :
    p ∈ Icc (n₁ a) (n₂ a) ∨ ∃ s, Lk β a p s ∧ ¬ Tip β t a s := by
  have hb := F.lab
  obtain ⟨h1, h2, q, hq, h3⟩ := h
  have w := F.win.bounds hb a
  have l1 := F.lo_lt a
  have l2 := F.lt_hi a
  have l3 := F.n_le a
  have b0 := P183.before_le_after (branchPath β) a t
  have f1 := F.first a
  have f2 := F.last a
  have h0 := ht_nonneg hb a h1.1
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨c1, c2⟩ := hcon
  push Not at c2
  rcases lt_or_ge p (n₁ a) with g | g
  · rw [min_eq_left (by linarith [hq.1]), max_eq_right (by linarith [hq.1])] at h3
    obtain ⟨s, hs, e, e'⟩ := P184.exists_first_hit (f := ht β a) (u := n₁ a) (w := en β a) (h := ht β a p) (by linarith)
      ((ht_cont hb a).mono (Icc_subset_Icc (by linarith) le_rfl)) (h3 _ ⟨g.le, hq.1⟩) ((P183.height_end hb.1 a).trans_le h0)
    have ht' := c2 s ⟨h1, ⟨by linarith [hs.1], hs.2⟩, e.symm, fun x hx => by
      rw [min_eq_left (by linarith [hs.1]), max_eq_right (by linarith [hs.1])] at hx
      rcases le_total x (n₁ a) with g' | g'
      exacts [h3 x ⟨hx.1, g'.trans hq.1⟩, e' x ⟨g', hx.2⟩]⟩
    have e1 : p = bef β a t ∧ s = aft β a t := by
      rcases hp.2 with g1 | g1 <;> rcases ht'.2 with g2 | g2 <;> constructor <;> linarith [hs.1]
    have : t = s₁ := by
      rcases lt_trichotomy t s₁ with g' | g' | g'
      · linarith [P183.after_lt_before (branchPath β) a g', f1.1, hs.1]
      · exact g'
      · linarith [P183.after_lt_before (branchPath β) a g', f1.2, hs.1]
    subst this; linarith [f1.1]
  · have g : n₂ a < p := by
      by_contra hc; exact c1 ⟨g, not_lt.1 hc⟩
    rw [min_eq_right (by linarith [hq.2]), max_eq_left (by linarith [hq.2])] at h3
    obtain ⟨s, hs, e, e'⟩ := P183.exists_last_hit (f := ht β a) (w := 0) (v := n₂ a) (h := ht β a p) (by linarith)
      ((ht_cont hb a).mono (Icc_subset_Icc le_rfl (by linarith))) ((P183.height_zero _ a).trans_le h0) (h3 _ ⟨hq.2, g.le⟩)
    have ht' := c2 s ⟨h1, ⟨hs.1, by linarith [hs.2]⟩, e.symm, fun x hx => by
      rw [min_eq_right (by linarith [hs.2]), max_eq_left (by linarith [hs.2])] at hx
      rcases le_total x (n₂ a) with g' | g'
      exacts [e' x ⟨hx.1, g'⟩, h3 x ⟨hq.2.trans g', hx.2⟩]⟩
    have e1 : s = bef β a t ∧ p = aft β a t := by
      rcases hp.2 with g1 | g1 <;> rcases ht'.2 with g2 | g2 <;> constructor <;> linarith [hs.2]
    have : t = s₂ := by
      rcases lt_trichotomy t s₂ with g' | g' | g'
      · linarith [P183.after_lt_before (branchPath β) a g', f2.1, hs.2]
      · exact g'
      · linarith [P183.after_lt_before (branchPath β) a g', f2.2, hs.2]
    subst this; linarith [f2.2]

theorem Field.near_vis {a : Side} {r : ℝ} (h : r ∈ Icc (n₁ a) (n₂ a)) : Vis β n₁ n₂ z k a r := by
  have w := F.win.bounds F.lab a
  have l1 := F.lo_lt a
  have l2 := F.lt_hi a
  refine ⟨⟨by linarith [h.1], by linarith [h.2]⟩, (F.osc a r h).trans (by linarith [F.k_pos]), r, h, fun x hx => ?_⟩
  rw [min_self, max_self] at hx
  rw [le_antisymm hx.2 hx.1]

/-- **Near and far positions have no common point.** -/
theorem Field.clear {a a' : Side} {r s l m : ℝ} (hr : Vis β n₁ n₂ z k a r ∨ Arc β z P g₀ g₁ l a r) (hs : Far β lo hi z P g₀ g₁ m a' s)
    (hl : l < 10 * Δ) (hlm : l < m) (hkm : 4 * k < m) : branchPoint β a r ≠ branchPoint β a' s := by
  intro he
  have hb := F.lab
  have hP := F.pol
  have r1 := F.k_pos
  have r2 := F.room
  have vis : ∀ {a r}, Vis β n₁ n₂ z k a r → ∀ {s}, Far β lo hi z P g₀ g₁ m a s → Lk β a r s → False := fun {a r} h1 {s} h2 h3 => by
    have h4 := h1.link h3
    have := h2.2 (F.vis_out h4 h2.1)
    linarith [h4.2.1]
  have arc : ∀ {a r}, Arc β z P g₀ g₁ l a r → ∀ {s}, Far β lo hi z P g₀ g₁ m a s → Lk β a r s → False := fun {a r} h1 {s} h2 h3 => by
    have := h2.2 (F.arc_out h1 hl h3 h2.1)
    rw [← h3.2.2.1] at this
    linarith [h1.2.2]
  have hrm : r ∈ Icc 0 (en β a) := hr.elim (·.1) (·.1)
  have hpos : ht β a r ≠ 0 := by
    have := F.high a
    rcases hr with h | h
    · have := abs_le.1 h.2.1; intro h0; linarith
    · have := abs_le.1 h.2.2; intro h0; linarith
  rcases meet hb hP hrm hs.1.1 he with ⟨rfl, h1⟩ | ⟨h1, -⟩ | ⟨t, p, q, hp, hq, h1, h2⟩
  · exact hr.elim (fun h => vis h hs h1) fun h => arc h hs h1
  · exact hpos h1
  · have hpm := h1.1
    rcases hr with h | h
    · have hpv := h.link h1.symm
      have hin : lo a < p ∧ p < hi a := by
        by_contra hc
        rw [not_and_or, not_lt, not_lt] at hc
        exact F.no_tip hp (F.vis_out hpv ⟨hpm, hc⟩) hpv.2.1 (by linarith)
      have ht' := (F.win.tip hb hp).1 hin
      rcases F.vis_tip hp hpv with h3 | ⟨s', h3, h4⟩
      · have hqn := (F.near_iff hq).2 ((F.near_iff hp).1 h3)
        exact vis (F.near_vis hqn) hs h2
      · obtain ⟨rfl, h5⟩ := polar hb hP hp hq h3 h2 h4 (F.win.out_tip hb hs.1 ht'.1 ht'.2)
        exact vis hpv hs (h5.trans h2)
    · have hin : lo a < p ∧ p < hi a := by
        by_contra hc
        rw [not_and_or, not_lt, not_lt] at hc
        exact F.no_tip hp (F.arc_out h hl h1.symm ⟨hpm, hc⟩) (h1.2.2.1 ▸ h.2.2) hl
      have ht' := (F.win.tip hb hp).1 hin
      have ho : Out β lo hi a r := by
        obtain ⟨-, ⟨⟨b, hP'⟩, hg⟩, -⟩ := h
        refine ⟨hrm, ?_⟩
        cases b
        · obtain ⟨-, k2, k3, -⟩ := F.gate_left a hP'
          rw [uIcc_of_le k2.le] at hg; exact .inl (hg.2.trans k3)
        · obtain ⟨-, k2, k3, -⟩ := F.gate_right a hP'
          rw [uIcc_of_ge k2.le] at hg; exact .inr (k3.trans hg.1)
      obtain ⟨rfl, h5⟩ := polar hb hP hp hq h1 h2 (F.win.out_tip hb ho ht'.1 ht'.2) (F.win.out_tip hb hs.1 ht'.1 ht'.2)
      exact arc h hs (h1.symm.trans (h5.trans h2))

end CriticalFK.P2012
