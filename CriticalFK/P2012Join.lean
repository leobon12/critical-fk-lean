import CriticalFK.P2012Way

/-! P2012: all places of a window which are not in the far set are joined without it (`joined`). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2012
open S07 S09

variable {X : S48.StepData} {t₁ t₂ : ℝ≥0} {lo hi : Side → ℝ} {Z : Set ℂ}

abbrev Vac (Z : Set ℂ) : Set ℂ := Metric.closedBall 0 1 \ Z

/-- Everything in one place: geometry, window, far set, places in the closed disc. -/
structure Setting (X : S48.StepData) (t₁ t₂ : ℝ≥0) (lo hi : Side → ℝ) (Z : Set ℂ) : Prop where
  geo : S48.StepGeometry X
  win : Window X.branch t₁ t₂ lo hi
  avoid : Avoid X t₁ t₂ lo hi Z
  inside : ∀ a, ∀ r ∈ Icc 0 (en X.branch a), branchPoint X.branch a r ∈ Metric.closedBall (0:ℂ) 1
  rims : Rims X

variable (S : Setting X t₁ t₂ lo hi Z)
include S

theorem Setting.lab : LabelInput X.branch := S.geo.2.2.1
theorem Setting.pol : Polarity (branchPath X.branch) := S.geo.2.2.2.1

/-- The labels between two low heights at one position are joined. -/
theorem Setting.labels {a : Side} {p h h' : ℝ} (H : Low X.branch lo hi a p h) (H' : Low X.branch lo hi a p h') :
    Con (Vac Z) (S09.B X.branch a p h) (S09.B X.branch a p h') := by
  have hb := S.lab
  obtain ⟨h0, hp, -⟩ := H.good S.win hb
  obtain ⟨h0', -⟩ := H'.good S.win hb
  have hc : ContinuousOn (fun h => S09.B X.branch a p h) (Icc 0 (ht X.branch a p)) := by
    have h1 := P183.continuous_prefix hb a
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    exact h1.comp (f := fun x : Icc 0 (ht X.branch a p) => (⟨(p, x.1), hp.1, hp.2, x.2.1, x.2.2⟩ : BranchPrefixDomain X.branch a)) (by fun_prop)
  have hsub : uIcc h h' ⊆ Icc 0 (ht X.branch a p) := by
    intro x hx
    exact ⟨(le_min h0 h0').trans hx.1, hx.2.trans (max_le H.2.2.le H'.2.2.le)⟩
  refine ⟨(fun h => S09.B X.branch a p h) '' uIcc h h', ?_, isPreconnected_uIcc.image _ (hc.mono hsub),
    mem_image_of_mem _ left_mem_uIcc, mem_image_of_mem _ right_mem_uIcc⟩
  rintro _ ⟨x, hx, rfl⟩
  have hL : Low X.branch lo hi a p x := by
    have hx1 : min h h' ≤ x := hx.1
    have hx2 : x < ht X.branch a p := hx.2.trans_lt (max_lt H.2.2 H'.2.2)
    rcases min_choice h h' with e | e <;> rw [e] at hx1
    exacts [H.up hx1 hx2, H'.up hx1 hx2]
  obtain ⟨-, -, r, hr, e, -, -, hg⟩ := hL.good S.win hb
  dsimp only
  rw [e]
  have hrm : r ∈ Icc 0 (en X.branch a) := ⟨hr.1, hr.2.trans hp.2⟩
  exact ⟨S.inside a r hrm, S.avoid.good a r hrm hg⟩

/-- `y` is joined to the labels just below the position `p`. -/
def Al (X : S48.StepData) (lo hi : Side → ℝ) (Z : Set ℂ) (a : Side) (p : ℝ) (y : ℂ) : Prop :=
  ∃ h, Low X.branch lo hi a p h ∧ Con (Vac Z) (S09.B X.branch a p h) y

theorem Al.all {a : Side} {p h : ℝ} {y : ℂ} (H : Al X lo hi Z a p y) (hL : Low X.branch lo hi a p h) :
    Con (Vac Z) (S09.B X.branch a p h) y := by
  obtain ⟨h', h1, h2⟩ := H
  exact (S.labels hL h1).trans h2

omit S in
/-- A low height moves to a second position, if everything between is higher. -/
theorem Low.move {β : CriticalBranch} {a : Side} {p q h : ℝ} (H : Low β lo hi a p h) (hK : ∀ s ∈ Icc (min p q) (max p q), h < ht β a s) :
    Low β lo hi a q h := by
  obtain ⟨⟨d, hd, h1⟩, ⟨d', hd', h2⟩, h3⟩ := H
  have k1 : d ≤ q := by
    by_contra hc
    have := hK d ⟨min_le_of_right_le (not_le.1 hc).le, le_max_of_le_left hd.2⟩
    linarith
  have k2 : q ≤ d' := by
    by_contra hc
    have := hK d' ⟨min_le_of_left_le hd'.1, le_max_of_le_right (not_le.1 hc).le⟩
    linarith
  exact ⟨⟨d, ⟨hd.1, k1⟩, h1⟩, ⟨d', ⟨k2, hd'.2⟩, h2⟩, hK q ⟨min_le_right _ _, le_max_right _ _⟩⟩

theorem Setting.move {a : Side} {p q h : ℝ} (H : Low X.branch lo hi a p h) (hK : ∀ s ∈ Icc (min p q) (max p q), h < ht X.branch a s) (y : ℂ) :
    Al X lo hi Z a p y ↔ Al X lo hi Z a q y := by
  have hb := S.lab
  have H' := H.move hK
  obtain ⟨h0, hp, -⟩ := H.good S.win hb
  obtain ⟨-, hq, -⟩ := H'.good S.win hb
  have e := B_eq hb hp hq h0 fun s hs => (hK s hs).le
  constructor
  · intro h1; exact ⟨h, H', e ▸ h1.all S H⟩
  · intro h1; exact ⟨h, H, e ▸ h1.all S H'⟩

/-- Near an enclosed position the positions are enclosed and joined to it. -/
theorem Setting.near {a : Side} {p : ℝ} (hE : Enc X.branch lo hi a p) : ∀ᶠ q in 𝓝 p, Enc X.branch lo hi a q ∧
    ∀ y, Al X lo hi Z a p y ↔ Al X lo hi Z a q y := by
  have hb := S.lab
  obtain ⟨h, H, -⟩ := hE.low (sub_one_lt _)
  obtain ⟨-, hp, -⟩ := H.good S.win hb
  obtain ⟨⟨d, hd, h1⟩, ⟨d', hd', h2⟩, h3⟩ := id H
  obtain ⟨b1, b2, b3⟩ := S.win.bounds hb a
  have hd1 : d < p := lt_of_le_of_ne hd.2 (by rintro rfl; linarith)
  have hd2 : p < d' := lt_of_le_of_ne hd'.1 (by rintro rfl; linarith)
  have hc : ContinuousAt (ht X.branch a) p := (ht_cont hb a).continuousAt (Icc_mem_nhds (by linarith [hd.1]) (by linarith [hd'.2]))
  obtain ⟨δ, hδ, hB⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (lt_mem_nhds h3))
  refine Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun q hq => ?_⟩
  have hK : ∀ s ∈ Icc (min p q) (max p q), h < ht X.branch a s := fun s hs => hB (by
    rw [Real.dist_eq] at hq ⊢
    refine lt_of_le_of_lt ?_ hq
    rcases le_total p q with g | g
    · rw [min_eq_left g, max_eq_right g] at hs
      rw [abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg (by linarith)]; linarith [hs.2]
    · rw [min_eq_right g, max_eq_left g] at hs
      rw [abs_of_nonpos (by linarith [hs.2]), abs_of_nonpos (by linarith)]; linarith [hs.1])
  exact ⟨(H.move hK).enc, S.move H hK⟩

/-- Heights in an aperture are at least the lower end. -/
theorem Setting.aper {a : Side} {t : ℝ≥0} (ht' : (t : ℝ≥0∞) < (branchPath X.branch).1) {r : ℝ} (hr : r ∈ Icc (bef X.branch a t) (aft X.branch a t)) :
    min (ht X.branch a (bef X.branch a t)) (ht X.branch a (aft X.branch a t)) ≤ ht X.branch a r := by
  have hb := S.lab
  rcases eq_or_lt_of_le (P183.before_le_after (branchPath X.branch) a t) with g | g
  · have : r = bef X.branch a t := le_antisymm (hr.2.trans g.ge) hr.1
    rw [this]; exact min_le_left _ _
  have h1 := P228.aperture_height hb.1 (P184.isJump_of_duration g) hr
  have c0 := P228.height_param hb.1 (a := a) ht' (r := 0) ⟨le_rfl, zero_le_one⟩
  have c1 := P228.height_param hb.1 (a := a) ht' (r := 1) ⟨zero_le_one, le_rfl⟩
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at c0 c1
  unfold ht bef aft; rw [c0, c1]
  have := h1.1
  unfold P228.low at this; linarith

/-- The two copies of a tip on an enclosed side are joined. -/
theorem Setting.copies {a : Side} {t : ℝ≥0} (hl : (t : ℝ≥0∞) < (branchPath X.branch).1) (hA : All X.branch lo hi a t) (y : ℂ) :
    Al X lo hi Z a (bef X.branch a t) y ↔ Al X lo hi Z a (aft X.branch a t) y := by
  have hba := P183.before_le_after (branchPath X.branch) a t
  have hap := fun r hr => S.aper (a := a) hl (r := r) hr
  rcases le_total (ht X.branch a (bef X.branch a t)) (ht X.branch a (aft X.branch a t)) with g | g
  · obtain ⟨h, H, -⟩ := hA.1.low (sub_one_lt _)
    refine S.move H (fun s hs => ?_) y
    rw [min_eq_left hba, max_eq_right hba] at hs
    have := hap s hs; rw [min_eq_left g] at this; linarith [H.2.2]
  · obtain ⟨h, H, -⟩ := hA.2.low (sub_one_lt _)
    refine (S.move H (fun s hs => ?_) y).symm
    rw [min_eq_right hba, max_eq_left hba] at hs
    have := hap s hs; rw [min_eq_right g] at this; linarith [H.2.2]

/-- An enclosed position off `Z` is joined to its labels. -/
theorem Setting.top {a : Side} {p : ℝ} (hE : Enc X.branch lo hi a p) (hZ : branchPoint X.branch a p ∉ Z) :
    Al X lo hi Z a p (branchPoint X.branch a p) := by
  have hb := S.lab
  obtain ⟨h, H, -⟩ := hE.low (sub_one_lt _)
  obtain ⟨h0, hp, -⟩ := H.good S.win hb
  refine ⟨h, H, ?_⟩
  have hc : ContinuousOn (fun h => S09.B X.branch a p h) (Icc 0 (ht X.branch a p)) := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    exact (P183.continuous_prefix hb a).comp
      (f := fun x : Icc 0 (ht X.branch a p) => (⟨(p, x.1), hp.1, hp.2, x.2.1, x.2.2⟩ : BranchPrefixDomain X.branch a)) (by fun_prop)
  have e : S09.B X.branch a p (ht X.branch a p) = branchPoint X.branch a p :=
    (P183.point_eq_B hb a (r := p) ⟨hp.1, le_rfl, hp.2, rfl, fun s hs => by rw [le_antisymm hs.2 hs.1]⟩).symm
  refine ⟨(fun h => S09.B X.branch a p h) '' Icc h (ht X.branch a p), ?_, isPreconnected_Icc.image _ (hc.mono (Icc_subset_Icc h0 le_rfl)),
    mem_image_of_mem _ ⟨le_rfl, H.2.2.le⟩, ⟨_, ⟨H.2.2.le, le_rfl⟩, e⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rcases eq_or_lt_of_le hx.2 with rfl | hx2
  · rw [e]; exact ⟨S.inside a p hp, hZ⟩
  · obtain ⟨-, -, r, hr, e, -, -, hg⟩ := (H.up hx.1 hx2).good S.win hb
    rw [e]
    have hrm : r ∈ Icc 0 (en X.branch a) := ⟨hr.1, hr.2.trans hp.2⟩
    exact ⟨S.inside a r hrm, S.avoid.good a r hrm hg⟩

/-- `y` is joined to the open side at the time `t`. -/
def St (X : S48.StepData) (lo hi : Side → ℝ) (Z : Set ℂ) (y : ℂ) (t : ℝ≥0) : Prop :=
  ∃ a, All X.branch lo hi a t ∧ Al X lo hi Z a (aft X.branch a t) y

/-- It does not matter which enclosed side is taken. -/
theorem Setting.any {t : ℝ≥0} (h1 : t₁ < t) (h2 : t < t₂) (hl : (t : ℝ≥0∞) < (branchPath X.branch).1) {y : ℂ} (H : St X lo hi Z y t) {a : Side}
    (hA : All X.branch lo hi a t) : Al X lo hi Z a (aft X.branch a t) y := by
  obtain ⟨a', hA', h3⟩ := H
  by_cases e : a = a'
  · subst e; exact h3
  have hAll : ∀ b, All X.branch lo hi b t := by
    intro b
    cases a <;> cases a' <;> cases b <;> first | exact hA | exact hA' | exact absurd rfl e
  have tp : ∀ b, Tip X.branch t b (aft X.branch b t) := fun b => ⟨hl, .inr rfl⟩
  have k1 := S.top (hAll a).2 (S.avoid.tip t a _ h1 h2 (tp a) hAll)
  have k2 := S.top (hAll a').2 (S.avoid.tip t a' _ h1 h2 (tp a') hAll)
  rw [tip_pt S.lab (tp a)] at k1
  rw [tip_pt S.lab (tp a')] at k2
  obtain ⟨h, H1, H2⟩ := k1
  obtain ⟨h', H1', H2'⟩ := k2
  exact ⟨h, H1, H2.trans (H2'.symm.trans (h3.all S H1'))⟩

omit S in
/-- Positions of near times: just before and just after a time. -/
theorem left_of {a : Side} {t : ℝ≥0} {P : ℝ → Prop} (hP : ∀ᶠ q in 𝓝 (bef X.branch a t), P q) :
    ∀ᶠ s in 𝓝[<] t, P (bef X.branch a s) ∧ P (aft X.branch a s) := by
  obtain ⟨δ, hδ, hB⟩ := Metric.eventually_nhds_iff.1 hP
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = bef X.branch a t := ⟨_, rfl⟩
  rcases (𝓝[<] t).eq_or_neBot with h0 | h0
  · rw [h0]; exact eventually_bot
  have h1 := (P183.tendsto_after (branchPath X.branch) a t).eventually (lt_mem_nhds (show bef X.branch a t - δ < contourBefore (branchPath X.branch) a t by
    change _ - δ < bef X.branch a t; linarith))
  obtain ⟨s₀, hs₀, hs₀'⟩ := (h1.and self_mem_nhdsWithin).exists
  have hs₀' : s₀ < t := hs₀'
  filter_upwards [Ioo_mem_nhdsLT hs₀'] with s hs
  have k1 := P183.after_lt_before (branchPath X.branch) a hs.1
  have k2 := P183.after_lt_before (branchPath X.branch) a hs.2
  have k3 := P183.before_le_after (branchPath X.branch) a s
  constructor <;> refine hB ?_ <;> rw [Real.dist_eq, abs_lt] <;> constructor <;> linarith

theorem Setting.right {a : Side} {t : ℝ≥0} (hl : (t : ℝ≥0∞) < (branchPath X.branch).1) {P : ℝ → Prop} (hP : ∀ᶠ q in 𝓝 (aft X.branch a t), P q) :
    ∀ᶠ s in 𝓝[>] t, P (bef X.branch a s) ∧ P (aft X.branch a s) := by
  have hb := S.lab
  obtain ⟨δ, hδ, hB⟩ := Metric.eventually_nhds_iff.1 hP
  have h3 : aft X.branch a t < en X.branch a := (tip_mem hb (t := t) (a := a) ⟨hl, .inr rfl⟩).2
  have h4 : 1 ≤ aft X.branch a t := (tip_mem hb (t := t) (a := a) ⟨hl, .inr rfl⟩).1
  obtain ⟨q, hq1, hq2⟩ := exists_between (lt_min h3 (show aft X.branch a t < aft X.branch a t + δ by linarith))
  obtain ⟨hq2, hq3⟩ := lt_min_iff.1 hq2
  obtain ⟨s₀, k1, k2, k3⟩ := P489.exists_time hb.1 (a := a) (u := q) (by linarith) hq2
  have hs₀ : t < s₀ := by
    by_contra hc
    have : contourAfter (branchPath X.branch) a s₀ ≤ aft X.branch a t := by
      rcases lt_or_eq_of_le (not_lt.1 hc) with h | rfl
      · exact (P183.after_lt_before (branchPath X.branch) a h).le.trans (P183.before_le_after _ _ _)
      · exact le_rfl
    linarith
  filter_upwards [Ioo_mem_nhdsGT hs₀] with s hs
  have k1 := P183.after_lt_before (branchPath X.branch) a hs.1
  have k4 := P183.after_lt_before (branchPath X.branch) a hs.2
  have k3 := P183.before_le_after (branchPath X.branch) a s
  constructor <;> refine hB ?_ <;> rw [Real.dist_eq, abs_lt] <;> constructor <;> linarith

/-- Just before a time with an enclosed copy before it. -/
theorem Setting.st_left {t : ℝ≥0} {a : Side} (hE : Enc X.branch lo hi a (bef X.branch a t)) :
    ∀ᶠ s in 𝓝[<] t, All X.branch lo hi a s ∧ ∀ y, Al X lo hi Z a (bef X.branch a t) y ↔ Al X lo hi Z a (aft X.branch a s) y := by
  filter_upwards [left_of (S.near hE)] with s hs
  exact ⟨⟨hs.1.1, hs.2.1⟩, hs.2.2⟩

theorem Setting.st_right {t : ℝ≥0} (hl : (t : ℝ≥0∞) < (branchPath X.branch).1) {a : Side} (hE : Enc X.branch lo hi a (aft X.branch a t)) :
    ∀ᶠ s in 𝓝[>] t, All X.branch lo hi a s ∧ ∀ y, Al X lo hi Z a (aft X.branch a t) y ↔ Al X lo hi Z a (aft X.branch a s) y := by
  filter_upwards [S.right hl (S.near hE)] with s hs
  exact ⟨⟨hs.1.1, hs.2.1⟩, hs.2.2⟩

end CriticalFK.P2012
