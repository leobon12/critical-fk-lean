import CriticalFK.P2192Good
import CriticalFK.P2012Pos
import CriticalFK.P2024Plan

/-! P2192: `P2024.Gap1`, the contacts of one branch. A point of the rim of a cut disk is a position in the window of its jump (`Rim.pos`); two positions
which are the same point are linked, or both linked to the tip at one time (`P2012.meet`), and at one time only one side is linked to something else (`P2012.polar`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2192
open S07 S09 P2012
open P489 (IsJ)

section
variable {p : CutSample}

theorem isJ_of (hg : P228.Good p) {n : ℕ} {d : S05.PinchDisk S05.D} (hd : (cutReadout 2 p).exploration.offspring n = some d) :
    ∃ a, IsJ (cutReadout 2 p) d a := by
  obtain ⟨a, h1, h2, h3, h4, h5⟩ := P228.jump_child hg.matched hd
  exact ⟨a, h1, h5, h2, h3, h4, (hg.jumps n d hd).1⟩

theorem side_inj {a b : S07.Side} (h : toBool a = toBool b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by simp [S07.toBool])

theorem chart_ok (hg : P228.Good p) {n : ℕ} {d : S05.PinchDisk S05.D} (hd : (cutReadout 2 p).exploration.offspring n = some d) :
    Noncollapsed d.chart := by
  obtain ⟨hC, -⟩ := P228.child_spec hg hd
  exact ⟨hC.cont, hC.diff, hC.bij.injOn⟩

theorem shut_eq (hg : P228.Good p) {n : ℕ} {d : S05.PinchDisk S05.D} (hd : (cutReadout 2 p).exploration.offspring n = some d) :
    P2024.shut d = d.chart '' IGBlueprint.D ∪ d.image '' Icc 0 d.perimeter := P228.closure_child hg hd

/-- A point of the rim is a position in the window of the jump, of positive height. -/
theorem rim_pos (hb : LabelInput (cutReadout 2 p)) {d : S05.PinchDisk S05.D} {a : S07.Side} (h : IsJ (cutReadout 2 p) d a) {q : ℝ}
    (hq : q ∈ Icc 0 d.perimeter) : ∃ r ∈ Icc (bef (cutReadout 2 p) a d.time) (aft (cutReadout 2 p) a d.time),
      r ∈ Icc 0 (en (cutReadout 2 p) a) ∧ 0 < ht (cutReadout 2 p) a r ∧ branchPoint (cutReadout 2 p) a r = d.image q := by
  obtain ⟨b1, b2, b3⟩ := P228.aperture_bounds hb.1 h.jump
  have hp := h.jordan.1
  have hu : q / d.perimeter ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hq.1 hp.le, (div_le_one hp).2 hq.2⟩
  obtain ⟨s, hs, e⟩ : ∃ s ∈ Icc (0 : ℝ) 1, (if d.positive then s else 1 - s) = q / d.perimeter := by
    rcases d.positive with _ | _
    · exact ⟨1 - q / d.perimeter, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by simp⟩
    · exact ⟨_, hu, by simp⟩
  have m : P489.crd (cutReadout 2 p) a d.time s ∈ Icc (bef (cutReadout 2 p) a d.time) (aft (cutReadout 2 p) a d.time) := by
    unfold P489.crd; constructor <;> nlinarith [hs.1, hs.2]
  refine ⟨_, m, ⟨by linarith [m.1], by linarith [m.2]⟩, ?_, ?_⟩
  · have h1 := P183.sidePath_pos hb.1 a h.jump.2.1
    have h2 := hb.1.2.2.2.2.1 a d.time h.jump.1 h.jump.2.1
    show 0 < contourHeight _ a _
    rw [P489.crd_height hb h hs]
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · rw [← h0]; linarith
    · nlinarith [hs.2]
  · rw [P489.aperture_point hb h hs, e, div_mul_cancel₀ _ hp.ne']

/-- A position in the window of a jump is no tip of another time. -/
theorem not_tip {β : CriticalBranch} {a : S07.Side} {t τ : ℝ≥0} {r : ℝ} (hr : r ∈ Icc (bef β a τ) (aft β a τ)) (hne : t ≠ τ) : ¬ Tip β t a r := by
  rintro ⟨-, h⟩
  have h0 := P183.before_le_after (branchPath β) a t
  rcases lt_or_gt_of_ne hne with h1 | h1
  · have := P183.after_lt_before (branchPath β) a h1
    rcases h with h | h <;> linarith [hr.1]
  · have := P183.after_lt_before (branchPath β) a h1
    rcases h with h | h <;> linarith [hr.2]

/-- The end of the trunk lies on no cut disk. -/
theorem target_off (hg : P228.Good p) (hb : LabelInput (cutReadout 2 p)) {n : ℕ} {d : S05.PinchDisk S05.D}
    (hd : (cutReadout 2 p).exploration.offspring n = some d) {t : ℝ≥0} (ht : (cutReadout 2 p).exploration.lifetime ≤ t) :
    completedTrunk (cutReadout 2 p) t ∉ P2024.shut d := by
  rw [completedTrunk_after _ _ ht, shut_eq hg hd]
  rintro (h | ⟨q, hq, h⟩)
  · exact disjoint_left.1 (P149.offspring_interior_misses_outer hd (chart_ok hg hd)) h (mem_sphere_zero_iff_norm.2 hg.marks.2.1)
  · obtain ⟨a, hJ⟩ := isJ_of hg hd
    obtain ⟨r, -, h2, h3, h4⟩ := rim_pos hb hJ hq
    have hE : 0 ≤ en (cutReadout 2 p) a := h2.1.trans h2.2
    have hz : P2012.ht (cutReadout 2 p) a (en (cutReadout 2 p) a) = 0 := P183.height_end hb.1 a
    rcases meet hb hg.polarity h2 ⟨hE, le_rfl⟩ (h4.trans (h.trans (P183.point_end hb a).symm)) with ⟨-, k⟩ | ⟨k, -⟩ | ⟨u, x, y, -, k1, -, k2⟩
    · have := k.2.2.1; linarith
    · linarith
    · have := tip_pos hb k1
      have := k2.2.2.1; linarith

theorem before_of (hg : P228.Good p) {n : ℕ} {d : S05.PinchDisk S05.D} (hd : (cutReadout 2 p).exploration.offspring n = some d)
    (hp : d.positive = true) {t : ℝ≥0} (h : completedTrunk (cutReadout 2 p) t ∈ P2024.shut d) : d.time ≤ t := by
  by_contra hlt
  obtain ⟨a, hJ⟩ := isJ_of hg hd
  have hl : (t : ℝ≥0∞) < (cutReadout 2 p).exploration.lifetime := (ENNReal.coe_lt_coe.2 (not_le.1 hlt)).trans hJ.jump.2.1
  rw [completedTrunk_before _ _ hl] at h
  exact (P228.root_and_avoid hg hd).2.1 hp t (not_le.1 hlt) h

theorem after_of (hg : P228.Good p) (hb : LabelInput (cutReadout 2 p)) {n : ℕ} {d : S05.PinchDisk S05.D}
    (hd : (cutReadout 2 p).exploration.offspring n = some d) (hp : d.positive = false) {t : ℝ≥0}
    (h : completedTrunk (cutReadout 2 p) t ∈ P2024.shut d) : t ≤ d.time := by
  by_contra hlt
  rcases lt_or_ge (t : ℝ≥0∞) (cutReadout 2 p).exploration.lifetime with hl | hl
  · rw [completedTrunk_before _ _ hl] at h
    exact (P228.root_and_avoid hg hd).2.2 hp t (not_le.1 hlt) hl h
  · exact target_off hg hb hd hl h

/-- Disks on different sides meet only at the two tips. -/
theorem apart_of (hg : P228.Good p) (hb : LabelInput (cutReadout 2 p)) {n n' : ℕ} {d d' : S05.PinchDisk S05.D}
    (hd : (cutReadout 2 p).exploration.offspring n = some d) (hd' : (cutReadout 2 p).exploration.offspring n' = some d') (hs : d.side ≠ d'.side) :
    P2024.shut d ∩ P2024.shut d' ⊆ {completedTrunk (cutReadout 2 p) d.time, completedTrunk (cutReadout 2 p) d'.time} := by
  rintro x ⟨h, h'⟩
  have hn : n ≠ n' := by
    rintro rfl
    exact hs (by rw [Option.some.inj (hd.symm.trans hd')])
  have c := chart_ok hg hd
  have c' := chart_ok hg hd'
  have k := (P149.offspring_interior_disjoint hd hd' c c' hn)
  have e1 : x ∉ d.chart '' IGBlueprint.D := fun hx => disjoint_left.1 (k.closure_right (P149.noncollapsed_cht c).uo) hx h'
  have e2 : x ∉ d'.chart '' IGBlueprint.D := fun hx => disjoint_left.1 (k.symm.closure_right (P149.noncollapsed_cht c').uo) hx h
  rw [shut_eq hg hd] at h
  rw [shut_eq hg hd'] at h'
  obtain ⟨q, hq, rfl⟩ := h.resolve_left e1
  obtain ⟨q', hq', e⟩ := h'.resolve_left e2
  obtain ⟨a, hJ⟩ := isJ_of hg hd
  obtain ⟨a', hJ'⟩ := isJ_of hg hd'
  obtain ⟨r, m, i, pr, er⟩ := rim_pos hb hJ hq
  obtain ⟨r', m', i', -, er'⟩ := rim_pos hb hJ' hq'
  have ha : a ≠ a' := by
    rintro rfl
    exact hs (hJ.side.symm.trans hJ'.side)
  rcases meet hb hg.polarity i i' (er.trans (e.symm.trans er'.symm)) with ⟨k, -⟩ | ⟨k, -⟩ | ⟨t, y, z, t1, t2, l1, l2⟩
  · exact absurd k ha
  · exact absurd k pr.ne'
  · have hx : d.image q = completedTrunk (cutReadout 2 p) t := by
      rw [completedTrunk_before _ _ t1.1, ← tip_pt hb t1, l1.pt hb, er]
    rw [hx]
    by_cases h1 : t = d.time
    · exact .inl (by rw [h1])
    by_cases h2 : t = d'.time
    · exact .inr (by rw [h2]; rfl)
    exact absurd (polar hb hg.polarity t1 t2 l1 l2 (not_tip m h1) (not_tip m' h2)).1 ha

/-- While the side stays above its value after the jump of d, the trunk does not meet a later disk of this side. -/
theorem late_of (hg : P228.Good p) (hb : LabelInput (cutReadout 2 p)) {n n' : ℕ} {d d' : S05.PinchDisk S05.D} {a : S07.Side}
    (hd : (cutReadout 2 p).exploration.offspring n = some d) (hd' : (cutReadout 2 p).exploration.offspring n' = some d') (hs : d.side = toBool a)
    (hs' : d'.side = toBool a) (hlt : d.time < d'.time) {s t : ℝ≥0} (hst : s < t)
    (hh : ∀ r, s < r → r < d.time → sidePath (branchPath (cutReadout 2 p)) a d.time < sidePath (branchPath (cutReadout 2 p)) a r)
    (h : completedTrunk (cutReadout 2 p) t ∈ P2024.shut d') : d.time ≤ t := by
  by_contra hc
  have htd := not_le.1 hc
  set β := cutReadout 2 p with hβ
  obtain ⟨b, hJ⟩ := isJ_of hg hd
  obtain ⟨b', hJ'⟩ := isJ_of hg hd'
  obtain rfl : b = a := side_inj (hJ.side.trans hs)
  obtain rfl : b' = b := side_inj (hJ'.side.trans hs')
  have hl : (t : ℝ≥0∞) < (branchPath β).1 := (ENNReal.coe_lt_coe.2 htd).trans hJ.jump.2.1
  have h0 : 0 < t := zero_le.trans_lt hst
  rw [completedTrunk_before _ _ hl, shut_eq hg hd'] at h
  obtain ⟨q, hq, e⟩ := h.resolve_left (P149.trunk_avoids_child hg.marks hg.tame hg.start hd' (chart_ok hg hd') hl)
  obtain ⟨r, m, i, pr, er⟩ := rim_pos hb hJ' hq
  have T : Tip β t b' (aft β b' t) := ⟨hl, .inr rfl⟩
  have mT := tip_mem hb T
  -- a tip of this time and side is linked with the position r
  obtain ⟨x, hx, lk⟩ : ∃ x, Tip β t b' x ∧ Lk β b' x r := by
    rcases meet hb hg.polarity i ⟨by linarith, mT.2.le⟩ (er.trans (e.trans (tip_pt hb T).symm)) with ⟨-, k⟩ | ⟨k, -⟩ | ⟨u, y, z, t1, t2, l1, l2⟩
    · exact ⟨_, T, k.symm⟩
    · exact absurd k pr.ne'
    · obtain rfl : u = t := hg.polarity.1 b' u t ⟨⟨(b', z), l2.1⟩, ⟨(b', _), l2.2.1⟩, rfl, rfl, t2, T, l2.link⟩
      exact ⟨y, t1, l1⟩
  have o1 := P183.after_lt_before (branchPath β) b' htd
  have o2 := P183.after_lt_before (branchPath β) b' hlt
  have o3 := P183.before_le_after (branchPath β) b' d.time
  have o4 := P183.before_le_after (branchPath β) b' t
  have T' : Tip β d.time b' (aft β b' d.time) := ⟨hJ.jump.2.1, .inr rfl⟩
  have mT' := tip_mem hb T'
  have x1 : x < aft β b' d.time := by rcases hx.2 with k | k <;> rw [k] <;> linarith
  have x2 : aft β b' d.time ≤ r := by linarith [m.1]
  have low := lk.2.2.2 _ ⟨min_le_of_left_le x1.le, le_max_of_le_right x2⟩
  have e1 : ht β b' (aft β b' d.time) = sidePath (branchPath β) b' d.time := P183.height_after hb.1 b' hJ.jump.2.1
  rw [e1] at low
  have ge : ht β b' (aft β b' d.time) ≤ ht β b' x := by
    rw [e1]
    rcases hx.2 with k | k
    · have : ht β b' x = sideLeft (branchPath β) b' t := by rw [k]; exact P183.height_before hb.1 b' (hb.2.2.2 b').1 h0 hl
      rw [this]
      have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
      refine ge_of_tendsto ((P142.cadlag_side (branchPath β) b').tendsto_nhdsLT_leftLim t) ?_
      filter_upwards [Ioo_mem_nhdsLT hst] with u hu using (hh u hu.1 (hu.2.trans htd)).le
    · have : ht β b' x = sidePath (branchPath β) b' t := by rw [k]; exact P183.height_after hb.1 b' hl
      rw [this]; exact (hh t hst htd).le
  have L : Lk β b' x (aft β b' d.time) := by
    refine ⟨lk.1, ⟨by linarith, mT'.2.le⟩, le_antisymm (by rw [e1]; exact low) ge, fun u hu => lk.2.2.2 u ?_⟩
    rw [min_eq_left x1.le, max_eq_right x1.le] at hu
    exact ⟨min_le_of_left_le hu.1, le_max_of_le_right (hu.2.trans x2)⟩
  exact htd.ne (hg.polarity.1 b' t d.time ⟨⟨(b', x), L.1⟩, ⟨(b', _), L.2.1⟩, rfl, rfl, hx, T', L.link⟩)

theorem contacts_of (hg : P228.Good p) (hb : LabelInput (cutReadout 2 p)) : P2024.Contacts (cutReadout 2 p) where
  before _ _ hd hp _ _ h := before_of hg hd hp h
  after _ _ hd hp _ _ h := after_of hg hb hd hp h
  apart _ _ _ _ hd hd' hs := apart_of hg hb hd hd' hs
  late _ _ _ _ _ hd hd' _ _ hs hs' hlt _ _ hst _ hh h := late_of hg hb hd hd' hs hs' hlt hst hh h
end

/-- **`P2024.Gap1`.** -/
theorem Gap1_of (h1 : CriticalFK.S44.P5_3) (h2 : CriticalFK.S44.P5_3_mixed) (h3 : CriticalFK.S09.LabelInput_critical) : CriticalFK.P2024.Gap1 := fun σ hσ => by
  filter_upwards [good_mix h1 h2 h3 hσ] with p ⟨hg, hb⟩ using contacts_of hg hb

end CriticalFK.P2192

#print axioms CriticalFK.P2192.Gap1_of
