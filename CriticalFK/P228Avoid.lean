import CriticalFK.P228Contour
import CriticalFK.P147Children
import CriticalFK.P91Circle
import CriticalFK.P112Limit

/-! U6.birthAttachments, geometry: a positive child is not met before its time, a
negative child is not met after its time, on one good sample. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P228
open S07

variable {v : CornerPath} {a : Side} {T : ℝ≥0}

lemma after_lt_before (a : Side) {s t : ℝ≥0} (h : s < t) :
    contourAfter v a s < contourBefore v a t := by
  rw [P142.contourAfter_eq, P142.contourBefore_eq]
  exact P142.A_lt_B P142.Wc_nonneg P142.Wc_summable h

/-- A label in contact with the tip at time t is directly linked to a copy of that tip. -/
theorem contact_tip (h : CornerRegular v) (hp : Polarity v) {u w : Occurrence v} {t : ℝ≥0}
    (hw : IsTipCopy v t w) (hc : Contact v u w) :
    ∃ x, IsTipCopy v t x ∧ DirectLink v u x := by
  rcases P144.contact_short h hp.1 hc with hd | ⟨p, q, h1, h2, h3⟩
  · exact ⟨w, hw, hd⟩
  · rcases h2 with ⟨s, hps, hqs⟩ | ⟨_, hq⟩
    · obtain rfl : s = t := hp.1 q.val.1 s t ⟨q, w, rfl, h3.1.symm, hqs, hw, h3⟩
      exact ⟨p, hps, h1⟩
    · have := P144.tip_height_pos h hw
      have := P144.target_height h hq
      exact absurd h3.2.1 (by linarith)

/-- What is used of one sample (critical cut `cutReadout 2 p`). -/
structure Good (p : CutSample) : Prop where
  marks : P112.Marks p.1
  tame : P103.Tame p.2
  start : p.2.full 0 = 0
  regular : CornerRegular (branchPath (cutReadout 2 p))
  exact_contacts : ExactContacts (cutReadout 2 p)
  polarity : Polarity (branchPath (cutReadout 2 p))
  simple : CompletedSimpleTrunk (cutReadout 2 p)
  jumps : JumpGeometry (cutReadout 2 p)
  matched : MatchedJumps (cutReadout 2 p)
  contour : ContourContinuous (cutReadout 2 p)
  child : ∀ n c, (cutReadout 2 p).exploration.offspring n = some c →
    S04.CircleLength c.disk.1.2.2 ((c.disk.1.2.2 : Measure ℂ) univ).toReal

variable {p : CutSample}

/-- The unfolded record of a child. -/
theorem child_spec {k : ℕ} {c : S05.PinchDisk S05.D} (hg : Good p)
    (hk : (cutReadout 2 p).exploration.offspring k = some c) :
    P112.Cht (S05.bornRegion p.1 p.2 (S05.rationalPoint k)) c.chart ∧
      ∃ y ∈ S04.boundaryCircle, c.chart y = c.root ∧ ∃ ν : Measure ℂ, ∃ ε : Bool,
        0 < c.perimeter ∧ S04.CircleLength ν c.perimeter ∧
        ∀ q, c.prime q = S04.boundaryLabel ν y ((if ε then q else -q) / c.perimeter) := by
  have hC := P147.child_chart hg.marks hg.tame hg.start hk
  refine ⟨hC, ?_⟩
  have hper := (hg.jumps k c hk).1.1
  have hcirc := hg.child k c hk
  change (S05.rawCut 2 p.1 p.2 k).map (S05.pinchChild 2 p.1 p.2) = some c at hk
  obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp hk
  obtain ⟨-, -, h3, h4⟩ := P112.pinch_run hg.marks hg.tame hg.start hc'
  have hl : c'.perimeter = ((c'.disk.1.2.2 : Measure ℂ) univ).toReal := by
    unfold S05.rawCut at hc'
    dsimp only at hc'
    split_ifs at hc'
    all_goals
      rw [← Option.some.inj hc']
      rfl
  refine ⟨_, h3, h4, c'.disk.1.2.2, c'.side != c'.positive, hper, ?_, fun q => rfl⟩
  change S04.CircleLength _ c'.perimeter
  rw [hl]; exact hcirc

/-- Every point of the closed child is in the open child or on its labelled boundary. -/
theorem closure_child {k : ℕ} {c : S05.PinchDisk S05.D} (hg : Good p)
    (hk : (cutReadout 2 p).exploration.offspring k = some c) :
    closure (c.chart '' IGBlueprint.D) = c.chart '' IGBlueprint.D ∪ c.image '' Icc 0 c.perimeter := by
  obtain ⟨hC, y, hy, -, ν, ε, hper, H, hprime⟩ := child_spec hg hk
  have hm : ∀ q, c.prime q ∈ S04.boundaryCircle := fun q => by
    rw [hprime]; exact P91.label_mem _ hy _
  have hD : IGBlueprint.D = Metric.ball (0 : ℂ) 1 := rfl
  rw [hD, hC.bij.image_eq, ← hC.img, ← hC.bij.image_eq]
  refine Subset.antisymm ?_ (union_subset (image_mono Metric.ball_subset_closedBall) ?_)
  · rintro _ ⟨z, hz, rfl⟩
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hz) with h1 | h1
    · exact .inl ⟨z, mem_ball_zero_iff.2 h1, rfl⟩
    · have hz' : z ∈ S04.boundaryCircle := h1
      set τ := P91.cdf ν c.perimeter y (S04.turn y z)
      have hτ : τ ∈ Icc (0 : ℝ) 1 := P91.cdf_mem hper H ⟨(P91.turn_mem y z).1, (P91.turn_mem y z).2.le⟩
      have hl : S04.boundaryLabel ν y τ = z := P91.label_cdf_turn hper H hy hz'
      right
      cases ε with
      | true =>
        refine ⟨τ * c.perimeter, ⟨mul_nonneg hτ.1 hper.le, by nlinarith [hτ.2]⟩, ?_⟩
        change c.chart (c.prime _) = _
        rw [hprime]; simp only [ite_true]
        rw [mul_div_cancel_right₀ _ hper.ne', hl]
      | false =>
        refine ⟨(1 - τ) * c.perimeter, ⟨mul_nonneg (by linarith [hτ.2]) hper.le, by nlinarith [hτ.1]⟩, ?_⟩
        change c.chart (c.prime _) = _
        rw [hprime]
        have : (if false = true then (1 - τ) * c.perimeter else -((1 - τ) * c.perimeter)) / c.perimeter
            = τ - 1 := by
          simp only [Bool.false_eq_true, ite_false]; field_simp; ring
        rw [this, ← P91.label_add_one, sub_add_cancel, hl]
  · rintro _ ⟨q, -, rfl⟩
    exact ⟨_, mem_closedBall_zero_iff.2 (le_of_eq (hm q)), rfl⟩

/-- The trunk at time t is the image of a tip copy on every side. -/
lemma trunk_tip (hg : Good p) (a : Side) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < (branchPath (cutReadout 2 p)).1) :
    ∃ w, IsTipCopy (branchPath (cutReadout 2 p)) t w ∧ w.val.1 = a ∧
      occurrenceImage (cutReadout 2 p) w = (cutReadout 2 p).exploration.geometry.trunk t := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with e | e
  · subst e
    have hE := P142.one_lt_end (a := a) hg.regular
    refine ⟨occ _ a 1 ⟨zero_le_one, hE.le⟩, ⟨ht, Or.inl ?_⟩, rfl, ?_⟩
    · change 1 = contourBefore _ a 0
      rw [P142.contourBefore_eq, P142.B_zero]
    · rw [trunk_zero hg.regular hg.contour hg.simple a]
      simp [occurrenceImage, occ, contourHeight]
  · have hb := P149.positive_tip_bounds hg.regular a e ht
    have hw : IsTipCopy (branchPath (cutReadout 2 p)) t
      (occ _ a (contourBefore _ a t) ⟨by linarith [hb.1], by linarith [hb.2.1, hb.2.2]⟩) :=
      ⟨ht, Or.inl rfl⟩
    exact ⟨_, hw, rfl, P149.occurrenceImage_positive_tip _ hg.regular e _ hw⟩

/-- A trunk point on the labelled boundary of a child, away from its root, at another
time: impossible before a positive and after a negative birth. -/
theorem trunk_ne_image (hg : Good p) {k : ℕ} {c : S05.PinchDisk S05.D}
    (hk : (cutReadout 2 p).exploration.offspring k = some c) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < (branchPath (cutReadout 2 p)).1)
    (hside : (c.positive = true ∧ t < c.time) ∨ (c.positive = false ∧ c.time < t))
    {q : ℝ} (hq : q ∈ Icc 0 c.perimeter) :
    (cutReadout 2 p).exploration.geometry.trunk t ≠ c.image q := by
  obtain ⟨a, -, hj, hper, hp, hc⟩ := jump_child hg.matched hk
  have hJ := (hg.jumps k c hk).1
  have h0 := image_zero hg.regular hg.contour hJ hj hper hp hc
  have hne : t ≠ c.time := by rcases hside with h | h; exacts [h.2.ne, h.2.ne']
  have hT : (cutReadout 2 p).exploration.geometry.trunk t ≠
      (cutReadout 2 p).exploration.geometry.trunk c.time := by
    intro e
    refine hne (hg.simple.2 ⟨zero_le, ((P142.lt_life hg.regular).1 ht).le⟩
      ⟨zero_le, ((P142.lt_life hg.regular).1 hj.2.1).le⟩ ?_)
    rwa [completedTrunk_before _ _ ht, completedTrunk_before _ _ hj.2.1]
  intro e
  rcases eq_or_lt_of_le hq.1 with e0 | q0
  · rw [← e0, h0] at e; exact hT e
  rcases eq_or_lt_of_le hq.2 with e1 | q1
  · rw [e1, ← hJ.2.2.1, h0] at e; exact hT e
  obtain ⟨b1, b2, b3⟩ := aperture_bounds hg.regular hj
  obtain ⟨r, hr, hH⟩ := exists_label hg.regular hj (q := q) ⟨q0, hper ▸ q1⟩
  have hr' : r ∈ Icc 0 (contourEnd (branchPath (cutReadout 2 p)) a) :=
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hi := aperture_image hg.regular hj hp hc hr hr'
  rw [hH, add_sub_cancel_left] at hi
  obtain ⟨w, hw, -, hwi⟩ := trunk_tip hg a ht
  have hcon := (hg.exact_contacts (occ _ a r hr') w).1 (by rw [hi, hwi, e])
  obtain ⟨x, hx, hd⟩ := contact_tip hg.regular hg.polarity hw hcon
  have hxa : x.val.1 = a := hd.1.symm
  have hx2 := hx.2
  rw [hxa] at hx2
  have hba : contourBefore (branchPath (cutReadout 2 p)) a t ≤
      contourAfter (branchPath (cutReadout 2 p)) a t := by
    rw [P142.contourBefore_eq, P142.contourAfter_eq]
    exact P142.B_le_A P142.Wc_nonneg P142.Wc_summable t
  have hv := P142.height_tips (a := a) hg.regular hj.2.1
  have hHu : occurrenceHeight (occ _ a r hr') = low (branchPath (cutReadout 2 p)) a c.time + q := hH
  have hlink := hd.2.2
  rw [hHu] at hlink
  change ∀ s ∈ Icc (min r x.val.2) (max r x.val.2), _ ≤ contourHeight _ a s at hlink
  rcases hside with ⟨hpos, hlt⟩ | ⟨hneg, hlt⟩
  · have hA := after_lt_before (v := branchPath (cutReadout 2 p)) a hlt
    have hxr : x.val.2 ≤ contourBefore (branchPath (cutReadout 2 p)) a c.time := by
      rcases hx2 with h | h <;> rw [h] <;> linarith
    have := hlink _ ⟨(min_le_right _ _).trans hxr, hr.1.le.trans (le_max_left _ _)⟩
    rw [hv.1, low, min_eq_left (by have := hp.1 hpos; unfold sideJump at this; linarith)] at this
    linarith
  · have hA := after_lt_before (v := branchPath (cutReadout 2 p)) a hlt
    have hxr : contourAfter (branchPath (cutReadout 2 p)) a c.time ≤ x.val.2 := by
      rcases hx2 with h | h <;> rw [h] <;> linarith
    have := hlink _ ⟨(min_le_left _ _).trans hr.2.le, hxr.trans (le_max_right _ _)⟩
    have hn : ¬ 0 < sideJump (branchPath (cutReadout 2 p)) a c.time := fun h => by
      rw [hp.2 h] at hneg; exact absurd hneg (by simp)
    rw [hv.2, low, min_eq_right (by unfold sideJump at hn; linarith)] at this
    linarith

/-- The first three clauses of the statement on a good sample. -/
theorem root_and_avoid (hg : Good p) {k : ℕ} {c : S05.PinchDisk S05.D}
    (hk : (cutReadout 2 p).exploration.offspring k = some c) :
    (cutReadout 2 p).exploration.geometry.trunk c.time = c.root ∧
    (c.positive = true → ∀ t < c.time,
      (cutReadout 2 p).exploration.geometry.trunk t ∉ closure (c.chart '' IGBlueprint.D)) ∧
    (c.positive = false → ∀ t > c.time, (t : ℝ≥0∞) < (cutReadout 2 p).exploration.lifetime →
      (cutReadout 2 p).exploration.geometry.trunk t ∉ closure (c.chart '' IGBlueprint.D)) := by
  obtain ⟨hC, y, hy, hroot, ν, ε, -, -, hprime⟩ := child_spec hg hk
  obtain ⟨a, -, hj, hper, hp, hc⟩ := jump_child hg.matched hk
  have hnc : Noncollapsed c.chart := ⟨hC.cont, hC.diff, hC.bij.injOn⟩
  have key : ∀ t : ℝ≥0, (t : ℝ≥0∞) < (branchPath (cutReadout 2 p)).1 →
      ((c.positive = true ∧ t < c.time) ∨ (c.positive = false ∧ c.time < t)) →
      (cutReadout 2 p).exploration.geometry.trunk t ∉ closure (c.chart '' IGBlueprint.D) := by
    intro t ht hs
    rw [closure_child hg hk]
    rintro (h | ⟨q, hq, h⟩)
    · exact P149.trunk_avoids_child hg.marks hg.tame hg.start hk hnc ht h
    · exact trunk_ne_image hg hk ht hs hq h.symm
  refine ⟨?_, fun h t ht => key t ((ENNReal.coe_lt_coe.2 ht).trans hj.2.1) (.inl ⟨h, ht⟩),
    fun h t ht hl => key t hl (.inr ⟨h, ht⟩)⟩
  rw [← image_zero hg.regular hg.contour (hg.jumps k c hk).1 hj hper hp hc, ← hroot]
  change c.chart (c.prime 0) = _
  rw [hprime]
  simp [P149.boundaryLabel_zero]

end CriticalFK.P228
