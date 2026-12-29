import CriticalFK.P149TrunkAvoidance
import CriticalFK.P149Tips
import CriticalFK.P149OccurrenceSeparation
import CriticalFK.P149Endpoints
import CriticalFK.P144Chains

/-! U6.birthAttachments, geometry: the contour map at an aperture. The image of the
contour is continuous (L5.5d); hence the marked root of a child is the trunk point of
its time, and the trunk starts at the image of the source label. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P228
open S07

/-- An occurrence from a label in the contour interval. -/
def occ (v : CornerPath) (a : Side) (r : ℝ) (h : r ∈ Icc 0 (contourEnd v a)) : Occurrence v :=
  ⟨(a, r), h⟩

/-- The contour map of one side is continuous. -/
def ContourContinuous (b : CriticalBranch) : Prop :=
  ∀ a, Continuous fun r : Icc (0 : ℝ) (contourEnd (branchPath b) a) =>
    occurrenceImage b (occ _ a r.1 r.2)

variable {v : CornerPath} {a : Side} {T : ℝ≥0}

lemma zero_lt_end (h : CornerRegular v) : 0 < contourEnd v a :=
  zero_lt_one.trans (P142.one_lt_end h)

/-- The lower end of the aperture. -/
def low (v : CornerPath) (a : Side) (T : ℝ≥0) : ℝ := min (sideLeft v a T) (sidePath v a T)

lemma before_lt_after (hj : IsJump v (T, a)) : contourBefore v a T < contourAfter v a T := by
  rw [P142.contourBefore_eq, P142.contourAfter_eq]
  exact (P142.jump_iff (v := v) (a := a) P142.dur_pos P142.dur_summable T).2 hj

/-- The aperture lies strictly inside the contour interval. -/
lemma aperture_bounds (h : CornerRegular v) (hj : IsJump v (T, a)) :
    1 < contourBefore v a T ∧ contourBefore v a T < contourAfter v a T ∧
      contourAfter v a T < contourEnd v a := by
  have := P149.positive_tip_bounds h a hj.1 hj.2.1
  exact ⟨this.1, before_lt_after hj, this.2.2⟩

/-- The height in the aperture, as a convex combination. -/
lemma height_param (h : CornerRegular v) (ht : (T : ℝ≥0∞) < v.1) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    contourHeight v a ((1 - r) * contourBefore v a T + r * contourAfter v a T) =
      (1 - r) * sideLeft v a T + r * sidePath v a T := by
  have := P142.completed_canon h a T ((P142.lt_life h).1 ht).le r hr
  rw [← P142.contourBefore_eq, ← P142.contourAfter_eq] at this
  exact this

/-- Every height of the open aperture is attained at an inner label. -/
lemma exists_label (h : CornerRegular v) (hj : IsJump v (T, a)) {q : ℝ}
    (hq : q ∈ Ioo 0 |sideJump v a T|) :
    ∃ r ∈ Ioo (contourBefore v a T) (contourAfter v a T),
      contourHeight v a r = low v a T + q := by
  have hB := before_lt_after hj
  have hne := hj.2.2
  change sideJump v a T ≠ 0 at hne
  have hd : 0 < |sideJump v a T| := abs_pos.2 hne
  set s := q / |sideJump v a T|
  have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hq.1 hd, (div_lt_one hd).2 hq.2⟩
  have hsq : s * |sideJump v a T| = q := div_mul_cancel₀ _ hd.ne'
  have key : ∀ x ∈ Ioo (0 : ℝ) 1, (1 - x) * contourBefore v a T + x * contourAfter v a T ∈
      Ioo (contourBefore v a T) (contourAfter v a T) := fun x hx =>
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  rcases lt_or_gt_of_ne hne with hn | hp
  · refine ⟨_, key (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
    rw [height_param h hj.2.1 ⟨by linarith [hs.2], by linarith [hs.1]⟩]
    rw [abs_of_neg hn] at hsq
    have hl : low v a T = sidePath v a T := min_eq_right (by unfold sideJump at hn; linarith)
    rw [hl, ← hsq]; unfold sideJump; ring
  · refine ⟨_, key s hs, ?_⟩
    rw [height_param h hj.2.1 ⟨hs.1.le, hs.2.le⟩]
    rw [abs_of_pos hp] at hsq
    have hl : low v a T = sideLeft v a T := min_eq_left (by unfold sideJump at hp; linarith)
    rw [hl, ← hsq]; unfold sideJump; ring

/-- Heights of the aperture lie between its two ends. -/
lemma aperture_height (h : CornerRegular v) (hj : IsJump v (T, a)) {r : ℝ}
    (hr : r ∈ Icc (contourBefore v a T) (contourAfter v a T)) :
    contourHeight v a r - low v a T ∈ Icc 0 |sideJump v a T| := by
  have hB := before_lt_after hj
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Icc (0 : ℝ) 1,
      r = (1 - x) * contourBefore v a T + x * contourAfter v a T := by
    have hd : 0 < contourAfter v a T - contourBefore v a T := sub_pos.2 hB
    refine ⟨(r - contourBefore v a T) / (contourAfter v a T - contourBefore v a T),
      ⟨div_nonneg (by linarith [hr.1]) hd.le, (div_le_one hd).2 (by linarith [hr.2])⟩, ?_⟩
    field_simp
    ring
  rw [height_param h hj.2.1 hx, low]
  rcases le_total (sideLeft v a T) (sidePath v a T) with c | c
  · rw [min_eq_left c, sideJump, abs_of_nonneg (sub_nonneg.2 c)]
    constructor <;> nlinarith [hx.1, hx.2]
  · rw [min_eq_right c, sideJump, abs_of_nonpos (sub_nonpos.2 c)]
    constructor <;> nlinarith [hx.1, hx.2]

/-- The child attached to a jump. -/
lemma jump_child {b : CriticalBranch} (hm : MatchedJumps b) {k : ℕ} {c : S05.PinchDisk S05.D}
    (hk : b.exploration.offspring k = some c) :
    ∃ a, toBool a = c.side ∧ IsJump (branchPath b) (c.time, a) ∧
      c.perimeter = |sideJump (branchPath b) a c.time| ∧
      (c.positive = true ↔ 0 < sideJump (branchPath b) a c.time) ∧
      jumpComponent b c.time a = some c := by
  obtain ⟨a, h1, h2, h3, h4⟩ := hm.1 k c hk
  refine ⟨a, h1, h2, h3, h4, ?_⟩
  obtain ⟨n, _, hu⟩ := hm.2 _ h2
  have hex : ∃ n c', b.exploration.offspring n = some c' ∧ c'.time = c.time ∧
      c'.side = toBool a := ⟨k, c, hk, rfl, h1.symm⟩
  rw [jumpComponent, dite_eq_left hex]
  have e1 : Nat.find hex = n := hu _ (Nat.find_spec hex)
  have e2 : k = n := hu _ ⟨c, hk, rfl, h1.symm⟩
  rw [e1, ← e2, hk]

/-- The contour in the open aperture reads the boundary of the child. -/
lemma aperture_image {b : CriticalBranch} (h : CornerRegular (branchPath b))
    {c : S05.PinchDisk S05.D} (hj : IsJump (branchPath b) (c.time, a))
    (hp : c.positive = true ↔ 0 < sideJump (branchPath b) a c.time)
    (hc : jumpComponent b c.time a = some c) {r : ℝ}
    (hr : r ∈ Ioo (contourBefore (branchPath b) a c.time) (contourAfter (branchPath b) a c.time))
    (hr' : r ∈ Icc 0 (contourEnd (branchPath b) a)) :
    occurrenceImage b (occ _ a r hr') =
      c.image (contourHeight (branchPath b) a r - low (branchPath b) a c.time) := by
  obtain ⟨h1, _, h3⟩ := aperture_bounds h hj
  have ht := P149.contourTime_of_between hr.1.le hr.2.le
  have hl : (if c.positive then sideLeft (branchPath b) a c.time else sidePath (branchPath b) a c.time)
      = low (branchPath b) a c.time := by
    by_cases hpos : c.positive = true
    · rw [ite_eq_left hpos, low, min_eq_left]
      have := hp.1 hpos; unfold sideJump at this; linarith
    · rw [ite_eq_right hpos, low, min_eq_right]
      have := mt hp.2 hpos; unfold sideJump at this; linarith
  simp [occurrenceImage, occ, (h1.trans hr.1).not_ge, (hr.2.trans h3).not_ge, ht, hr.1, hr.2, hc, hl]

/-- The marked root of a child is the trunk point of its time. -/
theorem image_zero {b : CriticalBranch} (h : CornerRegular (branchPath b))
    (hcont : ContourContinuous b) {c : S05.PinchDisk S05.D} (hJ : JordanJump c)
    (hj : IsJump (branchPath b) (c.time, a))
    (hper : c.perimeter = |sideJump (branchPath b) a c.time|)
    (hp : c.positive = true ↔ 0 < sideJump (branchPath b) a c.time)
    (hc : jumpComponent b c.time a = some c) :
    c.image 0 = b.exploration.geometry.trunk c.time := by
  obtain ⟨h1, h2, h3⟩ := aperture_bounds h hj
  set v := branchPath b
  have hsub : Icc (contourBefore v a c.time) (contourAfter v a c.time) ⊆ Icc 0 (contourEnd v a) :=
    Icc_subset_Icc (by linarith) h3.le
  let S := Icc (contourBefore v a c.time) (contourAfter v a c.time)
  let f : S → ℂ := fun r => occurrenceImage b (occ v a r.1 (hsub r.2))
  let g : S → ℂ := fun r => c.image (contourHeight v a r.1 - low v a c.time)
  have hι : Continuous fun r : S => (⟨r.1, hsub r.2⟩ : Icc (0 : ℝ) (contourEnd v a)) :=
    Continuous.subtype_mk continuous_subtype_val _
  have hf : Continuous f := (hcont a).comp hι
  have hg : Continuous g := by
    have hh : Continuous fun r : S => contourHeight v a r.1 - low v a c.time :=
      ((continuousOn_iff_continuous_domRestrict.1
        ((P142.height_continuousOn h).mono hsub))).sub continuous_const
    refine hJ.2.1.comp_continuous hh fun r => ?_
    rw [hper]; exact aperture_height h hj r.2
  have hfg : f = g := by
    refine Continuous.ext_on (s := {r : S | r.1 ∈ Ioo (contourBefore v a c.time)
      (contourAfter v a c.time)}) ?_ hf hg fun r hr => aperture_image h hj hp hc hr _
    rw [dense_iff_closure_eq, eq_univ_iff_forall]
    intro r
    have hr : r.1 ∈ closure (Ioo (contourBefore v a c.time) (contourAfter v a c.time)) := by
      rw [closure_Ioo h2.ne]; exact r.2
    rw [closure_subtype]
    refine closure_mono ?_ hr
    exact fun x hx => ⟨⟨x, Ioo_subset_Icc_self hx⟩, hx, rfl⟩
  have hv := P142.height_tips (a := a) h hj.2.1
  by_cases hpos : 0 < sideJump v a c.time
  · have e := congrFun hfg ⟨contourBefore v a c.time, left_mem_Icc.2 h2.le⟩
    simp only [f, g] at e
    rw [P149.occurrenceImage_positive_tip b h hj.1 _ ⟨hj.2.1, Or.inl rfl⟩, hv.1, low,
      min_eq_left (by unfold sideJump at hpos; linarith), sub_self] at e
    exact e.symm
  · have e := congrFun hfg ⟨contourAfter v a c.time, right_mem_Icc.2 h2.le⟩
    simp only [f, g] at e
    rw [P149.occurrenceImage_positive_tip b h hj.1 _ ⟨hj.2.1, Or.inr rfl⟩, hv.2, low,
      min_eq_right (by unfold sideJump at hpos; linarith), sub_self] at e
    exact e.symm

/-- Arbitrarily early positive times have a copy near the source label. -/
lemma early_tip (h : CornerRegular v) (a : Side) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) ≤ ε ∧ (t : ℝ≥0∞) < v.1 ∧ 1 < contourBefore v a t ∧
      contourBefore v a t ≤ 1 + ε := by
  have hE := P142.one_lt_end (a := a) h
  set r := min (1 + ε) ((1 + contourEnd v a) / 2)
  have hr1 : 1 < r := lt_min (by linarith) (by linarith)
  have hrE : r < contourEnd v a := (min_le_right _ _).trans_lt (by linarith)
  have hr' := hrE
  rw [P142.contourEnd_eq h.2.1] at hr'
  obtain ⟨t, ht, hb, ha, -⟩ := (P142.completed_canon h a).param P142.Wc_nonneg P142.Wc_summable
    ⟨hr1.le, hr'.le⟩
  rw [← P142.contourBefore_eq] at hb
  rw [← P142.contourAfter_eq] at ha
  have hi := P149.contourTime_of_between hb ha
  have hlt : (t : ℝ≥0∞) < v.1 := hi ▸ P149.contourTime_before_lifetime h hr1 hrE
  have ht0 : 0 < t := by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with e | e
    · subst e
      have hA := P142.A_zero (w := P142.Wc v a) (s := P142.ST v)
        (fun n => (P142.W_time (d := jumpDuration) (a := a) h.2.1 n).imp_right And.left)
      rw [P142.contourAfter_eq, hA] at ha
      linarith
    · exact e
  have hB := P142.one_add_le_B (s := P142.ST v) (P142.Wc_nonneg (v := v) (a := a)) t
  rw [← P142.contourBefore_eq] at hB
  have hrε : r ≤ 1 + ε := min_le_left _ _
  exact ⟨t, ht0, by linarith, hlt, (P149.positive_tip_bounds h a ht0 hlt).1, hb.trans hrε⟩

/-- The trunk starts at the image of the source label, on either side. -/
theorem trunk_zero {b : CriticalBranch} (h : CornerRegular (branchPath b))
    (hcont : ContourContinuous b) (hs : CompletedSimpleTrunk b) (a : Side) :
    b.exploration.geometry.trunk 0 =
      b.parent.point (toBool a) (sidePath (branchPath b) a 0) := by
  have hE := P142.one_lt_end (a := a) h
  have hlife : ((0 : ℝ≥0) : ℝ≥0∞) < (branchPath b).1 := by simpa using h.1
  choose t ht0 hte htl htB htE using fun n : ℕ =>
    early_tip h a (ε := 1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hz : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hmem : ∀ n, contourBefore (branchPath b) a (t n) ∈ Icc 0 (contourEnd (branchPath b) a) :=
    fun n => ⟨by linarith [htB n], by
      have := P149.positive_tip_bounds h a (ht0 n) (htl n); linarith [this.2.1, this.2.2]⟩
  have h1 : Tendsto (fun n => b.exploration.geometry.trunk (t n)) atTop
      (𝓝 (b.exploration.geometry.trunk 0)) := by
    have htt : Tendsto t atTop (𝓝 0) := by
      rw [← NNReal.tendsto_coe]
      exact squeeze_zero (fun n => (t n).2) hte hz
    have hc := (hs.1 0 ⟨le_rfl, zero_le⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨htt, Eventually.of_forall fun n =>
        ⟨zero_le, ((P142.lt_life h).1 (htl n)).le⟩⟩)
    rw [completedTrunk_before b 0 hlife] at hc
    refine hc.congr fun n => completedTrunk_before b _ (htl n)
  have h2 : Tendsto (fun n => b.exploration.geometry.trunk (t n)) atTop
      (𝓝 (occurrenceImage b (occ _ a 1 ⟨zero_le_one, hE.le⟩))) := by
    have hlim : Tendsto (fun n => (⟨contourBefore (branchPath b) a (t n), hmem n⟩ :
        Icc (0 : ℝ) (contourEnd (branchPath b) a))) atTop (𝓝 ⟨1, zero_le_one, hE.le⟩) := by
      rw [tendsto_subtype_rng]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hz.const_add 1) (fun n => (htB n).le) htE
    refine ((hcont a).tendsto _ |>.comp hlim).congr fun n => ?_
    exact P149.occurrenceImage_positive_tip b h (ht0 n) _ ⟨htl n, Or.inl rfl⟩
  rw [tendsto_nhds_unique h1 h2]
  simp [occurrenceImage, occ, contourHeight]

end CriticalFK.P228
