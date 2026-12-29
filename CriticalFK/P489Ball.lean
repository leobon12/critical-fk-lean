import CriticalFK.P489Aper
import CriticalFK.P484View
import CriticalFK.P184Swallow

/-! P489: the trunk stays in the closed disc. On an interval of times without jumps the lowest point is linked
to an older or a later boundary point, by the rule that no two times are linked. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P489
open S07 S09 S48

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω}

theorem trunk_continuous {β : CriticalBranch} (h : CompletedSimpleTrunk β) (ht : β.exploration.lifetime ≠ ⊤) :
    Continuous (completedTrunk β) := by
  set T' := β.exploration.lifetime.toNNReal
  have hT : (T' : ℝ≥0∞) = β.exploration.lifetime := ENNReal.coe_toNNReal ht
  have e : completedTrunk β = fun t => completedTrunk β (min t T') := by
    funext t
    rcases le_total t T' with h1 | h1
    · rw [min_eq_left h1]
    · rw [min_eq_right h1, completedTrunk_after β T' hT.ge,
        completedTrunk_after β t (by rw [← hT]; exact_mod_cast h1)]
  rw [e]
  exact h.1.comp_continuous (by fun_prop) fun t => ⟨zero_le, min_le_right _ _⟩

theorem root_circle {y : LoopDisk} (h : RegularDisk y) : y.1.2 ∈ S04.boundaryCircle := mem_sphere_zero_iff_norm.1 h.1

theorem label_ball {y : LoopDisk} (h : RegularDisk y) (t : ℝ) : y.label t ∈ Metric.closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 (le_of_eq (P91.label_mem _ (root_circle h) t))

/-- The image of a jump disk lies in the closed disc. -/
theorem image_ball (h : StepGeometry (T.step ω)) (hk : ∀ j, RegularDisk (T.disk (T.shift j ω))) {n : ℕ}
    {c : S05.PinchDisk S05.D} (hc : T.piece ω n = some c) {x : ℝ} (hx : x ∈ Icc 0 c.perimeter) :
    c.image x ∈ Metric.closedBall (0 : ℂ) 1 := by
  obtain ⟨h1, -, -, h2, -⟩ := h.2.2.2.2.2.2.2.2.2.1 n c hc
  have := h2 (x / c.perimeter) ⟨div_nonneg hx.1 h1.le, (div_le_one h1).2 hx.2⟩
  rw [div_mul_cancel₀ _ h1.ne'] at this
  rw [← this]
  exact P484.map_mapsTo h (by rw [hc]; rfl) (label_ball (hk n) _)

theorem point_occ {β : CriticalBranch} {a : Side} {r : ℝ} (h : 0 ≤ r ∧ r ≤ contourEnd (branchPath β) a) :
    branchPoint β a r = occurrenceImage β ⟨(a, r), h⟩ := by rw [branchPoint, dite_eq_left h]

/-- Every coordinate behind the start belongs to a time. -/
theorem exists_time {v : CornerPath} (hv : CornerRegular v) {a : Side} {u : ℝ} (h1 : 1 ≤ u) (h2 : u < contourEnd v a) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) < v.1 ∧ contourBefore v a t ≤ u ∧ u ≤ contourAfter v a t := by
  have h3 := h2
  rw [P142.contourEnd_eq hv.2.1] at h3
  obtain ⟨t, ht, k1, k2, -⟩ := (P142.completed_canon hv a).param P142.Wc_nonneg P142.Wc_summable ⟨h1, h3.le⟩
  refine ⟨t, (P142.lt_life hv).2 (lt_of_le_of_ne ht ?_), by rwa [P142.contourBefore_eq], by rwa [P142.contourAfter_eq]⟩
  rintro rfl; linarith

section link
variable (h : StepGeometry (T.step ω)) (hk : ∀ j, RegularDisk (T.disk (T.shift j ω)))
include h

theorem parent_ball (a : Side) (q : ℝ) : (T.branch ω).parent.point (S07.toBool a) q ∈ Metric.closedBall (0 : ℂ) 1 := by
  obtain ⟨x, hx, h1, -⟩ := h.2.1
  change (T.branch ω).parent = _ at h1
  rw [h1]
  exact mem_closedBall_zero_iff.2 (le_of_eq (P91.label_mem _ (mem_sphere_zero_iff_norm.1 hx) _))

theorem target_ball : (T.branch ω).parent.chart (T.branch ω).parent.target ∈ Metric.closedBall (0 : ℂ) 1 := by
  obtain ⟨x, hx, h1, -⟩ := h.2.1
  change (T.branch ω).parent = _ at h1
  rw [h1]
  exact Metric.sphere_subset_closedBall hx

include hk
/-- A time without jump which is linked to another coordinate lies in the closed disc. -/
theorem link_ball {a : Side} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < (T.path ω).1)
    (h0 : contourBefore (T.path ω) a t = contourAfter (T.path ω) a t)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < contourEnd (T.path ω) a) (hne : r ≠ contourAfter (T.path ω) a t)
    (e : contourHeight (T.path ω) a r = contourHeight (T.path ω) a (contourAfter (T.path ω) a t))
    (hl : ∀ q ∈ Icc (min (contourAfter (T.path ω) a t) r) (max (contourAfter (T.path ω) a t) r),
      contourHeight (T.path ω) a (contourAfter (T.path ω) a t) ≤ contourHeight (T.path ω) a q) :
    (T.branch ω).exploration.geometry.trunk t ∈ Metric.closedBall (0 : ℂ) 1 := by
  have hb : LabelInput (T.branch ω) := h.2.2.1
  have hP : Polarity (T.path ω) := h.2.2.2.1
  set v := T.path ω
  have hm := P183.coordinate_mem hb a true ht
  simp only [stateCoordinate, ite_true] at hm
  change 1 ≤ contourAfter v a t ∧ contourAfter v a t < contourEnd v a at hm
  let u : S07.Occurrence v := ⟨(a, contourAfter v a t), by linarith [hm.1], hm.2.le⟩
  let u' : S07.Occurrence v := ⟨(a, r), hr0, hr1.le⟩
  have hd : DirectLink v u u' := ⟨rfl, e.symm, hl⟩
  have hc : branchPoint (T.branch ω) a (contourAfter v a t) = branchPoint (T.branch ω) a r := by
    have := (hb.2.1 u u').2 (Relation.EqvGen.rel _ _ (Or.inl hd))
    exact (point_occ u.2).trans (this.trans (point_occ u'.2).symm)
  have hs := P183.point_state hb a true ht (by simp)
  simp only [stateCoordinate, ite_true] at hs
  rw [← hs]
  change branchPoint (T.branch ω) a (contourAfter v a t) ∈ _
  rw [hc]
  rcases le_or_gt r 1 with h1 | h1
  · rw [P183.point_le_one hb a hr0 h1]; exact parent_ball h a _
  obtain ⟨τ, k3, k2, k1⟩ := exists_time hb.1 (a := a) h1.le hr1
  have k4 := P142.one_lt_end (a := a) hb.1
  rcases lt_or_eq_of_le k2 with k5 | k5
  · rcases lt_or_eq_of_le k1 with k6 | k6
    · obtain ⟨n, c, hpc, c1, c2⟩ := exists_piece h (P184.isJump_of_duration (k5.trans k6))
      obtain ⟨a', -, hJ⟩ := exists_isJ h hpc
      obtain rfl : a' = a := by
        have := hJ.side.trans c2
        cases a <;> cases a' <;> first | rfl | exact absurd this (by simp [S07.toBool])
      subst c1
      obtain ⟨s, hs, rfl⟩ := crd_surj hb hJ ⟨k2, k1⟩
      rw [aperture_point hb hJ hs]
      have hp := hJ.jordan.1
      refine image_ball h hk hpc ?_
      split_ifs <;> constructor <;> nlinarith [hs.1, hs.2]
    · refine absurd (hP.1 a t τ ⟨u, u', rfl, rfl, ⟨ht, .inr rfl⟩, ⟨k3, .inr k6⟩, hd⟩) ?_
      rintro rfl; exact hne k6
  · refine absurd (hP.1 a t τ ⟨u, u', rfl, rfl, ⟨ht, .inr rfl⟩, ⟨k3, .inl k5.symm⟩, hd⟩) ?_
    rintro rfl; exact hne (k5.symm.trans h0)

/-- Every interval of times contains a time whose trunk point lies in the closed disc. -/
theorem trunk_dense {s₁ s₂ : ℝ≥0} (h12 : s₁ < s₂) (ht : (s₂ : ℝ≥0∞) < (T.path ω).1) :
    ∃ m ∈ Icc s₁ s₂, (T.branch ω).exploration.geometry.trunk m ∈ Metric.closedBall (0 : ℂ) 1 := by
  have hb : LabelInput (T.branch ω) := h.2.2.1
  have hle : ∀ {m : ℝ≥0}, m ≤ s₂ → (m : ℝ≥0∞) < (T.path ω).1 := fun hm => lt_of_le_of_lt (by exact_mod_cast hm) ht
  by_cases hj : ∃ m ∈ Icc s₁ s₂, IsJump (T.path ω) (m, .left)
  · obtain ⟨m, hm, hj⟩ := hj
    obtain ⟨n, c, hc, c1, c2⟩ := exists_piece h hj
    obtain ⟨a', -, hJ⟩ := exists_isJ h hc
    refine ⟨m, hm, ?_⟩
    rw [← c1, (trunk_jump hb hJ).1]
    exact image_ball h hk hc ⟨le_rfl, hJ.jordan.1.le⟩
  push Not at hj
  set v := T.path ω
  have hv : CornerRegular v := hb.1
  have flat : ∀ m ∈ Icc s₁ s₂, contourBefore v .left m = contourAfter v .left m := fun m hm => by
    by_contra hne
    exact hj m hm (P184.isJump_of_duration (lt_of_le_of_ne (P183.before_le_after v .left m) hne))
  have hf : ContinuousOn (contourHeight v .left) (Icc 0 (contourEnd v .left)) := (hb.2.2.2 .left).1
  have g1 := P183.before_ge v .left s₁
  have g2 := P183.before_le_after v .left s₁
  have g3 := P183.after_lt_before v .left h12
  have g4 := P183.before_le_after v .left s₂
  have g5 := P183.after_lt_end hv.2.1 .left ht
  have g6 := s₁.coe_nonneg
  obtain ⟨q, hq, hmin⟩ := (isCompact_Icc (a := contourAfter v .left s₁) (b := contourAfter v .left s₂)).exists_isMinOn
    ⟨_, left_mem_Icc.2 (by linarith)⟩ (hf.mono (Icc_subset_Icc (by linarith) g5.le))
  obtain ⟨m, m1, m2, m3⟩ := exists_time hv (a := .left) (u := q) (by linarith [hq.1]) (hq.2.trans_lt g5)
  have hm : m ∈ Icc s₁ s₂ := by
    constructor
    · by_contra hlt; rw [not_le] at hlt
      linarith [P183.after_lt_before v .left hlt, hq.1]
    · by_contra hlt; rw [not_le] at hlt
      linarith [P183.after_lt_before v .left hlt, hq.2]
  obtain rfl : q = contourAfter v .left m := le_antisymm m3 (flat m hm ▸ m2)
  refine ⟨m, hm, ?_⟩
  have hmin : ∀ r ∈ Icc (contourAfter v .left s₁) (contourAfter v .left s₂),
      contourHeight v .left (contourAfter v .left m) ≤ contourHeight v .left r := fun r hr => hmin hr
  have hpos : 0 < contourHeight v .left (contourAfter v .left m) := by
    rw [P183.height_after hv .left m1]; exact P183.sidePath_pos hv .left m1
  rcases lt_or_eq_of_le hq.2 with h3 | h3
  · obtain ⟨r, hr, r1, r2⟩ := P184.exists_first_hit g5.le (hf.mono (Icc_subset_Icc (by linarith) le_rfl))
      (hmin _ (right_mem_Icc.2 (by linarith))) (by rw [P183.height_end hv]; exact hpos.le)
    refine link_ball h hk m1 (flat m hm) (by linarith [hr.1]) (lt_of_le_of_ne hr.2 ?_) (by linarith [hr.1] : _ ≠ _) r1 ?_
    · rintro rfl; rw [P183.height_end hv] at r1; linarith
    · intro p hp
      rw [min_eq_left (by linarith [hr.1]), max_eq_right (by linarith [hr.1])] at hp
      rcases le_total p (contourAfter v .left s₂) with h4 | h4
      · exact hmin p ⟨hq.1.trans hp.1, h4⟩
      · exact r2 p ⟨h4, hp.2⟩
  · obtain ⟨r, hr, r1, r2⟩ := P183.exists_last_hit (w := 0) (v := contourAfter v .left s₁) (by linarith)
      (hf.mono (Icc_subset_Icc le_rfl (by linarith))) ((P183.height_zero v .left).trans_le hpos.le) (hmin _ (left_mem_Icc.2 (by linarith)))
    refine link_ball h hk m1 (flat m hm) hr.1 (by linarith [hr.2]) (by linarith [hr.2] : _ ≠ _) r1 ?_
    intro p hp
    rw [min_eq_right (by linarith [hr.2]), max_eq_left (by linarith [hr.2])] at hp
    rcases le_total p (contourAfter v .left s₁) with h4 | h4
    · exact r2 p ⟨hp.1, h4⟩
    · exact hmin p ⟨h4, by linarith [hp.2]⟩

/-- **The trunk stays in the closed disc.** -/
theorem trunk_ball (t : ℝ≥0) : completedTrunk (T.branch ω) t ∈ Metric.closedBall (0 : ℂ) 1 := by
  have hb : LabelInput (T.branch ω) := h.2.2.1
  rcases lt_or_ge (t : ℝ≥0∞) (T.path ω).1 with ht | ht
  · have hc := trunk_continuous h.2.2.2.2.1 hb.1.2.1.ne
    by_contra hcon
    have ho : IsOpen {t | completedTrunk (T.branch ω) t ∉ Metric.closedBall (0 : ℂ) 1} :=
      (Metric.isClosed_closedBall.preimage hc).isOpen_compl
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Icc_subset (a := t)).1 (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hcon))
    obtain ⟨s, s1, s2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
    have s1 : t < s := by exact_mod_cast s1
    obtain ⟨m, hm, hm'⟩ := trunk_dense h hk (lt_min s1 hu) (lt_of_le_of_lt (by exact_mod_cast min_le_left s u) s2)
    refine hsub ⟨hm.1, hm.2.trans (min_le_right _ _)⟩ ?_
    rwa [completedTrunk_before (T.branch ω) m (lt_of_le_of_lt (by exact_mod_cast hm.2.trans (min_le_left _ _)) s2)]
  · rw [completedTrunk_after (T.branch ω) t ht]; exact target_ball h

end link

end CriticalFK.P489
