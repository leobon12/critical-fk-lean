import CriticalFK.S09StatementsLabels

/-! Deterministic facts on the completed contours of `S07DefsContours`, with no
assumption on the total choice `jumpEnumeration`: its junk value gives durations zero. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P183
open CriticalFK.S07

theorem isJump_of_enum {v : CornerPath} {n : ℕ} {j : ℝ≥0 × Side}
    (h : jumpEnumeration v n = some j) : IsJump v j := by
  unfold jumpEnumeration at h
  split_ifs at h with he
  exact ((he.choose_spec.2 v).1 j).2 ⟨n, h⟩

theorem jumpDuration_pos (n : ℕ) : 0 < jumpDuration n := by
  unfold jumpDuration; positivity

theorem summable_jumpDuration : Summable jumpDuration := by
  unfold jumpDuration
  exact (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem before_bounds (v : CornerPath) (a : Side) (t : ℝ≥0) (n : ℕ) :
    0 ≤ durationBefore v a t n ∧ durationBefore v a t n ≤ jumpDuration n := by
  have := (jumpDuration_pos n).le
  unfold durationBefore; split_ifs <;> constructor <;> linarith

theorem at_bounds (v : CornerPath) (a : Side) (t : ℝ≥0) (n : ℕ) :
    0 ≤ durationAt v a t n ∧ durationAt v a t n ≤ jumpDuration n := by
  have := (jumpDuration_pos n).le
  unfold durationAt; split_ifs <;> constructor <;> linarith

theorem summable_before (v : CornerPath) (a : Side) (t : ℝ≥0) :
    Summable (durationBefore v a t) :=
  Summable.of_nonneg_of_le (fun n => (before_bounds v a t n).1)
    (fun n => (before_bounds v a t n).2) summable_jumpDuration

theorem summable_at (v : CornerPath) (a : Side) (t : ℝ≥0) :
    Summable (durationAt v a t) :=
  Summable.of_nonneg_of_le (fun n => (at_bounds v a t n).1)
    (fun n => (at_bounds v a t n).2) summable_jumpDuration

theorem add_le_before (v : CornerPath) (a : Side) {s t : ℝ≥0} (h : s < t) (n : ℕ) :
    durationBefore v a s n + durationAt v a s n ≤ durationBefore v a t n := by
  have hp := (jumpDuration_pos n).le
  unfold durationBefore durationAt
  rcases hj : jumpEnumeration v n with _ | ⟨r, b⟩
  · simp
  · by_cases hb : b = a
    · subst hb
      rcases lt_trichotomy r s with hr | hr | hr
      · simp [hr, hr.trans h, hr.ne]
      · subst hr; simp [h]
      · simp only [Option.some.injEq, exists_eq_left', Prod.mk.injEq, and_true, true_and,
          not_lt.2 hr.le, hr.ne', ite_false, zero_add]
        split_ifs <;> simp [hp]
    · simp [hb]

theorem add_le_end (v : CornerPath) (a : Side) (s : ℝ≥0) (n : ℕ) :
    durationBefore v a s n + durationAt v a s n ≤
      if ∃ j, jumpEnumeration v n = some j ∧ j.2 = a then jumpDuration n else 0 := by
  have hp := (jumpDuration_pos n).le
  unfold durationBefore durationAt
  rcases hj : jumpEnumeration v n with _ | ⟨r, b⟩
  · simp
  · by_cases hb : b = a
    · subst hb
      rcases lt_trichotomy r s with hr | hr | hr
      · simp [hr, hr.ne]
      · subst hr; simp
      · simp [not_lt.2 hr.le, hr.ne', hp]
    · simp [hb]

theorem before_ge (v : CornerPath) (a : Side) (t : ℝ≥0) : 1 + (t : ℝ) ≤ contourBefore v a t := by
  have : 0 ≤ ∑' n, durationBefore v a t n := tsum_nonneg (fun n => (before_bounds v a t n).1)
  unfold contourBefore; linarith

theorem before_le_after (v : CornerPath) (a : Side) (t : ℝ≥0) :
    contourBefore v a t ≤ contourAfter v a t := by
  have : 0 ≤ ∑' n, durationAt v a t n := tsum_nonneg (fun n => (at_bounds v a t n).1)
  unfold contourAfter; linarith

theorem after_lt_before (v : CornerPath) (a : Side) {s t : ℝ≥0} (h : s < t) :
    contourAfter v a s < contourBefore v a t := by
  have h1 := Summable.tsum_le_tsum (add_le_before v a h)
    ((summable_before v a s).add (summable_at v a s)) (summable_before v a t)
  rw [(summable_before v a s).tsum_add (summable_at v a s)] at h1
  have : (s : ℝ) < t := h
  unfold contourAfter contourBefore; linarith

theorem summable_end (v : CornerPath) (a : Side) : Summable (fun n =>
    if ∃ j, jumpEnumeration v n = some j ∧ j.2 = a then jumpDuration n else 0) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) summable_jumpDuration
  all_goals have := (jumpDuration_pos n).le
  all_goals split_ifs <;> linarith

theorem after_lt_end {v : CornerPath} (hv : v.1 < ⊤) (a : Side) {s : ℝ≥0}
    (h : (s : ℝ≥0∞) < v.1) : contourAfter v a s < contourEnd v a := by
  have h1 := Summable.tsum_le_tsum (add_le_end v a s)
    ((summable_before v a s).add (summable_at v a s)) (summable_end v a)
  rw [(summable_before v a s).tsum_add (summable_at v a s)] at h1
  have : (s : ℝ) < v.1.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hv.ne).2 h
  unfold contourAfter contourBefore contourEnd; linarith

theorem one_lt_end {v : CornerPath} (hv : CornerRegular v) (a : Side) : 1 < contourEnd v a := by
  have h := after_lt_end hv.2.1 a (s := 0) (by simpa using hv.1)
  have := before_ge v a 0
  have := before_le_after v a 0
  simp at *; linarith

theorem time_eq (v : CornerPath) (a : Side) {t : ℝ≥0} {u : ℝ}
    (h1 : contourBefore v a t ≤ u) (h2 : u ≤ contourAfter v a t) : contourTime v a u = t := by
  have : (⨅ r : {r : ℝ≥0 // u ≤ contourAfter v a r}, (r.val : ℝ≥0∞)) = t := by
    refine le_antisymm (iInf_le (fun r : {r : ℝ≥0 // u ≤ contourAfter v a r} =>
      (r.val : ℝ≥0∞)) ⟨t, h2⟩) ?_
    refine le_iInf fun r => ?_
    by_contra hr
    have hr' : r.val < t := by simpa using hr
    exact absurd (r.2.trans_lt ((after_lt_before v a hr').trans_le h1)) (lt_irrefl _)
  simp [contourTime, this]

theorem no_duration_zero (v : CornerPath) (a : Side) :
    contourBefore v a 0 = 1 ∧ contourAfter v a 0 = 1 := by
  have h1 : durationBefore v a 0 = fun _ => 0 := by
    funext n; simp [durationBefore]
  have h2 : durationAt v a 0 = fun _ => 0 := by
    funext n
    unfold durationAt
    split_ifs with h
    · exact absurd (isJump_of_enum h).1 (lt_irrefl _)
    · rfl
  have : contourBefore v a 0 = 1 := by simp [contourBefore, h1]
  exact ⟨this, by simp [contourAfter, h2, this]⟩

theorem height_le_one (v : CornerPath) (a : Side) {u : ℝ} (h : u ≤ 1) :
    contourHeight v a u = u * sidePath v a 0 := by simp [contourHeight, h]

theorem height_zero (v : CornerPath) (a : Side) : contourHeight v a 0 = 0 := by
  simp [contourHeight]

theorem height_end {v : CornerPath} (hv : CornerRegular v) (a : Side) :
    contourHeight v a (contourEnd v a) = 0 := by
  simp [contourHeight, not_le.2 (one_lt_end hv a)]

/-- The post copy has the post height. -/
theorem height_after {v : CornerPath} (hv : CornerRegular v) (a : Side) {t : ℝ≥0}
    (h : (t : ℝ≥0∞) < v.1) : contourHeight v a (contourAfter v a t) = sidePath v a t := by
  rcases eq_or_ne t 0 with rfl | h0
  · rw [(no_duration_zero v a).2, height_le_one v a le_rfl, one_mul]
  have hb := before_ge v a t
  have hba := before_le_after v a t
  have ht : (0 : ℝ) < t := by exact_mod_cast pos_iff_ne_zero.2 h0
  have h1 : ¬ contourAfter v a t ≤ 1 := by linarith
  rw [contourHeight, ite_eq_right h1, ite_eq_right (not_le.2 (after_lt_end hv.2.1 a h))]
  simp only [time_eq v a hba le_rfl]
  split_ifs with hc
  · rw [jumpInterpolation, div_self (sub_pos.2 hc.2.2).ne', sideJump]; ring
  · rfl

theorem sidePath_pos {v : CornerPath} (hv : CornerRegular v) (a : Side) {t : ℝ≥0}
    (h : (t : ℝ≥0∞) < v.1) : 0 < sidePath v a t := by
  have := hv.2.2.2.1 t h
  cases a
  · exact this.1
  · exact this.2

theorem sidePath_nonneg {v : CornerPath} (hv : CornerRegular v) (a : Side) (t : ℝ≥0) :
    0 ≤ sidePath v a t := by
  rcases lt_or_ge (t : ℝ≥0∞) v.1 with h | h
  · exact (sidePath_pos hv a h).le
  · rw [sidePath, hv.2.2.2.2.2.1 t h]; cases a <;> simp [coordinate]

/-- Durations just before a time exhaust the durations before it. -/
theorem tendsto_after (v : CornerPath) (a : Side) (t : ℝ≥0) :
    Tendsto (contourAfter v a) (𝓝[<] t) (𝓝 (contourBefore v a t)) := by
  have h1 : Tendsto (fun s => ∑' n, (durationBefore v a s n + durationAt v a s n)) (𝓝[<] t)
      (𝓝 (∑' n, durationBefore v a t n)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_jumpDuration.mul_left 2) ?_ ?_
    · intro n
      apply tendsto_const_nhds.congr'
      by_cases hj : ∃ j, jumpEnumeration v n = some j ∧ j.2 = a ∧ j.1 < t
      · obtain ⟨j, hj, hja, hjt⟩ := hj
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hjt)] with s hs
        have hs' : j.1 < s := hs
        have hne : j ≠ (s, a) := fun h => hs'.ne (congrArg Prod.fst h)
        simp [durationBefore, durationAt, hj, hja, hjt, hs', hne]
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have h := add_le_before v a (show s < t from hs) n
        have h0 : durationBefore v a t n = 0 := by rw [durationBefore, ite_eq_right hj]
        have := (before_bounds v a s n).1
        have := (at_bounds v a s n).1
        linarith
    · refine Eventually.of_forall fun s n => ?_
      have h1 := before_bounds v a s n
      have h2 := at_bounds v a s n
      rw [Real.norm_of_nonneg (by linarith [h1.1, h2.1])]
      linarith [h1.2, h2.2]
  have h2 : Tendsto (fun s : ℝ≥0 => 1 + (s : ℝ)) (𝓝[<] t) (𝓝 (1 + (t : ℝ))) :=
    ((continuous_const.add NNReal.continuous_coe).tendsto t).mono_left nhdsWithin_le_nhds
  refine (h2.add h1).congr fun s => ?_
  rw [(summable_before v a s).tsum_add (summable_at v a s), contourAfter, contourBefore]
  ring

theorem tendsto_sideLeft (v : CornerPath) (a : Side) (t : ℝ≥0) :
    Tendsto (sidePath v a) (𝓝[<] t) (𝓝 (sideLeft v a t)) := by
  by_cases hb : (𝓝[<] t) = ⊥
  · rw [hb]; exact tendsto_bot
  obtain ⟨l, hl⟩ := v.2.2.tendsto_nhdsLT t
  have h : Tendsto (sidePath v a) (𝓝[<] t) (𝓝 (coordinate a l)) := by
    cases a
    · exact (continuous_fst.tendsto l).comp hl
    · exact (continuous_snd.tendsto l).comp hl
  have : (𝓝[<] t).NeBot := ⟨hb⟩
  rwa [sideLeft, leftLim_eq_of_tendsto h]

theorem sideLeft_nonneg {v : CornerPath} (hv : CornerRegular v) (a : Side) (t : ℝ≥0) :
    0 ≤ sideLeft v a t := by
  by_cases hb : (𝓝[<] t) = ⊥
  · rw [sideLeft, leftLim_eq_of_eq_bot _ hb]; exact sidePath_nonneg hv a t
  · have : (𝓝[<] t).NeBot := ⟨hb⟩
    exact ge_of_tendsto' (tendsto_sideLeft v a t) (sidePath_nonneg hv a)

theorem height_nonneg {v : CornerPath} (hv : CornerRegular v) (a : Side) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ contourHeight v a u := by
  unfold contourHeight
  dsimp only
  split_ifs with h1 h2 h3
  · exact mul_nonneg hu (sidePath_nonneg hv a 0)
  · exact le_rfl
  · set t := contourTime v a u
    have hd := sub_pos.2 h3.2.2
    set x := (u - contourBefore v a t) / (contourAfter v a t - contourBefore v a t)
    have hx0 : 0 ≤ x := div_nonneg (sub_nonneg.2 h3.1) hd.le
    have hx1 : x ≤ 1 := (div_le_one hd).2 (by linarith [h3.2.1])
    have e : jumpInterpolation v a t u = (1 - x) * sideLeft v a t + x * sidePath v a t := by
      rw [jumpInterpolation, sideJump]; ring
    rw [e]
    exact add_nonneg (mul_nonneg (by linarith) (sideLeft_nonneg hv a t))
      (mul_nonneg hx0 (sidePath_nonneg hv a t))
  · exact sidePath_nonneg hv a _

/-- The pre copy has the pre height; only continuity of the contour is used. -/
theorem height_before {v : CornerPath} (hv : CornerRegular v) (a : Side)
    (hc : ContinuousOn (contourHeight v a) (Icc 0 (contourEnd v a))) {t : ℝ≥0}
    (h0 : 0 < t) (h : (t : ℝ≥0∞) < v.1) :
    contourHeight v a (contourBefore v a t) = sideLeft v a t := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
  have hm : ∀ s : ℝ≥0, (s : ℝ≥0∞) < v.1 → 0 ≤ contourBefore v a s ∧
      contourAfter v a s ≤ contourEnd v a := fun s hs =>
    ⟨by have := before_ge v a s; have := s.coe_nonneg; linarith, (after_lt_end hv.2.1 a hs).le⟩
  have hlt : ∀ᶠ s : ℝ≥0 in 𝓝[<] t, (s : ℝ≥0∞) < v.1 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact lt_trans (by exact_mod_cast hs) h
  have hb := hm t h
  have h1 : Tendsto (contourAfter v a) (𝓝[<] t)
      (𝓝[Icc 0 (contourEnd v a)] (contourBefore v a t)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_after v a t, hlt.mono fun s hs =>
      ⟨(hm s hs).1.trans (before_le_after v a s), (hm s hs).2⟩⟩
  have h2 := (hc _ ⟨hb.1, (before_le_after v a t).trans hb.2⟩).tendsto.comp h1
  exact tendsto_nhds_unique (h2.congr' (hlt.mono fun s hs => height_after hv a hs))
    (tendsto_sideLeft v a t)

end CriticalFK.P183
