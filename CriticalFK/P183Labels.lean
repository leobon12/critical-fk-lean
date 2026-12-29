import CriticalFK.P183Contour

/-! D5.B: last-hit prefix choices on the completed contours, their common image,
and continuity of the label map on the completed state-height domain. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P183
open CriticalFK.S07 CriticalFK.S09

/-- Last hit of a level by a continuous function on an interval. -/
theorem exists_last_hit {f : ℝ → ℝ} {w v h : ℝ} (hwv : w ≤ v)
    (hf : ContinuousOn f (Icc w v)) (h1 : f w ≤ h) (h2 : h ≤ f v) :
    ∃ r ∈ Icc w v, f r = h ∧ ∀ s ∈ Icc r v, h ≤ f s := by
  have hK : IsCompact {r | r ∈ Icc w v ∧ f r ∈ Iic h} :=
    isCompact_Icc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      fun _ hr => hr.1
  obtain ⟨r, ⟨hr, hrh⟩, hmax⟩ := hK.exists_isGreatest ⟨w, left_mem_Icc.2 hwv, h1⟩
  have key : ∀ s ∈ Icc r v, f s ≤ h → s = r := fun s hs hsh =>
    le_antisymm (hmax ⟨⟨hr.1.trans hs.1, hs.2⟩, hsh⟩) hs.1
  obtain ⟨s, hs, hsh⟩ := intermediate_value_Icc hr.2
    (hf.mono (Icc_subset_Icc_left hr.1)) ⟨hrh, h2⟩
  have hfr : f r = h := by rw [← key s hs hsh.le]; exact hsh
  refine ⟨r, hr, hfr, fun s hs => ?_⟩
  by_contra hlt
  rw [key s hs (not_le.1 hlt).le, hfr] at hlt
  exact hlt le_rfl

section
variable {D : Type} {b : S07.Branch D}

theorem choices_nonempty (hb : LabelInput b) (a : Side) {u h : ℝ} (h0 : 0 ≤ u)
    (hu : u ≤ contourEnd (branchPath b) a) (hh : 0 ≤ h)
    (hh' : h ≤ contourHeight (branchPath b) a u) : (branchPrefixChoices b a u h).Nonempty := by
  obtain ⟨r, hr, h1, h2⟩ := exists_last_hit h0
    ((hb.2.2.2 a).1.mono (Icc_subset_Icc_right hu)) ((height_zero _ a).trans_le hh) hh'
  exact ⟨r, hr.1, hr.2, hu, h1, h2⟩

theorem sSup_mem_choices (hb : LabelInput b) (a : Side) {u h : ℝ}
    (hne : (branchPrefixChoices b a u h).Nonempty) :
    sSup (branchPrefixChoices b a u h) ∈ branchPrefixChoices b a u h := by
  obtain ⟨r, hr⟩ := hne
  have hbd : BddAbove (branchPrefixChoices b a u h) := ⟨u, fun s hs => hs.2.1⟩
  have hc : IsClosed {r | r ∈ Icc 0 u ∧ contourHeight (branchPath b) a r ∈ ({h} : Set ℝ)} :=
    ((hb.2.2.2 a).1.mono (Icc_subset_Icc_right hr.2.2.1)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  have hm := closure_minimal (fun s (hs : s ∈ branchPrefixChoices b a u h) =>
    (⟨⟨hs.1, hs.2.1⟩, hs.2.2.2.1⟩ : _ ∈ {r | r ∈ Icc 0 u ∧
      contourHeight (branchPath b) a r ∈ ({h} : Set ℝ)})) hc (csSup_mem_closure ⟨r, hr⟩ hbd)
  exact ⟨hm.1.1, hm.1.2, hr.2.2.1, hm.2, fun s hs =>
    hr.2.2.2.2 s ⟨(le_csSup hbd hr).trans hs.1, hs.2⟩⟩

theorem image_eq_of_choices (hb : LabelInput b) (a : Side) {u h r s : ℝ}
    (hr : r ∈ branchPrefixChoices b a u h) (hs : s ∈ branchPrefixChoices b a u h) :
    branchPoint b a r = branchPoint b a s := by
  have hr' : 0 ≤ r ∧ r ≤ contourEnd (branchPath b) a := ⟨hr.1, hr.2.1.trans hr.2.2.1⟩
  have hs' : 0 ≤ s ∧ s ≤ contourEnd (branchPath b) a := ⟨hs.1, hs.2.1.trans hs.2.2.1⟩
  rw [branchPoint, dite_eq_left hr', branchPoint, dite_eq_left hs', hb.2.1]
  refine Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, hr.2.2.2.1.trans hs.2.2.2.1.symm, ?_⟩)
  intro x hx
  refine hr.2.2.2.1.trans_le ?_
  rcases le_total r s with hrs | hrs
  · exact hr.2.2.2.2 x ⟨by simpa [hrs] using hx.1, hx.2.trans (max_le hr.2.1 hs.2.1)⟩
  · exact hs.2.2.2.2 x ⟨by simpa [hrs] using hx.1, hx.2.trans (max_le hr.2.1 hs.2.1)⟩

theorem point_eq_B (hb : LabelInput b) (a : Side) {u h r : ℝ}
    (hr : r ∈ branchPrefixChoices b a u h) : branchPoint b a r = S09.B b a u h :=
  image_eq_of_choices hb a hr (sSup_mem_choices hb a ⟨r, hr⟩)

theorem continuous_prefix (hb : LabelInput b) (a : Side) : Continuous (branchPrefixMap b a) := by
  refine continuous_iff_seqContinuous.2 fun p q hpq => ?_
  have hf := (hb.2.2.2 a).1
  set E := contourEnd (branchPath b) a
  set f := contourHeight (branchPath b) a
  have hch : ∀ p : BranchPrefixDomain b a, sSup (branchPrefixChoices b a p.val.1 p.val.2) ∈
      branchPrefixChoices b a p.val.1 p.val.2 := fun p => sSup_mem_choices hb a
    (choices_nonempty hb a p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  have hp1 : Tendsto (fun n => (p n).val.1) atTop (𝓝 q.val.1) :=
    ((continuous_fst.comp continuous_subtype_val).tendsto q).comp hpq
  have hp2 : Tendsto (fun n => (p n).val.2) atTop (𝓝 q.val.2) :=
    ((continuous_snd.comp continuous_subtype_val).tendsto q).comp hpq
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨r, hr, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq (s := Icc 0 E)
    (x := fun n => sSup (branchPrefixChoices b a (p (ns n)).val.1 (p (ns n)).val.2))
    fun n => ⟨(hch _).1, (hch _).2.1.trans (hch _).2.2.1⟩
  refine ⟨φ, ?_⟩
  set x : ℕ → ℝ := fun n => sSup (branchPrefixChoices b a (p (ns (φ n))).val.1 (p (ns (φ n))).val.2)
  have hx : ∀ n, x n ∈ branchPrefixChoices b a (p (ns (φ n))).val.1 (p (ns (φ n))).val.2 :=
    fun n => hch _
  have hxl : Tendsto x atTop (𝓝 r) := hlim
  have hxE : ∀ n, x n ∈ Icc 0 E := fun n => ⟨(hx n).1, (hx n).2.1.trans (hx n).2.2.1⟩
  have hs := hns.comp hφ.tendsto_atTop
  have hu := hp1.comp hs
  have hh := hp2.comp hs
  have hrq : r ∈ branchPrefixChoices b a q.val.1 q.val.2 := by
    have hru : r ≤ q.val.1 := le_of_tendsto_of_tendsto' hxl hu fun n => (hx n).2.1
    refine ⟨hr.1, hru, q.2.2.1, ?_, fun s hs => ?_⟩
    · have h1 : Tendsto (fun n => f (x n)) atTop (𝓝 (f r)) :=
        (hf r hr).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hxl, Eventually.of_forall hxE⟩)
      exact tendsto_nhds_unique h1 (hh.congr fun n => ((hx n).2.2.2.1).symm)
    · have h2 : Tendsto (fun n => max (x n) (min s (p (ns (φ n))).val.1)) atTop (𝓝 s) := by
        have := hxl.max ((tendsto_const_nhds (x := s)).min hu)
        rwa [min_eq_left hs.2, max_eq_right hs.1] at this
      have h3 : ∀ n, max (x n) (min s (p (ns (φ n))).val.1) ∈ Icc (x n) (p (ns (φ n))).val.1 :=
        fun n => ⟨le_max_left _ _, max_le (hx n).2.1 (min_le_right _ _)⟩
      have h4 : Tendsto (fun n => f (max (x n) (min s (p (ns (φ n))).val.1))) atTop (𝓝 (f s)) :=
        (hf s ⟨hr.1.trans hs.1, hs.2.trans q.2.2.1⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨h2, Eventually.of_forall fun n =>
            ⟨(hx n).1.trans (h3 n).1, (h3 n).2.trans (p (ns (φ n))).2.2.1⟩⟩)
      exact le_of_tendsto_of_tendsto' hh h4 fun n => (hx n).2.2.2.2 _ (h3 n)
  have h5 : Tendsto (fun n => branchPoint b a (x n)) atTop (𝓝 (branchPoint b a r)) :=
    ((hb.2.2.2 a).2 r hr).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hxl, Eventually.of_forall hxE⟩)
  rw [point_eq_B hb a hrq] at h5
  exact h5

theorem coordinate_mem (hb : LabelInput b) (a : Side) {t : ℝ≥0} (post : Bool)
    (ht : (t : ℝ≥0∞) < (branchPath b).1) :
    1 ≤ stateCoordinate (branchPath b) a t post ∧
      stateCoordinate (branchPath b) a t post < contourEnd (branchPath b) a := by
  have h1 := before_ge (branchPath b) a t
  have h2 := before_le_after (branchPath b) a t
  have h3 := after_lt_end hb.1.2.1 a ht
  have h4 := t.coe_nonneg
  cases post <;> simp only [stateCoordinate, Bool.false_eq_true, ite_true, ite_false] <;>
    constructor <;> linarith

theorem height_state (hb : LabelInput b) (a : Side) {t : ℝ≥0} (post : Bool)
    (ht : (t : ℝ≥0∞) < (branchPath b).1) (h0 : post = false → 0 < t) :
    contourHeight (branchPath b) a (stateCoordinate (branchPath b) a t post) =
      stateHeight (branchPath b) a t post := by
  cases post
  · simpa [stateCoordinate, stateHeight] using height_before hb.1 a (hb.2.2.2 a).1 (h0 rfl) ht
  · simpa [stateCoordinate, stateHeight] using height_after hb.1 a ht

/-- On the old boundary the image is the parent boundary point. -/
theorem point_le_one (hb : LabelInput b) (a : Side) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    branchPoint b a r = b.parent.point (toBool a) (contourHeight (branchPath b) a r) := by
  rw [branchPoint, dite_eq_left ⟨h0, h1.trans (one_lt_end hb.1 a).le⟩]
  simp [occurrenceImage, h1]

theorem point_state (hb : LabelInput b) (a : Side) {t : ℝ≥0} (post : Bool)
    (ht : (t : ℝ≥0∞) < (branchPath b).1) (h0 : post = false → 0 < t) :
    branchPoint b a (stateCoordinate (branchPath b) a t post) =
      b.exploration.geometry.trunk t := by
  rcases eq_or_ne t 0 with rfl | hne
  · cases post
    · exact absurd (h0 rfl) (lt_irrefl _)
    · have h1 : stateCoordinate (branchPath b) a 0 true = 1 := by
        simp [stateCoordinate, (no_duration_zero _ a).2]
      rw [h1, point_le_one hb a zero_le_one le_rfl, height_le_one _ a le_rfl, one_mul, hb.2.2.1 a]
  · have hm := coordinate_mem hb a post ht
    have hba := before_le_after (branchPath b) a t
    have hge := before_ge (branchPath b) a t
    have hpos : (0 : ℝ) < t := by exact_mod_cast pos_iff_ne_zero.2 hne
    have h1 : contourBefore (branchPath b) a t ≤ stateCoordinate (branchPath b) a t post ∧
        stateCoordinate (branchPath b) a t post ≤ contourAfter (branchPath b) a t ∧
        ¬ (contourBefore (branchPath b) a t < stateCoordinate (branchPath b) a t post ∧
          stateCoordinate (branchPath b) a t post < contourAfter (branchPath b) a t) := by
      cases post <;> simp [stateCoordinate, hba]
    rw [branchPoint, dite_eq_left ⟨zero_le_one.trans hm.1, hm.2.le⟩]
    unfold occurrenceImage
    simp only [time_eq _ a h1.1 h1.2.1, h1.2.2, ite_false, not_le.2 hm.2]
    rw [ite_eq_right (by linarith [h1.1])]

theorem point_end (hb : LabelInput b) (a : Side) :
    branchPoint b a (contourEnd (branchPath b) a) = b.parent.chart b.parent.target := by
  have h := one_lt_end hb.1 a
  rw [branchPoint, dite_eq_left ⟨by linarith, le_rfl⟩]
  simp [occurrenceImage, not_le.2 h]

theorem point_zero (hb : LabelInput b) (a : Side) :
    branchPoint b a 0 = b.parent.chart b.parent.target := by
  have h := one_lt_end hb.1 a
  rw [← point_end hb a, branchPoint, dite_eq_left ⟨le_rfl, by linarith⟩, branchPoint,
    dite_eq_left ⟨by linarith, le_rfl⟩, hb.2.1]
  exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩))

end

/-- D5.B with no hypothesis: everything used is contained in `LabelInput`. -/
theorem D5_B_of : S09.D5_B := by
  intro D b hb
  refine ⟨fun a p => ?_, continuous_prefix hb, fun a u h0 hu _ => ?_, fun a t post ht h0 => ?_,
    fun a h h0 hh => ?_⟩
  · have h := choices_nonempty hb a p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
    exact ⟨h, sSup_mem_choices hb a h, fun r hr => point_eq_B hb a hr⟩
  · rw [← point_zero hb a]
    exact (point_eq_B hb a ⟨le_rfl, h0, hu, height_zero _ a,
      fun s hs => height_nonneg hb.1 a hs.1⟩).symm
  · have hm := coordinate_mem hb a post ht
    rw [← point_state hb a post ht h0]
    refine (point_eq_B hb a ⟨zero_le_one.trans hm.1, le_rfl, hm.2.le,
      height_state hb a post ht h0, fun s hs => ?_⟩).symm
    rw [le_antisymm hs.2 hs.1, height_state hb a post ht h0]
  · have hp : 0 < sidePath (branchPath b) a 0 := sidePath_pos hb.1 a (by simpa using hb.1.1)
    have h1 : stateCoordinate (branchPath b) a 0 true = 1 := by
      simp [stateCoordinate, (no_duration_zero _ a).2]
    have hr0 : 0 ≤ h / sidePath (branchPath b) a 0 := div_nonneg h0 hp.le
    have hr1 : h / sidePath (branchPath b) a 0 ≤ 1 := (div_le_one hp).2 hh
    have hrh : contourHeight (branchPath b) a (h / sidePath (branchPath b) a 0) = h := by
      rw [height_le_one _ a hr1, div_mul_cancel₀ _ hp.ne']
    rw [Bstate, h1, ← point_eq_B hb a (r := h / sidePath (branchPath b) a 0)
      ⟨hr0, hr1, (one_lt_end hb.1 a).le, hrh, fun s hs => ?_⟩, point_le_one hb a hr0 hr1, hrh]
    rw [height_le_one _ a hs.2]
    exact (div_le_iff₀ hp).1 hs.1

end CriticalFK.P183
