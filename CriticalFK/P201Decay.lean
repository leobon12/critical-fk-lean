import CriticalFK.P201Core
import CriticalFK.P201Sweep
import CriticalFK.P201Half

/-! P201: the area of the active cells of the sweep decays geometrically in expectation. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint CriticalFK.S10
open scoped Classical ENNReal

namespace CriticalFK.P201
open AreaHalf

variable {U : Window} {c : ℝ}

/-- The two labels next to `c`. -/
def Side (c : ℝ) : Set ℝ := {(c - 1) * heightGap, (c + 1) * heightGap}

theorem side_act {s : ℝ} (h : s ∈ Side c) : s ∈ Act0 c := by
  have hg := gap_pos
  rcases h with rfl | h
  · constructor <;> intro h <;> nlinarith
  · rw [mem_singleton_iff] at h
    subst h
    constructor <;> intro h <;> nlinarith

theorem mid_act : c * heightGap ∈ Act0 c := by
  have hg := gap_pos
  constructor <;> intro h <;> nlinarith

theorem fillA_label {h : Fld U} {A : Fld U → Layer} {z : ℂ}
    (hz : z ∈ SW U (Act0 c) (fun _ => True) (recA U (Act0 c) (HH heightGap heightGap) A h)) :
    (fillL U (Act0 c) (recA U (Act0 c) (HH heightGap heightGap) A h)).label
        (ix (SW U (Act0 c) (fun _ => True) (recA U (Act0 c) (HH heightGap heightGap) A h)) z) =
      if (A h).label (ix (off U (A h)) z) ∈ Act0 c then
        (FF U (Act0 c) (HH heightGap heightGap) (ix (off U (A h)) z) (A h) h).label
          (ix (off (cel (off U (A h)) (ix (off U (A h)) z))
            (FF U (Act0 c) (HH heightGap heightGap) (ix (off U (A h)) z) (A h) h)) z)
      else (A h).label (ix (off U (A h)) z) := fill_label hz

/-- A label next to `c` is made only from the label `c`. -/
theorem ar_side (h : Fld U) (A : Fld U → Layer)
    (hG : GR U (Act0 c) (recA U (Act0 c) (HH heightGap heightGap) A h))
    (hC : ∀ n, CellGood U (Act0 c) heightGap heightGap n (A h)
      (FF U (Act0 c) (HH heightGap heightGap) n (A h) h)) :
    ar U (Side c) (fillA U (Act0 c) (HH heightGap heightGap) A h) ≤ ar U {c * heightGap} (A h) := by
  have hg := gap_pos
  refine measure_mono ?_
  rintro z ⟨h1, h2⟩
  have h1' : z ∈ off U (fillL U (Act0 c) (recA U (Act0 c) (HH heightGap heightGap) A h)) := h1
  have h2' : (fillL U (Act0 c) (recA U (Act0 c) (HH heightGap heightGap) A h)).label
    (ix (off U (fillL U (Act0 c) (recA U (Act0 c) (HH heightGap heightGap) A h))) z) ∈ Side c := h2
  rw [off_fill hG] at h1' h2'
  have hz : z ∈ off U (A h) := h1'.1
  rw [fillA_label h1'] at h2'
  refine ⟨hz, ?_⟩
  by_cases h3 : (A h).label (ix (off U (A h)) z) ∈ Act0 c
  · rw [ite_eq_left h3] at h2'
    have hs : SelAt U (Act0 c) (A h) (ix (off U (A h)) z) := ⟨(ix_spec hz).1, h3⟩
    have hzO : z ∈ off (cel (off U (A h)) (ix (off U (A h)) z))
        (FF U (Act0 c) (HH heightGap heightGap) (ix (off U (A h)) z) (A h) h) :=
      ⟨mem_cel_ix hz, h1'.2 ⟨trivial, h3⟩⟩
    have h4 := (hC _ hs).2 _ (ix_spec hzO).1
    have h5 : (FF U (Act0 c) (HH heightGap heightGap) (ix (off U (A h)) z) (A h) h).label
      (ix (off (cel (off U (A h)) (ix (off U (A h)) z))
        (FF U (Act0 c) (HH heightGap heightGap) (ix (off U (A h)) z) (A h) h)) z) ∈ Side c := h2'
    show (A h).label _ = c * heightGap
    rcases h4 with h4 | h4 <;> rw [h4] at h5 <;> rcases h5 with h5 | h5
    · linarith
    · exact absurd (show (A h).label (ix (off U (A h)) z) = (c + 2) * heightGap by
        rw [mem_singleton_iff] at h5; linarith) h3.2
    · exact absurd (show (A h).label (ix (off U (A h)) z) = (c - 2) * heightGap by linarith) h3.1
    · rw [mem_singleton_iff] at h5; linarith
  · rw [ite_eq_right h3] at h2'
    exact absurd (side_act h2') h3

/-- One term of the area of the new cells with label `c`. -/
def term (U : Window) (c : ℝ) (n : ℕ) (a : Layer) (T : Fld U) : ℝ≥0∞ :=
  if SelAt U (Side c) a n then
    ar (cel (off U a) n) {c * heightGap} (FF U (Act0 c) (HH heightGap heightGap) n a T) else 0

theorem ar_mid (h : Fld U) (A : Fld U → Layer)
    (hG : GR U (Act0 c) (recA U (Act0 c) (HH heightGap heightGap) A h))
    (hC : ∀ n, CellGood U (Act0 c) heightGap heightGap n (A h)
      (FF U (Act0 c) (HH heightGap heightGap) n (A h) h)) :
    ar U {c * heightGap} (fillA U (Act0 c) (HH heightGap heightGap) A h) ≤ ∑' n, term U c n (A h) h := by
  have hg := gap_pos
  refine (measure_mono (t := ⋃ n, {z | SelAt U (Side c) (A h) n ∧
    z ∈ off (cel (off U (A h)) n) (FF U (Act0 c) (HH heightGap heightGap) n (A h) h) ∧
    (FF U (Act0 c) (HH heightGap heightGap) n (A h) h).label
      (ix (off (cel (off U (A h)) n) (FF U (Act0 c) (HH heightGap heightGap) n (A h) h)) z) ∈
        ({c * heightGap} : Set ℝ)}) ?_).trans
      ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n => ?_))
  · rintro z ⟨h1, h2⟩
    have h1' : z ∈ off U (fillL U (Act0 c) (recA U (Act0 c) (HH heightGap heightGap) A h)) := h1
    have h2' : (fillL U (Act0 c) (recA U (Act0 c) (HH heightGap heightGap) A h)).label
      (ix (off U (fillL U (Act0 c) (recA U (Act0 c) (HH heightGap heightGap) A h))) z) = c * heightGap := h2
    rw [off_fill hG] at h1' h2'
    have hz : z ∈ off U (A h) := h1'.1
    rw [fillA_label h1'] at h2'
    refine mem_iUnion.2 ⟨ix (off U (A h)) z, ?_⟩
    by_cases h3 : (A h).label (ix (off U (A h)) z) ∈ Act0 c
    · rw [ite_eq_left h3] at h2'
      have hs : SelAt U (Act0 c) (A h) (ix (off U (A h)) z) := ⟨(ix_spec hz).1, h3⟩
      have hzO : z ∈ off (cel (off U (A h)) (ix (off U (A h)) z))
          (FF U (Act0 c) (HH heightGap heightGap) (ix (off U (A h)) z) (A h) h) :=
        ⟨mem_cel_ix hz, h1'.2 ⟨trivial, h3⟩⟩
      have h4 := (hC _ hs).2 _ (ix_spec hzO).1
      have h5 : (FF U (Act0 c) (HH heightGap heightGap) (ix (off U (A h)) z) (A h) h).label
        (ix (off (cel (off U (A h)) (ix (off U (A h)) z))
          (FF U (Act0 c) (HH heightGap heightGap) (ix (off U (A h)) z) (A h) h)) z) = c * heightGap := h2'
      refine ⟨⟨hs.1, ?_⟩, hzO, h5⟩
      rcases h4 with h4 | h4 <;> rw [h4] at h5
      · right; rw [mem_singleton_iff]; linarith
      · left; linarith
    · rw [ite_eq_right h3] at h2'
      exact absurd (by rw [h2']; exact mid_act) h3
  · unfold term
    by_cases hs : SelAt U (Side c) (A h) n
    · rw [ite_eq_left hs]
      exact measure_mono fun z hz => hz.2
    · rw [ite_eq_right hs]
      refine (measure_mono_null (t := ∅) (fun z hz => absurd hz.1 hs) measure_empty).le

theorem meas_term (h1 : TV) (n : ℕ) : Measurable fun q : Layer × Fld U => term U c n q.1 q.2 := by
  have hA : MeasurableSet (Act0 c) :=
    (measurableSet_singleton _).compl.inter (measurableSet_singleton _).compl
  have hS : MeasurableSet (Side c) := (measurableSet_singleton _).insert _
  have m1 : Measurable fun q : Layer × Fld U => cel (off U q.1) n :=
    ((meas_cel n).comp meas_offU).comp measurable_fst
  exact Measurable.ite (measurable_fst (meas_selAt hS n))
    (meas_ar (measurableSet_singleton _) m1 (meas_FF hA (filler h1 U gap_pos gap_pos (by linarith)) n))
    measurable_const

/-- **The label `c` comes back on at most half of the area.** -/
theorem ar_half (h1 : TV) (hU : IsJordanWindow U) {S : Set ℝ} (hS : S.Finite)
    {A : Fld U → Layer} (hA : IsRev U (gffLaw U fun _ => c * heightGap) S A) :
    2 * ∫⁻ h, ar U {c * heightGap} (fillA U (Act0 c) (HH heightGap heightGap) A h)
        ∂gffLaw U (fun _ => c * heightGap) ≤
      ∫⁻ h, ar U (Side c) (A h) ∂gffLaw U (fun _ => c * heightGap) := by
  have hg := gap_pos
  set P := gffLaw U (fun _ => c * heightGap)
  have hP : IsProbabilityMeasure P := gff_prob hU.2 _
  have mAct : MeasurableSet (Act0 c) :=
    (measurableSet_singleton _).compl.inter (measurableSet_singleton _).compl
  have mSide : MeasurableSet (Side c) := (measurableSet_singleton _).insert _
  have hH := filler h1 U hg hg (by linarith)
  obtain ⟨B0, hB0⟩ := hS.isBounded.exists_norm_le
  have hb : ∀ s ∈ S, |s| ≤ |B0| := fun s hs => (hB0 s hs).trans (le_abs_self _)
  obtain ⟨K, hK, hj, hch⟩ := exists_kernel hU.2 measurable_id hA.meas
    (presc_layer hU.2 (abs_nonneg B0)) (hA.idt (abs_nonneg B0) hb)
  have hC := ae_cellGood hU.2 (abs_nonneg B0) hb hS.measurableSet mAct hH hA
  have hle : ∫⁻ h, ar U {c * heightGap} (fillA U (Act0 c) (HH heightGap heightGap) A h) ∂P ≤
      ∑' n, ∫⁻ h, term U c n (A h) h ∂P := by
    have mt : ∀ n, AEMeasurable (fun h => term U c n (A h) h) P := fun n =>
      ((meas_term h1 n).comp (hA.meas.prodMk measurable_id)).aemeasurable
    rw [← lintegral_tsum mt]
    refine lintegral_mono_ae ?_
    filter_upwards [hA.reg, hC] with h h2 h3
    exact ar_mid h A ⟨h2, fun n hn hs => (h3 n ⟨hn, hs⟩).1⟩ h3
  have hterm : ∀ n, 2 * ∫⁻ h, term U c n (A h) h ∂P ≤
      ∫⁻ a, (if SelAt U (Side c) a n then volume (cel (off U a) n : Set ℂ) else 0) ∂P.map A := by
    intro n
    have e1 : ∫⁻ h, term U c n (A h) h ∂P = ∫⁻ a, ∫⁻ T, term U c n a T ∂K a ∂P.map A := by
      rw [← Measure.lintegral_compProd (meas_term h1 n), ← hj,
        lintegral_map (meas_term h1 n) (hA.meas.prodMk measurable_id)]
      rfl
    have mK : Measurable fun a => ∫⁻ T, term U c n a T ∂K a := (meas_term h1 n).lintegral_kernel_prod_right'
    rw [e1, ← lintegral_const_mul _ mK]
    refine lintegral_mono_ae ?_
    filter_upwards [hch, ae_val hU.2 hS.measurableSet hA] with a h2 h3
    by_cases hs : SelAt U (Side c) a n
    · obtain ⟨h4, h5⟩ := cell_dirichlet hU.2 h3.1 hs.1
      have h6 := tv_rev h5 (hH.map _ h4 h5 (a.label n))
      have h7 := fibre_cell hU.2 h2 (hb _ (h3.2 n hs.1)) rfl
      have hVU : cel (off U a) n ≤ U := (cel_le _ _).trans (off_le _ _)
      have h8 := half_area h5 hg h6 (gff_prob h5 _)
      have hsA : SelAt U (Act0 c) a n := ⟨hs.1, side_act hs.2⟩
      have e2 : ∀ T, term U c n a T = ar (cel (off U a) n) {c * heightGap}
          (HH heightGap heightGap (cel (off U a) n) (a.label n) (restrictField (cel (off U a) n) T)) := by
        intro T
        rw [term, ite_eq_left hs, FF, ite_eq_left hsA]
      simp only [e2]
      rw [ite_eq_left hs, ← lintegral_map (f := fun g => ar (cel (off U a) n) {c * heightGap}
        (HH heightGap heightGap (cel (off U a) n) (a.label n) g))
        (meas_ar (measurableSet_singleton _) measurable_const h6.meas) (res_meas hVU), h7]
      rcases hs.2 with h9 | h9
      · rw [show c * heightGap = a.label n + heightGap by rw [h9]; ring]
        exact h8.1.le
      · have h9' : a.label n = (c + 1) * heightGap := h9
        rw [show c * heightGap = a.label n - heightGap by rw [h9']; ring]
        exact h8.2.le
    · have e2 : ∀ T, term U c n a T = 0 := fun T => ite_eq_right hs
      simp only [e2]
      simp
  have hsum : ∀ a : Layer, ∑' n, (if SelAt U (Side c) a n then volume (cel (off U a) n : Set ℂ) else 0) ≤
      ar U (Side c) a := by
    intro a
    have e : ∀ n, (if SelAt U (Side c) a n then volume (cel (off U a) n : Set ℂ) else 0) =
        volume (if SelAt U (Side c) a n then (cel (off U a) n : Set ℂ) else ∅) := fun n => by
      split_ifs <;> simp
    simp only [e]
    rw [← measure_iUnion]
    · refine measure_mono (iUnion_subset fun n z hz => ?_)
      by_cases hs : SelAt U (Side c) a n
      · rw [ite_eq_left hs] at hz
        obtain ⟨h2, h3, -⟩ := mem_cel.1 hz
        exact ⟨h2, by rw [h3]; exact hs.2⟩
      · rw [ite_eq_right hs] at hz; exact absurd hz (notMem_empty z)
    · intro n m hnm
      show Disjoint (if SelAt U (Side c) a n then (cel (off U a) n : Set ℂ) else ∅)
        (if SelAt U (Side c) a m then (cel (off U a) m : Set ℂ) else ∅)
      split_ifs
      · rw [disjoint_left]; intro z h2 h3
        exact hnm ((mem_cel.1 h2).2.1.symm.trans (mem_cel.1 h3).2.1)
      all_goals simp
    · intro n; split_ifs
      · exact (cel (off U a) n).isOpen.measurableSet
      · exact MeasurableSet.empty
  have mvol : ∀ n, Measurable fun a : Layer =>
      (if SelAt U (Side c) a n then volume (cel (off U a) n : Set ℂ) else 0) := fun n => by
    refine Measurable.ite (meas_selAt mSide n) ?_ measurable_const
    have h2 : MeasurableSet {q : Layer × ℂ | q.2 ∈ cel (off U q.1) n} :=
      meas_mem3 (((meas_cel n).comp meas_offU).comp measurable_fst) measurable_snd
    exact measurable_measure_prodMk_left (ν := (volume : Measure ℂ)) h2
  calc 2 * ∫⁻ h, ar U {c * heightGap} (fillA U (Act0 c) (HH heightGap heightGap) A h) ∂P
      ≤ 2 * ∑' n, ∫⁻ h, term U c n (A h) h ∂P := by gcongr
    _ = ∑' n, 2 * ∫⁻ h, term U c n (A h) h ∂P := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' n, ∫⁻ a, (if SelAt U (Side c) a n then volume (cel (off U a) n : Set ℂ) else 0) ∂P.map A :=
        ENNReal.tsum_le_tsum hterm
    _ = ∫⁻ a, ∑' n, (if SelAt U (Side c) a n then volume (cel (off U a) n : Set ℂ) else 0) ∂P.map A :=
        (lintegral_tsum fun n => (mvol n).aemeasurable).symm
    _ ≤ ∫⁻ a, ar U (Side c) a ∂P.map A := lintegral_mono hsum
    _ = ∫⁻ h, ar U (Side c) (A h) ∂P :=
        lintegral_map (meas_ar mSide measurable_const measurable_id) hA.meas

end CriticalFK.P201
