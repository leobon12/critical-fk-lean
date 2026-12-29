import CriticalFK.P143Transfer
import CriticalFK.P143Contour
import CriticalFK.S07StatementsLifetime

/-! U6.birthAttachments, geometry: each coordinate of the corner path goes below its
initial value immediately. Used of L5.1: the raw law and the corner transform. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P228
open S07 P143 F04 F04.Jumps

/-- The path of side a takes values below its initial value at arbitrarily early times. -/
def DipsAtStart (v : CornerPath) : Prop :=
  ∀ a, ∀ T : ℝ≥0, 0 < T → ∃ t < T, sidePath v a t < sidePath v a 0

theorem ae_dips (h1 : L5_1) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    ∀ᵐ v ∂cornerLaw z, DipsAtStart v := by
  obtain ⟨hP, hL⟩ := h1
  obtain ⟨hQ, hreg, _⟩ := hL z hz
  obtain ⟨μ, hμ, hpair⟩ := raw_pair hP
  have := hμ.prob
  have h0 : ∀ᵐ w ∂rawCauchyLaw, ¬ (Loc (leftPath w).val 0 ∨ Loc (rightPath w).val 0) := by
    have hl : ∀ᵐ w ∂μ, ¬ Loc w.val 0 := by
      filter_upwards [dip_zero hμ] with w b
      rintro ⟨h, hv, hr⟩
      have hh : h = w.val 0 := by
        rcases hv with hv | hv
        · exact hv.symm
        · rw [← hv, P143.leftLim_zero]
      subst hh
      rcases hr with ⟨s, hs, _⟩ | hr
      · exact absurd hs (not_lt.2 zero_le)
      · exact b hr
    filter_upwards [hpair.quasiMeasurePreserving.ae
        (Measure.quasiMeasurePreserving_fst.ae hl),
      hpair.quasiMeasurePreserving.ae
        (Measure.quasiMeasurePreserving_snd.ae hl)] with w h1 h2 h
    exact h.elim h1 h2
  have h1 : ∀ᵐ v ∂cornerLaw z, ∀ i : ℕ, (TopologicalSpace.denseSeq ℝ≥0 i : ℝ≥0∞) < v.1 →
      v.2 ∉ {w : CadlagPath | 0 < TopologicalSpace.denseSeq ℝ≥0 i ∧
        (Loc (leftPath w).val 0 ∨ Loc (rightPath w).val 0)} := by
    refine ae_all_iff.2 fun i => transfer hQ (fun ν _ => ?_) ?_ _ ?_
    · exact (MeasurableSet.inter (.const _) ((meas_loc measurable_leftPath measurable_const).union
        (meas_loc measurable_rightPath measurable_const))).nullMeasurableSet
    · filter_upwards [h0] with w hw h using hw h.2
    · rintro w w' c h ⟨hy, hb⟩
      refine ⟨hy, hb.imp (Sh.loc (c := c.1) (fun r hr => ?_) (leftPath w).property hy)
        (Sh.loc (c := c.2) (fun r hr => ?_) (rightPath w).property hy)⟩
      · change (w'.val r).1 = c.1 + (w.val r).1; rw [h r hr]; rfl
      · change (w'.val r).2 = c.2 + (w.val r).2; rw [h r hr]; rfl
  filter_upwards [h1, hreg] with v hv hr a T hT
  by_contra hn
  push Not at hn
  obtain ⟨r, r1, r2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr.1
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.2 (ENNReal.coe_lt_coe.1 (by simpa using r1) : (0 : ℝ≥0) < r))
  refine hv i ((ENNReal.coe_lt_coe.2 hi.2).trans r2) ⟨hi.1, ?_⟩
  cases a
  · exact .inl ⟨_, .inl rfl, .inr ⟨T, hT, fun q hq => hn q hq.2⟩⟩
  · exact .inr ⟨_, .inl rfl, .inr ⟨T, hT, fun q hq => hn q hq.2⟩⟩

end CriticalFK.P228
