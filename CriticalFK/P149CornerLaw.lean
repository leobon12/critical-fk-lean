import CriticalFK.P149CornerLocal
import CriticalFK.F04CornerLifetime
import CriticalFK.F04RawUniqueness
import CriticalFK.S07StatementsLifetime

/-! The selected corner law has the strong path regularity used by the
completed contour. This closes the bridge from F04's construction. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P149
open S07

theorem cornerRegular_of_local {v : CornerPath}
    (hpos : 0 < v.1) (hfin : v.1 < ⊤) (hcorner : F04.ApproachesCorner v)
    (hpre : ∀ t : ℝ≥0, (t : ℝ≥0∞) < v.1 → v.2.val t ∈ F04.positiveQuadrant)
    (hpost : ∀ t : ℝ≥0, v.1 ≤ (t : ℝ≥0∞) → v.2.val t = 0)
    (hlocal : ∀ t : ℝ≥0, (t : ℝ≥0∞) < v.1 →
      sideLeft v .left t ≠ 0 ∧ sideLeft v .right t ≠ 0 ∧
        (sideJump v .left t = 0 ∨ sideJump v .right t = 0)) : CornerRegular v := by
  have hcoe : (v.1.toNNReal : ℝ≥0∞) = v.1 := ENNReal.coe_toNNReal hfin.ne
  have hTpos : 0 < v.1.toNNReal := ENNReal.toNNReal_pos hpos.ne' hfin.ne
  have hside (a : Side) (t : ℝ≥0) (ht : (t : ℝ≥0∞) < v.1) :
      0 < sidePath v a t := by
    cases a
    · exact (hpre t ht).1
    · exact (hpre t ht).2
  have hzero (a : Side) (t : ℝ≥0) (ht : v.1 ≤ (t : ℝ≥0∞)) :
      sidePath v a t = 0 := by
    unfold sidePath
    rw [hpost t ht]
    cases a <;> rfl
  have hleft (a : Side) : sideLeft v a v.1.toNNReal = 0 := by
    have : (𝓝[<] v.1.toNNReal).NeBot := P143.leftNeBot hTpos
    apply leftLim_eq_of_tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcorner ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hside a t (by simpa only [hcoe] using ENNReal.coe_lt_coe.2 ht)).le
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hh := hpre t (by simpa only [hcoe] using ENNReal.coe_lt_coe.2 ht)
      cases a
      · exact le_add_of_nonneg_right hh.2.le
      · exact le_add_of_nonneg_left hh.1.le
  refine ⟨hpos, hfin, hcorner, hpre, ?_, hpost, ?_⟩
  · intro a t ht htT
    have hn : sideLeft v a t ≠ 0 := by
      cases a
      · exact (hlocal t htT).1
      · exact (hlocal t htT).2.1
    apply lt_of_le_of_ne _ hn.symm
    apply P143.le_leftLim_of (P142.cadlag_side v a) ht
    intro r hr
    exact (hside a r ((ENNReal.coe_lt_coe.2 hr.2).trans htT)).le
  · intro t
    by_cases ht : (t : ℝ≥0∞) < v.1
    · exact (hlocal t ht).2.2
    have htT : v.1.toNNReal ≤ t := ENNReal.coe_le_coe.1
      (by simpa only [hcoe] using le_of_not_gt ht)
    have hall (a : Side) : sideJump v a t = 0 := by
      unfold sideJump
      rw [hzero a t (le_of_not_gt ht)]
      suffices sideLeft v a t = 0 by rw [this, sub_self]
      rcases htT.eq_or_lt with rfl | htT
      · exact hleft a
      · have : (𝓝[<] t).NeBot := P143.leftNeBot (hTpos.trans htT)
        apply leftLim_eq_of_tendsto
        apply tendsto_const_nhds.congr'
        filter_upwards [Ioo_mem_nhdsLT htT] with r hr
        exact (hzero a r (by simpa only [hcoe] using
          ENNReal.coe_le_coe.2 hr.1.le)).symm
    exact Or.inl (hall .left)

theorem cornerTransform_regular {P : Measure RawPath} (hP : IsRawCauchyLaw P)
    {Q : Measure CornerPath} {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant)
    (hQ : IsCornerTransform P z Q) (hcorner : ∀ᵐ v ∂Q, F04.ApproachesCorner v) :
    ∀ᵐ v ∂Q, CornerRegular v := by
  filter_upwards [hQ.2.2.1, hcorner, corner_local_regular hP hz hQ] with v hv hc hl
  exact cornerRegular_of_local hv.2.1 hv.2.2.1 hc hv.2.2.2.1 hv.2.2.2.2 hl

theorem RawCauchy_exists_unique_of : S07.RawCauchy_exists_unique := by
  obtain ⟨P, hP⟩ := F04.raw_cauchy_exists
  exact ⟨P, hP, fun Q hQ => F04.raw_cauchy_unique hQ hP⟩

theorem CornerLifetime_for_raw_of : S07.CornerLifetime_for_raw := by
  intro P hP z hz
  obtain ⟨Q, hQ, hc, hm⟩ := F04.corner_lifetime_for_raw hP hz
  exact ⟨Q, hQ, cornerTransform_regular hP hz hQ hc, hm,
    fun R hR => cornerTransform_unique hR hQ⟩

theorem L5_1_of : S07.L5_1 := by
  have hex := F04.raw_cauchy_exists
  have hP : IsRawCauchyLaw rawCauchyLaw := by
    simp only [rawCauchyLaw, dif_pos hex]
    exact hex.choose_spec
  refine ⟨hP, fun z hz => ?_⟩
  obtain ⟨Q, hQ, hr, hm, hu⟩ := CornerLifetime_for_raw_of rawCauchyLaw hP z hz
  have he : ∃ R : Measure CornerPath, IsCornerTransform rawCauchyLaw z R := ⟨Q, hQ⟩
  have hchosen : IsCornerTransform rawCauchyLaw z (cornerLaw z) := by
    simp only [cornerLaw, dif_pos he]
    exact he.choose_spec
  rw [hu _ hchosen]
  exact ⟨hQ, hr, hm⟩

end CriticalFK.P149
