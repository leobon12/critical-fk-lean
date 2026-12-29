import CriticalFK.P626PlanDefs
import CriticalFK.P626ChartOrder

/-! P723 (1): agreement off a contact set under one common density and under one
common change of coordinates; stability of the conditional comparison under
continuous additions. The contact set need not be measurable. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P723
open S49 ST3 P626

/-- The contact set may be enlarged to a measurable one. -/
theorem contact_measurable {μ ν : Measure ℂ} (h : ContactAgreement μ ν) :
    ∃ C, MeasurableSet C ∧ μ C = 0 ∧ μ.restrict Cᶜ = ν.restrict Cᶜ := by
  obtain ⟨C, h0, he⟩ := h
  have hs : (toMeasurable μ C)ᶜ ⊆ Cᶜ := compl_subset_compl.2 (subset_toMeasurable _ _)
  refine ⟨toMeasurable μ C, measurableSet_toMeasurable _ _, by rwa [measure_toMeasurable], ?_⟩
  rw [← Measure.restrict_restrict_of_subset hs, he, Measure.restrict_restrict_of_subset hs]

theorem contact_density {μ ν : Measure ℂ} (h : ContactAgreement μ ν) (f : ℂ → ℝ≥0∞) :
    ContactAgreement (μ.withDensity f) (ν.withDensity f) := by
  obtain ⟨C, hC, h0, he⟩ := contact_measurable h
  refine ⟨C, withDensity_absolutelyContinuous _ _ h0, ?_⟩
  rw [restrict_withDensity hC.compl, restrict_withDensity hC.compl, he]

theorem contact_map {μ ν : Measure ℂ} (h : ContactAgreement μ ν) {f g : ℂ → ℂ}
    (hf : Measurable f) (hg : Measurable g) (hgf : ∀ z, g (f z) = z) :
    ContactAgreement (μ.map f) (ν.map f) := by
  obtain ⟨C, hC, h0, he⟩ := contact_measurable h
  have hp : f ⁻¹' (g ⁻¹' C) = C := by ext z; simp [hgf]
  refine ⟨g ⁻¹' C, by rwa [Measure.map_apply hf (hg hC), hp], ?_⟩
  rw [Measure.restrict_map hf (hg hC).compl, Measure.restrict_map hf (hg hC).compl,
    preimage_compl, hp, he]

theorem regularLength_add {r : ℝ} (hr : r < 1) {h : Fld (ringWin r)} (H : RegularLength h)
    {w : ℂ → ℝ} (hw : ContinuousOn w (ring r ∪ S04.boundaryCircle)) :
    RegularLength (h + regular (ringWin r) w) := by
  obtain ⟨hg, he⟩ := boundaryGood_add hr H.1 hw
  have hc := circleLength_weight H.2.2.2 (hw.mono subset_union_right)
  unfold RegularLength perim
  rw [he]
  exact ⟨hg, hc.2.1, hc.2.2.1, hc.2.2.2⟩

theorem regularLength_add_iff {r : ℝ} (hr : r < 1) {h : Fld (ringWin r)}
    {w : ℂ → ℝ} (hw : ContinuousOn w (ring r ∪ S04.boundaryCircle)) :
    RegularLength (h + regular (ringWin r) w) ↔ RegularLength h := by
  refine ⟨fun H => ?_, fun H => regularLength_add hr H hw⟩
  have hh := regularLength_add hr H hw.neg
  change RegularLength (h + regular (ringWin r) w +
    regular (ringWin r) (fun z => -w z)) at hh
  have hwU : ContinuousOn w (points (ringWin r)) := by
    rw [P625.points_ring]
    exact hw.mono subset_union_left
  rwa [S03S2.reg_neg (S03S2.loc_cont hwU), add_neg_cancel_right] at hh

/-- A continuous addition in physical coordinates leaves the conditional
comparison true: both measures get the same positive density. -/
theorem diskContacts_add {h : PField} {L : Loop} (hs : L.IsSimple)
    (hsub : L.trace ⊆ pt '' points pWin) {w : ℂ → ℝ} (hw : ContinuousOn w (points pWin))
    (H : DiskContacts h L) : DiskContacts (h + regular pWin w) L := by
  intro p r a b ha hb n hn hreg hgood
  have hK : flat L.trace ⊆ points pWin := by
    intro z hz
    obtain ⟨y, hy, he⟩ := hsub hz
    exact OnePoint.coe_injective he ▸ hy
  have hr := (radius_mem n).2
  have ca : Conf a (ringWin (radius n)) pWin := ringChart_conf_collar ha inter_subset_left hn
  have cb : Conf b pWin pWin := ringChart_conf hb (disk_inside_subset hs hsub)
  have hsubr : ring (radius n) ∪ S04.boundaryCircle ⊆ ring r ∪ S04.boundaryCircle :=
    union_subset_union_left _ fun z hz => ⟨hn.trans_lt hz.1, hz.2⟩
  have ka := ha.cont.mono hsubr
  have ma : MapsTo a S04.boundaryCircle (points pWin) := fun z hz =>
    hK (ha.edge ▸ mem_image_of_mem a hz)
  have mb : MapsTo b S04.boundaryCircle (points pWin) := fun z hz =>
    hK (hb.edge ▸ mem_image_of_mem b hz)
  have wa : ContinuousOn (fun z => w (a z)) (ring (radius n) ∪ S04.boundaryCircle) := by
    refine hw.comp ka ?_
    rintro z (hz | hz)
    · exact ca.maps (P625.points_ring _ ▸ hz)
    · exact ma hz
  have wb : ContinuousOn (fun z => w (b z)) (ring 0 ∪ S04.boundaryCircle) := by
    refine hw.comp hb.cont ?_
    rintro z (hz | hz)
    · exact cb.maps (P625.points_ring _ ▸ hz)
    · exact mb hz
  rw [S03S2.chg_add 2 cb h hw, regularLength_add_iff zero_lt_one wb] at hreg
  rw [S03S2.chg_add 2 ca h hw, boundaryGood_add_iff hr wa] at hgood
  rw [chart_length_add zero_lt_one cb hb.cont mb hreg.1 hw,
    chart_length_add hr ca ka ma hgood hw]
  exact contact_density (H p r a b ha hb n hn hreg hgood) _

end CriticalFK.P723
