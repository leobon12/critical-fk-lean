import CriticalFK.S01StatementsLocalLaws
import CriticalFK.P47LocalConvergence
import CriticalFK.P47Cylinder
import CriticalFK.P602Area
import MoT.S12NA

/-! P793, part 2: a fixed Lebesgue-null set has critical area 0 for the two-ended sphere. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P793
open S01 MoT.S03A2 MoT.Anc S49

theorem gff_null (hU : U2_5_NullSets) {N : Set ℂ} (hN : MeasurableSet N) (h0 : volume N = 0)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {z : ℂ} {r : ℝ} {Z : Ω → Fld (ballW z r)}
    (hZ : GFF P Z (fun _ => 0)) : ∀ᵐ ω ∂P, criticalChaos (Z ω) N = 0 := by
  by_cases hr : 0 < r
  · have hz := (MoT.S03S2.gff_iff_zb.1 hZ).2
    have he : P.map Z = diskLaw z r :=
      Lib.N25_2.map_eq_gffLaw_zero
        (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball) hz
    obtain ⟨K, hK, hKU, hKe⟩ := MoT.S12N.exhaust (Metric.isOpen_ball (x := z) (ε := r))
    have h (n : ℕ) : ∀ᵐ h ∂diskLaw z r, criticalChaos h (N ∩ K n) = 0 :=
      (hU.1 z r hr (K n) (hK n) (hKU n)).2 _ (hN.inter (hK n).measurableSet)
        inter_subset_right (measure_mono_null inter_subset_left h0)
    have h := ae_all_iff.2 h
    rw [← he] at h
    filter_upwards [ae_of_ae_map hz.measurable.aemeasurable h] with ω hω
    refine measure_mono_null (t := (⋃ n, N ∩ K n) ∪ (points (ballW z r))ᶜ) (fun x hx => ?_)
      (measure_union_null (measure_iUnion_null hω) (P47.criticalChaos_local (Z ω)).1)
    by_cases hxU : x ∈ Metric.ball z r
    · rw [← hKe] at hxU
      obtain ⟨n, hn⟩ := mem_iUnion.1 hxU
      exact Or.inl (mem_iUnion.2 ⟨n, hx, hn⟩)
    · exact Or.inr hxU
  · have he : points (ballW z r) = ∅ := Metric.ball_eq_empty.mpr (le_of_not_gt hr)
    exact ae_of_all _ fun ω => by
      rw [P47.measure_eq_zero_of_empty he (P47.criticalChaos_local (Z ω))]; rfl

/-- Fixed null sets are null for all fields which are locally free fields plus continuous functions. -/
theorem locGFF_null (hU : U2_5_NullSets) {U : Window} {P : Measure (Fld U)} (H : LocGFF U P)
    {N : Set ℂ} (hN : MeasurableSet N) (h0 : volume N = 0) :
    ∀ᵐ h ∂P, criticalChaos h N = 0 := by
  have hg := P47.criticalGood_locGFF P94.E2_1_proved H
  obtain ⟨z, r, hsub, hcover, hd⟩ := H
  have hb : ∀ n, ballW (z n) (r n) ≤ U := fun n => Metric.ball_subset_closedBall.trans (hsub n)
  have hn : ∀ n, ∀ᵐ h ∂P, criticalChaos (restrictField (ballW (z n) (r n)) h) N = 0 := by
    intro n
    have : LocallyCompactSpace (points (ballW (z n) (r n))) :=
      (ballW (z n) (r n)).isOpen.locallyCompactSpace
    have h := dom_event (A := points (ballW (z n) (r n))) (E := id)
      (Good := fun h => P47.CriticalGood h ∧ criticalChaos h N = 0)
      (ballW (z n) (r n)).isOpen.measurableSet subset_rfl subset_closure measurable_id
      (fun h u hu hh => ⟨P47.criticalGood_add hh.1 hu, by
        rw [P47.criticalChaos_eq (P47.sequenceLimit_add hh.1.1 hh.1.2.2 hu)]
        exact withDensity_absolutelyContinuous _ _ hh.2⟩)
      (fun Ω _ Q Z hZ => (P47.criticalGood_gff P94.E2_1_proved hZ).and (gff_null hU hN h0 hZ))
      (hd n)
    exact ae_of_ae_map (Lib.N2_3R.measurable_restrictField (hb n)).aemeasurable
      (h.mono fun _ hh => hh.2)
  filter_upwards [hg, ae_all_iff.2 hn] with h hh hn
  refine measure_mono_null (t := (⋃ n, N ∩ points (ballW (z n) (r n))) ∪ (points U)ᶜ)
    (fun x hx => ?_) (measure_union_null (measure_iUnion_null fun n => ?_)
      (P47.criticalChaos_local h).1)
  · by_cases hxU : x ∈ points U
    · obtain ⟨n, hn⟩ := mem_iUnion.1 (hcover hxU)
      exact Or.inl (mem_iUnion.2 ⟨n, hx, hn⟩)
    · exact Or.inr hxU
  · have h1 := hn n
    rwa [P47.criticalChaos_restrict (hb n) hh, Measure.restrict_apply hN] at h1

theorem twoEnded_null (hU : U2_5_NullSets) {N : Set ℂ} (hN : MeasurableSet N)
    (h0 : volume N = 0) : ∀ᵐ h ∂twoEnded, S41.area 2 h N = 0 := by
  have hm : MeasurableSet {h : CField | criticalChaos h N = 0} :=
    ((Measure.measurable_coe hN).comp (P53.measurable_criticalChaos deletedPlane))
      (measurableSet_singleton 0)
  simp only [S41.area, ite_true]
  refine (ae_map_iff P602.measurable_twoEndedAt.aemeasurable hm).2 ?_
  have hl : ∀ᵐ ω ∂shapeLaw, lateralCritical ω N = 0 := ae_of_ae_map
    ((P47.measurable_chargedCylinder 2).comp P47.measurable_lateralField).aemeasurable
    (locGFF_null hU (P47.charged_lateral_locGFF 2) hN h0)
  filter_upwards [(Measure.quasiMeasurePreserving_snd
    (μ := (2 : ℝ≥0∞) • (volume : Measure ℝ)) (ν := shapeLaw)).ae (P602.baseArea_eq.and hl)]
    with p hp
  have he := hp.1
  simp only [S41.area, ite_true] at he
  rw [twoEndedAt, F12.charged_shift, P53.criticalChaos_shift, he, Measure.smul_apply]
  have h0 : criticalCylinderMeasure p.2 N = 0 := withDensity_absolutelyContinuous _ _ hp.2
  rw [h0, smul_zero]

#print axioms twoEnded_null
end CriticalFK.P793
