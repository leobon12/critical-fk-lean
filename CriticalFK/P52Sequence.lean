import CriticalFK.P52DensityWeyl
import CriticalFK.P52Rate
import CriticalFK.P47LocalConvergence

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P52
open S01 MoT.S03A2 MoT.Anc

def scaledMeasure {U : Window} (ε : ℝ) (h : Fld U) : Measure ℂ :=
  densityMeasure U (fun z => slowScale ε * additiveDensity h ε z)

def positiveMeasure {U : Window} (ε : ℝ) (h : Fld U) : Measure ℂ :=
  densityMeasure U (positiveDensity h ε (slowScale ε))

theorem measurable_scaledMeasure (U : Window) (ε : ℝ) :
    Measurable (scaledMeasure ε : Fld U → Measure ℂ) :=
  measurable_densityMeasure U ((measurable_additiveDensity U ε).const_mul _)

theorem measurable_positiveMeasure (U : Window) (ε : ℝ) :
    Measurable (positiveMeasure ε : Fld U → Measure ℂ) :=
  measurable_densityMeasure U (measurable_positiveDensity U ε _)

def CircleSequenceGood {U : Window} (a : ℕ → ℝ) (h : Fld U) : Prop :=
  Lib.N76_1Fin.CircleGood h ∧ CircleCeiling h ∧ P47.CriticalGood h ∧
    Vg (points U) (fun n => scaledMeasure (a n) h) 0 ∧
    Vg (points U) (fun n => positiveMeasure (a n) h) (criticalChaos h)

theorem circleSequenceGood_add {U : Window} {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝[>] 0)) {h : Fld U} (H : CircleSequenceGood a h)
    {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) :
    CircleSequenceGood a (h + regular U u) := by
  have hp := P53.circleGood_patch H.1
  have hl := density_locFin hp ha (slowScale ∘ a)
  have hw : ContinuousOn (fun z => Real.exp (2 * u z)) (points U) := (hu.const_mul 2).rexp
  refine ⟨circleGood_add H.1 hu, circleCeiling_add hp H.2.1 hu,
    P47.criticalGood_add H.2.2.1 hu, ?_, ?_⟩
  · have ht := H.2.2.2.1.weyl U.isOpen hw (fun _ => Real.exp_nonneg _) hl.1
      (scaled_additive_near hp hu ha (slowScale ∘ a) (fun n => slowScale_nonneg _))
    simpa only [withDensity_zero_left, scaledMeasure, Function.comp_def, points] using ht
  · rw [P47.criticalChaos_eq (P47.sequenceLimit_add H.2.2.1.1 H.2.2.1.2.2 hu)]
    exact H.2.2.2.2.weyl U.isOpen hw (fun _ => Real.exp_nonneg _) hl.2
      (positive_near hp H.2.1 hu ha (slowScale_tendsto.comp ha))

theorem disk_exists_circleSequenceGood (H : L2_2) (HC : U2_1_Ceiling)
    (z : ℂ) {r : ℝ} (hr : 0 < r) {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝[>] 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ h ∂diskLaw z r, CircleSequenceGood (a ∘ ns) h := by
  letI := disk_probability z hr
  obtain ⟨F, hFc, hFt, hF⟩ := QLE.Xa.exists_family (diskWindow z r).isOpen
  haveI : Countable F := hFc.to_subtype
  let X (i : F ⊕ F) (n : ℕ) (h : Fld (diskWindow z r)) : ℝ :=
    match i with
    | .inl f => derivativePair h (a n) f.1
    | .inr f => slowScale (a n) * additivePair h (a n) f.1
  let Y (i : F ⊕ F) (h : Fld (diskWindow z r)) : ℝ :=
    match i with
    | .inl f => ∫ z, f.1 z ∂criticalChaos h
    | .inr _ => 0
  have ht (i : F ⊕ F) : TendstoInMeasure (diskLaw z r) (X i) atTop (Y i) := by
    cases i with
    | inl f => exact (((diskLimits H z hr).2.2.2.1
        ⟨f.1, (hFt _ f.2).1⟩ (hFt _ f.2).2).2.2).comp ha
    | inr f => exact (disk_scaled_additive H z hr
        ⟨f.1, (hFt _ f.2).1⟩ (hFt _ f.2).2).comp ha
  obtain ⟨ns, hns, hn⟩ := LQGMetric.DFGPS.T12.exists_subseq_ae_tendsto_all ht
  refine ⟨ns, hns, ?_⟩
  have ha' : Tendsto (a ∘ ns) atTop (𝓝[>] 0) := ha.comp hns.tendsto_atTop
  filter_upwards [hn, P53.disk_circleGood z hr, disk_circleCeiling HC z hr,
    P47.criticalGood_gff (diskStatement H) (P47.disk_gff z r)] with h hn hg hc hh
  have hp := P53.circleGood_patch hg
  have hl := density_locFin hp ha' (slowScale ∘ (a ∘ ns))
  refine ⟨hg, hc, hh, ?_, ?_⟩
  · apply hF _ 0 hl.1 (by simp) (by simp)
    intro f hf
    have he (n : ℕ) := scaled_additive_integral h (a (ns n)) (slowScale (a (ns n)))
      (slowScale_nonneg _) ⟨f, (hFt f hf).1⟩ (hFt f hf).2
    change Tendsto (fun n => ∫ z, f z ∂densityMeasure (diskWindow z r)
      (fun w => slowScale (a (ns n)) * additiveDensity h (a (ns n)) w)) atTop (𝓝 _)
    simp only [ContinuousMap.coe_mk] at he
    simp_rw [he, integral_zero_measure]
    exact hn (.inr ⟨f, hf⟩)
  · apply hF _ _ hl.2 (P47.criticalChaos_local h).1
      (fun K hKU hK => (P47.criticalChaos_local h).2 K hK hKU)
    intro f hf
    have he := shifted_positive_integral hp hc ha' (slowScale_tendsto.comp ha')
      ⟨f, (hFt f hf).1⟩ (hFt f hf).2
    have ht := (hn (.inl ⟨f, hf⟩)).add (hn (.inr ⟨f, hf⟩))
    simp only [X, Y, add_zero] at ht
    exact ht.congr' (he.mono fun n hn => hn.symm)

theorem circleSequenceGood_dom {z : ℂ} {r : ℝ} {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝[>] 0))
    (hg : ∀ᵐ h ∂diskLaw z r, CircleSequenceGood a h)
    {P : Measure (Fld (ballW z r))} (H : DomGFF (ballW z r) P) :
    ∀ᵐ h ∂P, CircleSequenceGood a h := by
  haveI : LocallyCompactSpace (points (ballW z r)) := (ballW z r).isOpen.locallyCompactSpace
  have hbase : ∀ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω)
      (Z : Ω → Fld (ballW z r)), GFF Q Z (fun _ => 0) →
        ∀ᵐ ω ∂Q, CircleSequenceGood a (Z ω) := by
    intro Ω _ Q Z hZ
    have hz := (MoT.S03S2.gff_iff_zb.1 hZ).2
    have he : Q.map Z = diskLaw z r := Lib.N25_2.map_eq_gffLaw_zero
      (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball) hz
    rw [← he] at hg
    exact ae_of_ae_map hz.measurable.aemeasurable hg
  exact dom_event (A := points (ballW z r)) (E := id) (Good := CircleSequenceGood a)
    (ballW z r).isOpen.measurableSet subset_rfl subset_closure measurable_id
    (fun h u hu hh => circleSequenceGood_add ha hh hu) hbase H

#print axioms disk_exists_circleSequenceGood
end CriticalFK.P52
