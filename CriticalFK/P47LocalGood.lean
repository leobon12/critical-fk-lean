import CriticalFK.P47Shift

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P47
open S01 MoT.S03A2 MoT.Anc

theorem measure_eq_zero_of_empty {U : Window} (hU : points U = ∅)
    {μ : Measure ℂ} (H : LocalMeasure U μ) : μ = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  simpa only [hU, compl_empty] using H.1

theorem critical_empty {U : Window} (hU : points U = ∅) (h : Fld U) :
    ChaosSequenceLimit chaosSubsequence h (criticalChaos h) ∧
      GoodChaos U (criticalChaos h) := by
  have he := measure_eq_zero_of_empty hU (criticalChaos_local h)
  have hn : ∀ n, normalizedChaos (nearParameter (chaosSubsequence n)) h = 0 :=
    fun n => measure_eq_zero_of_empty hU (normalizedChaos_local (nearParameter_mem _).2 h)
  refine ⟨⟨criticalChaos_local h, ?_⟩, criticalChaos_local h, ?_, ?_⟩
  · intro φ hφ
    simp only [he, hn, integral_zero_measure]
    exact tendsto_const_nhds
  · simp [he]
  · intro V _ hV hne
    exact False.elim (hne.ne_empty (subset_empty_iff.mp (hU ▸ hV)))

theorem criticalGood_gff (hE : S01.E2_1) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {z : ℂ} {r : ℝ} {Z : Ω → Fld (ballW z r)}
    (hZ : GFF P Z (fun _ => 0)) : ∀ᵐ ω ∂P, CriticalGood (Z ω) := by
  have ha : ∀ᵐ ω ∂P, ∀ n, MoT.Sk03.AreaGood (nearParameter (chaosSubsequence n)) (Z ω) :=
    ae_all_iff.2 fun n => MoT.S03A9A.ae_area (nearParameter_mem _) hZ
  by_cases hr : 0 < r
  · have hz := (MoT.S03S2.gff_iff_zb.1 hZ).2
    have he : P.map Z = diskLaw z r :=
      Lib.N25_2.map_eq_gffLaw_zero
        (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball) hz
    have hg := (hE.2 z r hr).2.1
    rw [← he] at hg
    filter_upwards [ae_of_ae_map hz.measurable.aemeasurable hg, ha] with ω hg ha
    exact ⟨limit_of_goodChaos ⟨z, Metric.mem_ball_self hr⟩ hg, hg, ha⟩
  · have he : points (ballW z r) = ∅ := Metric.ball_eq_empty.mpr (le_of_not_gt hr)
    filter_upwards [ha] with ω ha
    exact ⟨(critical_empty he (Z ω)).1, (critical_empty he (Z ω)).2, ha⟩

theorem criticalGood_dom (hE : S01.E2_1) {z : ℂ} {r : ℝ}
    {P : Measure (Fld (ballW z r))} (H : DomGFF (ballW z r) P) :
    ∀ᵐ h ∂P, CriticalGood h := by
  haveI : LocallyCompactSpace (points (ballW z r)) := (ballW z r).isOpen.locallyCompactSpace
  have hbase : ∀ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω)
      (Z : Ω → Fld (ballW z r)), GFF Q Z (fun _ => 0) →
        ∀ᵐ ω ∂Q, CriticalGood (Z ω) := fun Ω _ Q Z hZ => criticalGood_gff hE hZ
  exact dom_event (A := points (ballW z r)) (E := id) (Good := CriticalGood)
    (ballW z r).isOpen.measurableSet subset_rfl subset_closure measurable_id
    (fun h u hu hh => criticalGood_add hh hu)
    hbase H

theorem normalizedChaos_restrict {U V : Window} (hVU : V ≤ U)
    {γ : ℝ} {h : Fld U} (H : MoT.Sk03.AreaGood γ h) :
    normalizedChaos γ (restrictField V h) = (normalizedChaos γ h).restrict (points V) := by
  have he : MoT.qArea γ (restrictField V h) = (MoT.qArea γ h).restrict (points V) := by
    apply qArea_unique
    exact (Vg.restrict H.lim V.isOpen hVU).congr
      (Rep.window hVU (areaS_fits γ V) hVU (area_rep γ h) (area_rep γ _))
  simp only [normalizedChaos, he, Measure.restrict_smul]

theorem criticalGood_glue {U : Window} {V : ℕ → Window}
    (hVU : ∀ n, V n ≤ U) (hcover : points U ⊆ ⋃ n, points (V n))
    {h : Fld U} (ha : ∀ n, MoT.Sk03.AreaGood (nearParameter (chaosSubsequence n)) h)
    (H : ∀ n, CriticalGood (restrictField (V n) h)) : CriticalGood h := by
  let μ : ℕ → Measure ℂ := fun n => criticalChaos (restrictField (V n) h)
  let m : ℕ → Measure ℂ := fun n => normalizedChaos (nearParameter (chaosSubsequence n)) h
  have hv : ∀ n, Vg (points (V n)) m (μ n) := by
    intro n
    apply ((chaosSequenceLimit_iff_vague _ _ _).1 (H n).1).congr
    intro K hK hKV
    exact Eventually.of_forall fun j => by
      rw [normalizedChaos_restrict (hVU n) (ha j), Measure.restrict_restrict hK.measurableSet,
        inter_eq_left.mpr hKV]
  have hlim := Vg.glue (fun n => (V n).isOpen) hVU hcover
    (fun K hK hKU => Eventually.of_forall fun n =>
      (normalizedChaos_local (nearParameter_mem _).2 h).2 K hK hKU) hv
  have hs := (chaosSequenceLimit_iff_vague _ _ _).2 hlim
  have he := criticalChaos_eq hs
  have hr : ∀ n, (criticalChaos h).restrict (points (V n)) = μ n := by
    intro n
    rw [he]
    exact glued_restrict (fun n => (V n).isOpen) hv n
  refine ⟨by rwa [he], ⟨criticalChaos_local h, ?_, ?_⟩, ha⟩
  · intro z
    by_cases hz : z ∈ points U
    · obtain ⟨n, hn⟩ := mem_iUnion.mp (hcover hz)
      have hd := (H n).2.1.2.1 z
      change μ n {z} = 0 at hd
      rw [← hr n, Measure.restrict_apply (measurableSet_singleton z),
        inter_eq_left.mpr (singleton_subset_iff.mpr hn)] at hd
      exact hd
    · exact measure_mono_null (singleton_subset_iff.mpr hz) (criticalChaos_local h).1
  · intro W hW hWU ⟨z, hz⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hcover (hWU hz))
    have hp := (H n).2.1.2.2 (W ∩ points (V n)) (hW.inter (V n).isOpen)
      inter_subset_right ⟨z, hz, hn⟩
    change 0 < μ n (W ∩ points (V n)) at hp
    have hWV : MeasurableSet (W ∩ points (V n)) := (hW.inter (V n).isOpen).measurableSet
    rw [← hr n, Measure.restrict_apply hWV,
      inter_eq_left.mpr inter_subset_right] at hp
    exact hp.trans_le (measure_mono inter_subset_left)

theorem criticalGood_locGFF (hE : S01.E2_1) {U : Window} {P : Measure (Fld U)}
    (H : LocGFF U P) : ∀ᵐ h ∂P, CriticalGood h := by
  have ha : ∀ᵐ h ∂P, ∀ n, MoT.Sk03.AreaGood (nearParameter (chaosSubsequence n)) h :=
    ae_all_iff.2 fun n => MoT.S03A9A.area_good (nearParameter_mem _) H
  obtain ⟨z, r, hsub, hcover, hd⟩ := H
  have hb : ∀ n, ballW (z n) (r n) ≤ U := fun n => Metric.ball_subset_closedBall.trans (hsub n)
  have hg : ∀ᵐ h ∂P, ∀ n, CriticalGood (restrictField (ballW (z n) (r n)) h) :=
    ae_all_iff.2 fun n => ae_of_ae_map
      (Lib.N2_3R.measurable_restrictField (hb n)).aemeasurable (criticalGood_dom hE (hd n))
  filter_upwards [ha, hg] with h ha hg
  exact criticalGood_glue hb hcover ha hg

end CriticalFK.P47
