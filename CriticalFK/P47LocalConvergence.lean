import CriticalFK.P47Probability

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P47
open S01 MoT.S03A2 MoT.Anc

def SequenceGood {U : Window} (a : ℕ → ℝ) (h : Fld U) : Prop :=
  CriticalGood h ∧ (∀ n, MoT.Sk03.AreaGood (a n) h) ∧
    Vg (points U) (fun n => normalizedChaos (a n) h) (criticalChaos h)

theorem sequenceGood_add {U : Window} {a : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Ioo (0 : ℝ) 2) (ht : Tendsto a atTop (𝓝 2))
    {h : Fld U} (H : SequenceGood a h) {u : ℂ → ℝ}
    (hu : ContinuousOn u (points U)) : SequenceGood a (h + regular U u) := by
  have he := criticalChaos_eq (sequenceLimit_add H.1.1 H.1.2.2 hu)
  refine ⟨criticalGood_add H.1 hu,
    fun n => (MoT.S03A2M.area_add (ha n) (H.2.1 n) hu).1, ?_⟩
  simp only [normalizedChaos_add (ha _) (H.2.1 _) hu, he]
  exact vague_exp_mul (fun n => normalizedChaos_local (ha n).2 h) H.2.2 ht hu

theorem disk_gff (z : ℂ) (r : ℝ) : GFF (diskLaw z r) id (fun _ => 0) :=
  Lib.N25_2.gff_gffLaw
    (LQGMetric.zbAdmissible_of_isBounded (U := diskWindow z r) Metric.isBounded_ball)
    (MoT.S03S2.loc_cont continuousOn_const)

theorem sequenceGood_dom {z : ℂ} {r : ℝ} {a : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Ioo (0 : ℝ) 2) (ht : Tendsto a atTop (𝓝 2))
    (hg : ∀ᵐ h ∂diskLaw z r, SequenceGood a h)
    {P : Measure (Fld (ballW z r))} (H : DomGFF (ballW z r) P) :
    ∀ᵐ h ∂P, SequenceGood a h := by
  haveI : LocallyCompactSpace (points (ballW z r)) := (ballW z r).isOpen.locallyCompactSpace
  have hbase : ∀ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω)
      (Z : Ω → Fld (ballW z r)), GFF Q Z (fun _ => 0) →
        ∀ᵐ ω ∂Q, SequenceGood a (Z ω) := by
    intro Ω _ Q Z hZ
    have hz := (MoT.S03S2.gff_iff_zb.1 hZ).2
    have he : Q.map Z = diskLaw z r := Lib.N25_2.map_eq_gffLaw_zero
      (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball) hz
    rw [← he] at hg
    exact ae_of_ae_map hz.measurable.aemeasurable hg
  exact dom_event (A := points (ballW z r)) (E := id) (Good := SequenceGood a)
    (ballW z r).isOpen.measurableSet subset_rfl subset_closure measurable_id
    (fun h u hu hh => sequenceGood_add ha ht hh hu) hbase H

theorem dom_exists_sequenceGood (hE : S01.E2_1) {z : ℂ} {r : ℝ}
    {P : Measure (Fld (ballW z r))} (H : DomGFF (ballW z r) P)
    {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Ioo (0 : ℝ) 2)
    (ht : Tendsto a atTop (𝓝[<] 2)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ h ∂P, SequenceGood (a ∘ ns) h := by
  by_cases hr : 0 < r
  · haveI : IsProbabilityMeasure (diskLaw z r) := (MoT.S03S2.gff_iff_zb.1 (disk_gff z r)).1
    have hd : LocalWeakInProbability (diskLaw z r) atTop (ballW z r)
        (fun n => normalizedChaos (a n)) criticalChaos := by
      intro φ hφ
      obtain ⟨hm, hM, hc⟩ := (hE.2 z r hr).2.2.1 φ hφ
      exact ⟨fun n => hm (a n), hM, hc.comp ht⟩
    obtain ⟨ns, hns, hn⟩ := exists_vague_subseq
      (fun n h => normalizedChaos_local (ha n).2 h) criticalChaos_local hd
    refine ⟨ns, hns, ?_⟩
    have hg : ∀ᵐ h ∂diskLaw z r, SequenceGood (a ∘ ns) h := by
      filter_upwards [hn, criticalGood_gff hE (disk_gff z r),
        ae_all_iff.2 (fun n => MoT.S03A9A.ae_area (ha (ns n)) (disk_gff z r))]
        with h hn hc ha
      exact ⟨hc, ha, hn⟩
    exact sequenceGood_dom (fun n => ha (ns n))
      ((tendsto_nhds_of_tendsto_nhdsWithin ht).comp hns.tendsto_atTop) hg H
  · have he : points (ballW z r) = ∅ := Metric.ball_eq_empty.mpr (le_of_not_gt hr)
    refine ⟨id, strictMono_id, ?_⟩
    have hm : ∀ᵐ h ∂P, ∀ n, MoT.Sk03.AreaGood (a n) h := by
      apply ae_all_iff.2
      intro n
      haveI : LocallyCompactSpace (points (ballW z r)) := (ballW z r).isOpen.locallyCompactSpace
      have hbase : ∀ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω)
          (Z : Ω → Fld (ballW z r)), GFF Q Z (fun _ => 0) →
          ∀ᵐ ω ∂Q, MoT.Sk03.AreaGood (a n) (Z ω) :=
        fun Ω _ Q Z hZ => MoT.S03A9A.ae_area (ha n) hZ
      exact dom_event (A := points (ballW z r)) (E := id) (Good := MoT.Sk03.AreaGood (a n))
        (ballW z r).isOpen.measurableSet subset_rfl subset_closure measurable_id
        (fun h u hu hh => (MoT.S03A2M.area_add (ha n) hh hu).1) hbase H
    filter_upwards [criticalGood_dom hE H, hm] with h hc ha'
    refine ⟨hc, ha', ?_⟩
    have hn n := measure_eq_zero_of_empty he (normalizedChaos_local (ha n).2 h)
    have h0 := measure_eq_zero_of_empty he (criticalChaos_local h)
    refine ⟨(criticalChaos_local h).1, (criticalChaos_local h).2, fun f _ _ _ => ?_⟩
    simp only [Function.comp_apply, id_eq, hn, h0, integral_zero_measure]
    exact tendsto_const_nhds

theorem localWeak_dom (hE : S01.E2_1) {z : ℂ} {r : ℝ}
    {P : Measure (Fld (ballW z r))} [IsFiniteMeasure P] (H : DomGFF (ballW z r) P) :
    LocalWeakInProbability P (𝓝[<] 2) (ballW z r)
      (fun γ h => normalizedChaos γ h) criticalChaos := by
  apply localWeak_of_subseq (fun γ => measurable_normalizedChaos γ _) (measurable_criticalChaos _)
  intro a ha ht
  obtain ⟨ns, hns, hn⟩ := dom_exists_sequenceGood hE H ha ht
  exact ⟨ns, hns, hn.mono fun h hh => hh.2.2⟩

theorem criticalChaos_restrict {U V : Window} (hVU : V ≤ U)
    {h : Fld U} (H : CriticalGood h) :
    criticalChaos (restrictField V h) = (criticalChaos h).restrict (points V) := by
  apply criticalChaos_eq
  apply (chaosSequenceLimit_iff_vague _ _ _).2
  apply (((chaosSequenceLimit_iff_vague _ _ _).1 H.1).restrict V.isOpen hVU).congr
  intro K hK hKV
  change K ⊆ points V at hKV
  exact Eventually.of_forall fun n => by
    rw [normalizedChaos_restrict hVU (H.2.2 n), Measure.restrict_restrict hK.measurableSet,
      inter_eq_left.mpr hKV]

theorem localWeak_locGFF (hE : S01.E2_1) {U : Window} {P : Measure (Fld U)}
    [IsProbabilityMeasure P] (H : LocGFF U P) :
    LocalWeakInProbability P (𝓝[<] (2 : ℝ)) U (fun γ h => normalizedChaos γ h) criticalChaos := by
  have hgood := criticalGood_locGFF hE H
  obtain ⟨z, r, hsub, hcover, hd⟩ := H
  let V : ℕ → Window := fun n => ballW (z n) (r n)
  have hVU : ∀ n, V n ≤ U := fun n => Metric.ball_subset_closedBall.trans (hsub n)
  have hrest n : Measurable (restrictField (V n) : Fld U → Fld (V n)) :=
    Lib.N2_3R.measurable_restrictField (hVU n)
  have hloc n : LocalWeakInProbability (P.map (restrictField (V n))) (𝓝[<] (2 : ℝ))
      (V n) (fun γ h => normalizedChaos γ h) criticalChaos := by
    haveI : IsProbabilityMeasure (P.map (restrictField (V n))) :=
      ⟨by rw [Measure.map_apply (hrest n) MeasurableSet.univ, preimage_univ, measure_univ]⟩
    exact localWeak_dom hE (hd n)
  choose F hFc hFt hF using fun n => QLE.Xa.exists_family (V n).isOpen
  haveI (n : ℕ) : Countable (F n) := (hFc n).to_subtype
  apply localWeak_of_subseq (fun γ => measurable_normalizedChaos γ _) (measurable_criticalChaos _)
  intro a ha ht
  have hc (i : Σ n, F n) : TendstoInMeasure P
      (fun j h => ∫ x, i.2.1 x ∂normalizedChaos (a j) (restrictField (V i.1) h)) atTop
      (fun h => ∫ x, i.2.1 x ∂criticalChaos (restrictField (V i.1) h)) := by
    apply (inMeasure_map_iff (hrest i.1).aemeasurable
      (fun j => measurable_integral_normalizedChaos (a j) _ (hFt i.1 _ i.2.2).1.measurable)
      (measurable_integral_measure (measurable_criticalChaos _) (hFt i.1 _ i.2.2).1.measurable)).1
    exact ((hloc i.1 ⟨i.2.1, (hFt i.1 _ i.2.2).1⟩ (hFt i.1 _ i.2.2).2).2.2).comp ht
  obtain ⟨ns, hns, hn⟩ := LQGMetric.DFGPS.T12.exists_subseq_ae_tendsto_all hc
  refine ⟨ns, hns, ?_⟩
  have haa : ∀ᵐ h ∂P, ∀ j, MoT.Sk03.AreaGood (a j) h :=
    ae_all_iff.2 fun j => MoT.S03A9A.area_good (ha j) ⟨z, r, hsub, hcover, hd⟩
  filter_upwards [hn, hgood, haa] with h hn hg haa
  let μ : ℕ → Measure ℂ := fun n => criticalChaos (restrictField (V n) h)
  let m : ℕ → Measure ℂ := fun j => normalizedChaos (a (ns j)) h
  have hv : ∀ n, Vg (points (V n)) m (μ n) := by
    intro n
    have hsmall := hF n (fun j => normalizedChaos (a (ns j)) (restrictField (V n) h)) (μ n)
      (fun K hK hKV => Eventually.of_forall fun j =>
        (normalizedChaos_local (ha (ns j)).2 _).2 K hK hKV)
      (criticalChaos_local _).1 (fun K hKV hK => (criticalChaos_local _).2 K hK hKV)
      (fun f hf => hn ⟨n, f, hf⟩)
    apply hsmall.congr
    intro K hK hKV
    change K ⊆ points (V n) at hKV
    exact Eventually.of_forall fun j => by
      rw [normalizedChaos_restrict (hVU n) (haa (ns j)),
        Measure.restrict_restrict hK.measurableSet, inter_eq_left.mpr hKV]
  have hglo := Vg.glue (fun n => (V n).isOpen) hVU hcover
    (fun K hK hKU => Eventually.of_forall fun j =>
      (normalizedChaos_local (ha (ns j)).2 h).2 K hK hKU) hv
  change Vg (points U) m (glued (fun n => points (V n)) μ) at hglo
  have he : glued (fun n => points (V n)) μ = criticalChaos h := by
    have heU : points U = ⋃ n, points (V n) := subset_antisymm hcover (iUnion_subset hVU)
    have hr := Measure.restrict_iUnion_congr.2 (fun n =>
      (glued_restrict (fun n => (V n).isOpen) hv n).trans (criticalChaos_restrict (hVU n) hg))
    change (glued (fun n => points (V n)) μ).restrict (⋃ n, points (V n)) =
      (criticalChaos h).restrict (⋃ n, points (V n)) at hr
    rw [← heU] at hr
    rwa [Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hglo.1),
      Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact (criticalChaos_local h).1)] at hr
  rwa [he] at hglo

end CriticalFK.P47
