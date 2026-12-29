import CriticalFK.P1339Marked
import CriticalFK.P1339Record
import CriticalFK.P1289Plan

/-! P1339: the pure probability bridge `P1289.Gap1`. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P1339
open P559 P1289

/-- The marked limit and its representation on every good space. -/
theorem marked_of_good {X : Type} [TopologicalSpace X] [MeasurableSpace X] (hX : Good X)
    (x₀ : X) (μ : ℕ → Measure X) (ν : Measure X) (B : X → Bool)
    (hw : S03.WeakLimit μ ν) (hB : Measurable B) (hν : ν ≠ 0)
    (ι : ℕ → ℕ) (hι : StrictMono ι) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ η : Measure (X × Bool),
      MarkedLimit x₀ B μ ν (ι ∘ κ) η ∧ MarkedRepresentation x₀ B μ (ι ∘ κ) η := by
  obtain ⟨_, _, _, _, hR⟩ := hX
  have hμf := hw.1
  have hνf := hw.2.1
  have hP (n : ℕ) : IsProbabilityMeasure (normalized x₀ (μ n)) := normalized_prob x₀ (μ n)
  have hPν : IsProbabilityMeasure (normalized x₀ ν) := normalized_prob x₀ ν
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨e, he⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
  have me : Measurable e := he.continuous.measurable
  let H := ℕ → unitInterval
  let E : X × Bool → H × Bool := Prod.map e id
  have hE : IsEmbedding E := he.prodMap IsEmbedding.id
  have mE : Measurable E := hE.continuous.measurable
  have mG : Measurable fun x => (x, B x) := measurable_id.prodMk hB
  have hML (n : ℕ) : IsProbabilityMeasure (markedLaw x₀ B (μ n)) :=
    (Measure.isProbabilityMeasure_map_iff mG.aemeasurable).2 inferInstance
  let m : ℕ → ProbabilityMeasure (X × Bool) := fun n => ⟨markedLaw x₀ B (μ n), hML n⟩
  let r : ℕ → ProbabilityMeasure (H × Bool) := fun n =>
    ⟨(markedLaw x₀ B (μ (ι n))).map E,
      (Measure.isProbabilityMeasure_map_iff mE.aemeasurable).2 inferInstance⟩
  obtain ⟨σ, -, κ, hκ, hσ⟩ := isCompact_univ.tendsto_subseq (x := r) fun n => mem_univ _
  have hικ : Tendsto (ι ∘ κ) atTop atTop := (hι.comp hκ).tendsto_atTop
  have hr (n : ℕ) : (r n : Measure (H × Bool)) =
      (normalized x₀ (μ (ι n))).map fun x => (e x, B x) :=
    Measure.map_map mE mG
  have hmarg : (σ : Measure (H × Bool)).map Prod.fst = (normalized x₀ ν).map e := by
    have : IsProbabilityMeasure ((normalized x₀ ν).map e) :=
      (Measure.isProbabilityMeasure_map_iff me.aemeasurable).2 inferInstance
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    have hfm := f.continuous.measurable.aestronglyMeasurable (μ := (normalized x₀ ν).map e)
    have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hσ
      (f.compContinuous ⟨Prod.fst, continuous_fst⟩)
    have h2 := (normalized_tendsto x₀ hw hν (f.compContinuous ⟨e, he.continuous⟩)).comp hικ
    have h3 : ∀ n, ∫ p, (f.compContinuous ⟨Prod.fst, continuous_fst⟩) p
        ∂((r ∘ κ) n : Measure (H × Bool)) =
        ∫ x, (f.compContinuous ⟨e, he.continuous⟩) x ∂normalized x₀ (μ ((ι ∘ κ) n)) := by
      intro n
      rw [Function.comp_apply, hr, integral_map (me.prodMk hB).aemeasurable
        (BoundedContinuousFunction.continuous _).measurable.aestronglyMeasurable]
      rfl
    simp only [h3] at h1
    rw [integral_map measurable_fst.aemeasurable f.continuous.measurable.aestronglyMeasurable,
      integral_map me.aemeasurable hfm]
    exact tendsto_nhds_unique h1 h2
  obtain ⟨η, hη, hη1, hηE⟩ := exists_mark (normalized x₀ ν) me σ hmarg
  have hweak : Tendsto (fun n => m ((ι ∘ κ) n)) atTop
      (𝓝 (⟨η, hη⟩ : ProbabilityMeasure (X × Bool))) :=
    weak_of_embedding hE _ _ (r ∘ κ) σ (fun _ => rfl) hηE.symm hσ
  refine ⟨κ, hκ, η, ⟨hη, hη1, fun n => (inferInstance : IsFiniteMeasure (markedLaw x₀ B (μ ((ι ∘ κ) n)))), inferInstance,
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hweak⟩, ?_⟩
  -- exact sources: codes in one standard Borel space
  obtain ⟨C, _, _, _, c, mc, hc⟩ := hR
  choose G mGj eG using fun j => hc (normalized x₀ (μ ((ι ∘ κ) j)))
  obtain ⟨G', mG', eG'⟩ := hc (normalized x₀ ν)
  have eη : ∀ᵐ v ∂η, G' (c v.1) = v.1 := by
    rw [← hη1] at eG'
    exact ae_of_ae_map measurable_fst.aemeasurable eG'
  have mci : Measurable (Prod.map c (id : Bool → Bool)) := mc.prodMap measurable_id
  have p1 (j : ℕ) : IsProbabilityMeasure ((normalized x₀ (μ ((ι ∘ κ) j))).map c) :=
    (Measure.isProbabilityMeasure_map_iff mc.aemeasurable).2 inferInstance
  have p2 : IsProbabilityMeasure (η.map (Prod.map c id)) :=
    (Measure.isProbabilityMeasure_map_iff mci.aemeasurable).2 inferInstance
  have mf (j : ℕ) : Measurable fun a : C => (e (G j a), B (G j a)) :=
    (me.comp (mGj j)).prodMk (hB.comp (mGj j))
  have mg : Measurable fun q : C × Bool => (e (G' q.1), q.2) :=
    (me.comp (mG'.comp measurable_fst)).prodMk measurable_snd
  have l1 (j : ℕ) : ((normalized x₀ (μ ((ι ∘ κ) j))).map c).map
      (fun a : C => (e (G j a), B (G j a))) = (r (κ j) : Measure (H × Bool)) := by
    rw [Measure.map_map (mf j) mc, hr]
    refine Measure.map_congr ?_
    filter_upwards [eG j] with x hx
    simp only [Function.comp_apply] at hx ⊢
    rw [hx]
  have l2 : (η.map (Prod.map c id)).map (fun q : C × Bool => (e (G' q.1), q.2)) =
      (σ : Measure (H × Bool)) := by
    rw [Measure.map_map mg mci, ← hηE]
    refine Measure.map_congr ?_
    filter_upwards [eη] with v hv
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id]
    rw [hv]
    rfl
  obtain ⟨Q, hQ, hQ1, hQ2, hlim⟩ := P163.couple_observations
    (fun j => (normalized x₀ (μ ((ι ∘ κ) j))).map c) (η.map (Prod.map c id))
    (fun j (a : C) => (e (G j a), B (G j a))) (fun q : C × Bool => (e (G' q.1), q.2)) mf mg
    (by
      simp only [l1, l2]
      exact ⟨fun _ => inferInstance, inferInstance,
        ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hσ⟩)
  have mev (j : ℕ) : Measurable fun q : (ℕ → C) × (C × Bool) => q.1 j :=
    (measurable_pi_apply j).comp measurable_fst
  have mZ : Measurable fun q : (ℕ → C) × (C × Bool) => G' q.2.1 :=
    mG'.comp (measurable_fst.comp measurable_snd)
  have mV : Measurable fun q : (ℕ → C) × (C × Bool) => q.2.2 :=
    measurable_snd.comp measurable_snd
  refine ⟨(ℕ → C) × (C × Bool), inferInstance, Q, fun j q => G j (q.1 j), fun q => G' q.2.1,
    fun q => q.2.2, hQ, fun j => (mGj j).comp (mev j), mZ, mV, fun j => ?_, ?_, ?_⟩
  · calc Q.map (fun q => G j (q.1 j)) = (Q.map fun q => q.1 j).map (G j) :=
          (Measure.map_map (mGj j) (mev j)).symm
      _ = (normalized x₀ (μ ((ι ∘ κ) j))).map (G j ∘ c) := by
          rw [hQ1, Measure.map_map (mGj j) mc]
      _ = (normalized x₀ (μ ((ι ∘ κ) j))).map id := Measure.map_congr (eG j)
      _ = _ := Measure.map_id
  · have mGi : Measurable (Prod.map G' (id : Bool → Bool)) := mG'.prodMap measurable_id
    calc Q.map (fun q => (G' q.2.1, q.2.2)) = (Q.map Prod.snd).map (Prod.map G' id) :=
          (Measure.map_map mGi measurable_snd).symm
      _ = η.map (Prod.map G' id ∘ Prod.map c id) := by rw [hQ2, Measure.map_map mGi mci]
      _ = η.map id := Measure.map_congr (by
          filter_upwards [eη] with v hv
          exact Prod.ext hv rfl)
      _ = η := Measure.map_id
  · filter_upwards [hlim] with q hq
    have hq1 := (continuous_fst.tendsto _).comp hq
    have hq2 := (continuous_snd.tendsto _).comp hq
    refine ⟨he.tendsto_nhds_iff.2 hq1, ?_⟩
    rw [nhds_discrete, tendsto_pure] at hq2
    exact hq2

theorem Gap1_of : CriticalFK.P1289.Gap1 := fun c μ ν B hw hB hν ι hι =>
  marked_of_good (good_joint c) (emptyJoint c) μ ν B hw hB hν ι hι

#print axioms marked_of_good
#print axioms good_joint
#print axioms Gap1_of
end CriticalFK.P1339
