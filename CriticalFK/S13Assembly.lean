import CriticalFK.S13StatementsReference
import CriticalFK.S13StatementsProjection
import CriticalFK.F08Consequences

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CriticalFK.S13

theorem normalizeOr_probability {A : Type} [MeasurableSpace A]
    (a : A) (μ : Measure A) : IsProbabilityMeasure (normalizeOr a μ) := by
  classical
  unfold normalizeOr
  split_ifs with h
  · infer_instance
  · constructor
    simp only [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (not_or.mp h).1 (not_or.mp h).2

theorem kernelOrZero_markov {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (f : A → Measure B) (hf : Measurable f) (hp : ∀ a, IsProbabilityMeasure (f a)) :
    IsMarkovKernel (kernelOrZero f) := by
  constructor
  intro a
  rw [kernelOrZero_apply f hf a]
  exact hp a

theorem reference_probability : D7_14 := by
  intro A O D _ _ _ _ _ _ _ _ _ r P
  have ha := normalizeOr_probability r.cemeteryFirst (atomicLaw (r.firstMass P))
  have ho := fun a => normalizeOr_probability r.cemeteryCompletion
    (atomicLaw (r.completionMass P a))
  have hd := fun o => normalizeOr_probability r.cemeteryTerminal (atomicLaw (r.terminalMass o))
  have hmo : Measurable (completionLaw r P) := measurable_of_countable _
  have hmd : Measurable (terminalLaw r) := measurable_of_countable _
  refine ⟨ha, ho, hd, hmo, hmd, ?_, rfl⟩
  letI : IsProbabilityMeasure (firstLaw r P) := ha
  letI := kernelOrZero_markov (completionLaw r P) hmo ho
  letI := kernelOrZero_markov (fun z : A × O => terminalLaw r z.2)
    (hmd.comp measurable_snd) (fun z => hd z.2)
  unfold referenceExperiment
  infer_instance

/-- Short measure-theoretic assembly only; all FK-specific facts are the
named data, projection, reconstruction and prior-factorization statements. -/
theorem wholeTree_assembly {B : ℕ} {X Y S U I G : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
    [MeasurableSpace U] [MeasurableSpace I] [MeasurableSpace G]
    [StandardBorelSpace X] [StandardBorelSpace U] [Nonempty U] [StandardBorelSpace G]
    (D : ChartExperiment B X Y S U I G) [IsFiniteMeasure D.actual]
    (hd : U7_4_data D) (hp : L7_15 D) (hs : U7_4_projection_sigma D)
    (hf : U7_4_factorization D) : T7_17 D := by
  letI := hd.1.1
  let K := F08.posteriorKernel D.reference D.project hd.1.2.2.2.1
    D.parameter hd.1.2.1 D.entry hd.1.2.2.1
  letI : IsMarkovKernel K := by dsimp [K]; infer_instance
  letI : IsFiniteMeasure D.revealed := by
    unfold ChartExperiment.revealed F08.reveal
    infer_instance
  have hobs : Measurable D.observable := measurable_fst.prodMk
    (F08.measurable_readings D.project hd.1.2.2.2.1 D.entry hd.1.2.2.1)
  have hprior : D.actual = D.actual.fst ⊗ₘ
      F08.priorKernel D.reference D.parameter hd.1.2.1 := by
    simpa [U7_4_factorization, ChartExperiment.prior, hd.1] using hf
  have hrev : D.revealed = D.revealed.fst ⊗ₘ K := by
    have h := F08.blockwise_disintegration D.reference D.actual.fst
      D.parameter hd.1.2.1 D.entry hd.1.2.2.1 D.project hd.1.2.2.2.1
    simpa only [← hprior, ChartExperiment.revealed, K] using h
  have hmarg : D.revealed.fst = D.actual.map D.observable :=
    Measure.fst_map_prodMk hobs measurable_snd
  have hback : ∀ᵐ x ∂D.revealed.fst, D.read (D.reconstruct x) = x := by
    rw [hmarg]
    apply (ae_map_iff hobs.aemeasurable
      (measurableSet_eq_fun (hs.1.comp hp.2.1) measurable_id)).2
    filter_upwards [hp.2.2, hs.2.1] with z hz hr
    change D.read (D.reconstruct (D.observable z)) = D.observable z
    rw [← hz, hr]
  have htransport := F08.reconstructible_condition D.revealed K hrev
    D.reconstruct hp.2.1 D.read hs.1 hback
  have hsame : D.revealed.map (fun z => (D.reconstruct z.1, z.2)) = D.joint := by
    unfold ChartExperiment.revealed F08.reveal ChartExperiment.joint
    change (D.actual.map (fun z => (D.observable z, z.2))).map
      (fun z => (D.reconstruct z.1, z.2)) =
      D.actual.map (fun z => (D.treeChart z, z.2))
    have hout : Measurable (fun z : (X × (Fin B → G)) × (Fin B → U) =>
        (D.reconstruct z.1, z.2)) := (hp.2.1.comp measurable_fst).prodMk measurable_snd
    rw [Measure.map_map hout (hobs.prodMk measurable_snd)]
    apply Measure.map_congr
    filter_upwards [hp.2.2] with z hz
    exact Prod.ext hz.symm rfl
  refine ⟨hd.1, ?_⟩
  simpa only [hsame, ChartExperiment.productKernel_of_borel D hd.1] using htransport

end CriticalFK.S13
