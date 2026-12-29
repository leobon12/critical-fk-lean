import CriticalFK.P565Pullback
import CriticalFK.I01StatementsActual9
import IGBlueprint.Lib.N27_5DrawRows

/-! P565: simultaneous realization of the countable private proposal pool. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P565
open I01

theorem measurable_shiftedOrdinaryFields {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (hl : Measurable x.limit) (hh : Measurable x.height) (b : ℝ) :
    Measurable (fun ω => shiftedOrdinaryFields x ω b) := by
  have hf := P513.measurable_ordinaryFields x hl hh
  exact (Lib.N25_2.measurable_shiftMap.comp (hf.fst.prodMk measurable_const)).prodMk hf.snd

def proposalKernel {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (hl : Measurable x.limit) (hh : Measurable x.height)
    (hK : IsMarkovKernel (ordinaryGivenFields x)) :
    Kernel (OrdinaryFieldSample Ω) (OrdinaryProposalKey → OrdinaryFieldSample Ω) where
  toFun ω := Measure.infinitePi (fun key =>
    ordinaryGivenFields x (shiftedOrdinaryFields x ω key.2.2))
  measurable' := Lib.N27_5.measurable_infinitePi_kernel (fun key : OrdinaryProposalKey =>
    (ordinaryGivenFields x).comap (fun ω => shiftedOrdinaryFields x ω key.2.2)
      (measurable_shiftedOrdinaryFields x hl hh key.2.2))

instance proposalKernel_markov {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (hl : Measurable x.limit) (hh : Measurable x.height)
    (hK : IsMarkovKernel (ordinaryGivenFields x)) : IsMarkovKernel (proposalKernel x hl hh hK) := by
  constructor
  intro ω
  change IsProbabilityMeasure (Measure.infinitePi _)
  infer_instance

theorem proposalLaw_eq {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) [SFinite (ordinaryFieldLaw x)]
    (hl : Measurable x.limit) (hh : Measurable x.height)
    (hK : IsMarkovKernel (ordinaryGivenFields x)) :
    ordinaryProposalLaw x = ordinaryFieldLaw x ⊗ₘ proposalKernel x hl hh hK :=
  P513.bind_eq_compProd _ (proposalKernel x hl hh hK)

/-- A disintegration is supported on the fiber of its measurable conditioning map. -/
theorem givenFields_support {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) [IsFiniteMeasure (ordinaryFieldLaw x)]
    (hl : Measurable x.limit) (hh : Measurable x.height)
    (hK : OrdinaryGivenFieldsSpec x (ordinaryGivenFields x)) :
    ∀ᵐ F ∂(ordinaryFieldLaw x).map (ordinaryFields x),
      ∀ᵐ ω ∂ordinaryGivenFields x F, ordinaryFields x ω = F := by
  have := hK.1
  have hf := P513.measurable_ordinaryFields x hl hh
  apply Measure.ae_ae_of_ae_compProd
    (p := fun z => ordinaryFields x z.2 = z.1)
  rw [← hK.2]
  exact (ae_map_iff (hf.prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst)).2
      (ae_of_all _ fun _ => rfl)

/-- Countably many measurable fiber equalities form a measurable event. -/
theorem measurableSet_all_fibers {X Y I : Type} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableEq Y] [Countable I]
    (f : X → Y) (g : X → I → Y) (hf : Measurable f)
    (hg : ∀ i, Measurable (fun x => g x i)) :
    MeasurableSet {p : X × (I → X) | ∀ i, f (p.2 i) = g p.1 i} := by
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun
    (hf.comp ((measurable_pi_apply i).comp measurable_snd))
    ((hg i).comp measurable_fst)

theorem proposal_support {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) [IsFiniteMeasure (ordinaryFieldLaw x)]
    (hl : Measurable x.limit) (hh : Measurable x.height)
    (hK : IsMarkovKernel (ordinaryGivenFields x))
    (hshift : ∀ key : OrdinaryProposalKey, ∀ᵐ ω ∂ordinaryFieldLaw x,
      ∀ᵐ ω' ∂ordinaryGivenFields x (shiftedOrdinaryFields x ω key.2.2),
        ordinaryFields x ω' = shiftedOrdinaryFields x ω key.2.2) :
    ∀ᵐ ω ∂ordinaryProposalLaw x, ∀ key : OrdinaryProposalKey,
      ordinaryFields x (ω.2 key) = shiftedOrdinaryFields x ω.1 key.2.2 := by
  rw [proposalLaw_eq x hl hh hK]
  apply Measure.ae_compProd_of_ae_ae
  · exact measurableSet_all_fibers (ordinaryFields x)
      (fun ω (key : OrdinaryProposalKey) => shiftedOrdinaryFields x ω key.2.2)
      (P513.measurable_ordinaryFields x hl hh)
      (fun key => measurable_shiftedOrdinaryFields x hl hh key.2.2)
  · filter_upwards [ae_all_iff.2 hshift] with ω hω
    apply ae_all_iff.2
    intro key
    exact (measurePreserving_eval_infinitePi
      (fun key : OrdinaryProposalKey => ordinaryGivenFields x
        (shiftedOrdinaryFields x ω key.2.2)) key).quasiMeasurePreserving.ae (hω key)

/-- Goal 2. The already proved P513 disintegration and height-shift theorems discharge
the two conditional-law inputs, so only the preceding field extension is assumed. -/
theorem OrdinaryProposalRealization_repaired_of
    (hF : I01.OrdinaryFieldExtension_repaired) : I01.OrdinaryProposalRealization_repaired := by
  intro Ω _ _ x hx
  have hfield := hF Ω x hx
  have hprob : IsProbabilityMeasure (ordinaryFieldLaw x) := hfield.2.2.1.2.1
  have hl := hx.2.2.2.1
  have hh := hx.2.2.2.2.1
  have hK := P513.OrdinaryGivenFields_of Ω x hx
  have := hK.1
  have he := proposalLaw_eq x hl hh hK.1
  have hp : IsProbabilityMeasure (ordinaryProposalLaw x) := by rw [he]; infer_instance
  have hm : (ordinaryProposalLaw x).map Prod.fst = ordinaryFieldLaw x := by
    rw [he]
    exact Measure.fst_compProd _ _
  refine ⟨hp, hm, ?_, ?_⟩
  · exact extraction_pullback (ordinaryFieldExtension x) hfield.2.2.1
      (ordinaryProposalLaw x) Prod.fst ⟨measurable_fst, hm⟩
  · apply proposal_support x hl hh hK.1
    intro key
    exact ae_of_ae_map (measurable_shiftedOrdinaryFields x hl hh key.2.2).aemeasurable
      ((P513.OrdinaryHeightQuasiInvariant_of Ω x hx key.2.2).ae_le
        (givenFields_support x hl hh hK))

end CriticalFK.P565

#print axioms CriticalFK.P565.givenFields_support
#print axioms CriticalFK.P565.proposal_support
#print axioms CriticalFK.P565.OrdinaryProposalRealization_repaired_of
