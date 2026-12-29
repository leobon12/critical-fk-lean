import CriticalFK.P149BoundaryLaw
import CriticalFK.P101DiskLaw
import CriticalFK.S44StatementsContacts
import CriticalFK.S44Bridge
import IGBlueprint.Lib.N31_1FinN2Ch

/-! Q17: disintegration of the sequence sample before the independent field is drawn. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P471

theorem measurableSet_circleLength_variable {A : Type*} [MeasurableSpace A]
    {f : A → FiniteMeasure ℂ} {s : A → ℝ} (hf : Measurable f) (hs : Measurable s) :
    MeasurableSet {a | S04.CircleLength (f a) (s a)} := by
  have hb := TopologicalSpace.isBasis_countableBasis ℂ
  have hm : ∀ B : Set ℂ, MeasurableSet B → Measurable fun a => (f a : Measure ℂ) B :=
    fun B hB => ((Measure.measurable_coe hB).comp measurable_subtype_coe).comp hf
  have e : {a | S04.CircleLength (f a) (s a)} =
      {a | (f a : Measure ℂ) S04.boundaryCircleᶜ = 0} ∩
      ({a | (f a : Measure ℂ) univ = ENNReal.ofReal (s a)} ∩
      ({a | ∫⁻ z, (f a : Measure ℂ) {z} ∂P91.lenKer (f a) = 0} ∩
      ⋂ b ∈ {b ∈ TopologicalSpace.countableBasis ℂ | (b ∩ S04.boundaryCircle).Nonempty},
        {a | 0 < (f a : Measure ℂ) b})) := by
    ext a
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, S04.CircleLength, P91.noAtom_iff]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun h b hbb => h b (hb.isOpen hbb.1) hbb.2, fun h O hO ⟨z, hz, hzc⟩ => ?_⟩
    obtain ⟨b, hbb, hzb, hbO⟩ := hb.exists_subset_of_mem_open hz hO
    exact (h b ⟨hbb, z, hzb, hzc⟩).trans_le (measure_mono hbO)
  rw [e]
  refine (measurableSet_eq_fun (hm _ P91.measurableSet_circle.compl) measurable_const).inter
    ((measurableSet_eq_fun (hm _ MeasurableSet.univ) hs.ennreal_ofReal).inter
      ((measurableSet_eq_fun ?_ measurable_const).inter
        (MeasurableSet.biInter ((TopologicalSpace.countable_countableBasis ℂ).mono
          fun b hb => hb.1) fun b hb' =>
            measurableSet_lt measurable_const (hm _ (hb.isOpen hb'.1).measurableSet))))
  exact (Measurable.lintegral_kernel_prod_right' P91.measurable_atom).comp hf

/-- Attaching an independent sample commutes with recording the kernel parameter. -/
theorem graph_prod {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) (κ : Kernel A B) [IsSFiniteKernel κ]
    (ν : Measure C) [SFinite ν] :
    ((μ.bind fun a => (κ a).map (Prod.mk a)).prod ν).map MeasurableEquiv.prodAssoc =
      μ.bind fun a => ((κ a).prod ν).map (Prod.mk a) := by
  let κ' := κ.prod (Kernel.const A ν)
  have hκ' : ∀ a, κ' a = (κ a).prod ν := fun a => Kernel.prod_apply _ _ a
  ext W hW
  have hWA := MeasurableEquiv.prodAssoc.measurable hW
  rw [Measure.map_apply MeasurableEquiv.prodAssoc.measurable hW,
    Measure.prod_apply hWA, Measure.lintegral_bind (P91.measurable_graph κ).aemeasurable
      (measurable_measure_prodMk_left hWA).aemeasurable]
  simp_rw [← hκ']
  rw [P91.graph_apply κ' hW]
  apply lintegral_congr
  intro a
  rw [lintegral_map (measurable_measure_prodMk_left hWA) measurable_prodMk_left,
    hκ', Measure.prod_apply (measurable_prodMk_left hW)]
  rfl

abbrev LabelData := ℝ × ℝ × (ℕ → ℝ)
abbrev SequenceBase := LabelData × S05.D

def sequenceDiskKernel : Kernel LabelData S05.D :=
  ⟨fun q => S05.K 2 q.1, (P101.measurable_K (Or.inr rfl)).comp measurable_fst⟩

instance : IsFiniteKernel sequenceDiskKernel :=
  ⟨⟨1, ENNReal.one_lt_top, fun q => P101.K_le (Or.inr rfl) q.1⟩⟩

def sequenceBase (μ : Measure LabelData) : Measure SequenceBase :=
  μ.bind fun q => (sequenceDiskKernel q).map (Prod.mk q)

theorem K_probability {s : ℝ} (hs : 0 < s) : IsProbabilityMeasure (S05.K 2 s) := by
  have := P101.disk_prob (γ := 2) (Or.inr rfl) s
  exact P91.sampled_prob hs (P149.critical_boundary_good hs)

theorem sequenceBase_probability {μ : Measure LabelData} (hμ : S44.LabelSequence μ) :
    IsProbabilityMeasure (sequenceBase μ) := by
  have := hμ.1
  exact P91.graph_prob sequenceDiskKernel (hμ.2.mono fun q hq =>
    @measure_univ _ _ (S05.K 2 q.1) (K_probability hq.1))

theorem sequenceBase_fst {μ : Measure LabelData} (hμ : S44.LabelSequence μ) :
    (sequenceBase μ).map Prod.fst = μ :=
  P91.graph_fst sequenceDiskKernel (hμ.2.mono fun q hq =>
    @measure_univ _ _ (S05.K 2 q.1) (K_probability hq.1))

theorem sequenceBase_good {μ : Measure LabelData} (hμ : S44.LabelSequence μ) :
    ∀ᵐ p ∂sequenceBase μ, S04.CircleLength p.2.1.2.2 p.1.1 ∧
      p.2.2 ∈ S04.boundaryCircle := by
  refine P91.ae_graph sequenceDiskKernel
    ((measurableSet_circleLength_variable measurable_snd.fst.snd.snd measurable_fst.fst).inter
      (P91.measurableSet_circle.preimage measurable_snd.snd)) ?_
  exact hμ.2.mono fun q hq => P91.sampled_good hq.1 (P149.critical_boundary_good hq.1)

theorem sequenceLaw_eq (μ : Measure LabelData) (c : ℝ) :
    S44.sequenceLaw μ c = ((sequenceBase μ).prod (S44.levelLaw c)).map MeasurableEquiv.prodAssoc := by
  have : IsProbabilityMeasure (S44.levelLaw c) :=
    P202.isProbability_gff Lib.N31_1Fin.dwin_adm c
  exact (graph_prod μ sequenceDiskKernel (S44.levelLaw c)).symm

end CriticalFK.P471
