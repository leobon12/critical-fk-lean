import CriticalFK.P91Split

/-! P781, part 4: `CircleLength` with a varying length is a Borel relation. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P781
open S04

/-- `P91.measurableSet_circleLength` with the length as a variable. -/
theorem measurableSet_circleLength2 :
    MeasurableSet {p : FiniteMeasure ℂ × ℝ | CircleLength p.1 p.2} := by
  have hb := TopologicalSpace.isBasis_countableBasis ℂ
  have hm : ∀ B : Set ℂ, MeasurableSet B → Measurable fun p : FiniteMeasure ℂ × ℝ => (p.1 : Measure ℂ) B :=
    fun B hB => ((Measure.measurable_coe hB).comp measurable_subtype_coe).comp measurable_fst
  have e : {p : FiniteMeasure ℂ × ℝ | CircleLength p.1 p.2} =
      {p | (p.1 : Measure ℂ) boundaryCircleᶜ = 0} ∩
      ({p | (p.1 : Measure ℂ) univ = ENNReal.ofReal p.2} ∩
        ({p | ∫⁻ z, (p.1 : Measure ℂ) {z} ∂P91.lenKer p.1 = 0} ∩
        ⋂ b ∈ {b ∈ TopologicalSpace.countableBasis ℂ | (b ∩ boundaryCircle).Nonempty},
          {p | 0 < (p.1 : Measure ℂ) b})) := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, CircleLength, P91.noAtom_iff]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun h b hbb => h b (hb.isOpen hbb.1) hbb.2, fun h O hO ⟨z, hz, hzc⟩ => ?_⟩
    obtain ⟨b, hbb, hzb, hbO⟩ := hb.exists_subset_of_mem_open hz hO
    exact (h b ⟨hbb, z, hzb, hzc⟩).trans_le (measure_mono hbO)
  rw [e]
  have ha : Measurable fun p : FiniteMeasure ℂ × ℝ => ∫⁻ z, (p.1 : Measure ℂ) {z} ∂P91.lenKer p.1 :=
    (Measurable.lintegral_kernel_prod_right' P91.measurable_atom).comp measurable_fst
  exact (measurableSet_eq_fun (hm _ P91.measurableSet_circle.compl) measurable_const).inter
    ((measurableSet_eq_fun (hm _ MeasurableSet.univ) measurable_snd.ennreal_ofReal).inter
      ((measurableSet_eq_fun ha measurable_const).inter
        (MeasurableSet.biInter ((TopologicalSpace.countable_countableBasis ℂ).mono fun b hb => hb.1)
          fun b hb' => measurableSet_lt measurable_const (hm _ (hb.isOpen hb'.1).measurableSet))))

/-- Joint evaluation of a varying finite measure on a varying Borel set. -/
theorem measurable_mass_of {T : Type} [MeasurableSpace T] {ν : T → FiniteMeasure ℂ} (hν : Measurable ν)
    {S : Set (T × ℂ)} (hS : MeasurableSet S) :
    Measurable fun t => (ν t : Measure ℂ) {z | (t, z) ∈ S} := by
  have e : (fun t => (ν t : Measure ℂ) {z | (t, z) ∈ S}) =
      fun t => (ν t : Measure ℂ) univ * P91.lenKer (ν t) {z | (t, z) ∈ S} :=
    funext fun t => P91.len_smul _ _
  rw [e]
  exact (P91.measurable_mass.comp hν).mul
    (Kernel.measurable_kernel_prodMk_left (κ := P91.lenKer.comap ν hν) hS)

end CriticalFK.P781
