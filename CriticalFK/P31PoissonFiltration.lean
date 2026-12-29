import CriticalFK.P31SignedLevy
import CriticalFK.P31TransportIntensity

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

def pastAtoms (t : ℝ≥0) (ν : Measure JumpSpace) : Measure JumpSpace :=
  ν.restrict (Iic t ×ˢ univ)

def futureAtoms (t : ℝ≥0) (ν : Measure JumpSpace) : Measure JumpSpace :=
  ν.restrict (Ioi t ×ˢ univ)

lemma measurable_pastAtoms (t : ℝ≥0) : Measurable (pastAtoms t) :=
  measurable_restrict_measure (measurableSet_Iic.prod .univ)

lemma measurable_futureAtoms (t : ℝ≥0) : Measurable (futureAtoms t) :=
  measurable_restrict_measure (measurableSet_Ioi.prod .univ)

lemma pastAtoms_pastAtoms {s t : ℝ≥0} (hst : s ≤ t) (ν : Measure JumpSpace) :
    pastAtoms s (pastAtoms t ν) = pastAtoms s ν := by
  unfold pastAtoms
  rw [Measure.restrict_restrict (measurableSet_Iic.prod .univ),
    inter_eq_left.mpr (prod_mono (Iic_subset_Iic.mpr hst) subset_rfl)]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The measurable null augmentation of the information in the points up to `t`. -/
def poissonFiltration (N : Ω → Measure JumpSpace) (P : Measure Ω) : Filtration ℝ≥0 mΩ where
  seq t :=
    { MeasurableSet' := fun A => MeasurableSet A ∧ ∃ B,
        MeasurableSet[MeasurableSpace.comap (fun ω => pastAtoms t (N ω)) inferInstance] B ∧
          A =ᵐ[P] B
      measurableSet_empty := ⟨.empty, ∅,
        @MeasurableSet.empty Ω (MeasurableSpace.comap (fun ω => pastAtoms t (N ω)) inferInstance),
        ae_eq_refl _⟩
      measurableSet_compl := fun _ ⟨hA, B, hB, he⟩ =>
        ⟨hA.compl, Bᶜ, @MeasurableSet.compl _ _ _ hB, he.compl⟩
      measurableSet_iUnion := fun f h => by
        choose hm B hB he using h
        exact ⟨.iUnion hm, ⋃ i, B i, @MeasurableSet.iUnion _ _ _ _ _ hB,
          EventuallyEqSet.countable_iUnion he⟩ }
  mono' s t hst A := by
    rintro ⟨hA, B, hB, he⟩
    refine ⟨hA, B, ?_, he⟩
    rcases hB with ⟨C, hC, rfl⟩
    refine ⟨pastAtoms s ⁻¹' C, measurable_pastAtoms s hC, ?_⟩
    ext ω
    simp only [mem_preimage, pastAtoms_pastAtoms hst]
  le' _ _ h := h.1

lemma poissonFiltration_null (N : Ω → Measure JumpSpace) (P : Measure Ω)
    {A : Set Ω} (hA : MeasurableSet A) (h0 : P A = 0) :
    MeasurableSet[poissonFiltration N P 0] A :=
  ⟨hA, ∅,
    @MeasurableSet.empty Ω (MeasurableSpace.comap (fun ω => pastAtoms 0 (N ω)) inferInstance),
    ae_eq_empty.mpr h0⟩

lemma poissonFiltration_readout {N : Ω → Measure JumpSpace} {P : Measure Ω}
    {E : Type*} [MeasurableSpace E] {X : Ω → E} (hm : Measurable X) (t : ℝ≥0)
    {F : Measure JumpSpace → E} (hF : Measurable F)
    (he : X =ᵐ[P] fun ω => F (pastAtoms t (N ω))) :
    Measurable[poissonFiltration N P t] X := by
  intro A hA
  refine ⟨hm hA, (fun ω => F (pastAtoms t (N ω))) ⁻¹' A, ?_, ?_⟩
  · exact ⟨F ⁻¹' A, hF hA, rfl⟩
  · filter_upwards [he] with ω h
    simp only [mem_preimage, h]

lemma poissonFiltration_indep {N : Ω → Measure JumpSpace} {P : Measure Ω}
    {M : Measure JumpSpace} [SigmaFinite M] (hN : MoT.Lev.IsPoisson N M P)
    (hm : Measurable N) (t : ℝ≥0) {E : Type*} [MeasurableSpace E]
    {X : Ω → E} {F : Measure JumpSpace → E} (hF : Measurable F)
    (he : (fun ω => F (futureAtoms t (N ω))) =ᵐ[P] X) :
    Indep (poissonFiltration N P t) (MeasurableSpace.comap X inferInstance) P := by
  have hi := MoT.POIA.indepFun_restrict hN hm.aemeasurable
    (measurableSet_Iic.prod MeasurableSet.univ)
    (measurableSet_Ioi.prod MeasurableSet.univ)
    (Disjoint.set_prod_left (show Disjoint (Iic t) (Ioi t) from
      disjoint_left.mpr fun x ha hb => (not_lt_of_ge (show x ≤ t from ha))
        (show t < x from hb)) _ _)
  have hix : IndepFun (fun ω => pastAtoms t (N ω)) X P :=
    (hi.comp measurable_id hF).congr (ae_eq_refl _) he
  rw [Indep_iff]
  rintro A B ⟨hA, C, hC, heA⟩ hB
  rw [measure_congr (heA.inter (ae_eq_refl B)), measure_congr heA]
  exact (Indep_iff _ _ _).mp hix C B hC hB

end CriticalFK.P31
