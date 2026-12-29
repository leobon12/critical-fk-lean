import CriticalFK.P202Fibre
import CriticalFK.P202CarpetMeas

/-! The observed layer is fixed in the conditional field law. Equality of
layers is a measurable event, using countably many open-ball hits and labels. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open S10

theorem closed_eq_of_qBall_hits {A B : Set ℂ} (hA : IsClosed A) (hB : IsClosed B)
    (h : ∀ i, (A ∩ P202.qBall i).Nonempty ↔ (B ∩ P202.qBall i).Nonempty) : A = B := by
  have sub {C D : Set ℂ} (hD : IsClosed D)
      (hh : ∀ i, (C ∩ P202.qBall i).Nonempty → (D ∩ P202.qBall i).Nonempty) : C ⊆ D := by
    intro z hz
    by_contra hn
    obtain ⟨i, hi, hiD⟩ := P202.exists_qBall hD.isOpen_compl hn
    obtain ⟨w, hwD, hwi⟩ := hh i ⟨z, hz, hi⟩
    exact hiD hwi hwD
  exact Subset.antisymm (sub hB fun i => (h i).1) (sub hA fun i => (h i).2)

theorem layer_eq_iff (A B : Layer) : A = B ↔ A.label = B.label ∧
    ∀ i, (A.trace ∩ P202.qBall i).Nonempty ↔ (B.trace ∩ P202.qBall i).Nonempty := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ => Iff.rfl⟩
  · rintro ⟨hl, hh⟩
    have ht : A.trace = B.trace := closed_eq_of_qBall_hits A.closed.isClosed B.closed.isClosed hh
    have hc : A.closed = B.closed := TopologicalSpace.Closeds.ext ht
    cases A
    cases B
    congr

theorem measurableSet_layer_eq {Ω : Type*} [MeasurableSpace Ω]
    {F G : Ω → Layer} (hF : Measurable F) (hG : Measurable G) :
    MeasurableSet {ω | F ω = G ω} := by
  simp only [layer_eq_iff, ofPred_and, ofPred_forall]
  refine (measurableSet_eq_fun (P202.measurable_label.comp hF)
    (P202.measurable_label.comp hG)).inter (MeasurableSet.iInter fun i => ?_)
  have h1 := hF (P202.measurable_layer_hit
    (show IsOpen (P202.qBall i) from Metric.isOpen_ball))
  have h2 := hG (P202.measurable_layer_hit
    (show IsOpen (P202.qBall i) from Metric.isOpen_ball))
  convert (h1.inter h2).union (h1.compl.inter h2.compl) using 1
  ext ω
  simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
  tauto

/-- Conditioning a graph coupling on its layer leaves that layer unchanged.
This assertion is simultaneous for the entire closed set and every label. -/
theorem fibre_graph {U : Window} {μ : Measure (Fld U)} {F : Fld U → Layer}
    {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hF : Measurable F) (hP : P = μ.map (fun h => (h, F h))) :
    ∀ᵐ h ∂μ, ∀ᵐ k ∂P202.fibre U P (F h), F k = F h := by
  have hm : Measurable (fun h => (h, F h)) := measurable_id.prodMk hF
  have he : MeasurableSet {x : Fld U × Layer | F x.1 = x.2} :=
    measurableSet_layer_eq (hF.comp measurable_fst) measurable_snd
  have hg : ∀ᵐ x ∂P, F x.1 = x.2 := by
    rw [hP]
    exact (ae_map_iff hm.aemeasurable he).2 (ae_of_all _ fun _ => rfl)
  have hs : ∀ᵐ x ∂P.map Prod.swap, F x.2 = x.1 :=
    (ae_map_iff measurable_swap.aemeasurable
      (measurableSet_layer_eq (hF.comp measurable_snd) measurable_fst)).2 hg
  rw [← P202.fibre_joint] at hs
  have hh := ae_of_ae_map measurable_snd.aemeasurable (Measure.ae_ae_of_ae_compProd hs)
  have heq := congrArg (fun Q : Measure (Fld U × Layer) => ae Q) hP
  exact ae_of_ae_map hm.aemeasurable (heq ▸ hh)

#print axioms measurableSet_layer_eq
#print axioms fibre_graph

end CriticalFK.P38
