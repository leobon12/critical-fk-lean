import CriticalFK.P38LayerFibre

/-! Transfer almost-sure statements from the conditional field laws to the
original graph coupling, retaining the observed random layer. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open S10

theorem ae_graph_of_fibre {U : Window} {μ : Measure (Fld U)} {F : Fld U → Layer}
    {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hF : Measurable F) (hP : P = μ.map (fun h => (h, F h)))
    {E : Set (Layer × Fld U)} (hE : MeasurableSet E)
    (h : ∀ᵐ x ∂P, ∀ᵐ k ∂P202.fibre U P x.2, (x.2, k) ∈ E) :
    ∀ᵐ k ∂μ, (F k, k) ∈ E := by
  have hm : MeasurableSet {A : Layer | ∀ᵐ k ∂P202.fibre U P A, (A, k) ∈ E} := by
    simp only [ae_iff]
    exact measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left hE.compl)
      measurable_const
  have ha := (ae_map_iff measurable_snd.aemeasurable hm).2 h
  have hj := Measure.ae_compProd_of_ae_ae hE ha
  rw [P202.fibre_joint] at hj
  have hg := ae_of_ae_map measurable_swap.aemeasurable hj
  have he := congrArg (fun Q : Measure (Fld U × Layer) => ae Q) hP
  exact ae_of_ae_map (measurable_id.prodMk hF).aemeasurable (he ▸ hg)

/-- The same implication holds for a completed-measurable event. In
particular, geometric analytic events need not be asserted to be Borel. -/
theorem ae_graph_of_fibre_null {U : Window} {μ : Measure (Fld U)} {F : Fld U → Layer}
    {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hF : Measurable F) (hP : P = μ.map (fun h => (h, F h)))
    {E : Set (Layer × Fld U)} (hE : NullMeasurableSet E (P.map Prod.swap))
    (h : ∀ᵐ x ∂P, ∀ᵐ k ∂P202.fibre U P x.2, (x.2, k) ∈ E) :
    ∀ᵐ k ∂μ, (F k, k) ∈ E := by
  obtain ⟨B, hBE, hB, he⟩ := hE.compl.exists_measurable_subset_ae_eq
  have hb : ∀ᵐ x ∂P, ∀ᵐ k ∂P202.fibre U P x.2, (x.2, k) ∈ Bᶜ := by
    filter_upwards [h] with x hx
    filter_upwards [hx] with k hk
    exact fun hbk => hBE hbk hk
  have hbg := ae_graph_of_fibre hF hP hB.compl hb
  have heg := ae_of_ae_map measurable_swap.aemeasurable he
  have heP := congrArg (fun Q : Measure (Fld U × Layer) => ae Q) hP
  have heg' := ae_of_ae_map (measurable_id.prodMk hF).aemeasurable (heP ▸ heg)
  filter_upwards [hbg, heg'] with k hk heq
  exact not_not.mp fun hn => hk ((iff_of_eq heq).mpr hn)

#print axioms ae_graph_of_fibre
#print axioms ae_graph_of_fibre_null

end CriticalFK.P38
