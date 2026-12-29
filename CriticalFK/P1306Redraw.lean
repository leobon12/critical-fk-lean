import CriticalFK.P1180
import CriticalFK.P1304

/-! P1306: the walls which miss a bounded window, counted over the field, do not notice that the
noise of this window is drawn again. This is a statement on the intensity kernel, so it holds for
two conditionally independent systems at once. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1306
open S10 P801 P1080 P202 P1180 P206 P1081

/-- The walls with the closed window on one side. -/
def Miss (D : Window) : Set S10.Wall :=
  {W | closure (points D) ⊆ points (sw .left W)} ∪ {W | closure (points D) ⊆ points (sw .right W)}

theorem measurableSet_miss {D : Window} (hD : Bornology.IsBounded (points D)) :
    MeasurableSet (Miss D) :=
  (measurableSet_sub_sw _ hD.isCompact_closure).union (measurableSet_sub_sw _ hD.isCompact_closure)

theorem side_sub_compl (W : S10.Wall) (s : Side) : W.side s ⊆ W.loop.traceᶜ := by
  cases s with
  | left => exact connectedComponentIn_subset _ _
  | right => exact sdiff_subset

theorem sub_off {W : S10.Wall} {D : Window} {s : Side} (h : closure (points D) ⊆ points (sw s W)) :
    ∀ z ∈ points D, pt z ∉ W.loop.trace := fun _ hz =>
  side_sub_compl W s (interior_subset (s := pt ⁻¹' W.side s) (sw_le s W (h (subset_closure hz))))

theorem miss_off {W : S10.Wall} {D : Window} (h : W ∈ Miss D) :
    ∀ z ∈ points D, pt z ∉ W.loop.trace :=
  h.elim (fun h => sub_off h) (fun h => sub_off h)

instance {X Y Z T : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace T] (ρ : Measure Z) [IsProbabilityMeasure ρ] (Ψ : Y × Z → X) (κ : Kernel X T)
    [IsSFiniteKernel κ] : IsSFiniteKernel (P1180.average ρ Ψ κ) := by
  unfold P1180.average; infer_instance

/-- The intensity of the walls which miss `D` reads the kept part of the field. -/
theorem exists_kept_kernel {p : Bool} {Q : Measure WallSample} (hQ : PreliminaryCoupling p Q)
    (hs : ∀ᵐ x ∂Q, ∀ W, Occurs x.2 W → SmallCarpet ⊤ (pt ⁻¹' W.loop.trace))
    {K : Kernel AuxiliaryField WallSystem} [IsMarkovKernel K] (hK : auxiliaryLaw.compProd K = Q)
    {D : Window} (hD : Bornology.IsBounded (points D)) (P : AuxiliaryProjection D) :
    ∃ A : Kernel AuxiliaryField S10.Wall, IsSFiniteKernel A ∧
      ∀ᵐ J ∂auxiliaryLaw, (countedKernel K J).restrict (Miss D) = A (resid P J) := by
  have := P206.wall_standardBorel
  have hsig : SigmaFinite ((wallCampbell Q).map Prod.snd) := hQ.2.2.2.2.2.2.2.2.2
  let ν := (wallCampbell Q).map Prod.snd
  let C : ℕ → Set S10.Wall := fun n => Miss D ∩ disjointed (spanningSets ν) n
  have hdm : ∀ n, MeasurableSet (disjointed (spanningSets ν) n) :=
    MeasurableSet.disjointed (measurableSet_spanningSets ν)
  have hC : ∀ n, MeasurableSet (C n) := fun n => (measurableSet_miss hD).inter (hdm n)
  have hU : Miss D = ⋃ n, C n := by
    rw [← inter_iUnion, iUnion_disjointed, iUnion_spanningSets, inter_univ]
  have hdis : Pairwise (Function.onFun Disjoint C) := fun i j h =>
    (disjoint_disjointed _ h).mono inter_subset_right inter_subset_right
  have key : ∀ n, ∀ᵐ J ∂auxiliaryLaw, (countedKernel K J).restrict (C n) =
      P1180.average (noiseLaw P) glue ((countedKernel K).restrict (hC n)) (resid P J) := by
    intro n
    have hfin : wallCampbell Q (Prod.snd ⁻¹' C n) < ∞ := by
      rw [← Measure.map_apply measurable_snd (hC n)]
      exact (measure_mono (inter_subset_right.trans (disjointed_subset _ _))).trans_lt
        (measure_spanningSets_lt_top ν n)
    have hf : (auxiliaryLaw.compProd ((countedKernel K).restrict (hC n))) univ < ∞ := by
      rw [window_intensity hK (hC n), Measure.map_apply (measurable_fst.fst.prodMk measurable_snd)
        MeasurableSet.univ, preimage_univ, P1013.wallWindow, Measure.restrict_apply_univ]
      exact hfin
    have h := intensity_reads (measurable_resid P) (measurable_noise P) measurable_glue
      (indep_law P) (glue_noise P) ((countedKernel K).restrict (hC n)) hf
      (window_invariant hQ hs hK (LQGMetric.zbAdmissible_of_isBounded hD) P (hC n) hfin
        fun W hW => miss_off hW.1)
    filter_upwards [h] with J h1
    rw [← h1, Kernel.restrict_apply]
  refine ⟨Kernel.sum fun n => P1180.average (noiseLaw P) glue ((countedKernel K).restrict (hC n)),
    inferInstance, ?_⟩
  filter_upwards [ae_all_iff.2 key] with J hJ
  rw [hU, Measure.restrict_iUnion hdis hC, Kernel.sum_apply]
  congr 1
  funext n
  exact hJ n

/-- Draw the noise of the window again, keep the counted object. -/
def redraw {D : Window} (P : AuxiliaryProjection D) {T : Type} (q : (AuxiliaryField × T) × PlaneField) :
    AuxiliaryField × T := (glue (resid P q.1.1, q.2), q.1.2)

theorem measurable_redraw {D : Window} (P : AuxiliaryProjection D) {T : Type} [MeasurableSpace T] :
    Measurable (redraw P (T := T)) :=
  (measurable_glue.comp (((measurable_resid P).comp measurable_fst.fst).prodMk measurable_snd)).prodMk
    measurable_fst.snd

/-- **An intensity which reads the kept part does not notice the new noise.** -/
theorem redraw_law {D : Window} (P : AuxiliaryProjection D) {T : Type} [MeasurableSpace T]
    (κ A : Kernel AuxiliaryField T) [IsSFiniteKernel κ] [IsSFiniteKernel A]
    (h : ∀ᵐ J ∂auxiliaryLaw, κ J = A (resid P J)) :
    ((auxiliaryLaw.compProd κ).prod (noiseLaw P)).map (redraw P) = auxiliaryLaw.compProd κ := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hm := hF.comp (measurable_redraw P (T := T))
  let G : AuxiliaryField × PlaneField → ℝ≥0∞ := fun q => ∫⁻ t, F (glue q, t) ∂A q.1
  have hG : Measurable G := by
    have h1 : Measurable fun q : (AuxiliaryField × PlaneField) × T => F (glue q.1, q.2) :=
      hF.comp ((measurable_glue.comp measurable_fst).prodMk measurable_snd)
    exact h1.lintegral_kernel_prod_right' (κ := A.comap Prod.fst measurable_fst)
  have e1 : ∫⁻ x, F x ∂auxiliaryLaw.compProd κ = ∫⁻ J, G (resid P J, P.map J.rep) ∂auxiliaryLaw := by
    rw [Measure.lintegral_compProd hF]
    refine lintegral_congr_ae (h.mono fun J hJ => ?_)
    simp only [G, hJ, glue_noise]
  have e2 : ∫⁻ J, G (resid P J, P.map J.rep) ∂auxiliaryLaw =
      ∫⁻ J, ∫⁻ z, G (resid P J, z) ∂noiseLaw P ∂auxiliaryLaw := by
    rw [← lintegral_map (f := G) hG ((measurable_resid P).prodMk (measurable_noise P)), indep_law P,
      lintegral_prod _ hG.aemeasurable, lintegral_map hG.lintegral_prod_right' (measurable_resid P)]
  rw [lintegral_map hF (measurable_redraw P), e1, e2]
  have hm' : Measurable fun q : (AuxiliaryField × T) × PlaneField => F (redraw P q) := hm
  rw [lintegral_prod _ hm'.aemeasurable, Measure.lintegral_compProd hm'.lintegral_prod_right']
  refine lintegral_congr_ae (h.mono fun J hJ => ?_)
  simp only [G, hJ, redraw]
  exact lintegral_lintegral_swap (hF.comp ((measurable_glue.comp (measurable_const.prodMk
    measurable_snd)).prodMk measurable_fst)).aemeasurable

end CriticalFK.P1306
