import CriticalFK.P1180Fibre
import CriticalFK.P1081Records
import CriticalFK.P204Kernels

/-! P1180: the counting intensity over a finite window of walls reads the local field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall joint
open LQGMetric LQGMetric.Blueprint
open scoped ENNReal

namespace CriticalFK.P1180
open S10 P1013 P1075 P206 P1081

instance (K : Kernel AuxiliaryField WallSystem) [IsMarkovKernel K] : IsSFiniteKernel (countedKernel K) := by
  unfold countedKernel; infer_instance

/-- The counting kernel is the intensity of the counted walls. -/
theorem counted_intensity {Q : Measure WallSample} {K : Kernel AuxiliaryField WallSystem} [IsMarkovKernel K]
    (hK : auxiliaryLaw.compProd K = Q) :
    auxiliaryLaw.compProd (countedKernel K) = (wallCampbell Q).map fun x => (x.1.1, x.2) := by
  have he : auxiliaryLaw.compProd K = Q.map id := by rw [Measure.map_id]; exact hK
  unfold countedKernel
  rw [P204.counted_readout _ _ _ id measurable_id he _ P203.measurableSet_wallSlot _ P203.measurable_selectedWall,
    wallCampbell, Measure.map_sum (measurable_fst.fst.prodMk measurable_snd).aemeasurable]
  congr 1
  funext n
  have hm : Measurable (fun x : WallSample => (x, selectedWall x.2 n)) :=
    measurable_id.prodMk ((P203.measurable_selectedWall n).comp measurable_snd)
  rw [Measure.map_map (measurable_fst.fst.prodMk measurable_snd) hm]
  rfl

theorem window_intensity {Q : Measure WallSample} {K : Kernel AuxiliaryField WallSystem} [IsMarkovKernel K]
    (hK : auxiliaryLaw.compProd K = Q) {E : Set S10.Wall} (hE : MeasurableSet E) :
    auxiliaryLaw.compProd ((countedKernel K).restrict hE) = (wallWindow Q E).map fun x => (x.1.1, x.2) := by
  have hm : Measurable fun x : PalmSample => (x.1.1, x.2) := measurable_fst.fst.prodMk measurable_snd
  have h : auxiliaryLaw.compProd ((countedKernel K).restrict hE) =
      (auxiliaryLaw.compProd (countedKernel K)).restrict (Prod.snd ⁻¹' E) :=
    P204.compProd_restrict_target _ _ hE
  rw [h, counted_intensity hK, Measure.restrict_map hm (measurable_snd hE)]
  rfl

variable {p : Bool} {Q : Measure WallSample}

/-- The counted wall does not notice the new noise. -/
theorem window_invariant (hQ : PreliminaryCoupling p Q)
    (hs : ∀ᵐ x ∂Q, ∀ W, Occurs x.2 W → SmallCarpet ⊤ (pt ⁻¹' W.loop.trace))
    {K : Kernel AuxiliaryField WallSystem} [IsMarkovKernel K] (hK : auxiliaryLaw.compProd K = Q)
    {V : Window} (hV : ZBAdmissible V) (P : AuxiliaryProjection V)
    {E : Set S10.Wall} (hE : MeasurableSet E) (hfin : wallCampbell Q (Prod.snd ⁻¹' E) < ∞)
    (hVE : ∀ W ∈ E, ∀ z ∈ points V, pt z ∉ W.loop.trace)
    (A : Set AuxiliaryField) (B : Set S10.Wall) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ q, ∫⁻ z, (A ×ˢ B).indicator 1 (glue (resid P q.1, z), q.2) ∂noiseLaw P
        ∂(auxiliaryLaw.compProd ((countedKernel K).restrict hE)) =
      (auxiliaryLaw.compProd ((countedKernel K).restrict hE)) (A ×ˢ B) := by
  obtain ⟨L, hm, he⟩ := exists_measurable_lift hQ
  have := joint_finite (L := L) hfin
  have hred : Measurable (reduceField (U := ⊤) commonPeriod) := Lib.N21_2Fin.measurable_reduce commonPeriod
  have hpr : Measurable fun x : PalmSample => (x.1.1, x.2) := measurable_fst.fst.prodMk measurable_snd
  have hpL : Measurable fun x : PalmSample => (x.2, L x) := measurable_snd.prodMk hm
  let I : AuxiliaryField × S10.Wall → ℝ≥0∞ := (A ×ˢ B).indicator 1
  have hI : Measurable I := measurable_one.indicator (hA.prod hB)
  have hl : ∀ᵐ x ∂wallWindow Q E, IsRealLift x.1.1 (L x) :=
    ae_restrict_of_ae ((ae_lift hQ he (R := fun _ => True) (ae_of_all _ fun _ _ _ => trivial)).mono fun x hx => hx.1)
  have m1 : Measurable fun q : (AuxiliaryField × S10.Wall) × PlaneField => I (glue (resid P q.1.1, q.2), q.1.2) :=
    hI.comp ((measurable_glue.comp (((measurable_resid P).comp measurable_fst.fst).prodMk measurable_snd)).prodMk
      measurable_fst.snd)
  have m2 : Measurable fun q : (S10.Wall × PlaneField) × PlaneField =>
      I (reduceField commonPeriod (q.1.2 - P.map q.1.2 + q.2), q.1.1) :=
    hI.comp ((hred.comp ((measurable_move P).comp (measurable_fst.snd.prodMk measurable_snd))).prodMk measurable_fst.fst)
  have m3 : Measurable fun y : S10.Wall × PlaneField => I (reduceField commonPeriod y.2, y.1) :=
    hI.comp ((hred.comp measurable_snd).prodMk measurable_fst)
  rw [window_intensity hK hE]
  have s1 : ∫⁻ q, ∫⁻ z, I (glue (resid P q.1, z), q.2) ∂noiseLaw P ∂((wallWindow Q E).map fun x => (x.1.1, x.2)) =
      ∫⁻ y, ∫⁻ z, I (reduceField commonPeriod (y.2 - P.map y.2 + z), y.1) ∂noiseLaw P ∂joint Q L E := by
    rw [lintegral_map m1.lintegral_prod_right' hpr]
    unfold P1075.joint
    rw [lintegral_map m2.lintegral_prod_right' hpL]
    refine lintegral_congr_ae ?_
    filter_upwards [hl] with x hx
    simp only [glue_resid P hx]
  have s2 : ∫⁻ y, ∫⁻ z, I (reduceField commonPeriod (y.2 - P.map y.2 + z), y.1) ∂noiseLaw P ∂joint Q L E =
      ∫⁻ y, I (reduceField commonPeriod y.2, y.1) ∂joint Q L E := by
    rw [← kernel_joint Q L E, Measure.lintegral_compProd m2.lintegral_prod_right', Measure.lintegral_compProd m3]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_resample hQ hm he hs hV P hE hfin hVE] with W hW
    have m4 : Measurable fun T : PlaneField => I (reduceField commonPeriod T, W) :=
      hI.comp (hred.prodMk measurable_const)
    have m5 := m4.comp (measurable_move P)
    calc ∫⁻ T, ∫⁻ z, I (reduceField commonPeriod (T - P.map T + z), W) ∂noiseLaw P ∂fieldKernel Q L E W
        = ∫⁻ q, I (reduceField commonPeriod (q.1 - P.map q.1 + q.2), W)
            ∂(fieldKernel Q L E W).prod (noiseLaw P) := (lintegral_prod _ m5.aemeasurable).symm
      _ = ∫⁻ T, I (reduceField commonPeriod T, W)
            ∂((fieldKernel Q L E W).prod (noiseLaw P)).map (fun q => q.1 - P.map q.1 + q.2) :=
          (lintegral_map m4 (measurable_move P)).symm
      _ = _ := by rw [hW]
  have s3 : ∫⁻ y, I (reduceField commonPeriod y.2, y.1) ∂joint Q L E =
      ((wallWindow Q E).map fun x => (x.1.1, x.2)) (A ×ˢ B) := by
    rw [← lintegral_indicator_one (hA.prod hB), lintegral_map hI hpr]
    unfold P1075.joint
    rw [lintegral_map m3 hpL]
    refine lintegral_congr_ae ?_
    filter_upwards [hl] with x hx
    show I (reduceField commonPeriod (L x), x.2) = I (x.1.1, x.2)
    rw [show reduceField commonPeriod (L x) = x.1.1 from hx]
  exact s1.trans (s2.trans s3)

/-- **The intensity over a finite window of walls reads the field near them.** -/
theorem window_local (hQ : PreliminaryCoupling p Q)
    (hs : ∀ᵐ x ∂Q, ∀ W, Occurs x.2 W → SmallCarpet ⊤ (pt ⁻¹' W.loop.trace))
    {K : Kernel AuxiliaryField WallSystem} [IsMarkovKernel K] (hK : auxiliaryLaw.compProd K = Q)
    {U O : Window} (hne : (points O).Nonempty) (hOc : IsCompact (closure (points O)))
    (hOU : closure (points O) ⊆ points U)
    {E : Set S10.Wall} (hE : MeasurableSet E) (hfin : wallCampbell Q (Prod.snd ⁻¹' E) < ∞)
    (hEO : ∀ W ∈ E, W.loop.trace ⊆ onSphere O) :
    ∃ A : Kernel (LocalAuxiliaryField U) S10.Wall,
      ∀ᵐ J ∂auxiliaryLaw, (countedKernel K J).restrict E = A (localField U J) := by
  have := P206.wall_standardBorel
  let V : Window := ⟨(closure (points O))ᶜ, isClosed_closure.isOpen_compl⟩
  have hVc : (points V)ᶜ = closure (points O) := compl_compl _
  obtain ⟨c, hc⟩ := hne
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 O.isOpen c hc
  have hV : ZBAdmissible V := Lib.N22_1.zbAdmissible_of_disjoint_ball hr
    (disjoint_left.2 fun z hz hz' => hz (subset_closure (hb hz')))
  have hd : Disjoint (points O) (closure (points V)) := by
    refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz' _ O.isOpen hz
    exact hw' (subset_closure hw)
  obtain ⟨ε, hε, hT⟩ := hOc.exists_thickening_subset_open U.isOpen hOU
  obtain ⟨P⟩ := exists_auxiliaryProjection V hV
  obtain ⟨D, hD, hDe⟩ := exists_decoder (U := U) P hV hε (by rw [hVc]; exact hT) ⟨c, hc⟩
    (fun z hz => hOU (subset_closure hz)) hd
  have hVE : ∀ W ∈ E, ∀ z ∈ points V, pt z ∉ W.loop.trace := by
    intro W hW z hz hz'
    obtain ⟨w, hw, hwz⟩ := hEO W hW hz'
    have : w = z := OnePoint.coe_injective hwz
    exact hz (this ▸ subset_closure hw)
  have hf : (auxiliaryLaw.compProd ((countedKernel K).restrict hE)) univ < ∞ := by
    rw [window_intensity hK hE, Measure.map_apply (measurable_fst.fst.prodMk measurable_snd) MeasurableSet.univ,
      preimage_univ, wallWindow, Measure.restrict_apply_univ]
    exact hfin
  have h := intensity_reads (measurable_resid P) (measurable_noise P) measurable_glue (indep_law P) (glue_noise P)
    ((countedKernel K).restrict hE) hf (window_invariant hQ hs hK hV P hE hfin hVE)
  refine ⟨(average (noiseLaw P) glue ((countedKernel K).restrict hE)).comap D hD, ?_⟩
  filter_upwards [h, hDe] with J h1 h2
  rw [Kernel.comap_apply, ← h2, ← h1, Kernel.restrict_apply]

end CriticalFK.P1180
