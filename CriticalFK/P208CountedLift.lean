import CriticalFK.P208RelativeLift
import CriticalFK.P208ExteriorCount
import CriticalFK.P208LoopBound
import CriticalFK.P208MarkedLayer

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10 P202

/-- The quotient-field marginal of a finite wall Palm window has no new
null sets relative to the original auxiliary field law. -/
theorem jl_field_class_ac (hb : S10.U6_1b) (p : Bool) {E : Set Wall}
    (hfin : cam p (Prod.snd ⁻¹' E) < ⊤) [IsFiniteMeasure (jl p E)] :
    (jl p E).map (fun x => reduceField commonPeriod x.2) ≪ auxiliaryLaw := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hzero
  have ha : ∀ᵐ J ∂auxiliaryLaw, J ∉ A := measure_eq_zero_iff_ae_notMem.mp hzero
  have h := ae_wall_field_of hb p hfin ha
  have hm : Measurable (fun x : Wall × PlaneField => reduceField commonPeriod x.2) :=
    (Lib.N22_1Fin.measurable_reduceField commonPeriod).comp measurable_snd
  rw [Measure.map_apply hm hA, ← lk_joint]
  apply measure_eq_zero_iff_ae_notMem.mpr
  exact Measure.ae_compProd_of_ae_ae (hm hA).compl h

/-- A finite real-field law with an absolutely continuous quotient
marginal may be counted using the original loop intensity. -/
theorem realLiftCount_class_ac (hb : S10.U6_1b) (q : Bool)
    (μ : Measure PlaneField) [IsFiniteMeasure μ]
    (hac : μ.map (reduceField commonPeriod) ≪ auxiliaryLaw)
    {F : Set Wall} (hF : MeasurableSet F) :
    (μ.compProd (realLiftCount q hF)).map
      (fun x => (reduceField commonPeriod x.1, x.2)) ≪
        auxiliaryLaw.compProd (loopIntensity q) := by
  let : IsSFiniteKernel (loopIntensity q) := (hb q).2.2.2.1.1
  rw [map_compProd_readout μ (Lib.N22_1Fin.measurable_reduceField commonPeriod)
    (realLiftCount q hF) (finitePart ((loopIntensity q).restrict hF))
    (ae_of_all _ fun _ => rfl)]
  apply hac.compProd
  exact ae_of_all _ fun J => by
    change finitePart ((loopIntensity q).restrict hF) J ≪ loopIntensity q J
    rw [finitePart_apply]
    split_ifs
    · exact Measure.restrict_le_self.absolutelyContinuous
    · exact Measure.AbsolutelyContinuous.zero _

/-- The inner Palm lift is almost measurable and valid under the
actual counted real-field law, before any avoidance restriction. -/
theorem realLiftCount_good (hb : S10.U6_1b) (q : Bool)
    (μ : Measure PlaneField) [IsFiniteMeasure μ]
    (hac : μ.map (reduceField commonPeriod) ≪ auxiliaryLaw)
    {F : Set Wall} (hF : MeasurableSet F) :
    AEMeasurable (fun x : PlaneField × Wall =>
      liftAtWall (reduceField commonPeriod x.1) x.2) (μ.compProd (realLiftCount q hF)) ∧
    ∀ᵐ x ∂μ.compProd (realLiftCount q hF), x.2.Valid ∧ x.2 ∈ F ∧
      LiftAtWall (reduceField commonPeriod x.1) x.2
        (liftAtWall (reduceField commonPeriod x.1) x.2) := by
  have hπ : Measurable (fun x : PlaneField × Wall =>
      (reduceField commonPeriod x.1, x.2)) :=
    ((Lib.N22_1Fin.measurable_reduceField commonPeriod).comp measurable_fst).prodMk measurable_snd
  have hca := realLiftCount_class_ac hb q μ hac hF
  refine ⟨((loop_intensity_lift_aem hb q).mono_ac hca).comp_measurable hπ, ?_⟩
  have hv := ae_of_ae_map hπ.aemeasurable (hca.ae_le (ae_loop_intensity_valid hb q))
  have hmem : ∀ᵐ x ∂μ.compProd (realLiftCount q hF), x.2 ∈ F := by
    apply Measure.ae_compProd_of_ae_ae (measurable_snd hF)
    exact ae_of_all _ fun T => by
      change ∀ᵐ W ∂finitePart ((loopIntensity q).restrict hF) (reduceField commonPeriod T), W ∈ F
      rw [finitePart_apply]
      split_ifs
      · exact ae_restrict_mem hF
      · simp
  filter_upwards [hv, hmem] with x hx hmem using ⟨hx.1, hmem, hx.2⟩

/-- Almost measurability on a joint experiment descends to its kernels.
This uses one measurable version on the joint space. -/
theorem aemeasurable_in_kernel {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) [SFinite μ] (K : Kernel X Y) [IsSFiniteKernel K]
    {f : X × Y → Z} (hf : AEMeasurable f (μ.compProd K)) :
    ∀ᵐ x ∂μ, AEMeasurable (fun y => f (x, y)) (K x) := by
  filter_upwards [Measure.ae_ae_of_ae_compProd hf.ae_eq_mk] with x hx
  exact ⟨fun y => hf.mk f (x, y), hf.measurable_mk.comp measurable_prodMk_left, hx⟩

/-- The same validity and measurability hold in almost every original
outer-wall fibre. In particular the relative lift is a legitimate mark
when both counted walls are retained. -/
theorem ae_realLiftCount_good (hb : S10.U6_1b) (p q : Bool) {E : Set Wall}
    (hfin : cam p (Prod.snd ⁻¹' E) < ⊤) [IsFiniteMeasure (jl p E)]
    {F : Set Wall} (hF : MeasurableSet F) :
    ∀ᵐ W ∂(jl p E).fst,
      AEMeasurable (fun x : PlaneField × Wall =>
        liftAtWall (reduceField commonPeriod x.1) x.2)
          ((lk p E W).compProd (realLiftCount q hF)) ∧
      ∀ᵐ x ∂(lk p E W).compProd (realLiftCount q hF), x.2.Valid ∧ x.2 ∈ F ∧
        LiftAtWall (reduceField commonPeriod x.1) x.2
          (liftAtWall (reduceField commonPeriod x.1) x.2) := by
  let η := realLiftCount q hF
  let μ := (jl p E).map Prod.snd
  have hac : μ.map (reduceField commonPeriod) ≪ auxiliaryLaw := by
    rw [Measure.map_map (Lib.N22_1Fin.measurable_reduceField commonPeriod) measurable_snd]
    exact jl_field_class_ac hb p hfin
  obtain ⟨hm, hv⟩ := realLiftCount_good hb q μ hac hF
  let M := (jl p E).compProd (η.comap Prod.snd measurable_snd)
  have hr : Measurable (fun x : (Wall × PlaneField) × Wall => (x.1.2, x.2)) :=
    measurable_fst.snd.prodMk measurable_snd
  have he : M.map (fun x => (x.1.2, x.2)) = μ.compProd η :=
    map_compProd_readout (jl p E) measurable_snd _ η (ae_of_all _ fun _ => rfl)
  have hm' : AEMeasurable (fun x : (Wall × PlaneField) × Wall =>
      liftAtWall (reduceField commonPeriod x.1.2) x.2) M := by
    rw [← he] at hm
    exact hm.comp_measurable hr
  have hv' : ∀ᵐ x ∂M, x.2.Valid ∧ x.2 ∈ F ∧
      LiftAtWall (reduceField commonPeriod x.1.2) x.2
        (liftAtWall (reduceField commonPeriod x.1.2) x.2) := by
    rw [← he] at hv
    exact ae_of_ae_map hr.aemeasurable hv
  let K := (lk p E).compProd (η.comap Prod.snd measurable_snd)
  have hM : ((jl p E).fst.compProd K).map
      (fun x => ((x.1, x.2.1), x.2.2)) = M := by
    change ((jl p E).fst.compProd K).map MeasurableEquiv.prodAssoc.symm = M
    dsimp only [K]
    rw [Measure.compProd_assoc, lk_joint]
  have hm'' : AEMeasurable (fun x : Wall × (PlaneField × Wall) =>
      liftAtWall (reduceField commonPeriod x.2.1) x.2.2) ((jl p E).fst.compProd K) := by
    rw [← hM] at hm'
    exact hm'.comp_measurable (by fun_prop)
  have hv'' : ∀ᵐ x ∂(jl p E).fst.compProd K, x.2.2.Valid ∧ x.2.2 ∈ F ∧
      LiftAtWall (reduceField commonPeriod x.2.1) x.2.2
        (liftAtWall (reduceField commonPeriod x.2.1) x.2.2) := by
    rw [← hM] at hv'
    exact ae_of_ae_map (by fun_prop) hv'
  have hma := aemeasurable_in_kernel (jl p E).fst K hm''
  have hva := Measure.ae_ae_of_ae_compProd hv''
  filter_upwards [hma, hva] with W hmW hvW
  have hKW : K W = (lk p E W).compProd η := by
    dsimp only [K]
    rw [Kernel.compProd_apply_eq_compProd_sectR]
    congr 1
  simpa only [hKW, η] using And.intro hmW hvW

end CriticalFK.P208
