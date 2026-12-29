import CriticalFK.P208OutsideCount
import CriticalFK.P208FiniteVersion

noncomputable section
open MeasureTheory ProbabilityTheory Set
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10 P202

/-- The local intensity, with only infinite-mass junk values removed,
read from a real field in the exterior side. -/
def exteriorCount {H U : Window} (hHU : H ≤ U)
    (K : Kernel (LocalAuxiliaryField H) Wall) : Kernel (Fld U) Wall :=
  (finitePart K).comap (fun T => reduceField commonPeriod (restrictField H T))
    ((Lib.N22_1Fin.measurable_reduceField commonPeriod).comp
      (Lib.N25_2.measurable_restrictField hHU))

/-- The same intensity read from a full real lift. -/
def realLiftCount (q : Bool) {F : Set Wall} (hF : MeasurableSet F) :
    Kernel PlaneField Wall :=
  (finitePart ((loopIntensity q).restrict hF)).comap (reduceField commonPeriod)
    (Lib.N22_1Fin.measurable_reduceField commonPeriod)

instance exteriorCount_sfinite {H U : Window} (hHU : H ≤ U)
    (K : Kernel (LocalAuxiliaryField H) Wall) :
    IsSFiniteKernel (exteriorCount hHU K) := by unfold exteriorCount; infer_instance

instance realLiftCount_sfinite (q : Bool) {F : Set Wall} (hF : MeasurableSet F) :
    IsSFiniteKernel (realLiftCount q hF) := by unfold realLiftCount; infer_instance

/-- An uncapped exterior count preserves the full Gaussian interior law.
Finite-part modification commutes with the local version, so this does
not select an event using the interior field. -/
theorem exterior_count_product (hb : S10.U6_1b) (hl : S10.L6_2)
    (p q : Bool) {E : Set Wall} (hE : MeasurableSet E)
    (hfin : cam p (Prod.snd ⁻¹' E) < ⊤) [IsFiniteMeasure (jl p E)]
    (H : Window) {F : Set Wall} (hF : MeasurableSet F)
    (hFH : ∀ V ∈ F, V.loop.trace ⊆ onSphere H) :
    ∃ K : Kernel (LocalAuxiliaryField H) Wall,
      (∀ᵐ J ∂auxiliaryLaw, (loopIntensity q).restrict hF J = K (localField H J)) ∧
      ∀ᵐ W ∂(jl p E).fst, ∀ (s : Side) (hH : H ≤ sideWindow W s.opp),
        ((lk p E W).compProd (realLiftCount q hF)).map
          (fun x => (restrictField (sideWindow W s) x.1,
            (restrictField (sideWindow W s.opp) x.1, x.2))) =
        (gffLaw (sideWindow W s) (fun _ => W.datum s)).prod
          ((gffLaw (sideWindow W s.opp) (fun _ => W.datum s.opp)).compProd
            (exteriorCount hH K)) := by
  obtain ⟨K, hK⟩ := loop_window_local hl q H hF hFH
  refine ⟨K, hK, ?_⟩
  filter_upwards [ae_wall_field_of hb p hfin hK,
    ae_all_iff.2 (fun s => two_side_product_side hb p hE hfin s),
    ae_all_iff.2 (fun s => side_law hb p hE hfin s)] with W hlocal hprod hside
  intro s hH
  have : IsProbabilityMeasure (gffLaw (sideWindow W s) (fun _ => W.datum s)) := by
    rw [← (hside s).2]; infer_instance
  have : IsProbabilityMeasure (gffLaw (sideWindow W s.opp) (fun _ => W.datum s.opp)) := by
    rw [← (hside s.opp).2]; infer_instance
  apply map_compProd_local_product _ _ _
    (Lib.N25_2.measurable_restrictField le_top)
    (Lib.N25_2.measurable_restrictField le_top) (hprod s)
  filter_upwards [hlocal] with T hT
  change finitePart ((loopIntensity q).restrict hF) (reduceField commonPeriod T) =
    finitePart K (reduceField commonPeriod
      (restrictField H (restrictField (sideWindow W s.opp) T)))
  rw [← localField_reduce_restrict H (sideWindow W s.opp) hH T]
  exact finitePart_congr hT

/-- In a finite Campbell window, the finite-part lift intensity is the
original intensity almost everywhere under every counted-wall fibre.
It removes no finite counts and imposes no field-dependent cap. -/
theorem realLiftCount_eq_ae (hb : S10.U6_1b) (p q : Bool)
    {E : Set Wall} (hfin : cam p (Prod.snd ⁻¹' E) < ⊤)
    [IsFiniteMeasure (jl p E)] {F : Set Wall} (hF : MeasurableSet F)
    [IsFiniteMeasure (auxiliaryLaw.compProd ((loopIntensity q).restrict hF))] :
    ∀ᵐ W ∂(jl p E).fst, ∀ᵐ T ∂lk p E W,
      realLiftCount q hF T = ((loopIntensity q) (reduceField commonPeriod T)).restrict F := by
  let : IsSFiniteKernel (loopIntensity q) := (hb q).2.2.2.1.1
  have hmass : ∀ᵐ J ∂auxiliaryLaw, ((loopIntensity q).restrict hF) J univ < ⊤ := by
    apply ae_lt_top (((loopIntensity q).restrict hF).measurable_coe .univ)
    have he : (∫⁻ J, ((loopIntensity q).restrict hF) J univ ∂auxiliaryLaw) =
        (auxiliaryLaw.compProd ((loopIntensity q).restrict hF)) univ := by
      rw [Measure.compProd_apply .univ]
      rfl
    rw [he]
    exact measure_ne_top _ _
  filter_upwards [ae_wall_field_of hb p hfin hmass] with W hW
  filter_upwards [hW] with T hT
  exact finitePart_eq _ hT

end CriticalFK.P208
