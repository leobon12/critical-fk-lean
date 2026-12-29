import CriticalFK.P208CountedLift
import CriticalFK.P208MarkedCount
import CriticalFK.P208LoopCollars

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10 P202 P209

/-- The relative real lift can be retained in each compact-collar local
count identity. The readers are chosen under the counted law, so exceptional
lift choices do not become a new observation of the interior field. -/
theorem realWallGap_marked_collars {H U : Window} (hHU : H ≤ U)
    (μ : Measure PlaneField) [IsFiniteMeasure μ]
    (η : Kernel PlaneField Wall) [IsSFiniteKernel η]
    (K : Kernel (Fld U) Wall) [IsSFiniteKernel K]
    (hk : ∀ᵐ T ∂μ, η T = K (restrictField U T))
    (hm : AEMeasurable (fun x : PlaneField × Wall =>
      liftAtWall (reduceField commonPeriod x.1) x.2) (μ.compProd η))
    (hv : ∀ᵐ x ∂μ.compProd η, x.2.Valid ∧ x.2.loop.trace ⊆ onSphere H ∧
      LiftAtWall (reduceField commonPeriod x.1) x.2
        (liftAtWall (reduceField commonPeriod x.1) x.2))
    (hloc : ∀ F : Finset (ℕ × ℕ), ∃ L : Kernel (Fld (H ⊓ oc F)) Wall,
      IsSFiniteKernel L ∧ ∀ᵐ T ∂μ.map (restrictField U),
        (K.restrict (measurableSet_inside (oc F))) T = L (restrictField (H ⊓ oc F) T)) :
    ∃ G : Fld U × Wall → ℝ, ∃ hG : Measurable G,
      (∀ᵐ x ∂μ.compProd η, G (restrictField U x.1, x.2) = realWallGap x.1 x.2) ∧
      ∀ F : Finset (ℕ × ℕ), ∃ L : Kernel (Fld (H ⊓ oc F)) (Wall × ℝ),
        IsSFiniteKernel L ∧ ∀ᵐ T ∂μ.map (restrictField U),
          ((markCount K hG).restrict
            (measurable_fst (measurableSet_inside (oc F)))) T =
              L (restrictField (H ⊓ oc F) T) := by
  let := P206.wall_standardBorel
  let : StandardBorelSpace PlaneField := standardBorelSpace_distOn _
  let : StandardBorelSpace (Fld U) := standardBorelSpace_distOn _
  obtain ⟨G, hG, hg⟩ := realWallGap_factors hHU (μ.compProd η) hm hv
  refine ⟨G, hG, hg, ?_⟩
  intro F
  let C := H ⊓ oc F
  let V : Set Wall := {W | W.loop.trace ⊆ onSphere (oc F)}
  have hV : MeasurableSet V := measurableSet_inside (oc F)
  let ν := (μ.compProd η).restrict (Prod.snd ⁻¹' V)
  have hv' : ∀ᵐ x ∂ν, x.2.Valid ∧ x.2.loop.trace ⊆ onSphere C ∧
      LiftAtWall (reduceField commonPeriod x.1) x.2
        (liftAtWall (reduceField commonPeriod x.1) x.2) := by
    filter_upwards [ae_restrict_of_ae hv, ae_restrict_mem (measurable_snd hV)] with x hx hxV
    refine ⟨hx.1, ?_, hx.2.2⟩
    dsimp only [C]
    rw [onSphere_inter]
    exact subset_inter hx.2.1 hxV
  obtain ⟨G', hG', hg'⟩ := realWallGap_factors (H := C) le_rfl ν hm.restrict hv'
  obtain ⟨L, hL, he⟩ := hloc F
  letI := hL
  refine ⟨markCount L hG', inferInstance, ?_⟩
  apply markCount_local_restrict (μ.map (restrictField U)) K L hV hG hG' he
  have hr : Measurable (fun x : PlaneField × Wall => (restrictField U x.1, x.2)) :=
    ((P201.res_meas le_top).comp measurable_fst).prodMk measurable_snd
  have hmap := map_compProd_readout μ (P201.res_meas (V := U) le_top) η K hk
  have hν : ν.map (fun x => (restrictField U x.1, x.2)) =
      ((μ.map (restrictField U)).compProd K).restrict (Prod.snd ⁻¹' V) := by
    rw [← hmap, Measure.restrict_map hr (measurable_snd hV)]
    rfl
  rw [← hν]
  apply ae_map_sfinite hr
  filter_upwards [ae_restrict_of_ae hg, hg'] with x hx hx'
  change G (restrictField U x.1, x.2) =
    G' (restrictField C (restrictField U x.1), x.2)
  rw [Lib.N21_2.restrictField_trans (inf_le_left.trans hHU) le_top]
  exact hx.trans hx'.symm

end CriticalFK.P208
