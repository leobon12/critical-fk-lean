import CriticalFK.P226Marginals
import IGBlueprint.Lib.N59_1FinTrkTst
import IGBlueprint.Lib.N4_6ClosedHit
import IGBlueprint.Lib.N7_2FinLife

/-!
# P226: restarts of the ordinary half-plane path

`ae_stop_family`: for a countable family of stopping times of the driving process, almost surely the word, the lifted
future and the active field at each of these times lie in a Borel set which has full measure for every ready word. The
proof is the one of `N62_8Fin.ae_timeCarrier`.
`Tested`: what is used of the stage of an ordinary path (the values at `k = 4` are allowed). `ae_tested`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal

namespace CriticalFK.P226

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_4 InteractingSLE InteractingSLE.LocalExt
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N4_6ReceivingLaw
open IGBlueprint.Lib.N4_6RestartGen IGBlueprint.Lib.N4_6RestartActual
open IGBlueprint.Lib.N4_6HistoryRead IGBlueprint.Lib.N4_6Active
open IGBlueprint.Lib.N4_6LandingStop IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N2_3KK
open Sec2.Assembly Exist.Param12
open IGBlueprint.Lib.N4_6BoundaryFamily IGBlueprint.Lib.N4_6Receiving
open InteractingSLE.Exist.Staged IGBlueprint.Lib.N15_1M
open N42_1WordReads

theorem ae_stop_family {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered) {ι : Type} [Countable ι] (T' : ι → Stage → ℝ≥0)
    (hstop : ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
      {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
      {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField},
      IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h →
      ∀ (hX : IsMeasurableKilledDriving W VL VR ζ) i,
        IsStoppingTime (drivingFiltration P hX) fun ω => (T' i (stageOfC w W VL VR ζ ω) : WithTop ℝ≥0))
    {E : Set (Word × (Curve × HField))} (hE : MeasurableSet E)
    (hfull : ∀ u, u.ready → ∀ᵐ z ∂paired k u, (u, z) ∈ E) :
    ∀ᵐ p ∂coupled k w, p.1 ∈ Gen ∧ ∀ i, 0 < T' i p.1 → (T' i p.1 : ℝ≥0∞) < p.1.life →
      futureStage p.1 (T' i p.1) ∈ Gen ∧
        (p.1.reword w (T' i p.1), (p.1.liftedFuture (T' i p.1), p.1.active k p.2 (T' i p.1))) ∈ E := by
  obtain ⟨ν, hπ⟩ := exists_canonCond (ρL := w.ρL) (ρR := w.ρR) hk hw
  let π : Measure (XCode w.left.length w.right.length × LQGMetric.DistOn upperHalfPlaneOpens) := ν
  haveI : IsProbabilityMeasure π := by unfold π; infer_instance
  let P := liftμ.{0} π
  let Ω := ULift.{0} (XCode w.left.length w.right.length) × LQGMetric.DistOn upperHalfPlaneOpens
  haveI : StandardBorelSpace Ω := standardBorel_lift _ _
  haveI : IsProbabilityMeasure P := by unfold P liftμ; infer_instance
  let W (t : ℝ≥0) (p : Ω) := Wl t p.1
  let VL (i : Fin w.left.length) (t : ℝ≥0) (p : Ω) := cvL p.1.down i t
  let VR (j : Fin w.right.length) (t : ℝ≥0) (p : Ω) := cvR p.1.down j t
  let B (t : ℝ≥0) (p : Ω) := cb p.1.down t
  let ζ (p : Ω) := cζ p.1.down
  let Q := stageOfC w W VL VR ζ
  let h : Ω → HField := fun p => p.2
  have hC := isOptionalHullCoupling_canon hk hπ
  have hX : IsMeasurableKilledDriving W VL VR ζ :=
    InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hC.1
  let T (i : ι) (ω : Ω) := T' i (Q ω)
  have hs (i : ι) : IsStoppingTime (drivingFiltration P hX) fun ω => (T i ω : WithTop ℝ≥0) := hstop hC hX i
  choose K hKm R hR using fun i => restart_identified_with_history hk hw hC hX (T i) (hs i)
  have hGraph := ae_restart_carrier R hE hfull
  have hA (ω : Ω) : Q ω = (canonPair w (ω.1.down, ω.2)).1 := by
    unfold Q canonPair stageOfC stageN
    congr 1
  have hGen := ae_stageOfC_gen hk hw hC
  have hGood := ae_good_stageOfC hk hC
  have hlift : ∀ᵐ ω ∂P, Q ω ∈ Gen ∧ ∀ i, 0 < T' i (Q ω) → (T' i (Q ω) : ℝ≥0∞) < (Q ω).life →
      futureStage (Q ω) (T' i (Q ω)) ∈ Gen ∧
        ((Q ω).reword w (T' i (Q ω)), ((Q ω).liftedFuture (T' i (Q ω)), (Q ω).active k (h ω) (T' i (Q ω)))) ∈ E := by
    filter_upwards [ae_all_iff.2 hR, hGraph, hGen, hGood, hC.1.2.2.2.2] with ω hRω hGω hg hgood hp
    refine ⟨hg, fun j ht0 htζ => ?_⟩
    change 0 < T j ω at ht0
    change (T j ω : ℝ≥0∞) < _ at htζ
    obtain ⟨hK, hb, hbW, hb0, hbl, hshift, hRF, hRu, hRY⟩ := hRω j ht0 htζ
    let b := pvStage w W VL VR ζ (T j) ω
    have hp' : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR (fun t => W t ω)
      (fun i t => VL i t ω) (fun j t => VR j t ω) (fun t => B t ω) (ζ ω) := hp
    have hWb : b.W = fun u => (Q ω).W (T j ω + u) - (Q ω).W (T j ω) := pvStage_driver_eq hp' hgood htζ
    have hηb : b.η = StageLaw.ctrace b.toDrive := rfl
    have hfgen := futureStage_gen hgood.1.1 hb hWb hbl hηb
    have hready := ready_reword_of_path hgood.2.1 htζ
    have h := hGω j hRF (hRu.symm ▸ hready)
    refine ⟨hfgen, ?_⟩
    rwa [hRu, hRY] at h
  refine ae_coupled_of_canon hk hw hπ ?_
  have hLift := hlift
  simp only [hA] at hLift
  unfold P at hLift
  rw [Exist.Param12.liftμ, Exist.Param12.measurableEmbedding_liftUp.ae_map_iff] at hLift
  exact hLift

end CriticalFK.P226
