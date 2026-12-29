import CriticalFK.P474TameBirths
import CriticalFK.P474GeneralCharts

/-! Component-chart families associated with arbitrary tame traces. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474.TameSamples
open S05
variable {X : Type} [MeasurableSpace X] (P : TameSamples X)

theorem target_open (x : X) (t : ℝ≥0) :
    IsOpen (targetComponent (P.disk x) (P.geo x) t) := by
  obtain ⟨a, -, he⟩ := (P112.target_spec (P.marks x) (P.tame x) t).1
  rw [he]
  exact (P.complement_open x t).connectedComponentIn

theorem target_conn (x : X) (t : ℝ≥0) :
    IsConnected (targetComponent (P.disk x) (P.geo x) t) := by
  obtain ⟨a, ha, he⟩ := (P112.target_spec (P.marks x) (P.tame x) t).1
  rw [he]
  exact isConnected_connectedComponentIn_iff.2 ha

def targetRegion {T : X → ℝ≥0} (hT : Measurable T) : ComponentSamples X where
  region x := win (targetComponent (P.disk x) (P.geo x) (T x))
  meas := P.target_meas hT
  sub x := by
    change interior (targetComponent _ _ _) ⊆ _
    exact interior_subset.trans (P114.comp_sub_ball (P.marks x) (P.tame x) _)
  conn x := by
    change IsConnected (interior (targetComponent _ _ _))
    rw [(P.target_open x _).interior_eq]
    exact P.target_conn x _
  closed x f hf := by
    change IsComponentChart (interior (targetComponent _ _ _)) f at hf
    change ContinuousOn _ _ ∧ _ = closure (interior (targetComponent _ _ _))
    rw [(P.target_open x _).interior_eq] at hf ⊢
    apply P103.chart_closure (P103.pathTo (P.disk x) (P.tame x) (T x)) _ hf
    rw [P103.range_pathTo]
    exact (P112.target_spec (P.marks x) (P.tame x) (T x)).1

theorem targetRegion_eq {T : X → ℝ≥0} (hT : Measurable T) (x : X) :
    points ((P.targetRegion hT).region x) = targetComponent (P.disk x) (P.geo x) (T x) :=
  (P.target_open x _).interior_eq

def cutRegions (n : ℕ) : ComponentSamples {x | P.valid n x} where
  region x := P.region (rationalPoint n) x
  meas := (P.region_meas _).comp measurable_subtype_coe
  sub x := by
    rw [P.region_eq]
    exact fun z hz => (connectedComponentIn_subset _ _ hz).1
  conn x := by
    change IsConnected (connectedComponentIn _ _)
    apply isConnected_connectedComponentIn_iff.2
    exact connectedComponentIn_subset _ _ x.property.2.2.1
  closed x f hf := by
    rw [P.region_eq] at hf ⊢
    apply P103.chart_closure
      (P103.pathTo (P.disk x) (P.tame x) (birthTime (P.disk x) (P.geo x) (rationalPoint n)).toNNReal)
      _ hf
    rw [P103.range_pathTo]
    have hq := x.property.2.2.1
    rw [P.region_eq] at hq
    exact ⟨_, connectedComponentIn_subset _ _ hq, rfl⟩

end CriticalFK.P474.TameSamples
