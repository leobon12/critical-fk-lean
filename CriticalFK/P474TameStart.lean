import CriticalFK.P474TameComponents
import InteractingSLE.Foundations.Topology.PathComplement.Torhorst

/-! A component cannot be cut off at time zero by a continuous tame trace. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474.TameSamples
open S05
variable {X : Type} [MeasurableSpace X] (P : TameSamples X)

theorem complement_zero_preconnected (x : X) :
    IsPreconnected (complementAt (P.disk x) (P.geo x) 0) := by
  have hD : IsPreconnected IGBlueprint.D :=
    (Metric.isConnected_ball (by norm_num : (0 : ℝ) < 1)).isPreconnected
  simp only [complementAt, Icc_self, image_singleton]
  by_cases hz : parentTrace (P.disk x) (P.geo x) 0 ∈ IGBlueprint.D
  · obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball _ hz
    exact InteractingSLE.isPreconnected_diff_singleton_of_ball_subset hD hε he
  · have he : IGBlueprint.D \ {parentTrace (P.disk x) (P.geo x) 0} = IGBlueprint.D :=
      sdiff_eq_left.2 (disjoint_singleton_right.2 hz)
    rw [he]
    exact hD

theorem target_zero (x : X) :
    targetComponent (P.disk x) (P.geo x) 0 = complementAt (P.disk x) (P.geo x) 0 := by
  obtain ⟨a, ha, he⟩ := (P112.target_spec (P.marks x) (P.tame x) 0).1
  rw [he]
  exact (P.complement_zero_preconnected x).connectedComponentIn ha

theorem rawTime_pos {n : ℕ} {x : X} (hx : P.valid n x) :
    0 < P.rawTime (rationalPoint n) x := by
  apply pos_iff_ne_zero.2
  intro h0
  have hr := hx.2.2.1
  have hn := hx.2.2.2.2
  rw [h0, P.target_zero] at hn
  apply hn
  rw [P.region_eq] at hr
  have he : (birthTime (P.disk x) (P.geo x) (rationalPoint n)).toNNReal = 0 := by
    rw [P.birth_eq]
    exact h0
  simpa only [bornRegion, he] using connectedComponentIn_subset _ _ hr

end CriticalFK.P474.TameSamples
