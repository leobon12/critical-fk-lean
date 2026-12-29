import CriticalFK.P03RegularChart
import CriticalFK.P02Length
import Mathlib.Analysis.Normed.Module.Connected

/-! A finite local distance code gives a genuine length metric with the prescribed topology. -/
noncomputable section
open Set Filter Topology IGBlueprint
open LQGMetric.MetricGeometry
open scoped ENNReal
namespace CriticalFK.P03

theorem sampledPlaneWindow_connected : IsConnected (S01.sampledPlaneWindow : Set ℂ) := by
  rw [sampledPlaneWindow_coe]
  exact (Set.toFinite ({0, 1} : Set ℂ)).countable.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)

abbrev finiteLocalMetric {U : Window} (d : P02.Distance U)
    (hd : P02.IsLocalLengthMetric d) (hf : ∀ x y : U, d (x, y) < ∞) : MetricSpace U := by
  letI := P02.metricSpace d hd
  exact EMetricSpace.toMetricSpace (fun x y => (hf x y).ne)

theorem finiteLocalMetric_topology {U : Window} (d : P02.Distance U)
    (hd : P02.IsLocalLengthMetric d) (hf : ∀ x y : U, d (x, y) < ∞) :
    (finiteLocalMetric d hd hf).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace U) := rfl

theorem finiteLocalMetric_edist {U : Window} (d : P02.Distance U)
    (hd : P02.IsLocalLengthMetric d) (hf : ∀ x y : U, d (x, y) < ∞) (x y : U) :
    (finiteLocalMetric d hd hf).edist x y = d (x, y) := rfl

theorem finiteLocalMetric_length {U : Window} (d : P02.Distance U)
    (hd : P02.IsLocalLengthMetric d) (hf : ∀ x y : U, d (x, y) < ∞) :
    @IsLengthSpace U (finiteLocalMetric d hd hf).toPseudoEMetricSpace := by
  letI := finiteLocalMetric d hd hf
  intro x y ε hε
  have hlt : @internalEDist U (P02.metricSpace d hd).toPseudoEMetricSpace
      univ x y < d (x, y) + ENNReal.ofReal ε := by
    rw [← P02.internalDistance_eq_library d hd, hd.length]
    exact ENNReal.lt_add_right (hf x y).ne (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.mp hlt
  exact ⟨γ.1, hγ.le⟩

abbrev regularMetric (d : P02.Distance S01.sampledPlaneWindow)
    (hd : P02.IsLocalLengthMetric d) : MetricSpace S01.sampledPlaneWindow :=
  finiteLocalMetric d hd (hd.finite sampledPlaneWindow_connected)

theorem regularMetric_length (d : P02.Distance S01.sampledPlaneWindow)
    (hd : P02.IsLocalLengthMetric d) :
    @IsLengthSpace S01.sampledPlaneWindow (regularMetric d hd).toPseudoEMetricSpace :=
  finiteLocalMetric_length d hd (hd.finite sampledPlaneWindow_connected)

end CriticalFK.P03
