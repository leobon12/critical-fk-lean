import CriticalFK.P39Trace

noncomputable section
open Set Topology MeasureTheory
namespace CriticalFK.P39
open ST3

instance openDisk_locallyCompact : LocallyCompactSpace OpenDisk :=
  Metric.isOpen_ball.locallyCompactSpace

theorem component_measurable :
    Measurable fun p : Loop × ℂ => componentWindow p.1 p.2 :=
  MoT.S05M2.measurable_cpt.comp
    ((complement_measurable.comp measurable_fst).prodMk measurable_snd)

theorem component_membership_measurable :
    MeasurableSet {p : Loop × ℂ × ℂ | p.2.2 ∈
      IGBlueprint.points (componentWindow p.1 p.2.1)} :=
  ((component_measurable.comp (measurable_fst.prodMk
    (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)) MoT.S05M2.meas_mem

theorem component_lead_measurable (e : ℕ → ℂ) (n : ℕ) :
    MeasurableSet {a : Loop | MoT.S05M2.Lead e (complementWindow a) n} :=
  complement_measurable (MoT.S05M2.measurableSet_lead e n)

theorem component_enumeration {e : ℕ → ℂ} (he : DenseRange e)
    {a : Loop} {z : ℂ} (hz : OnePoint.some z ∉ a.trace) :
    ∃! n, MoT.S05M2.Lead e (complementWindow a) n ∧
      z ∈ IGBlueprint.points (componentWindow a (e n)) :=
  MoT.S05M2.existsUnique_lead he hz

theorem riemann_locus_measurable :
    MeasurableSet {p : Loop × ℂ | MoT.S05M2.Disky (complementWindow p.1) p.2} :=
  ((complement_measurable.comp measurable_fst).prodMk measurable_snd)
    MoT.S05M2.measurableSet_disky

theorem interiorMap_measurable :
    Measurable fun p : Loop × ℂ => interiorMap p.1 p.2 := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro w
  exact MoT.S05M2.measurable_rmap.comp
    ((complement_measurable.comp measurable_fst).prodMk
      (measurable_snd.prodMk measurable_const))

theorem interiorInverse_measurable :
    Measurable fun p : Loop × ℂ × ℂ => interiorInverse p.1 p.2.1 p.2.2 :=
  MoT.S05M2.measurable_rinv.comp
    ((complement_measurable.comp measurable_fst).prodMk measurable_snd)

theorem conformalRadius_measurable :
    Measurable fun p : Loop × ℂ => conformalRadius p.1 p.2 := by
  have hm := (MoT.S05M2.measurable_deriv_rmap 1).comp
    ((complement_measurable.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_const (a := (0 : ℂ)))))
  simpa [conformalRadius, iteratedDeriv_one] using hm.norm

end CriticalFK.P39
