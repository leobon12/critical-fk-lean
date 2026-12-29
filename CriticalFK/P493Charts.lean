import CriticalFK.P493Cut
import CriticalFK.P39Maps
import CriticalFK.P39Inside
import CriticalFK.P157Inside

/-! A measurable choice of an interior chart. -/
noncomputable section
open Set MeasureTheory Topology TopologicalSpace IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P493
open S04 S09 S48 ST3

instance openDisk_nonempty : Nonempty P39.OpenDisk := ⟨⟨0, Metric.mem_ball_self one_pos⟩⟩

def ChartAdmissible (p : Loop × ℂ) : Prop :=
  S05M2.Disky (P39.complementWindow p.1) p.2 ∧
    ∀ n : ℕ, ‖P39.interiorMap p.1 p.2 (denseSeq P39.OpenDisk n)‖ ≤ 1

theorem measurableSet_chartAdmissible : MeasurableSet {p | ChartAdmissible p} := by
  simp only [ChartAdmissible, ofPred_and, ofPred_forall]
  refine P39.riemann_locus_measurable.inter (MeasurableSet.iInter fun n => ?_)
  exact measurableSet_le ((ContinuousMap.measurable_eval _).comp
    P39.interiorMap_measurable).norm measurable_const

theorem admissible_conf {p : Loop × ℂ} (hp : ChartAdmissible p) :
    Conf (S05M2.rmap (P39.complementWindow p.1) p.2) dWin dWin := by
  let f := S05M2.rmap (P39.complementWindow p.1) p.2
  have hf := (S05M2.rmap_isNorm hp.1).1
  have hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1 := by
    intro z hz
    exact (denseRange_denseSeq P39.OpenDisk).induction_on
      (p := fun w : P39.OpenDisk => ‖f w‖ ≤ 1) ⟨z, hz⟩
      (isClosed_le (P39.interiorMap p.1 p.2).continuous.norm continuous_const) hp.2
  have hsub : f '' Metric.ball 0 1 ⊆ Metric.closedBall (0 : ℂ) 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_closedBall_zero_iff.2 (hb z hz)
  have ho : IsOpen (f '' Metric.ball 0 1) := P189.image_open hf.1 hf.2.injOn
  refine ⟨by rw [P189.points_disk]; exact hf.1, by rw [P189.points_disk]; exact hf.2.injOn, ?_⟩
  rw [P189.points_disk]
  intro z hz
  have h := interior_maximal hsub ho ⟨z, hz, rfl⟩
  rwa [interior_closedBall (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)] at h

def safeChart (p : Loop × ℂ) : ℂ → ℂ :=
  if ChartAdmissible p then S05M2.rmap (P39.complementWindow p.1) p.2 else id

theorem safeChart_conf (p : Loop × ℂ) : Conf (safeChart p) dWin dWin := by
  unfold safeChart
  split_ifs with h
  · exact admissible_conf h
  · exact ⟨differentiableOn_id, injOn_id _, fun _ hz => hz⟩

theorem measurable_safeChart (z : ℂ) : Measurable fun p : Loop × ℂ => safeChart p z := by
  have hm : Measurable fun p : Loop × ℂ =>
      if ChartAdmissible p then S05M2.rmap (P39.complementWindow p.1) p.2 z else z :=
    Measurable.ite measurableSet_chartAdmissible
    (S05M2.measurable_rmap.comp
      ((P39.complement_measurable.comp measurable_fst).prodMk
        (measurable_snd.prodMk measurable_const))) measurable_const
  simpa only [safeChart, ite_apply, id_eq] using hm

theorem measurable_cutValue : Measurable fun p : StripField × (Loop × ℂ) => cutValue p.1 (safeChart p.2) := by
  have hm : Measurable fun p : StripField × (Loop × ℂ) =>
      chg 2 quantumStrip (fun z => Complex.log (uncayley (safeChart p.2 (compactify z)))) p.1 :=
    S05M6.measurable_chg_family 2
      (fun p => P189.conf_logUncayley.comp ((safeChart_conf p).comp P189.conf_compactify))
      (fun z _ => Complex.measurable_log.comp
        (P88.measurable_uncayley.comp (measurable_safeChart (compactify z))))
  have hc : Measurable fun p : StripField × (Loop × ℂ) => unitChart (cutField p.1 (safeChart p.2)) :=
    (MoT.measurable_chg 2 P189.conf_logUncayley).comp hm
  exact ((Measure.measurable_coe MeasurableSet.univ).comp
    ((P88.intrinsic_clauses (γ := 2) le_rfl).2.1.comp hc)).ennreal_toReal

theorem simple_chart {η : Loop} (hs : η.IsSimple) (hd : η.trace ⊆ ST3.disk 1)
    {z : ℂ} (hz : OnePoint.some z ∈ loopInterior η) :
    ChartAdmissible (η, z) ∧
      (fun w => (OnePoint.some (safeChart (η, z) w) : Sphere)) '' Metric.ball 0 1 = loopInterior η := by
  have hi : OnePoint.infty ∉ η.trace := fun h => OnePoint.infty_notMem_image_coe (hd h)
  have hJ := P39.planeTrace_jordan hs hi
  have he := P39.inside_eq_loopInterior hs hi
  have hz' : z ∈ InteractingSLE.WangWu.jordanIn (P39.planeTrace η) := by
    rw [← he] at hz
    exact OnePoint.coe_injective.mem_set_image.1 hz
  have hf := (P39.interiorMap_spec hJ hz').1
  have hA : ChartAdmissible (η, z) := by
    refine ⟨P39.jordan_disky hJ hz', fun n => ?_⟩
    have hm := hf.2.mapsTo (denseSeq P39.OpenDisk n).property
    have hinside : OnePoint.some (S05M2.rmap (P39.complementWindow η) z (denseSeq P39.OpenDisk n)) ∈ loopInterior η :=
      he ▸ ⟨_, hm, rfl⟩
    exact le_of_lt (mem_ball_zero_iff.1 (OnePoint.coe_injective.mem_set_image.1 (P157.inner_disk hd hinside)))
  refine ⟨hA, ?_⟩
  rw [safeChart, if_pos hA]
  change (OnePoint.some ∘ S05M2.rmap (P39.complementWindow η) z) '' Metric.ball 0 1 = _
  rw [image_comp, hf.2.image_eq, he]

def SeedTest (η : Loop) (n : ℕ) : Prop :=
  OnePoint.some (denseSeq ℂ n) ∈ loopInterior η ∨
    ¬ ∃ m : ℕ, OnePoint.some (denseSeq ℂ m) ∈ loopInterior η

theorem seedTest_exists (η : Loop) : ∃ n, SeedTest η n := by
  by_cases h : ∃ n : ℕ, OnePoint.some (denseSeq ℂ n) ∈ loopInterior η
  · obtain ⟨n, hn⟩ := h; exact ⟨n, Or.inl hn⟩
  · exact ⟨0, Or.inr h⟩

theorem measurable_seedTest (n : ℕ) : MeasurableSet {η | SeedTest η n} := by
  have hm (m : ℕ) : MeasurableSet {η : Loop | OnePoint.some (denseSeq ℂ m) ∈ loopInterior η} :=
    (measurable_id.prodMk measurable_const) P170.measurableSet_inner
  have he : MeasurableSet {η : Loop | ∃ m : ℕ,
      OnePoint.some (denseSeq ℂ m) ∈ loopInterior η} := by
    simpa only [setOf_exists] using MeasurableSet.iUnion hm
  exact (hm n).union he.compl

def chartSeed (η : Loop) : ℂ := denseSeq ℂ (Nat.find (seedTest_exists η))

theorem measurable_chartSeed : Measurable chartSeed :=
  measurable_from_nat.comp (measurable_find seedTest_exists measurable_seedTest)

theorem chartSeed_mem {η : Loop} (hs : η.IsSimple) (hd : η.trace ⊆ ST3.disk 1) :
    OnePoint.some (chartSeed η) ∈ loopInterior η := by
  have hi : OnePoint.infty ∉ η.trace := fun h => OnePoint.infty_notMem_image_coe (hd h)
  have hj := InteractingSLE.WangWu.JordanSides (P39.planeTrace_jordan hs hi)
  obtain ⟨n, hn⟩ := (denseRange_denseSeq ℂ).exists_mem_open hj.1 hj.2.2.2.1
  have hseed : ∃ n : ℕ, OnePoint.some (denseSeq ℂ n) ∈ loopInterior η :=
    ⟨n, P39.inside_eq_loopInterior hs hi ▸ ⟨_, hn, rfl⟩⟩
  exact (Nat.find_spec (seedTest_exists η)).resolve_right (not_not_intro hseed)

def loopLength (p : StripField × Loop) : ℝ := cutValue p.1 (safeChart (p.2, chartSeed p.2))

theorem measurable_loopLength : Measurable loopLength := by
  change Measurable ((fun p : StripField × (Loop × ℂ) => cutValue p.1 (safeChart p.2)) ∘
    (fun p : StripField × Loop => (p.1, (p.2, chartSeed p.2))))
  have hs : Measurable fun p : StripField × Loop => chartSeed p.2 :=
    measurable_chartSeed.comp measurable_snd
  have hp : Measurable fun p : StripField × Loop => (p.2, chartSeed p.2) :=
    measurable_snd.prodMk hs
  have hq : Measurable fun p : StripField × Loop => (p.1, (p.2, chartSeed p.2)) :=
    measurable_fst.prodMk hp
  apply Measurable.comp measurable_cutValue
  exact hq

theorem loopLength_eq {d : DiskState} {η : Loop} (hs : η.IsSimple) (hd : η.trace ⊆ ST3.disk 1) :
    loopLength (d.1, η) = cutLength d η := by
  have hc := simple_chart hs hd (chartSeed_mem hs hd)
  exact (cutLength_eq_cutValue (safeChart_conf _) hc.2 (P157.inner_disk hd)).symm

#print axioms loopLength_eq
#print axioms measurable_loopLength
end CriticalFK.P493
