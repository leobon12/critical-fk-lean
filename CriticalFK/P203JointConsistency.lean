import CriticalFK.P203MixedDisk

/-! Exact restriction consistency of the joint field and signed counting
observations, and its preservation by local total-variation limits. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P203
open S10 Lib.N25_2

def jointLocalRestriction (m n : ℕ)
    (x : LocalAuxiliaryField (fieldBall m) × Measure S10.Wall) :
    LocalAuxiliaryField (fieldBall n) × Measure S10.Wall :=
  (x.1.part (fieldBall n), x.2.restrict {W | W.loop.trace ⊆ S43.disk ((n : ℝ) + 1)})

theorem fieldDisk_mono {n m : ℕ} (h : n ≤ m) :
    S43.disk ((n : ℝ) + 1) ⊆ S43.disk ((m : ℝ) + 1) := by
  apply image_mono
  exact Metric.ball_subset_ball (by exact_mod_cast Nat.add_le_add_right h 1)

theorem measurable_jointLocalRestriction {m n : ℕ} (h : n ≤ m) :
    Measurable (jointLocalRestriction m n) := by
  have hr : Measurable (fun μ : Measure S10.Wall =>
      μ.restrict {W | W.loop.trace ⊆ S43.disk ((n : ℝ) + 1)}) := by
    apply Measure.measurable_of_measurable_coe
    intro E hE
    simp only [Measure.restrict_apply hE]
    exact Measure.measurable_coe (hE.inter (measurableSet_wallTrace_subset_open
      (OnePoint.isOpen_image_coe.2 Metric.isOpen_ball)))
  exact ((measurable_local_part (fieldBall_mono h) (fieldBall_nonempty m)).comp
    measurable_fst).prodMk (hr.comp measurable_snd)

theorem jointLocalRestriction_disk {R m n : ℕ} (hnm : n ≤ m) (hmR : m ≤ R)
    (x : Fld (fieldBall R) × WallSystem) :
    jointLocalRestriction m n (diskLocalReadout R m x) = diskLocalReadout R n x := by
  apply Prod.ext
  · let : Fact (points (fieldBall m)).Nonempty := ⟨fieldBall_nonempty m⟩
    change (reduceField commonPeriod (restrictField (fieldBall m) x.1)).part
      (fieldBall n) = _
    rw [Lib.N21_2.part_reduce commonPeriod_pos (fieldBall_mono hnm)
      (Lib.N21_2Fin.mass_unitTest),
      Lib.N21_2.restrictField_trans (fieldBall_mono hnm) (fieldBall_mono hmR)]
    rfl
  · exact localWallCounting_mono (fieldDisk_mono hnm) x.2

theorem jointLocalRestriction_sphere {m n : ℕ} (h : n ≤ m) (x : WallSample) :
    jointLocalRestriction m n (sphereLocalReadout m x) = sphereLocalReadout n x :=
  Prod.ext (localField_trans (fieldBall_mono h) (fieldBall_nonempty m) x.1)
    (localWallCounting_mono (fieldDisk_mono h) x.2)

theorem mixedDiskLocalLaw_restrict (p : Bool) {R m n : ℕ}
    (hnm : n ≤ m) (hmR : m ≤ R) :
    (mixedDiskLocalLaw p R m).map (jointLocalRestriction m n) =
      mixedDiskLocalLaw p R n := by
  rw [mixedDiskLocalLaw, Measure.map_map (measurable_jointLocalRestriction hnm)
    (measurable_diskLocalReadout hmR)]
  exact Measure.map_congr (ae_of_all _ (jointLocalRestriction_disk hnm hmR))

theorem sphereLocalLaw_restrict (Q : Measure WallSample) {m n : ℕ} (h : n ≤ m) :
    (Q.map (sphereLocalReadout m)).map (jointLocalRestriction m n) =
      Q.map (sphereLocalReadout n) := by
  rw [Measure.map_map (measurable_jointLocalRestriction h)
    (measurable_sphereLocalReadout m)]
  exact Measure.map_congr (ae_of_all _ (jointLocalRestriction_sphere h))

theorem measure_eq_of_common_tv_limit {X : Type} [MeasurableSpace X]
    (μ : ℕ → Measure X) (ν ρ : Measure X)
    [∀ R, IsFiniteMeasure (μ R)] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (hν : Tendsto (fun R => tv (μ R) ν) atTop (𝓝 0))
    (hρ : Tendsto (fun R => tv (μ R) ρ) atTop (𝓝 0)) : ν = ρ := by
  ext A hA
  have he := tendsto_nhds_unique (tendsto_measure_real_of_tv μ ν hν hA)
    (tendsto_measure_real_of_tv μ ρ hρ hA)
  simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using congrArg ENNReal.ofReal he

theorem jointLimit_probability (hF : S43.U6_1a) (p : Bool) (n : ℕ)
    (ρ : Measure (LocalAuxiliaryField (fieldBall n) × Measure S10.Wall))
    [IsFiniteMeasure ρ]
    (hρ : Tendsto (fun R => tv (mixedDiskLocalLaw p R n) ρ) atTop (𝓝 0)) :
    IsProbabilityMeasure ρ := by
  have (R : ℕ) : IsFiniteMeasure (mixedDiskLocalLaw p R n) :=
    mixedDiskLocalLaw_finite hF p R n
  have hmass := tendsto_measure_real_of_tv _ _ hρ MeasurableSet.univ
  have hmass' : Tendsto (fun R => ((mixedDiskLocalLaw p R n) univ).toReal)
      atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with R hR
    let := mixedDiskLocalLaw_probability hF p hR
    simp only [measure_univ, ENNReal.toReal_one]
  have he : (ρ univ).toReal = 1 := tendsto_nhds_unique hmass hmass'
  constructor
  simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_one] using
    congrArg ENNReal.ofReal he

/-- The restriction equations hold for independently constructed local
limits; neither a global signed system nor a global field is assumed. -/
theorem jointLimits_consistent (hF : S43.U6_1a) (p : Bool)
    (ρ : ∀ n, Measure (LocalAuxiliaryField (fieldBall n) × Measure S10.Wall))
    [∀ n, IsFiniteMeasure (ρ n)]
    (hρ : ∀ n, Tendsto (fun R => tv (mixedDiskLocalLaw p R n) (ρ n)) atTop (𝓝 0))
    {m n : ℕ} (hnm : n ≤ m) : (ρ m).map (jointLocalRestriction m n) = ρ n := by
  have (R : ℕ) : IsFiniteMeasure (mixedDiskLocalLaw p R m) :=
    mixedDiskLocalLaw_finite hF p R m
  have hmap := tendsto_tv_map (measurable_jointLocalRestriction hnm) (hρ m)
  apply measure_eq_of_common_tv_limit _ _ _ hmap
  apply (hρ n).congr'
  filter_upwards [eventually_ge_atTop m] with R hR
  rw [mixedDiskLocalLaw_restrict p hnm hR]

end CriticalFK.P203
