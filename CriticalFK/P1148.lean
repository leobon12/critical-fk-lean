import CriticalFK.P1148Decoder
import CriticalFK.P1103Plan

/-! The unmarked local loop laws of any realization of the joint local
limits are the disk restrictions of the canonically coupled law. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P1148
open S10 P1023 P1103

theorem isOpen_disk (r : ℝ) : IsOpen (S43.disk r) :=
  OnePoint.isOpen_image_coe.2 Metric.isOpen_ball

theorem fieldBall_eq (n : ℕ) : P203.fieldBall n = P38.roundWindow ((n : ℝ) + 1) := by
  ext z
  change z ∈ points (P203.fieldBall n) ↔ z ∈ Metric.ball 0 ((n : ℝ) + 1)
  rw [P203.points_fieldBall]

/-- The unsigned zero-height law of the disk with index `R`. -/
def unsignedDisk (R : ℕ) : Measure ST3.LoopCollection :=
  (gffLaw (P203.fieldBall R) (fun _ => 0)).map
    (P38.nestingCollectionReader (P203.fieldBall R) 0)

/-- One boundary phase, decoded and restricted. -/
theorem phase_decode (hF : S43.U6_1a) (R n : ℕ) (c : ℝ) :
    ((gffLaw (P203.fieldBall R) (fun _ => c)).map
      (P203.signedDiskSample (P203.fieldBall R) c)).map
      (fun x => decode (P203.localWallCounting (S43.disk ((n : ℝ) + 1)) x.2)) =
      (unsignedDisk R).map (diskPart n) := by
  have hU := P203.fieldBall_boundedDisk R
  have hg : Measurable (fun x : Fld (P203.fieldBall R) × WallSystem =>
      decode (P203.localWallCounting (S43.disk ((n : ℝ) + 1)) x.2)) :=
    measurable_decode.comp
      ((P203.measurable_localWallCounting (isOpen_disk _)).comp measurable_snd)
  rw [Measure.map_map hg (P203.measurable_signedDiskSample hF hU.2 c), unsignedDisk,
    ← P38.s43_nestingReader_law_independent_height hF hU c,
    Measure.map_map (measurable_diskPart n)
      (P38.measurable_nestingCollectionReader_at hF.1 hU.2 c)]
  apply Measure.map_congr
  filter_upwards [P203.ae_signedDiskSystem_enumerates hF hU c] with h hh
  exact decode_localWallCounting hh (isOpen_disk _)

/-- Both phases have the same unsigned law, so their mixture does too. -/
theorem mixed_decode (hF : S43.U6_1a) (p : Bool) {R n : ℕ} (hn : n ≤ R) :
    (P203.mixedDiskLocalLaw p R n).map (fun x => decode x.2) =
      (unsignedDisk R).map (diskPart n) := by
  have hd : Measurable (fun x : JointLocalSpace n => decode x.2) :=
    measurable_decode.comp measurable_snd
  have hg : Measurable (fun x : Fld (P203.fieldBall R) × WallSystem =>
      decode (P203.localWallCounting (S43.disk ((n : ℝ) + 1)) x.2)) :=
    measurable_decode.comp
      ((P203.measurable_localWallCounting (isOpen_disk _)).comp measurable_snd)
  rw [P203.mixedDiskLocalLaw, Measure.map_map hd (P203.measurable_diskLocalReadout hn)]
  change (P203.mixedDiskSamples p R).map (fun x =>
    decode (P203.localWallCounting (S43.disk ((n : ℝ) + 1)) x.2)) = _
  rw [P203.mixedDiskSamples, Measure.map_add _ _ hg,
    Measure.map_smul _ hg.aemeasurable, Measure.map_smul _ hg.aemeasurable,
    phase_decode hF, phase_decode hF, ← add_smul]
  rw [show (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 by
    simp [ENNReal.inv_two_add_inv_two], one_smul]

theorem unsigned_tendsto {ν : ProbabilityMeasure ST3.LoopCollection}
    (hc : P801.CanonicalLocalCoupling ν) (n : ℕ) :
    Tendsto (fun R => tv ((unsignedDisk R).map (diskPart n))
      ((ν : Measure ST3.LoopCollection).map (diskPart n))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R₀, -, hR⟩ := hc ((n : ℝ) + 1) (ε / 2) (by positivity) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_ge R₀
  refine ⟨N, fun R hNR => ?_⟩
  have hRR : R₀ ≤ (R : ℝ) + 1 := by
    have : (N : ℝ) ≤ R := by exact_mod_cast hNR
    linarith
  obtain ⟨P, h₁, h₂, he⟩ := hR _ hRR
  rw [← fieldBall_eq] at h₁
  have ht := P203.tv_le_of_coupling
    (P : Measure (ST3.LoopCollection × ST3.LoopCollection)) _ _ h₁ h₂
    (measurable_diskPart n) (measurable_diskPart n)
  have hs : {x : ST3.LoopCollection × ST3.LoopCollection |
      diskPart n x.1 ≠ diskPart n x.2} =
      {x | ∃ a : ST3.NonconstantLoop, a.val.trace ⊆ S43.disk ((n : ℝ) + 1) ∧
        x.1.multiplicity a ≠ x.2.multiplicity a} := by
    ext x
    exact P38.localCollection_ne_iff _ x.1 x.2
  rw [hs] at ht
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal (by positivity)] at hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Lib.N25_2.tv_nonneg]
  exact lt_of_le_of_lt (ht.trans hb) (by linarith)

theorem limit_decode (hF : S43.U6_1a) {ν : ProbabilityMeasure ST3.LoopCollection}
    (hc : P801.CanonicalLocalCoupling ν) {p : Bool} {ρ : LocalLaws}
    (hρ : LocalLimits p ρ) (n : ℕ) :
    (ρ n : Measure (JointLocalSpace n)).map (fun x => decode x.2) =
      (ν : Measure ST3.LoopCollection).map (diskPart n) := by
  have (R : ℕ) : IsFiniteMeasure (P203.mixedDiskLocalLaw p R n) :=
    P203.mixedDiskLocalLaw_finite hF p R n
  have hd : Measurable (fun x : JointLocalSpace n => decode x.2) :=
    measurable_decode.comp measurable_snd
  apply P203.measure_eq_of_common_tv_limit _ _ _ (Lib.N25_2.tendsto_tv_map hd (hρ n))
  apply (unsigned_tendsto hc n).congr'
  filter_upwards [eventually_ge_atTop n] with R hR
  rw [mixed_decode hF p hR]

theorem Gap1_of : CriticalFK.P1103.Gap1 := by
  intro hF ν hc p ρ hρ P hP
  refine ⟨fun n => ?_, ?_⟩
  · have hd : Measurable (fun x : JointLocalSpace n => decode x.2) :=
      measurable_decode.comp measurable_snd
    rw [← limit_decode hF hc hρ n, ← hP.law n,
      Measure.map_map hd (measurable_observation n)]
    apply Measure.map_congr
    filter_upwards [hP.valid] with x hx
    exact (decode_wallCounting (P203.valid_enumerates_unmarked (hx n).1)).symm
  · filter_upwards [hP.valid, hP.compatible] with x hv hx n m hnm
    have he := congrArg decode (hx n m hnm).2
    rwa [decode_localWallCounting (P203.valid_enumerates_unmarked (hv m).1)
        (isOpen_disk _),
      decode_wallCounting (P203.valid_enumerates_unmarked (hv n).1)] at he

#print axioms Gap1_of

end CriticalFK.P1148
