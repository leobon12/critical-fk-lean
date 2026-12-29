import CriticalFK.P203PlanData
import CriticalFK.P203MixtureLimit
import CriticalFK.P203FieldGluing
import CriticalFK.P38RoundDisks

/-! The two boundary phases have genuine joint probability laws. Their
local field marginals converge to the prescribed whole-plane scalar class.
Consequently any joint local limit has the required GLOBAL field marginal;
this conclusion does not assume the signed-loop convergence theorem. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P203
open S10 P38 Lib.N25_2

theorem fieldBall_boundedDisk (n : ℕ) : S43.BoundedDisk (fieldBall n) := by
  have he : fieldBall n = roundWindow ((n : ℝ) + 1) := by
    ext z
    change z ∈ points (fieldBall n) ↔ z ∈ Metric.ball 0 ((n : ℝ) + 1)
    rw [points_fieldBall]
  rw [he]
  exact roundWindow_boundedDisk (by positivity)

theorem tv_half_mixture_le {X : Type} [MeasurableSpace X]
    (μ ν ρ : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsFiniteMeasure ρ] :
    tv ((1 / 2 : ℝ≥0∞) • μ + (1 / 2 : ℝ≥0∞) • ν) ρ ≤
      (tv μ ρ + tv ν ρ) / 2 := by
  apply tv_le
  intro A hA
  have hm : (1 / 2 : ℝ≥0∞) * μ A ≠ ∞ :=
    ENNReal.mul_ne_top (by norm_num) (measure_ne_top μ A)
  have hn : (1 / 2 : ℝ≥0∞) * ν A ≠ ∞ :=
    ENNReal.mul_ne_top (by norm_num) (measure_ne_top ν A)
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_add hm hn, ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat]
  calc
    |1 / 2 * (μ A).toReal + 1 / 2 * (ν A).toReal - (ρ A).toReal| =
        |((μ A).toReal - (ρ A).toReal) / 2 +
          ((ν A).toReal - (ρ A).toReal) / 2| := by congr 1; ring
    _ ≤ |((μ A).toReal - (ρ A).toReal) / 2| +
        |((ν A).toReal - (ρ A).toReal) / 2| := abs_add_le _ _
    _ = (|(μ A).toReal - (ρ A).toReal| +
        |(ν A).toReal - (ρ A).toReal|) / 2 := by rw [abs_div, abs_div]; norm_num; ring
    _ ≤ (tv μ ρ + tv ν ρ) / 2 :=
      div_le_div_of_nonneg_right (add_le_add (le_tv hA) (le_tv hA)) (by norm_num)

theorem mixedDiskSamples_probability (hF : S43.U6_1a) (p : Bool) (R : ℕ) :
    IsProbabilityMeasure (mixedDiskSamples p R) := by
  have hp (e : Bool) : IsProbabilityMeasure
      ((gffLaw (fieldBall R) (fun _ => diskBoundary p e)).map
        (signedDiskSample (fieldBall R) (diskBoundary p e))) :=
    (signedDiskLaw hF (fieldBall R) (fieldBall_boundedDisk R)
      (diskBoundary p e)).property
  constructor
  simp [mixedDiskSamples, measure_univ, ENNReal.inv_two_add_inv_two]

theorem measurable_diskLocalReadout {R n : ℕ} (hn : n ≤ R) :
    Measurable (diskLocalReadout R n) :=
  ((Lib.N21_2Fin.measurable_reduce _).comp
    ((measurable_restrictField (fieldBall_mono hn)).comp measurable_fst)).prodMk
    ((measurable_localWallCounting
      (OnePoint.isOpen_image_coe.2 Metric.isOpen_ball)).comp measurable_snd)

theorem measurable_sphereLocalReadout (n : ℕ) :
    Measurable (sphereLocalReadout n) :=
  ((measurable_localField _).comp measurable_fst).prodMk
    ((measurable_localWallCounting
      (OnePoint.isOpen_image_coe.2 Metric.isOpen_ball)).comp measurable_snd)

theorem mixedDiskLocalLaw_probability (hF : S43.U6_1a) (p : Bool)
    {R n : ℕ} (hn : n ≤ R) : IsProbabilityMeasure (mixedDiskLocalLaw p R n) := by
  let := mixedDiskSamples_probability hF p R
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_diskLocalReadout hn).aemeasurable).2 inferInstance

theorem mixedDiskLocalLaw_field (hF : S43.U6_1a) (p : Bool)
    {R n : ℕ} (hn : n ≤ R) :
    (mixedDiskLocalLaw p R n).map Prod.fst =
      (1 / 2 : ℝ≥0∞) • ((gffLaw (fieldBall R) (fun _ => diskBoundary p false)).map
        (fun h => reduceField commonPeriod (restrictField (fieldBall n) h))) +
      (1 / 2 : ℝ≥0∞) • ((gffLaw (fieldBall R) (fun _ => diskBoundary p true)).map
        (fun h => reduceField commonPeriod (restrictField (fieldBall n) h))) := by
  rw [mixedDiskLocalLaw, Measure.map_map measurable_fst (measurable_diskLocalReadout hn)]
  have hm : Measurable (Prod.fst ∘ diskLocalReadout R n) :=
    measurable_fst.comp (measurable_diskLocalReadout hn)
  rw [mixedDiskSamples, Measure.map_add _ _ hm,
    Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable,
    Measure.map_map hm (measurable_signedDiskSample hF (fieldBall_boundedDisk R).2 _),
    Measure.map_map hm (measurable_signedDiskSample hF (fieldBall_boundedDisk R).2 _)]
  rfl

theorem fieldBall_localField_tendsto (c : ℕ → ℝ) (n : ℕ) :
    Tendsto (fun R => tv
      ((gffLaw (fieldBall R) (fun _ => c R)).map (fun h =>
        reduceField commonPeriod (restrictField (fieldBall n) h)))
      (auxiliaryLaw.map (localField (fieldBall n)))) atTop (𝓝 0) := by
  apply constant_dirichlet_localField_tendsto 0 ((n : ℝ) + 1) (by positivity)
    fieldBall c (fun R : ℕ => (R : ℝ) + 1)
  · intro R
    exact ⟨⟨fieldBall_nonempty R,
      LQGMetric.zbAdmissible_of_isBounded (fieldBall_boundedDisk R).2⟩,
      (points_fieldBall R).symm ▸ Subset.rfl⟩
  · exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

theorem mixedDiskLocalLaw_field_tendsto (hF : S43.U6_1a) (p : Bool) (n : ℕ) :
    Tendsto (fun R => tv ((mixedDiskLocalLaw p R n).map Prod.fst)
      (auxiliaryLaw.map (localField (fieldBall n)))) atTop (𝓝 0) := by
  let μ (e : Bool) (R : ℕ) :=
    (gffLaw (fieldBall R) (fun _ => diskBoundary p e)).map (fun h =>
      reduceField commonPeriod (restrictField (fieldBall n) h))
  let ρ := auxiliaryLaw.map (localField (fieldBall n))
  have (e : Bool) (R : ℕ) : IsProbabilityMeasure
      (gffLaw (fieldBall R) (fun _ => diskBoundary p e)) :=
    P202.isProbability_gff
      (LQGMetric.zbAdmissible_of_isBounded (fieldBall_boundedDisk R).2) _
  have (e : Bool) (R : ℕ) : IsFiniteMeasure (μ e R) := inferInstanceAs
    (IsFiniteMeasure ((gffLaw (fieldBall R) (fun _ => diskBoundary p e)).map _))
  let : IsProbabilityMeasure auxiliaryLaw := auxiliaryLaw_probability
  have : IsFiniteMeasure ρ := inferInstanceAs (IsFiniteMeasure (auxiliaryLaw.map _))
  have hlim : Tendsto (fun R => (tv (μ false R) ρ + tv (μ true R) ρ) / 2)
      atTop (𝓝 0) := by
    simpa only [zero_add, zero_div] using
      ((fieldBall_localField_tendsto (fun _ => diskBoundary p false) n).add
        (fieldBall_localField_tendsto (fun _ => diskBoundary p true) n)).div_const 2
  refine squeeze_zero' (Eventually.of_forall fun _ => tv_nonneg) ?_ hlim
  filter_upwards [eventually_ge_atTop n] with R hR
  rw [mixedDiskLocalLaw_field hF p hR]
  exact tv_half_mixture_le (μ false R) (μ true R) ρ

theorem mixedDiskLocalLaw_finite (hF : S43.U6_1a) (p : Bool) (R n : ℕ) :
    IsFiniteMeasure (mixedDiskLocalLaw p R n) := by
  let := mixedDiskSamples_probability hF p R
  exact inferInstanceAs (IsFiniteMeasure ((mixedDiskSamples p R).map _))

theorem localDiskLimit_field_tendsto (hF : S43.U6_1a) {p : Bool}
    {Q : Measure WallSample} [IsProbabilityMeasure Q] (hQ : LocalDiskLimit p Q)
    (n : ℕ) : Tendsto (fun R => tv ((mixedDiskLocalLaw p R n).map Prod.fst)
      (Q.map (fun x => localField (fieldBall n) x.1))) atTop (𝓝 0) := by
  have (R : ℕ) : IsFiniteMeasure (mixedDiskLocalLaw p R n) :=
    mixedDiskLocalLaw_finite hF p R n
  have h := tendsto_tv_map measurable_fst (hQ n)
  rw [Measure.map_map measurable_fst (measurable_sphereLocalReadout n)] at h
  exact h

theorem localDiskLimit_localField (hF : S43.U6_1a) {p : Bool}
    {Q : Measure WallSample} [IsProbabilityMeasure Q] (hQ : LocalDiskLimit p Q)
    (n : ℕ) : Q.map (fun x => localField (fieldBall n) x.1) =
      auxiliaryLaw.map (localField (fieldBall n)) := by
  let : IsProbabilityMeasure auxiliaryLaw := auxiliaryLaw_probability
  have (R : ℕ) : IsFiniteMeasure (mixedDiskLocalLaw p R n) :=
    mixedDiskLocalLaw_finite hF p R n
  have h := localDiskLimit_field_tendsto hF hQ n
  ext A hA
  have he := tendsto_nhds_unique
    (tendsto_measure_real_of_tv _ _ h hA)
    (tendsto_measure_real_of_tv _ _ (mixedDiskLocalLaw_field_tendsto hF p n) hA)
  simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using congrArg ENNReal.ofReal he

/-- Local joint convergence identifies one compatible scalar field law;
the conclusion is not merely a family of unrelated local marginals. -/
theorem localDiskLimit_field (hF : S43.U6_1a) {p : Bool}
    {Q : Measure WallSample} [IsProbabilityMeasure Q] (hQ : LocalDiskLimit p Q) :
    Q.map Prod.fst = auxiliaryLaw := by
  obtain ⟨f, _, hf, he⟩ := glue_local_fields Q (fun x => fieldCoordinates x.1)
    (measurable_fieldCoordinates.comp measurable_fst)
    (ae_of_all _ fun x => fieldCoordinates_compatible x.1)
    (localDiskLimit_localField hF hQ)
  calc
    Q.map Prod.fst = Q.map f := Measure.map_congr (by
      filter_upwards [he] with x hx
      exact (fieldCoordinates_injective (funext hx)).symm)
    _ = auxiliaryLaw := hf

theorem sphereGeometry_of_localLimit (hF : S43.U6_1a) {p : Bool}
    {Q : Measure WallSample} [IsProbabilityMeasure Q] (hQ : LocalDiskLimit p Q)
    (hv : ∀ᵐ x ∂Q, ValidSystem p x.2)
    (hp : ∀ᵐ x ∂Q, ∀ W, Occurs x.2 W → pole ∉ W.loop.trace)
    (hcle : ∃ ν : ProbabilityMeasure ST3.LoopCollection,
      S43.IsWholePlaneNestedCLE4 ν ∧ Q.map (fun x => unmarked x.2) = (ν : Measure _)) :
    SphereGeometry p Q :=
  ⟨inferInstance, localDiskLimit_field hF hQ, hv, hp, hcle⟩

end CriticalFK.P203
