import CriticalFK.P1024Counting

/-! Setwise convergence preserves upper bounds for nonnegative moments.
Applied to the local joint readout, this transfers disk counting bounds
and constructs the required exhaustion of the wall marginal. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1024
open S10 P203 Lib.N25_2

theorem lintegral_le_of_setwise {X : Type} [MeasurableSpace X]
    (μ : ℕ → Measure X) (ν : Measure X)
    (hlim : ∀ A, MeasurableSet A →
      Tendsto (fun n => μ n A) atTop (𝓝 (ν A)))
    (f : X → ℝ≥0∞) (C : ℝ≥0∞)
    (hbound : ∀ᶠ n in atTop, (∫⁻ x, f x ∂μ n) ≤ C) :
    (∫⁻ x, f x ∂ν) ≤ C := by
  rw [lintegral_eq_nnreal]
  refine iSup₂_le fun φ hφ => ?_
  have hs : Tendsto (fun n => (φ.map ((↑) : ℝ≥0 → ℝ≥0∞)).lintegral (μ n))
      atTop (𝓝 ((φ.map ((↑) : ℝ≥0 → ℝ≥0∞)).lintegral ν)) := by
    simp only [SimpleFunc.map_lintegral]
    apply tendsto_finset_sum
    intro r hr
    exact ENNReal.Tendsto.const_mul (hlim _ (φ.measurableSet_fiber r))
      (Or.inr ENNReal.coe_ne_top)
  apply le_of_tendsto hs
  filter_upwards [hbound] with n hn
  rw [← SimpleFunc.lintegral_eq_lintegral]
  exact (lintegral_mono hφ).trans hn

theorem lintegral_le_of_tv {X : Type} [MeasurableSpace X]
    (μ : ℕ → Measure X) (ν : Measure X)
    [∀ n, IsFiniteMeasure (μ n)] [IsFiniteMeasure ν]
    (hlim : Tendsto (fun n => tv (μ n) ν) atTop (𝓝 0))
    (f : X → ℝ≥0∞) (C : ℝ≥0∞)
    (hbound : ∀ᶠ n in atTop, (∫⁻ x, f x ∂μ n) ≤ C) :
    (∫⁻ x, f x ∂ν) ≤ C := by
  apply lintegral_le_of_setwise μ ν _ f C hbound
  intro A hA
  have h := (ENNReal.continuous_ofReal.tendsto _).comp
    (tendsto_measure_real_of_tv μ ν hlim hA)
  simpa only [Function.comp_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using h

theorem localWallCounting_apply {O : Set ST3.Sphere} {B : Set S10.Wall}
    (hB : MeasurableSet B) (hO : ∀ W ∈ B, W.loop.trace ⊆ O)
    (S : WallSystem) : localWallCounting O S B = wallCounting S B := by
  rw [localWallCounting, Measure.restrict_apply hB]
  congr 1
  exact inter_eq_left.mpr hO

theorem second_moment_limit (hF : S43.U6_1a) {p : Bool}
    {Q : Measure WallSample} [IsProbabilityMeasure Q]
    (hl : LocalDiskLimit p Q) {B : Set S10.Wall} (hB : MeasurableSet B)
    (n : ℕ) (hBball : ∀ W ∈ B, W.loop.trace ⊆ S43.disk ((n : ℝ) + 1))
    (C : ℝ≥0∞)
    (hbound : ∀ R, (∫⁻ x, (wallCounting x.2 B) ^ 2 ∂mixedDiskSamples p R) ≤ C) :
    (∫⁻ x, (wallCounting x.2 B) ^ 2 ∂Q) ≤ C := by
  let f : LocalAuxiliaryField (fieldBall n) × Measure S10.Wall → ℝ≥0∞ :=
    fun x => (x.2 B) ^ 2
  have hf : Measurable f := ((Measure.measurable_coe hB).comp measurable_snd).pow_const 2
  have hq : (∫⁻ x, f x ∂Q.map (sphereLocalReadout n)) =
      ∫⁻ x, (wallCounting x.2 B) ^ 2 ∂Q := by
    rw [lintegral_map hf (measurable_sphereLocalReadout n)]
    apply lintegral_congr
    intro x
    dsimp [f, sphereLocalReadout]
    rw [localWallCounting_apply hB hBball]
  have hm (R : ℕ) : IsFiniteMeasure (mixedDiskLocalLaw p R n) :=
    mixedDiskLocalLaw_finite hF p R n
  rw [← hq]
  apply lintegral_le_of_tv _ _ (hl n) f C
  filter_upwards [eventually_ge_atTop n] with R hR
  rw [mixedDiskLocalLaw, lintegral_map hf (measurable_diskLocalReadout hR)]
  convert hbound R using 1
  apply lintegral_congr
  intro x
  dsimp [f, diskLocalReadout]
  rw [localWallCounting_apply hB hBball]

/-- The analytic input contains only finite-disk second moments on
measurable, spatially bounded wall windows, together with their coverage. -/
def DiskCountingWindows (p : Bool) : Prop :=
  ∃ B : ℕ → Set S10.Wall,
    (∀ m, MeasurableSet (B m) ∧
      (∃ n : ℕ, ∀ W ∈ B m, W.loop.trace ⊆ S43.disk ((n : ℝ) + 1)) ∧
      ∃ C : ℝ≥0∞, C < ∞ ∧
        ∀ R, (∫⁻ x, (wallCounting x.2 (B m)) ^ 2 ∂mixedDiskSamples p R) ≤ C) ∧
    ∀ W : S10.Wall, W.Valid → pole ∉ W.loop.trace → ∃ m, W ∈ B m

theorem countingControl_of_windows (hF : S43.U6_1a) {p : Bool}
    {Q : Measure WallSample} (hg : SphereGeometry p Q)
    (hl : LocalDiskLimit p Q) (hw : DiskCountingWindows p) : CountingControl p Q := by
  let := hg.probability
  rcases hw with ⟨B, hB, hcover⟩
  have hb (m : ℕ) : ∃ C : ℝ≥0∞, C < ∞ ∧
      (∀ R, (∫⁻ x, (wallCounting x.2 (B m)) ^ 2 ∂mixedDiskSamples p R) ≤ C) ∧
      (∫⁻ x, (wallCounting x.2 (B m)) ^ 2 ∂Q) ≤ C := by
    obtain ⟨n, hn⟩ := (hB m).2.1
    obtain ⟨C, hC, hbd⟩ := (hB m).2.2
    exact ⟨C, hC, hbd, second_moment_limit hF hl (hB m).1 n hn C hbd⟩
  refine ⟨sigmaFinite_wall_marginal B (fun m => (hB m).1) ?_ ?_,
    B, fun m => ⟨(hB m).1, (hB m).2.1, hb m⟩, hcover⟩
  · intro m
    obtain ⟨C, hC, _, hQC⟩ := hb m
    exact finite_first_moment_of_second (hQC.trans_lt hC)
  · filter_upwards [hg.valid, hg.avoids_pole] with x hv hp
    intro W hW
    exact hcover W (hv.1 W hW).1 (hp W hW)

end CriticalFK.P1024
