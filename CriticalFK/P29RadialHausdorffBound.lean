import CriticalFK.P29RadialSmallCovers
import Mathlib.MeasureTheory.Measure.Hausdorff

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace CriticalFK.P29

/-- Hausdorff length of a compact uniform-scale set is controlled by the
square root of the length of any open neighborhood in the parameter line. -/
theorem radial_hausdorff_image_le_open_length (f : OpenPartialHomeomorph ℂ ℂ)
    {Q : Set ℂ} (hQ : IsCompact Q) (hsource : Q ⊆ f.source)
    {E : Set ℝ} (hE : IsCompact E) (y : ℝ) {A : ℝ} (hA : 1 ≤ A) (H M : ℝ≥0)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hballs : ∀ t ∈ E, closedBall (Complex.mk t y) b ⊆ Q)
    (hmetric : ∀ t ∈ E, Complex.mk t y ∈ radialScaleSet f Q A H δ)
    (hstrip : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      imageMeasure f Q {z | dist z.im y ≤ r} ≤ (M : ℝ≥0∞) * ENNReal.ofReal r)
    {U : Set ℝ} (hUopen : IsOpen U) (hEU : E ⊆ U) (hUfin : volume U ≠ ⊤) :
    Measure.hausdorffMeasure 1 ((fun t : ℝ => f (Complex.mk t y)) '' E) ≤
      ENNReal.ofReal (Real.sqrt (radialLengthConstant A H * (M : ℝ) * (volume U).toReal / Real.pi)) := by
  have hex (n : ℕ) := radial_exists_small_image_cover f hQ hsource hE y hA H M hb hδ
    hballs hmetric hstrip hUopen hEU hUfin
    (by positivity : 0 < (1 / ((n : ℝ) + 1)))
  choose s r hr hballs' hcover hdiam hsum using hex
  let T (n : ℕ) (i : s n) : Set ℂ := f '' closedBall (Complex.mk i.val y) (r n)
  have hmax : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hh := Measure.hausdorffMeasure_le_liminf_sum 1
    ((fun t : ℝ => f (Complex.mk t y)) '' E)
    (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) hmax T
    (Eventually.of_forall (fun n i => hdiam n i.val i.property))
    (Eventually.of_forall (fun n => by
      simpa only [T, iUnion_subtype] using hcover n))
  apply hh.trans
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently
  apply Eventually.of_forall
  intro n
  have heq : ∑ i : s n, ediam (T n i) ^ (1 : ℝ) =
      ENNReal.ofReal (∑ t ∈ s n, diam (f '' closedBall (Complex.mk t y) (r n))) := by
    simp only [ENNReal.rpow_one]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => diam_nonneg)]
    calc
      _ = ∑ i : s n, ENNReal.ofReal
          (diam (f '' closedBall (Complex.mk i.val y) (r n))) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (ENNReal.ofReal_toReal
          (((isCompact_closedBall _ _).image_of_continuousOn
            (f.continuousOn.mono ((hballs' n i.val i.property).trans hsource))).isBounded.ediam_ne_top)).symm
      _ = _ := Finset.sum_coe_sort (s n) (fun t : ℝ =>
        ENNReal.ofReal (diam (f '' closedBall (Complex.mk t y) (r n))))
  rw [heq]
  apply ENNReal.ofReal_le_ofReal
  apply Real.le_sqrt_of_sq_le
  exact (le_div_iff₀ Real.pi_pos).mpr (by simpa only [mul_comm] using hsum n)

/-- Outer regularity removes the open neighborhood from the length bound. -/
theorem radial_hausdorff_image_le_length (f : OpenPartialHomeomorph ℂ ℂ)
    {Q : Set ℂ} (hQ : IsCompact Q) (hsource : Q ⊆ f.source)
    {E : Set ℝ} (hE : IsCompact E) (y : ℝ) {A : ℝ} (hA : 1 ≤ A) (H M : ℝ≥0)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hballs : ∀ t ∈ E, closedBall (Complex.mk t y) b ⊆ Q)
    (hmetric : ∀ t ∈ E, Complex.mk t y ∈ radialScaleSet f Q A H δ)
    (hstrip : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      imageMeasure f Q {z | dist z.im y ≤ r} ≤ (M : ℝ≥0∞) * ENNReal.ofReal r) :
    Measure.hausdorffMeasure 1 ((fun t : ℝ => f (Complex.mk t y)) '' E) ≤
      ENNReal.ofReal (Real.sqrt (radialLengthConstant A H * (M : ℝ) * (volume E).toReal / Real.pi)) := by
  let C : ℝ := radialLengthConstant A H * (M : ℝ)
  have hC : 0 ≤ C := by
    have hA0 : 0 ≤ A := by linarith
    dsimp [C, radialLengthConstant]
    positivity
  have hcont : Continuous (fun e : ℝ =>
      ENNReal.ofReal (Real.sqrt (C * ((volume E).toReal + e) / Real.pi))) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have ht := (hcont.continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  suffices hs : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
      Measure.hausdorffMeasure 1 ((fun t : ℝ => f (Complex.mk t y)) '' E) ≤
        ENNReal.ofReal (Real.sqrt (C * ((volume E).toReal + e) / Real.pi)) by
    simpa only [add_zero, C] using ge_of_tendsto ht hs
  filter_upwards [self_mem_nhdsWithin] with e he
  change 0 < e at he
  obtain ⟨U, hEU, hUopen, hU⟩ := E.exists_isOpen_lt_add (μ := (volume : Measure ℝ))
    hE.measure_ne_top (ENNReal.ofReal_pos.mpr he).ne'
  have hsumfin : volume E + ENNReal.ofReal e ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hE.measure_ne_top, ENNReal.ofReal_ne_top⟩
  have hUfin : volume U ≠ ⊤ := (hU.trans (lt_top_iff_ne_top.mpr hsumfin)).ne
  have hUreal := ENNReal.toReal_mono hsumfin hU.le
  rw [ENNReal.toReal_add hE.measure_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal he.le] at hUreal
  apply (radial_hausdorff_image_le_open_length f hQ hsource hE y hA H M hb hδ
    hballs hmetric hstrip hUopen hEU hUfin).trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hUreal hC) Real.pi_pos.le

end CriticalFK.P29
