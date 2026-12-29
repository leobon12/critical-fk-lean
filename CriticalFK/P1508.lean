import CriticalFK.P1332Plan
import CriticalFK.P1426
import CriticalFK.P1427
import CriticalFK.P1428Main
import CriticalFK.P1429

/-! Scalar identification with duration cutoff: the localized means converge along the
original extraction. The full block readings, with all payloads, are the moving parameter. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P1508
open I01 P1297 P1298 P1332

/-- The local limit of the completion stage, from the finished estimates. -/
theorem nuisance_limit (c : FiniteChartCode) (hc : c.Separable) : NuisanceLimit c :=
  P1429.Gap4_of P1426.Gap1_of P1427.Gap2_of P1428.Gap3_of c hc

/-- The integrand of `localizedMean`. -/
def ratio (c : FiniteChartCode) (m : ℕ) (P : ℝ) (r : (b : Fin c.blocks) → LocalReading c b)
    (f : ScalarRecord c →ᵇ ℝ) (t : BlockAtoms c × (Fin c.blocks → BlockSeeds)) : ℝ :=
  (∫ n, f (scalarRecord c (recordOf c P r ((t.1,n),t.2))) *
      durationCut c m (macroOf c P (t.1,n)) ∂nuisanceLaw c P t.1) /
    kernelMean c P t.1 (durationCut c m)

theorem ratio_measurable (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) (m : ℕ) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (hr : ∀ b, Measurable (r b))
    (f : ScalarRecord c →ᵇ ℝ) : Measurable (ratio c m P r f) := by
  have h := recordMean_measurable hB c P r hr
    (fun e => f (scalarRecord c e) * durationCut c m e.1)
    ((f.continuous.measurable.comp (scalarRecord_continuous c).measurable).mul
      ((durationCut_continuous c m).measurable.comp measurable_fst))
  exact h.div ((kernelMean_measurable c P (durationCut c m)).comp measurable_fst)

/-- Also at a zero denominator. -/
theorem ratio_le (c : FiniteChartCode) (m : ℕ) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (f : ScalarRecord c →ᵇ ℝ)
    (t : BlockAtoms c × (Fin c.blocks → BlockSeeds)) : |ratio c m P r f t| ≤ ‖f‖ := by
  have := P562.nuisanceLaw_probability c P t.1
  have hψ := durationCut_mem c m
  have h0 : 0 ≤ kernelMean c P t.1 (durationCut c m) := integral_nonneg fun n => (hψ _).1
  unfold ratio
  rw [abs_div, abs_of_nonneg h0]
  refine div_le_of_le_mul₀ h0 (norm_nonneg _) ?_
  unfold kernelMean
  rw [← integral_const_mul]
  have hb : ∀ n, |f (scalarRecord c (recordOf c P r ((t.1,n),t.2))) *
      durationCut c m (macroOf c P (t.1,n))| ≤ ‖f‖ * durationCut c m (macroOf c P (t.1,n)) := by
    intro n
    rw [abs_mul, abs_of_nonneg (hψ _).1]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (hψ _).1
  have hc : ∀ n, ‖f‖ * durationCut c m (macroOf c P (t.1,n)) ≤ ‖f‖ := fun n =>
    mul_le_of_le_one_right (norm_nonneg _) (hψ _).2
  refine abs_integral_le_integral_abs.trans (integral_mono
    (bdd_integrable _ (measurable_of_countable _) ‖f‖ fun n => by
      rw [abs_abs]; exact (hb n).trans (hc n))
    (bdd_integrable _ (measurable_of_countable _) ‖f‖ fun n => by
      rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (hψ _).1)]; exact hc n) hb)

/-- Convergence of the localized means, for one chart and one weakly convergent family. -/
theorem localized_tendsto (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) (hc : c.Separable)
    (P : ℕ → ℝ) (hP : Tendsto P atTop atTop)
    (ρ : ℕ → (b : Fin c.blocks) → LocalReading c b) (hρ : ∀ j b, Measurable (ρ j b))
    (ν : Fin c.blocks → Measure (BlockParameter × BlockPayload))
    (hν : ∀ b, IsProbabilityMeasure (ν b))
    (hw : ∀ b, S03.WeakLimit (fun j => referencePairLaw c b (P j) (ρ j b)) (ν b))
    (m : ℕ) (f : ScalarRecord c →ᵇ ℝ) :
    ∃ r : BlockReadings c → ℝ, Continuous r ∧
      Tendsto (fun j => localizedMean c m (P j) (ρ j) f) atTop (𝓝 (∫ x, r x ∂Measure.pi ν)) := by
  obtain ⟨r₀, hr₀, hlim⟩ := scalarRatio_limit c (nuisance_limit c hc) m f
  let r : BlockReadings c → ℝ := fun x => max (-‖f‖) (min ‖f‖ (r₀ x))
  have hrc : Continuous r := continuous_const.max (continuous_const.min hr₀)
  have hrb : ∀ x, |r x| ≤ ‖f‖ := fun x => abs_le.2 ⟨le_max_left _ _,
    max_le (by linarith [norm_nonneg f]) (min_le_left _ _)⟩
  have hYm := fun j => blockRead_measurable hB c (P j) (ρ j) (hρ j)
  have hQm := fun j => ratio_measurable hB c m (P j) (ρ j) (hρ j) f
  have hYw := blockRead_weak hB c P ρ hρ ν hν hw
  have hprob := fun ε hε => mapping_in_probability (fun j => blockTapeLaw c (P j))
    (Measure.pi ν) (fun j => {t | 1 < P j ∧ t.1 ∈ supported c})
    (fun j t => discrepancySize c (P j) t.1) (fun j => blockRead c (P j) (ρ j)) hYm
    (fun j => ratio c m (P j) (ρ j) f) r hrc
    (by
      intro φ t x hφ ht hd hx
      have h1 := hlim (fun k => P (φ k)) (fun k => (t k).1)
        (fun k => blockRead c (P (φ k)) (ρ (φ k)) (t k)) x (fun k => (ht k).1)
        (hP.comp hφ) (fun k => (ht k).2) hd (fun k => rowsFrom_params c _ _) hx
      have h2 : Tendsto (fun k => ratio c m (P (φ k)) (ρ (φ k)) f (t k)) atTop (𝓝 (r₀ x)) :=
        h1.congr fun k =>
          (scalarRatio_exact c hc m (P (φ k)) (ht k).1 (ρ (φ k)) (t k) (ht k).2 f).symm
      have hx' : |r₀ x| ≤ ‖f‖ :=
        le_of_tendsto h2.abs (.of_forall fun k => ratio_le c m _ _ f (t k))
      have : r x = r₀ x := by
        change max _ (min _ _) = _
        rw [min_eq_right (abs_le.1 hx').2, max_eq_right (abs_le.1 hx').1]
      rw [this]; exact h2)
    (fun j t => discrepancySize_nonneg c _ _)
    (by
      filter_upwards [hP.eventually_gt_atTop 1] with j hj
      have h : {t : BlockAtoms c × (Fin c.blocks → BlockSeeds) |
          1 < P j ∧ t.1 ∈ supported c}ᶜ = {t | t.1 ∈ (supported c)ᶜ} := by
        ext t; simp [hj]
      rw [h, tape_fst]; exact blocks_supported c hc _ hj)
    (fun δ hδ => ((discrepancy_vanishes c δ hδ).comp hP).congr fun j =>
      (tape_fst c (P j) {a | δ ≤ discrepancySize c (P j) a}).symm)
    hYw ε hε
  have hsmall := integral_small (fun j => blockTapeLaw c (P j))
    (fun j t => ratio c m (P j) (ρ j) f t - r (blockRead c (P j) (ρ j) t))
    (fun j => (hQm j).sub (hrc.measurable.comp (hYm j))) (‖f‖ + ‖f‖)
    (fun j t => (abs_sub _ _).trans (add_le_add (ratio_le c m _ _ f t) (hrb _))) hprob
  let R : BlockReadings c →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup r hrc ‖f‖ hrb
  refine ⟨r, hrc, ?_⟩
  have h1 := hYw.2.2 R
  have h2 : Tendsto (fun j => localizedMean c m (P j) (ρ j) f -
      ∫ x, R x ∂(blockTapeLaw c (P j)).map (blockRead c (P j) (ρ j))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ?_) hsmall
    rw [integral_map (hYm j).aemeasurable R.continuous.measurable.aestronglyMeasurable]
    have i1 := bdd_integrable (blockTapeLaw c (P j)) (hQm j) ‖f‖ (ratio_le c m _ _ f)
    have i2 := bdd_integrable (blockTapeLaw c (P j)) (hrc.measurable.comp (hYm j)) ‖f‖
      (fun t => hrb _)
    have e : localizedMean c m (P j) (ρ j) f -
        ∫ t, R (blockRead c (P j) (ρ j) t) ∂blockTapeLaw c (P j) =
        ∫ t, (ratio c m (P j) (ρ j) f t - r (blockRead c (P j) (ρ j) t))
          ∂blockTapeLaw c (P j) := (integral_sub i1 i2).symm
    rw [e]
    exact abs_integral_le_integral_abs
  have h3 := h2.add h1
  rw [zero_add] at h3
  exact h3.congr fun j => sub_add_cancel _ _

/-- **P1332.Gap1**: the localized means form a Cauchy sequence along the original extraction. -/
theorem Gap1_of (hB : I01.BlockReadoutBorel) : CriticalFK.P1332.Gap1 := by
  intro Ω _ p F L hex c hc m f
  obtain ⟨r, -, h⟩ := localized_tendsto hB c hc p.scale hex.1.1.1 (fun j => F j c)
    (fun j b => hex.2.1.1 j c b) (L.reference c) (fun b => (hex.2.2.1 c b).1)
    (fun b => (hex.2.2.1 c b).2) m f
  exact h.cauchySeq

end CriticalFK.P1508
