import CriticalFK.P60BumpLaw
import IGBlueprint.Lib.N76_1FinRead

noncomputable section
open MeasureTheory Set Filter Topology Metric TopologicalSpace QuantumZipper LQGMetric
open scoped ENNReal NNReal Classical Distributions

namespace CriticalFK.P60

open IGBlueprint IGBlueprint.Lib
open N76_1Fin N76_1CircleIndex N76_1ZeroWidth N76_1ChartIndex
open GaussianLQG.Realization SmallGammaGeodesics.MeasPair

variable {U V : Window} {F : ℂ → ℂ} {z : ℂ} {r ρ t R : ℝ} {n : ℕ}

theorem pushed_bump_average (hF : DifferentiableOn ℂ F (points V))
    (hr : 0 < r) (ht : 0 < t) (hrt : t + r ≤ ρ)
    (hρ : closedBall z ρ ⊆ points V) (hn : (2 : ℝ)⁻¹ ^ n ≤ t)
    (hR : GaussianLQG.circleMeasure z r (closedBall 0 R)ᶜ = 0)
    (φ : Test V) (hφ : ∀ w, φ w = bumpMeas n (GaussianLQG.circleMeasure z r) R w)
    (ψ : Test U) (hpush : ∀ a : ℂ → ℝ, ∫ w, a w * ψ w = ∫ w, a (F w) * φ w)
    {a : ℂ → ℝ} (ha : Measurable a) {C : ℝ} (hC : ∀ w, ‖a w‖ ≤ C) :
    ∫ w, a w * ψ w = ∫ p, a (imgPt F z r t p) ∂(diskBump t n).prod (circleUnif 0 1) := by
  haveI := diskBump_probability ht hn
  let Fm : ℂ → ℂ := (points V).piecewise F fun _ => 0
  have hFm : Measurable Fm := ContinuousOn.measurable_piecewise hF.continuousOn
    continuousOn_const V.isOpen.measurableSet
  have hFe : ∀ w ∈ points V, Fm w = F w := fun w hw => piecewise_eq_of_mem _ _ _ hw
  have he : ∫ w, a (F w) * φ w =
      ∫ w, bumpMeas n (GaussianLQG.circleMeasure z r) R w * a (Fm w) := by
    apply integral_congr_ae (ae_of_all _ fun w => ?_)
    rw [← hφ]
    by_cases hw : w ∈ points V
    · rw [hFe w hw, mul_comm]
    · have h0 : φ w = 0 := image_eq_zero_of_notMem_tsupport fun h => hw (φ.tsupport_subset h)
      rw [h0, zero_mul, mul_zero]
  rw [hpush, he, integral_mul_bumpMeas n hR, ← moll_circle_mixture ht hn z r,
    integral_map (f := fun y => a (Fm y)) (by fun_prop) (ha.comp hFm).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_unit_circle] with p hp
  rw [show p = (p.1, p.2) from rfl, imgPt_eq hF hr ht hrt hρ p.1 hp, hFe]
  exact hρ (mem_shift ht hr hrt (mem_closedBall_zero_iff.1 p.1.property) hp)

theorem chart_bump_average {h : Fld U} (hh : ChartGood h)
    (hF : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hm : MapsTo F (points V) (points U))
    (hr : 0 < r) (ht : 0 < t) (hrt : t + r < ρ)
    (hρ : closedBall z ρ ⊆ points V) (hn : (2 : ℝ)⁻¹ ^ n ≤ t)
    (hR : GaussianLQG.circleMeasure z r (closedBall 0 R)ᶜ = 0)
    (φ : Test V) (hφ : ∀ w, φ w = bumpMeas n (GaussianLQG.circleMeasure z r) R w)
    (hφs : tsupport (φ : ℂ → ℝ) ⊆ closedBall z (t + r))
    (ψ : Test U) (hψs : tsupport (ψ : ℂ → ℝ) ⊆ F '' tsupport (φ : ℂ → ℝ))
    (hpush : ∀ a : ℂ → ℝ, ∫ w, a w * ψ w = ∫ w, a (F w) * φ w) :
    h ψ = ∫ a, rawRead h (curve F (z + t • a.val) r) ∂diskBump t n := by
  haveI := diskBump_probability ht hn
  obtain ⟨B, k, m, hRoom⟩ := exists_room hF hi hm hρ
  obtain ⟨i, hi'⟩ := (((rr_tendsto.const_mul r).const_add t).eventually
    (Iio_mem_nhds (show t + r * 1 < ρ by rwa [mul_one]))).exists
  obtain ⟨l, hl⟩ := (mm_tendsto.eventually (Iio_mem_nhds (mul_pos hRoom.pos hr))).exists
  have hi'' : t + r * rr i ≤ ρ := (show t + r * rr i < ρ from hi').le
  let c : closedBall (0 : ℂ) 1 → CurveIndex := fun a => curve F (z + t • a.val) r
  have hg : ∀ a s, 0 < s → s ≤ aa k →
      (c a, s) ∈ good U (rr i) ((B : ℝ) + 1) (aa k) (mm l) 0 := fun a s hs hsa =>
    curve_good hF hρ hRoom hr (one_lt_rr i).le (shift_ball ht hi'' a)
      (by rw [pow_zero, mul_one]; exact (show mm l < m * r from hl).le) hs hsa
  have hcB : ∀ a : closedBall (0 : ℂ) 1, closedBall (z + t • a.val) r ⊆ closedBall z ρ :=
    fun a => shift_ball ht hrt.le a
  have hc : Continuous c := by
    refine Metric.continuous_iff.2 fun a ε hε => ?_
    obtain ⟨η, hη, he⟩ := chartCurve_modulus hF (isCompact_closedBall z ρ) hρ ε hε
    refine ⟨η / t, div_pos hη ht, fun a' ha' => ?_⟩
    show dist (curve F _ r) (curve F _ r) < ε
    rw [curve_eq hF hr.le ((hcB a').trans hρ), curve_eq hF hr.le ((hcB a).trans hρ)]
    refine he _ _ _ _ _ _ (hcB a') (hcB a) ?_
    rw [sub_self, abs_zero, add_zero, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht, mul_comm, ← lt_div_iff₀ ht, ← dist_eq_norm]
    exact ha'
  have hψc : tsupport (ψ : ℂ → ℝ) ⊆ (carrier U ((B : ℝ) + 1) (aa k) : Set ℂ) := by
    refine hψs.trans (Subset.trans ?_ (buffer_sub_carrier (aa_pos k)))
    rintro _ ⟨w, hw, rfl⟩
    exact hRoom.buf w (closedBall_subset_closedBall hrt.le (hφs hw))
  exact chart_average hh (diskBump t n) i B k l c hc hg (imgPt F z r t)
    (measurable_imgPt hF hr ht hrt.le hρ) (fun _ _ => rfl) ψ hψc
    (fun a ha ⟨C, hC⟩ => pushed_bump_average hF hr ht hrt.le hρ hn hR φ hφ ψ hpush ha hC)

theorem circle_bump_support (hr : 0 < r)
    (hR : GaussianLQG.circleMeasure z r (closedBall 0 R)ᶜ = 0) :
    tsupport (bumpMeas n (GaussianLQG.circleMeasure z r) R : ℂ → ℝ) ⊆
      closedBall z ((2 : ℝ)⁻¹ ^ n + r) := by
  have hK : GaussianLQG.circleMeasure z r (closedBall z r)ᶜ = 0 := by
    apply ae_iff.mp
    rw [GaussianLQG.circleMeasure_eq_circMeas]
    filter_upwards [LQGDimension.Coupling.ae_circMeas z r] with x hx
    change dist x z ≤ r
    rw [dist_eq_norm, hx, abs_of_pos hr]
  have h := bumpMeas_support hK hR n
  rwa [cthickening_closedBall (by positivity) hr.le] at h

/-- LQG's dyadic mollifier reads the same conformal image circle as IG's
uniform chart process. -/
theorem chart_bumps_tendsto {h : Fld U} (hh : ChartGood h)
    (hF : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hm : MapsTo F (points V) (points U)) (hr : 0 < r) (hrρ : r < ρ)
    (hρ : closedBall z ρ ⊆ points V)
    (hR : GaussianLQG.circleMeasure z r (closedBall 0 R)ᶜ = 0)
    (φ : ℕ → Test V) (ψ : ℕ → Test U)
    (hφ : ∀ᶠ n in atTop, ∀ w, φ n w = bumpMeas n (GaussianLQG.circleMeasure z r) R w)
    (hψs : ∀ᶠ n in atTop, tsupport (ψ n : ℂ → ℝ) ⊆ F '' tsupport (φ n : ℂ → ℝ))
    (hpush : ∀ n, ∀ a : ℂ → ℝ, ∫ w, a w * ψ n w = ∫ w, a (F w) * φ n w) :
    Tendsto (fun n => h (ψ n)) atTop (𝓝 (rawRead h (curve F z r))) := by
  let t := (ρ - r) / 2
  have ht : 0 < t := half_pos (sub_pos.2 hrρ)
  have htr : t + r < ρ := by dsimp [t]; linarith
  have hc := rawRead_cont hh hF hi hm
  have hd : ∀ z', dist z' z ≤ t → (z', r) ∈ N76_1CirclePatch.circleDomain V := by
    intro z' hz'
    exact ⟨hr, (ball_in (by rw [← dist_eq_norm]; linarith)).trans hρ⟩
  have hzero := hd z (by simp [ht.le])
  have hf : Continuous (fun a : closedBall (0 : ℂ) 1 =>
      rawRead h (curve F (z + t • a.val) r)) := by
    have ha : Continuous (fun a : closedBall (0 : ℂ) 1 => (z + t • a.val, r)) :=
      by fun_prop
    refine ContinuousOn.comp_continuous
      (g := fun p : ℂ × ℝ => rawRead h (curve F p.1 p.2))
      (f := fun a : closedBall (0 : ℂ) 1 => (z + t • a.val, r)) hc ha ?_
    intro a
    apply hd
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact mul_le_of_le_one_right ht.le (mem_closedBall_zero_iff.1 a.property)
  have hscale : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := Metric.continuousOn_iff.1 hc _ hzero (ε / 2) (half_pos hε)
  filter_upwards [hφ, hψs, hscale.eventually (Iio_mem_nhds (lt_min ht hδ))] with n hn hs hnd
  have hnt : (2 : ℝ)⁻¹ ^ n ≤ t := (hnd.trans_le (min_le_left _ _)).le
  haveI := diskBump_probability ht hnt
  have hφs : tsupport (φ n : ℂ → ℝ) ⊆ closedBall z (t + r) := by
    have he : (φ n : ℂ → ℝ) = bumpMeas n (GaussianLQG.circleMeasure z r) R := funext hn
    rw [he]
    exact (circle_bump_support hr hR).trans (closedBall_subset_closedBall (by linarith))
  rw [chart_bump_average hh hF hi hm hr ht htr hρ hnt hR (φ n) hn hφs (ψ n) hs (hpush n),
    Real.dist_eq]
  refine (avg_close hf.aestronglyMeasurable (ε := ε / 2) ?_).trans_lt (half_lt_self hε)
  filter_upwards [ae_diskBump_norm ht hnt] with a ha
  have ha' : dist (z + t • a.val) z ≤ (2 : ℝ)⁻¹ ^ n := by
    simpa only [dist_eq_norm, add_sub_cancel_left] using ha
  apply (hu (z + t • a.val, r) (hd _ (ha'.trans hnt)) ?_).le
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
  exact ha'.trans_lt (hnd.trans_le (min_le_right _ _))

end CriticalFK.P60
