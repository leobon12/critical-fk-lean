import CriticalFK.P850Cont
import CriticalFK.P850Weak

/-! P850, 6: the mean over mark and angle of a function of finitely many values of the field and of the area; it is bounded, measurable, and
converges when field, area measure and parameter converge. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
open IGBlueprint.Lib.N40_1Fin (CV)
namespace CriticalFK.P850
open S04 S49 P88
attribute [local irreducible] chg P607.centered P607.pointField seen

/-! ## The mean over the mark and the angle -/

variable {n : ℕ} (φ : Fin n → Test pWin) (f : (Fin n → ℝ) → ℝ) (g : ℝ → ℝ)

def obs (γ θ : ℝ) (h : StripField) (z : ℂ) : ℝ := f fun i => seen γ θ h z (φ i)
def area (d : DiskState) : ℝ := ((d.2.1 : Measure ℂ) univ).toReal
def inner (γ θ : ℝ) (d : DiskState) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (obs φ f γ θ d.1 z * g (area d)) ∂(d.2.1 : Measure ℂ)
def mean (γ : ℝ) (d : DiskState) : ℝ≥0∞ := ∫⁻ θ, inner φ f g γ θ d ∂angleLaw

variable {φ f g}

theorem measurable_area : Measurable area := (P91.measurable_mass.comp measurable_snd.fst).ennreal_toReal

theorem measurable_obs (hf : Continuous f) (γ : ℝ) : Measurable fun p : (ℝ × DiskState) × ℂ => obs φ f γ p.1.1 p.1.2.1 p.2 :=
  hf.measurable.comp (measurable_pi_iff.2 fun i => (LQGMetric.measurable_distOn_apply (φ i)).comp (measurable_seen γ))

theorem measurable_obs_z (hf : Continuous f) (γ θ : ℝ) (h : StripField) : Measurable fun z => obs φ f γ θ h z :=
  (measurable_obs (φ := φ) hf γ).comp (measurable_prodMk_left (x := (θ, ((h, 0, 0) : DiskState))))

theorem measurable_inner' (hf : Continuous f) (hg : Continuous g) (γ : ℝ) :
    Measurable fun p : ℝ × DiskState => inner φ f g γ p.1 p.2 :=
  P607.measurable_finite_integral (m := fun p : ℝ × DiskState => p.2.2.1) measurable_snd.snd.fst
    (f := fun q : (ℝ × DiskState) × ℂ => ENNReal.ofReal (obs φ f γ q.1.1 q.1.2.1 q.2 * g (area q.1.2)))
    ((measurable_obs hf γ).mul (hg.measurable.comp (measurable_area.comp measurable_fst.snd))).ennreal_ofReal

theorem measurable_mean [SFinite angleLaw] (hf : Continuous f) (hg : Continuous g) (γ : ℝ) : Measurable (mean φ f g γ) :=
  Measurable.lintegral_prod_left' (f := fun p : ℝ × DiskState => inner φ f g γ p.1 p.2) (measurable_inner' hf hg γ)

/-- The inner integral as an integral of real functions. -/
theorem inner_real (hf : Continuous f) (hf1 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg1 : ∀ v, g v ∈ Icc (0 : ℝ) 1) (γ θ : ℝ) (d : DiskState) :
    (inner φ f g γ θ d).toReal = (∫ z, obs φ f γ θ d.1 z ∂(d.2.1 : Measure ℂ)) * g (area d) := by
  rw [← integral_mul_const]
  exact (integral_eq_lintegral_of_nonneg_ae (μ := (d.2.1 : Measure ℂ)) (f := fun z => obs φ f γ θ d.1 z * g (area d))
    (ae_of_all _ fun z => mul_nonneg (hf1 _).1 (hg1 _).1) ((measurable_obs_z hf γ θ d.1).mul_const _).aestronglyMeasurable).symm

theorem inner_le (hf1 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg1 : ∀ v, g v ∈ Icc (0 : ℝ) 1) {R : ℝ} (hR : ∀ v, 0 ≤ v → g v * v ≤ R)
    (γ θ : ℝ) (d : DiskState) : inner φ f g γ θ d ≤ ENNReal.ofReal R := by
  calc _ ≤ ∫⁻ _, ENNReal.ofReal (g (area d)) ∂(d.2.1 : Measure ℂ) :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (hg1 _).1 (hf1 _).2)
    _ = ENNReal.ofReal (g (area d) * area d) := by
        rw [lintegral_const, ENNReal.ofReal_mul (hg1 _).1, area, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hR _ ENNReal.toReal_nonneg)

theorem mean_le [IsProbabilityMeasure angleLaw] (hf1 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg1 : ∀ v, g v ∈ Icc (0 : ℝ) 1) {R : ℝ}
    (hR : ∀ v, 0 ≤ v → g v * v ≤ R) (γ : ℝ) (d : DiskState) : mean φ f g γ d ≤ ENNReal.ofReal R :=
  (lintegral_mono fun θ => inner_le hf1 hg1 hR γ θ d).trans (by simp)

theorem mean_real [IsProbabilityMeasure angleLaw] (hf : Continuous f) (hg : Continuous g) (hf1 : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hg1 : ∀ v, g v ∈ Icc (0 : ℝ) 1) {R : ℝ} (hR : ∀ v, 0 ≤ v → g v * v ≤ R) (γ : ℝ) (d : DiskState) :
    (mean φ f g γ d).toReal = ∫ θ, (inner φ f g γ θ d).toReal ∂angleLaw :=
  (integral_toReal ((measurable_inner' hf hg γ).comp measurable_prodMk_right).aemeasurable
    (ae_of_all _ fun θ => (inner_le hf1 hg1 hR γ θ d).trans_lt ENNReal.ofReal_lt_top)).symm

/-- **Convergence of the mean.** -/
theorem mean_tendsto [IsProbabilityMeasure angleLaw] (hf : Continuous f) (hg : Continuous g) (hf1 : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hg1 : ∀ v, g v ∈ Icc (0 : ℝ) 1) {R : ℝ} (hR : ∀ v, 0 ≤ v → g v * v ≤ R) {γ : ℕ → ℝ} (hγ : Tendsto γ atTop (𝓝 2))
    {d : ℕ → DiskState} {d₀ : DiskState} (hh : ∀ ψ : Test quantumStrip, Tendsto (fun k => (d k).1 ψ) atTop (𝓝 (d₀.1 ψ)))
    (ha : Tendsto (fun k => (d k).2.1) atTop (𝓝 d₀.2.1)) (hi : ∀ᵐ z ∂(d₀.2.1 : Measure ℂ), ‖z‖ < 1) :
    Tendsto (fun k => (mean φ f g (γ k) (d k)).toReal) atTop (𝓝 (mean φ f g 2 d₀).toReal) := by
  have hR0 : 0 ≤ R := by simpa using hR 0 le_rfl
  have hv : Tendsto (fun k => area (d k)) atTop (𝓝 (area d₀)) := by
    have := (NNReal.continuous_coe.tendsto _).comp ((FiniteMeasure.continuous_mass.tendsto _).comp ha)
    exact this
  rw [mean_real hf hg hf1 hg1 hR, funext fun k => mean_real hf hg hf1 hg1 hR (γ k) (d k)]
  refine tendsto_integral_of_dominated_convergence (fun _ => R)
    (fun k => ((measurable_inner' hf hg (γ k)).comp measurable_prodMk_right).ennreal_toReal.aestronglyMeasurable) (integrable_const _)
    (fun k => ae_of_all _ fun θ => ?_) (ae_of_all _ fun θ => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal hR0 (inner_le hf1 hg1 hR _ _ _)
  · rw [inner_real hf hf1 hg1, funext fun k => inner_real hf hf1 hg1 (γ k) θ (d k)]
    refine Tendsto.mul ?_ ((hg.tendsto _).comp hv)
    refine weak_open ha (fun k => measurable_obs_z hf (γ k) θ (d k).1)
      (measurable_obs_z hf 2 θ d₀.1) (fun k z => hf1 _) (fun z => hf1 _) hi fun z hz => ?_
    refine tendsto_of_seq_tendsto fun p hp => ?_
    have hp1 : Tendsto (fun j => (p j).1) atTop atTop := tendsto_fst.comp hp
    have hp2 : Tendsto (fun j => (p j).2) atTop (𝓝 z) := tendsto_snd.comp hp
    refine (hf.tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
    exact seen_tendsto (hγ.comp hp1) (h := fun j => (d (p j).1).1) (fun ψ => (hh ψ).comp hp1) hp2 (by simpa using hz) θ (φ i)

end CriticalFK.P850
