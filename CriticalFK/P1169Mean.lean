import CriticalFK.P1169Trace

/-! P1169: a constant trace from means which are right outside smaller and
smaller neighbourhoods of one boundary point. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P1169
open S10 P205

variable {f : SphereMap} {V : Region} {U : Window}

/-- The boundary value of the chart, in the plane. -/
def rimPoint (f : SphereMap) (θ t : ℝ) : ℂ := localCoord f (cis (θ + t))

theorem rim_ne (hf : Extended f disc V) (hVU : frontier V ⊆ onSphere U) (θ t : ℝ) :
    f (pt (cis (θ + t))) ≠ pole := by
  obtain ⟨z, -, hz⟩ := hVU (circle_frontier hf (cis_norm (θ + t)))
  rw [← hz]
  exact OnePoint.coe_ne_infty z

theorem rim_spec (hf : Extended f disc V) (hVU : frontier V ⊆ onSphere U) (θ t : ℝ) :
    f (pt (cis (θ + t))) = pt (rimPoint f θ t) := (pt_local (rim_ne hf hVU θ t)).symm

theorem rim_continuous (hf : Extended f disc V) (hVU : frontier V ⊆ onSphere U) (θ : ℝ) :
    Continuous (rimPoint f θ) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  refine (local_tendsto hf (cis_norm (θ + t)).le (rim_spec hf hVU θ t)).comp
    (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun s => ?_⟩)
  · exact (cis_continuous.comp (continuous_const.add continuous_id)).tendsto t
  · exact mem_closedBall_zero_iff.2 (cis_norm (θ + s)).le

theorem rim_single (hf : Extended f disc V) (hi : InjOn f (closure disc))
    (hVU : frontier V ⊆ onSphere U) (θ : ℝ) (x : ℂ) :
    {t | t ∈ Ioo (-Real.pi) Real.pi ∧ rimPoint f θ t = x}.Subsingleton := by
  rintro s ⟨hs, hsx⟩ t ⟨ht, htx⟩
  have hc (r : ℝ) : pt (cis (θ + r)) ∈ closure disc :=
    image_closure_subset_closure_image OnePoint.continuous_coe
      ⟨_, by rw [Lib.N74_1Full.closure_D]; exact mem_closedBall_zero_iff.2 (cis_norm _).le, rfl⟩
  have h1 : pt (cis (θ + s)) = pt (cis (θ + t)) := hi (hc s) (hc t) (by
    rw [rim_spec hf hVU, rim_spec hf hVU, hsx, htx])
  have h2 : cis (θ + s) = cis (θ + t) := OnePoint.coe_injective h1
  have h3 : Complex.exp (s * Complex.I) = Complex.exp (t * Complex.I) := by
    have h4 (r : ℝ) : cis (θ + r) = Complex.exp (θ * Complex.I) * Complex.exp (r * Complex.I) := by
      unfold cis
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h4, h4] at h2
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) h2
  have h5 := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by simpa using hs.1) (by simpa using hs.2.le)
    (by simpa using ht.1) (by simpa using ht.2.le) h3
  exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h5

/-- The angles near the exceptional point have small weight. -/
theorem rim_small (hf : Extended f disc V) (hi : InjOn f (closure disc))
    (hVU : frontier V ⊆ onSphere U) (θ : ℝ) (x : ℂ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ) :
    Tendsto (fun j : ℕ => ∫ t, {t | ‖rimPoint f θ t - x‖ < 1 / ((j : ℝ) + 1)}.indicator
      (fun t => |ψ t|) t) atTop (𝓝 0) := by
  have hint := (hψ.1.continuous.integrable_of_hasCompactSupport (μ := volume) hψ.2.1).abs
  have hm (j : ℕ) : MeasurableSet {t | ‖rimPoint f θ t - x‖ < 1 / ((j : ℝ) + 1)} :=
    (isOpen_lt ((rim_continuous hf hVU θ).sub continuous_const).norm continuous_const).measurableSet
  have h := tendsto_integral_of_dominated_convergence (μ := volume) (f := fun _ : ℝ => (0 : ℝ))
    (fun t => |ψ t|) (F := fun (j : ℕ) t => {t | ‖rimPoint f θ t - x‖ < 1 / ((j : ℝ) + 1)}.indicator
      (fun t => |ψ t|) t) (fun j => (hint.indicator (hm j)).aestronglyMeasurable) hint
    (fun j => ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => abs_nonneg _) t)]
      exact indicator_le_self' (fun _ _ => abs_nonneg _) t) ?_
  · simpa using h
  · have h0 := (rim_single hf hi hVU θ x).measure_zero volume
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with t ht
    by_cases hI : t ∈ Ioo (-Real.pi) Real.pi
    · have hx : 0 < ‖rimPoint f θ t - x‖ :=
        norm_pos_iff.2 (sub_ne_zero.2 fun h => ht ⟨hI, h⟩)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hx] with j hj
      rw [indicator_of_notMem (by simpa using hj.le)]
    · have : ψ t = 0 := image_eq_zero_of_notMem_tsupport fun h => hI (hψ.2.2 h)
      refine tendsto_const_nhds.congr fun j => ?_
      by_cases h : t ∈ {t | ‖rimPoint f θ t - x‖ < 1 / ((j : ℝ) + 1)}
      · rw [indicator_of_mem h, this, abs_zero]
      · rw [indicator_of_notMem h]

end CriticalFK.P1169
