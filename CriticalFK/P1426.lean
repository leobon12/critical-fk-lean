import CriticalFK.P1426Sum
import CriticalFK.P1426Limit

/-! P1426: the local limit of one nuisance sweep, `P1298.Gap1`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1426
open I01

theorem endpoints : S12.L7_8_endpoints := P442.L7_8_endpoints_of P73.E3_3_of

/-- Integrable majorant, uniform in the scale. -/
theorem term_bound (m : ℕ) {P : ℕ → ℝ} {z : ℕ → ℤ × ℤ} {ζ : ℝ × ℝ} (hP1 : ∀ j, 1 < P j)
    (hP : Tendsto P atTop atTop)
    (hz : Tendsto (fun j => S12.scaledEndpoint (P j) (z j)) atTop (𝓝 ζ)) (f : Test) :
    ∀ᶠ j in atTop, ∀ t : ℝ, 0 ≤ t → |lengthTerm m (P j) (z j) f (S12.stepCount (P j) t)| ≤
      (Icc (0:ℝ) (2 * ((m : ℝ) + 1) + 1)).indicator (fun _ => (densBound m + 1) * ‖f‖) t := by
  have ha : 0 < 1 / ((m : ℝ) + 1) := by positivity
  have hm := m.cast_nonneg (α := ℝ)
  have ha1 : 1 / ((m : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  obtain ⟨P₀, H⟩ := endpoints.1 (1 / ((m : ℝ) + 1)) (2 * ((m : ℝ) + 1) + 1) ha (by linarith)
    (Metric.closedBall ζ 1) (isCompact_closedBall ζ 1) 1 one_pos
  filter_upwards [hP.eventually_ge_atTop P₀,
    hz.eventually (Metric.closedBall_mem_nhds ζ one_pos),
    (P33.tendsto_peelingTime.comp hP).eventually_ge_atTop 1] with j h1 h2 h3 t ht
  have hT : 0 < F05.peelingTime (P j) := P33.peelingTime_pos (hP1 j)
  have h3 : 1 ≤ F05.peelingTime (P j) := h3
  set n := S12.stepCount (P j) t with hn
  have hB : 0 ≤ (densBound m + 1) * ‖f‖ :=
    mul_nonneg (by linarith [densBound_nonneg m]) (norm_nonneg _)
  have n1 : (n : ℝ) / F05.peelingTime (P j) ≤ t := by
    rw [div_le_iff₀ hT, mul_comm]
    exact Nat.floor_le (by positivity)
  have n2 : t < (n : ℝ) / F05.peelingTime (P j) + 1 := by
    have h4 : F05.peelingTime (P j) * t < n + 1 := Nat.lt_floor_add_one _
    have h5 : t < ((n : ℝ) + 1) / F05.peelingTime (P j) := by rwa [lt_div_iff₀ hT, mul_comm]
    have h6 : 1 / F05.peelingTime (P j) ≤ 1 := (div_le_one hT).2 h3
    rw [add_div] at h5; linarith
  by_cases c1 : (n : ℝ) / F05.peelingTime (P j) ≤ 1 / ((m : ℝ) + 1)
  · rw [lengthTerm, cut_left c1]
    simpa using indicator_nonneg (fun _ _ => hB) t
  by_cases c2 : 2 * ((m : ℝ) + 1) ≤ (n : ℝ) / F05.peelingTime (P j)
  · rw [lengthTerm, cut_right c2]
    simpa using indicator_nonneg (fun _ _ => hB) t
  rw [not_le] at c1 c2
  rw [indicator_of_mem (show t ∈ Icc (0:ℝ) (2 * ((m : ℝ) + 1) + 1) from ⟨ht, by linarith⟩)]
  have hL := H (P j) h1 (hP1 j) t ⟨by linarith, by linarith⟩ (z j) h2
  rw [← hn] at hL
  have hd := dens_bound m (t := t) (by linarith) (S12.scaledEndpoint (P j) (z j))
  have hE : P j ^ 2 * (S12.endpointLaw n {z j}).toReal ≤ densBound m + 1 := by
    linarith [(abs_lt.1 hL).2]
  have hE0 : 0 ≤ P j ^ 2 * (S12.endpointLaw n {z j}).toReal := by positivity
  have hw : |wordTest (P j) n (z j) f| ≤ ‖f‖ := bound_test _ (wordPath_mass _ _ _).2 f _
  have hc := P1298.timeCut_mem m ((n : ℝ) / F05.peelingTime (P j))
  have he : 0 ≤ (if n = 0 then 0 else
      Real.exp (-((n : ℝ) / F05.peelingTime (P j) - 1) ^ 2 / 2)) ∧
      (if n = 0 then 0 else
      Real.exp (-((n : ℝ) / F05.peelingTime (P j) - 1) ^ 2 / 2)) ≤ 1 := by
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨(Real.exp_pos _).le, exp_le _⟩
  rw [lengthTerm, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg he.1 hc.1) hE0)]
  refine mul_le_mul ?_ hw (abs_nonneg _) (by linarith [densBound_nonneg m])
  exact (mul_le_of_le_one_left hE0 (mul_le_one₀ he.2 hc.1 hc.2)).trans hE

theorem term_tendsto (m : ℕ) {P : ℕ → ℝ} {z : ℕ → ℤ × ℤ} {ζ : ℝ × ℝ} (hP1 : ∀ j, 1 < P j)
    (hP : Tendsto P atTop atTop)
    (hz : Tendsto (fun j => S12.scaledEndpoint (P j) (z j)) atTop (𝓝 ζ)) (f : Test)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun j => lengthTerm m (P j) (z j) f (S12.stepCount (P j) t)) atTop
      (𝓝 (weight m ζ t * bridgeTest ζ t f)) := by
  have hd : Tendsto (fun j => (S12.stepCount (P j) t : ℝ) / F05.peelingTime (P j)) atTop (𝓝 t) :=
    P443.duration_tendsto hP1 hP ht tendsto_const_nhds
  have he : Tendsto (fun j => P j ^ 2 * (S12.endpointLaw (S12.stepCount (P j) t) {z j}).toReal)
      atTop (𝓝 (S12.cauchyPairDensity t ζ)) := by
    refine (dens_tendsto ht tendsto_const_nhds hz).congr_dist (Metric.tendsto_nhds.2 fun ε hε => ?_)
    obtain ⟨P₀, H⟩ := endpoints.1 t (t + 1) ht (by linarith) (Metric.closedBall ζ 1)
      (isCompact_closedBall ζ 1) ε hε
    filter_upwards [hP.eventually_ge_atTop P₀,
      hz.eventually (Metric.closedBall_mem_nhds ζ one_pos)] with j h1 h2
    have := H (P j) h1 (hP1 j) t ⟨le_rfl, by linarith⟩ (z j) h2
    rwa [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm, Real.dist_eq]
  have hx : Tendsto (fun j => if S12.stepCount (P j) t = 0 then 0 else
      Real.exp (-((S12.stepCount (P j) t : ℝ) / F05.peelingTime (P j) - 1) ^ 2 / 2)) atTop
      (𝓝 (Real.exp (-(t - 1) ^ 2 / 2))) := by
    have hc : Continuous fun s : ℝ => Real.exp (-(s - 1) ^ 2 / 2) := by fun_prop
    refine ((hc.tendsto t).comp hd).congr' ?_
    filter_upwards [hd.eventually (lt_mem_nhds ht)] with j hj
    rw [ite_eq_right]
    · rfl
    · intro h0; simp [h0] at hj
  exact ((hx.mul (((P1298.timeCut_continuous m).tendsto t).comp hd)).mul he).mul
    (wordTest_tendsto hP1 hP ht tendsto_const_nhds hz f)

/-- `P1298.Gap1`: the scaled words of one nuisance sweep with prescribed endpoint converge. -/
theorem Gap1_of : CriticalFK.P1298.Gap1 := by
  intro m
  refine ⟨limitLayer m, limit_ne_zero m, limit_continuous m, fun P z ζ hP1 hP hz =>
    ⟨fun j => layer_finite m (hP1 j) (z j), inferInstance, fun f => ?_⟩⟩
  simp only [limit_integral]
  refine Tendsto.congr (fun j => (layer_integral m (hP1 j) (z j) f).symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun j => ?_) ?_
    (box_integrable (2 * ((m : ℝ) + 1) + 1) ((densBound m + 1) * ‖f‖)) ?_
  · have hs : Measurable fun t : ℝ => S12.stepCount (P j) t := by
      unfold S12.stepCount; fun_prop
    exact ((measurable_of_countable (lengthTerm m (P j) (z j) f)).comp hs).aestronglyMeasurable
  · filter_upwards [term_bound m hP1 hP hz f] with j hj
    filter_upwards [ae_positive] with t ht
    exact hj t ht.le
  · filter_upwards [ae_positive] with t ht
    exact term_tendsto m hP1 hP hz f ht

end CriticalFK.P1426
