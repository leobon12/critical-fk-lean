import CriticalFK.P605Plan
import CriticalFK.P790Couple
import CriticalFK.P790One

/-! `Gap6` of the plan P605: the folded modes far inside are nearly independent of
their past on `[0,1]` and nearly stationary, in total variation. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P790
open MoT CriticalFK.P605 MoT.S03F3 MoT.S03F5 MoT.S06P6

theorem separated_eq (u : ℝ) : separatedModes u =
    (Measure.infinitePi fun i : ModeIndex => jointL (i.1 + 1) u).map unzip := by
  have := fun i : ModeIndex => prob_mode i.1.succ_pos
  have m : Measurable fun a : C(ℝ, ℝ) => (pst (foldMode a), tl u (foldMode a)) :=
    (measurable_pst.comp measurable_foldMode).prodMk ((measurable_tl u).comp measurable_foldMode)
  unfold jointL separatedModes P605.modeLaw
  have mz : Measurable fun (a : ModeSample) (i : ModeIndex) => (pst (foldMode (a i)), tl u (foldMode (a i))) :=
    measurable_pi_iff.2 fun i => m.comp (measurable_pi_apply i)
  rw [← Measure.infinitePi_map_pi _ fun _ => m, Measure.map_map measurable_unzip mz]
  rfl

theorem independent_eq : independentModes =
    (Measure.infinitePi fun i : ModeIndex => (pastL (i.1 + 1)).prod (statL (i.1 + 1))).map unzip := by
  have := fun i : ModeIndex => prob_mode i.1.succ_pos
  have p1 : ∀ i : ModeIndex, IsProbabilityMeasure (pastL (i.1 + 1)) := fun i => by
    unfold pastL; infer_instance
  have p2 : ∀ i : ModeIndex, IsProbabilityMeasure (statL (i.1 + 1)) := fun i => by
    unfold statL; infer_instance
  rw [unzip_pi]
  unfold independentModes P605.modeLaw
  congr 1
  · have e : (fun i : ModeIndex => pastL (i.1 + 1)) =
        fun i : ModeIndex => (S03F3.modeLaw 1 (i.1 + 1)).map (pst ∘ foldMode) := funext fun i => by
      unfold pastL; rw [Measure.map_map measurable_pst measurable_foldMode]
    rw [e, ← Measure.infinitePi_map_pi _ fun _ => measurable_pst.comp measurable_foldMode]
    rfl
  · unfold statL
    rw [← Measure.infinitePi_map_pi _ fun _ => measurable_tl 0]
    congr 1
    funext a i
    ext t
    show a i t = a i (0 + t)
    rw [zero_add]

/-- The error of one mode. -/
def err (u : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (3 * (((n + 1 : ℕ) : ℝ) * |(5 : ℝ)| * Real.exp (-(((n + 1 : ℕ) : ℝ) * (u - 1)))) +
    Real.exp (-(2 * ((n + 1 : ℕ) : ℝ) * (u - 1))))

theorem modes_close {u : ℝ} (hu : 2 ≤ u) :
    TestClose (separatedModes u) independentModes (∑' i : ModeIndex, err u i.1) := by
  have := fun i : ModeIndex => prob_mode i.1.succ_pos
  have p1 : ∀ i : ModeIndex, IsProbabilityMeasure (pastL (i.1 + 1)) := fun i => by
    unfold pastL; infer_instance
  have p2 : ∀ i : ModeIndex, IsProbabilityMeasure (statL (i.1 + 1)) := fun i => by
    unfold statL; infer_instance
  have p3 : ∀ i : ModeIndex, IsProbabilityMeasure (jointL (i.1 + 1) u) := fun i => by
    unfold jointL; infer_instance
  have h : Coupled (Measure.infinitePi fun i : ModeIndex => (pastL (i.1 + 1)).prod (statL (i.1 + 1)))
      (Measure.infinitePi fun i : ModeIndex => jointL (i.1 + 1) u) (∑' i : ModeIndex, err u i.1) :=
    Coupled.pi fun i => coupled_of fun B hB => one_mode i.1.succ_pos hu hB
  have hc := h.close
  rw [separated_eq, independent_eq]
  exact (show TestClose _ _ _ from fun F hF hF1 => (hc F hF hF1).symm).map measurable_unzip

theorem coef_ne_top : Sk06.coefSize (fun _ => 5) ≠ ⊤ := by
  have h : Summable fun n : ℕ => (5 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    simpa [div_eq_mul_inv] using
      (((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left (5 : ℝ))
  have e : Sk06.coefSize (fun _ => 5) = ∑' n : ℕ, ENNReal.ofReal ((5 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    unfold Sk06.coefSize
    refine tsum_congr fun n => ?_
    have hp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow hp.le, ENNReal.ofReal_natCast,
      Real.enorm_eq_ofReal (by norm_num)]
  rw [e]
  exact h.tsum_ofReal_ne_top

theorem err_tendsto : Tendsto (fun u : ℝ => ∑' i : ModeIndex, err u i.1) atTop (𝓝 0) := by
  have e : ∀ u : ℝ, ∑' i : ModeIndex, err u i.1 = 2 * ∑' n : ℕ, err u n := fun u => by
    rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [tsum_bool, two_mul]
  have l1 : Tendsto (fun u : ℝ => u - 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have l2 : Tendsto (fun u : ℝ => ENNReal.ofReal (51 * Real.exp (-(u - 1)))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal ((Real.tendsto_exp_neg_atTop_nhds_zero.comp l1).const_mul 51)
    simpa using this
  have l3 : Tendsto (fun u : ℝ => ENNReal.ofReal (51 * Real.exp (-2 * (u - 1)))) atTop (𝓝 0) := by
    have l4 : Tendsto (fun u : ℝ => 2 * (u - 1)) atTop atTop := l1.const_mul_atTop two_pos
    have := ENNReal.tendsto_ofReal ((Real.tendsto_exp_neg_atTop_nhds_zero.comp l4).const_mul 51)
    simpa [neg_mul] using this
  have l5 : Tendsto (fun u : ℝ => 2 * (ENNReal.ofReal (51 * Real.exp (-2 * (u - 1))) +
      Sk06.coefSize (fun _ => 5) * ENNReal.ofReal (51 * Real.exp (-(u - 1))))) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul l2 (Or.inr coef_ne_top)
    have h2 := ENNReal.Tendsto.const_mul (a := 2) (l3.add h1) (Or.inr (by norm_num))
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l5
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with u hu
  rw [e]
  gcongr
  exact sum_err (fun _ => 5) (u := u - 1) (by linarith)

/-- **Gap6 of P605.** -/
theorem Gap6_of : CriticalFK.P605.Gap6 := by
  intro δ hδ
  have h := (ENNReal.tendsto_nhds_zero.1 err_tendsto) (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ)
  obtain ⟨u₁, hu₁⟩ := eventually_atTop.1 h
  refine ⟨max u₁ 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), fun u hu => ?_⟩
  have h2 := modes_close ((le_max_right _ _).trans hu)
  have h3 := hu₁ u ((le_max_left _ _).trans hu)
  exact fun F hF hF1 => (h2 F hF hF1).mono h3

end CriticalFK.P790
