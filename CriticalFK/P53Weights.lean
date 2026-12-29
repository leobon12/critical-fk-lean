import CriticalFK.P53Selector
import MoT.S03A2M
import MoT.S03S2A

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P53
open S01 MoT.S03A2

theorem chaosSubsequence_strictMono : StrictMono chaosSubsequence := by
  unfold chaosSubsequence
  split_ifs with H
  · exact H.choose_spec.1
  · exact strictMono_id

theorem nearParameter_tendsto : Tendsto nearParameter atTop (𝓝 2) := by
  change Tendsto (fun n : ℕ => (2 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 2)
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num))
      tendsto_natCast_atTop_atTop
  have H : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  simpa only [sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub H

theorem criticalCharge_tendsto :
    Tendsto (fun n => nearParameter (chaosSubsequence n) *
      (MoT.Q (nearParameter (chaosSubsequence n)) - MoT.Q 2)) atTop (𝓝 0) := by
  have h := nearParameter_tendsto.comp chaosSubsequence_strictMono.tendsto_atTop
  have hQ : Tendsto (fun n => MoT.Q (nearParameter (chaosSubsequence n)))
      atTop (𝓝 (MoT.Q 2)) := by
    unfold MoT.Q QuantumZipper.Qc
    exact (tendsto_const_nhds.div h (by norm_num)).add (h.div_const 2)
  simpa using h.mul (hQ.sub (tendsto_const_nhds (x := MoT.Q 2)))

theorem aemeasurable_real_on_support {U : Window} {μ : Measure ℂ}
    (hμ : μ (points U)ᶜ = 0) {f : ℂ → ℝ} (hf : ContinuousOn f (points U)) :
    AEMeasurable f μ := by
  have he : μ.restrict (points U) = μ := Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]; exact hμ)
  rw [← he]
  exact hf.aemeasurable U.isOpen.measurableSet

theorem vague_weight_tendsto_zero {U : Window} {m : ℕ → Measure ℂ} {μ : Measure ℂ}
    (hm : ∀ n, LocalMeasure U (m n)) (H : Vg (points U) m μ)
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) {L : ℂ → ℝ}
    (hL : ContinuousOn L (points U)) :
    Vg (points U) (fun n => (m n).withDensity
      (fun z => ENNReal.ofReal (Real.exp (c n * L z)))) μ := by
  refine ⟨H.1, H.2.1, fun f hf hfc hfU => ?_⟩
  have hconv := QuantumZipper.GoodSample.tendsto_integral_exp_mul U.isOpen
    (Eventually.of_forall fun n => (hm n).2) H.2.2
    (v := fun n z => c n * L z) (v0 := fun _ => 0) continuousOn_const
    (Eventually.of_forall fun n => continuousOn_const.mul hL) ?_ hf hfc hfU
  · have he : ∀ n, (∫ z, f z ∂(m n).withDensity
          (fun z => ENNReal.ofReal (Real.exp (c n * L z)))) =
          ∫ z, Real.exp (c n * L z) * f z ∂m n := by
      intro n
      have hm' : AEMeasurable (fun z => ENNReal.ofReal (Real.exp (c n * L z))) (m n) :=
        (aemeasurable_real_on_support (hm n).1
          ((continuousOn_const (c := c n)).mul hL)).exp.ennreal_ofReal
      simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul] using
        integral_withDensity_eq_integral_toReal_smul₀ hm'
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f
    simpa only [he, Real.exp_zero, one_mul] using hconv
  · intro K hK hKU ε hε
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hL.mono hKU)
    have he : 0 < ε / (|M| + 1) := div_pos hε (by positivity)
    filter_upwards [(tendsto_order.1 hc.abs).2 _ (by simpa using he)] with n hn z hz
    have hzM : |L z| ≤ |M| + 1 := by
      have := hM z hz
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self M]
    simpa only [sub_zero, abs_mul] using
      (mul_le_mul_of_nonneg_left hzM (abs_nonneg (c n))).trans_lt
        ((lt_div_iff₀ (by positivity : 0 < |M| + 1)).1 hn)

theorem chg_charge_difference {U V : Window} {f : ℂ → ℂ}
    (hf : MoT.Conf f V U) (γ : ℝ) (h : Fld U) :
    MoT.chg γ V f h = MoT.chg 2 V f h +
      regular V (fun z => (MoT.Q γ - MoT.Q 2) * Real.log ‖deriv f z‖) := by
  have he : (fun z => MoT.corr 2 f z +
      ((MoT.Q γ - MoT.Q 2) * Real.log ‖deriv f z‖)) = MoT.corr γ f := by
    funext z
    simp only [MoT.corr]
    ring
  have hcont : ContinuousOn (fun z => (MoT.Q γ - MoT.Q 2) * Real.log ‖deriv f z‖)
      (points V) := by
    convert (hf.corr_cont γ).sub (hf.corr_cont 2) using 1
    funext z
    change (MoT.Q γ - MoT.Q 2) * Real.log ‖deriv f z‖ =
      MoT.Q γ * Real.log ‖deriv f z‖ - MoT.Q 2 * Real.log ‖deriv f z‖
    ring
  rw [MoT.S03S2.chg_eq γ hf, MoT.S03S2.chg_eq 2 hf, add_assoc,
    ← MoT.S03S2.reg_add (MoT.S03S2.loc_cont (hf.corr_cont 2))
      (MoT.S03S2.loc_cont hcont), he]

theorem normalizedChaos_charge_difference {U V : Window} {f : ℂ → ℂ}
    (hf : MoT.Conf f V U) {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (h : Fld U)
    (H : MoT.Sk03.AreaGood γ (MoT.chg 2 V f h)) :
    normalizedChaos γ (MoT.chg γ V f h) =
      (normalizedChaos γ (MoT.chg 2 V f h)).withDensity
        (fun z => ENNReal.ofReal (Real.exp
          ((γ * (MoT.Q γ - MoT.Q 2)) * Real.log ‖deriv f z‖))) := by
  have hcont : ContinuousOn (fun z => (MoT.Q γ - MoT.Q 2) * Real.log ‖deriv f z‖)
      (points V) := by
    convert (hf.corr_cont γ).sub (hf.corr_cont 2) using 1
    funext z
    change (MoT.Q γ - MoT.Q 2) * Real.log ‖deriv f z‖ =
      MoT.Q γ * Real.log ‖deriv f z‖ - MoT.Q 2 * Real.log ‖deriv f z‖
    ring
  rw [chg_charge_difference hf γ h]
  simp only [normalizedChaos, (MoT.S03A2M.area_add hγ H hcont).2,
    withDensity_smul_measure, mul_assoc]

end CriticalFK.P53
