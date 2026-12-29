import CriticalFK.P47Weights
import MoT.S03A9AD

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P47
open S01 MoT.S03A2

theorem chaosSubsequence_strictMono : StrictMono chaosSubsequence := by
  unfold chaosSubsequence
  split_ifs with H
  · exact H.choose_spec.1
  · exact strictMono_id

theorem nearParameter_tendsto : Tendsto nearParameter atTop (𝓝 2) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num))
      tendsto_natCast_atTop_atTop
  have H : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  change Tendsto (fun n : ℕ => 2 - 1 / ((n : ℝ) + 2)) atTop (𝓝 2)
  simpa only [sub_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).sub H

theorem aemeasurable_on_support {U : Window} {μ : Measure ℂ}
    (hμ : μ (points U)ᶜ = 0) {f : ℂ → ℝ} (hf : ContinuousOn f (points U)) :
    AEMeasurable f μ := by
  have he : μ.restrict (points U) = μ :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hμ)
  rw [← he]
  exact hf.aemeasurable U.isOpen.measurableSet

theorem vague_exp_mul {U : Window} {m : ℕ → Measure ℂ} {μ : Measure ℂ}
    (hm : ∀ n, LocalMeasure U (m n)) (H : Vg (points U) m μ)
    {c : ℕ → ℝ} {d : ℝ} (hc : Tendsto c atTop (𝓝 d))
    {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) :
    Vg (points U) (fun n => (m n).withDensity
      (fun z => ENNReal.ofReal (Real.exp (c n * u z))))
      (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (d * u z)))) := by
  have hl := localMeasure_withDensity (U := U) ⟨H.1, H.2.1⟩
    ((continuousOn_const (c := d)).mul hu).rexp
  refine ⟨hl.1, hl.2, fun f hf hfc hfU => ?_⟩
  have hconv := QuantumZipper.GoodSample.tendsto_integral_exp_mul U.isOpen
    (Eventually.of_forall fun n => (hm n).2) H.2.2
    (v := fun n z => c n * u z) (v0 := fun z => d * u z)
    (continuousOn_const.mul hu)
    (Eventually.of_forall fun n => continuousOn_const.mul hu) ?_ hf hfc hfU
  · have hi (ν : Measure ℂ) (hν : ν (points U)ᶜ = 0) (a : ℝ) :
        (∫ z, f z ∂ν.withDensity (fun z => ENNReal.ofReal (Real.exp (a * u z)))) =
          ∫ z, Real.exp (a * u z) * f z ∂ν := by
      have ha : AEMeasurable (fun z => ENNReal.ofReal (Real.exp (a * u z))) ν :=
        ((aemeasurable_on_support hν ((continuousOn_const (c := a)).mul hu)).exp.ennreal_ofReal)
      have he := integral_withDensity_eq_integral_toReal_smul₀ ha
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (g := f)
      simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul] at he
      exact he
    simpa only [hi μ H.1 d, hi (m _) (hm _).1 _] using hconv
  · intro K hK hKU ε hε
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hu.mono hKU)
    have he : 0 < ε / (|M| + 1) := div_pos hε (by positivity)
    have ht : Tendsto (fun n => |c n - d|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using (hc.sub (tendsto_const_nhds (x := d))).abs
    filter_upwards [(tendsto_order.1 ht).2 _ he] with n hn z hz
    have hzM : |u z| ≤ |M| + 1 := by
      have := hM z hz
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self M]
    rw [← sub_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left hzM (abs_nonneg _)).trans_lt
      ((lt_div_iff₀ (by positivity : 0 < |M| + 1)).1 hn)

theorem normalizedChaos_add {U : Window} {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2)
    {h : Fld U} (H : MoT.Sk03.AreaGood γ h)
    {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) :
    normalizedChaos γ (h + regular U u) =
      (normalizedChaos γ h).withDensity (fun z => ENNReal.ofReal (Real.exp (γ * u z))) := by
  simp only [normalizedChaos, (MoT.S03A2M.area_add hγ H hu).2, withDensity_smul_measure]

theorem sequenceLimit_add {U : Window} {h : Fld U} {μ : Measure ℂ}
    (H : ChaosSequenceLimit chaosSubsequence h μ)
    (ha : ∀ n, MoT.Sk03.AreaGood (nearParameter (chaosSubsequence n)) h)
    {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) :
    ChaosSequenceLimit chaosSubsequence (h + regular U u)
      (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (2 * u z)))) := by
  apply (chaosSequenceLimit_iff_vague _ _ _).2
  simp only [normalizedChaos_add (nearParameter_mem _) (ha _) hu]
  exact vague_exp_mul (fun n => normalizedChaos_local (nearParameter_mem _).2 h)
      ((chaosSequenceLimit_iff_vague _ _ _).1 H)
      (nearParameter_tendsto.comp chaosSubsequence_strictMono.tendsto_atTop) hu

def CriticalGood {U : Window} (h : Fld U) : Prop :=
  ChaosSequenceLimit chaosSubsequence h (criticalChaos h) ∧
    GoodChaos U (criticalChaos h) ∧
    ∀ n, MoT.Sk03.AreaGood (nearParameter (chaosSubsequence n)) h

theorem criticalGood_add {U : Window} {h : Fld U} (H : CriticalGood h)
    {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) : CriticalGood (h + regular U u) := by
  have hs := sequenceLimit_add H.1 H.2.2 hu
  have he := criticalChaos_eq hs
  refine ⟨by rwa [he], ?_, fun n =>
    (MoT.S03A2M.area_add (nearParameter_mem _) (H.2.2 n) hu).1⟩
  rw [he]
  exact goodChaos_withDensity H.2.1 (continuousOn_const.mul hu).rexp
    (fun _ _ => Real.exp_pos _)

theorem limit_of_goodChaos {U : Window} {h : Fld U}
    (hU : (points U).Nonempty) (H : GoodChaos U (criticalChaos h)) :
    ChaosSequenceLimit chaosSubsequence h (criticalChaos h) := by
  have hn : criticalChaos h ≠ 0 := by
    intro he
    have hp := H.2.2 (points U) U.isOpen subset_rfl hU
    simpa [he] using hp
  unfold criticalChaos at *
  split_ifs at * with he
  · exact he.choose_spec
  · exact False.elim (hn rfl)

end CriticalFK.P47
