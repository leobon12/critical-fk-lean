import CriticalFK.P162PathTransfer

/-! Quantitative one-step coupling implies the functional Cauchy limit. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162
open S08

/-- The bounded residual can depend on the accuracy and on the row of the array. -/
def StepApproximation (μ ν : Measure (ℝ × ℝ)) (d : ℝ) : Prop :=
  ∃ γ : Measure ((ℝ × ℝ) × (ℝ × ℝ)), IsProbabilityMeasure γ ∧
    γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
    ∃ r : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ, Measurable r ∧
      (∃ C : ℝ, ∀ p, |(r p).1| ≤ C ∧ |(r p).2| ≤ C) ∧
      γ.real {p | p.1 - p.2 ≠ r p} ≤ d ∧
      |∫ p, (r p).1 ∂γ| ≤ d ∧ |∫ p, (r p).2 ∂γ| ≤ d ∧
      (∫ p, (r p).1 ^ 2 ∂γ) ≤ d ∧ (∫ p, (r p).2 ^ 2 ∂γ) ≤ d

theorem cauchy_invariance_of_stepApproximation
    {μ : ℕ → Measure (ℝ × ℝ)} (hμ : ∀ n, IsProbabilityMeasure (μ n))
    {h : ℕ → ℝ≥0} (hp : ∀ n, 0 < h n)
    (hh : Tendsto (fun n => (h n : ℝ)) atTop (𝓝 0))
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      StepApproximation (μ n) (cauchyStepLaw (h n)) (h n * ε))
    {z : ℕ → ℝ × ℝ} {z₀ : ℝ × ℝ} (hz : Tendsto z atTop (𝓝 z₀)) :
    S03.WeakLimit (fun n => (Measure.infinitePi (fun _ : ℕ => μ n)).map (sumPath (h n) (z n)))
      (rawLimitLaw z₀) := by
  letI : PseudoMetricSpace VectorPath := PseudoEMetricSpace.toPseudoMetricSpace
    (fun x y => ne_top_of_le_ne_top ENNReal.one_ne_top (GMCTilings.CadlagPath.edist_le_one x y))
  let _ (n) := hμ n
  let _ := rawLimit_probability z₀
  apply weakLimit_of_couplings (fun n => by infer_instance) ?_
    (sampled_cauchy_weakLimit hp hh hz)
  intro ρ hρ η hη
  obtain ⟨T, hT⟩ := ENNReal.exists_inv_two_pow_lt (show ENNReal.ofReal (ρ / 2) ≠ 0 by positivity)
  let a := ρ / 16
  let ε := min (a / ((T : ℝ) + 1)) (η / (2 * ((T : ℝ) + 1) * (1 + 2 / a ^ 2)))
  have ha : 0 < a := by dsimp [a]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have he1 : T * ε ≤ a := by
    have H := min_le_left (a / ((T : ℝ) + 1)) (η / (2 * ((T : ℝ) + 1) * (1 + 2 / a ^ 2)))
    have H' : ((T : ℝ) + 1) * ε ≤ a := by
      have H0 : ε * ((T : ℝ) + 1) ≤ a := (le_div_iff₀ (by positivity)).mp H
      nlinarith
    nlinarith
  have he2 : T * ε + 2 * T * ε / a ^ 2 ≤ η := by
    have H : ε ≤ η / (2 * ((T : ℝ) + 1) * (1 + 2 / a ^ 2)) := min_le_right _ _
    have H' := (le_div_iff₀ (by positivity)).mp H
    have he0 : 0 ≤ ε := hε.le
    have hq : 0 ≤ 2 / a ^ 2 := by positivity
    have ht0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    have H'' : T * ε * (1 + 2 / a ^ 2) ≤ η / 2 := by nlinarith
    calc
      _ = T * ε * (1 + 2 / a ^ 2) := by ring
      _ ≤ η / 2 := H''
      _ ≤ η := by linarith
  filter_upwards [hc ε hε] with n ⟨γ, hγ, h1, h2, r, hr, ⟨C, hb⟩, hbad, hd1, hd2, hv1, hv2⟩
  let _ := hγ
  have hn : (⌊(T : ℝ≥0) / h n⌋₊ : ℝ) * h n ≤ T := by
    have H := Nat.floor_le (show (0 : ℝ≥0) ≤ (T : ℝ≥0) / h n from zero_le)
    have H' := (le_div_iff₀ (hp n)).mp H
    exact_mod_cast H'
  have hnε : (⌊(T : ℝ≥0) / h n⌋₊ : ℝ) * (h n * ε) ≤ T * ε := by
    nlinarith [mul_le_mul_of_nonneg_right hn hε.le]
  obtain ⟨Γ, hΓ, H1, H2, H⟩ := sumPath_coupling_bound γ h1 h2 (hp n) (z n) T r hr hb ha
    (by positivity) (by positivity) hbad hv1 hv2
    ((mul_le_mul_of_nonneg_left hd1 (Nat.cast_nonneg _)).trans (hnε.trans he1))
    ((mul_le_mul_of_nonneg_left hd2 (Nat.cast_nonneg _)).trans (hnε.trans he1))
  let _ := hΓ
  refine ⟨Γ, hΓ, H1, H2.trans (cauchy_sumPath_law (hp n) (z n)), ?_⟩
  have he : ENNReal.ofReal (4 * a) + (2 : ℝ≥0∞)⁻¹ ^ T < ENNReal.ofReal ρ := by
    calc
      _ < ENNReal.ofReal (4 * a) + ENNReal.ofReal (ρ / 2) :=
        ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hT
      _ = ENNReal.ofReal (4 * a + ρ / 2) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ < ENNReal.ofReal ρ := (ENNReal.ofReal_lt_ofReal_iff hρ).mpr (by dsimp [a]; linarith)
  have HB : Γ.real {p | ρ ≤ dist p.1 p.2} ≤
      Γ.real {p | ENNReal.ofReal (4 * a) + (2 : ℝ≥0∞)⁻¹ ^ T < edist p.1 p.2} := by
    apply measureReal_mono (h₂ := measure_ne_top _ _)
    intro p hp'
    exact he.trans_le (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hp')
  refine HB.trans (H.trans ?_)
  calc
    _ = (⌊(T : ℝ≥0) / h n⌋₊ : ℝ) * (h n * ε) +
        2 * ((⌊(T : ℝ≥0) / h n⌋₊ : ℝ) * (h n * ε)) / a ^ 2 := by ring
    _ ≤ T * ε + 2 * (T * ε) / a ^ 2 := by gcongr
    _ ≤ η := by simpa only [mul_assoc] using he2

end CriticalFK.P162
