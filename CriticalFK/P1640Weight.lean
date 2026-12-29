import CriticalFK.P1159Law
import CriticalFK.P539Weights
import CriticalFK.P1640Scale

/-! P1640: the density of the law of size P against the law of size n, and its convergence to one when P/n tends to one.
The quotient of the masses is an expectation, and Fatou's lemma in both directions gives its limit. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1640
open I01 P539

def mass (P : ℝ) : ℝ≥0∞ := ∫⁻ x, palmWeight P x ∂palmSource

theorem prob {P : ℝ} (hP : 0 < P) : IsProbabilityMeasure (pairLaw P) := P659.pairLaw_probability P660.ring_law hP

theorem mass_ne {P : ℝ} (hP : 0 < P) : mass P ≠ 0 ∧ mass P ≠ ⊤ := by
  have h := (prob hP).measure_univ
  unfold pairLaw S15.weightedPrototype at h
  rw [Measure.smul_apply, withDensity_apply _ .univ, Measure.restrict_univ, smul_eq_mul] at h
  constructor <;> intro h0 <;> unfold mass at h0 <;> rw [h0] at h <;> simp at h

/-- The factor between the weights of size P and of size n. -/
def factor (P n : ℝ) (z : PalmSample) : ℝ≥0∞ := ENNReal.ofReal (quot (n / P) ((palmBlue z : ℝ) / n))

theorem factor_measurable (P n : ℝ) : Measurable (factor P n) := by
  have h : Measurable fun z => (P539.read n z).2.2.2 := (read_measurable n).snd.snd.snd
  have e : (fun z => (P539.read n z).2.2.2) = fun z => (palmBlue z : ℝ) / n := by funext z; rfl
  rw [e] at h
  exact ENNReal.measurable_ofReal.comp ((quot_measurable _).comp h)

theorem weight_factor {P n : ℝ} (hP : 0 < P) (hn : 0 < n) (z : PalmSample) : palmWeight P z = palmWeight n z * factor P n z :=
  palmWeight_quot hn hP z

/-- The density of pairLaw P against pairLaw n. -/
def density (P n : ℝ) (z : PalmSample) : ℝ≥0∞ := (mass P)⁻¹ * mass n * factor P n z

theorem density_measurable (P n : ℝ) : Measurable (density P n) := (factor_measurable P n).const_mul _

theorem law_density {P n : ℝ} (hP : 0 < P) (hn : 0 < n) : pairLaw P = (pairLaw n).withDensity (density P n) := by
  obtain ⟨n0, n1⟩ := mass_ne hn
  have e : (pairLaw P : Measure PalmSample) = (mass P)⁻¹ • palmSource.withDensity (palmWeight P) := rfl
  have e' : (pairLaw n : Measure PalmSample) = (mass n)⁻¹ • palmSource.withDensity (palmWeight n) := rfl
  rw [e, e', withDensity_smul_measure, ← withDensity_mul _ (P659.palmWeight_measurable n) (density_measurable P n),
    ← withDensity_smul _ ((P659.palmWeight_measurable n).mul (density_measurable P n)),
    ← withDensity_smul _ (P659.palmWeight_measurable P)]
  congr 1
  funext z
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, density]
  rw [weight_factor hP hn]
  calc _ = (mass n)⁻¹ * mass n * ((mass P)⁻¹ * (palmWeight n z * factor P n z)) := by rw [ENNReal.inv_mul_cancel n0 n1, one_mul]
    _ = _ := by ring

theorem mean_factor {P n : ℝ} (hP : 0 < P) (hn : 0 < n) : ∫⁻ z, factor P n z ∂pairLaw n = mass P * (mass n)⁻¹ := by
  obtain ⟨n0, n1⟩ := mass_ne hn
  obtain ⟨p0, p1⟩ := mass_ne hP
  have h := (prob hP).measure_univ
  rw [law_density hP hn, withDensity_apply _ .univ, Measure.restrict_univ] at h
  unfold density at h
  rw [lintegral_const_mul _ (factor_measurable P n)] at h
  have h2 : mass P * (mass n)⁻¹ * ((mass P)⁻¹ * mass n) = 1 := by
    calc _ = (mass P * (mass P)⁻¹) * (mass n * (mass n)⁻¹) := by ring
      _ = 1 := by rw [ENNReal.mul_inv_cancel p0 p1, ENNReal.mul_inv_cancel n0 n1, one_mul]
  calc _ = mass P * (mass n)⁻¹ * ((mass P)⁻¹ * mass n) * ∫⁻ z, factor P n z ∂pairLaw n := by rw [h2, one_mul]
    _ = mass P * (mass n)⁻¹ * ((mass P)⁻¹ * mass n * ∫⁻ z, factor P n z ∂pairLaw n) := by ring
    _ = _ := by rw [h, mul_one]

/-- Samples of the sizes n j on one space, whose perimeters converge to a positive number. -/
def Settling {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (n : ℕ → ℝ) (x : ℕ → Y → PalmSample) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ j, Measurable (x j) ∧ μ.map (x j) = pairLaw (n j)) ∧
    ∀ᵐ y ∂μ, ∃ L : ℝ, 0 < L ∧ Tendsto (fun j => (palmBlue (x j y) : ℝ) / n j) atTop (𝓝 L)

theorem factor_limit {P n : ℕ → ℝ} (h : Ratio atTop P n) {z : ℕ → PalmSample} {L : ℝ} (hL : 0 < L)
    (hz : Tendsto (fun j => (palmBlue (z j) : ℝ) / n j) atTop (𝓝 L)) : Tendsto (fun j => factor (P j) (n j) (z j)) atTop (𝓝 1) := by
  have h1 := (ratio_symm h).prodMk_nhds hz
  have hc : ContinuousAt (fun q : ℝ × ℝ => quot q.1 q.2) (1, L) := by
    unfold quot
    have : (1:ℝ) * L ≠ 0 := by positivity
    have : L ≠ 0 := hL.ne'
    fun_prop (disch := assumption)
  have h2 := ENNReal.tendsto_ofReal (hc.tendsto.comp h1)
  have e : quot 1 L = 1 := by unfold quot; simp
  dsimp only at h2
  rw [e, ENNReal.ofReal_one] at h2
  exact h2

/-- **Fatou**: the quotient of the masses is at least one in the limit. -/
theorem mass_liminf {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {P n : ℕ → ℝ} {x : ℕ → Y → PalmSample} (hx : Settling μ n x)
    (hP : ∀ j, 0 < P j) (hn : ∀ j, 0 < n j) (h : Ratio atTop P n) : 1 ≤ liminf (fun j => mass (P j) * (mass (n j))⁻¹) atTop := by
  obtain ⟨h1, h2, h3⟩ := hx
  have e : ∀ j, mass (P j) * (mass (n j))⁻¹ = ∫⁻ y, factor (P j) (n j) (x j y) ∂μ := fun j => by
    rw [← mean_factor (hP j) (hn j), ← (h2 j).2, lintegral_map (factor_measurable _ _) (h2 j).1]
  simp only [e]
  refine le_trans ?_ (lintegral_liminf_le fun j => (factor_measurable _ _).comp (h2 j).1)
  calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂μ := by simp
    _ ≤ _ := lintegral_mono_ae (h3.mono fun y ⟨L, hL, hy⟩ => (factor_limit h hL hy).liminf_eq.ge)

/-- **The quotient of the masses tends to one.** -/
theorem mass_tendsto {Y Y' : Type} [MeasurableSpace Y] [MeasurableSpace Y'] {μ : Measure Y} {ν : Measure Y'} {P n : ℕ → ℝ}
    {x : ℕ → Y → PalmSample} {x' : ℕ → Y' → PalmSample} (hx : Settling μ n x) (hx' : Settling ν P x')
    (hP : ∀ j, 0 < P j) (hn : ∀ j, 0 < n j) (h : Ratio atTop P n) : Tendsto (fun j => (mass (P j))⁻¹ * mass (n j)) atTop (𝓝 1) := by
  have h1 := mass_liminf hx hP hn h
  have h2 := mass_liminf hx' hn hP (ratio_symm h)
  have e : (fun j => (mass (P j))⁻¹ * mass (n j)) = fun j => mass (n j) * (mass (P j))⁻¹ := funext fun j => mul_comm _ _
  refine tendsto_of_le_liminf_of_limsup_le (e ▸ h2) ?_
  have e2 : (fun j => (mass (P j))⁻¹ * mass (n j)) = fun j => (mass (P j) * (mass (n j))⁻¹)⁻¹ := funext fun j => by
    rw [ENNReal.mul_inv (.inl (mass_ne (hP j)).1) (.inl (mass_ne (hP j)).2), inv_inv]
  rw [e2, ← ENNReal.inv_liminf]
  exact ENNReal.inv_le_one.2 h1

/-- The probability that the sample of size n is kept for the size P. -/
def keep (P n : ℝ) : ℝ≥0∞ := ∫⁻ z, min 1 (density P n z) ∂pairLaw n

/-- **The sample is kept with probability close to one.** -/
theorem keep_tendsto {Y Y' : Type} [MeasurableSpace Y] [MeasurableSpace Y'] {μ : Measure Y} {ν : Measure Y'} {P n : ℕ → ℝ}
    {x : ℕ → Y → PalmSample} {x' : ℕ → Y' → PalmSample} (hx : Settling μ n x) (hx' : Settling ν P x')
    (hP : ∀ j, 0 < P j) (hn : ∀ j, 0 < n j) (h : Ratio atTop P n) : Tendsto (fun j => keep (P j) (n j)) atTop (𝓝 1) := by
  have hm := mass_tendsto hx hx' hP hn h
  obtain ⟨h1, h2, h3⟩ := hx
  have e : ∀ j, keep (P j) (n j) = ∫⁻ y, min 1 (density (P j) (n j) (x j y)) ∂μ := fun j => by
    rw [keep, ← (h2 j).2, lintegral_map (measurable_const.min (density_measurable _ _)) (h2 j).1]
  simp only [e]
  have h4 := tendsto_lintegral_of_dominated_convergence (μ := μ) (F := fun j y => min 1 (density (P j) (n j) (x j y))) (f := fun _ => 1)
    (fun _ => 1) (fun j => measurable_const.min ((density_measurable _ _).comp (h2 j).1)) (fun j => .of_forall fun y => min_le_left _ _)
    (by simp) (h3.mono fun y ⟨L, hL, hy⟩ => by
      have h5 := ENNReal.Tendsto.mul hm (.inl one_ne_zero) (factor_limit h hL hy) (.inl one_ne_zero)
      have h6 := (tendsto_const_nhds (x := (1:ℝ≥0∞))).min h5
      simpa [density] using h6)
  simpa using h4

end CriticalFK.P1640
