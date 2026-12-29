import CriticalFK.P83Series
import CriticalFK.S03StatementsVolume
import CriticalFK.S03Witnesses
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.Real.Pi.Bounds

/-! Characteristic functions of the critical disk volume: the series form, and strict
contraction from two separated sets of positive mass. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace CriticalFK.P83
open CriticalFK.S03

section general
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

lemma normSq_char (Y : Ω → ℝ) (hY : Measurable Y) :
    ‖∫ ω, Complex.exp (Complex.I * (Y ω : ℝ)) ∂μ‖^2 =
      ∫ z : Ω × Ω, Real.cos (Y z.1 - Y z.2) ∂(μ.prod μ) := by
  have hc : Integrable (fun ω => Real.cos (Y ω)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω => by simpa using Real.abs_cos_le_one _)
  have hs : Integrable (fun ω => Real.sin (Y ω)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω => by simpa using Real.abs_sin_le_one _)
  have e : ∫ ω, Complex.exp (Complex.I * (Y ω : ℝ)) ∂μ =
      ((∫ ω, Real.cos (Y ω) ∂μ : ℝ) : ℂ) + ((∫ ω, Real.sin (Y ω) ∂μ : ℝ) : ℂ) * Complex.I := by
    rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
      ← integral_add hc.ofReal (hs.ofReal.mul_const _)]
    congr 1; ext ω
    rw [mul_comm, Complex.exp_mul_I]; push_cast; rfl
  rw [e, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  simp only [Real.cos_sub]
  rw [integral_add (hc.mul_prod hc) (hs.mul_prod hs),
    integral_prod_mul (fun ω => Real.cos (Y ω)) (fun ω => Real.cos (Y ω)),
    integral_prod_mul (fun ω => Real.sin (Y ω)) (fun ω => Real.sin (Y ω))]
  ring

/-- Two sets of mass at least `c` whose phases are apart contract the characteristic function. -/
lemma two_mass (Y : Ω → ℝ) (hY : Measurable Y) {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) {c η : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η) (hcA : c ≤ μ.real A)
    (hcB : c ≤ μ.real B) (h : ∀ a ∈ A, ∀ b ∈ B, Real.cos (Y a - Y b) ≤ 1 - η) :
    ‖∫ ω, Complex.exp (Complex.I * (Y ω : ℝ)) ∂μ‖ ≤ 1 - η*c^2/2 := by
  have h1 : ‖∫ ω, Complex.exp (Complex.I * (Y ω : ℝ)) ∂μ‖^2 ≤ 1 - η*c^2 := by
    rw [normSq_char μ Y hY]
    have hAB := hA.prod hB
    have hi : Integrable ((A ×ˢ B).indicator (fun _ : Ω × Ω => η)) (μ.prod μ) :=
      (integrable_const η).indicator hAB
    calc ∫ z : Ω × Ω, Real.cos (Y z.1 - Y z.2) ∂(μ.prod μ)
        ≤ ∫ z, (1 - (A ×ˢ B).indicator (fun _ : Ω × Ω => η) z) ∂(μ.prod μ) := by
          apply integral_mono
          · exact Integrable.of_bound (by fun_prop) 1
              (ae_of_all _ fun ω => by simpa using Real.abs_cos_le_one _)
          · exact (integrable_const _).sub hi
          · intro z
            by_cases hz : z ∈ A ×ˢ B
            · simpa [indicator_of_mem hz] using h z.1 hz.1 z.2 hz.2
            · simpa [indicator_of_notMem hz] using Real.cos_le_one _
      _ = 1 - μ.real A * μ.real B * η := by
          rw [integral_sub (integrable_const _) hi, integral_indicator_const _ hAB,
            measureReal_prod_prod]
          simp
      _ ≤ 1 - η*c^2 := by nlinarith [mul_le_mul hcA hcB hc (hc.trans hcA)]
  have h2 := norm_nonneg (∫ ω, Complex.exp (Complex.I * (Y ω : ℝ)) ∂μ)
  nlinarith [mul_nonneg hη (sq_nonneg c)]
end general

section disk
variable (hfin : ∀ p : ℕ, 0 < diskPartition p X ∧ diskPartition p X ≠ ⊤)
include hfin

lemma prob_critical (p : ℕ) : IsProbabilityMeasure (criticalDisk p) := by
  constructor
  unfold criticalDisk boltzmannDisk
  rw [Measure.smul_apply, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (hfin p).1.ne' (hfin p).2

omit hfin in
lemma critical_atom (p : ℕ) (D : Disk p) :
    criticalDisk p {D} = (diskPartition p X)⁻¹ * diskWeight X D := by
  unfold criticalDisk boltzmannDisk
  rw [Measure.smul_apply, Measure.sum_apply _ (MeasurableSet.singleton D), smul_eq_mul]
  congr 1
  rw [tsum_eq_single D]
  · simp
  · intro E hE; simp [hE]

lemma diskChar_eq (p : ℕ) (θ : ℝ) :
    diskChar p θ = cdisk p (X * Complex.exp (Complex.I * θ)) / F p X := by
  have := prob_critical hfin p
  unfold diskChar
  rw [integral_countable]
  · unfold cdisk
    rw [← tsum_div_const]
    refine tsum_congr fun D => ?_
    have hw : (criticalDisk p).real {D} = 2^diskLoops D * X^diskVolume D / F p X := by
      rw [Measure.real, critical_atom, ENNReal.toReal_mul, ENNReal.toReal_inv,
        weight_toReal X X_pos.le D]
      unfold F; ring
    rw [hw, Complex.real_smul, mul_pow, ← Complex.exp_nat_mul]
    push_cast
    have : Complex.I * (θ * (diskVolume D : ℂ)) = (diskVolume D : ℂ) * (Complex.I * θ) := by ring
    rw [this]; ring
  · refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun D => ?_)
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma norm_diskChar_eq (p : ℕ) (θ : ℝ) :
    ‖diskChar p θ‖ = ‖cdisk p (X * Complex.exp (Complex.I * θ))‖ / F p X := by
  rw [diskChar_eq hfin, norm_div, Complex.norm_real, Real.norm_of_nonneg (F_pos hfin p).le]

omit hfin in
lemma norm_point (θ : ℝ) : ‖(X * Complex.exp (Complex.I * θ) : ℂ)‖ = X := by
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg X_pos.le, mul_one]

lemma norm_diskChar_le_one (p : ℕ) (θ : ℝ) : ‖diskChar p θ‖ ≤ 1 := by
  rw [norm_diskChar_eq hfin]
  exact div_le_one_of_le₀ ((good_cdisk hfin p).bound _ (by simpa using (norm_point θ).le))
    ENNReal.toReal_nonneg

omit hfin in
lemma norm_diskChar_neg (p : ℕ) (θ : ℝ) : ‖diskChar p (-θ)‖ = ‖diskChar p θ‖ := by
  have : diskChar p (-θ) = (starRingEnd ℂ) (diskChar p θ) := by
    unfold diskChar
    rw [← integral_conj]
    congr 1; ext D
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1; push_cast; ring
  rw [this, Complex.norm_conj]

omit hfin in
lemma norm_diskChar_abs (p : ℕ) (θ : ℝ) : ‖diskChar p |θ|‖ = ‖diskChar p θ‖ := by
  rcases abs_choice θ with h | h <;> rw [h]
  exact norm_diskChar_neg p θ

lemma volume_mass_pos {p N : ℕ} (h : diskCoefficient p N ≠ 0) :
    0 < criticalDisk p {D | diskVolume D = N} := by
  obtain ⟨D, hD⟩ : ∃ D : Disk p, diskVolume D = N := by
    by_contra hn
    push Not at hn
    exact h (by simp [diskCoefficient, hn])
  refine lt_of_lt_of_le ?_ (measure_mono (singleton_subset_iff.mpr hD))
  rw [critical_atom]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (hfin p).2) ?_
  unfold diskWeight
  have := X_pos
  have h1 : ENNReal.ofReal X ≠ 0 := by simpa using this
  exact mul_ne_zero (by simp) (pow_ne_zero _ h1)

/-- Perimeter two at frequencies away from zero: volumes 0 and 2 have positive mass. -/
lemma char_two (h32 : E3_2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ θ : ℝ, δ ≤ θ → θ ≤ Real.pi/2 → ‖diskChar 2 θ‖ ≤ 1 - b := by
  have := prob_critical hfin 2
  by_cases hδ' : δ ≤ Real.pi/2
  swap
  · exact ⟨1/2, by norm_num, by norm_num, fun θ h1 h2 => absurd (h1.trans h2) hδ'⟩
  have m0 := volume_mass_pos hfin (p := 2) (N := 0) (by rw [h32.2.1]; simp)
  have hz : Z 1 = 12 := by simp [Z, ST1.partitionFunction_one]
  have m2 := volume_mass_pos hfin (p := 2) (N := 2) (by
    have := h32.2.2.1 1 one_pos
    norm_num at this
    rw [this, hz]; simp)
  set A : Set (Disk 2) := {D | diskVolume D = 0}
  set B : Set (Disk 2) := {D | diskVolume D = 2}
  have r0 : 0 < (criticalDisk 2).real A := ENNReal.toReal_pos m0.ne' (measure_ne_top _ _)
  have r2 : 0 < (criticalDisk 2).real B := ENNReal.toReal_pos m2.ne' (measure_ne_top _ _)
  set c := min ((criticalDisk 2).real A) ((criticalDisk 2).real B)
  have hc : 0 < c := lt_min r0 r2
  have hc1 : c ≤ 1 := (min_le_left _ _).trans measureReal_le_one
  have hη : 0 < 1 - Real.cos (2*δ) := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith : 2*δ ≤ Real.pi)
      (by linarith : 0 < 2*δ)
    rw [Real.cos_zero] at this; linarith
  refine ⟨min ((1 - Real.cos (2*δ))*c^2/2) (1/2), lt_min (by positivity) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), fun θ h1 h2 => ?_⟩
  refine (two_mass (criticalDisk 2) (fun D => θ * diskVolume D) (measurable_of_countable _)
    (A := A) (B := B) (.of_discrete) (.of_discrete) hc.le hη.le (min_le_left _ _)
    (min_le_right _ _) fun a ha b hb => ?_).trans
    (by linarith [min_le_left ((1 - Real.cos (2*δ))*c^2/2) (1/2)])
  have ha : diskVolume a = 0 := ha
  have hb : diskVolume b = 2 := hb
  rw [ha, hb]
  have : θ * (0:ℕ) - θ * (2:ℕ) = -(2*θ) := by push_cast; ring
  rw [this, Real.cos_neg]
  have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ 2*δ) (by linarith : 2*θ ≤ Real.pi)
    (by linarith)
  linarith
end disk

lemma limit_mass_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < inverseExponentialLaw (Real.pi / Real.sqrt 8) (Ioo a b) := by
  unfold inverseExponentialLaw
  rw [withDensity_apply _ measurableSet_Ioo]
  have hm : Measurable (fun y => ENNReal.ofReal (d (Real.pi / Real.sqrt 8) y)) := by
    unfold d
    refine ENNReal.measurable_ofReal.comp (Measurable.ite measurableSet_Ioi ?_ measurable_const)
    fun_prop
  rw [setLIntegral_pos_iff hm]
  refine lt_of_lt_of_le (by simpa using hab : 0 < volume (Ioo a b)) (measure_mono fun y hy => ⟨?_, hy⟩)
  have hy0 : 0 < y := ha.trans hy.1
  have : 0 < d (Real.pi / Real.sqrt 8) y := by simp only [d, ite_eq_left hy0]; positivity
  simpa using this

/-- Uniform contraction at large perimeters on the critical frequency window. -/
lemma char_large (h37 : E3_7) : ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∃ I : ℕ, 2 ≤ I ∧ ∀ i : ℕ, I ≤ i →
    ∀ θ : ℝ, v i/4 ≤ θ → θ ≤ 4*v i → ‖diskChar i θ‖ ≤ 1 - b := by
  obtain ⟨hp, hν, -, hw⟩ := h37
  have hmeas : ∀ i : ℕ, Measurable (fun D : Disk i => v i * (diskVolume D : ℝ)) :=
    fun i => measurable_of_countable _
  have hpr : ∀ i, IsProbabilityMeasure (scaledVolumeLaw i (v i)) := fun i =>
    by
    have := hp i; unfold scaledVolumeLaw; infer_instance
  let M : ℕ → ProbabilityMeasure ℝ := fun i => ⟨scaledVolumeLaw i (v i), hpr i⟩
  let N : ProbabilityMeasure ℝ := ⟨inverseExponentialLaw (Real.pi / Real.sqrt 8), hν⟩
  have hT : Tendsto M atTop (𝓝 N) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hw.2.2
  have key : ∀ a b : ℝ, 0 < a → a < b → ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : ℕ in atTop,
      c ≤ (criticalDisk i).real {D | v i * (diskVolume D : ℝ) ∈ Ioo a b} := by
    intro a b ha hab
    have h1 := limit_mass_pos ha hab
    have h2 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hT (isOpen_Ioo (a := a) (b := b))
    obtain ⟨c, hc0, hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h1
    refine ⟨c, by exact_mod_cast hc0, ?_⟩
    filter_upwards [eventually_lt_of_lt_liminf (hc.trans_le h2)] with i hi
    have hi : (c : ℝ≥0∞) < scaledVolumeLaw i (v i) (Ioo a b) := hi
    rw [scaledVolumeLaw, Measure.map_apply (hmeas i) measurableSet_Ioo] at hi
    have := hp i
    have := (ENNReal.toReal_lt_toReal (by simp) (measure_ne_top _ _)).mpr hi
    exact this.le
  obtain ⟨c, hc, hA⟩ := key 1 (11/10) (by norm_num) (by norm_num)
  obtain ⟨c', hc', hB⟩ := key (12/10) (13/10) (by norm_num) (by norm_num)
  have hη : 0 < 1 - Real.cos (1/40) := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (by linarith [Real.pi_gt_three] : (1/40:ℝ) ≤ Real.pi) (by norm_num)
    rw [Real.cos_zero] at this; linarith
  set c₀ := min c c'
  have hc0 : 0 < c₀ := lt_min hc hc'
  obtain ⟨I, hI⟩ := eventually_atTop.mp (hA.and hB)
  refine ⟨min ((1 - Real.cos (1/40))*c₀^2/2) (1/2), lt_min (by positivity) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), max I 2, le_max_right _ _, fun i hi θ h1 h2 => ?_⟩
  obtain ⟨hAi, hBi⟩ := hI i ((le_max_left _ _).trans hi)
  have := hp i
  have hi2 : 2 ≤ i := (le_max_right _ _).trans hi
  have hv : 0 < v i := by
    have : (1:ℝ) < i := by exact_mod_cast hi2
    have := Real.log_pos this
    unfold v; positivity
  refine (two_mass (criticalDisk i) (fun D => θ * diskVolume D) (measurable_of_countable _)
    (.of_discrete) (.of_discrete) hc0.le hη.le ((min_le_left _ _).trans hAi)
    ((min_le_right _ _).trans hBi) fun a ha b hb => ?_).trans
    (by linarith [min_le_left ((1 - Real.cos (1/40))*c₀^2/2) (1/2)])
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  rw [← Real.cos_neg]
  set x := (diskVolume a : ℝ)
  set y := (diskVolume b : ℝ)
  have e : -(θ*x - θ*y) = θ/v i * (v i*y - v i*x) := by field_simp; ring
  rw [e]
  have t1 : 1/4 ≤ θ/v i := by rw [le_div_iff₀ hv]; linarith
  have t2 : θ/v i ≤ 4 := by rw [div_le_iff₀ hv]; linarith
  have := Real.cos_le_cos_of_nonneg_of_le_pi (x := 1/40) (y := θ/v i * (v i*y - v i*x))
    (by norm_num) (by nlinarith [Real.pi_gt_three]) (by nlinarith)
  linarith

end CriticalFK.P83
