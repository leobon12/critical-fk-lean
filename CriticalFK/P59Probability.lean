import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Elementary convergence-in-probability tools for the joint limit argument. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P59

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter ι}

lemma inMeasure_const (Y : Ω → ℝ) : TendstoInMeasure P (fun _ : ι => Y) l Y := by
  intro ε hε
  simpa [not_le.mpr hε] using
    (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ≥0∞)) l (𝓝 0))

lemma inMeasure_add {X Y : ι → Ω → ℝ} {A B : Ω → ℝ}
    (hX : TendstoInMeasure P X l A) (hY : TendstoInMeasure P Y l B) :
    TendstoInMeasure P (fun i ω => X i ω + Y i ω) l (fun ω => A ω + B ω) := by
  rw [tendstoInMeasure_iff_norm] at hX hY ⊢
  intro ε hε
  have hlim := (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε))
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) fun i => ?_
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  change ε ≤ ‖X i ω + Y i ω - (A ω + B ω)‖ at hω
  by_contra hn
  simp only [mem_union, mem_setOf_eq, not_or, not_le] at hn
  have he : X i ω + Y i ω - (A ω + B ω) = (X i ω - A ω) + (Y i ω - B ω) := by ring
  rw [he] at hω
  linarith [norm_add_le (X i ω - A ω) (Y i ω - B ω)]

lemma inMeasure_const_mul {X : ι → Ω → ℝ} {A : Ω → ℝ}
    (hX : TendstoInMeasure P X l A) (c : ℝ) :
    TendstoInMeasure P (fun i ω => c * X i ω) l (fun ω => c * A ω) := by
  rw [tendstoInMeasure_iff_norm] at hX ⊢
  intro ε hε
  have hd : 0 < ε / (|c| + 1) := div_pos hε (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hX _ hd) (fun _ => zero_le) fun i => measure_mono ?_
  intro ω hω
  by_contra hn
  have hn' : |X i ω - A ω| < ε / (|c| + 1) := lt_of_not_ge hn
  have hbound : |c| * |X i ω - A ω| < ε := by
    have hsmall := (mul_lt_mul_of_pos_right hn' (by positivity : 0 < |c| + 1))
    rw [div_mul_cancel₀ _ (by positivity)] at hsmall
    nlinarith [abs_nonneg (X i ω - A ω)]
  simp only [mem_setOf_eq, ← mul_sub, Real.norm_eq_abs, abs_mul] at hω
  exact (not_le_of_gt hbound) hω

lemma inMeasure_sub {X Y : ι → Ω → ℝ} {A B : Ω → ℝ}
    (hX : TendstoInMeasure P X l A) (hY : TendstoInMeasure P Y l B) :
    TendstoInMeasure P (fun i ω => X i ω - Y i ω) l (fun ω => A ω - B ω) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using inMeasure_add hX (inMeasure_const_mul hY (-1))

lemma inMeasure_of_l1_bound [IsFiniteMeasure P]
    {X : ι → Ω → ℝ} {Y : Ω → ℝ} {b : ι → ℝ}
    (hY : Integrable Y P)
    (hX : ∀ᶠ i in l, Integrable (X i) P ∧ ∫ ω, |X i ω - Y ω| ∂P ≤ b i)
    (hb : Tendsto b l (𝓝 0)) : TendstoInMeasure P X l Y := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (hX.mono fun i hi => ?_) (by simpa using hb.div_const ε)
  simp only [Real.dist_eq]
  apply (le_div_iff₀ hε).2
  rw [mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => abs_nonneg (X i ω - Y ω)) (hi.1.sub hY).abs ε).trans hi.2

lemma inMeasure_of_ae [IsFiniteMeasure P] [IsCountablyGenerated l]
    {X : ι → Ω → ℝ} {Y : Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P)
    (h : ∀ᵐ ω ∂P, Tendsto (fun i => X i ω) l (𝓝 (Y ω))) :
    TendstoInMeasure P X l Y := by
  intro ε hε
  refine tendsto_iff_seq_tendsto.2 fun u hu => ?_
  exact tendstoInMeasure_of_tendsto_ae (fun n => (hX (u n)).aestronglyMeasurable)
    (h.mono fun ω hω => hω.comp hu) ε hε

/-- A convergent random variable times a vanishing deterministic scale vanishes. -/
lemma inMeasure_mul_vanishing [IsFiniteMeasure P] [IsCountablyGenerated l]
    {X : ι → Ω → ℝ} {Y : Ω → ℝ} {c : ι → ℝ}
    (hX : ∀ i, AEMeasurable (X i) P) (h : TendstoInMeasure P X l Y)
    (hc : Tendsto c l (𝓝 0)) :
    TendstoInMeasure P (fun i ω => c i * X i ω) l (fun _ => 0) := by
  intro ε hε
  refine tendsto_iff_seq_tendsto.2 fun u hu => ?_
  have hseq : TendstoInMeasure P (fun n ω => c (u n) * X (u n) ω) atTop (fun _ => 0) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff
      (fun n => ((hX (u n)).const_mul _).aestronglyMeasurable)).2
    intro ns hns
    obtain ⟨ms, hms, hconv⟩ := (h.comp (hu.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
    refine ⟨ms, hms, ?_⟩
    filter_upwards [hconv] with ω hω
    simpa using (hc.comp (hu.comp (hns.tendsto_atTop.comp hms.tendsto_atTop))).mul hω
  exact hseq ε hε

/-- Localization with an arbitrarily small exceptional event, for any index filter. -/
lemma inMeasure_localize {X : ι → Ω → ℝ} {Y : Ω → ℝ}
    (h : ∀ η : ℝ≥0∞, 0 < η → ∃ (A : Set Ω) (Z : ι → Ω → ℝ),
      P Aᶜ ≤ η ∧ TendstoInMeasure P Z l Y ∧
      ∀ᶠ i in l, ∀ᵐ ω ∂P, ω ∈ A → X i ω = Z i ω) :
    TendstoInMeasure P X l Y := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨A, Z, hA, hZ, he⟩ := h (η / 2) (ENNReal.half_pos hη.ne')
  filter_upwards [he, (ENNReal.tendsto_nhds_zero.1 (hZ ε hε))
    (η / 2) (ENNReal.half_pos hη.ne')] with i hi hzi
  have hsub : {ω | ε ≤ edist (X i ω) (Y ω)} ≤ᵐ[P]
      Aᶜ ∪ {ω | ε ≤ edist (Z i ω) (Y ω)} := by
    filter_upwards [hi] with ω hω hbad
    by_cases ha : ω ∈ A
    · exact Or.inr (by change ε ≤ edist (Z i ω) (Y ω); rwa [← hω ha])
    · exact Or.inl ha
  exact (measure_mono_ae hsub).trans ((measure_union_le _ _).trans
    ((add_le_add hA hzi).trans_eq (ENNReal.add_halves η)))

lemma inMeasure_of_abs_le {X Z : ι → Ω → ℝ}
    (hZ : TendstoInMeasure P Z l (fun _ => 0))
    (hXZ : ∀ᶠ i in l, ∀ᵐ ω ∂P, |X i ω| ≤ |Z i ω|) :
    TendstoInMeasure P X l (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm] at hZ ⊢
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hZ ε hε)
    (Eventually.of_forall fun _ => zero_le) (hXZ.mono fun i hi => ?_)
  apply measure_mono_ae
  filter_upwards [hi] with ω hω hεω
  simpa only [mem_setOf_eq, sub_zero, Real.norm_eq_abs] using
    (show ε ≤ |X i ω| by simpa only [sub_zero, Real.norm_eq_abs] using hεω).trans hω

lemma indicator_add_compl_apply (A : Set Ω) (f : Ω → ℝ) (ω : Ω) :
    A.indicator f ω + Aᶜ.indicator f ω = f ω := by
  by_cases h : ω ∈ A <;> simp [h]

end CriticalFK.P59
