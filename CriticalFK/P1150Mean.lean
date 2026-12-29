import CriticalFK.P1150Weight
import InteractingSLE.GFF.Markov

/-! From close conditional characters to a version of the mean which is
measurable for a smaller record. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1150

theorem norm_cis (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
theorem cis_add (s t : ℝ) : cis (s + t) = cis s * cis t := by
  simp only [cis, Complex.ofReal_add, add_mul, Complex.exp_add]
theorem continuous_cis' : Continuous cis := by unfold cis; fun_prop
theorem char_eq (m v : ℝ) : charGaussian m v = cis m * (Real.exp (-v / 2) : ℂ) := by
  rw [charGaussian, cis, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

variable {Ω : Type} {𝒢 𝒜 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- The two means `a` (small record) and `b` (large record). -/
theorem close_means (h𝒢 : 𝒢 ≤ mΩ) (h𝒜 : 𝒜 ≤ 𝒢) {G : Set Ω} (hG𝒜 : MeasurableSet[𝒜] G)
    {X a b : Ω → ℝ} (hX : Measurable X) (ha : Measurable[𝒜] a) (hb : Measurable[𝒢] b)
    {s s' : ℝ}
    (h1 : ∀ E, MeasurableSet[𝒜] E → E ⊆ G →
      ∫ ω in E, cis (X ω) ∂P = ∫ ω in E, charGaussian (a ω) s' ∂P)
    (h2 : ∀ E, MeasurableSet[𝒢] E → E ⊆ G →
      ∫ ω in E, cis (X ω) ∂P = ∫ ω in E, charGaussian (b ω) s ∂P) :
    ∫ ω in G, ‖cis (b ω) - cis (a ω)‖ ^ 2 ∂P = 2 * (1 - Real.exp (-(s' - s) / 2)) * P.real G := by
  have hc : ∀ {m : MeasurableSpace Ω} {f : Ω → ℝ}, Measurable[m] f →
      StronglyMeasurable[m] fun ω => cis (f ω) := fun hf =>
    (continuous_cis'.measurable.comp hf).stronglyMeasurable
  have hbd : ∀ {f : Ω → ℂ}, StronglyMeasurable f → (∀ ω, ‖f ω‖ ≤ 1) → Integrable f P :=
    fun hf h => Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ h)
  have hw : StronglyMeasurable[𝒜] fun ω => cis (-a ω) := hc ha.neg
  have hn : ∀ t, ‖cis t‖ ≤ 1 := fun t => (norm_cis t).le
  have hexp : ∀ {m : MeasurableSpace Ω} {f : Ω → ℝ} (v : ℝ), Measurable[m] f →
      StronglyMeasurable[m] fun ω => charGaussian (f ω) v := fun v hf => by
    simp only [char_eq]; exact (hc hf).mul stronglyMeasurable_const
  have hci : ∀ {f : Ω → ℝ} (v : ℝ), Measurable f → Integrable (fun ω => charGaussian (f ω) v) P :=
    fun v hf => by simp only [char_eq]; exact (hbd (hc hf) fun _ => hn _).mul_const _
  have e1 := weight (P := P) (h𝒜.trans h𝒢) hG𝒜 (hbd (hc hX) fun _ => hn _) (hexp s' ha)
    (hci s' (ha.mono (h𝒜.trans h𝒢) le_rfl)) hw (fun _ => hn _) h1
  have e2 := weight (P := P) h𝒢 (h𝒜 _ hG𝒜) (hbd (hc hX) fun _ => hn _) (hexp s hb)
    (hci s (hb.mono h𝒢 le_rfl)) (hw.mono h𝒜) (fun _ => hn _) h2
  have e3 := e1.symm.trans e2
  have l1 : ∀ ω, charGaussian (a ω) s' * cis (-a ω) = (Real.exp (-s' / 2) : ℂ) := fun ω => by
    rw [char_eq, mul_right_comm, ← cis_add, add_neg_cancel]
    simp [cis]
  have l2 : ∀ ω, charGaussian (b ω) s * cis (-a ω) = (Real.exp (-s / 2) : ℂ) * cis (b ω - a ω) :=
    fun ω => by rw [char_eq, mul_right_comm, ← cis_add, mul_comm, sub_eq_add_neg]
  simp only [l1, l2, integral_const_mul, setIntegral_const] at e3
  have hbm : Measurable b := hb.mono h𝒢 le_rfl
  have ham : Measurable a := ha.mono (h𝒜.trans h𝒢) le_rfl
  have hre := congrArg Complex.re e3
  have hI : Integrable (fun ω => cis (b ω - a ω)) (P.restrict G) :=
    (hbd (hc (hbm.sub ham)) fun _ => hn _).restrict
  rw [Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re, ← integral_re hI] at hre
  have hcos : ∀ ω, RCLike.re (cis (b ω - a ω)) = Real.cos (b ω - a ω) := fun ω =>
    Complex.exp_ofReal_mul_I_re _
  simp only [hcos] at hre
  have hsm : (RCLike.re (P.real G • (Real.exp (-s' / 2) : ℂ)) : ℝ) = P.real G * Real.exp (-s' / 2) := by
    rw [Complex.real_smul, ← Complex.ofReal_mul]; exact Complex.ofReal_re _
  have hsq : ∀ ω, ‖cis (b ω) - cis (a ω)‖ ^ 2 = 2 * (1 - Real.cos (b ω - a ω)) := fun ω => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [cis, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.cos_sub]
    nlinarith [Real.sin_sq_add_cos_sq (a ω), Real.sin_sq_add_cos_sq (b ω)]
  have hint : Integrable (fun ω => Real.cos (b ω - a ω)) (P.restrict G) :=
    Integrable.of_bound (Real.continuous_cos.measurable.comp (hbm.sub ham)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => Real.abs_cos_le_one _)
  simp only [hsq]
  rw [integral_const_mul, integral_sub (integrable_const _) hint]
  have hd : Real.exp (-(s' - s) / 2) = Real.exp (-s' / 2) / Real.exp (-s / 2) := by
    rw [← Real.exp_sub]; congr 1; ring
  have hq : ∫ ω in G, Real.cos (b ω - a ω) ∂P = P.real G * Real.exp (-(s' - s) / 2) := by
    rw [hsm] at hre
    rw [hd, mul_div_assoc', eq_div_iff (Real.exp_pos _).ne', mul_comm]
    exact hre.symm
  rw [hq]
  simp
  ring

/-- Harmonicity of the full mean is a Borel event for every window. -/
theorem measurableSet_harmonicMean (D : Window) : MeasurableSet {g : Fld D | P801.HarmonicMean D g} := by
  have he : {g : Fld D | P801.HarmonicMean D g} = ⋂ j : ℕ × ℕ, {g : Fld D |
      g (LQGMetric.MarkovHarm.cmTestOn (LQGMetric.MarkovAsm.toZs (LQGMetric.distGen D j))) = 0} := by
    ext g
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · rintro ⟨v, hv, hg⟩ j
      rw [hg]
      exact LQGMetric.HarmLoc.integral_mul_cmTest_of_harmonic D.isOpen hv _
        (LQGMetric.MarkovAsm.toZs (LQGMetric.distGen D j)).2.2.2
    · intro h
      exact InteractingSLE.GFF.exists_harmonic_of_distGen g h
  rw [he]
  exact MeasurableSet.iInter fun j =>
    measurableSet_eq_fun (LQGMetric.measurable_distOn_apply _) measurable_const

end CriticalFK.P1150
