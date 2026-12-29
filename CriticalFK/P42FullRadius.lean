import CriticalFK.S01StatementsLocal
import MoT.S03A1BZC
import MoT.S03A2M

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P42
open CriticalFK.S01 MoT MoT.Anc MoT.S03F1 MoT.S03A1B

theorem measurable_localArea_integral {Ω : Type} [MeasurableSpace Ω]
    {U : Window} {h : Ω → Fld U} (hm : Measurable h)
    (γ ε : ℝ) (f : ℂ → ℝ) (hf : Continuous f) :
    Measurable (fun ω => ∫ z, f z ∂localArea γ (h ω) ε) := by
  have hc : Measurable (fun p : Ω × ℂ => quantumCircle (h p.1) p.2 ε) :=
    (Lib.N76_1Readings.measurable_quantumCircle U).comp
      ((hm.comp measurable_fst).prodMk (measurable_snd.prodMk measurable_const))
  have hd : Measurable (fun p : Ω × ℂ => ε ^ (γ ^ 2 / 2) *
      Real.exp (γ * quantumCircle (h p.1) p.2 ε)) :=
    (hc.const_mul γ).exp.const_mul _
  exact MoT.S03A2M.meas_wd_int
    (volume.restrict {z | Metric.closedBall z ε ⊆ points U}) hd hf

theorem circle_integral_cd {U : Window} (γ : ℝ) (h : Fld U) {s : ℝ}
    {f : ℂ → ℝ} (hc : HasCompactSupport f)
    (hb : ∀ z ∈ tsupport f, Metric.closedBall z (Real.exp (-s)) ⊆ points U) :
    (∫ z, f z ∂localArea γ h (Real.exp (-s))) = ∫ z, f z * cd γ 0 id h s z := by
  have hm : Measurable (cd γ 0 id h s) := by
    have hh := cd_meas (h := fun _ : Unit => h) (lam := γ) (σ := 0)
      (ι := id) continuous_id measurable_const s
    exact hh.comp (f := fun z : ℂ => ((), z)) (measurable_const.prodMk measurable_id)
  have hp : ∀ z, 0 ≤ cd γ 0 id h s z := fun z => by unfold cd; positivity
  have he := localArea_cd γ h (K := tsupport f) (s := s) hc hb
  exact int_dens (μ := localArea γ h (Real.exp (-s))) (ν := volume) (f := f)
    (D := cd γ 0 id h s) hm hp he

/-- The comparison estimate is retained at every real logarithmic scale. -/
theorem circle_l1 {γ : ℝ} (hγ : γ ∈ Ioo 0 2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Window} {g : ℂ → ℂ → ℝ} {h : Ω → Fld U}
    (hg : LipOn2 g (points U)) (hG : IsGauss U (bulkKer g) P h)
    (hm : Measurable h) {f : ℂ → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) (hfU : tsupport f ⊆ points U) :
    Integrable (fun ω => ∫ z, f z ∂qArea γ (h ω)) P ∧
    ∃ r C s₀ : ℝ, 0 < r ∧ ∀ s ≥ s₀,
      Integrable (fun ω => ∫ z, f z ∂localArea γ (h ω) (Real.exp (-s))) P ∧
      (∫ ω, |(∫ z, f z ∂localArea γ (h ω) (Real.exp (-s))) -
        ∫ z, f z ∂qArea γ (h ω)| ∂P) ≤ C * Real.exp (-(r * s)) := by
  haveI := hG.prob
  obtain ⟨r, hr, H⟩ := area_rep hγ
  obtain ⟨R1, R2⟩ := H Ω _ P U g h hg hG hm
  have hL := area_vague R1
  obtain ⟨i1, C, s₀, hC, h1⟩ := R1.conv (area_avg γ h) hL hf hc hfU
  obtain ⟨C', s₁, hC', -, h2⟩ := R2 (tsupport f) hfU hc 204
  obtain ⟨s₂, h3⟩ := R1.int hfU hc
  have hG' : IsGauss U (lk 0 g) P h := by rwa [lk_zero]
  obtain ⟨s₃, h4⟩ := alt_cd (s₁ := max s₁ s₂) (ν := volume)
    (ι := id) (K := tsupport f) (g := g) (h := h)
    isometry_id (Or.inl rfl) le_rfl zero_le_one hg hc hfU hG' hm (lam := γ)
    (dens := fun ω => areaDens γ (h ω))
    (fun s hs => h3 s ((le_max_right _ _).trans hs))
    (fun s hs a ha ha1 => h2 (ck a) (ck_smooth ha) (ck_prof ha ha1)
      (ck_three ha ha1) s ((le_max_left _ _).trans hs))
  obtain ⟨A, hA, hfA⟩ := bdd_test hf hc
  refine ⟨i1, r, C + A * C', max s₀ s₃, hr, fun s hs => ?_⟩
  obtain ⟨a, hb⟩ := h4 s ((le_max_right _ _).trans hs)
  have he : ∀ ω, (∫ z, f z ∂localArea γ (h ω) (Real.exp (-s))) =
      ∫ z, f z * cd γ 0 id (h ω) s z := fun ω =>
    circle_integral_cd γ (h ω) hc hb
  simp only [he]
  apply h1 s ((le_max_left _ _).trans hs) _ (A * C') (by positivity) a.meas
    (a.int.mono (fun ω hω => hω.bdd_mul hf.aestronglyMeasurable
      (ae_of_all _ (fun z => hfA z))))
  rw [mul_assoc]
  exact scale_l1 a.close hf.measurable hA hfA

theorem inMeasure_of_l1_bound {Ω ι : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {l : Filter ι}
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

theorem circle_inProbability {γ : ℝ} (hγ : γ ∈ Ioo 0 2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Window} {g : ℂ → ℂ → ℝ} {h : Ω → Fld U}
    (hg : LipOn2 g (points U)) (hG : IsGauss U (bulkKer g) P h)
    (hm : Measurable h) :
    LocalWeakInProbability P (𝓝[>] (0 : ℝ)) U
      (fun ε ω => localArea γ (h ω) ε) (fun ω => qArea γ (h ω)) := by
  haveI := hG.prob
  intro f hf
  obtain ⟨i1, r, C, s₀, hr, h1⟩ := circle_l1 hγ hg hG hm f.continuous hf.1 hf.2
  refine ⟨fun ε => (measurable_localArea_integral hm γ ε f f.continuous).aemeasurable,
    i1.aemeasurable, ?_⟩
  have ht : Tendsto (fun ε : ℝ => -Real.log ε) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hs : Tendsto (fun s : ℝ => C * Real.exp (-(r * s))) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hr))
    simpa using hh.const_mul C
  apply inMeasure_of_l1_bound i1 (b := fun ε => C * Real.exp (-(r * -Real.log ε)))
    ?_ (hs.comp ht)
  filter_upwards [ht.eventually (eventually_ge_atTop s₀), self_mem_nhdsWithin]
    with ε hε hpos
  simpa only [neg_neg, Real.exp_log hpos] using h1 (-Real.log ε) hε

end CriticalFK.P42
