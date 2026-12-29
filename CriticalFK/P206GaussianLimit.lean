import IGBlueprint.Lib.N29_7TerminalLimit
import IGBlueprint.Lib.N79_1CmnHarDwn

/-! Gaussian limits under a finite Palm window. Only the bounded characters
are integrated; no moment assumption on the biased field is made. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
namespace CriticalFK.P206

theorem gaussian_kernel_of_char_limits
    {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (K : Kernel Ω Y) [IsMarkovKernel K] {X : Y → ℝ} (hX : Measurable X)
    {Z v : ℕ → Ω → ℝ} {w : Ω → ℝ}
    (hZ : ∀ n, AEMeasurable (Z n) P) (hv : ∀ n, AEMeasurable (v n) P)
    (hv0 : ∀ n x, 0 ≤ v n x)
    (hw : ∀ᵐ x ∂P, Tendsto (fun n => v n x) atTop (𝓝 (w x)))
    (h : ∀ c : ℝ, ∀ᵐ x ∂P,
      Tendsto (fun n => charGaussian (c * Z n x) (c ^ 2 * v n x)) atTop
        (𝓝 (∫ y, cis (c * X y) ∂K x))) :
    ∀ᵐ x ∂P, ∃ m, Tendsto (fun n => Z n x) atTop (𝓝 m) ∧
      (K x).map X = gaussianReal m (w x).toNNReal := by
  let Φ : ℝ × Ω → ℂ := fun q => ∫ y, cis (q.1 * X y) ∂K q.2
  have hΦm : StronglyMeasurable Φ := by
    have hu : StronglyMeasurable
        (Function.uncurry fun (q : ℝ × Ω) (y : Y) => cis (q.1 * X y)) := by
      refine Measurable.stronglyMeasurable ?_
      have hm : Measurable fun z : (ℝ × Ω) × Y => z.1.1 * X z.2 :=
        (measurable_fst.comp measurable_fst).mul (hX.comp measurable_snd)
      exact (by unfold cis; fun_prop : Continuous cis).measurable.comp hm
    exact hu.integral_kernel_prod_right (κ := K.comap Prod.snd measurable_snd)
  let Z' : ℕ → Ω → ℝ := fun n => (hZ n).mk (Z n)
  let v' : ℕ → Ω → ℝ := fun n => (hv n).mk (v n)
  have hZm (n : ℕ) : Measurable (Z' n) := (hZ n).measurable_mk
  have hvm (n : ℕ) : Measurable (v' n) := (hv n).measurable_mk
  have hZv : ∀ᵐ x ∂P, ∀ n, Z n x = Z' n x ∧ v n x = v' n x := by
    refine ae_all_iff.2 fun n => ?_
    filter_upwards [(hZ n).ae_eq_mk, (hv n).ae_eq_mk] with x h1 h2
    exact ⟨h1, h2⟩
  have hset : MeasurableSet {q : Ω × ℝ | Tendsto (fun n =>
      charGaussian (q.2 * Z' n q.1) (q.2 ^ 2 * v' n q.1)) atTop
        (𝓝 (Φ (q.2, q.1)))} := by
    refine measurableSet_tendsto_fun (fun n => ?_) (hΦm.measurable.comp measurable_swap)
    unfold charGaussian
    have h1 : Measurable fun q : Ω × ℝ => q.2 * Z' n q.1 :=
      measurable_snd.mul ((hZm n).comp measurable_fst)
    have h2 : Measurable fun q : Ω × ℝ => q.2 ^ 2 * v' n q.1 :=
      (measurable_snd.pow_const 2).mul ((hvm n).comp measurable_fst)
    exact (by fun_prop : Continuous fun z : ℝ × ℝ =>
      Complex.exp (Complex.I * (z.1 : ℂ) - (z.2 : ℂ) / 2)).measurable.comp (h1.prodMk h2)
  have hswap : ∀ᵐ x ∂P, ∀ᵐ c : ℝ, Tendsto (fun n =>
      charGaussian (c * Z' n x) (c ^ 2 * v' n x)) atTop (𝓝 (Φ (c, x))) := by
    refine (Measure.ae_ae_comm (μ := P) (ν := volume) hset).2 (ae_of_all _ fun c => ?_)
    filter_upwards [h c, hZv] with x h1 h2
    exact h1.congr fun n => by rw [(h2 n).1, (h2 n).2]
  filter_upwards [hswap, hZv, hw] with x h1 h2 h3
  have : IsProbabilityMeasure ((K x).map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  apply Lib.N29_7.Limit.gaussian_limit _ (fun n => Z n x) (fun n => v n x)
    (w x) (fun n => hv0 n x) h3
  refine h1.mono fun c hc => ?_
  have he : charFun ((K x).map X) c = Φ (c, x) := by
    rw [charFun_apply_real, integral_map hX.aemeasurable
      (by fun_prop : Continuous fun t : ℝ =>
        Complex.exp ((c : ℂ) * (t : ℂ) * Complex.I)).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    show _ = cis (c * X y)
    unfold cis
    push_cast
    ring_nf
  rw [he]
  exact hc.congr fun n => by rw [(h2 n).1, (h2 n).2]; rfl

/-- Reverse conditional-expectation convergence for a bounded complex test. -/
theorem tendsto_condExp_down_bounded
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → MeasurableSpace Ω} (hle : ∀ n, G n ≤ mΩ) (hanti : Antitone G)
    {f : Ω → ℂ} (hf : AEStronglyMeasurable f P)
    {C : ℝ} (hbound : ∀ᵐ x ∂P, ‖f x‖ ≤ C) :
    ∀ᵐ x ∂P, Tendsto (fun n => (P[f | G n]) x) atTop
      (𝓝 ((P[f | ⨅ n, G n]) x)) := by
  have hfi : Integrable f P := Integrable.of_bound hf C hbound
  have hre : MemLp (fun x => (f x).re) 2 P :=
    MemLp.of_bound (Complex.reCLM.continuous.comp_aestronglyMeasurable hf) C
      (hbound.mono fun x hx => (Complex.abs_re_le_norm _).trans hx)
  have him : MemLp (fun x => (f x).im) 2 P :=
    MemLp.of_bound (Complex.imCLM.continuous.comp_aestronglyMeasurable hf) C
      (hbound.mono fun x hx => (Complex.abs_im_le_norm _).trans hx)
  have hc (T : ℂ →L[ℝ] ℝ) : ∀ᵐ x ∂P,
      (∀ n, T ((P[f | G n]) x) = (P[fun y => T (f y) | G n]) x) ∧
      T ((P[f | ⨅ n, G n]) x) = (P[fun y => T (f y) | ⨅ n, G n]) x :=
    (ae_all_iff.2 fun n => T.comp_condExp_comm hfi (m := G n)).and
      (T.comp_condExp_comm hfi (m := ⨅ n, G n))
  filter_upwards [Lib.N79_1CmnHar.tendsto_down hle hanti hre,
    Lib.N79_1CmnHar.tendsto_down hle hanti him, hc Complex.reCLM,
    hc Complex.imCLM] with x hr hi er ei
  simp only [Complex.reCLM_apply] at er
  simp only [Complex.imCLM_apply] at ei
  have hr' : Tendsto (fun n => ((P[f | G n]) x).re) atTop
      (𝓝 (((P[f | ⨅ n, G n]) x).re)) := by
    rw [← er.2] at hr
    exact hr.congr fun n => (er.1 n).symm
  have hi' : Tendsto (fun n => ((P[f | G n]) x).im) atTop
      (𝓝 (((P[f | ⨅ n, G n]) x).im)) := by
    rw [← ei.2] at hi
    exact hi.congr fun n => (ei.1 n).symm
  have ht := ((Complex.continuous_ofReal.tendsto _).comp hr').add
    (((Complex.continuous_ofReal.tendsto _).comp hi').mul_const Complex.I)
  simpa only [Function.comp_def, Complex.re_add_im] using ht

/-- Gaussian conditional laws along a decreasing collar exhaustion have
Gaussian limits. The field itself need not belong to L¹ or L². -/
theorem reverse_gaussian_limit
    {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → MeasurableSpace Ω} (hle : ∀ n, G n ≤ mΩ) (hanti : Antitone G)
    (K : Kernel Ω Y) [IsMarkovKernel K] {X : Y → ℝ} (hX : Measurable X)
    {F : Ω → Y} (hF : AEMeasurable F P) {Z v : ℕ → Ω → ℝ} {w : Ω → ℝ}
    (hZ : ∀ n, AEMeasurable (Z n) P) (hv : ∀ n, AEMeasurable (v n) P)
    (hv0 : ∀ n x, 0 ≤ v n x)
    (hw : ∀ᵐ x ∂P, Tendsto (fun n => v n x) atTop (𝓝 (w x)))
    (hK : ∀ c : ℝ, (P[fun x => cis (c * X (F x)) | ⨅ n, G n]) =ᵐ[P]
      fun x => ∫ y, cis (c * X y) ∂K x)
    (hstep : ∀ c : ℝ, ∀ n, (P[fun x => cis (c * X (F x)) | G n]) =ᵐ[P]
      fun x => charGaussian (c * Z n x) (c ^ 2 * v n x)) :
    ∀ᵐ x ∂P, ∃ m, Tendsto (fun n => Z n x) atTop (𝓝 m) ∧
      (K x).map X = gaussianReal m (w x).toNNReal := by
  apply gaussian_kernel_of_char_limits K hX hZ hv hv0 hw
  intro c
  have hm : AEStronglyMeasurable (fun x => cis (c * X (F x))) P :=
    ((by unfold cis; fun_prop : Continuous cis).measurable.comp_aemeasurable
      ((hX.comp_aemeasurable hF).const_mul c)).aestronglyMeasurable
  have hb : ∀ᵐ x ∂P, ‖cis (c * X (F x))‖ ≤ 1 :=
    ae_of_all _ fun x => by unfold cis; rw [Complex.norm_exp_ofReal_mul_I]
  filter_upwards [tendsto_condExp_down_bounded hle hanti hm hb,
    hK c, ae_all_iff.2 (hstep c)] with x ht hk hs
  rw [hk] at ht
  exact ht.congr hs

end CriticalFK.P206
