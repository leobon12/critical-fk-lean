import CriticalFK.P1222Noise
import CriticalFK.P1150Mean

/-! P1222: probability on the product of the old pair and the fresh field. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace IGBlueprint
open LQGMetric LQGMetric.MarkovGauss LQGMetric.MarkovZB InteractingSLE.GFF
open scoped RealInnerProductSpace ENNReal
namespace CriticalFK.P1222
open P201 (gv adm)
open P801 (StableWindow)

/-- Independence on the second factor stays when the first factor is revealed. -/
theorem indep_snd {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure α} {μ : Measure β} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {b : β → ℝ} {w : β → γ} (hb : Measurable b) (hw : Measurable w) (h : IndepFun b w μ) :
    IndepFun (fun x : α × β => b x.2) (fun x : α × β => (x.1, w x.2)) (P.prod μ) := by
  have hb' : Measurable fun x : α × β => b x.2 := hb.comp measurable_snd
  have hw' : Measurable fun x : α × β => (x.1, w x.2) :=
    measurable_fst.prodMk (hw.comp measurable_snd)
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  rw [Measure.prod_apply ((hb' hs).inter (hw' ht)), Measure.prod_apply (hb' hs),
    Measure.prod_apply (hw' ht)]
  have e1 : ∀ a : α, Prod.mk a ⁻¹' ((fun x : α × β => b x.2) ⁻¹' s) = b ⁻¹' s := fun _ => rfl
  have e2 : ∀ a : α, μ (Prod.mk a ⁻¹' ((fun x : α × β => b x.2) ⁻¹' s ∩
      (fun x : α × β => (x.1, w x.2)) ⁻¹' t)) =
      μ (b ⁻¹' s) * μ (Prod.mk a ⁻¹' ((fun x : α × β => (x.1, w x.2)) ⁻¹' t)) := fun a =>
    (indepFun_iff_measure_inter_preimage_eq_mul.1 h) s (Prod.mk a ⁻¹' t) hs
      (measurable_prodMk_left ht)
  simp only [e1, e2, lintegral_const, measure_univ, mul_one]
  exact lintegral_const_mul _ (measurable_measure_prodMk_left (hw' ht))

/-- An independent summand factors out of the characters. -/
theorem char_factor {Ω : Type*} {𝒦 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] (h𝒦 : 𝒦 ≤ mΩ) {b Y : Ω → ℝ} (hb : Measurable b)
    (hY : Measurable[𝒦] Y) (hi : Indep (MeasurableSpace.comap b inferInstance) 𝒦 Q)
    {E : Set Ω} (hE : MeasurableSet[𝒦] E) :
    ∫ ω in E, cis (Y ω + b ω) ∂Q = (∫ ω in E, cis (Y ω) ∂Q) * ∫ ω, cis (b ω) ∂Q := by
  have hc : Measurable cis := P1150.continuous_cis'.measurable
  have h1 : Measurable[𝒦] (E.indicator fun ω => cis (Y ω)) := (hc.comp hY).indicator hE
  have hind : IndepFun (E.indicator fun ω => cis (Y ω)) (fun ω => cis (b ω)) Q := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hi.symm ?_) h1.comap_le
    exact (hc.comp (comap_measurable b)).comap_le
  rw [← integral_indicator (h𝒦 _ hE), ← integral_indicator (h𝒦 _ hE),
    ← hind.integral_fun_mul_eq_mul_integral (h1.mono h𝒦 le_rfl).aestronglyMeasurable
      (hc.comp hb).aestronglyMeasurable]
  congr 1
  funext ω
  by_cases hω : ω ∈ E
  · simp only [indicator_of_mem hω, P1150.cis_add]
  · simp only [indicator_of_notMem hω, zero_mul]

theorem ae_sub {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {u : ℕ → Lp ℝ 2 P} {v : Lp ℝ 2 P}
    (h : Tendsto u atTop (𝓝 v)) {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hf : ∀ k, u k =ᵐ[P] f k)
    (hg : v =ᵐ[P] g) : ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ ω ∂P, Tendsto (fun i => f (ns i) ω) atTop (𝓝 (g ω)) := by
  obtain ⟨ns, h1, h2⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  refine ⟨ns, h1, ?_⟩
  filter_upwards [h2, ae_all_iff.2 hf, hg] with ω a1 a2 a3
  rw [← a3]
  exact a1.congr fun i => a2 _

theorem incl_gv {U M : Window} (hUM : U ≤ M) (B : Set ℂ) (φ : Test U) :
    gv B (testIncl U M φ) = gv B φ := by
  unfold gv
  rw [coe_testIncl hUM]

theorem incl_off {U M D : Window} (hUM : U ≤ M) {ψ : Test U} (h : Off D ψ) :
    Off D (testIncl U M ψ) := by
  unfold Off
  rw [coe_testIncl hUM]
  exact h

/-- Tests off `D` along which the erased part vanishes and the fresh noise
converges to its part in `D`. -/
theorem mean_seq {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {P : Measure α}
    {μ : Measure β} [IsProbabilityMeasure P] [IsProbabilityMeasure μ] {U M A D : Window}
    (hM : Bornology.IsBounded (points M)) (hUM : U ≤ M) (hne : (points U).Nonempty)
    {h Y : α → Fld U} (hh : IsZeroBoundaryGFF U h P) (hY : IsMarkovDecomposition A U h Y P)
    {Z W X : β → Fld M} (hZ : IsZeroBoundaryGFF M Z μ) (hW : IsMarkovDecomposition A M Z W μ)
    (hX : IsMarkovDecomposition D M Z X μ) (hDA : D ≤ A) (hAU : A ≤ U)
    (hs : StableWindow D) (hD : closure (points D) ⊆ points U) (φ : Test U) :
    ∃ ψ : ℕ → Test U, (∀ k, Off D (ψ k)) ∧ ∀ᵐ x ∂P.prod μ,
      Tendsto (fun k => (h x.1 (φ - ψ k) - Y x.1 (φ - ψ k)) +
        W x.2 (testIncl U M (φ - ψ k))) atTop (𝓝 (X x.2 (testIncl U M φ))) := by
  have hU : Bornology.IsBounded (points U) := hM.subset hUM
  obtain ⟨ψ, h1, h2⟩ := near_seq hU hne hs hD φ
  have h0 : Tendsto (fun k => gv (U : Set ℂ) (φ - ψ k) - gv (D : Set ℂ) φ) atTop (𝓝 0) := by
    simpa using h2.sub_const (gv (D : Set ℂ) φ)
  have a1 : Tendsto (fun k => lc (zb_mem hh) (φ - ψ k) -
      lc (ext_mem hY.isZBGFFExtOn) (φ - ψ k)) atTop (𝓝 0) := by
    refine norm_zero_of_sq (squeeze_zero (fun _ => sq_nonneg _) (fun k => ?_) h0)
    rw [harm_sq hh hY]
    linarith [gv_low hU hDA hAU φ (h1 k)]
  have a2 : Tendsto (fun k => lc (ext_mem hW.isZBGFFExtOn) (testIncl U M (φ - ψ k))) atTop
      (𝓝 (lc (ext_mem hX.isZBGFFExtOn) (testIncl U M φ))) := by
    refine tendsto_sub_nhds_zero_iff.1 (norm_zero_of_sq
      (squeeze_zero (fun _ => sq_nonneg _) (fun k => ?_) h0))
    rw [map_sub (testIncl U M), noise_resid hM (hne.mono hUM) hZ hW hX hDA (hAU.trans hUM) hs
      (hD.trans hUM) _ (incl_off hUM (h1 k)), ← map_sub, incl_gv hUM, incl_gv hUM]
    exact sub_le_sub_right (P201.gv_mono hU hAU le_rfl _) _
  obtain ⟨ns, n1, n2⟩ := ae_sub a1 (f := fun k ω => h ω (φ - ψ k) - Y ω (φ - ψ k)) (g := 0)
    (fun k => by
      filter_upwards [Lp.coeFn_sub (lc (zb_mem hh) (φ - ψ k))
        (lc (ext_mem hY.isZBGFFExtOn) (φ - ψ k)), lc_ae (zb_mem hh) (φ - ψ k),
        lc_ae (ext_mem hY.isZBGFFExtOn) (φ - ψ k)] with ω b1 b2 b3
      rw [b1, Pi.sub_apply, b2, b3]) (Lp.coeFn_zero _ _ _)
  obtain ⟨ms, m1, m2⟩ := ae_sub (a2.comp n1.tendsto_atTop)
    (f := fun k ω => W ω (testIncl U M (φ - ψ (ns k)))) (g := fun ω => X ω (testIncl U M φ))
    (fun k => lc_ae (ext_mem hW.isZBGFFExtOn) _) (lc_ae (ext_mem hX.isZBGFFExtOn) _)
  refine ⟨fun k => ψ (ns (ms k)), fun k => h1 _, ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae n2,
    Measure.quasiMeasurePreserving_snd.ae m2] with x b1 b2
  have := (b1.comp m1.tendsto_atTop).add b2
  rw [Pi.zero_apply, zero_add] at this
  exact this

/-- The characters of a centred extended field. -/
theorem ext_char {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M D : Window} {X : Ω → Fld M} (h : IsZBGFFExtOn D M X P) (φ : Test M) :
    ∫ ω, cis (X ω φ) ∂P = (Real.exp (-gv (D : Set ℂ) φ / 2) : ℂ) := by
  have hG := h.gaussian.hasGaussianLaw_eval φ
  have h1 := integral_exp_I_mul_of_hasGaussianLaw hG (h.centered φ)
  rw [← covariance_self hG.aemeasurable, h.covariance_eq'] at h1
  simp only [cis, mul_comm _ Complex.I]
  rw [h1]
  congr 2
  show -(1 / 2) * gv (D : Set ℂ) φ = _
  ring

end CriticalFK.P1222
