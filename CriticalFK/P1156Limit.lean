import CriticalFK.P1156Defs
import InteractingSLE.Stochastic.Martingale.Backward

/-! P1156: conditional means along decreasing records. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1156
open S10 P801 P1072
open P1074 (ScalarLawOn)

variable {Ω : Type} {J 𝓛 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Two records have the same mean of `X` when they have the same mean of
approximations of `X`. -/
theorem condExp_eq_of_approx {X : Ω → ℝ} (hX : Integrable X P)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ a : Ω → ℝ, Integrable a P ∧ eLpNorm (X - a) 1 P ≤ ε ∧
      P[a | 𝓛] =ᵐ[P] P[a | J]) : P[X | 𝓛] =ᵐ[P] P[X | J] := by
  have h0 : eLpNorm (P[X | 𝓛] - P[X | J]) 1 P = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    have he : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos (by exact_mod_cast hε.ne')
    obtain ⟨a, ha, hn, hc⟩ := h _ he
    have h1 := condExp_sub hX ha 𝓛
    have h2 := condExp_sub hX ha J
    have h3 : P[X | 𝓛] - P[X | J] =ᵐ[P] P[X - a | 𝓛] - P[X - a | J] := by
      filter_upwards [h1, h2, hc] with ω h1 h2 hc
      simp only [Pi.sub_apply] at h1 h2 ⊢
      rw [h1, h2, hc]; ring
    rw [eLpNorm_congr_ae h3, zero_add]
    calc _ ≤ eLpNorm (P[X - a | 𝓛]) 1 P + eLpNorm (P[X - a | J]) 1 P :=
          eLpNorm_sub_le integrable_condExp.aestronglyMeasurable
            integrable_condExp.aestronglyMeasurable le_rfl
      _ ≤ ε / 2 + ε / 2 := add_le_add ((eLpNorm_condExp_le_eLpNorm _ le_rfl).trans hn)
          ((eLpNorm_condExp_le_eLpNorm _ le_rfl).trans hn)
      _ = ε := ENNReal.add_halves _
  have := (eLpNorm_eq_zero_iff (integrable_condExp.sub integrable_condExp).aestronglyMeasurable
    one_ne_zero).1 h0
  filter_upwards [this] with ω h
  exact sub_eq_zero.1 h

/-- Lévy's downward theorem in the first mean. -/
theorem tendsto_one_iInf {𝓐 : ℕ → MeasurableSpace Ω} (hle : ∀ n, 𝓐 n ≤ mΩ)
    (ha : Antitone 𝓐) {X : Ω → ℝ} (hX : MemLp X 2 P) :
    Tendsto (fun n => eLpNorm (P[X | 𝓐 n] - P[X | ⨅ n, 𝓐 n]) 1 P) atTop (𝓝 0) := by
  obtain ⟨y, hy, hyc⟩ := InteractingSLE.Martingale.tendsto_condExpL2_iInf hle ha hX
  have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hy
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => ?_
  have h2 : P[X | 𝓐 n] - P[X | ⨅ n, 𝓐 n] =ᵐ[P]
      ((condExpL2 ℝ ℝ (hle n) (hX.toLp X) : Lp ℝ 2 P) : Ω → ℝ) - (y : Ω → ℝ) :=
    (hX.condExpL2_ae_eq_condExp (hle n)).symm.sub hyc.symm
  rw [eLpNorm_congr_ae h2]
  exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two
    ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))

/-- **Descent.** If on a recorded event the limit record gives the mean of the
exact record, so do, along a subsequence, all records between it and the stages. -/
theorem descent {𝓐 𝓢 : ℕ → MeasurableSpace Ω} (hle : ∀ n, 𝓐 n ≤ mΩ) (ha : Antitone 𝓐)
    (hJ : ∀ n, J ≤ 𝓢 n) (hS : ∀ n, 𝓢 n ≤ 𝓐 n) {E : Set Ω} (hE : MeasurableSet[J] E)
    {X : Ω → ℝ} (hX : MemLp X 2 P)
    (h : ∀ᵐ ω ∂P, ω ∈ E → (P[X | ⨅ n, 𝓐 n]) ω = (P[X | J]) ω) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, ω ∈ E →
      Tendsto (fun n => (P[X | 𝓢 (ns n)]) ω) atTop (𝓝 ((P[X | J]) ω)) := by
  have hXi := hX.integrable one_le_two
  have hSm : ∀ n, 𝓢 n ≤ mΩ := fun n => (hS n).trans (hle n)
  have hJm : J ≤ mΩ := (hJ 0).trans (hSm 0)
  have key : ∀ n, eLpNorm (E.indicator (P[X | 𝓢 n]) - E.indicator (P[X | J])) 1 P ≤
      eLpNorm (P[X | 𝓐 n] - P[X | ⨅ n, 𝓐 n]) 1 P := by
    intro n
    have hEm : MeasurableSet E := hJm _ hE
    have i1 : Integrable (E.indicator (P[X | 𝓐 n])) P := integrable_condExp.indicator hEm
    have i2 : Integrable (E.indicator (P[X | J])) P := integrable_condExp.indicator hEm
    have e1 : P[E.indicator (P[X | 𝓐 n]) | 𝓢 n] =ᵐ[P] E.indicator (P[X | 𝓢 n]) :=
      (condExp_indicator integrable_condExp (hJ n _ hE)).trans
        ((condExp_condExp_of_le (hS n) (hle n)).mono fun ω hω => by
          by_cases k : ω ∈ E
          · simp only [indicator_of_mem k]; exact hω
          · simp only [indicator_of_notMem k])
    have e2 : P[E.indicator (P[X | J]) | 𝓢 n] = E.indicator (P[X | J]) :=
      condExp_of_stronglyMeasurable (hSm n)
        ((stronglyMeasurable_condExp.indicator hE).mono (hJ n)) i2
    have e3 : E.indicator (P[X | 𝓢 n]) - E.indicator (P[X | J]) =ᵐ[P]
        P[E.indicator (P[X | 𝓐 n]) - E.indicator (P[X | J]) | 𝓢 n] := by
      filter_upwards [e1, condExp_sub i1 i2 (𝓢 n)] with ω e1 e
      rw [e, Pi.sub_apply, Pi.sub_apply, e1, e2]
    rw [eLpNorm_congr_ae e3]
    refine (eLpNorm_condExp_le_eLpNorm _ le_rfl).trans (eLpNorm_mono_ae ?_)
    filter_upwards [h] with ω h
    by_cases k : ω ∈ E
    · simp only [Pi.sub_apply, indicator_of_mem k, h k, le_refl]
    · simp only [Pi.sub_apply, indicator_of_notMem k, sub_self, norm_zero, norm_nonneg]
  have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_one_iInf hle ha hX) (fun _ => zero_le) key
  have hm := tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (fun n => (integrable_condExp.indicator (hJm _ hE)).aestronglyMeasurable)
    (integrable_condExp.indicator (hJm _ hE)).aestronglyMeasurable ht
  obtain ⟨ns, hns, hn⟩ := hm.exists_seq_tendsto_ae
  refine ⟨ns, hns, hn.mono fun ω hω k => ?_⟩
  simpa only [indicator_of_mem k] using hω

/-- The interior law passes to the limit record and to the whole window. -/
theorem InteriorLaw.limit {U : Window} (hU : Bornology.IsBounded (points U)) {E : Set Ω}
    {h : Ω → Fld U} (hh : Measurable h) (h2 : ∀ φ : Test U, MemLp (fun ω => h ω φ) 2 P)
    {𝓐 : ℕ → MeasurableSpace Ω} (hle : ∀ n, 𝓐 n ≤ mΩ) (ha : Antitone 𝓐)
    (hJ : ∀ n, J ≤ 𝓐 n) {W : Ω → Window} {W' : ℕ → Ω → Window}
    (hW' : ∀ n, Measurable[J] (W' n))
    (hsub : ∀ᵐ ω ∂P, ω ∈ E → W ω ≤ U)
    (hex : ∀ᵐ ω ∂P, ω ∈ E → Monotone (fun n => W' n ω) ∧ ⋃ n, points (W' n ω) = points (W ω))
    (hl : ∀ n, InteriorLaw (𝓐 n) P U E h (W' n)) :
    InteriorLaw (⨅ n, 𝓐 n) P U E h W := by
  have hev : ∀ φ : Test U, ∀ᵐ ω ∂P, ω ∈ E → tsupport φ ⊆ points (W ω) →
      ∀ᶠ n in atTop, tsupport φ ⊆ points (W' n ω) := by
    intro φ
    filter_upwards [hex] with ω hω hE hs
    obtain ⟨hm, hu⟩ := hω hE
    obtain ⟨n, hn⟩ := φ.hasCompactSupport.isCompact.elim_directed_cover
      (fun n => points (W' n ω)) (fun n => (W' n ω).isOpen) (by rw [hu]; exact hs)
      (directed_of_isDirected_le fun a b hab => hm hab)
    filter_upwards [eventually_ge_atTop n] with m hm'
    exact hn.trans (hm hm')
  refine ⟨fun φ F hF hFs t => ?_, fun u => ?_⟩
  · obtain ⟨ns, hns, hlim⟩ :=
      InteractingSLE.Martingale.exists_seq_ae_tendsto_condExp_iInf hle ha (h2 φ)
    have hFm : ∀ n, MeasurableSet[𝓐 n] F := fun n => (iInf_le 𝓐 n) _ hF
    set B : ℕ → Set Ω := fun n => {ω | tsupport φ ⊆ points (W' n ω)} with hB
    have hBm : ∀ n, MeasurableSet[𝓐 n] (B n) := fun n =>
      hJ n _ (hW' n (P211.meas_sub_window φ.hasCompactSupport.isCompact))
    have hFB : ∀ n, MeasurableSet (F ∩ B n) := fun n => hle n _ ((hFm n).inter (hBm n))
    have hFE : ∀ ω ∈ F, ω ∈ E := fun ω hω => (hFs hω).1
    have hcm : Measurable fun ω => cis (t * h ω φ) :=
      IGBlueprint.Lib.N27_1Fin.cis_cont.measurable.comp
        (((LQGMetric.measurable_distOn_apply φ).comp hh).const_mul t)
    have e : ∀ n, ∫ ω, (F ∩ B n).indicator (fun ω => cis (t * h ω φ)) ω ∂P =
        ∫ ω, (F ∩ B n).indicator (fun ω => charGaussian (t * (P[fun ω => h ω φ | 𝓐 n]) ω)
          (t ^ 2 * greenCov (points (W' n ω)) φ φ)) ω ∂P := fun n => by
      rw [integral_indicator (hFB n), integral_indicator (hFB n)]
      exact (hl n).char φ _ ((hFm n).inter (hBm n)) (fun ω hω => ⟨hFE ω hω.1, hω.2⟩) t
    have hmem : ∀ᵐ ω ∂P, ω ∈ F → ∀ᶠ n in atTop, ω ∈ F ∩ B n := by
      filter_upwards [hev φ] with ω hω hF
      exact (hω (hFE ω hF) (hFs hF).2).mono fun n hn => ⟨hF, hn⟩
    have hle' : ∀ᵐ ω ∂P, ω ∈ F → ∀ n, W' n ω ≤ U := by
      filter_upwards [hsub, hex] with ω h1 h2 hF n z hz
      have h3 := (h2 (hFE ω hF)).2
      exact h1 (hFE ω hF) (h3.subset (mem_iUnion.2 ⟨n, hz⟩))
    have l1 : Tendsto (fun n => ∫ ω, (F ∩ B (ns n)).indicator (fun ω => cis (t * h ω φ)) ω ∂P)
        atTop (𝓝 (∫ ω, F.indicator (fun ω => cis (t * h ω φ)) ω ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => (hcm.indicator (hFB _)).aestronglyMeasurable) (integrable_const _)
        (fun n => ae_of_all _ fun ω => (norm_indicator_le_norm_self _ _).trans
          (IGBlueprint.Lib.N27_1Fin.norm_cis_one _).le) ?_
      filter_upwards [hmem] with ω hω
      by_cases k : ω ∈ F
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hns.tendsto_atTop.eventually (hω k)] with n hn
        rw [indicator_of_mem k, indicator_of_mem hn]
      · refine tendsto_const_nhds.congr fun n => ?_
        rw [indicator_of_notMem k, indicator_of_notMem fun h => k h.1]
    have hgm : ∀ n, AEStronglyMeasurable ((F ∩ B n).indicator (fun ω =>
        charGaussian (t * (P[fun ω => h ω φ | 𝓐 n]) ω)
          (t ^ 2 * greenCov (points (W' n ω)) φ φ))) P := fun n => by
      have m1 : Measurable fun ω => charGaussian (t * (P[fun ω => h ω φ | 𝓐 n]) ω)
          (t ^ 2 * greenCov (points (W' n ω ⊓ U)) φ φ) :=
        P201.charG_cont.measurable.comp
          (((stronglyMeasurable_condExp.mono (hle n)).measurable.const_mul t).prodMk
            (((P201.meas_gv hU φ).comp ((hW' n).mono ((hJ n).trans (hle n)) le_rfl)).const_mul _))
      refine (m1.indicator (hFB n)).aestronglyMeasurable.congr ?_
      filter_upwards [hle'] with ω hω
      by_cases k : ω ∈ F ∩ B n
      · simp only [indicator_of_mem k, inf_eq_left.2 (hω k.1 n)]
      · simp only [indicator_of_notMem k]
    have l2 : Tendsto (fun n => ∫ ω, (F ∩ B (ns n)).indicator (fun ω =>
        charGaussian (t * (P[fun ω => h ω φ | 𝓐 (ns n)]) ω)
          (t ^ 2 * greenCov (points (W' (ns n) ω)) φ φ)) ω ∂P)
        atTop (𝓝 (∫ ω, F.indicator (fun ω => charGaussian (t * (P[fun ω => h ω φ | ⨅ n, 𝓐 n]) ω)
          (t ^ 2 * greenCov (points (W ω)) φ φ)) ω ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => hgm _) (integrable_const _) (fun n => ?_) ?_
      · filter_upwards [hle'] with ω hω
        by_cases k : ω ∈ F ∩ B (ns n)
        · rw [indicator_of_mem k]
          exact P201.norm_charG (mul_nonneg (sq_nonneg t) (P201.gv_nonneg hU (hω k.1 _) φ))
        · rw [indicator_of_notMem k, norm_zero]; exact zero_le_one
      · filter_upwards [hmem, hle', hex, hlim] with ω h1 h3 h4 h5
        by_cases k : ω ∈ F
        · obtain ⟨hm, hu⟩ := h4 (hFE ω k)
          have hv := (P201.gv_iSup hU hm (h3 k) φ).comp hns.tendsto_atTop
          change Tendsto (fun n => greenCov (points (W' (ns n) ω)) φ φ) atTop
            (𝓝 (greenCov (⋃ n, points (W' n ω)) φ φ)) at hv
          rw [hu] at hv
          have := (P201.charG_cont.tendsto _).comp
            ((h5.const_mul t).prodMk_nhds (hv.const_mul (t ^ 2)))
          rw [indicator_of_mem k]
          refine this.congr' ?_
          filter_upwards [hns.tendsto_atTop.eventually (h1 k)] with n hn
          rw [indicator_of_mem hn]; rfl
        · refine tendsto_const_nhds.congr fun n => ?_
          rw [indicator_of_notMem k, indicator_of_notMem fun h => k h.1]
    have hFm' : MeasurableSet F := hle 0 _ (hFm 0)
    rw [← integral_indicator hFm', ← integral_indicator hFm']
    exact tendsto_nhds_unique l1 (l2.congr fun n => (e (ns n)).symm)
  · obtain ⟨ns, hns, hlim⟩ :=
      InteractingSLE.Martingale.exists_seq_ae_tendsto_condExp_iInf hle ha (h2 (IGBlueprint.Lib.N37_4Fin.lapT U u))
    filter_upwards [hlim, hev u, ae_all_iff.2 fun n => (hl n).harm u] with ω h1 h3 h4 hE hs
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hns.tendsto_atTop.eventually (h3 hE hs)] with n hn
    exact (h4 (ns n) hE hn).symm

end CriticalFK.P1156
