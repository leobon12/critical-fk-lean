import CriticalFK.P290Field

/-! P850, 1: `h_n → h` as distributions, `ψ_n → ψ` locally uniformly on a window `V`, `γ_n → γ` give convergence of the fields read in the charts
`ψ_n : V → U`. This is `P290.chg_tendsto` for general windows. -/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology Function MeasureTheory IGBlueprint MoT
open SupercriticalConformalCovariance.GM24
open scoped ContDiff Distributions Classical

namespace CriticalFK.P850

theorem corr_converge {U V : Window} (γ : ℝ) {ψ : ℕ → ℂ → ℂ} {ψ₀ : ℂ → ℂ} (h : ∀ n, Conf (ψ n) V U) (h₀ : Conf ψ₀ V U)
    (hc : TendstoLocallyUniformlyOn ψ ψ₀ atTop (points V)) :
    TendstoLocallyUniformlyOn (fun n => corr γ (ψ n)) (corr γ ψ₀) atTop (points V) := by
  have hd := hc.deriv (Eventually.of_forall fun n => (h n).diff) V.isOpen
  have hcd : ContinuousOn (deriv ψ₀) (points V) := (h₀.diff.deriv V.isOpen).continuousOn
  have hO : IsOpen (points V) := V.isOpen
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hO] at hd ⊢
  intro K hK hKc
  have hL : IsCompact (deriv ψ₀ '' K) := hKc.image_of_continuousOn (hcd.mono hK)
  have h0 : deriv ψ₀ '' K ⊆ {0}ᶜ := by rintro _ ⟨z, hz, rfl⟩; exact h₀.deriv_ne (hK hz)
  obtain ⟨δ, hδ, hδ'⟩ := hL.exists_cthickening_subset_open isOpen_compl_singleton h0
  have hu : UniformContinuousOn (fun w : ℂ => Q γ * Real.log ‖w‖) (cthickening δ (deriv ψ₀ '' K)) :=
    hL.cthickening.uniformContinuousOn_of_continuous (continuousOn_const.mul (continuous_norm.continuousOn.log fun w hw => norm_ne_zero_iff.2 (hδ' hw)))
  refine hu.comp_tendstoUniformlyOn_eventually ?_ (fun x hx => self_subset_cthickening _ (mem_image_of_mem _ hx)) (hd K hK hKc)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hd K hK hKc) δ hδ] with n hn x hx
  exact mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem _ hx) (by rw [dist_comm]; exact (hn x hx).le)

/-- **The field in converging charts**, field, parameter and chart moving together. -/
theorem chg_tendsto {U V : Window} {γ : ℕ → ℝ} {γ₀ : ℝ} (hγ : Tendsto (fun n => Q (γ n)) atTop (𝓝 (Q γ₀))) {ψ : ℕ → ℂ → ℂ} {F : ℂ → ℂ}
    (hψ : ∀ n, Conf (ψ n) V U) (hF : Conf F V U) (hc : TendstoLocallyUniformlyOn ψ F atTop (points V))
    {h : ℕ → Fld U} {h₀ : Fld U} (hh : ∀ φ : Test U, Tendsto (fun n => h n φ) atTop (𝓝 (h₀ φ))) (φ : Test V) :
    Tendsto (fun n => chg (γ n) V (ψ n) (h n) φ) atTop (𝓝 (chg γ₀ V F h₀ φ)) := by
  choose P hP _ hPf using fun n => Lib.PlaneTurn.pullAdd_formula_with_testValues (hψ n).diff (hψ n).inj (hψ n).maps
  obtain ⟨P₀, hP₀, -, hPf₀⟩ := Lib.PlaneTurn.pullAdd_formula_with_testValues hF.diff hF.inj hF.maps
  have e : ∀ n, chg (γ n) V (ψ n) (h n) φ = h n (P n φ) + ∫ z, corr (γ n) (ψ n) z * φ z := fun n => hPf n _ ((hψ n).corr_cont _) _ φ
  have e₀ : chg γ₀ V F h₀ φ = h₀ (P₀ φ) + ∫ z, corr γ₀ F z * φ z := hPf₀ _ (hF.corr_cont _) _ φ
  rw [e₀, funext e]
  have hpair : Tendsto (fun n => ∫ z, corr (γ n) (ψ n) z * φ z) atTop (𝓝 (∫ z, corr γ₀ F z * φ z)) := by
    have := Lib.N29_7Fin.pair_tendsto V.isOpen (fun n => (hψ n).corr_cont 2) (corr_converge 2 hψ hF hc) (φ := asTest ⊤ φ)
      (by have e : ⇑(asTest ⊤ φ) = ⇑φ := funext fun z => Lib.N4_7.asTest_apply le_top φ z
          rw [e]; exact φ.tsupport_subset)
    simp only [Lib.N4_7.asTest_apply le_top] at this
    have q2 : Q 2 ≠ 0 := by unfold Q QuantumZipper.Qc; norm_num
    have e1 : ∀ (g : ℝ) (f : ℂ → ℂ), ∫ z, corr g f z * φ z = Q g / Q 2 * ∫ z, corr 2 f z * φ z := fun g f => by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [corr]
      field_simp
    rw [e1 γ₀ F, funext fun n => e1 (γ n) (ψ n)]
    exact (hγ.div_const _).mul this
  refine Tendsto.add ?_ hpair
  -- the supports
  have hφc : IsCompact (tsupport φ) := φ.hasCompactSupport
  have hφU : tsupport φ ⊆ points V := φ.tsupport_subset
  have hO : IsOpen (F '' points V) := SmallGammaGeodesics.CC.isOpen_image_conf V.isOpen hF.diff hF.inj
  have hL : IsCompact (F '' tsupport φ) := hφc.image_of_continuousOn (hF.diff.continuousOn.mono hφU)
  obtain ⟨δ, hδ, hδ'⟩ := hL.exists_cthickening_subset_open hO (image_mono hφU)
  set K := cthickening (δ / 2) (F '' tsupport φ) with hKdef
  set s := thickening δ (F '' tsupport φ) with hsdef
  have hKc : IsCompact K := hL.cthickening
  have hKs : K ⊆ s := cthickening_subset_thickening' hδ (by linarith) _
  have hsO : s ⊆ F '' points V := (thickening_subset_cthickening _ _).trans hδ'
  have hs : IsOpen s := isOpen_thickening
  have inv0 : ∀ {f : ℂ → ℂ}, Conf f V U → DifferentiableOn ℂ (invFunOn f (points V)) (f '' points V) := by
    rintro f hf _ ⟨z, hz, rfl⟩
    exact (QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn V.isOpen hf.diff hf.inj hz).differentiableAt.differentiableWithinAt
  have hcK := fun K' hK' h' => (tendstoLocallyUniformlyOn_iff_forall_isCompact V.isOpen).1 hc K' hK' h'
  -- the inverse maps
  set G := invFunOn F (points V) with hGdef
  have hGF : ∀ z ∈ points V, G (F z) = z := fun z hz => hF.inj.leftInvOn_invFunOn hz
  have hGc : ContinuousOn G (F '' points V) := (inv0 hF).continuousOn
  set M := G '' cthickening δ (F '' tsupport φ) with hM
  have hMc : IsCompact M := hL.cthickening.image_of_continuousOn (hGc.mono hδ')
  have hMU : M ⊆ points V := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hδ' hy
    rwa [hGF z hz]
  obtain ⟨r₀, hr₀, hr₀'⟩ := hMc.exists_cthickening_subset_open V.isOpen hMU
  have hback : ∀ r > 0, r ≤ r₀ → ∀ᶠ n in atTop, ∀ y ∈ s, y ∈ ψ n '' points V ∧ ‖invFunOn (ψ n) (points V) y - G y‖ ≤ r := by
    intro r hr hr'
    -- `F⁻¹ ∘ ψ_n` is close to the identity on the neighbourhood of `M`
    have hNc : IsCompact (cthickening r₀ M) := hMc.cthickening
    have hFN : IsCompact (F '' cthickening r₀ M) := hNc.image_of_continuousOn (hF.diff.continuousOn.mono hr₀')
    obtain ⟨d, hd, hd'⟩ := hFN.exists_cthickening_subset_open hO (image_mono hr₀')
    have huc : UniformContinuousOn G (cthickening d (F '' cthickening r₀ M)) := hFN.cthickening.uniformContinuousOn_of_continuous (hGc.mono hd')
    obtain ⟨e, he, he'⟩ := Metric.uniformContinuousOn_iff.1 huc (r / 5) (by linarith)
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hcK _ hr₀' hNc) (min d e) (lt_min hd he)] with n hn y hy
    have hy1 : y ∈ cthickening δ (F '' tsupport φ) := thickening_subset_cthickening _ _ hy
    have hy2 : G y ∈ M := mem_image_of_mem _ hy1
    have hFy : F (G y) = y := by obtain ⟨z, hz, rfl⟩ := hsO hy; rw [hGF z hz]
    have hb : closedBall (G y) r ⊆ cthickening r₀ M := fun z hz => mem_cthickening_of_dist_le _ _ _ _ hy2 ((mem_closedBall.1 hz).trans hr')
    have hmem : ∀ z ∈ closedBall (G y) r, ψ n z ∈ cthickening d (F '' cthickening r₀ M) := fun z hz =>
      mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem _ (hb hz)) (by rw [dist_comm]; exact (hn z (hb hz)).le.trans (min_le_left _ _))
    obtain ⟨z, hz, ez⟩ := S11C3.exists_preimage (ψ := fun z => G (ψ n z)) hr (δ := r / 5) (by linarith)
      ((inv0 hF).comp ((hψ n).diff.mono (hb.trans hr₀')) fun z hz => hd' (hmem z hz)) fun z hz => by
        have h1 := he' _ (hmem z hz) _ (self_subset_cthickening _ (mem_image_of_mem F (hb hz)))
          (by rw [dist_comm]; exact (hn z (hb hz)).trans_le (min_le_right _ _))
        rw [hGF z (hr₀' (hb hz)), dist_eq_norm] at h1
        exact h1.le
    have hzU := hr₀' (hb hz)
    have e1 : ψ n z = y := by
      obtain ⟨w, hw, ew⟩ := hd' (hmem z hz)
      have : G (ψ n z) = G y := ez
      rw [← ew, hGF w hw] at this
      rw [← ew, this, hFy]
    refine ⟨⟨z, hzU, e1⟩, ?_⟩
    rw [← dist_eq_norm]
    nth_rw 1 [← e1]
    rw [(hψ n).inj.leftInvOn_invFunOn hzU]
    exact hz
  have hsub : ∀ᶠ n in atTop, s ⊆ ψ n '' points V := (hback r₀ hr₀ le_rfl).mono fun n hn y hy => (hn y hy).1
  have hsupp : ∀ᶠ n in atTop, ∀ x ∉ K, P n φ x = 0 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hcK _ hφU hφc) (δ / 2) (by linarith)] with n hn x hx
    rw [hP]
    by_cases hx' : x ∈ ψ n '' points V
    · rw [indicator_of_mem hx']
      obtain ⟨z, hz, rfl⟩ := hx'
      rw [(hψ n).inj.leftInvOn_invFunOn hz]
      have : z ∉ tsupport φ := fun hz' => hx (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem _ hz') (by rw [dist_comm]; exact (hn z hz').le))
      rw [image_eq_zero_of_notMem_tsupport this, mul_zero]
    · exact indicator_of_notMem hx' _
  have hsupp₀ : ∀ x ∉ K, P₀ φ x = 0 := by
    intro x hx
    rw [hP₀]
    by_cases hx' : x ∈ F '' points V
    · rw [indicator_of_mem hx']
      obtain ⟨z, hz, rfl⟩ := hx'
      rw [hGF z hz]
      have : z ∉ tsupport φ := fun hz' => hx (self_subset_cthickening _ (mem_image_of_mem _ hz'))
      rw [image_eq_zero_of_notMem_tsupport this, mul_zero]
    · exact indicator_of_notMem hx' _
  have hgd : ∀ᶠ n in atTop, DifferentiableOn ℂ (invFunOn (ψ n) (points V)) s := hsub.mono fun n hn => (inv0 (hψ n)).mono hn
  have hgc : TendstoLocallyUniformlyOn (fun n => invFunOn (ψ n) (points V)) G atTop s := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn (Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_)
    filter_upwards [hback (min (ε / 2) r₀) (lt_min (by linarith) hr₀) (min_le_right _ _)] with n hn y hy
    rw [dist_comm, dist_eq_norm]
    exact ((hn y hy).2.trans (min_le_left _ _)).trans_lt (by linarith)
  have hu : ∀ k, UConv (fun n => ⇑(P n φ)) (⇑(P₀ φ)) s k := fun k => by
    refine uconv_congr hs (S13K.uconv_push hs hgd hgc φ.contDiff k) ?_ fun y hy => by rw [hP₀, indicator_of_mem (hsO hy)]
    filter_upwards [hsub] with n hn y hy
    simp only [hP]; rw [indicator_of_mem (hn hy)]
  have hz : ∀ {g : ℂ → ℝ}, (∀ x ∉ K, g x = 0) → ∀ k : ℕ, ∀ x ∉ K, iteratedFDeriv ℝ k g x = 0 := by
    intro g hg k x hx
    have he : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) := Filter.eventuallyEq_of_mem (hKc.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hg y hy
    rw [(he.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_zero]
    rfl
  refine P290.pair_tendsto hKc (hKs.trans (hsO.trans hF.maps.image_subset)) hh hsupp hsupp₀ fun k => ?_
  have hk := hu k K hKc hKs
  rw [Metric.tendstoUniformly_iff]
  rw [Metric.tendstoUniformlyOn_iff] at hk
  intro ε hε
  filter_upwards [hk ε hε, hsupp] with n hn hn' x
  by_cases hx : x ∈ K
  · exact hn x hx
  · rw [hz hsupp₀ k x hx, hz hn' k x hx, dist_self]
    exact hε

end CriticalFK.P850
