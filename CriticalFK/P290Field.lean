import MoT.S11C3A
import CriticalFK.S41DefsLaws

/-! P290, 7: `h_n → h` as distributions, `ψ_n → ψ` locally uniformly on `ℍ`, `γ_n → γ` give `h_n ∘ ψ_n + Q log |ψ_n'| → h ∘ ψ + Q log |ψ'|`. -/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology Function MeasureTheory IGBlueprint MoT
open SupercriticalConformalCovariance.GM24
open scoped ContDiff Distributions Classical

namespace CriticalFK.P290

/-- Converging distributions at converging tests (Banach-Steinhaus). -/
theorem pair_tendsto {U : Window} {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U) {h : ℕ → Fld U} {h₀ : Fld U}
    (hh : ∀ φ : Test U, Tendsto (fun n => h n φ) atTop (𝓝 (h₀ φ))) {G : ℕ → Test U} {G₀ : Test U}
    (hs : ∀ᶠ n in atTop, ∀ x ∉ K, G n x = 0) (hs₀ : ∀ x ∉ K, G₀ x = 0)
    (hc : ∀ k : ℕ, TendstoUniformly (fun n => iteratedFDeriv ℝ k (G n)) (iteratedFDeriv ℝ k G₀) atTop) :
    Tendsto (fun n => h n (G n)) atTop (𝓝 (h₀ G₀)) := by
  let K' : TopologicalSpace.Compacts ℂ := ⟨K, hK⟩
  let toK : (g : Test U) → (∀ x ∉ K, g x = 0) → 𝓓^{⊤}_{K'}(ℂ, ℝ) := fun g hg =>
    { toFun := g, contDiff' := g.contDiff, zero_on_compl' := fun x hx => hg x hx }
  let G' : ℕ → 𝓓^{⊤}_{K'}(ℂ, ℝ) := fun n => if h : ∀ x ∉ K, G n x = 0 then toK (G n) h else 0
  have hG' : ∀ᶠ n in atTop, ⇑(G' n) = ⇑(G n) := by
    filter_upwards [hs] with n hn
    simp only [G', dite_eq_left hn]
    rfl
  have hK'U : (K' : Set ℂ) ⊆ (U : Set ℂ) := hKU
  let ι : 𝓓^{⊤}_{K'}(ℂ, ℝ) →L[ℝ] Test U := TestFunction.ofSupportedInCLM ℝ hK'U
  have hι : ∀ g : 𝓓^{⊤}_{K'}(ℂ, ℝ), ⇑(ι g) = ⇑g := fun g => rfl
  have hlim : Tendsto G' atTop (𝓝 (toK G₀ hs₀)) := by
    refine tendsto_supportedIn_of_uniform fun i => ?_
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.1 (hc i) ε hε, hG'] with n hn hn' x
    rw [hn']
    exact hn x
  let T : ℕ → 𝓓^{⊤}_{K'}(ℂ, ℝ) →L[ℝ] ℝ := fun n => (h n).comp ι
  have hT : ∀ g, Tendsto (fun n => T n g) atTop (𝓝 (h₀ (ι g))) := fun g => hh _
  have heq : UniformEquicontinuous ((↑) ∘ T) := (norm_withSeminorms ℝ ℝ).banach_steinhaus fun k g => (hT g).norm.bddAbove_range
  have h1 : Tendsto (fun n => T n (G' n)) atTop (𝓝 (h₀ (ι (toK G₀ hs₀)))) := by
    have h2 := hT (toK G₀ hs₀)
    rw [Metric.tendsto_atTop] at h2 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h2 (ε / 2) (by linarith)
    have h3 := hlim.eventually (Metric.equicontinuousAt_iff_right.1 (heq.equicontinuous (toK G₀ hs₀)) (ε / 2) (by linarith))
    obtain ⟨M, hM⟩ := eventually_atTop.1 h3
    refine ⟨max N M, fun n hn => ?_⟩
    have a := hN n (le_of_max_le_left hn)
    have b := hM n (le_of_max_le_right hn) n
    simp only [Function.comp_apply] at b
    calc _ ≤ dist (T n (G' n)) (T n (toK G₀ hs₀)) + dist (T n (toK G₀ hs₀)) (h₀ (ι (toK G₀ hs₀))) := dist_triangle _ _ _
      _ < ε := by rw [dist_comm (T n (G' n))]; linarith
  have e₀ : ι (toK G₀ hs₀) = G₀ := by ext x; rfl
  rw [e₀] at h1
  refine h1.congr' ?_
  filter_upwards [hG'] with n hn
  refine congrArg (h n) ?_
  ext x
  exact congrFun hn x

/-- **The field in converging charts**, field, parameter and chart moving together. -/
theorem chg_tendsto {γ : ℕ → ℝ} {γ₀ : ℝ} (hγ : Tendsto (fun n => Q (γ n)) atTop (𝓝 (Q γ₀))) {ψ : ℕ → ℂ → ℂ} {F : ℂ → ℂ}
    (hψ : ∀ n, Conf (ψ n) hWin hWin) (hF : Conf F hWin hWin) (hc : TendstoLocallyUniformlyOn ψ F atTop (points hWin))
    {h : ℕ → HField} {h₀ : HField} (hh : ∀ φ : HTest, Tendsto (fun n => h n φ) atTop (𝓝 (h₀ φ))) (φ : HTest) :
    Tendsto (fun n => chg (γ n) hWin (ψ n) (h n) φ) atTop (𝓝 (chg γ₀ hWin F h₀ φ)) := by
  choose P hP _ hPf using fun n => Lib.PlaneTurn.pullAdd_formula_with_testValues (hψ n).diff (hψ n).inj (hψ n).maps
  obtain ⟨P₀, hP₀, -, hPf₀⟩ := Lib.PlaneTurn.pullAdd_formula_with_testValues hF.diff hF.inj hF.maps
  have e : ∀ n, chg (γ n) hWin (ψ n) (h n) φ = h n (P n φ) + ∫ z, corr (γ n) (ψ n) z * φ z := fun n => hPf n _ ((hψ n).corr_cont _) _ φ
  have e₀ : chg γ₀ hWin F h₀ φ = h₀ (P₀ φ) + ∫ z, corr γ₀ F z * φ z := hPf₀ _ (hF.corr_cont _) _ φ
  rw [e₀, funext e]
  have hpair : Tendsto (fun n => ∫ z, corr (γ n) (ψ n) z * φ z) atTop (𝓝 (∫ z, corr γ₀ F z * φ z)) := by
    have := Lib.N29_7Fin.pair_tendsto hWin.isOpen (fun n => (hψ n).corr_cont 2) (S13K.corr_converge 2 hψ hF hc) (φ := asTest ⊤ φ)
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
  have hφU : tsupport φ ⊆ points hWin := φ.tsupport_subset
  have hO : IsOpen (F '' points hWin) := SmallGammaGeodesics.CC.isOpen_image_conf hWin.isOpen hF.diff hF.inj
  have hL : IsCompact (F '' tsupport φ) := hφc.image_of_continuousOn (hF.diff.continuousOn.mono hφU)
  obtain ⟨δ, hδ, hδ'⟩ := hL.exists_cthickening_subset_open hO (image_mono hφU)
  set K := cthickening (δ / 2) (F '' tsupport φ) with hKdef
  set s := thickening δ (F '' tsupport φ) with hsdef
  have hKc : IsCompact K := hL.cthickening
  have hKs : K ⊆ s := cthickening_subset_thickening' hδ (by linarith) _
  have hsO : s ⊆ F '' points hWin := (thickening_subset_cthickening _ _).trans hδ'
  have hs : IsOpen s := isOpen_thickening
  have inv0 : ∀ {f : ℂ → ℂ}, Conf f hWin hWin → DifferentiableOn ℂ (invFunOn f (points hWin)) (f '' points hWin) := by
    rintro f hf _ ⟨z, hz, rfl⟩
    exact (QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn hWin.isOpen hf.diff hf.inj hz).differentiableAt.differentiableWithinAt
  have hcK := fun K' hK' h' => (tendstoLocallyUniformlyOn_iff_forall_isCompact hWin.isOpen).1 hc K' hK' h'
  -- the inverse maps
  set G := invFunOn F (points hWin) with hGdef
  have hGF : ∀ z ∈ points hWin, G (F z) = z := fun z hz => hF.inj.leftInvOn_invFunOn hz
  have hGc : ContinuousOn G (F '' points hWin) := (inv0 hF).continuousOn
  set M := G '' cthickening δ (F '' tsupport φ) with hM
  have hMc : IsCompact M := hL.cthickening.image_of_continuousOn (hGc.mono hδ')
  have hMU : M ⊆ points hWin := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hδ' hy
    rwa [hGF z hz]
  obtain ⟨r₀, hr₀, hr₀'⟩ := hMc.exists_cthickening_subset_open hWin.isOpen hMU
  have hback : ∀ r > 0, r ≤ r₀ → ∀ᶠ n in atTop, ∀ y ∈ s, y ∈ ψ n '' points hWin ∧ ‖invFunOn (ψ n) (points hWin) y - G y‖ ≤ r := by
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
  have hsub : ∀ᶠ n in atTop, s ⊆ ψ n '' points hWin := (hback r₀ hr₀ le_rfl).mono fun n hn y hy => (hn y hy).1
  have hsupp : ∀ᶠ n in atTop, ∀ x ∉ K, P n φ x = 0 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hcK _ hφU hφc) (δ / 2) (by linarith)] with n hn x hx
    rw [hP]
    by_cases hx' : x ∈ ψ n '' points hWin
    · rw [indicator_of_mem hx']
      obtain ⟨z, hz, rfl⟩ := hx'
      rw [(hψ n).inj.leftInvOn_invFunOn hz]
      have : z ∉ tsupport φ := fun hz' => hx (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem _ hz') (by rw [dist_comm]; exact (hn z hz').le))
      rw [image_eq_zero_of_notMem_tsupport this, mul_zero]
    · exact indicator_of_notMem hx' _
  have hsupp₀ : ∀ x ∉ K, P₀ φ x = 0 := by
    intro x hx
    rw [hP₀]
    by_cases hx' : x ∈ F '' points hWin
    · rw [indicator_of_mem hx']
      obtain ⟨z, hz, rfl⟩ := hx'
      rw [hGF z hz]
      have : z ∉ tsupport φ := fun hz' => hx (self_subset_cthickening _ (mem_image_of_mem _ hz'))
      rw [image_eq_zero_of_notMem_tsupport this, mul_zero]
    · exact indicator_of_notMem hx' _
  have hgd : ∀ᶠ n in atTop, DifferentiableOn ℂ (invFunOn (ψ n) (points hWin)) s := hsub.mono fun n hn => (inv0 (hψ n)).mono hn
  have hgc : TendstoLocallyUniformlyOn (fun n => invFunOn (ψ n) (points hWin)) G atTop s := by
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
  refine pair_tendsto hKc (hKs.trans (hsO.trans hF.maps.image_subset)) hh hsupp hsupp₀ fun k => ?_
  have hk := hu k K hKc hKs
  rw [Metric.tendstoUniformly_iff]
  rw [Metric.tendstoUniformlyOn_iff] at hk
  intro ε hε
  filter_upwards [hk ε hε, hsupp] with n hn hn' x
  by_cases hx : x ∈ K
  · exact hn x hx
  · rw [hz hsupp₀ k x hx, hz hn' k x hx, dist_self]
    exact hε

end CriticalFK.P290
