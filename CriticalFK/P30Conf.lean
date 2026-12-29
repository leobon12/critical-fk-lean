import CriticalFK.P30Chart
import CriticalFK.P30Scale
import QuantumZipper.Proofs.Analysis.Pushforward
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-! P30: a holomorphic injective map is a chart in the sense of `P30Chart`; conformal invariance of
extremal length for conformal bijections of open sets. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P30
open CriticalFK.S15

theorem isOpen_image_holo {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hi : InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have hs : HasStrictDerivAt f (deriv f z) z :=
    (hf.analyticAt (hU.mem_nhds hz)).hasStrictDerivAt
  rw [← hs.map_nhds_eq (QuantumZipper.CA.deriv_ne_zero_of_injOn hU hf hi hz)]
  exact image_mem_map (hU.mem_nhds hz)

theorem continuousOn_inv_holo {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hi : InjOn f U) :
    ContinuousOn (Function.invFunOn f U) (f '' U) := by
  rw [continuousOn_open_iff (isOpen_image_holo hU hf hi)]
  intro W hW
  have : f '' U ∩ Function.invFunOn f U ⁻¹' W = f '' (U ∩ W) := by
    ext y; constructor
    · rintro ⟨⟨z, hz, rfl⟩, h⟩
      rw [mem_preimage, hi.leftInvOn_invFunOn hz] at h; exact ⟨z, ⟨hz, h⟩, rfl⟩
    · rintro ⟨z, ⟨hz, h⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, by rwa [mem_preimage, hi.leftInvOn_invFunOn hz]⟩
  rw [this]
  exact isOpen_image_holo (hU.inter hW) (hf.mono inter_subset_left) (hi.mono inter_subset_left)

/-- The derivative is locally almost a similarity. -/
theorem locSim_of_hasStrictDerivAt {f : ℂ → ℂ} {z a : ℂ} (h : HasStrictDerivAt f a z)
    (ha : a ≠ 0) {K : ℝ} (hK : 1 < K) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (z, z), dist (f p.1) (f p.2) ≤ K * ‖a‖ * dist p.1 p.2 ∧
      ‖a‖ * dist p.1 p.2 ≤ K * dist (f p.1) (f p.2) := by
  have hK0 : 0 < K := one_pos.trans hK
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hε : 0 < ‖a‖ * (1 - 1 / K) := mul_pos ha' (sub_pos.2 ((div_lt_one hK0).2 hK))
  filter_upwards [h.isLittleO.def hε] with p hp
  have e : (ContinuousLinearMap.toSpanSingleton ℂ a) (p.1 - p.2) = (p.1 - p.2) * a := by simp
  rw [e] at hp
  rw [dist_eq_norm, dist_eq_norm]
  have h1 : ‖(p.1 - p.2) * a‖ = ‖a‖ * ‖p.1 - p.2‖ := by rw [norm_mul, mul_comm]
  have h2 := norm_sub_norm_le (f p.1 - f p.2) ((p.1 - p.2) * a)
  have h3 := norm_sub_norm_le ((p.1 - p.2) * a) (f p.1 - f p.2)
  rw [norm_sub_rev ((p.1 - p.2) * a)] at h3
  have hn : 0 ≤ ‖p.1 - p.2‖ := norm_nonneg _
  have hc : 0 ≤ ‖a‖ * ‖p.1 - p.2‖ := by positivity
  have hq : 2 - 1 / K ≤ K := by
    have : 0 ≤ (K - 1) ^ 2 / K := by positivity
    have e2 : (K - 1) ^ 2 / K = K - 2 + 1 / K := by field_simp; ring
    linarith
  constructor
  · calc ‖f p.1 - f p.2‖ ≤ (2 - 1 / K) * (‖a‖ * ‖p.1 - p.2‖) := by rw [h1] at h2; linarith
      _ ≤ K * (‖a‖ * ‖p.1 - p.2‖) := by gcongr
      _ = _ := by ring
  · have h4 : 1 / K * (‖a‖ * ‖p.1 - p.2‖) ≤ ‖f p.1 - f p.2‖ := by rw [h1] at h3; linarith
    calc ‖a‖ * ‖p.1 - p.2‖ = K * (1 / K * (‖a‖ * ‖p.1 - p.2‖)) := by field_simp
      _ ≤ _ := by gcongr

theorem locSim_holo {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hi : InjOn f U) : LocSim f U (fun z => ‖deriv f z‖₊) := by
  intro z hz
  have h0 := QuantumZipper.CA.deriv_ne_zero_of_injOn hU hf hi hz
  have hA := hf.analyticAt (hU.mem_nhds hz)
  refine ⟨nnnorm_pos.2 h0, fun K hK => ?_⟩
  have hK' : (1 : ℝ) < K := by exact_mod_cast hK
  have h1 := locSim_of_hasStrictDerivAt hA.hasStrictDerivAt h0 hK'
  have hpos : 0 < ‖deriv f z‖ := norm_pos_iff.2 h0
  have hc : ContinuousAt (fun w => ‖deriv f w‖) z := hA.deriv.continuousAt.norm
  have h2 : ∀ᶠ w in 𝓝 z, ‖deriv f w‖ < K * ‖deriv f z‖ :=
    hc.eventually_lt continuousAt_const (by nlinarith)
  have h3 : ∀ᶠ w in 𝓝 z, ‖deriv f z‖ < K * ‖deriv f w‖ :=
    continuousAt_const.eventually_lt (hc.const_mul _) (by nlinarith)
  obtain ⟨r₁, hr₁, h5⟩ := Metric.eventually_nhds_iff_ball.1 h1
  obtain ⟨r₂, hr₂, h4⟩ := Metric.eventually_nhds_iff_ball.1 (h2.and h3)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun a ha b hb => ?_, fun a ha => ?_⟩
  · have := h5 (a, b) (by
      rw [← ball_prod_same]
      exact ⟨Metric.ball_subset_ball (min_le_left _ _) ha.1,
        Metric.ball_subset_ball (min_le_left _ _) hb.1⟩)
    simpa using this
  · have := h4 a (Metric.ball_subset_ball (min_le_right _ _) ha.1)
    exact ⟨by exact_mod_cast this.1.le, by exact_mod_cast this.2.le⟩

/-- **The chart of a conformal bijection.** -/
def holoChart {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hi : InjOn f U) : ConfChart (volume : Measure ℂ) (volume : Measure ℂ) U (f '' U) := by
  classical
  have hfm : Measurable (U.piecewise f fun _ => 0) :=
    hf.continuousOn.measurable_piecewise continuousOn_const hU.measurableSet
  have hV := isOpen_image_holo hU hf hi
  have hlam : Measurable fun z => ‖deriv f z‖₊ := (measurable_deriv f).nnnorm
  have him : ∀ E ⊆ U, U.piecewise f (fun _ => 0) '' E = f '' E := fun E hE =>
    image_congr fun z hz => piecewise_eq_of_mem _ _ _ (hE hz)
  exact
  { g := U.piecewise f fun _ => 0
    h := (f '' U).piecewise (Function.invFunOn f U) fun _ => 0
    lam := fun z => (‖deriv f z‖₊ : ℝ≥0∞)
    hg := hfm
    hh := (continuousOn_inv_holo hU hf hi).measurable_piecewise continuousOn_const
      hV.measurableSet
    hlam := hlam.coe_nnreal_ennreal
    hS := hU.measurableSet
    hT := hV.measurableSet
    gmem := fun x hx => by rw [piecewise_eq_of_mem _ _ _ hx]; exact ⟨x, hx, rfl⟩
    hmem := by
      rintro _ ⟨x, hx, rfl⟩
      rw [piecewise_eq_of_mem _ _ _ (mem_image_of_mem f hx), hi.leftInvOn_invFunOn hx]; exact hx
    hgx := fun x hx => by
      rw [piecewise_eq_of_mem _ _ _ hx, piecewise_eq_of_mem _ _ _ (mem_image_of_mem f hx),
        hi.leftInvOn_invFunOn hx]
    ghy := by
      rintro _ ⟨x, hx, rfl⟩
      rw [piecewise_eq_of_mem (f '' U) _ _ (mem_image_of_mem f hx), hi.leftInvOn_invFunOn hx,
        piecewise_eq_of_mem _ _ _ hx]
    pos := fun x hx => by
      simpa using QuantumZipper.CA.deriv_ne_zero_of_injOn hU hf hi hx
    fin := fun x _ => ENNReal.coe_ne_top
    len := fun F hF => by
      have hL : LocSim (U.piecewise f fun _ => 0) U (fun z => ‖deriv f z‖₊) := by
        intro z hz
        obtain ⟨h1, h2⟩ := locSim_holo hU hf hi z hz
        refine ⟨h1, fun K hK => ?_⟩
        obtain ⟨r, hr, h3, h4⟩ := h2 K hK
        refine ⟨r, hr, fun a ha b hb => ?_, h4⟩
        rw [piecewise_eq_of_mem _ _ _ ha.2, piecewise_eq_of_mem _ _ _ hb.2]
        exact h3 a ha b hb
      have := lintegral_hausdorff_image hfm hlam hU.measurableSet
        (fun a ha b hb e => hi ha hb (by
          rwa [piecewise_eq_of_mem _ _ _ ha, piecewise_eq_of_mem _ _ _ hb] at e))
        (fun E hE hEm => by
          rw [him E hE]
          exact hEm.image_of_continuousOn_injOn (hf.continuousOn.mono hE) (hi.mono hE)) hL hF
      rwa [him U Subset.rfl] at this
    area := fun F _ => by
      rw [QuantumZipper.lintegral_comp_holo hU hf hi
        (fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn hU hf hi hz) hU.measurableSet
        Subset.rfl]
      refine setLIntegral_congr_fun hU.measurableSet fun z hz => ?_
      simp only [piecewise_eq_of_mem _ _ _ hz]
      rw [mul_comm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]; rfl }

theorem holoChart_g {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hi : InjOn f U) {z : ℂ} (hz : z ∈ U) : (holoChart hU hf hi).g z = f z := by
  classical
  simp [holoChart, hz]

/-- Lebesgue measure on a nonempty open set admits a density. -/
theorem exists_density {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ ρ, AdmissibleDensity (volume.restrict U) ρ := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hU z hz
  refine ⟨(Metric.ball z r).indicator fun _ => 1, measurable_const.indicator measurableSet_ball, ?_⟩
  have : energy (volume.restrict U) ((Metric.ball z r).indicator fun _ => 1) =
      volume (Metric.ball z r) := by
    have h1 : ∀ x, ((Metric.ball z r).indicator (fun _ => (1 : ℝ≥0∞)) x) ^ 2 =
        (Metric.ball z r).indicator (fun _ => (1 : ℝ≥0∞)) x := fun x => by
      by_cases hx : x ∈ Metric.ball z r <;> simp [hx]
    simp only [energy, h1]
    rw [lintegral_indicator measurableSet_ball]
    simp [Measure.restrict_apply measurableSet_ball, inter_eq_left.2 hb]
  rw [this]
  exact ⟨Metric.measure_ball_pos _ _ hr, measure_ball_lt_top⟩

theorem exists_density_univ : ∃ ρ, AdmissibleDensity (volume : Measure ℂ) ρ := by
  simpa using exists_density isOpen_univ univ_nonempty

theorem conformal_open {U V : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hb : BijOn f U V) (Γ Δ : Set (Curve ℂ))
    (hΓ : ∀ γ ∈ Γ, ∀ t : Time, 0 < (t : ℝ) → (t : ℝ) < 1 → γ t ∈ U)
    (_hΔ : ∀ γ ∈ Δ, ∀ t : Time, 0 < (t : ℝ) → (t : ℝ) < 1 → γ t ∈ V)
    (hΓΔ : ∀ γ ∈ Γ, ∃ η ∈ Δ, ∀ t : Time, 0 < (t : ℝ) → (t : ℝ) < 1 → η t = f (γ t))
    (hΔΓ : ∀ η ∈ Δ, ∃ γ ∈ Γ, ∀ t : Time, 0 < (t : ℝ) → (t : ℝ) < 1 → η t = f (γ t)) :
    extremalLength volume Δ = extremalLength volume Γ := by
  refine (holoChart hU hf hb.injOn).extremalLength_eq exists_density_univ exists_density_univ
    (fun γ hγ => ?_) fun η hη => ?_
  · obtain ⟨η, h1, h2⟩ := hΓΔ γ hγ
    exact ⟨η, h1, fun t h3 h4 => ⟨hΓ γ hγ t h3 h4, by
      rw [holoChart_g hU hf hb.injOn (hΓ γ hγ t h3 h4), h2 t h3 h4]⟩⟩
  · obtain ⟨γ, h1, h2⟩ := hΔΓ η hη
    exact ⟨γ, h1, fun t h3 h4 => ⟨hΓ γ h1 t h3 h4, by
      rw [holoChart_g hU hf hb.injOn (hΓ γ h1 t h3 h4), h2 t h3 h4]⟩⟩

end CriticalFK.P30
