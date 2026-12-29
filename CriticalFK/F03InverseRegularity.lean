import CriticalFK.F03InverseExistence

noncomputable section
open Real MeasureTheory Filter Set Metric
open scoped Topology

namespace CriticalFK.F03

lemma inverse_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z⁻¹ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg] at hz ⊢
  refine ⟨?_, inv_ne_zero hz.2⟩
  rw [Complex.arg_inv, ite_eq_right hz.1]
  have h := Complex.neg_pi_lt_arg z
  intro he
  linarith

lemma slitSector_mem_nhds {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ slitSector ε) :
    slitSector ε ∈ 𝓝 z := by
  have ha := (Complex.continuousAt_arg (slitSector_subset_slitPlane hε hz)).abs
  filter_upwards [eventually_ne_nhds hz.1, ha.tendsto.eventually (gt_mem_nhds hz.2)]
    with w hw haw
  exact ⟨hw, haw⟩

lemma smallSector_mem_nhds {ε R : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ smallSector ε R) :
    smallSector ε R ∈ 𝓝 z :=
  inter_mem (slitSector_mem_nhds hε hz.1) (isOpen_ball.mem_nhds hz.2)

lemma logarithmicCenter_continuousAt {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (hL : Complex.log (1 / z) ≠ 0) : ContinuousAt logarithmicCenter z := by
  have hi : ContinuousAt (fun w : ℂ => 1 / w) z :=
    continuousAt_const.div continuousAt_id (Complex.slitPlane_ne_zero hz)
  have hl := hi.clog (by simpa only [one_div] using inverse_mem_slitPlane hz)
  exact (continuousAt_const.mul continuousAt_id).div (hl.pow 2) (pow_ne_zero 2 hL)

lemma deltaOfSigma_analyticAt {w : ℂ} (hw : w ∈ Complex.slitPlane)
    (hp : complexJplus w ≠ 0) : AnalyticAt ℂ deltaOfSigma w := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds hw,
    (complexJplus_hasDerivAt hw).continuousAt.eventually_ne hp] with v hv hpv
  exact (deltaOfSigma_hasDerivAt hv hpv).differentiableAt

lemma singularInverse_hasDerivAt_of_nhds {z : ℂ}
    (hz : z ∈ Complex.slitPlane) (hL : Complex.log (1 / z) ≠ 0)
    (hs : ∀ᶠ y in 𝓝 z, InverseRoot y (singularInverse y)) :
    HasDerivAt singularInverse (deriv deltaOfSigma (singularInverse z))⁻¹ z := by
  have hroot := hs.self_of_nhds
  let hd := (deltaOfSigma_analyticAt hroot.mem_slit hroot.plus_ne).hasStrictDerivAt
  let g := hd.localInverse deltaOfSigma (deriv deltaOfSigma (singularInverse z))
    (singularInverse z) hroot.deriv_ne
  have hg : HasDerivAt g (deriv deltaOfSigma (singularInverse z))⁻¹ z := by
    simpa only [hroot.map_eq] using (hd.to_localInverse hroot.deriv_ne).hasDerivAt
  have hgx : g z = singularInverse z := by
    have hh : (fun w => g (deltaOfSigma w)) =ᶠ[𝓝 (singularInverse z)] (fun w => w) :=
      hd.eventually_left_inverse hroot.deriv_ne
    simpa only [hroot.map_eq] using hh.eq_of_nhds
  have hright : ∀ᶠ y in 𝓝 z, deltaOfSigma (g y) = y := by
    rw [← hroot.map_eq]
    exact hd.eventually_right_inverse hroot.deriv_ne
  have hc := logarithmicCenter_continuousAt hz hL
  have hb : ∀ᶠ y in 𝓝 z,
      g y ∈ ball (logarithmicCenter y) (‖logarithmicCenter y‖ / 2) := by
    have hlt : dist (g z) (logarithmicCenter z) < ‖logarithmicCenter z‖ / 2 := by
      rw [hgx]
      exact hroot.mem_ball
    exact (hg.continuousAt.dist hc).eventually_lt (hc.norm.div_const 2) hlt
  apply hg.congr_of_eventuallyEq
  filter_upwards [hs, hb, hright] with y hy hby hry
  exact (hy.unique (g y) hby hry).symm

lemma singularInverse_eventually_hasDerivAt {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    ∀ᶠ z in sectorFilter ε,
      HasDerivAt singularInverse (deriv deltaOfSigma (singularInverse z))⁻¹ z := by
  obtain ⟨R, hR, hspec⟩ := sector_eventually_radius (singularInverse_eventually_spec hε hεπ)
  filter_upwards [smallSector_eventually ε hR, (radialLog_tendsto ε).eventually_gt_atTop 0]
    with z hz hL
  apply singularInverse_hasDerivAt_of_nhds (slitSector_subset_slitPlane hε hz.1)
  · intro he
    have hh := congrArg Complex.re he
    rw [log_reciprocal_re, Complex.zero_re] at hh
    exact hL.ne' hh
  · filter_upwards [smallSector_mem_nhds hε hz] with y hy
    exact hspec y hy

end CriticalFK.F03
