import CriticalFK.P1370Disk
import CriticalFK.P1319Plan
import IGBlueprint.Lib.N4_1NoiseTransport
import IGBlueprint.Lib.N21_2PointTestCov

/-! P1370: the radial source of a side of a wall is the pull-back of the radial density of the
disk. The disk chart gives its mass and its energy; the pole is one point of the disk. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
namespace CriticalFK.P1370
open S10 P801 P205 P1180 P1246 P1319

/-- The plane points of a region, as a window. -/
def flatW {V : Region} (hV : IsOpen V) : Window := ⟨flat V, flat_open hV⟩

variable {f : SphereMap} {V : Region} {b : ℝ → ℝ} {a u : ℝ}

/-- The finite points of the disk, as a window. -/
def finW (hf : Extended f disc V) : Window := ⟨finDisc f, finDisc_open hf⟩

theorem coord_bij (hf : Extended f disc V) (hV : IsOpen V) :
    IsConformalBijection (coord f) (flatW hV : Set ℂ) (finW hf) :=
  ⟨coord_diff hf, fun _ hz => coord_mem hf hz, coord_inj hf,
    fun w hw => ⟨localCoord f w, local_mem hf hw, coord_local hf hw⟩⟩

/-- A function which lives at positive depth has its support in the region. -/
theorem support_in (hf : Extended f disc V) {r : ℝ} (hr : r < 1) {g : ℂ → ℝ}
    (hg : ∀ z, g z ≠ 0 → z ∈ flat V ∧ ‖coord f z‖ ≤ r) : tsupport g ⊆ flat V := by
  have hK : IsClosed (pt ⁻¹' ((fun w => f (pt w)) '' closedBall 0 r)) := by
    refine IsClosed.preimage OnePoint.continuous_coe (IsCompact.isClosed ?_)
    exact (isCompact_closedBall _ _).image_of_continuousOn
      ((chart_cont hf).mono (closedBall_subset_closedBall hr.le))
  refine (closure_minimal (fun z hz => ?_) hK).trans ?_
  · obtain ⟨h1, h2⟩ := hg z hz
    exact ⟨coord f z, mem_closedBall_zero_iff.2 h2, (coord_spec hf h1).2⟩
  · rintro z ⟨w, hw, hw'⟩
    show pt z ∈ V
    rw [← hw']
    exact disc_in hf ((mem_closedBall_zero_iff.1 hw).trans_lt hr)

/-- The pushed source is the radial density at the finite points. -/
theorem push_eq (hf : Extended f disc V) (hV : IsOpen V) (φ : Test (flatW hV))
    (hφ : ∀ z ∈ flat V, φ z = rad b (coord f z) * ‖deriv (coord f) z‖ ^ 2) {w : ℂ}
    (hw : w ∈ finDisc f) : confPushTest (coord_bij hf hV) φ w = rad b w := by
  have hinv : ∀ z ∈ flat V, Function.invFunOn (coord f) (flat V) (coord f z) = z := fun _ hz =>
    (coord_inj hf).leftInvOn_invFunOn hz
  obtain ⟨z, hz, rfl⟩ := (coord_bij hf hV).2.surjOn hw
  have hz' : z ∈ flat V := hz
  have hd := (SmallGammaGeodesics.CC.hasDerivAt_leftInv (flat_open hV) (coord_diff hf)
    (coord_inj hf) hinv ⟨z, hz', rfl⟩).deriv
  rw [hinv z hz'] at hd
  have hne : deriv (coord f) z ≠ 0 :=
    (SupercriticalConformalCovariance.ZBConformal.isConformalOnto (coord_bij hf hV)).deriv_ne z hz
  change (finDisc f).indicator (fun y => ‖deriv (Function.invFunOn (coord f) (flat V)) y‖ ^ 2 *
    φ (Function.invFunOn (coord f) (flat V) y)) (coord f z) = _
  rw [indicator_of_mem hw, hd, hinv z hz', hφ z hz', norm_inv]
  have : ‖deriv (coord f) z‖ ≠ 0 := norm_ne_zero_iff.2 hne
  field_simp

/-- The disk without its finite points is at most one point. -/
theorem fin_cases (hf : Extended f disc V) :
    ∃ w₀ : ℂ, w₀ ∉ finDisc f ∧ ball (0 : ℂ) 1 \ {w₀} = finDisc f := by
  by_cases h : ∃ w₀ : ℂ, ‖w₀‖ < 1 ∧ f (pt w₀) = pole
  · obtain ⟨w₀, h1, h2⟩ := h
    refine ⟨w₀, fun h => h.2 h2, ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩⟩
    · have hw1 := mem_ball_zero_iff.1 hw.1
      refine ⟨hw1, fun h3 => hw.2 ?_⟩
      exact OnePoint.coe_injective (hf.1.2.2.1.injOn
        (Lib.N74_1Full.mem_disc (mem_ball_zero_iff.2 hw1))
        (Lib.N74_1Full.mem_disc (mem_ball_zero_iff.2 h1)) (h3.trans h2.symm))
    · exact ⟨mem_ball_zero_iff.2 hw.1, fun h3 => hw.2 (by rw [mem_singleton_iff.1 h3]; exact h2)⟩
  · push Not at h
    refine ⟨1, fun h1 => by simpa using h1.1, ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩⟩
    · exact ⟨mem_ball_zero_iff.1 hw.1, h w (mem_ball_zero_iff.1 hw.1)⟩
    · exact ⟨mem_ball_zero_iff.2 hw.1, fun h3 => by
        have := hw.1; rw [mem_singleton_iff.1 h3] at this; simp at this⟩

theorem radial_chart (hf : Extended f disc V) (hV : IsOpen V) (hbm : Measurable b)
    (hb : ∀ x, 0 ≤ b x) (ha : 0 < a) (hau : a ≤ u) (hs : ∀ x, b x ≠ 0 → x ∈ Icc a u)
    (φ : Test (flatW hV))
    (hφ : ∀ z ∈ flat V, φ z = rad b (coord f z) * ‖deriv (coord f) z‖ ^ 2) :
    ∫ z, φ z = ∫ x, b x ∧ greenCov (flat V) φ φ ≤ u * (∫ z, φ z) ^ 2 := by
  obtain ⟨w₀, h0, hD⟩ := fin_cases hf
  have hc := coord_bij hf hV
  set χ := confPushTest hc φ with hχ
  have hsupp : tsupport χ ⊆ finDisc f := χ.tsupport_subset
  have hsub : finDisc f ⊆ ball 0 1 := hD ▸ sdiff_subset
  have hae : ⇑χ =ᵐ[volume] rad b := by
    filter_upwards [(countable_singleton w₀).ae_notMem volume] with w hw
    by_cases h : w ∈ finDisc f
    · exact push_eq hf hV φ hφ h
    · have h1 : ¬ ‖w‖ < 1 := fun h1 => h (hD ▸ ⟨mem_ball_zero_iff.2 h1, hw⟩)
      have h2 : b (-Real.log ‖w‖) = 0 := by
        by_contra h3
        linarith [Real.log_nonneg (not_lt.1 h1), (hs _ h3).1]
      rw [image_eq_zero_of_notMem_tsupport fun h' => h (hsupp h'), rad, h2, zero_div]
  have hmass : ∫ z, φ z = ∫ w, χ w := by
    have := SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest hc φ fun _ => 1
    simpa using this.symm
  refine ⟨by rw [hmass, integral_congr_ae hae, integral_rad], ?_⟩
  let χ' : LQGMetric.TestOn ⟨ball (0 : ℂ) 1, isOpen_ball⟩ :=
    ⟨χ, χ.contDiff, χ.hasCompactSupport, hsupp.trans hsub⟩
  have e1 : greenCov (finDisc f) χ χ = greenCov (flat V) φ φ :=
    Lib.N4_1.greenCov_subdomain_transport hc subset_rfl (flat_open hV) (finDisc_open hf)
      (coord_image hf) φ φ
  have e2 := Lib.N21_2.greenCov_remove_point (V := ball (0 : ℂ) 1) isOpen_ball w₀ χ χ
    (fun h => h0 (hsupp h)) fun h => h0 (hsupp h)
  rw [hD] at e2
  rw [← e1, ← e2, hmass]
  exact energy_disk hbm hb ha hau hs χ' hae

theorem Gap4_of : CriticalFK.P1319.Gap4 := by
  intro W s hW a u b ha hau hbs hb hsupp ν hν
  have hf := (sideChart_spec hW s).1
  have hV : IsOpen (W.side s) := by
    cases s
    · exact P205.isOpen_left W
    · exact P206.isOpen_right W
  have hp : points (sideWindow W s) = flat (W.side s) := P206.points_side W s
  have hs : ∀ x, b x ≠ 0 → x ∈ Icc a u := fun x hx => hsupp (subset_tsupport _ hx)
  have hin : ∀ z ∈ flat (W.side s), ν z = rad b (coord (sideChart W s) z) *
      ‖deriv (coord (sideChart W s)) z‖ ^ 2 := fun z hz => by
    rw [hν, source, ite_eq_left (hp ▸ hz), rad, depth]; ring
  have hsub : tsupport ν ⊆ flat (W.side s) := by
    refine support_in hf (r := Real.exp (-a)) (by simpa using ha) fun z hz => ?_
    have hz1 : z ∈ flat (W.side s) := by
      by_contra h
      exact hz (by rw [hν, source, ite_eq_right (hp ▸ h)])
    refine ⟨hz1, ?_⟩
    have h1 : b (-Real.log ‖coord (sideChart W s) z‖) ≠ 0 := fun h => hz (by
      rw [hin z hz1, rad, h, zero_div, zero_mul])
    rcases (norm_nonneg (coord (sideChart W s) z)).eq_or_lt with h | h
    · rw [← h]; exact (Real.exp_pos _).le
    · rw [← Real.log_le_iff_le_exp h]; linarith [(hs _ h1).1]
  let φ : Test (flatW hV) := ⟨ν, ν.contDiff, ν.hasCompactSupport, hsub⟩
  have := radial_chart hf hV hbs.continuous.measurable hb ha hau hs φ hin
  rw [hp]
  exact this

#print axioms Gap4_of
end CriticalFK.P1370
