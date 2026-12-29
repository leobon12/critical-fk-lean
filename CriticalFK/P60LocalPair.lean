import CriticalFK.S01StatementsInterfaces
import MoT.S03F1
import IGBlueprint.Lib.N25_2Plane
import SmallGammaGeodesics.Upper.TransferPairing

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P60

def planeTest {U : Window} (φ : Test U) : PlaneTest :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩

theorem wholePlaneLaw_gff : LQGMetric.IsWholePlaneGFF id S01.wholePlaneLaw :=
  ((MoT.S03F1.gauss_circ_iff measurable_id).mp
    (MoT.S03F1.isGauss_id.mpr (MoT.S03F1.isGaussField_pin .plane
      MoT.S03F1.circ_pin.1))).1

theorem pin_sequence_converges {U V : Window} {P : Measure (Fld U)}
    (ρ : Test V) (hAC : S01.PinnedAC P V ρ)
    (τ : ℕ → Test V) {c : ℝ}
    (hmass : Tendsto (fun n => ∫ z : ℂ, τ n z) atTop (𝓝 c))
    (href : ∀ᵐ h ∂S01.wholePlaneLaw,
      ∃ a : ℝ, Tendsto (fun n => h (planeTest (τ n))) atTop (𝓝 a)) :
    ∀ᵐ h ∂P, ∃ a : ℝ,
      Tendsto (fun n => restrictField V h (τ n)) atTop (𝓝 a) := by
  let E : Set (Fld V) := {h | ∃ a : ℝ, Tendsto (fun n => h (τ n)) atTop (𝓝 a)}
  have hE : MeasurableSet E :=
    measurableSet_exists_tendsto (fun n => LQGMetric.measurable_distOn_apply (τ n))
  have hpin : Measurable (S01.pin ρ) :=
    Lib.N25_2.measurable_shiftMap.comp
      (measurable_id.prodMk (LQGMetric.measurable_distOn_apply ρ).neg)
  have hmap := hpin.comp (Lib.N2_3R.measurable_restrictField
    (show V ≤ (⊤ : Window) from le_top))
  have href' : ∀ᵐ h ∂S01.pinnedReference V ρ, h ∈ E := by
    apply (ae_map_iff hmap.aemeasurable hE).2
    filter_upwards [href] with h ⟨a, ha⟩
    refine ⟨a + (-(restrictField V h ρ)) * c, ?_⟩
    change Tendsto (fun n => S01.pin ρ (restrictField V h) (τ n)) atTop _
    have he : ∀ n, S01.pin ρ (restrictField V h) (τ n) =
        h (planeTest (τ n)) + (-(restrictField V h ρ)) * (∫ z : ℂ, τ n z) := by
      intro n
      rw [S01.pin, MoT.S03F1.shift_eval,
        Lib.N21_2Fin.restrict_eval le_top h (τ n) (planeTest (τ n)) rfl]
    simp_rw [he]
    exact ha.add (hmass.const_mul _)
  have hP := hAC.2.2.ae_le href'
  have hlocal := hpin.comp (Lib.N2_3R.measurable_restrictField hAC.1)
  have hP' := ae_of_ae_map hlocal.aemeasurable hP
  filter_upwards [hP'] with h ⟨a, ha⟩
  refine ⟨a + (restrictField V h ρ) * c, ?_⟩
  have he : ∀ n, restrictField V h (τ n) =
      S01.pin ρ (restrictField V h) (τ n) +
        (restrictField V h ρ) * (∫ z : ℂ, τ n z) := by
    intro n
    rw [S01.pin, MoT.S03F1.shift_eval]
    ring
  simp_rw [he]
  exact ha.add (hmass.const_mul _)

def localTest (U : Window) (φ : PlaneTest) : Test U :=
  if h : tsupport φ ⊆ points U then
    ⟨φ, φ.contDiff, φ.hasCompactSupport, h⟩ else 0

theorem localTest_eq {U : Window} {φ : PlaneTest} (h : tsupport φ ⊆ points U) :
    planeTest (localTest U φ) = φ := by
  ext z
  simp [localTest, h, planeTest]
  rfl

theorem bumpMeas_support {μ : Measure ℂ} [IsFiniteMeasure μ]
    {K : Set ℂ} (hK : μ Kᶜ = 0) {R : ℝ}
    (hR : μ (Metric.closedBall (0 : ℂ) R)ᶜ = 0) (n : ℕ) :
    tsupport (SmallGammaGeodesics.MeasPair.bumpMeas n μ R) ⊆
      Metric.cthickening ((2 : ℝ)⁻¹ ^ n) K := by
  apply closure_minimal _ Metric.isClosed_cthickening
  intro y hy
  by_contra h
  apply hy
  rw [SmallGammaGeodesics.MeasPair.bumpMeas_apply']
  apply integral_eq_zero_of_ae
  have hk : ∀ᵐ x ∂μ, x ∈ K := by
    rw [ae_iff]
    change μ Kᶜ = 0
    exact hK
  have hr : ∀ᵐ x ∂μ, x ∈ Metric.closedBall (0 : ℂ) R := by
    rw [ae_iff]
    change μ (Metric.closedBall (0 : ℂ) R)ᶜ = 0
    exact hR
  filter_upwards [hk, hr] with x hx hxr
  rw [SmallGammaGeodesics.MeasPair.ballRetract_of_norm_le
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hxr)]
  apply LQGMetric.CircleAvg.bumpTest_eq_zero_of_le
  have hn : y ∉ Metric.closedBall x ((2 : ℝ)⁻¹ ^ n) :=
    fun hy => h (Metric.closedBall_subset_cthickening hx _ hy)
  exact (not_le.mp hn).le

theorem pair_converges_on_patch {U V : Window} {P : Measure (Fld U)}
    (ρ : Test V) (hAC : S01.PinnedAC P V ρ)
    {μ : Measure ℂ} [IsFiniteMeasure μ] (hμ : GaussianLQG.IsRegular μ)
    {K : Set ℂ} (hK : IsCompact K) (hKV : K ⊆ points V) (hμK : μ Kᶜ = 0) :
    ∀ᵐ h ∂P, ∃ a : ℝ, Tendsto
      (fun n => restrictField V h
        (localTest V (SmallGammaGeodesics.MeasPair.bumpMeas n μ hμ.2.1.choose)))
      atTop (𝓝 a) := by
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open V.isOpen hKV
  let R := hμ.2.1.choose
  have hR : μ (Metric.closedBall (0 : ℂ) R)ᶜ = 0 := hμ.2.1.choose_spec
  have he : ∀ᶠ n : ℕ in atTop,
      planeTest (localTest V (SmallGammaGeodesics.MeasPair.bumpMeas n μ R)) =
        SmallGammaGeodesics.MeasPair.bumpMeas n μ R := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
    filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn
    apply localTest_eq
    exact (bumpMeas_support hμK hR n).trans
      ((Metric.cthickening_mono hn.le K).trans hδV)
  apply pin_sequence_converges ρ hAC _ (c := μ.real univ)
  · apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    have hfun := congrArg (fun φ : PlaneTest => ∫ z : ℂ, φ z) hn
    exact (hfun.trans (SmallGammaGeodesics.MeasPair.integral_bumpMeas n μ R)).symm
  · filter_upwards [SmallGammaGeodesics.MeasPair.ae_tendsto_measPairing_of_isWholePlaneGFF
      wholePlaneLaw_gff hμ] with h hh
    refine ⟨_, hh.congr' ?_⟩
    filter_upwards [he] with n hn
    rw [hn, SmallGammaGeodesics.MeasPair.pairing_bumpMeas n hR]
    rfl

end CriticalFK.P60
