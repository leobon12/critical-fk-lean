import CriticalFK.P206SleeveCharts
import CriticalFK.P206LiftLocal
import CriticalFK.P204SlitMean

/-! Fixed-domain boundary rigidity for Gaussian lifts. All chart choices
are fixed before the almost-everywhere statements; this file makes no
unjustified assertion about measurable families of selected charts. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P206
open S10 P205 Lib N79_1Cmn IGBlueprint.QMarkov

theorem transported_as_pull {f : SphereMap} {V : Region}
    (hf : Extended f disc V) {W : Window} (hW : points W = flat V)
    (U : Window) (θ : ℝ) (n : ℕ) (ψ : ℝ → ℝ) :
    transportedSleeve U f θ n ψ =
      asTest U (pull W (coord f) (fun z => sleeveDensity n ψ (cis (-θ) * z))) := by
  dsimp only [transportedSleeve]
  apply congrArg (asTest U)
  funext z
  rw [image_disc hf]
  unfold pull
  by_cases hz : pt z ∈ V
  · have hzW : z ∈ points W := by rw [hW]; exact hz
    rw [indicator_of_mem hzW, ite_eq_left hz]
  · have hzW : z ∉ points W := by rw [hW]; exact hz
    rw [indicator_of_notMem hzW, ite_eq_right hz]

theorem chart_of_full_domain {f : SphereMap} {V : Region}
    (hf : Extended f disc V) {W : Window} (hW : points W = flat V)
    (hWa : LQGMetric.ZBAdmissible W) : Chart W (coord f) := by
  obtain ⟨r, hr, hr1, hfin⟩ := exists_collar hf
  apply chart_of_collar hf hWa (by rw [hW]) hr hr1
  intro z hz hz'
  have h := hfin z hz hz'
  exact ⟨⟨hz', h⟩, by rw [hW]; exact local_mem hf ⟨hz', h⟩⟩

/-- A fixed sphere chart can be tested against a full-plane lift with the
prescribed Gaussian restriction, even when the chart contains infinity. -/
theorem gaussian_transported_trace {f : SphereMap} {V : Region}
    (hf : Extended f disc V) {W : Window} (hW : points W = flat V)
    (hWa : LQGMetric.ZBAdmissible W) {c : ℂ → ℝ}
    (hcl : LocallyIntegrableOn c (points W))
    (ν : Measure PlaneField)
    (hν : ν.map (restrictField W) = gffLaw W c)
    (θ : ℝ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ) :
    ∀ᵐ h ∂ν, Tendsto (fun n => h (transportedSleeve ⊤ f θ n ψ) -
      ∫ z, c z * transportedSleeve ⊤ f θ n ψ z) atTop (𝓝 0) := by
  let χ := fun n z => pull W (coord f) (fun w => sleeveDensity n ψ (cis (-θ) * w)) z
  have hc := chart_of_full_domain hf hW hWa
  have ht := gaussian_sleeve_trace (chart_rotate hc (-θ)) hcl hψ
  simp only [pull_rotate hc.diff] at ht
  rw [← hν] at ht
  have ht' := ae_of_ae_map (N25_2.measurable_restrictField le_top).aemeasurable ht
  filter_upwards [ht'] with h hh
  apply hh.congr'
  have hgood := sleeve_good_tests (chart_rotate hc (-θ)) hψ
  simp only [pull_rotate hc.diff] at hgood
  filter_upwards [hgood] with n hn
  have hco : ⇑(asTest W (χ n)) = χ n := asTest_coe hn.1 hn.2.1 hn.2.2
  have htop : ⇑(transportedSleeve ⊤ f θ n ψ) = χ n := by
    rw [transported_as_pull hf hW]
    exact asTest_coe hn.1 hn.2.1 (hn.2.2.trans le_top)
  have he : asTest ⊤ (asTest W (χ n)) = transportedSleeve ⊤ f θ n ψ := by
    ext z
    rw [N2_3.coe_asTest (asTest W (χ n))
      ((asTest W (χ n)).tsupport_subset.trans le_top), hco, htop]
  change restrictField W h (asTest W (χ n)) - ∫ z, c z * χ n z = _
  rw [N2_3R.restrictField_apply le_top, he, htop]

/-- If two full-plane lifts have equal quotient fields and identical
Gaussian slit marginals, every coupling of them is concentrated on the
diagonal. Boundary averages rule out a nonzero constant difference. -/
theorem gaussian_lift_rigidity {f : SphereMap} {V : Region}
    (hf : Extended f disc V) {W : Window} (hW : points W = flat V)
    (hWa : LQGMetric.ZBAdmissible W) {c : ℂ → ℝ}
    (hcl : LocallyIntegrableOn c (points W))
    (μ : Measure (PlaneField × PlaneField))
    (hleft : (μ.map Prod.fst).map (restrictField W) = gffLaw W c)
    (hright : (μ.map Prod.snd).map (restrictField W) = gffLaw W c)
    (hquot : ∀ᵐ x ∂μ, reduceField commonPeriod x.1 = reduceField commonPeriod x.2) :
    ∀ᵐ x ∂μ, x.1 = x.2 := by
  obtain ⟨ψ, hψ, hm⟩ := exists_angular
  have hl := ae_of_ae_map measurable_fst.aemeasurable
    (gaussian_transported_trace hf hW hWa hcl _ hleft 0 hψ)
  have hr := ae_of_ae_map measurable_snd.aemeasurable
    (gaussian_transported_trace hf hW hWa hcl _ hright 0 hψ)
  filter_upwards [hl, hr, hquot] with x hx hy hq
  obtain ⟨j, hj⟩ := N21_2Fin.reduce_eq_iff.mp hq
  have ht := hy.sub hx
  rw [sub_self] at ht
  have he : (fun n => (x.2 (transportedSleeve ⊤ f 0 n ψ) -
      ∫ z, c z * transportedSleeve ⊤ f 0 n ψ z) -
      (x.1 (transportedSleeve ⊤ f 0 n ψ) -
      ∫ z, c z * transportedSleeve ⊤ f 0 n ψ z)) =ᶠ[atTop]
      fun _ => j * commonPeriod * ∫ t, ψ t := by
    filter_upwards [mass_sleeve hf 0 hψ] with n hn
    rw [hj, N25_2Pin.shift_apply, hn]
    ring
  have hz := tendsto_nhds_unique (ht.congr' he) tendsto_const_nhds
  have hj0 : (j : ℝ) * commonPeriod = 0 := (mul_eq_zero.mp hz.symm).resolve_right hm
  rw [hj, hj0]
  apply N25_2Pin.fld_ext
  intro φ
  rw [N25_2Pin.shift_apply, zero_mul, add_zero]

end CriticalFK.P206
