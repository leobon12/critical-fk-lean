import CriticalFK.P207DominatedRegularity
import CriticalFK.P204LocalRegularity

/-! The zero extension from an inserted domain has the same negative
regularity on its original Greenian ambient window. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric LQGMetric
open InteractingSLE.GFF
open scoped ENNReal

namespace CriticalFK.P207
open S10

theorem regular_eq_of_ae {U : Window} {f g : ℂ → ℝ}
    (hf : LocallyIntegrableOn f (points U) volume)
    (he : f =ᵐ[volume.restrict (points U)] g) :
    regular U f = regular U g := by
  have hg := LocallyIntegrableOn.congr he hf
  apply Lib.N25_2.fld_ext
  intro φ
  rw [Lib.N25_2.regular_apply hf, Lib.N25_2.regular_apply hg]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' U.isOpen.measurableSet).1 he] with z hz
  by_cases hzu : z ∈ points U
  · rw [hz hzu]
  · rw [TestFunction.zero_on_compl _ hzu]
    simp

theorem negativeRegularity_add_bounded {U : Window} {T : Fld U}
    (hT : NegativeRegularity T) {m : ℂ → ℝ}
    (hm : LocallyIntegrableOn m (points U) volume)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ z ∈ points U, |m z| ≤ M) :
    NegativeRegularity (T + regular U m) := by
  intro K hK hKU ε hε
  obtain ⟨C, hC, ht⟩ := hT K hK hKU ε hε
  refine ⟨C + M * Real.pi, by positivity, fun φ hφ z hz δ hδ hδ1 hB => ?_⟩
  change |T _ + regular U m _| ≤ _
  rw [Lib.N25_2.regular_apply hm]
  have h1 := ht φ hφ z hz δ hδ hδ1 hB
  have h2 := P202.fun_scaled U hφ hδ hB (fun w hw => hb w (hB hw))
  have h3 := mul_le_mul_of_nonneg_left (P202.sq_le_pow hδ hδ1 hε)
    (show 0 ≤ M * Real.pi by positivity)
  calc |T _ + ∫ w, m w * scaledTest U φ z δ w| ≤
        |T _| + |∫ w, m w * scaledTest U φ z δ w| := abs_add_le _ _
    _ ≤ C * δ ^ (2 - (ε : ℝ)) + M * Real.pi * δ ^ (2 - (ε : ℝ)) :=
      add_le_add h1 (h2.trans h3)
    _ = (C + M * Real.pi) * δ ^ (2 - (ε : ℝ)) := by ring

theorem negativeRegularity_add_ae_bounded {U : Window} {T : Fld U}
    (hT : NegativeRegularity T) {m : ℂ → ℝ}
    (hm : LocallyIntegrableOn m (points U) volume)
    {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᵐ z ∂volume.restrict (points U), |m z| ≤ M) :
    NegativeRegularity (T + regular U m) := by
  classical
  let f : ℂ → ℝ := fun z => if |m z| ≤ M then m z else 0
  have he : m =ᵐ[volume.restrict (points U)] f :=
    hb.mono fun z hz => (ite_eq_left hz).symm
  rw [regular_eq_of_ae hm he]
  apply negativeRegularity_add_bounded hT (LocallyIntegrableOn.congr he hm) hM
  intro z _
  dsimp [f]
  split_ifs with hz
  · exact hz
  · simpa only [abs_zero] using hM

theorem ae_ambient_zero_regular {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U D : Window}
    (hU : ZBAdmissible U) (hDU : D ≤ U) {h : Ω → Fld U}
    (hh : IsZBGFFExtOn D U h P) :
    ∀ᵐ ω ∂P, NegativeRegularity (h ω) := by
  have hcov (φ : Test U) : Var[fun ω => h ω φ; P] ≤ greenCov (points U) φ φ := by
    rw [← covariance_self (hh.gaussian.hasGaussianLaw_eval φ).aemeasurable,
      hh.covariance_eq']
    exact (Lib.N30_2AmbientCov.ambient_cov_bounds hU hDU φ).2
  filter_upwards [gaussian_ae_zero_regular hU hh.measurable
    (fun φ => hh.gaussian.hasGaussianLaw_eval φ) hh.centered hcov] with ω hω
  intro K hK _ ε hε
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ z ∈ K, ‖z‖ ≤ R := by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨R, hR⟩ := exists_nat_ge r
    exact ⟨R, fun z hz => (mem_closedBall_zero_iff.1 (hr hz)).trans hR⟩
  obtain ⟨C, hC, hb⟩ := hω R ε hε
  exact ⟨C, hC, fun φ hφ z hz δ hδ hδ1 hB =>
    hb φ hφ z (hR z hz) δ hδ hδ1 hB⟩

end CriticalFK.P207
