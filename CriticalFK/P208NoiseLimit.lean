import CriticalFK.P208CharsNoise
import IGBlueprint.Lib.N80_5FinJnGrt
import IGBlueprint.Lib.N29_4QVLimit

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped RealInnerProductSpace ENNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
  LQGMetric.MarkovHarm InteractingSLE.GFF
namespace CriticalFK.P208
open Lib.N22_1 Lib.N30_2ZeroBoundaryIso Lib.N30_2EnergyDistribution Lib.N30_2AmbientCov

/-- The error of the intrinsic noise reader is exactly the missing
Green energy. The deterministic mean is removed before taking the square. -/
theorem ambient_noise_remainder_square {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U W B : Window}
    (hU : ZBAdmissible U) (hWU : W ≤ U) (hBW : B ≤ W)
    (hBne : (points B).Nonempty) {h : Ω → Fld U}
    (hh : IsZBGFFExtOn W U h P) (M : Fld U)
    (hM : ∀ f : zsSub B, M (testIncl B U (cmTestOn f)) = 0) (φ : Test U) :
    MemLp (fun ω => (h ω + M) φ -
      energyReader B (ambientVector B φ) (h ω + M) - M φ) 2 P ∧
    (∫ ω, ((h ω + M) φ - energyReader B (ambientVector B φ) (h ω + M) - M φ)^2 ∂P) =
      greenCov (points W) φ φ - greenCov (points B) φ φ := by
  let I := zbIso (hh.isZeroBoundaryGFF_restrictDist hWU) (zbAdmissible_mono hWU hU)
  let v := ambientVector W φ
  let u := inclEnergy hBW (ambientVector B φ)
  have hφ : (fun ω => h ω φ) =ᵐ[P] fun ω => I v ω := by
    rw [show I v = (hh.gaussian.hasGaussianLaw_eval φ).memLp_two.toLp
      (fun ω => h ω φ) from zbIso_ambient hU hWU hh φ]
    exact (hh.gaussian.hasGaussianLaw_eval φ).memLp_two.coeFn_toLp.symm
  have he : (fun ω => (h ω + M) φ -
      energyReader B (ambientVector B φ) (h ω + M) - M φ) =ᵐ[P]
      fun ω => I (v - u) ω := by
    rw [map_sub]
    filter_upwards [hφ, energyReader_ae (zbAdmissible_mono hWU hU) hWU hBW hh M hM
      (ambientVector B φ), Lp.coeFn_sub (I v) (I u)] with ω hω hE hsub
    rw [hsub, Pi.sub_apply]
    change h ω φ + M φ - _ - M φ = _
    rw [hω, hE]
    ring
  refine ⟨(memLp_congr_ae he).2 (Lp.memLp _), ?_⟩
  have he2 : (∫ ω, ((h ω + M) φ -
      energyReader B (ambientVector B φ) (h ω + M) - M φ)^2 ∂P) =
      ∫ ω, (I (v - u) ω)^2 ∂P := integral_congr_ae
        (he.fun_comp (fun x : ℝ => x^2))
  rw [he2]
  have hsq : (∫ ω, (I (v - u) ω)^2 ∂P) = ‖I (v - u)‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1
    funext ω
    simp [pow_two]
  rw [hsq, I.norm_map, norm_sub_sq_real]
  have hv : ‖v‖^2 = greenCov (points W) φ φ := by
    rw [← real_inner_self_eq_norm_sq]
    exact (ambient_cov_eq_inner hU hWU φ φ).symm
  have hu : ‖u‖^2 = greenCov (points B) φ φ := by
    rw [(inclEnergy hBW).norm_map, ← real_inner_self_eq_norm_sq]
    exact (ambient_cov_eq_inner hU (hBW.trans hWU) φ φ).symm
  have hcross : ⟪v, u⟫ = greenCov (points B) φ φ := by
    rw [ambientVector_inner_incl hU hWU hBW hBne]
    exact (ambient_cov_eq_inner hU (hBW.trans hWU) φ φ).symm
  rw [hv, hu, hcross]
  ring

/-- The same error formula holds under a law specified only by its full
field characters. Harmonicity is needed only inside the readout domain. -/
theorem chars_noise_remainder_square {U W B : Window}
    (hU : ZBAdmissible U) (hWU : W ≤ U) (hBW : B ≤ W)
    (hBne : (points B).Nonempty)
    {κ : Measure (Fld U)} [IsProbabilityMeasure κ]
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points U))
    (hH : InnerProductSpace.HarmonicOnNhd m (points B))
    (hκ : P201.Chars κ m W) (φ : Test U) :
    MemLp (fun T => T φ - energyReader B (ambientVector B φ) T - ∫ z, m z * φ z) 2 κ ∧
    (∫ T, (T φ - energyReader B (ambientVector B φ) T - ∫ z, m z * φ z)^2 ∂κ) =
      greenCov (points W) φ φ - greenCov (points B) φ φ := by
  obtain ⟨ν, hν, hZ, he⟩ := chars_eq_ambient_shift hU hWU hm hκ
  letI := hν
  obtain ⟨h2, hs⟩ := ambient_noise_remainder_square hU hWU hBW hBne hZ
    (regular U m) (regular_cmTest_zero (hBW.trans hWU) hm hH) φ
  rw [Lib.N25_2.regular_apply hm] at h2 hs
  have hR : Measurable (fun T : Fld U => T φ - energyReader B (ambientVector B φ) T -
      ∫ z, m z * φ z) :=
    ((measurable_distOn_apply φ).sub (measurable_energyReader _ _)).sub_const _
  rw [he]
  refine ⟨?_, ?_⟩
  · exact (memLp_map_measure_iff hR.aestronglyMeasurable
      (Lib.N25_2.measurable_add_fld _).aemeasurable).2 h2
  · rw [integral_map (Lib.N25_2.measurable_add_fld _).aemeasurable
      (hR.pow_const 2).aestronglyMeasurable]
    exact hs

/-- Exhausting the killed domain removes the remaining random scalar in
mean square. This conclusion is proved under the original law. -/
theorem chars_noise_remainder_tendsto {U W : Window}
    (hU : ZBAdmissible U) (hWU : W ≤ U)
    {κ : Measure (Fld U)} [IsProbabilityMeasure κ]
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points U))
    (hH : InnerProductSpace.HarmonicOnNhd m (points W))
    (hκ : P201.Chars κ m W) (φ : Test U) (B : ℕ → Window)
    (hB : ∀ n, B n ≤ W) (hne : ∀ n, (points (B n)).Nonempty)
    (hex : ∀ K : Set ℂ, IsCompact K → K ⊆ points W → ∀ᶠ n in atTop, K ⊆ points (B n)) :
    Tendsto (fun n => ∫ T, (T φ - energyReader (B n) (ambientVector (B n) φ) T -
      ∫ z, m z * φ z)^2 ∂κ) atTop (𝓝 0) := by
  have ht := Root80_5.greenCov_exhaust hU φ hWU (fun n => points (B n))
    (fun n => (B n).isOpen) hB hex W.isOpen
  change Tendsto (fun n => greenCov (points (B n)) φ φ) atTop
    (𝓝 (greenCov (points W) φ φ)) at ht
  have ht' := (tendsto_const_nhds (x := greenCov (points W) φ φ)).sub ht
  rw [sub_self] at ht'
  exact ht'.congr fun n =>
    (chars_noise_remainder_square hU hWU (hB n) (hne n) hm
      (fun z hz => hH z (hB n hz)) hκ φ).2.symm

/-- A deterministic subsequence works almost surely under the original
field law. Every absolutely continuous counted experiment inherits it. -/
theorem chars_noise_remainder_ae_subseq {U W : Window}
    (hU : ZBAdmissible U) (hWU : W ≤ U)
    {κ : Measure (Fld U)} [IsProbabilityMeasure κ]
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points U))
    (hH : InnerProductSpace.HarmonicOnNhd m (points W))
    (hκ : P201.Chars κ m W) (φ : Test U) (B : ℕ → Window)
    (hB : ∀ n, B n ≤ W) (hne : ∀ n, (points (B n)).Nonempty)
    (hex : ∀ K : Set ℂ, IsCompact K → K ⊆ points W → ∀ᶠ n in atTop, K ⊆ points (B n)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ T ∂κ,
      Tendsto (fun n => T φ - energyReader (B (ns n)) (ambientVector (B (ns n)) φ) T)
        atTop (𝓝 (∫ z, m z * φ z)) := by
  have ht := Lib.N29_4.tendstoInMeasure_zero_of_integral_sq
    (fun n => (chars_noise_remainder_square hU hWU (hB n) (hne n) hm
      (fun z hz => hH z (hB n hz)) hκ φ).1)
    (chars_noise_remainder_tendsto hU hWU hm hH hκ φ B hB hne hex)
  obtain ⟨ns, hns, hae⟩ := ht.exists_seq_tendsto_ae
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hae] with T hT
  simpa only [sub_add_cancel, zero_add] using hT.add_const (∫ z, m z * φ z)

end CriticalFK.P208
