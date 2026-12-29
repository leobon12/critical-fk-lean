import CriticalFK.P224Literature
import IGBlueprint.Lib.N22_1MarkovCore

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
open InteractingSLE.GFF IGBlueprint.Lib
open IGBlueprint.Lib.N30_2MultiplierRiesz IGBlueprint.Lib.N30_2EnergyDistribution
open IGBlueprint.Lib.N30_2CompletedMultiplier IGBlueprint.Lib.N30_2EnergyTestFamily

namespace CriticalFK.P224

/-- The independent harmonic remainder is the actual conditional mean
given its own sigma algebra, tested on every ambient test. -/
theorem markov_condMean {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Window}
    {h Z : Ω → Fld U} (hh : IsZeroBoundaryGFF U h P)
    (hd : IsMarkovDecomposition V U h Z P) (φ : Test U) :
    condExp (MeasurableSpace.comap (fun ω => h ω - Z ω) inferInstance) P
      (fun ω => h ω φ) =ᵐ[P] fun ω => (h ω - Z ω) φ := by
  let H := fun ω => h ω - Z ω
  let G := MeasurableSpace.comap H inferInstance
  letI : MeasurableSpace Ω := mΩ
  have hZ := hd.isZBGFFExtOn.measurable
  have hH : Measurable H := measurable_distOn_iff.mpr fun χ =>
    ((measurable_distOn_apply χ).comp hh.measurable).sub
      ((measurable_distOn_apply χ).comp hZ)
  have hG : G ≤ mΩ := hH.comap_le
  have hiZ : Integrable (fun ω => Z ω φ) P :=
    (hd.isZBGFFExtOn.gaussian.hasGaussianLaw_eval φ).integrable
  have hiH : Integrable (fun ω => H ω φ) P :=
    (hh.process.gaussian.hasGaussianLaw_eval φ).integrable.sub hiZ
  have hmH : StronglyMeasurable[G] (fun ω => H ω φ) :=
    ((measurable_distOn_apply φ).comp
      (show @Measurable Ω (Fld U) G _ H from measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hz : condExp G P (fun ω => Z ω φ) =ᵐ[P] 0 := by
    have he := condExp_indep_eq hZ.comap_le hG
      (f := fun ω => Z ω φ)
      (((measurable_distOn_apply φ).comp
        (show @Measurable Ω (Fld U) (MeasurableSpace.comap Z inferInstance) _ Z from
          measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable)
      hd.indepFun
    filter_upwards [he] with ω hω
    exact hω.trans (hd.isZBGFFExtOn.centered φ)
  have he : (fun ω => h ω φ) = (fun ω => Z ω φ + H ω φ) := by
    funext ω
    change h ω φ = Z ω φ + (h ω φ - Z ω φ)
    ring
  rw [he]
  have hm := condExp_add hiZ hiH G
  rw [condExp_of_stronglyMeasurable hG hmH hiH] at hm
  exact hm.trans (hz.mono fun ω hω => by simpa [hω] using
    (show H ω φ = (h ω - Z ω) φ from rfl))

theorem CutoffMarkovEnergy_of : CutoffMarkovEnergy := by
  intro Ω mΩ P hP U B hU hne h Z hh hd ψ hψ hψB hψK C hC hψC
  let := hP
  let V := U ⊓ B
  have hVU : V ≤ U := inf_le_left
  have hV : ZBAdmissible V := zbAdmissible_mono hVU hU
  have hUne : (points U).Nonempty := hne.mono hVU
  let H := fun ω => h ω - Z ω
  let G := MeasurableSpace.comap H inferInstance
  letI : MeasurableSpace Ω := mΩ
  have hH : Measurable H := measurable_distOn_iff.mpr fun χ =>
    ((measurable_distOn_apply χ).comp hh.measurable).sub
      ((measurable_distOn_apply χ).comp hd.isZBGFFExtOn.measurable)
  have hc (φ : Test U) : condExp G P (fun ω => h ω φ) =ᵐ[P] fun ω => H ω φ :=
    markov_condMean hh hd φ
  have hz : ∀ f : zsSub U, tsupport f.1 ⊆ points B →
      condExp G P (fun ω => h ω (cmTestOn f)) =ᵐ[P] 0 := by
    intro f hf
    let fV : zsSub V := ⟨f.1, f.2.1, f.2.2.1, fun z hz => ⟨f.2.2.2 hz, hf hz⟩⟩
    have he : testIncl V U (cmTestOn fV) = cmTestOn f := by
      ext z
      rw [coe_testIncl hVU]
      rfl
    filter_upwards [hc (cmTestOn f), hd.ae_harmonic] with ω hω ⟨g, hg, hrep⟩
    rw [hω, ← he]
    change restrictDist V (h ω - Z ω) (cmTestOn fV) = 0
    rw [hrep]
    exact LQGMetric.HarmLoc.integral_mul_cmTest_of_harmonic V.isOpen hg
      (zsTest fV.2) fV.2.2.2
  obtain ⟨M, hM⟩ := N30_2ActualLocalizedMean.exists_cutoff_condMean hh hUne hU
    hψ hψB hψK hC hψC hH.comap_le hz
  have hr (ω) : ∃ v : gradClosure V (zeroSpace V), inclEnergy hVU v = (M ω).1 := by
    have hv := (M ω).2
    change (M ω).1 ∈ supportedEnergy U (points B) at hv
    rw [N22_1.supportedEnergy_inter_range] at hv
    exact hv
  choose v hv using hr
  have ht (φ : Test V) : (fun ω => ⟪testVector φ, v ω⟫) =ᵐ[P]
      fun ω => restrictDist V (H ω) (cutoffTest ψ hψ φ) := by
    have hs : tsupport (testIncl V U φ) ⊆ points V := by
      rw [coe_testIncl hVU]
      exact φ.tsupport_subset
    have hi (ω) : ⟪testVector (testIncl V U φ), (M ω).1⟫ = ⟪testVector φ, v ω⟫ := by
      rw [← hv ω, N22_1.inner_inclEnergy_local hUne hU hne hVU _ hs]
      congr 2
      ext z
      exact congrFun (coe_testIncl hVU φ) z
    filter_upwards [hM (testIncl V U φ), hc (cutoffTest ψ hψ (testIncl V U φ))]
      with ω h₁ h₂
    rw [hi] at h₁
    refine h₁.trans (h₂.trans ?_)
    change H ω (cutoffTest ψ hψ (testIncl V U φ)) =
      H ω (testIncl V U (cutoffTest ψ hψ φ))
    congr 1
    ext z
    simp only [cutoffTest, coe_testIncl hVU]
    rfl
  filter_upwards [ae_all_iff.mpr (fun j : ℕ × ℕ => ht (distGen V j)), hd.ae_harmonic]
    with ω hω ⟨g, hg, hrep⟩
  have henergy := energyRep_of_distGen hne hV
    (hψ.continuous.continuousOn.mul (N25_2.continuousOn_of_harmonic hg))
    (v := v ω) (fun j => (hω j).trans (by
      rw [hrep]
      congr 1
      funext z
      change g z * (ψ z * distGen V j z) = ψ z * g z * distGen V j z
      ring))
  refine ⟨v ω, fun φ => ?_⟩
  rw [henergy φ, hrep]
  congr 1
  funext z
  change ψ z * g z * φ z = g z * (ψ z * φ z)
  ring

#print axioms CutoffMarkovEnergy_of

end CriticalFK.P224
