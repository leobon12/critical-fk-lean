import CriticalFK.P1012Plan

/-! Exact-record descent, preserving the full distribution and all tests. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P1071
open LQGMetric InteractingSLE InteractingSLE.LocalSets

theorem distribution_version {Ω : Type} {𝒥 : MeasurableSpace Ω}
    [MeasurableSpace Ω] {P : Measure Ω}
    (g : Ω → DistOn upperHalfPlaneOpens)
    (hg : ∀ φ : TestOn upperHalfPlaneOpens, ∃ X : Ω → ℝ,
      Measurable[𝒥] X ∧ (fun ω => g ω φ) =ᵐ[P] X) :
    ∃ g' : Ω → DistOn upperHalfPlaneOpens, Measurable[𝒥] g' ∧ g' =ᵐ[P] g := by
  choose X hXm hXe using fun c : CoordJ => hg (comb upperHalfPlaneOpens c)
  obtain ⟨Ψ, hΨm, hΨ⟩ := (measurableEmbedding_pairJ upperHalfPlaneOpens).exists_measurable_extend
    measurable_id (fun _ => ⟨0⟩)
  have hXm' : Measurable[𝒥] (fun ω c => X c ω) := by
    let _ := 𝒥
    exact measurable_pi_iff.2 hXm
  refine ⟨fun ω => Ψ (fun c => X c ω), hΨm.comp hXm', ?_⟩
  filter_upwards [ae_all_iff.2 hXe] with ω hω
  have he : (fun c => X c ω) = pairJ upperHalfPlaneOpens (g ω) :=
    funext fun c => (hω c).symm
  rw [he]
  exact congrFun hΨ (g ω)

theorem descend {Ω : Type} {𝒥 ℋ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h g : Ω → DistOn upperHalfPlaneOpens} {C : Ω → Set ℂ}
    (h𝒥ℋ : 𝒥 ≤ ℋ) (hℋ : ℋ ≤ mΩ)
    (hC : Measurable[𝒥, hittingSigma] C)
    (hCr : ∀ ω, C ω ⊆ QuantumZipper.H ∧ IsOpen (QuantumZipper.H \ C ω))
    (hgm : ∀ φ : TestOn upperHalfPlaneOpens, ∃ X : Ω → ℝ,
      Measurable[𝒥] X ∧ (fun ω => g ω φ) =ᵐ[P] X)
    (hgh : ∀ᵐ ω ∂P, IsHarmonicDistOn (g ω) (QuantumZipper.H \ C ω))
    (hgc : IsCondZeroBoundaryGFF P ℋ (fun ω => QuantumZipper.H \ C ω)
      (fun ω => h ω - g ω))
    (hs : ∀ᵐ ω ∂P, ∀ z ∈ QuantumZipper.H \ C ω,
      IsSimplyConnected (connectedComponentIn (QuantumZipper.H \ C ω) z)) :
    ∃ g' v, P25.LSet 𝒥 P h C g' v := by
  obtain ⟨g', hg'm, hg'e⟩ := distribution_version g hgm
  have hharm : ∀ᵐ ω ∂P, IsHarmonicDistOn (g' ω) (QuantumZipper.H \ C ω) := by
    filter_upwards [hgh, hg'e] with ω hh he
    rwa [he]
  have hv : ∀ ω, ∃ v : ℂ → ℝ,
      IsHarmonicDistOn (g' ω) (QuantumZipper.H \ C ω) →
      InnerProductSpace.HarmonicOnNhd v (QuantumZipper.H \ C ω) ∧
      ∀ φ : TestOn upperHalfPlaneOpens, tsupport φ ⊆ QuantumZipper.H \ C ω →
        g' ω φ = ∫ x, v x * φ x := by
    intro ω
    by_cases hh : IsHarmonicDistOn (g' ω) (QuantumZipper.H \ C ω)
    · obtain ⟨v, hv⟩ := hh
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun hh' => (hh hh').elim⟩
  choose v hv using hv
  refine ⟨g', v, ⟨h𝒥ℋ.trans hℋ, hC, hCr, hg'm, ?_,
    hharm.mono (fun ω hh => (hv ω hh).1),
    hharm.mono (fun ω hh => (hv ω hh).2), hs⟩⟩
  intro φ
  let c : Ω → ℂ := fun ω =>
    ((Real.exp (-(1 / 2) * QuantumZipper.zeroGFFTestCov
      (QuantumZipper.H \ C ω) φ φ) : ℝ) : ℂ)
  have hcm : Measurable[𝒥] c := by
    have hc := (measurable_comap_zeroGFFTestCov_compl C φ φ).mono hC.comap_le le_rfl
    have he : (fun ω => QuantumZipper.zeroGFFTestCov
        (QuantumZipper.H \ relClosureH (C ω)) φ φ) =
        fun ω => QuantumZipper.zeroGFFTestCov (QuantumZipper.H \ C ω) φ φ := by
      funext ω
      rw [relClosureH_eq (hCr ω).1 (hCr ω).2]
    rw [he] at hc
    exact Complex.measurable_ofReal.comp (Real.measurable_exp.comp (hc.const_mul _))
  have hci : Integrable c P := integrable_condExp.congr (hgc φ)
  calc
    P[fun ω => Complex.exp (Complex.I * ((h ω - g' ω) φ : ℂ)) | 𝒥]
        =ᵐ[P] P[fun ω => Complex.exp (Complex.I * ((h ω - g ω) φ : ℂ)) | 𝒥] :=
      condExp_congr_ae (hg'e.mono fun ω he => by dsimp only; rw [he])
    _ =ᵐ[P] P[P[fun ω => Complex.exp (Complex.I * ((h ω - g ω) φ : ℂ)) | ℋ] | 𝒥] :=
      (condExp_condExp_of_le h𝒥ℋ hℋ).symm
    _ =ᵐ[P] P[c | 𝒥] := condExp_congr_ae (hgc φ)
    _ = c := condExp_of_stronglyMeasurable (h𝒥ℋ.trans hℋ) hcm.stronglyMeasurable hci

end CriticalFK.P1071
