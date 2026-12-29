import IGBlueprint.Lib.N22_1AmbientResidual
import CriticalFK.P208GaussianDerivative

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped RealInnerProductSpace ENNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
  LQGMetric.MarkovHarm LQGMetric.MarkovGauss InteractingSLE.GFF
namespace CriticalFK.P208
open Lib.N22_1 Lib.N30_2ZeroBoundaryIso Lib.N30_2MultiplierRiesz
  Lib.N30_2CompletedMultiplier Lib.N30_2AmbientCov Lib.N30_2EnergyDistribution

/-- The entire energy of a killed field belongs to the Gaussian space of
its ambient test evaluations. Tests crossing the carpet are included. -/
theorem ambient_iso_mem_gaussSpace {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U W : Window}
    (hU : ZBAdmissible U) (hWU : W ≤ U) {h : Ω → Fld U}
    (hh : IsZBGFFExtOn W U h P) (v : gradClosure W (zeroSpace W)) :
    zbIso (hh.isZeroBoundaryGFF_restrictDist hWU)
      (zbAdmissible_mono hWU hU) v ∈
      gaussSpace (fun φ : Test U => fun ω => h ω φ)
        (fun φ => (hh.gaussian.hasGaussianLaw_eval φ).memLp_two) := by
  let h' := hh.isZeroBoundaryGFF_restrictDist hWU
  refine (denseRange_gradLin W).induction_on v ?_ fun f => ?_
  · exact (Submodule.isClosed_topologicalClosure _).preimage
      (zbIso h' (zbAdmissible_mono hWU hU)).continuous
  · rw [zbIso_gradLin]
    let φ := testIncl W U (cmTestOn f)
    have he : zbLin h' f = (hh.gaussian.hasGaussianLaw_eval φ).memLp_two.toLp
        (fun ω => h ω φ) := by
      apply MemLp.toLp_congr (memLp_eval h' _) _
      exact ae_of_all P fun ω => restrictDist_apply W (h ω) (cmTestOn f)
    rw [he]
    exact toLp_mem_gaussSpace _ φ

/-- Orthogonality to a family in one Gaussian Hilbert space gives
independence, allowing any representatives of the observed coordinates. -/
theorem gaussian_space_indep {Ω I J : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : I → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hc : ∀ i, P[X i] = 0)
    (h2 : ∀ i, MemLp (X i) 2 P) {u : Lp ℝ 2 P}
    (hu : u ∈ gaussSpace X h2) (v : J → Lp ℝ 2 P)
    (hv : ∀ j, v j ∈ gaussSpace X h2)
    (ho : ∀ j, ⟪u, v j⟫ = 0) {Y : J → Ω → ℝ}
    (hY : ∀ j, Y j =ᵐ[P] fun ω => v j ω) :
    IndepFun (fun ω => u ω) (fun ω j => Y j ω) P := by
  have hg := isGaussianProcess_of_mem_gaussSpace hX hc h2
    (Sum.elim (fun _ : Unit => u) v)
    (fun j => by cases j with | inl _ => exact hu | inr j => exact hv j)
  have hg' : IsGaussianProcess (Sum.elim (fun _ : Unit => fun ω => u ω) Y) P :=
    hg.congr (fun j => by
      cases j with
      | inl _ => exact EventuallyEq.rfl
      | inr j => exact (hY j).symm)
  have hi := hg'.indepFun_of_covariance_eq_zero
    (fun _ => (Lp.aestronglyMeasurable u).aemeasurable)
    (fun j => (Lp.aestronglyMeasurable (v j)).aemeasurable.congr (hY j).symm)
    (fun _ j => by
      rw [covariance_congr_of_ae_eq EventuallyEq.rfl (hY j),
        covariance_eq_inner u (Lp.memLp (v j))
          (isCGauss_of_mem_gaussSpace hX hc h2 hu).2,
        Lp.toLp_coeFn, ho j])
  exact hi.comp (measurable_pi_apply ()) measurable_id

/-- The energy in an interior subdomain supplies Gaussian noise
independent jointly of the remaining tested field and a disjoint collar.
The collar is allowed to cross the killed set. -/
theorem ambient_collar_energy_noise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U W B C : Window}
    (hU : ZBAdmissible U) (hWU : W ≤ U) (hBW : B ≤ W)
    (hBne : (points B).Nonempty) (hCU : C ≤ U)
    (hBC : Disjoint (points C) (points B))
    {h : Ω → Fld U} (hh : IsZBGFFExtOn W U h P)
    (M : Fld U) (φ : Test U) :
    let I := zbIso (hh.isZeroBoundaryGFF_restrictDist hWU) (zbAdmissible_mono hWU hU)
    let E : Ω → ℝ := fun ω => I (inclEnergy hBW (ambientVector B φ)) ω
    AEMeasurable E P ∧
      P.map E = gaussianReal 0 (greenCov (points B) φ φ).toNNReal ∧
      IndepFun E (fun ω => (h ω φ - E ω,
        restrictField C (h ω + M))) P := by
  let I := zbIso (hh.isZeroBoundaryGFF_restrictDist hWU) (zbAdmissible_mono hWU hU)
  let v := ambientVector W φ
  let u := inclEnergy hBW (ambientVector B φ)
  have hWne : (W : Set ℂ).Nonempty := hBne.mono hBW
  have hu : u ∈ supportedEnergy W (points B) := by
    change u ∈ supportedEnergy W (B : Set ℂ)
    rw [supportedEnergy_eq_range hBW]
    exact ⟨ambientVector B φ, rfl⟩
  have huv : ⟪u, v - u⟫ = 0 := by
    rw [inner_sub_right, ← real_inner_comm u v]
    dsimp only [u, v]
    rw [
      ambientVector_inner_incl hU hWU hBW hBne φ,
      (inclEnergy hBW).inner_map_map, sub_self]
  let y : Option (Test C) → Lp ℝ 2 P := fun j =>
    I (match j with | none => v - u | some ψ => ambientVector W (testIncl C U ψ))
  let Y : Option (Test C) → Ω → ℝ := fun j ω =>
    match j with | none => h ω φ - I u ω | some ψ => h ω (testIncl C U ψ)
  have hm (ψ : Test U) : (fun ω => h ω ψ) =ᵐ[P] fun ω => I (ambientVector W ψ) ω := by
    rw [show I (ambientVector W ψ) =
      (hh.gaussian.hasGaussianLaw_eval ψ).memLp_two.toLp (fun ω => h ω ψ) from
        zbIso_ambient hU hWU hh ψ]
    exact (hh.gaussian.hasGaussianLaw_eval ψ).memLp_two.coeFn_toLp.symm
  have hi : IndepFun (fun ω => I u ω) (fun ω j => Y j ω) P := by
    apply gaussian_space_indep hh.gaussian hh.centered
      (fun ψ => (hh.gaussian.hasGaussianLaw_eval ψ).memLp_two)
      (ambient_iso_mem_gaussSpace hU hWU hh u) y
    · intro j
      exact ambient_iso_mem_gaussSpace hU hWU hh _
    · intro j
      cases j with
      | none => exact (I.inner_map_map u (v - u)).trans huv
      | some ψ =>
        rw [show y (some ψ) = I (ambientVector W (testIncl C U ψ)) from rfl,
          I.inner_map_map, real_inner_comm]
        apply ambientVector_inner_supported_zero hU hWU hWne _ _ hu
        rw [coe_testIncl hCU]
        exact hBC.mono_left ψ.tsupport_subset
    · intro j
      cases j with
      | some ψ => exact hm _
      | none =>
        dsimp only [Y, y]
        rw [map_sub]
        filter_upwards [hm φ, Lp.coeFn_sub (I v) (I u)] with ω hω he
        exact (congrArg (fun t => t - I u ω) hω).trans he.symm
  let Z : Ω → Option (Test C) → ℝ := fun ω j =>
    match j with | none => h ω φ - I u ω
                 | some ψ => restrictField C (h ω + M) ψ
  let F : (Option (Test C) → ℝ) → Option (Test C) → ℝ := fun f j =>
    match j with | none => f none | some ψ => f (some ψ) + M (testIncl C U ψ)
  have hF : Measurable F := measurable_pi_iff.2 fun j => by
    cases j with
    | none => exact measurable_pi_apply none
    | some ψ => exact (measurable_pi_apply (some ψ)).add_const _
  have he : F ∘ (fun ω j => Y j ω) = Z := by
    funext ω j
    cases j with
    | none => rfl
    | some ψ =>
      change h ω (testIncl C U ψ) + M (testIncl C U ψ) =
        restrictField C (h ω + M) ψ
      rw [Lib.N25_2.restrictField_eq hCU]
      rfl
  have hi' := hi.comp measurable_id hF
  rw [he] at hi'
  have hid : IndepFun (fun ω => I u ω)
      (fun ω => (h ω φ - I u ω, restrictField C (h ω + M))) P := by
    have hZ : Measurable[MeasurableSpace.comap Z inferInstance] Z :=
      Measurable.of_comap_le le_rfl
    have hR : Measurable[MeasurableSpace.comap Z inferInstance]
        (fun ω => (h ω φ - I u ω, restrictField C (h ω + M))) := by
      letI : MeasurableSpace Ω := MeasurableSpace.comap Z inferInstance
      exact ((measurable_pi_apply none).comp hZ).prodMk
        (measurable_distOn_iff.2 fun ψ => (measurable_pi_apply (some ψ)).comp hZ)
    rw [IndepFun_iff_Indep] at hi' ⊢
    exact fun s t hs ht => hi' s t hs (hR.comap_le t ht)
  have hg := isCGauss_of_mem_gaussSpace hh.gaussian hh.centered
    (fun ψ => (hh.gaussian.hasGaussianLaw_eval ψ).memLp_two)
    (ambient_iso_mem_gaussSpace hU hWU hh u)
  have hn : ‖I u‖ ^ 2 = greenCov (points B) φ φ := by
    rw [I.norm_map, (inclEnergy hBW).norm_map, ← real_inner_self_eq_norm_sq]
    exact (ambient_cov_eq_inner hU (hBW.trans hWU) φ φ).symm
  have hc := covariance_eq_inner (I u) (Lp.memLp (I u)) hg.2
  rw [Lp.toLp_coeFn, real_inner_self_eq_norm_sq, hn] at hc
  refine ⟨(Lp.aestronglyMeasurable _).aemeasurable, ?_, hid⟩
  rw [hg.1.map_eq_gaussianReal, hg.2, ← covariance_self hg.1.aemeasurable, hc]

/-- Existence form of the intrinsic interior-noise decomposition. -/
theorem ambient_collar_noise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U W B C : Window}
    (hU : ZBAdmissible U) (hWU : W ≤ U) (hBW : B ≤ W)
    (hBne : (points B).Nonempty) (hCU : C ≤ U)
    (hBC : Disjoint (points C) (points B))
    {h : Ω → Fld U} (hh : IsZBGFFExtOn W U h P)
    (M : Fld U) (φ : Test U) :
    ∃ E : Ω → ℝ, AEMeasurable E P ∧
      P.map E = gaussianReal 0 (greenCov (points B) φ φ).toNNReal ∧
      IndepFun E (fun ω => (h ω φ - E ω,
        restrictField C (h ω + M))) P :=
  ⟨_, ambient_collar_energy_noise hU hWU hBW hBne hCU hBC hh M φ⟩

end CriticalFK.P208
