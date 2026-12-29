import CriticalFK.P1098Interfaces
import CriticalFK.P25TransferSet

/-! P1137: a planar surviving window, seen in a fixed half-plane chart. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint TopologicalSpace
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.ZBConformal
open InteractingSLE (hittingSigma)
open LQGMetric (measurable_distOn_iff measurable_distOn_apply)
namespace CriticalFK.P1137
open S10 P25

variable {φ : ℂ → ℂ} {U : Window}

/-- The removed set in the half-plane. -/
def rem (φ : ℂ → ℂ) (W : Window) : Set ℂ := setH φ (points W)ᶜ

theorem diff_eq {W : Window} (hW : W ≤ U) : points U \ (points W)ᶜ = points W := by
  rw [sdiff_compl]; exact inter_eq_right.2 hW

variable (hφ : IsConformalBijection φ (points hWin) (points U))
include hφ

theorem compl_rem {W : Window} (hW : W ≤ U) : H \ rem φ W = H ∩ φ ⁻¹' points W := by
  rw [rem, setH_compl hφ, diff_eq hW]

theorem image_rem {W : Window} (hW : W ≤ U) : φ '' (H \ rem φ W) = points W := by
  rw [rem, setH_image hφ, diff_eq hW]

theorem rem_open (W : Window) : rem φ W ⊆ H ∧ IsOpen (H \ rem φ W) :=
  setH_open hφ W.isOpen.isClosed_compl

theorem measurable_rem : Measurable[_, hittingSigma] (rem φ) := by
  refine @measurable_generateFrom Window (Set ℂ) _ _ _ ?_
  rintro _ ⟨O, hO, hOH, rfl⟩
  have e : rem φ ⁻¹' {S | (S ∩ O).Nonempty} = {V : Window | (φ '' O \ points V).Nonempty} := by
    ext V
    refine (setH_hit hφ hOH).trans ?_
    rw [inter_comm]; rfl
  rw [e]
  exact MeasurableSpace.measurableSet_generateFrom ⟨_, image_open hφ hO hOH, rfl⟩

/-- The inverse chart is a conformal bijection of the window onto the open side. -/
theorem inv_side {W : Window} (hW : W ≤ U) {C : Set ℂ} (hC : C ⊆ points W) :
    IsConformalBijection (Function.invFunOn φ H) C (H ∩ φ ⁻¹' C) := by
  have hgl : ∀ z ∈ H, Function.invFunOn φ H (φ z) = z :=
    fun z hz => hφ.2.injOn.leftInvOn_invFunOn hz
  have hgd : DifferentiableOn ℂ (Function.invFunOn φ H) (points U) := by
    have h := SmallGammaGeodesics.CC.differentiableOn_leftInv QuantumZipper.isOpen_H
      hφ.1 hφ.2.injOn hgl
    have he : φ '' QuantumZipper.H = points U := hφ.2.image_eq
    rw [he] at h; exact h
  refine ⟨hgd.mono (hC.trans hW), fun w hw => ?_, fun a ha b hb e => ?_, fun x hx => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hφ.2.surjOn (hW (hC hw))
    rw [hgl x hx]; exact ⟨hx, hw⟩
  · obtain ⟨x, hx, rfl⟩ := hφ.2.surjOn (hW (hC ha))
    obtain ⟨y, hy, rfl⟩ := hφ.2.surjOn (hW (hC hb))
    rw [hgl x hx, hgl y hy] at e; rw [e]
  · exact ⟨φ x, hx.2, hgl x hx.1⟩

theorem side_connected {W : Window} (hW : W ≤ U) (hc : IsConnected (points W)) :
    IsConnected (H \ rem φ W) := by
  have h := inv_side hφ hW subset_rfl
  rw [compl_rem hφ hW, ← h.2.image_eq]
  exact hc.image _ h.1.continuousOn

theorem side_cells {W : Window} (hW : W ≤ U)
    (hs : ∀ y ∈ points W, IsSimplyConnected (connectedComponentIn (points W) y)) :
    ∀ y ∈ H \ rem φ W, IsSimplyConnected (connectedComponentIn (H \ rem φ W) y) := by
  intro y hy
  have hR := compl_rem hφ hW
  have hy' : y ∈ H ∩ φ ⁻¹' points W := hR ▸ hy
  set C := connectedComponentIn (points W) (φ y) with hCdef
  have hCW : C ⊆ points W := connectedComponentIn_subset _ _
  have h := inv_side hφ hW hCW
  have hyC : φ y ∈ C := mem_connectedComponentIn hy'.2
  have e : H ∩ φ ⁻¹' C = connectedComponentIn (H \ rem φ W) y := by
    apply Subset.antisymm
    · have hp : IsPreconnected (H ∩ φ ⁻¹' C) := by
        rw [← h.2.image_eq]
        exact isPreconnected_connectedComponentIn.image _ h.1.continuousOn
      refine hp.subset_connectedComponentIn ⟨hy'.1, hyC⟩ ?_
      rw [hR]; exact fun x hx => ⟨hx.1, hCW hx.2⟩
    · intro x hx
      have hs' : connectedComponentIn (H \ rem φ W) y ⊆ H ∩ φ ⁻¹' points W :=
        (connectedComponentIn_subset _ _).trans hR.le
      refine ⟨(hs' hx).1, ?_⟩
      have hp : IsPreconnected (φ '' connectedComponentIn (H \ rem φ W) y) :=
        isPreconnected_connectedComponentIn.image _
          (hφ.1.continuousOn.mono fun z hz => (hs' hz).1)
      refine hp.subset_connectedComponentIn ⟨y, mem_connectedComponentIn hy, rfl⟩ ?_ ⟨x, hx, rfl⟩
      rintro _ ⟨z, hz, rfl⟩; exact (hs' hz).2
  rw [← e]
  exact InteractingSLE.isSimplyConnected_of_isConformalBijection W.isOpen.connectedComponentIn h
    (hs _ hy'.2)

theorem side_harmonic {W : Window} (hW : W ≤ U) {v : ℂ → ℝ} (hv : Harmonic (points W) v) (c : ℝ) :
    InnerProductSpace.HarmonicOnNhd (fun y => v (φ y) - c) (H \ rem φ W) := by
  intro y hy
  rw [compl_rem hφ hW] at hy
  have ha : AnalyticAt ℂ φ y := hφ.1.analyticAt (QuantumZipper.isOpen_H.mem_nhds hy.1)
  exact (Lib.N4_1.harmonicAt_comp (hv _ hy.2) ha).sub (InnerProductSpace.harmonicAt_const c)

theorem side_mean {W : Window} (hW : W ≤ U) {g : Fld U} {v : ℂ → ℝ} (c : ℝ)
    (hv : Harmonic (points W) v)
    (hg : ∀ θ : Test U, tsupport θ ⊆ points W → g θ = ∫ z, v z * θ z)
    (ψ : HTest) (hψ : tsupport ψ ⊆ H \ rem φ W) :
    fieldH hφ c g ψ = ∫ y, (v (φ y) - c) * ψ y := by
  have hs : tsupport (confPushTest hφ ψ) ⊆ points W :=
    (InteractingSLE.WangWu.tsupport_confPushTest_subset hφ ψ).trans
      ((image_mono hψ).trans (image_rem hφ hW).le)
  rw [fieldH_apply, hg _ hs, integral_mul_confPushTest hφ ψ v,
    integral_mul_confPushTest hφ ψ (fun _ => c), ← integral_sub]
  · refine integral_congr_ae (ae_of_all _ fun y => ?_)
    show v (φ y) * ψ y - c * ψ y = _
    ring
  · have hc : ContinuousOn (fun y => v (φ y)) (H \ rem φ W) := fun y hy => by
      have h1 := (side_harmonic hφ hW hv 0 y hy).1.continuousAt
      simpa using h1.continuousWithinAt
    have hco : Continuous fun y => v (φ y) * ψ y := by
      rw [continuous_iff_continuousAt]
      intro y
      by_cases hy : y ∈ tsupport ψ
      · exact (hc.continuousAt ((rem_open hφ W).2.mem_nhds (hψ hy))).mul
          ψ.continuous.continuousAt
      · have h0 : (fun y => v (φ y) * ψ y) =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy] with z hz
          rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
        exact continuousAt_const.congr h0.symm
    exact hco.integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left
  · exact (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).const_mul c

theorem measurable_fieldH (c : ℝ) : Measurable (fieldH hφ c) := by
  refine measurable_distOn_iff.2 fun ψ => ?_
  simp only [fieldH_apply]
  exact (measurable_distOn_apply _).sub_const _

variable {Ω : Type} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {h g : Ω → Fld U} {W : Ω → Window}

/-- The full conditional law in the chart, for every test of the half-plane. -/
theorem side_cond (hF : P801.FullRecord (mΩ := mΩ) 𝒢 P U h g W) (hW : ∀ ω, W ω ≤ U) (c : ℝ) :
    InteractingSLE.IsCondZeroBoundaryGFF P 𝒢 (fun ω => H \ rem φ (W ω))
      fun ω => fieldH hφ c (h ω) - fieldH hφ c (g ω) := by
  intro ψ
  set θ := confPushTest hφ ψ with hθ
  have hle := hF.le
  have hG : ∀ ω, greenCov (points (W ω)) θ θ = greenCov (H \ rem φ (W ω)) ψ ψ := fun ω =>
    Lib.N4_1.greenCov_subdomain_transport hφ sdiff_subset (rem_open hφ _).2 (W ω).isOpen
      (image_rem hφ (hW ω)) ψ ψ
  have hGm : Measurable[𝒢] fun ω => greenCov (points (W ω)) θ θ := by
    simp_rw [hG]
    exact InteractingSLE.LocalExt.measurable_zeroGFFTestCov_compl_random
      ((measurable_rem hφ).comp hF.om) (fun ω => rem_open hφ _)
      (fun _ => measurable_const) fun _ => measurable_const
  have hG0 : ∀ ω, 0 ≤ greenCov (points (W ω)) θ θ := fun ω => by
    rw [hG]
    exact InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg (rem_open hφ _).2 sdiff_subset ψ
  have hcm : Measurable fun T : Fld U => cis (T θ) :=
    Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply θ)
  have hcis : ∀ u : ℝ, ‖cis u‖ ≤ 1 := fun u => (Complex.norm_exp_ofReal_mul_I u).le
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
  have hgθ : Measurable[𝒢] fun ω => g ω θ := (measurable_distOn_apply θ).comp hF.gm
  have hRm : Measurable[𝒢] fun ω => charGaussian (g ω θ) (greenCov (points (W ω)) θ θ) :=
    hcc.measurable.comp (hgθ.prodMk hGm)
  have hi : Integrable (fun ω => cis (h ω θ)) P :=
    (integrable_const (1 : ℝ)).mono' (hcm.comp hF.hm).aestronglyMeasurable
      (ae_of_all _ fun ω => hcis _)
  have hRi : Integrable (fun ω => charGaussian (g ω θ) (greenCov (points (W ω)) θ θ)) P :=
    (integrable_const (1 : ℝ)).mono' (hRm.mono hle le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω => P202.norm_charGaussian_le _ (hG0 ω))
  have h1 : P[fun ω => cis (h ω θ) | 𝒢] =ᵐ[P]
      fun ω => charGaussian (g ω θ) (greenCov (points (W ω)) θ θ) :=
    (ae_eq_condExp_of_forall_setIntegral_eq hle hi (fun s _ _ => hRi.integrableOn)
      (fun s hs _ => (hF.cond s hs θ).symm) hRm.stronglyMeasurable.aestronglyMeasurable).symm
  set Z : Ω → ℂ := fun ω => cis (-(g ω θ)) with hZ
  have hZm : Measurable[𝒢] Z := Lib.N27_1Fin.cis_cont.measurable.comp hgθ.neg
  have h2 := condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ) hle
    hZm.stronglyMeasurable hi 1 (ae_of_all P fun ω => hcis _)
  have e : (fun ω => Complex.exp (Complex.I *
      (((fieldH hφ c (h ω) - fieldH hφ c (g ω)) ψ : ℝ) : ℂ))) = fun ω => Z ω * cis (h ω θ) := by
    funext ω
    rw [show (fieldH hφ c (h ω) - fieldH hφ c (g ω)) ψ =
      fieldH hφ c (h ω) ψ - fieldH hφ c (g ω) ψ from rfl, fieldH_apply, fieldH_apply]
    simp only [hZ, cis]
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [e]
  refine h2.trans ?_
  filter_upwards [h1] with ω h3
  rw [h3]
  show Z ω * charGaussian _ _ = _
  rw [hG, hZ]
  simp only [cis, charGaussian]
  rw [← Complex.exp_add, Complex.ofReal_exp]
  congr 1; push_cast; ring

end CriticalFK.P1137
