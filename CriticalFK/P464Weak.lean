import CriticalFK.P25Meas

/-! P464, `Q13_grid`, 1: charts which are conformal and injective in the open half-plane only (nothing at the boundary), and the identities of
P25 seen through them. The chart of the domain which remains after the stopped trunk is of this kind: points of the trunk have two sides. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open QuantumZipper (zeroGFFTestCov)
open scoped ENNReal ContDiff
namespace CriticalFK.P464
open P25 (gc norm_gc exists_cut tendsto_gc)

/-- A conformal chart of a part of the half-plane. -/
structure Wk (f : ℂ → ℂ) : Prop where
  maps : MapsTo f H H
  inj : InjOn f H
  diff : DifferentiableOn ℂ f H

/-- The image. -/
def Vw (f : ℂ → ℂ) : Set ℂ := f '' H

/-- The inverse. -/
def ivw (f : ℂ → ℂ) : ℂ → ℂ := Function.invFunOn f H

theorem Wk.injOn {f : ℂ → ℂ} (hf : Wk f) : InjOn f H := hf.inj

theorem Wk.V_sub {f : ℂ → ℂ} (hf : Wk f) : Vw f ⊆ H := hf.maps.image_subset

theorem Wk.open_image {f : ℂ → ℂ} (hf : Wk f) {O : Set ℂ} (hO : IsOpen O) (hOH : O ⊆ H) : IsOpen (f '' O) :=
  P25.Disc.isOpen_image hO (hf.diff.mono hOH) (hf.injOn.mono hOH)

theorem Wk.V_open {f : ℂ → ℂ} (hf : Wk f) : IsOpen (Vw f) := hf.open_image QuantumZipper.isOpen_H subset_rfl

theorem wk_id : Wk fun z => z := ⟨fun _ h => h, fun _ _ _ _ h => h, differentiableOn_id⟩

theorem Vw_id : Vw (fun z => z) = H := image_id' H

theorem wk_gd {f : SphereMap} (hf : P25.Gd f) : Wk (localCoord f) := ⟨fun _ hz => (hf.coe hz).1, hf.injOn, hf.diff⟩

theorem Wk.comp {f g : ℂ → ℂ} (hf : Wk f) (hg : Wk g) : Wk (f ∘ g) :=
  ⟨hf.maps.comp hg.maps, hf.inj.comp hg.inj hg.maps, hf.diff.comp hg.diff hg.maps⟩

theorem Vw_comp {f g : ℂ → ℂ} : Vw (f ∘ g) = f '' Vw g := image_comp _ _ _

theorem Wk.iv_co {f : ℂ → ℂ} (hf : Wk f) {z : ℂ} (hz : z ∈ H) : ivw f (f z) = z :=
  hf.injOn.leftInvOn_invFunOn hz

theorem ivw_mem {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ Vw f) : ivw f z ∈ H ∧ f (ivw f z) = z :=
  ⟨Function.invFunOn_mem hz, Function.invFunOn_eq hz⟩

theorem ivw_comp {f g : ℂ → ℂ} (hf : Wk f) (hg : Wk g) {z : ℂ} (hz : z ∈ Vw (f ∘ g)) :
    ivw (f ∘ g) z = ivw g (ivw f z) := by
  obtain ⟨w, hw, rfl⟩ := hz
  rw [(hf.comp hg).iv_co hw, Function.comp_apply, hf.iv_co (hg.maps hw), hg.iv_co hw]

theorem Wk.cont_iv {f : ℂ → ℂ} (hf : Wk f) : ContinuousOn (ivw f) (Vw f) :=
  (SmallGammaGeodesics.CC.differentiableOn_leftInv QuantumZipper.isOpen_H hf.diff hf.injOn
    (fun _ hz => hf.injOn.leftInvOn_invFunOn hz)).continuousOn

theorem Wk.disj {f : ℂ → ℂ} (hf : Wk f) {A A' : Set ℂ} (hA : A ⊆ H) (hA' : A' ⊆ H) (h : Disjoint A A') :
    Disjoint (f '' A) (f '' A') := by
  refine disjoint_left.2 ?_
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
  exact disjoint_left.1 h ha (hf.injOn (hA' hb) (hA ha) e ▸ hb)

/-- The cell as an open set. -/
def VOw {f : ℂ → ℂ} (hf : Wk f) : Opens ℂ := ⟨Vw f, hf.V_open⟩

theorem Wk.conf {f : ℂ → ℂ} (hf : Wk f) : IsConformalBijection f hWin (VOw hf) :=
  ⟨hf.diff, hf.injOn.bijOn_image⟩

/-- The pulled back test. -/
theorem gc_pushW {f : ℂ → ℂ} (hf : Wk f) {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H) (m : ℂ → ℝ)
    (θ : HTest) (ψ : HTest) (hψ : ∀ z, ψ z = confPushTest hf.conf θ z) :
    gc (f '' D) (fun z => m (ivw f z)) ψ = gc D m θ := by
  have hE := hf.open_image hD hDH
  have e0 : (ψ : ℂ → ℝ) = confPushTest hf.conf θ := funext hψ
  have e1 : zeroGFFTestCov (f '' D) ψ ψ = zeroGFFTestCov D θ θ := by
    rw [e0]
    exact N4_1.greenCov_subdomain_transport hf.conf hDH hD hE rfl θ θ
  have e2 : ∫ z in f '' D, m (ivw f z) * ψ z = ∫ z in D, m z * θ z := by
    rw [← integral_indicator hE.measurableSet, ← integral_indicator hD.measurableSet]
    have h := SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest hf.conf θ
      ((f '' D).indicator fun z => m (ivw f z))
    have h1 : ∀ z, (f '' D).indicator (fun z => m (ivw f z) * ψ z) z =
        (f '' D).indicator (fun z => m (ivw f z)) z * confPushTest hf.conf θ z := fun z => by
      by_cases hz : z ∈ f '' D
      · rw [indicator_of_mem hz, indicator_of_mem hz, hψ]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]
    simp_rw [h1]
    rw [h]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show (f '' D).indicator (fun z => m (ivw f z)) (f x) * θ x =
      D.indicator (fun z => m z * θ z) x
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx, indicator_of_mem (mem_image_of_mem _ hx), hf.iv_co (hDH hx)]
    · rw [indicator_of_notMem hx]
      by_cases hxH : x ∈ H
      · rw [indicator_of_notMem, zero_mul]
        rintro ⟨y, hy, e⟩
        exact hx (hf.injOn (hDH hy) hxH e ▸ hy)
      · rw [image_eq_zero_of_notMem_tsupport fun h => hxH (θ.tsupport_subset h), mul_zero]
  rw [gc, gc, e1, e2]

/-- **An identity of characters in the half-plane, seen in a cell.** -/
theorem pushW {f : ℂ → ℂ} (hf : Wk f) {C : Type} [MeasurableSpace C] {μ : Measure C}
    [IsProbabilityMeasure μ] {D : C → Set ℂ} {m : C → ℂ → ℝ} {m0 : ℂ → ℝ} {B : ℝ}
    (hD : ∀ᵐ c ∂μ, IsOpen (D c) ∧ D c ⊆ H ∧ Measurable (m c) ∧ ∀ z ∈ D c, |m c z| ≤ B)
    (hm0 : Measurable m0) (hB0 : ∀ z ∈ H, |m0 z| ≤ B)
    (hid : ∀ Φ : HTest, AEStronglyMeasurable (fun c => gc (D c) (m c) Φ) μ ∧
      ∫ c, gc (D c) (m c) Φ ∂μ = gc H m0 Φ) (Φ : HTest) :
    AEStronglyMeasurable (fun c => gc (f '' D c) (fun z => m c (ivw f z)) Φ) μ ∧
      ∫ c, gc (f '' D c) (fun z => m c (ivw f z)) Φ ∂μ =
        gc (Vw f) (fun z => m0 (ivw f z)) Φ := by
  have hne : ((VOw hf : Opens ℂ) : Set ℂ)ᶜ.Nonempty := ⟨0, fun h => by
    have : (0 : ℝ) < (0 : ℂ).im := hf.V_sub h
    simp at this⟩
  obtain ⟨χ, h1, h2⟩ := exists_cut hne Φ
  have hsub : ∀ n, tsupport (χ n : ℂ → ℝ) ⊆ H := fun n => (χ n).tsupport_subset.trans hf.V_sub
  set ψ : ℕ → HTest := fun n => ⟨χ n, (χ n).contDiff, (χ n).hasCompactSupport, hsub n⟩
  set θ : ℕ → HTest := fun n => confPushTest
    (SupercriticalConformalCovariance.BiLip.PortRev.inverse_conformal hf.conf) (χ n)
  have hψ : ∀ n z, ψ n z = confPushTest hf.conf (θ n) z := fun n z => by
    rw [SupercriticalConformalCovariance.BiLip.PortRev.confPushTest_inverse_right hf.conf (χ n)]
    rfl
  have hmiv : ∀ {g : ℂ → ℝ}, Measurable g → ∀ {E : Set ℂ}, IsOpen E → E ⊆ Vw f →
      AEStronglyMeasurable (fun z => g (ivw f z)) (volume.restrict E) := fun hg E hE hEV =>
    (hg.comp_aemeasurable ((hf.cont_iv.mono hEV).aemeasurable hE.measurableSet)).aestronglyMeasurable
  have hlim : ∀ᵐ c ∂μ, Tendsto
      (fun n => gc (f '' D c) (fun z => m c (ivw f z)) (ψ n)) atTop
      (𝓝 (gc (f '' D c) (fun z => m c (ivw f z)) Φ)) := by
    filter_upwards [hD] with c hc
    have hE := hf.open_image hc.1 hc.2.1
    have hEV : f '' D c ⊆ Vw f := image_mono hc.2.1
    refine tendsto_gc hE (hEV.trans hf.V_sub) (hmiv hc.2.2.1 hE hEV) (C := B) ?_ Φ ψ h1
      fun z hz => tendsto_const_nhds.congr' ((h2 z (hEV hz)).mono fun n hn => hn.symm)
    rintro _ ⟨x, hx, rfl⟩
    rw [hf.iv_co (hc.2.1 hx)]; exact hc.2.2.2 x hx
  have hlim0 : Tendsto (fun n => gc (Vw f) (fun z => m0 (ivw f z)) (ψ n)) atTop
      (𝓝 (gc (Vw f) (fun z => m0 (ivw f z)) Φ)) :=
    tendsto_gc hf.V_open hf.V_sub (hmiv hm0 hf.V_open subset_rfl) (C := B)
      (fun z hz => hB0 _ (ivw_mem hz).1) Φ ψ h1
      fun z hz => tendsto_const_nhds.congr' ((h2 z hz).mono fun n hn => hn.symm)
  have heq : ∀ n, (fun c => gc (f '' D c) (fun z => m c (ivw f z)) (ψ n)) =ᵐ[μ]
      fun c => gc (D c) (m c) (θ n) := fun n => by
    filter_upwards [hD] with c hc using gc_pushW hf hc.1 hc.2.1 (m c) (θ n) (ψ n) (hψ n)
  have hms : ∀ n, AEStronglyMeasurable
      (fun c => gc (f '' D c) (fun z => m c (ivw f z)) (ψ n)) μ := fun n =>
    (hid (θ n)).1.congr (heq n).symm
  refine ⟨aestronglyMeasurable_of_tendsto_ae _ hms hlim, ?_⟩
  have h3 := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hms (integrable_const _)
    (fun n => by
      filter_upwards [hD] with c hc
      exact norm_gc (hf.open_image hc.1 hc.2.1) ((image_mono hc.2.1).trans hf.V_sub) _ _) hlim
  refine tendsto_nhds_unique h3 (hlim0.congr fun n => ?_)
  rw [integral_congr_ae (heq n), (hid (θ n)).2]
  exact gc_pushW hf QuantumZipper.isOpen_H subset_rfl m0 (θ n) (ψ n) (hψ n)

end CriticalFK.P464
