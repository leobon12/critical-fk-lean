import CriticalFK.P25DiscKoebe
import CriticalFK.P25Add
import CriticalFK.P25Star
import IGBlueprint.Lib.N4_1NoiseTransport
import SupercriticalConformalCovariance.BiLip.Port.Inverse
import InteractingSLE.Spec.Sobolev.GFFRegularity

/-! P25, existence: charts of cells, and the identity of one level line seen in a cell. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open QuantumZipper (zeroGFFTestCov)
open scoped ENNReal ContDiff
namespace CriticalFK.P25

/-- A chart of a cell: conformal, continuous and injective up to the boundary. -/
structure Gd (f : SphereMap) : Prop where
  cont : ContinuousOn f (closure half)
  inj : InjOn f (closure half)
  maps : MapsTo f half half
  diff : DifferentiableOn ℂ (localCoord f) H

/-- The cell of a chart. -/
def V (f : SphereMap) : Set ℂ := localCoord f '' H

/-- The inverse of a chart. -/
def iv (f : SphereMap) : ℂ → ℂ := Function.invFunOn (localCoord f) H

theorem Gd.coe {f : SphereMap} (hf : Gd f) {z : ℂ} (hz : z ∈ H) :
    localCoord f z ∈ H ∧ f (pt z) = pt (localCoord f z) := by
  obtain ⟨w, hw, e⟩ := hf.maps ⟨z, hz, rfl⟩
  have h : localCoord f z = w := congrArg value e.symm
  exact ⟨h ▸ hw, by rw [h, e]⟩

theorem Gd.injOn {f : SphereMap} (hf : Gd f) : InjOn (localCoord f) H := fun a ha b hb e => by
  have h := hf.inj (subset_closure ⟨a, ha, rfl⟩) (subset_closure ⟨b, hb, rfl⟩)
    (by rw [(hf.coe ha).2, (hf.coe hb).2, e])
  exact OnePoint.coe_injective h

theorem Gd.V_sub {f : SphereMap} (hf : Gd f) : V f ⊆ H := by
  rintro _ ⟨z, hz, rfl⟩; exact (hf.coe hz).1

theorem Gd.open_image {f : SphereMap} (hf : Gd f) {O : Set ℂ} (hO : IsOpen O) (hOH : O ⊆ H) :
    IsOpen (localCoord f '' O) :=
  Disc.isOpen_image hO (hf.diff.mono hOH) (hf.injOn.mono hOH)

theorem Gd.V_open {f : SphereMap} (hf : Gd f) : IsOpen (V f) :=
  hf.open_image QuantumZipper.isOpen_H subset_rfl

theorem gd_id : Gd id where
  cont := continuousOn_id
  inj := injOn_id _
  maps := mapsTo_id _
  diff := differentiableOn_id

theorem V_id : V id = H := by
  show (fun z => z) '' H = H
  exact image_id' H

theorem Gd.comp {f g : SphereMap} (hf : Gd f) (hg : Gd g) : Gd (f ∘ g) := by
  have hc : MapsTo g (closure half) (closure half) := fun x hx =>
    (closure_mono (image_subset_iff.2 hg.maps) : closure (g '' half) ⊆ closure half)
      (hg.cont.image_closure ⟨x, hx, rfl⟩)
  refine ⟨hf.cont.comp hg.cont hc, hf.inj.comp hg.inj hc, hf.maps.comp hg.maps, ?_⟩
  refine (hf.diff.comp hg.diff fun z hz => (hg.coe hz).1).congr fun z hz => ?_
  show value (f (g (pt z))) = value (f (pt (localCoord g z)))
  rw [(hg.coe hz).2]

theorem comp_coord {f g : SphereMap} (hg : Gd g) {z : ℂ} (hz : z ∈ H) :
    localCoord (f ∘ g) z = localCoord f (localCoord g z) := by
  show value (f (g (pt z))) = value (f (pt (localCoord g z)))
  rw [(hg.coe hz).2]

theorem V_comp {f g : SphereMap} (hg : Gd g) : V (f ∘ g) = localCoord f '' V g := by
  unfold V
  rw [image_image]
  exact image_congr fun z hz => comp_coord hg hz

theorem Gd.iv_coord {f : SphereMap} (hf : Gd f) {z : ℂ} (hz : z ∈ H) : iv f (localCoord f z) = z :=
  hf.injOn.leftInvOn_invFunOn hz

theorem iv_mem {f : SphereMap} {z : ℂ} (hz : z ∈ V f) : iv f z ∈ H ∧ localCoord f (iv f z) = z :=
  ⟨Function.invFunOn_mem hz, Function.invFunOn_eq hz⟩

theorem Gd.cont_iv {f : SphereMap} (hf : Gd f) : ContinuousOn (iv f) (V f) := by
  have h := SmallGammaGeodesics.CC.differentiableOn_leftInv QuantumZipper.isOpen_H hf.diff hf.injOn
    (fun z hz => hf.injOn.leftInvOn_invFunOn hz)
  exact h.continuousOn

/-- The Gaussian character with the mean `m` on the open set `D`. -/
def gc (D : Set ℂ) (m : ℂ → ℝ) (Φ : HTest) : ℂ :=
  Complex.exp (Complex.I * ((∫ z in D, m z * Φ z : ℝ) : ℂ) -
    ((1 / 2 * zeroGFFTestCov D Φ Φ : ℝ) : ℂ))

theorem norm_gc {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H) (m : ℂ → ℝ) (Φ : HTest) :
    ‖gc D m Φ‖ ≤ 1 := by
  rw [gc, Complex.norm_exp, Real.exp_le_one_iff]
  have h := InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg hD hDH Φ
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, zero_sub]
  linarith

/-- Cutoffs of a test in an open set. -/
theorem exists_cut {W : Opens ℂ} (hW : (W : Set ℂ)ᶜ.Nonempty) (Φ : HTest) :
    ∃ ψ : ℕ → Test W, (∀ n z, |Φ z - ψ n z| ≤ |Φ z|) ∧ ∀ z ∈ W, ∀ᶠ n in atTop, ψ n z = Φ z := by
  set K : ℕ → Set ℂ := fun n => closedBall 0 n ∩ {z | 1 / ((n : ℝ) + 1) ≤ infDist z (W : Set ℂ)ᶜ}
  have hK : ∀ n, IsCompact (K n) := fun n => (isCompact_closedBall 0 (n : ℝ)).inter_right
    (isClosed_le continuous_const (continuous_infDist_pt _))
  have hKW : ∀ n, K n ⊆ W := fun n z hz => by
    by_contra h
    have h1 := hz.2
    rw [mem_ofPred, infDist_zero_of_mem h] at h1
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose χ h01 h1 using fun n => InteractingSLE.Sobolev.exists_cutoff_testOn (hK n) (hKW n)
  have hs : ∀ n, tsupport (fun z => Φ z * χ n z) ⊆ W := fun n =>
    (tsupport_mul_subset_right).trans (χ n).tsupport_subset
  refine ⟨fun n => ⟨fun z => Φ z * χ n z, Φ.contDiff.mul (χ n).contDiff,
    (χ n).hasCompactSupport.mul_left, hs n⟩, fun n z => ?_, fun z hz => ?_⟩
  · show |Φ z - Φ z * χ n z| ≤ |Φ z|
    rw [show Φ z - Φ z * χ n z = Φ z * (1 - χ n z) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.2 (h01 n z).2)]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [(h01 n z).1])
  · have hd : 0 < infDist z (W : Set ℂ)ᶜ :=
      (W.isOpen.isClosed_compl.notMem_iff_infDist_pos hW).1 (by simpa using hz)
    obtain ⟨n₁, hn₁⟩ := exists_nat_ge ‖z‖
    obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt hd
    filter_upwards [eventually_ge_atTop (max n₁ n₂)] with n hn
    show Φ z * χ n z = Φ z
    rw [h1 n (show z ∈ K n from ⟨?_, ?_⟩), Pi.one_apply, mul_one]
    · rw [mem_closedBall, dist_zero_right]
      exact hn₁.trans (by exact_mod_cast (le_max_left _ _).trans hn)
    · refine le_trans ?_ hn₂.le
      have : (n₂ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
      exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- The cell as an open set. -/
def VO {f : SphereMap} (hf : Gd f) : Opens ℂ := ⟨V f, hf.V_open⟩

theorem Gd.conf {f : SphereMap} (hf : Gd f) : IsConformalBijection (localCoord f) hWin (VO hf) :=
  ⟨hf.diff, hf.injOn.bijOn_image⟩

/-- The pulled back test. -/
theorem gc_push {f : SphereMap} (hf : Gd f) {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H) (m : ℂ → ℝ)
    (θ : HTest) (ψ : HTest) (hψ : ∀ z, ψ z = confPushTest hf.conf θ z) :
    gc (localCoord f '' D) (fun z => m (iv f z)) ψ = gc D m θ := by
  have hE := hf.open_image hD hDH
  have e0 : (ψ : ℂ → ℝ) = confPushTest hf.conf θ := funext hψ
  have e1 : zeroGFFTestCov (localCoord f '' D) ψ ψ = zeroGFFTestCov D θ θ := by
    rw [e0]
    exact N4_1.greenCov_subdomain_transport hf.conf hDH hD hE rfl θ θ
  have e2 : ∫ z in localCoord f '' D, m (iv f z) * ψ z = ∫ z in D, m z * θ z := by
    rw [← integral_indicator hE.measurableSet, ← integral_indicator hD.measurableSet]
    have h := SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest hf.conf θ
      ((localCoord f '' D).indicator fun z => m (iv f z))
    have h1 : ∀ z, (localCoord f '' D).indicator (fun z => m (iv f z) * ψ z) z =
        (localCoord f '' D).indicator (fun z => m (iv f z)) z * confPushTest hf.conf θ z := fun z => by
      by_cases hz : z ∈ localCoord f '' D
      · rw [indicator_of_mem hz, indicator_of_mem hz, hψ]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]
    simp_rw [h1]
    rw [h]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show (localCoord f '' D).indicator (fun z => m (iv f z)) (localCoord f x) * θ x =
      D.indicator (fun z => m z * θ z) x
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx, indicator_of_mem (mem_image_of_mem _ hx), hf.iv_coord (hDH hx)]
    · rw [indicator_of_notMem hx]
      by_cases hxH : x ∈ H
      · rw [indicator_of_notMem, zero_mul]
        rintro ⟨y, hy, e⟩
        exact hx (hf.injOn (hDH hy) hxH e ▸ hy)
      · rw [image_eq_zero_of_notMem_tsupport fun h => hxH (θ.tsupport_subset h), mul_zero]
  rw [gc, gc, e1, e2]

/-- The characters depend continuously on the test. -/
theorem tendsto_gc {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H) {m : ℂ → ℝ}
    (hm : AEStronglyMeasurable m (volume.restrict D)) {C : ℝ} (hC : ∀ z ∈ D, |m z| ≤ C) (Φ : HTest)
    (ψ : ℕ → HTest) (hle : ∀ n z, |Φ z - ψ n z| ≤ |Φ z|)
    (hlim : ∀ z ∈ D, Tendsto (fun n => ψ n z) atTop (𝓝 (Φ z))) :
    Tendsto (fun n => gc D m (ψ n)) atTop (𝓝 (gc D m Φ)) := by
  have hl : ∀ᵐ z ∂volume.restrict D, Tendsto (fun n => ψ n z) atTop (𝓝 (Φ z)) :=
    (ae_restrict_iff' hD.measurableSet).2 (ae_of_all _ hlim)
  have h1 := (tendsto_green hD hDH Φ ψ hle hl).2
  have h2 : Tendsto (fun n => ∫ z in D, m z * ψ n z) atTop (𝓝 (∫ z in D, m z * Φ z)) := by
    have hb : ∀ n z, |ψ n z| ≤ 2 * |Φ z| := fun n z => by
      have h := abs_sub_abs_le_abs_sub (ψ n z) (Φ z)
      rw [abs_sub_comm] at h
      linarith [hle n z]
    refine tendsto_integral_of_dominated_convergence (fun z => C * (2 * |Φ z|))
      (fun n => hm.mul (ψ n).continuous.aestronglyMeasurable) ?_ (fun n => ?_) ?_
    · exact (((Φ.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport).abs.const_mul 2
        ).const_mul C).integrableOn
    · refine (ae_restrict_iff' hD.measurableSet).2 (ae_of_all _ fun z hz => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hC z hz) (hb n z) (abs_nonneg _) ((abs_nonneg _).trans (hC z hz))
    · filter_upwards [hl] with z hz using hz.const_mul _
  unfold gc
  refine (Complex.continuous_exp.tendsto _).comp ?_
  exact ((Complex.continuous_ofReal.tendsto _).comp h2 |>.const_mul Complex.I).sub
    ((Complex.continuous_ofReal.tendsto _).comp (h1.const_mul _))

/-- **An identity of characters in the half-plane, seen in a cell.** -/
theorem push {f : SphereMap} (hf : Gd f) {C : Type} [MeasurableSpace C] {μ : Measure C}
    [IsProbabilityMeasure μ] {D : C → Set ℂ} {m : C → ℂ → ℝ} {m0 : ℂ → ℝ} {B : ℝ}
    (hD : ∀ᵐ c ∂μ, IsOpen (D c) ∧ D c ⊆ H ∧ Measurable (m c) ∧ ∀ z ∈ D c, |m c z| ≤ B)
    (hm0 : Measurable m0) (hB0 : ∀ z ∈ H, |m0 z| ≤ B)
    (hid : ∀ Φ : HTest, AEStronglyMeasurable (fun c => gc (D c) (m c) Φ) μ ∧
      ∫ c, gc (D c) (m c) Φ ∂μ = gc H m0 Φ) (Φ : HTest) :
    AEStronglyMeasurable (fun c => gc (localCoord f '' D c) (fun z => m c (iv f z)) Φ) μ ∧
      ∫ c, gc (localCoord f '' D c) (fun z => m c (iv f z)) Φ ∂μ =
        gc (V f) (fun z => m0 (iv f z)) Φ := by
  have hne : ((VO hf : Opens ℂ) : Set ℂ)ᶜ.Nonempty := ⟨0, fun h => by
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
  have hmiv : ∀ {g : ℂ → ℝ}, Measurable g → ∀ {E : Set ℂ}, IsOpen E → E ⊆ V f →
      AEStronglyMeasurable (fun z => g (iv f z)) (volume.restrict E) := fun hg E hE hEV =>
    (hg.comp_aemeasurable ((hf.cont_iv.mono hEV).aemeasurable hE.measurableSet)).aestronglyMeasurable
  have hlim : ∀ᵐ c ∂μ, Tendsto
      (fun n => gc (localCoord f '' D c) (fun z => m c (iv f z)) (ψ n)) atTop
      (𝓝 (gc (localCoord f '' D c) (fun z => m c (iv f z)) Φ)) := by
    filter_upwards [hD] with c hc
    have hE := hf.open_image hc.1 hc.2.1
    have hEV : localCoord f '' D c ⊆ V f := image_mono hc.2.1
    refine tendsto_gc hE (hEV.trans hf.V_sub) (hmiv hc.2.2.1 hE hEV) (C := B) ?_ Φ ψ h1
      fun z hz => tendsto_const_nhds.congr' ((h2 z (hEV hz)).mono fun n hn => hn.symm)
    rintro _ ⟨x, hx, rfl⟩
    rw [hf.iv_coord (hc.2.1 hx)]; exact hc.2.2.2 x hx
  have hlim0 : Tendsto (fun n => gc (V f) (fun z => m0 (iv f z)) (ψ n)) atTop
      (𝓝 (gc (V f) (fun z => m0 (iv f z)) Φ)) :=
    tendsto_gc hf.V_open hf.V_sub (hmiv hm0 hf.V_open subset_rfl) (C := B)
      (fun z hz => hB0 _ (iv_mem hz).1) Φ ψ h1
      fun z hz => tendsto_const_nhds.congr' ((h2 z hz).mono fun n hn => hn.symm)
  have heq : ∀ n, (fun c => gc (localCoord f '' D c) (fun z => m c (iv f z)) (ψ n)) =ᵐ[μ]
      fun c => gc (D c) (m c) (θ n) := fun n => by
    filter_upwards [hD] with c hc using gc_push hf hc.1 hc.2.1 (m c) (θ n) (ψ n) (hψ n)
  have hms : ∀ n, AEStronglyMeasurable
      (fun c => gc (localCoord f '' D c) (fun z => m c (iv f z)) (ψ n)) μ := fun n =>
    (hid (θ n)).1.congr (heq n).symm
  refine ⟨aestronglyMeasurable_of_tendsto_ae _ hms hlim, ?_⟩
  have h3 := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hms (integrable_const _)
    (fun n => by
      filter_upwards [hD] with c hc
      exact norm_gc (hf.open_image hc.1 hc.2.1) ((image_mono hc.2.1).trans hf.V_sub) _ _) hlim
  refine tendsto_nhds_unique h3 (hlim0.congr fun n => ?_)
  rw [integral_congr_ae (heq n), (hid (θ n)).2]
  exact gc_push hf QuantumZipper.isOpen_H subset_rfl m0 (θ n) (ψ n) (hψ n)

end CriticalFK.P25
