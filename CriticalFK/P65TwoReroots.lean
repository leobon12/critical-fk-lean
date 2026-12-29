import CriticalFK.P65ObservableAffine

/-! Rerooting each of the two distinguished ends. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P65
open ST2

theorem sphereArea_affine {γ : ℝ} {h : PlaneField} (hh : MoT.Anc.AreaRule γ ⊤ h)
    (a b : ℂ) (ha : a ≠ 0) :
    MoT.sphereArea γ (MoT.chg γ ⊤ (MoT.Sk03.simil a b) h) = MoT.sphereArea γ h :=
  congrArg ENNReal.toReal (area_total_affine hh a b ha)

theorem weighted_end_reroot (hR : S33.Reroot) {γ : ℝ} (hγ : Subcritical γ)
    {Φ : State → ℝ≥0∞} (hΦ : Measurable Φ)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ h, w (MoT.sphereArea γ h) * endObservable γ Φ h ∂MoT.sphereField γ (4 - γ ^ 2) =
    ∫⁻ h, w (MoT.sphereArea γ h) * firstObservable γ Φ h ∂MoT.sphereField γ (4 - γ ^ 2) := by
  let F := fun h => w (MoT.sphereArea γ h) * endObservable γ Φ h
  have hF : Measurable F := (hw.comp (MoT.S04C3.meas_sphere γ)).mul
    (measurable_endObservable γ hΦ)
  have hi : ∀ h : PlaneField, (∃ H : HMinusOne, localField (QGamma γ) H = h) →
      MoT.Anc.AreaRule γ ⊤ h → ∀ a : ℂ, a ≠ 0 →
        F (MoT.chg γ ⊤ (MoT.mulChart a) h) = F h := by
    intro h hr hh a ha
    dsimp only [F]
    rw [endObservable_dilation hΦ hr hh a ha]
    congr 2
    have he : MoT.Sk03.simil a 0 = MoT.mulChart a := by
      funext z
      simp [MoT.Sk03.simil, MoT.mulChart]
    rw [← he, sphereArea_affine hh a 0 ha]
  rw [reroot_normalized hR hγ F hF hi]
  apply lintegral_congr_ae
  apply sphereField_ae_eq hγ
    ((measurable_total γ).inv.mul (measurable_translate_integral γ hF))
    ((hw.comp (MoT.S04C3.meas_sphere γ)).mul (measurable_firstObservable γ hΦ))
  intro h hr hh _ _
  change (total γ h)⁻¹ * (∫⁻ x, F (translate γ h x) ∂MoT.planeArea γ h) = _
  have he (x : ℂ) : F (translate γ h x) = w (MoT.sphereArea γ h) *
      ∫⁻ z, markedObservable γ Φ h ![pt x, z, pole] ∂normalizedArea γ h := by
    dsimp only [F]
    rw [translate_eq, sphereArea_affine hh 1 x one_ne_zero,
      endObservable_affine hΦ hr hh 1 x one_ne_zero]
  simp_rw [he]
  have hm : Measurable (fun x : Sphere => ∫⁻ z,
      markedObservable γ Φ h ![x, z, pole] ∂normalizedArea γ h) :=
    (measurable_marked_pair γ hΦ h pole).lintegral_prod_right'
  have hmp : Measurable (fun x : ℂ => ∫⁻ z, markedObservable γ Φ h ![pt x, z, pole] ∂normalizedArea γ h) := hm.comp P11.measurable_pt
  rw [lintegral_const_mul _ hmp]
  change (total γ h)⁻¹ * (w (MoT.sphereArea γ h) * _) =
    w (MoT.sphereArea γ h) * (∫⁻ x, _ ∂normalizedArea γ h)
  rw [normalizedArea_lintegral γ h hm]
  exact mul_left_comm _ _ _

theorem weighted_last_reroot (hR : S33.Reroot) {γ : ℝ} (hγ : Subcritical γ)
    {Φ : State → ℝ≥0∞} (hΦ : Measurable Φ)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ h, w (MoT.sphereArea γ h) * lastObservable γ Φ h ∂MoT.sphereField γ (4 - γ ^ 2) =
    ∫⁻ h, w (MoT.sphereArea γ h) * allObservable γ Φ h ∂MoT.sphereField γ (4 - γ ^ 2) := by
  let F := fun h => w (MoT.sphereArea γ h) * lastObservable γ Φ h
  have hF : Measurable F := (hw.comp (MoT.S04C3.meas_sphere γ)).mul
    (measurable_lastObservable γ hΦ)
  have hi : ∀ h : PlaneField, (∃ H : HMinusOne, localField (QGamma γ) H = h) →
      MoT.Anc.AreaRule γ ⊤ h → ∀ a : ℂ, a ≠ 0 →
        F (MoT.chg γ ⊤ (MoT.mulChart a) h) = F h := by
    intro h hr hh a ha
    dsimp only [F]
    rw [lastObservable_dilation hΦ hr hh a ha]
    congr 2
    have he : MoT.Sk03.simil a 0 = MoT.mulChart a := by
      funext z
      simp [MoT.Sk03.simil, MoT.mulChart]
    rw [← he, sphereArea_affine hh a 0 ha]
  rw [reroot_normalized hR hγ F hF hi]
  apply lintegral_congr_ae
  apply sphereField_ae_eq hγ
    ((measurable_total γ).inv.mul (measurable_translate_integral γ hF))
    ((hw.comp (MoT.S04C3.meas_sphere γ)).mul (measurable_allObservable γ hΦ))
  intro h hr hh _ _
  change (total γ h)⁻¹ * (∫⁻ x, F (translate γ h x) ∂MoT.planeArea γ h) = _
  have he (r : ℂ) : F (translate γ h r) = w (MoT.sphereArea γ h) *
      ∫⁻ x, ∫⁻ z, markedObservable γ Φ h ![x, z, pt r]
        ∂normalizedArea γ h ∂normalizedArea γ h := by
    dsimp only [F]
    rw [translate_eq, sphereArea_affine hh 1 r one_ne_zero]
    unfold lastObservable
    rw [twoObservable_affine hΦ hr hh 1 r one_ne_zero (pt 0), affineMap_pt]
    simp only [mul_zero, zero_add]
  simp_rw [he]
  have hm : Measurable (fun r : Sphere => ∫⁻ x, ∫⁻ z,
      markedObservable γ Φ h ![x, z, r] ∂normalizedArea γ h ∂normalizedArea γ h) := by
    convert (measurable_twoObservable γ hΦ).comp
      (measurable_const.prodMk (measurable_id : Measurable (id : Sphere → Sphere))) using 1
    rfl
  have hmp : Measurable (fun r : ℂ => ∫⁻ x, ∫⁻ z, markedObservable γ Φ h ![x, z, pt r] ∂normalizedArea γ h ∂normalizedArea γ h) := hm.comp P11.measurable_pt
  rw [lintegral_const_mul _ hmp]
  change (total γ h)⁻¹ * (w (MoT.sphereArea γ h) * _) =
    w (MoT.sphereArea γ h) * (∫⁻ r, _ ∂normalizedArea γ h)
  rw [normalizedArea_lintegral γ h hm]
  exact mul_left_comm _ _ _

end CriticalFK.P65
