import CriticalFK.P65Coordinates
import MoT.S03J1D

/-! A Borel, exactly dilation-invariant version of an observable.
Essential suprema avoid selecting a measurable invariant set of good fields. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P65

def safeScale (a : ℂ) : ℂ := if a = 0 then 1 else a

theorem safeScale_ne (a : ℂ) : safeScale a ≠ 0 := by
  by_cases ha : a = 0 <;> simp [safeScale, ha]

theorem measurable_safeScale : Measurable safeScale :=
  Measurable.ite (measurableSet_singleton 0) measurable_const measurable_id

def dilation (γ : ℝ) (h : PlaneField) (a : ℂ) : PlaneField :=
  MoT.chg γ ⊤ (MoT.mulChart (safeScale a)) h

theorem dilation_conf (a : ℂ) : MoT.Conf (MoT.mulChart (safeScale a)) ⊤ ⊤ := by
  have he : MoT.Sk03.simil (safeScale a) 0 = MoT.mulChart (safeScale a) := by
    funext z
    simp [MoT.Sk03.simil, MoT.mulChart]
  rw [← he]
  exact MoT.S03J1.conf_top (safeScale_ne a) 0

theorem measurable_dilation (γ : ℝ) :
    Measurable (fun x : PlaneField × ℂ => dilation γ x.1 x.2) := by
  apply MoT.S05M6.measurable_chg_family γ dilation_conf
  intro z _
  exact measurable_safeScale.mul_const z

theorem dilation_nonzero (γ : ℝ) (h : PlaneField) {a : ℂ} (ha : a ≠ 0) :
    dilation γ h a = MoT.chg γ ⊤ (MoT.mulChart a) h := by
  simp only [dilation, safeScale, if_neg ha]

theorem dilation_comp (γ : ℝ) (h : PlaneField) {a b : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    dilation γ (dilation γ h a) b = dilation γ h (a * b) := by
  rw [dilation, dilation, MoT.chg_comp γ (dilation_conf a) (dilation_conf b)]
  simp only [safeScale, if_neg ha, if_neg hb, dilation_nonzero γ h (mul_ne_zero ha hb)]
  congr 1
  funext z
  simp only [Function.comp_apply, MoT.mulChart, mul_assoc]

theorem quasiMeasurePreserving_complex_mul {a : ℂ} (ha : a ≠ 0) :
    Measure.QuasiMeasurePreserving (fun b : ℂ => a * b) volume volume := by
  let L : ℂ ≃ₗ[ℝ] ℂ := (LinearEquiv.smulOfNeZero ℂ ℂ a ha).restrictScalars ℝ
  have hL : LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) ≠ 0 := L.isUnit_det'.ne_zero
  refine ⟨measurable_const_mul a, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply (measurable_const_mul a) hs]
  have he := Measure.addHaar_preimage_linearMap (volume : Measure ℂ) hL s
  rw [h0, mul_zero] at he
  exact he

def invariantVersion (γ : ℝ) (F : PlaneField → ℝ≥0∞) (h : PlaneField) : ℝ≥0∞ :=
  essSup (fun a : ℂ => F (dilation γ h a)) volume

theorem measurable_invariantVersion (γ : ℝ) {F : PlaneField → ℝ≥0∞}
    (hF : Measurable F) : Measurable (invariantVersion γ F) := by
  have hf := hF.comp (measurable_dilation γ)
  apply measurable_of_Iic
  intro c
  have hm := measurable_measure_prodMk_left (ν := (volume : Measure ℂ))
    (measurableSet_lt (measurable_const (a := c)) hf)
  have he : invariantVersion γ F ⁻¹' Iic c =
      {h | volume (Prod.mk h ⁻¹' {x : PlaneField × ℂ | c < F (dilation γ x.1 x.2)}) = 0} := by
    ext h
    have hh : invariantVersion γ F h ≤ c ↔ ∀ᵐ a : ℂ, F (dilation γ h a) ≤ c :=
      ⟨fun hc => (ENNReal.ae_le_essSup _).mono fun _ hb => hb.trans hc,
        fun hc => essSup_le_of_ae_le _ hc⟩
    change invariantVersion γ F h ≤ c ↔ _
    rw [hh, ae_iff]
    simp only [not_le]
    rfl
  rw [he]
  exact hm (measurableSet_singleton 0)

theorem invariantVersion_le (γ : ℝ) (F : PlaneField → ℝ≥0∞)
    (h : PlaneField) {a : ℂ} (ha : a ≠ 0) :
    invariantVersion γ F (dilation γ h a) ≤ invariantVersion γ F h := by
  refine essSup_le_of_ae_le _ ?_
  have hh : ∀ᵐ b : ℂ, F (dilation γ h b) ≤ invariantVersion γ F h :=
    ENNReal.ae_le_essSup _
  filter_upwards [(quasiMeasurePreserving_complex_mul ha).ae hh,
    (show ∀ᵐ b : ℂ, b ≠ 0 from ae_iff.2 (by simp))] with b hb hb0
  rwa [dilation_comp γ h ha hb0]

theorem invariantVersion_dilation (γ : ℝ) (F : PlaneField → ℝ≥0∞)
    (h : PlaneField) {a : ℂ} (ha : a ≠ 0) :
    invariantVersion γ F (MoT.chg γ ⊤ (MoT.mulChart a) h) = invariantVersion γ F h := by
  rw [← dilation_nonzero γ h ha]
  apply le_antisymm (invariantVersion_le γ F h ha)
  have hh := invariantVersion_le γ F (dilation γ h a) (inv_ne_zero ha)
  rw [dilation_comp γ h ha (inv_ne_zero ha), mul_inv_cancel₀ ha,
    dilation_nonzero γ h one_ne_zero,
    show MoT.mulChart (1 : ℂ) = id by funext z; simp [MoT.mulChart], MoT.chg_id] at hh
  exact hh

theorem invariantVersion_eq (γ : ℝ) (F : PlaneField → ℝ≥0∞)
    (h : PlaneField) (hi : ∀ a : ℂ, a ≠ 0 →
      F (MoT.chg γ ⊤ (MoT.mulChart a) h) = F h) :
    invariantVersion γ F h = F h := by
  have he : (fun a : ℂ => F (dilation γ h a)) = fun _ => F h := by
    funext a
    exact hi (safeScale a) (safeScale_ne a)
  unfold invariantVersion
  rw [he]
  exact essSup_const' _

end CriticalFK.P65
