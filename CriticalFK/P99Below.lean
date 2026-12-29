import CriticalFK.P99Line
import CriticalFK.P91Field
import MoT.S33P1B
import MoT.S24N9BD
import MoT.S05M4E

/-! P99: below the critical value the disk with a third mark has the same law after both ends are resampled. The third
mark fixes the scale, so the statement is one for fields and not for surfaces. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6 MoT.For MoT.S33P1
open scoped ENNReal NNReal Classical

namespace CriticalFK.P99
open CriticalFK.S04

theorem third_mark (a b x : ℝ) : third a b (markReal a b x) = x := by unfold third markReal; simp

/-- What is known of the disk holds at every length. -/
theorem reg_all {γ s : ℝ} (hγ : Subcritical γ) (hs : 0 < s) : Reg γ (P91.rawLen γ s) := by
  have hγ' := P90.sub_mem hγ
  have hl := P91.rawLen_pos hγ hs
  have h0 := GEN.diskAt_spec hγ' (P90.weight_lower hγ') (by nlinarith [hγ'.1]) hl
  have hP : IsProbabilityMeasure (diskAt γ 2 (P91.rawLen γ s)) := h0.1
  refine ⟨hP, ?_⟩
  have hm : Measurable (S04.diskField γ s) := by rw [P91.diskField_eq hγ.2.ne]; exact P90.measurable_field _ _
  have mc : Measurable fun ω => perimeterShift γ (s / boundaryScale γ) (shapePerimeter γ ω) := by
    have : shapePerimeter γ = initialPerimeter γ := by
      funext ω; unfold shapePerimeter initialPerimeter stripLengthInitial; rw [ite_eq_right hγ.2.ne]
    rw [this]
    exact ((measurable_const.div (P90.measurable_perimeter γ).ennreal_toReal).log).const_mul (2 / γ)
  have mo := (P91.measurable_ofStrip γ).comp hm
  have hE := P91.edge_law γ mc
  have hac : shapeLaw γ ≪ stripNoiseLaw := by rw [P91.shapeLaw_eq hγ.2.ne]; exact P90.tilt_ac γ
  have hac' : diskAt γ 2 (P91.rawLen γ s) ≪ stripNoiseLaw.map (fun ω => ofStrip γ (S04.diskField γ s ω)) := by
    rw [← P91.half_law hγ]; exact hac.map mo
  have g1 := hac'.ae_le (MoT.S05M4.ae_edge hγ' hE)
  have g2 := hac'.ae_le ((S03A5.diffuse_support hγ').2 hWin {0}ᶜ _ S08L.flat_zero hE)
  filter_upwards [g1, g2, S24N9B.ae_evt hγ' hl, h0.2] with h h1 h2 h3 h4
  refine ⟨h1, ⟨h3.1, ?_⟩, ?_⟩
  · rw [← ENNReal.ofReal_toReal h3.2.2.ne, S24N9B.per_eq h3, h4]
  · rwa [edgeLen_zero] at h2

/-! ## One more mark, on the field -/

section Identity
variable {γ l : ℝ}

def fun1 (γ : ℝ) (Ψ : HField → ℝ≥0∞) (h : HField) (x : ℝ) : ℝ≥0∞ := if x = 0 then 0 else Ψ (mkr γ h x)

theorem measurable_fun1 {Ψ : HField → ℝ≥0∞} (hΨ : Measurable Ψ) : Measurable fun q : HField × ℝ => fun1 γ Ψ q.1 q.2 :=
  Measurable.ite (measurable_snd (measurableSet_singleton 0)) measurable_const (hΨ.comp (measurable_mkr γ))

def mean1 (γ l : ℝ) (Ψ : HField → ℝ≥0∞) (h : HField) : ℝ≥0∞ := ∫⁻ x, fun1 γ Ψ h x ∂lenKer γ l h

theorem measurable_mean1 {Ψ : HField → ℝ≥0∞} (hΨ : Measurable Ψ) : Measurable (mean1 γ l Ψ) :=
  Measurable.lintegral_kernel_prod_right' (κ := lenKer γ l) (measurable_fun1 hΨ)

theorem mkr_dil (h : HField) {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ≠ 0) :
    mkr γ (chg γ hWin (affChart a 0) h) (x / a) = mkr γ h x := by
  unfold mkr
  rw [chg_comp γ (S35S4B.confOnto_aff 0 ha).conf (conf_exp_aff _ _)]
  congr 1
  funext z
  have hxa : 0 < |x / a| := abs_pos.2 (div_ne_zero hx ha.ne')
  simp only [affChart, Function.comp]
  rw [Real.exp_log hxa, Real.exp_log (abs_pos.2 hx), abs_div, abs_of_pos ha]
  have : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  push_cast
  field_simp
  simp

theorem mean1_dil (hγ : γ ∈ Ioo 0 2) {Ψ : HField → ℝ≥0∞} (hΨ : Measurable Ψ) (h : HField) (a : ℝ) (ha : 0 < a) :
    mean1 γ l Ψ (chg γ hWin (affChart a 0) h) = mean1 γ l Ψ h := by
  unfold mean1
  by_cases H : h ∈ Fin γ l
  · rw [lenKer_apply H, lenKer_apply ((fin_dil hγ h ha).2 H), (event_dil hγ H.1 ha).2]
    have hm : Measurable fun x => fun1 γ Ψ (chg γ hWin (affChart a 0) h) x := (measurable_fun1 hΨ).comp measurable_prodMk_left
    rw [lintegral_map hm (by fun_prop)]
    refine lintegral_congr fun x => ?_
    unfold fun1
    by_cases hx : x = 0
    · simp [hx]
    · rw [ite_eq_right (div_ne_zero hx ha.ne'), ite_eq_right hx, mkr_dil h ha hx]
  · have h1 : lenKer γ l h = 0 := ite_eq_right H
    have h2 : lenKer γ l (chg γ hWin (affChart a 0) h) = 0 := ite_eq_right fun h' => H ((fin_dil hγ h ha).1 h')
    rw [h1, h2]; simp only [lintegral_zero_measure]

/-- **Both ends are resampled, with a third mark.** -/
theorem three_marks (hγ : Zip.Range γ) (hl : 0 < l) (hR : Reg γ l) {Ψ : HField → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ h, ∫⁻ x, fun1 γ Ψ h x ∂lenKer γ l h ∂diskAt γ 2 l =
      ∫⁻ h, (ENNReal.ofReal l)⁻¹ ^ 2 * ∫⁻ b, ∫⁻ a, ∫⁻ x, fun1 γ Ψ (S24N9B.mv γ h a b) (third a b x)
        ∂lenKer γ l h ∂lenKer γ l h ∂lenKer γ l h ∂diskAt γ 2 l := by
  have hγ' := range_mem hγ
  refine (two_marks hγ hl hR (measurable_mean1 hΨ) (mean1_dil hγ' hΨ)).trans ?_
  refine lintegral_congr_ae ?_
  filter_upwards [hR.good, ae_mv hγ hl hR] with h hh hm
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hm] with b hb
  refine lintegral_congr_ae ?_
  filter_upwards [hb] with a ha
  have m1 : Measurable fun x => fun1 γ Ψ (S24N9B.mv γ h a b) (third a b x) :=
    (measurable_fun1 hΨ).comp (measurable_const.prodMk (((measurable_const.sub measurable_id).inv).sub_const _))
  show ∫⁻ x, fun1 γ Ψ (mv γ h a b) x ∂lenKer γ l (mv γ h a b) = _
  rw [lenKer_apply ha, lenKer_apply hh.2.1, ← mark_len hγ' hh.1 hh.2.1 hh.2.2.1 ha, lintegral_map m1 (measurable_markReal a b)]
  simp only [third_mark]
  rfl

end Identity

end CriticalFK.P99
