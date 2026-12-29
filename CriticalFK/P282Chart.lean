import CriticalFK.P282Dilate
import CriticalFK.S41StatementsBeads
import CriticalFK.P99Tilt
import CriticalFK.P90Strip
import MoT.S06P9A
import MoT.S15A4B

/-! P282: the canonical chart, `S41.Q3_chart`, from the lengths of the beads `S41.Q3_lengths` (used only for: positive and finite). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P282
open CriticalFK.S41

theorem near_mem {γ : ℝ} (h : Near γ) : γ ∈ Ioc (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 3).trans_lt h.1, h.2⟩

theorem mass_of {γ : ℝ} (hγ : γ ≤ 2) {h : HField} (h0 : 0 < len γ .left h) (h1 : len γ .left h < ⊤)
    (h2 : len γ .right h < ⊤) : Mass γ h := by
  refine ⟨h0.trans_le (measure_mono (subset_univ _)), ?_⟩
  have hU : (univ : Set ℝ) ⊆ (Side.left.ray ∪ Side.right.ray) ∪ {0} := fun x _ => by
    rcases lt_trichotomy x 0 with h | h | h
    · exact Or.inl (Or.inl (by simpa [Side.ray, Side.sign] using h))
    · exact Or.inr h
    · exact Or.inl (Or.inr (by simpa [Side.ray, Side.sign] using h))
  have hz : lenM γ h {0} = 0 := P110.half_zero hγ h
  calc lenM γ h univ ≤ lenM γ h (Side.left.ray ∪ Side.right.ray) + lenM γ h {0} := (measure_mono hU).trans (measure_union_le _ _)
    _ ≤ (len γ .left h + len γ .right h) + 0 := by rw [hz]; gcongr; exact measure_union_le _ _
    _ < ⊤ := by rw [add_zero]; exact ENNReal.add_lt_top.2 ⟨h1, h2⟩

theorem ae_mass (hL : CriticalFK.S41.Q3_lengths) {W : ℝ → ℝ} (hW : BeadW W) {γ : ℝ} (hγ : Near γ) :
    ∀ᵐ h ∂beadLaw γ (W γ), Mass γ h := by
  obtain ⟨-, -, -, -, hl, hF⟩ := hL W hW γ hγ .left
  have mN : MeasurableSet {h | Mass γ h}ᶜ := (measurableSet_mass γ).compl
  have key := hF ({h | Mass γ h}ᶜ.indicator 1) (measurable_one.indicator mN)
  rw [lintegral_indicator_one mN] at key
  have h0 : ∫⁻ l in Ioi (0 : ℝ), ∫⁻ h, ({h | Mass γ h}ᶜ.indicator 1 : HField → ℝ≥0∞) h ∂beadBy γ (W γ) .left l = 0 := by
    rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi fun l hl' => ?_]
    · simp
    · show ∫⁻ h, ({h | Mass γ h}ᶜ.indicator 1 : HField → ℝ≥0∞) h ∂beadBy γ (W γ) .left l = 0
      rw [lintegral_indicator_one mN]
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [(hl l hl').2.2.2] with h hh
      refine not_not.2 (mass_of hγ.2 ?_ ?_ hh.2.2)
      · rw [hh.1]; exact ENNReal.ofReal_pos.2 hl'
      · rw [hh.1]; exact ENNReal.ofReal_lt_top
  exact (measure_eq_zero_iff_ae_notMem.1 (key.trans h0)).mono fun h hh => not_not.1 hh

/-! ## The state is a Borel function of the field -/

theorem measurable_compactify : Measurable S04.compactify := P88.measurable_cayley.comp Complex.measurable_exp

theorem measurable_stripLength (γ : ℝ) : Measurable (S04.stripLength γ) := by
  refine P88.measurable_smul_measure ?_ _
  have ml : Measurable (chg γ hWin Complex.log : S04.StripField → HField) := measurable_chg γ S06P9.conf_log
  unfold S04.stripLengthInitial
  split_ifs with h
  · subst h
    exact (Measure.measurable_map _ P90.measurable_stripBoundary).comp (P99.measurable_critical.comp ml)
  · exact P88.measurable_smul_measure
      ((Measure.measurable_map _ P90.measurable_stripBoundary).comp ((S15A4.meas_qLen γ).comp ml)) _

theorem measurable_diskState (γ : ℝ) : Measurable (S04.diskState γ) := by
  have mc := Measure.measurable_map _ measurable_compactify
  exact measurable_id.prodMk ((P91.measurable_finiteVersion.comp (mc.comp (P99.measurable_stripArea γ))).prodMk
    (P91.measurable_finiteVersion.comp (mc.comp (measurable_stripLength γ))))

theorem aemeasurable_state {γ : ℝ} (hγ : γ ≤ 2) {μ : Measure HField} (H : ∀ᵐ h ∂μ, Mass γ h) : AEMeasurable (state γ) μ :=
  ((measurable_diskState γ).comp (measurable_chg γ S06P9.conf_exp)).comp_aemeasurable (aemeasurable_canon hγ H)

/-- **S41.Q3_chart** from `S41.Q3_lengths`. -/
theorem Q3_chart_of (h1 : CriticalFK.S41.Q3_lengths) : CriticalFK.S41.Q3_chart := by
  intro W hW γ hγ
  have hM := ae_mass h1 hW hγ
  refine ⟨aemeasurable_canon hγ.2 hM, aemeasurable_state hγ.2 hM, ?_⟩
  filter_upwards [hM, ae_dil (W γ) (near_mem hγ) hM] with h hm hd
  exact ⟨canon_bead hγ.2 hm, S06P9.ofStrip_toStrip γ (canon γ h), fun a ha => canon_dil hγ.2 hd hm ha⟩

end CriticalFK.P282
