import MoT.S03S2F
import MoT.S03F3

/-! P98: the masses of all unit bands of the lateral field are bounded by the mass of ONE band of the
free field pinned on the unit semicircle, with constants which do not depend on the parameter. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
set_option autoImplicit false
namespace CriticalFK.P98

/-- The law of the lateral field. -/
abbrev latLaw : Measure HField := gaussField hWin latH

/-- The free field pinned on the unit semicircle. -/
abbrev freeLaw : Measure HField := gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi)

theorem free_split : ∃ R : HField → C(ℝ, ℝ), Measurable R ∧
    HasLawOn freeLaw (fun h => (R h, h - S03F3.radFld hWin (R h))) ((S03F3.radLaw 2).prod latLaw) := by
  obtain ⟨R, hR, h⟩ := S03F3.radial_half
  have hg := (S03S2.free_pinned .half S03F1.semi_pin.1).1
  exact ⟨R, hR, (h hg).1⟩

/-- Radial paths which stay bounded on one unit interval. -/
def tame (M : ℕ) : Set C(ℝ, ℝ) := {X | ∀ s ∈ Icc (-4 : ℝ) (-3), |X s| ≤ M}

theorem measurableSet_tame (M : ℕ) : MeasurableSet (tame M) := by
  have h : IsClosed (tame M) := by
    have e : tame M = ⋂ s ∈ Icc (-4 : ℝ) (-3), {X : C(ℝ, ℝ) | |X s| ≤ M} := by ext X; simp [tame]
    rw [e]
    exact isClosed_biInter fun s _ => isClosed_le ((ContinuousEvalConst.continuous_eval_const s).abs) continuous_const
  exact h.measurableSet

theorem exists_tame : ∃ M : ℕ, S03F3.radLaw 2 (tame M) ≠ 0 := by
  by_contra hc
  push Not at hc
  have hp := (S03F3.radLaw_spec (v := 2) zero_le_two).1
  have hu : ⋃ M, tame M = univ := by
    refine eq_univ_of_forall fun X => ?_
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-4 : ℝ) (-3)) X.continuous.continuousOn
    obtain ⟨M, hM⟩ := exists_nat_ge B
    exact mem_iUnion.2 ⟨M, fun s hs => (hB s hs).trans hM⟩
  have h0 : S03F3.radLaw 2 (⋃ M, tame M) = 0 := measure_iUnion_null hc
  rw [hu, measure_univ] at h0
  exact one_ne_zero h0

/-- What holds for the lateral part up to a tame radial part is controlled by the free field. -/
theorem free_dom {f F : HField → ℝ≥0∞} (hf : Measurable f) (M : ℕ) {p : HField → Prop} (hp : ∀ᵐ Y ∂latLaw, p Y)
    (h : ∀ X ∈ tame M, ∀ Y, p Y → f Y ≤ F (Y + S03F3.radFld hWin X)) :
    S03F3.radLaw 2 (tame M) * ∫⁻ Y, f Y ∂latLaw ≤ ∫⁻ h, F h ∂freeLaw := by
  obtain ⟨R, hR, hj, hl⟩ := free_split
  have hp1 := (S03F3.radLaw_spec (v := 2) zero_le_two).1
  have hm : Measurable fun q : C(ℝ, ℝ) × HField => (tame M).indicator (1 : C(ℝ, ℝ) → ℝ≥0∞) q.1 * f q.2 :=
    ((measurable_one.indicator (measurableSet_tame M)).comp measurable_fst).mul (hf.comp (measurable_snd (α := C(ℝ, ℝ)) (β := HField)))
  have h1 : ∀ᵐ q ∂(S03F3.radLaw 2).prod latLaw, p q.2 := Measure.quasiMeasurePreserving_snd.ae hp
  rw [← hl] at h1
  calc _ = ∫⁻ q, (tame M).indicator (1 : C(ℝ, ℝ) → ℝ≥0∞) q.1 * f q.2 ∂(S03F3.radLaw 2).prod latLaw := by
        rw [lintegral_prod_mul (measurable_one.indicator (measurableSet_tame M)).aemeasurable hf.aemeasurable,
          lintegral_indicator_one (measurableSet_tame M)]
    _ = ∫⁻ g, (tame M).indicator (1 : C(ℝ, ℝ) → ℝ≥0∞) (R g) * f (g - S03F3.radFld hWin (R g)) ∂freeLaw := by
        rw [← hl, lintegral_map' hm.aemeasurable hj]
    _ ≤ _ := by
        refine lintegral_mono_ae ((ae_of_ae_map hj h1).mono fun g hg => ?_)
        by_cases hX : R g ∈ tame M
        · rw [indicator_of_mem hX, Pi.one_apply, one_mul]
          have h2 := h _ hX _ hg
          rwa [sub_add_cancel] at h2
        · rw [indicator_of_notMem hX, zero_mul]; exact bot_le

end CriticalFK.P98
