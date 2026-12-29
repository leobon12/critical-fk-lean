import CriticalFK.P615Cut
import CriticalFK.P615Factor
import CriticalFK.P170Unique

/-! P615: sets of cores of full measure, seen from the marked half-plane. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P615
open S49 ST3

variable {R : Reader}

theorem Full.inter {E E' : Set Core} (h : Full E) (h' : Full E') : Full (E ∩ E') :=
  ⟨h.1.inter h'.1, fun l hl => (h.2 l hl).and (h'.2 l hl)⟩

/-- The uniform root. -/
def rootLaw : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
instance : IsProbabilityMeasure rootLaw := ⟨CutReader.unit_mass⟩
theorem root_ae : ∀ᵐ t ∂rootLaw, t ∈ Ico (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ico

theorem RoundLaw.view_ae (H : RoundLaw R) {E : Set Core} (hE : Full E) : ∀ᵐ p ∂markedLaw, view R p ∈ E := by
  have h := H.outer (fun q => Eᶜ.indicator (fun _ => 1) q.2) ((measurable_const.indicator hE.1.compl).comp measurable_snd)
  have h0 : ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal l⁻¹ * ∫⁻ y, Eᶜ.indicator (fun _ => (1 : ℝ≥0∞)) y ∂coreLaw l = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) fun l hl => ?_]
    · simp
    · show _ * ∫⁻ y, Eᶜ.indicator (fun _ => (1 : ℝ≥0∞)) y ∂coreLaw l = 0
      rw [lintegral_indicator_const hE.1.compl, one_mul, show coreLaw l Eᶜ = 0 from hE.2 l hl, mul_zero]
  rw [h0] at h
  have hm : AEMeasurable (fun p => Eᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (view R p)) markedLaw :=
    (measurable_const.indicator hE.1.compl).comp_aemeasurable H.mview
  filter_upwards [(lintegral_eq_zero_iff' hm).1 h] with p hp
  by_contra hn
  have : Eᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (view R p) = 0 := hp
  rw [indicator_of_mem (show view R p ∈ Eᶜ from hn)] at this
  exact one_ne_zero this

theorem RoundLaw.cell_ae (H : RoundLaw R) {E : Set Core} (hE : Full E) {s : Side} {σ : List ℕ} (hσ : σ ≠ []) :
    ∀ᵐ p ∂markedLaw.restrict (At s σ), view R (content s σ p) ∈ E := by
  have h := H.cells s σ hσ (fun q => Eᶜ.indicator (fun _ => 1) q.2) ((measurable_const.indicator hE.1.compl).comp measurable_snd)
  have h0 : ∫⁻ x, (S44.cell s x σ).elim 0 (fun v => ∫⁻ y, Eᶜ.indicator (fun _ => (1 : ℝ≥0∞)) y ∂coreLaw (tot v.duo.1)) ∂S44.duoLaw = 0 := by
    rw [lintegral_congr_ae (g := fun _ => 0)]
    · simp
    · filter_upwards [H.len] with x hx
      rcases hc : S44.cell s x σ with _ | v
      · rfl
      · show ∫⁻ y, Eᶜ.indicator (fun _ => (1 : ℝ≥0∞)) y ∂coreLaw (tot v.duo.1) = 0
        rw [lintegral_indicator_const hE.1.compl, one_mul]
        exact hE.2 _ (hx.2.2 s σ v hc).2
  rw [h0] at h
  have hm : AEMeasurable (fun p => Eᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (view R (content s σ p))) (markedLaw.restrict (At s σ)) :=
    (measurable_const.indicator hE.1.compl).comp_aemeasurable (H.mcell s σ hσ).2.2.1
  filter_upwards [(lintegral_eq_zero_iff' hm).1 h] with p hp
  by_contra hn
  have : Eᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (view R (content s σ p)) = 0 := hp
  rw [indicator_of_mem (show view R (content s σ p) ∈ Eᶜ from hn)] at this
  exact one_ne_zero this

theorem cell_mem {s : Side} {σ : List ℕ} {p : MDuo} (h : p ∈ At s σ) : σ ≠ [] := by
  rintro rfl
  obtain ⟨v, hv, -⟩ := h
  simp [S44.cell] at hv

end CriticalFK.P615
