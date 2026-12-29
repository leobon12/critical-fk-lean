import CriticalFK.P98Weights
import CriticalFK.P98Maps
import MoT.S04C1

/-! P98: measurability, positivity and finiteness of the two measures of the disk. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk03
open scoped ENNReal NNReal
set_option autoImplicit false
namespace CriticalFK.P98
open CriticalFK.S04 (drift stripNoiseLaw StripNoise StripField stripShape stripBoundary compactify)

/-- The boundary measure on the line, for all parameters. -/
def lenI (γ : ℝ) (ω : StripNoise) : Measure ℝ := S04.boundaryInitial γ {0}ᶜ (hlf γ ω)

theorem lenI_lt {γ : ℝ} (hγ : γ ≠ 2) (ω : StripNoise) : lenI γ ω = lenB γ ω := by
  unfold lenI S04.boundaryInitial
  rw [ite_eq_right hγ]
  rfl

theorem lenI_two (ω : StripNoise) : lenI 2 ω = S04.boundaryCritical hWin {0}ᶜ (hlf 2 ω) := by
  unfold lenI S04.boundaryInitial
  rw [ite_eq_left rfl]

theorem len_map (γ : ℝ) (ω : StripNoise) : S04.stripLengthInitial γ (stripShape γ ω) = (lenI γ ω).map stripBoundary := by
  by_cases h : γ = 2
  · subst h
    rw [lenI_two, S04.stripLengthInitial, ite_eq_left rfl]
    rfl
  · rw [lenI_lt h, S04.stripLengthInitial, ite_eq_right h, S04.stripBoundaryBelow, S04.stripRawBoundary, lenB, S04.boundaryBelow,
      Measure.map_smul _ P90.measurable_stripBoundary.aemeasurable, S04C1.qLen_eq]
    rfl

theorem measurable_area (γ : ℝ) : Measurable fun ω => S04.stripArea γ (stripShape γ ω) := by
  by_cases h : γ = 2
  · subst h
    simp only [S04.stripArea, ite_true]
    exact (P47.measurable_criticalChaos quantumStrip).comp (P90.measurable_stripShape 2)
  · simp only [S04.stripArea, ite_eq_right h]
    exact (P47.measurable_normalizedChaos γ quantumStrip).comp (P90.measurable_stripShape γ)

theorem measurable_lenI (hC : S04.U4_2_local_chaos) (γ : ℝ) : Measurable (lenI γ) := by
  by_cases h : γ = 2
  · subst h
    rw [show lenI 2 = fun ω => S04.boundaryCritical hWin {0}ᶜ (hlf 2 ω) from funext lenI_two]
    exact (hC.1 hWin {0}ᶜ S08L.flat_zero).1.1.comp (measurable_hlf 2)
  · rw [show lenI γ = lenB γ from funext (lenI_lt h)]
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    exact ((Measure.measurable_coe hs).comp (((S03A2M.choice_borel γ).2 _ _ S08L.flat_zero).1.comp (measurable_hlf γ))).const_mul _

theorem measurable_len (hC : S04.U4_2_local_chaos) (γ : ℝ) : Measurable fun ω => S04.stripLengthInitial γ (stripShape γ ω) := by
  simp only [len_map]
  exact (Measure.measurable_map _ P90.measurable_stripBoundary).comp (measurable_lenI hC γ)

theorem perimeter_eq (γ : ℝ) (ω : StripNoise) : S04.shapePerimeter γ ω = lenI γ ω univ := by
  rw [S04.shapePerimeter, len_map, Measure.map_apply P90.measurable_stripBoundary MeasurableSet.univ, preimage_univ]

theorem area_total {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : ∀ᵐ ω ∂stripNoiseLaw,
    S04.shapeArea γ ω = (ENNReal.ofReal (2 * (2 - γ)))⁻¹ * qArea γ (hlf γ ω) univ := by
  filter_upwards [strip_chart, hlf_lat, hat_continuous, noise_snd (lat_area_good hγ)] with ω h1 h2 hω hY
  have c1 := (hat_log_cont hω (drift γ)).mono (subset_union_left (t := onLine {0}ᶜ))
  obtain ⟨g1, -⟩ := S03A2M.area_add hγ (lat_good hγ hY) c1
  rw [← h2 γ] at g1
  have h3 := (S03A4.area_chart hγ g1 S06O2.conf_exp).2 (Complex.exp ⁻¹' univ ∩ points quantumStrip) inter_subset_right
    (MeasurableSet.univ.inter quantumStrip.isOpen.measurableSet)
  rw [exp_image, preimage_univ, ← area_points, ← area_points] at h3
  rw [S04.shapeArea, S04.stripArea, ite_eq_right hγ.2.ne, h1 γ, ← h3]
  rfl

theorem values_lt {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : ∀ᵐ ω ∂stripNoiseLaw, 0 < S04.shapeArea γ ω ∧ S04.shapeArea γ ω < ⊤ ∧
    0 < S04.shapePerimeter γ ω ∧ S04.shapePerimeter γ ω < ⊤ := by
  have hw : 0 < wedgeDrift γ 2 := by rw [P90.wedge_drift hγ]; exact P90.drift_pos hγ
  have h0 := ((S04C1.tails hγ).2.1 _ hw).2.1
  rw [← P90.map_bead] at h0
  have hc : (ENNReal.ofReal (2 * (2 - γ)))⁻¹ ≠ 0 ∧ (ENNReal.ofReal (2 * (2 - γ)))⁻¹ ≠ ⊤ :=
    ⟨ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top, ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by linarith [hγ.2])).ne'⟩
  filter_upwards [area_total hγ, P90.perimeter_bead hγ, P90.strip_bead hγ, ae_of_ae_map (P90.aem_bead γ) h0] with ω h1 h2 h3 h4
  have h5 : hlf γ ω = P90.bead γ ω := by
    rw [hlf, ← h3]; exact S06P9.ofStrip_toStrip γ _
  have h6 : S04.shapePerimeter γ ω = S04.initialPerimeter γ ω := by
    rw [S04.shapePerimeter, S04.stripLengthInitial, ite_eq_right hγ.2.ne]; rfl
  rw [h1, h5, h6, h2.2]
  exact ⟨ENNReal.mul_pos hc.1 h4.1.ne', ENNReal.mul_lt_top hc.2.lt_top h4.2.1,
    ENNReal.ofReal_pos.2 (div_pos h2.1 (P90.gap_pos hγ)), ENNReal.ofReal_lt_top⟩

theorem area_off (γ : ℝ) (h : StripField) (hγ : γ ≤ 2) : S04.stripArea γ h (points quantumStrip)ᶜ = 0 := by
  rcases hγ.lt_or_eq with h1 | rfl
  · rw [S04.stripArea, ite_eq_right h1.ne]; exact (P47.normalizedChaos_local h1 h).1
  · rw [S04.stripArea, ite_eq_left rfl]; exact (P47.criticalChaos_local h).1

theorem inter_eq {E : Type} [MeasurableSpace E] {μ : Measure E} {D : Set E} (h : μ Dᶜ = 0) (B : Set E) : μ B = μ (B ∩ D) := by
  refine le_antisymm ?_ (measure_mono inter_subset_left)
  calc μ B ≤ μ ((B ∩ D) ∪ Dᶜ) := measure_mono fun z hz => (em (z ∈ D)).elim (fun h => Or.inl ⟨hz, h⟩) Or.inr
    _ ≤ _ := (measure_union_le _ _).trans (by rw [h, add_zero])

end CriticalFK.P98
