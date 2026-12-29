import CriticalFK.P754Meas
import CriticalFK.P471FixedSample

/-! P754, part 6: from every prescribed split to every mixture of splits. The event is Borel for the clipped readout, which is almost
measurable for the mixture. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P754
open S05 S44 P471
open S07 (cutReadout)

/-- Clipping the charts changes nothing which the event reads. -/
theorem good_clip (b : S07.CriticalBranch) : Good (P463.clB b) ↔ Good b := by
  have h1 : ∀ n, rd ((P463.clB b).exploration.offspring n) = rd (b.exploration.offspring n) := fun n => by
    show rd ((b.exploration.offspring n).map P463.clP) = _
    rcases b.exploration.offspring n with _ | c <;> rfl
  have h2 : ∀ k n, P475.Fit k n (P463.clB b) ↔ P475.Fit k n b := fun k n => by
    have : P475.tsd ((P463.clB b).exploration.offspring n) = P475.tsd (b.exploration.offspring n) := by
      show P475.tsd ((b.exploration.offspring n).map P463.clP) = _
      rcases b.exploration.offspring n with _ | c <;> rfl
    unfold P475.Fit
    rw [this]; exact Iff.rfl
  unfold Good
  rw [matched_iff, matched_iff]
  simp only [h1, h2]
  exact Iff.rfl

/-- **Every split, then every mixture.** -/
theorem mix_of_fixed (hcrit : CritMap_exists) (htransport : Q13_transport)
    (h : ∀ s u : ℝ, 0 < s → u ∈ Ioo (0 : ℝ) 1 → ∀ᵐ w ∂(K 2 s).prod (levelLaw 0), Good (cutReadout 2 (labelSample 0 u w)))
    {ρ : Measure (ℝ × ℝ)} (hρ : SplitLaw ρ) : ∀ᵐ p ∂cutMix ρ, Good (cutReadout 2 p) := by
  have := markedMix_probability hρ
  have hF : AEMeasurable (fun p : S07.CutSample => P463.clB (cutReadout 2 p)) (cutMix ρ) := by
    rw [cutMix_prod]; exact P475.clB_ae hcrit (markedMix_marks hρ)
  obtain ⟨F, mF, hFe⟩ := hF
  -- a Borel null set outside of which the version is the readout
  obtain ⟨M, hM, mM, hM0⟩ := exists_measurable_superset_of_null (ae_iff.1 hFe)
  have hMz : ∀ᵐ z ∂ρ, cutLaw z M = 0 := by
    have h1 : cutMix ρ M = ∫⁻ z, cutLaw z M ∂ρ := Measure.bind_apply mM measurable_cutLaw.aemeasurable
    rw [h1] at hM0
    exact (lintegral_eq_zero_iff ((Measure.measurable_coe mM).comp measurable_cutLaw)).1 hM0
  let N : Set S07.CutSample := F ⁻¹' {b | Good b}ᶜ
  have mN : MeasurableSet N := mF measurableSet_good.compl
  have hN : cutMix ρ N = 0 := by
    have h1 : cutMix ρ N = ∫⁻ z, cutLaw z N ∂ρ := Measure.bind_apply mN measurable_cutLaw.aemeasurable
    rw [h1]
    refine (lintegral_eq_zero_iff ((Measure.measurable_coe mN).comp measurable_cutLaw)).2 ?_
    filter_upwards [hMz, hρ.2] with z hz hq
    have hs : 0 < z.1 + z.2 := add_pos hq.1 hq.2
    have hu : z.1 / (z.1 + z.2) ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hq.1 hs, (div_lt_one hs).2 (lt_add_of_pos_right _ hq.2)⟩
    have ez : ((z.1 + z.2) * (z.1 / (z.1 + z.2)), (z.1 + z.2) * (1 - z.1 / (z.1 + z.2))) = z := by
      refine Prod.ext ?_ ?_ <;> dsimp only <;> field_simp <;> ring
    have hmap := fixed_sample_map htransport hs hu 0
    rw [ez] at hmap
    have mL := measurable_labelSample htransport 0 (z.1 / (z.1 + z.2))
    show cutLaw z N = 0
    rw [← hmap] at hz ⊢
    rw [Measure.map_apply mL mM] at hz
    rw [Measure.map_apply mL mN]
    have h2 : ∀ᵐ w ∂(K 2 (z.1 + z.2)).prod (levelLaw 0), labelSample 0 (z.1 / (z.1 + z.2)) w ∉ M :=
      (measure_eq_zero_iff_ae_notMem (s := labelSample 0 (z.1 / (z.1 + z.2)) ⁻¹' M)).1 hz
    have h3 : ∀ᵐ w ∂(K 2 (z.1 + z.2)).prod (levelLaw 0), labelSample 0 (z.1 / (z.1 + z.2)) w ∉ N := by
      filter_upwards [h2, h _ _ hs hu] with w h4 h5 h6
      have h7 : P463.clB (cutReadout 2 (labelSample 0 (z.1 / (z.1 + z.2)) w)) = F (labelSample 0 (z.1 / (z.1 + z.2)) w) :=
        not_not.1 fun k => h4 (hM k)
      exact h6 (h7 ▸ (good_clip _).2 h5)
    exact (measure_eq_zero_iff_ae_notMem (s := labelSample 0 (z.1 / (z.1 + z.2)) ⁻¹' N)).2 h3
  have h4 : ∀ᵐ p ∂cutMix ρ, p ∉ N := measure_eq_zero_iff_ae_notMem.1 hN
  filter_upwards [h4, hFe] with p h5 h6
  have h7 : Good (F p) := not_not.1 h5
  rw [← h6] at h7
  exact (good_clip _).1 h7

#print axioms mix_of_fixed
end CriticalFK.P754
