import CriticalFK.P62Transfer

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P62
open S01 S31 MoT.S03A2

theorem reference_exists (hE : S31.E1_Existence) : ∃ a, ReferenceSubsequence a := by
  letI : IsProbabilityMeasure wholePlaneLaw := MoT.S03A8.freeLaw_gauss.1
  let r : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  choose Z hZ hLaw hsplit using fun n => plane_disk_split 0 (r n)
  obtain ⟨a, ha, hlim⟩ := disk_family_subsequence hE (fun _ : ℕ => 0) r hr Z hZ hLaw
    id strictMono_id
  have hgood : ∀ i, ∀ᵐ h ∂wholePlaneLaw, ∀ k, AreaGood (nearParameter k) (Z i h) := by
    intro i
    apply ae_of_ae_map (μ := wholePlaneLaw)
      (p := fun h => ∀ k, AreaGood (nearParameter k) h) (hZ i).aemeasurable
    rw [hLaw i]
    exact disk_area_good 0 (r i)
  refine ⟨a, ha, ?_⟩
  filter_upwards [hlim, ae_all_iff.2 hsplit, ae_all_iff.2 hgood, plane_area_good]
    with h hl hs hg hp
  have hv : ∀ i, ∃ μ, Vg (Metric.ball 0 (r i))
      (fun n => normalizedChaos (nearParameter (a n)) h) μ := by
    intro i
    obtain ⟨w, hw, he⟩ := hs i
    have H := chaos_add ha (hl i) (hg i) hw
    change ChaosSequenceLimit a _ _ at H
    rw [← he] at H
    have H' := (chaos_vg_iff _ _ _).1 H
    simp only [normalized_restrict le_top (hp _)] at H'
    exact ⟨_, vague_restrict_source.mp H'⟩
  choose μ hμ using hv
  have hcover : (points (⊤ : Window)) ⊆ ⋃ i, Metric.ball 0 (r i) := by
    intro x _
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x (0 : ℂ))
    apply mem_iUnion.2 ⟨n, ?_⟩
    change dist x 0 < (n : ℝ) + 1
    linarith
  exact ⟨_, (chaos_vg_iff _ _ _).2
    (Vg.glue (fun _ => Metric.isOpen_ball) (fun _ => subset_univ _) hcover
      (normalized_locFin a h) hμ)⟩

/-- The deterministic choice in the original definition is validated. -/
theorem R0_ReferenceSelection_of (hE : CriticalFK.S31.E1_Existence) :
    CriticalFK.S31.R0_ReferenceSelection := by
  have H := reference_exists hE
  change ReferenceSubsequence chaosSubsequence
  simpa only [chaosSubsequence, dite_eq_left H] using H.choose_spec

/-- Identification holds for the actual globally measurable selector. -/
theorem selector_from_reference (hE : CriticalFK.S31.E1_Existence)
    (hR : CriticalFK.S31.R0_ReferenceSelection) :
    CriticalFK.S31.R0_SelectorIdentification := by
  intro z r hr
  refine ⟨measurable_criticalChaos _, ?_⟩
  have hex := disk_limit_exists hR.1 hR.2 z r
  obtain ⟨b, hb, hlim⟩ := disk_subsequence hE hr chaosSubsequence hR.1
  filter_upwards [hex, hlim] with h hh hl
  exact chaos_limit_unique hl (chaos_subseq (criticalChaos_spec hh) hb)

theorem R0_SelectorIdentification_of (hE : CriticalFK.S31.E1_Existence) :
    CriticalFK.S31.R0_SelectorIdentification :=
  selector_from_reference hE (R0_ReferenceSelection_of hE)

end CriticalFK.P62
