import CriticalFK.P44CriticalWeights
import MoT.S03A5G

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P44
open S01 MoT.S03A2

def openAnnulus (n : ℕ) : Set ℂ :=
  {z | ((n : ℝ) + 1)⁻¹ < ‖z‖ ∧ ‖z‖ < (n : ℝ) + 1}

theorem openAnnulus_open (n : ℕ) : IsOpen (openAnnulus n) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem openAnnulus_closure_subset (n : ℕ) : closure (openAnnulus n) ⊆ P47.annulus n := by
  apply closure_minimal _ (P47.annulus_compact n).isClosed
  intro z hz
  exact ⟨hz.1.le, by simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2.le⟩

theorem openAnnulus_mono : Monotone openAnnulus := by
  intro n m hnm z hz
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have h : (n : ℝ) + 1 ≤ m + 1 := add_le_add hnm' le_rfl
  exact ⟨(inv_anti₀ (by positivity) h).trans_lt hz.1, hz.2.trans_le h⟩

theorem openAnnulus_union : (⋃ n, openAnnulus n) = points deletedPlane := by
  apply Subset.antisymm
  · exact iUnion_subset fun n => (subset_closure.trans (openAnnulus_closure_subset n)).trans (P47.annulus_subset n)
  · intro z hz
    have hz0 : z ≠ 0 := by
      simpa [points, deletedPlane, win, isOpen_compl_singleton.interior_eq] using hz
    have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    obtain ⟨n, hn⟩ := exists_nat_gt (max ‖z‖ ‖z‖⁻¹)
    refine mem_iUnion.mpr ⟨n, ?_, ?_⟩
    · apply (inv_lt_comm₀ (by positivity) hp).mpr
      exact (le_max_right _ _).trans_lt (hn.trans (lt_add_one (n : ℝ)))
    · exact (le_max_left _ _).trans_lt (hn.trans (lt_add_one (n : ℝ)))

/-- Portmanteau holds for every open subset of the punctured plane. -/
theorem vague_open_punctured {m : ℕ → Measure ℂ} {μ : Measure ℂ}
    (H : Vg (points deletedPlane) m μ) {G : Set ℂ} (hG : IsOpen G)
    (hGU : G ⊆ points deletedPlane) : μ G ≤ liminf (fun n => m n G) atTop := by
  have he : G = ⋃ n, G ∩ openAnnulus n := by
    rw [← inter_iUnion, openAnnulus_union]
    exact (inter_eq_left.mpr hGU).symm
  have hmono : Monotone (fun n => G ∩ openAnnulus n) :=
    fun n m hnm => inter_subset_inter_right G (openAnnulus_mono hnm)
  calc
    μ G = ⨆ n, μ (G ∩ openAnnulus n) := by conv_lhs => rw [he, hmono.measure_iUnion]
    _ ≤ _ := by
      apply iSup_le
      intro j
      have hc : IsCompact (closure (G ∩ openAnnulus j)) :=
        (P47.annulus_compact j).of_isClosed_subset isClosed_closure
          ((closure_mono inter_subset_right).trans (openAnnulus_closure_subset j))
      have hU : closure (G ∩ openAnnulus j) ⊆ points deletedPlane :=
        ((closure_mono inter_subset_right).trans (openAnnulus_closure_subset j)).trans (P47.annulus_subset j)
      refine (MoT.S03A5.vg_open H (hG.inter (openAnnulus_open j)) hc hU).trans ?_
      exact liminf_le_liminf (Eventually.of_forall fun n => measure_mono inter_subset_left)

/-- The logarithmic tail is open, including around the puncture which it excludes. -/
theorem cylinderTail_open (K : ℝ) : IsOpen (cylinderTail K) := by
  have he : cylinderTail K = (points deletedPlane) ∩
      {z | K < |Real.log ‖z‖|} := by
    ext z
    simp [cylinderTail, points, deletedPlane, win, isOpen_compl_singleton.interior_eq]
  rw [he]
  exact log_norm_continuousOn.abs.isOpen_inter_preimage deletedPlane.isOpen isOpen_Ioi

/-- Fractional moments pass through a pointwise lower-limit bound. -/
theorem moment_liminf_bound {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {X : ℕ → Ω → ℝ≥0∞} {Y : Ω → ℝ≥0∞} {s : ℝ} (hs : 0 < s)
    (hm : ∀ n, Measurable (X n)) (h : ∀ᵐ ω ∂P, Y ω ≤ liminf (fun n => X n ω) atTop)
    {C : ℝ≥0∞} (hC : ∀ᶠ n in atTop, (∫⁻ ω, (X n ω) ^ s ∂P) ≤ C) :
    (∫⁻ ω, (Y ω) ^ s ∂P) ≤ C := by
  have hr (ω : Ω) : (liminf (fun n => X n ω) atTop) ^ s =
      liminf (fun n => (X n ω) ^ s) atTop := by
    apply (ENNReal.orderIsoRpow s hs).liminf_apply
  refine (lintegral_mono_ae ?_).trans
    ((lintegral_liminf_le (u := atTop) (μ := P) (fun n => (hm n).pow_const s)).trans ?_)
  · filter_upwards [h] with ω hω
    exact (ENNReal.rpow_le_rpow hω hs.le).trans_eq (hr ω)
  · exact liminf_le_of_frequently_le' hC.frequently

end CriticalFK.P44
