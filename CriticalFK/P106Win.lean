import MoT.S05M2

/-! P106: measurable dependence of images of the half-plane, and equality of
random open sets. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open IGBlueprint hiding H
namespace CriticalFK.P106
open QuantumZipper (H)
open MoT.S05M2 (rpt cpt)

theorem isOpen_H : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

/-- A compact exhaustion of the half-plane. -/
def blk (n : ℕ) : Set ℂ := closedBall 0 n ∩ {z | 1 / ((n : ℝ) + 1) ≤ z.im}

theorem blk_compact (n : ℕ) : IsCompact (blk n) :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)

theorem blk_sub (n : ℕ) : blk n ⊆ H := fun z hz =>
  lt_of_lt_of_le (by positivity) (show 1 / ((n : ℝ) + 1) ≤ z.im from hz.2)

theorem blk_mono : Monotone blk := by
  intro m n h z hz
  have h' : (m : ℝ) ≤ n := by exact_mod_cast h
  exact ⟨closedBall_subset_closedBall h' hz.1,
    (one_div_le_one_div_of_le (show (0 : ℝ) < (m : ℝ) + 1 by positivity)
      (show (m : ℝ) + 1 ≤ n + 1 by linarith)).trans hz.2⟩

theorem blk_cover {z : ℂ} (hz : z ∈ H) : ∃ n, z ∈ interior (blk n) := by
  have hz' : 0 < z.im := hz
  obtain ⟨n, hn⟩ := exists_nat_gt (max ‖z‖ (1 / z.im))
  refine ⟨n, mem_interior.2 ⟨ball 0 n ∩ {w | 1 / ((n : ℝ) + 1) < w.im}, ?_, ?_, ?_, ?_⟩⟩
  · exact fun w hw => ⟨ball_subset_closedBall hw.1, le_of_lt (show 1 / ((n : ℝ) + 1) < w.im from hw.2)⟩
  · exact isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  · rw [mem_ball_zero_iff]; exact (le_max_left _ _).trans_lt hn
  · have h1 := (le_max_right ‖z‖ (1 / z.im)).trans_lt hn
    have h2 : 1 / z.im < (n : ℝ) + 1 := by linarith
    show 1 / ((n : ℝ) + 1) < z.im
    rw [div_lt_iff₀ hz'] at h2
    rw [div_lt_iff₀ (by positivity)]
    linarith

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The image of the half-plane under a random open continuous map. -/
theorem measurable_image {f : Ω → ℂ → ℂ} (hc : ∀ ω, ContinuousOn (f ω) H)
    (ho : ∀ ω, ∀ U ⊆ H, IsOpen U → IsOpen (f ω '' U))
    (hm : ∀ z ∈ H, Measurable fun ω => f ω z) :
    Measurable fun ω => win (f ω '' H) := by
  have hpts : ∀ ω, points (win (f ω '' H)) = f ω '' H := fun ω =>
    (ho ω H Subset.rfl isOpen_H).interior_eq
  have hcl : ∀ n ω, IsClosed (f ω '' blk n) := fun n ω =>
    ((blk_compact n).image_of_continuousOn ((hc ω).mono (blk_sub n))).isClosed
  have hW : ∀ n, Measurable fun ω => win (f ω '' blk n)ᶜ := fun n =>
    MoT.S05M2.measurable_off_image (blk_compact n) (fun ω => (hc ω).mono (blk_sub n))
      fun t ht => hm t (blk_sub n ht)
  refine MoT.S05M2.measurable_window_iff.2 fun q r hr => ?_
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have he : {ω | closedBall (rpt q) (r : ℝ) ⊆ points (win (f ω '' H))} =
      ⋃ n : ℕ, ⋂ p : ℚ × ℚ, ⋂ _ : rpt p ∈ ball (rpt q) (r : ℝ),
        {ω | rpt p ∈ points (win (f ω '' blk n)ᶜ)}ᶜ := by
    ext ω
    simp only [mem_iUnion, mem_iInter, mem_compl_iff, mem_ofPred_eq, hpts,
      MoT.S05M2.points_win (hcl _ ω), not_not]
    constructor
    · intro h
      obtain ⟨t, ht⟩ := (isCompact_closedBall (rpt q) (r : ℝ)).elim_finite_subcover
        (fun n => f ω '' interior (blk n))
        (fun n => ho ω _ (interior_subset.trans (blk_sub n)) isOpen_interior) (fun z hz => by
          obtain ⟨w, hw, rfl⟩ := h hz
          obtain ⟨n, hn⟩ := blk_cover hw
          exact mem_iUnion.2 ⟨n, w, hn, rfl⟩)
      obtain ⟨N, hN⟩ := t.exists_le
      refine ⟨N, fun p hp => ?_⟩
      obtain ⟨n, hn, hp'⟩ := mem_iUnion₂.1 (ht (ball_subset_closedBall hp))
      exact image_mono (interior_subset.trans (blk_mono (hN n hn))) hp'
    · rintro ⟨n, hn⟩
      refine Subset.trans ?_ (image_mono (blk_sub n))
      rw [← closure_ball _ hr'.ne']
      refine closure_minimal (fun z hz => ?_) (hcl n ω)
      by_contra hzn
      obtain ⟨k, hk, hkO⟩ := InteractingSLE.exists_ratDisc
        (isOpen_ball.inter (hcl n ω).isOpen_compl) ⟨hz, hzn⟩
      have h0 := hkO (mem_closedBall_self (dist_nonneg.trans (le_of_lt (mem_ball.1 hk))))
      exact h0.2 (hn (InteractingSLE.ratDiscData k).1 h0.1)
  rw [he]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun p => MeasurableSet.iInter fun _ =>
    ((((hW n).prodMk measurable_const) : Measurable fun ω => (win (f ω '' blk n)ᶜ, rpt p))
      MoT.S05M2.meas_mem).compl

theorem sub_of_balls {U V : Window} (h : ∀ (q : ℚ × ℚ) (r : ℚ),
    closedBall (rpt q) (r : ℝ) ⊆ points U → closedBall (rpt q) (r : ℝ) ⊆ points V) :
    points U ⊆ points V := fun z hz => by
  obtain ⟨k, hk, hkO⟩ := InteractingSLE.exists_ratDisc U.isOpen hz
  exact h (InteractingSLE.ratDiscData k).1 (InteractingSLE.ratDiscData k).2 hkO
    (ball_subset_closedBall hk)

/-- Two random open sets agree on a measurable set. -/
theorem measurableSet_eq_win {U V : Ω → Window} (hU : Measurable U) (hV : Measurable V) :
    MeasurableSet {ω | U ω = V ω} := by
  have he : {ω | U ω = V ω} = ⋂ q : ℚ × ℚ, ⋂ r : ℚ,
      {ω | closedBall (rpt q) (r : ℝ) ⊆ points (U ω) ↔ closedBall (rpt q) (r : ℝ) ⊆ points (V ω)} := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq]
    refine ⟨fun h q r => by rw [h], fun h => TopologicalSpace.Opens.ext ?_⟩
    exact Subset.antisymm (sub_of_balls fun q r => (h q r).1) (sub_of_balls fun q r => (h q r).2)
  rw [he]
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun r => ?_
  exact (MoT.S05M2.meas_ball hU _ _).iff (MoT.S05M2.meas_ball hV _ _)

/-- Intersection of random open sets. -/
theorem measurable_inter {U V : Ω → Window} (hU : Measurable U) (hV : Measurable V) :
    Measurable fun ω => (U ω ⊓ V ω : Window) := by
  refine MoT.S05M2.measurable_window_iff.2 fun q r hr => ?_
  have he : {ω | closedBall (rpt q) (r : ℝ) ⊆ points (U ω ⊓ V ω : Window)} =
      {ω | closedBall (rpt q) (r : ℝ) ⊆ points (U ω)} ∩ {ω | closedBall (rpt q) (r : ℝ) ⊆ points (V ω)} := by
    ext ω
    exact subset_inter_iff
  rw [he]
  exact (MoT.S05M2.meas_ball hU _ _).inter (MoT.S05M2.meas_ball hV _ _)

end CriticalFK.P106
