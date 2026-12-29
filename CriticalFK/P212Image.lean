import CriticalFK.P212Conf

/-! P212: the image of a layer of the disk under a conformal map onto a Jordan domain. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal Metric
open scoped ENNReal Classical
namespace CriticalFK.P212
open S10

theorem pD : points dWin = D := Lib.N27_1Fin.points_win isOpen_ball
theorem closure_D : closure D = closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
theorem frontier_D : frontier D = sphere (0 : ℂ) 1 := frontier_ball _ one_ne_zero

/-- The retraction of the plane onto the closed disk. -/
def retr (z : ℂ) : ℂ := ((max 1 ‖z‖)⁻¹ : ℝ) • z

theorem continuous_retr : Continuous retr := by
  unfold retr
  refine Continuous.smul (Continuous.inv₀ (continuous_const.max continuous_norm) fun z => ?_) continuous_id
  exact (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

theorem retr_of_le {z : ℂ} (h : z ∈ closure D) : retr z = z := by
  rw [closure_D, mem_closedBall_zero_iff] at h
  rw [retr, max_eq_left h]; simp

theorem retr_of_ge {z : ℂ} (h : z ∉ D) : retr z ∈ sphere (0 : ℂ) 1 := by
  have h1 : 1 ≤ ‖z‖ := by
    by_contra hn
    exact h (mem_ball_zero_iff.2 (not_le.1 hn))
  have h2 : 0 < ‖z‖ := by linarith
  rw [mem_sphere_zero_iff_norm, retr, max_eq_right h1, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

theorem retr_mem (z : ℂ) : retr z ∈ closure D := by
  by_cases h : z ∈ D
  · rw [retr_of_le (subset_closure h)]; exact subset_closure h
  · rw [closure_D]; exact sphere_subset_closedBall (retr_of_ge h)

variable {f : ℂ → ℂ} {U : Window}

theorem conf (hf : JordanConformalMap f U) : IsConformalBijection f (dWin : Set ℂ) (U : Set ℂ) := by
  have h : (dWin : Set ℂ) = D := pD
  rw [h]; exact ⟨hf.2.1, hf.2.2.2.1⟩

/-- The inverse on the open disk. -/
def back (f : ℂ → ℂ) : ℂ → ℂ := Function.invFunOn f (dWin : Set ℂ)

theorem conf_back (hf : JordanConformalMap f U) :
    IsConformalBijection (back f) (U : Set ℂ) (dWin : Set ℂ) := SupercriticalConformalCovariance.Reversal.inverse_conformal (conf hf)

theorem back_left (hf : JordanConformalMap f U) : ∀ z ∈ points dWin, back f (f z) = z :=
  fun _ hz => (conf hf).2.injOn.leftInvOn_invFunOn hz

theorem back_right (hf : JordanConformalMap f U) : ∀ z ∈ points U, f (back f z) = z :=
  fun _ hz => (conf hf).2.invOn_invFunOn.2 hz

theorem image_closure (hf : JordanConformalMap f U) : f '' closure D = closure (points U) := by
  have hc : IsCompact (closure D) := by rw [closure_D]; exact isCompact_closedBall _ _
  refine (hf.2.2.2.2.1.image_closure.trans (by rw [hf.2.2.2.1.image_eq])).antisymm ?_
  refine closure_minimal ?_ (hc.image_of_continuousOn hf.2.2.2.2.1).isClosed
  rw [← hf.2.2.2.1.image_eq]
  exact image_mono subset_closure

theorem image_circle (hf : JordanConformalMap f U) : f '' sphere (0 : ℂ) 1 = frontier (points U) := by
  have e : sphere (0 : ℂ) 1 = closure D \ D := by
    rw [← frontier_D, frontier, show interior D = D from (isOpen_ball : IsOpen (ball (0 : ℂ) 1)).interior_eq]
  rw [e, hf.2.2.2.2.2.image_sdiff_subset subset_closure, image_closure hf, hf.2.2.2.1.image_eq, frontier,
    show interior (points U) = points U from U.isOpen.interior_eq]

/-- The image of the layer, with the labels read at the rational points of the image. -/
def pushL (f : ℂ → ℂ) (A : Layer) : Layer :=
  ⟨⟨closure ((fun z => f (retr z)) '' A.trace), isClosed_closure⟩,
    fun n => layerMean dWin A (back f (rationalPoint n))⟩

theorem cont_retr (hf : JordanConformalMap f U) : Continuous fun z => f (retr z) :=
  hf.2.2.2.2.1.comp_continuous continuous_retr retr_mem

theorem measurable_pushL (hf : JordanConformalMap f U) : Measurable (pushL f) := by
  refine measurable_layer_of (fun O hO => ?_) fun n => ?_
  · have : {A : Layer | ((pushL f A).trace ∩ O).Nonempty} =
        {A : Layer | (A.trace ∩ (fun z => f (retr z)) ⁻¹' O).Nonempty} := by
      ext A
      show (closure ((fun z => f (retr z)) '' A.trace) ∩ O).Nonempty ↔ _
      rw [closure_inter_open_nonempty_iff hO]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩; exact ⟨z, hz, h⟩
      · rintro ⟨z, hz, h⟩; exact ⟨_, ⟨z, hz, rfl⟩, h⟩
    rw [this]
    exact P202.measurable_layer_hit (hO.preimage (cont_retr hf))
  · have h : Measurable fun A : Layer => (((dWin, A), back f (rationalPoint n)) : (Window × Layer) × ℂ) :=
      ((measurable_const (a := dWin)).prodMk measurable_id).prodMk measurable_const
    have h2 := P202.measurable_layerMean
    generalize hg : (fun p : (Window × Layer) × ℂ => layerMean p.1.1 p.1.2 p.2) = g at h2
    have e : (fun A : Layer => (pushL f A).label n) = fun A => g ((dWin, A), back f (rationalPoint n)) := by
      rw [← hg]; rfl
    rw [e]
    exact h2.comp h

/-- What is used of the layer of the disk. -/
def Inside (A : Layer) : Prop := frontier D ⊆ A.trace ∧ A.trace ⊆ closure D

section image
variable (hf : JordanConformalMap f U) {A : Layer} (hA : Inside A)
include hf hA

theorem push_trace : (pushL f A).trace = f '' A.trace := by
  have e : (fun z => f (retr z)) '' A.trace = f '' A.trace :=
    image_congr fun z hz => by rw [retr_of_le (hA.2 hz)]
  show closure _ = _
  rw [e]
  refine IsClosed.closure_eq (IsCompact.isClosed (IsCompact.image_of_continuousOn ?_
    (hf.2.2.2.2.1.mono hA.2)))
  exact (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset A.closed.isClosed (by
    rw [← closure_D]; exact hA.2)

theorem mem_push {z : ℂ} (hz : z ∈ closure D) : f z ∈ (pushL f A).trace ↔ z ∈ A.trace := by
  rw [push_trace hf hA]
  exact ⟨fun ⟨w, hw, e⟩ => hf.2.2.2.2.2 (hA.2 hw) hz e ▸ hw, fun h => ⟨z, h, rfl⟩⟩

theorem image_off : f '' (points dWin \ A.trace) = points U \ (pushL f A).trace := by
  rw [pD]
  ext w
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨hf.2.2.2.1.mapsTo h1, fun h => h2 ((mem_push hf hA (subset_closure h1)).1 h)⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨z, hz, rfl⟩ := hf.2.2.2.1.surjOn h1
    exact ⟨z, ⟨hz, fun h => h2 ((mem_push hf hA (subset_closure hz)).2 h)⟩, rfl⟩

theorem back_off : back f '' (points U \ (pushL f A).trace) = points dWin \ A.trace := by
  rw [← image_off hf hA, ← image_comp]
  refine (image_congr fun z hz => ?_).trans (image_id _)
  exact back_left hf z hz.1

theorem image_comp {z : ℂ} (hz : z ∈ points dWin \ A.trace) :
    f '' connectedComponentIn (points dWin \ A.trace) z =
      connectedComponentIn (points U \ (pushL f A).trace) (f z) := by
  have h1 : ContinuousOn f (points dWin) := by rw [pD]; exact hf.2.1.continuousOn
  have h2 : ContinuousOn (back f) (points U) := (conf_back hf).1.continuousOn
  have hz' : f z ∈ points U \ (pushL f A).trace := by
    rw [← image_off hf hA]; exact ⟨z, hz, rfl⟩
  apply Subset.antisymm
  · refine (isPreconnected_connectedComponentIn.image _ (h1.mono
      ((connectedComponentIn_subset _ _).trans sdiff_subset))).subset_connectedComponentIn
      ⟨z, mem_connectedComponentIn hz, rfl⟩ ?_
    rw [← image_off hf hA]
    exact image_mono (connectedComponentIn_subset _ _)
  · intro w hw
    have h3 : back f '' connectedComponentIn (points U \ (pushL f A).trace) (f z) ⊆
        connectedComponentIn (points dWin \ A.trace) z := by
      refine (isPreconnected_connectedComponentIn.image _ (h2.mono
        ((connectedComponentIn_subset _ _).trans sdiff_subset))).subset_connectedComponentIn
        ⟨f z, mem_connectedComponentIn hz', back_left hf z hz.1⟩ ?_
      rw [← back_off hf hA]
      exact image_mono (connectedComponentIn_subset _ _)
    exact ⟨back f w, h3 ⟨w, hw, rfl⟩, back_right hf w (connectedComponentIn_subset _ _ hw).1⟩

/-- Every cell of the image is the image of a cell, with its label. -/
theorem cell_push {n : ℕ} (hn : CellIndex U (pushL f A) n) : ∃ m, CellIndex dWin A m ∧
    points (cell U (pushL f A) n) = f '' points (cell dWin A m) ∧ (pushL f A).label n = A.label m := by
  have h1 := hn.1
  rw [← image_off hf hA] at h1
  obtain ⟨z, hz, he⟩ := h1
  obtain ⟨m, hm⟩ := P202.exists_cell hz
  have hi := P202.index_of_mem hm
  have e : points (cell dWin A m) = connectedComponentIn (points dWin \ A.trace) z := by
    rw [P202.points_cell hi] at hm ⊢
    exact (connectedComponentIn_eq hm)
  refine ⟨m, hi, ?_, ?_⟩
  · rw [e, image_comp hf hA hz, P202.points_cell hn, he]
  · show layerMean dWin A (back f (rationalPoint n)) = _
    rw [← he, back_left hf z hz.1]
    exact P202.layerMean_of_mem hm

/-- Every cell has an image cell. -/
theorem push_cell {m : ℕ} (hm : CellIndex dWin A m) : ∃ n, CellIndex U (pushL f A) n ∧
    points (cell U (pushL f A) n) = f '' points (cell dWin A m) := by
  have h1 : f (rationalPoint m) ∈ points U \ (pushL f A).trace := by
    rw [← image_off hf hA]; exact ⟨_, hm.1, rfl⟩
  obtain ⟨n, hn⟩ := P202.exists_cell h1
  have hi := P202.index_of_mem hn
  refine ⟨n, hi, ?_⟩
  rw [P202.points_cell hm, image_comp hf hA hm.1]
  rw [P202.points_cell hi] at hn ⊢
  exact connectedComponentIn_eq hn

theorem mean_push {z : ℂ} (hz : z ∈ points dWin) :
    layerMean U (pushL f A) (f z) = layerMean dWin A z := by
  have hc : z ∈ closure D := subset_closure (by rwa [pD] at hz)
  by_cases ht : z ∈ A.trace
  · rw [P202.layerMean_of_notMem, P202.layerMean_of_notMem]
    · intro n hn
      have := P202.cell_le _ _ _ hn
      change z ∈ points (P202.offL dWin A) at this
      rw [P202.points_offL] at this
      exact this.2 ht
    · intro n hn
      have := P202.cell_le _ _ _ hn
      change f z ∈ points (P202.offL U (pushL f A)) at this
      rw [P202.points_offL] at this
      exact this.2 ((mem_push hf hA hc).2 ht)
  · have h1 : f z ∈ points U \ (pushL f A).trace := by
      rw [← image_off hf hA]; exact ⟨z, ⟨hz, ht⟩, rfl⟩
    obtain ⟨n, hn⟩ := P202.exists_cell h1
    obtain ⟨m, hm, he, hl⟩ := cell_push hf hA (P202.index_of_mem hn)
    rw [he] at hn
    obtain ⟨w, hw, e⟩ := hn
    have hw' : w ∈ points dWin := P202.cell_le' _ _ _ hw
    have : w = z := (conf hf).2.injOn hw' hz e
    subst this
    rw [P202.layerMean_of_mem hw, P202.layerMean_of_mem (n := n) (by rw [he]; exact ⟨w, hw, rfl⟩), hl]
end image

end CriticalFK.P212
