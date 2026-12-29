import CriticalFK.P231Lengths
import CriticalFK.S11DefsEnrichment

/-! P231: corresponding critical parents have the same full branch on the sphere. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal
namespace CriticalFK.P231
open S05
open IGBlueprint (Sph dWin)
open S04 (DiskAut autMap)
open P100 (Cov Scaled Fine2 state)

variable {A : DiskAut} {c : ℝ≥0} {d d' : MarkedD} {g g' : Geometry}

open scoped Classical in
/-- The raw length path. -/
def rawLen (d : MarkedD) (g : Geometry) (t : ℝ≥0) : Split :=
  if (t : ℝ≥0∞) < S05.duration 2 d g then splitAt 2 d g (completeAt 2 d g t) else 0

/-- Intrinsic boundary measures of the cut disks and of almost every remaining disk. -/
structure Sound (d : MarkedD) (g : Geometry) : Prop where
  fin : Fine2 g
  cuts : AllIntr d g
  post : ∀ᵐ t : ℝ, 0 < t → (t.toNNReal : ℝ≥0∞) < S05.duration 2 d g →
    Intr (state 2 d g (completeAt 2 d g t.toNNReal)).1.1

theorem Sound.twin (h : Sound d g) (h' : Sound d' g') (k : Cov 2 A c d d') (s : Scaled c g g') :
    Twin A c d d' g g' := ⟨k, s, h.fin, h'.fin, h.cuts, h'.cuts⟩

/-- Equal raw readings almost everywhere select the same right-continuous version. -/
theorem Sound.lengths_eq (h : Sound d g) (h' : Sound d' g')
    (k : Cov 2 A c d d') (s : Scaled c g g') :
    lengthReadout 2 d g = lengthReadout 2 d' g' := by
  have r := h.twin h' k s
  have hdur := r.duration
  rw [lengthReadout_two, lengthReadout_two]
  apply pathReadout_congr
  filter_upwards [h.post, h'.post] with t ht ht' ht0
  unfold rawSplit
  by_cases hlt : (t.toNNReal : ℝ≥0∞) < S05.duration 2 d g
  · rw [ite_eq_left hlt, ite_eq_left (hdur ▸ hlt), r.complete]
    have h1 := ht ht0 hlt
    rw [r.complete] at h1
    exact split_twin k s h.fin h'.fin _ h1 (ht' ht0 (hdur ▸ hlt))
  · rw [ite_eq_right hlt, ite_eq_right (hdur ▸ hlt)]

/-- **The full branches agree on the sphere.** -/
theorem same_branch (h : Sound d g) (h' : Sound d' g') (k : Cov 2 A c d d') (s : Scaled c g g')
    {f f' : ℂ → Sph} (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, f' z = f (autMap A z)) :
    S11.SameFullBranch (S07.cutReadout 2 (d, g)) (S07.cutReadout 2 (d', g')) f f' := by
  have r := h.twin h' k s
  have tr : ∀ t, f (parentTrace d g (c * t)) = f' (parentTrace d' g' t) := fun t => by
    rw [hf _ (mem_closedBall_zero_iff.2 (P100.trace_le h'.fin.fair k.marks' t)),
      k.trace s h.fin.fair]
  refine ⟨r.duration, fun t _ => ⟨?_, ?_, ?_⟩⟩
  · show (pinchRun 2 d g).lengths.val t = (pinchRun 2 d' g').lengths.val t
    exact congrArg (fun z : LengthPath => z.val t) (h.lengths_eq h' k s)
  · show f (parentTrace d g (completeAt 2 d g t)) = f' (parentTrace d' g' (completeAt 2 d' g' t))
    rw [r.complete, tr]
  · unfold S11.fullSegment
    congr 1
    funext u
    show f (parentTrace d g (((completeAt 2 d g 0 : ℝ) + u * ((completeAt 2 d g t : ℝ) -
      completeAt 2 d g 0)).toNNReal)) = f' (parentTrace d' g' (((completeAt 2 d' g' 0 : ℝ) + u *
        ((completeAt 2 d' g' t : ℝ) - completeAt 2 d' g' 0)).toNNReal))
    rw [← tr, r.complete, r.complete]
    congr 2
    have e : ((c * completeAt 2 d' g' 0 : ℝ≥0) : ℝ) + u * (((c * completeAt 2 d' g' t : ℝ≥0) : ℝ) -
        ((c * completeAt 2 d' g' 0 : ℝ≥0) : ℝ)) = c * ((completeAt 2 d' g' 0 : ℝ) + u *
          ((completeAt 2 d' g' t : ℝ) - completeAt 2 d' g' 0)) := by push_cast; ring
    rw [e, Real.toNNReal_mul c.coe_nonneg, Real.toNNReal_coe]

end CriticalFK.P231
