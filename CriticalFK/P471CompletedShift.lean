import CriticalFK.P471SmallCollar
import CriticalFK.P471PrefixContinuity
import CriticalFK.P471Version

/-! The common-prefix comparison in quantum time, before the lifetime. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S04 S05 S07 P114

variable {d d' : MarkedD} {g g' : Geometry} {S : ℝ≥0}

theorem CommonPrefix.before_lifetime (H : CommonPrefix d d' g g' S)
    (hclock : ∀ r ≤ S, quantumClock 2 d g r = quantumClock 2 d' g' (H.time r))
    {t : ℝ≥0} (ht : (t : ℝ) < quantumClock 2 d g S) :
    (t : ℝ≥0∞) < duration 2 d' g' := by
  apply lt_of_lt_of_le _ (le_iSup (fun r => ENNReal.ofReal (quantumClock 2 d' g' r))
    (H.time S))
  rw [← hclock S le_rfl]
  exact ENNReal.coe_lt_ofReal.2 ht

theorem CommonPrefix.completed_mass_pos (H : CommonPrefix d d' g g' S)
    (hclock : ∀ r ≤ S, quantumClock 2 d g r = quantumClock 2 d' g' (H.time r))
    (hf : d'.1.1 = d.1.1) {t : ℝ≥0} (ht : (t : ℝ) < quantumClock 2 d g S)
    (hp : splitAt 2 d' g' (completeAt 2 d' g' t) ∈ positiveSplits) :
    0 < mass (stateAt 2 d g (completeAt 2 d g t)) := by
  have hsum := add_pos hp.1 hp.2
  rw [← H.completed_total hclock hf ht] at hsum
  simpa only [splitAt, add_sub_cancel, P114.mass] using hsum

section Shift
variable (H : CommonPrefix d d' g g' S)
    (hd : P112.Marks d) (hd' : P112.Marks d')
    (hg : P106.Gen g) (hg' : P106.Gen g') (hf : d'.1.1 = d.1.1)
    (hclock : ∀ r ≤ S, quantumClock 2 d g r = quantumClock 2 d' g' (H.time r))
    (hc : Continuous (quantumClock 2 d g)) (hS : 0 < S)
    {O : Set ℂ} (hrel : Rel (tch d g S) O d.2 (tgt d g S))
    (hO1 : ∀ z ∈ O, z ≠ 1 ∧ z ≠ -1)
    (hCG : P291.CG {0}ᶜ (parentHalf d))
    {L q : ℝ} (hL : 0 < L) (HA : CircleLength (P104.LM 2 (parentHalf d)) L)
    (hq : 0 < q) (hqL : q < L)
    (hO : ∀ v ∈ Icc 0 q, lab (P104.LM 2 (parentHalf d)) d.2 L true v ∈ O)
    (hlabel : d'.2 = boundaryLabel (P104.LM 2 (parentHalf d)) d.2 (q / L))
include H hd hd' hg hg' hf hclock hc hS hrel hO1 hCG hL HA hq hqL hO hlabel

/-- **The raw splits are shifted copies of each other** at every time at which the second one is positive. No stored path is read. -/
theorem CommonPrefix.raw_shift {t : ℝ≥0} (ht : (t : ℝ) < quantumClock 2 d g S)
    (hp : splitAt 2 d' g' (completeAt 2 d' g' t) ∈ positiveSplits) :
    splitAt 2 d' g' (completeAt 2 d' g' t) =
      ((splitAt 2 d g (completeAt 2 d g t)).1 + q,
       (splitAt 2 d g (completeAt 2 d g t)).2 - q) := by
  rw [← H.complete hclock ht]
  exact H.split_shift hd hd' hg hg' hf hrel hO1 hCG hL HA hq hqL hO hlabel
    (completeAt_lt_of_continuous hc ht hS) (H.completed_mass_pos hclock hf ht hp)

/-- **The stored path of the second exploration is the shifted path of completed lengths of the first one**, at every time: both are right
continuous and the raw splits are shifted at almost every time. -/
theorem CommonPrefix.completed_shift
    (hreg : CornerRegular (branchPath (cutReadout 2 (d', g'))))
    {t : ℝ≥0} (ht : (t : ℝ) < quantumClock 2 d g S) :
    (pinchRun 2 d' g').lengths.val t =
      ((completedLengths (d, g) t).1 + q, (completedLengths (d, g) t).2 - q) := by
  let z : LengthPath := ⟨fun t => (pinchRun 2 d' g').lengths.val t - (q, -q),
    (pinchRun 2 d' g').lengths.property.sub IsCadlag.const⟩
  have hT : t < (quantumClock 2 d g S).toNNReal := Real.lt_toNNReal_iff_coe_lt.2 ht
  have he : completedLengths (d, g) t = z.val t := by
    refine completedLengths_eq hT ?_
    filter_upwards [stored_ae (regular_ne hreg)] with r hr hr0 hrT
    have h0 : 0 < r := t.coe_nonneg.trans_lt hr0
    have hrc : ((r.toNNReal : ℝ≥0) : ℝ) < quantumClock 2 d g S := by
      rw [Real.coe_toNNReal _ h0.le]
      rwa [Real.coe_toNNReal _ (t.coe_nonneg.trans ht.le)] at hrT
    have ha := H.before_lifetime hclock hrc
    have h1 := hr h0 ha
    have h2 := H.raw_shift hd hd' hg hg' hf hclock hc hS hrel hO1 hCG hL HA hq hqL hO hlabel hrc
      (h1 ▸ hreg.2.2.2.1 _ ha)
    show (pinchRun 2 d' g').lengths.val r.toNNReal - (q, -q) = _
    rw [h1, h2]
    ext <;> simp
  rw [he]
  show _ = (((pinchRun 2 d' g').lengths.val t).1 - q + q, ((pinchRun 2 d' g').lengths.val t).2 - -q - q)
  ext <;> simp

/-- At a time at which the second stored path has the raw split, the completed lengths of the first exploration are its raw split. -/
theorem CommonPrefix.completed_exact
    (hreg : CornerRegular (branchPath (cutReadout 2 (d', g'))))
    {t : ℝ≥0} (ht : (t : ℝ) < quantumClock 2 d g S)
    (he : (pinchRun 2 d' g').lengths.val t = splitAt 2 d' g' (completeAt 2 d' g' t)) :
    completedLengths (d, g) t = splitAt 2 d g (completeAt 2 d g t) := by
  have h1 := H.completed_shift hd hd' hg hg' hf hclock hc hS hrel hO1 hCG hL HA hq hqL hO hlabel hreg ht
  have h2 := H.raw_shift hd hd' hg hg' hf hclock hc hS hrel hO1 hCG hL HA hq hqL hO hlabel ht
    (he ▸ hreg.2.2.2.1 _ (H.before_lifetime hclock ht))
  rw [he, h2] at h1
  exact Prod.ext (add_right_cancel (congrArg Prod.fst h1)).symm (sub_left_injective (congrArg Prod.snd h1)).symm

end Shift

#print axioms CommonPrefix.completed_shift
#print axioms CommonPrefix.completed_exact
end CriticalFK.P471
