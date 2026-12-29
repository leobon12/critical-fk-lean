import CriticalFK.P149TrunkAvoidance
import CriticalFK.P149Tips
import CriticalFK.P91Circle

/-! Every physical occurrence misses every open child disk. This is a
global exclusion: occurrences on the outer circle, the trunk, this child's
boundary, and all other children's boundaries are treated together. -/

noncomputable section
open Set Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P149
open S05 S07

theorem contourTime_before_lifetime {v : CornerPath} (h : CornerRegular v)
    {a : Side} {u : ℝ} (hu : 1 < u) (he : u < contourEnd v a) :
    (contourTime v a u : ℝ≥0∞) < v.1 := by
  have he' := he
  rw [P142.contourEnd_eq h.2.1] at he'
  obtain ⟨t, ht, hb, ha, r, hr, -, _⟩ :=
    (P142.completed_canon h a).param P142.Wc_nonneg P142.Wc_summable ⟨hu.le, he'.le⟩
  have hi : contourTime v a u = t := contourTime_of_between
    (by simpa only [P142.contourBefore_eq] using hb)
    (by simpa only [P142.contourAfter_eq] using ha)
  rw [hi]
  apply (P142.lt_life h).mpr
  refine lt_of_le_of_ne ht fun ht' => ?_
  apply he'.not_ge
  simpa only [ht'] using hb

theorem offspring_prime_boundary {γ : ℝ} {p : CutSample}
    (hd : P112.Marks p.1) (hg : P103.Tame p.2) (h0 : p.2.full 0 = 0)
    {n : ℕ} {c : PinchDisk S05.D}
    (hc : (cutReadout γ p).exploration.offspring n = some c) (q : ℝ) :
    c.prime q ∈ sphere (0 : ℂ) 1 := by
  change (rawCut γ p.1 p.2 n).map (pinchChild γ p.1 p.2) = some c at hc
  obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp hc
  have hp := (P112.pinch_run hd hg h0 hc').2.2.1
  exact mem_sphere_zero_iff_norm.mpr (P91.label_mem _ hp _)

theorem offspring_image_in_closed_parent {γ : ℝ} {p : CutSample}
    (hd : P112.Marks p.1) (hg : P103.Tame p.2) (h0 : p.2.full 0 = 0)
    {n : ℕ} {c : PinchDisk S05.D}
    (hc : (cutReadout γ p).exploration.offspring n = some c)
    (hC : Noncollapsed c.chart) (q : ℝ) :
    c.image q ∈ closedBall (0 : ℂ) 1 :=
  (offspring_inside_parent hc hC).2
    ⟨_, sphere_subset_closedBall (offspring_prime_boundary hd hg h0 hc q), rfl⟩

theorem offspring_image_off_child {γ : ℝ} {p : CutSample}
    (hd : P112.Marks p.1) (hg : P103.Tame p.2) (h0 : p.2.full 0 = 0)
    {n m : ℕ} {c e : PinchDisk S05.D}
    (hc : (cutReadout γ p).exploration.offspring n = some c)
    (he : (cutReadout γ p).exploration.offspring m = some e)
    (hC : Noncollapsed c.chart) (hE : Noncollapsed e.chart) (q : ℝ) :
    e.image q ∉ c.chart '' IGBlueprint.D := by
  have hq := offspring_prime_boundary hd hg h0 he q
  by_cases hnm : n = m
  · subst m
    have hce : c = e := Option.some.inj (hc.symm.trans he)
    subst e
    exact noncollapsed_boundary_off hC (mem_sphere_zero_iff_norm.mp hq)
  · exact fun hin => disjoint_left.mp
      (offspring_closure_disjoint hc he hC hE hnm) hin
      ⟨e.prime q, sphere_subset_closedBall hq, rfl⟩

theorem completedTrunk_avoids_child {γ : ℝ} {p : CutSample}
    (hd : P112.Marks p.1) (hg : P103.Tame p.2) (h0 : p.2.full 0 = 0)
    {n : ℕ} {c : PinchDisk S05.D}
    (hc : (cutReadout γ p).exploration.offspring n = some c)
    (hC : Noncollapsed c.chart) (t : ℝ≥0) :
    completedTrunk (cutReadout γ p) t ∉ c.chart '' IGBlueprint.D := by
  by_cases ht : (t : ℝ≥0∞) < (cutReadout γ p).exploration.lifetime
  · rw [completedTrunk_before _ _ ht]
    exact trunk_avoids_child hd hg h0 hc hC ht
  · rw [completedTrunk_after _ _ (le_of_not_gt ht)]
    exact fun hin => disjoint_left.mp (offspring_interior_misses_outer hc hC) hin
      (mem_sphere_zero_iff_norm.mpr hd.2.1)

theorem jumpComponent_mem {D : Type} {b : Branch D} {t : ℝ≥0} {a : Side}
    {c : PinchDisk D} (hc : jumpComponent b t a = some c) :
    ∃ n, b.exploration.offspring n = some c := by
  unfold jumpComponent at hc
  split_ifs at hc with h
  · exact ⟨Nat.find h, hc⟩

/-- The countable list of child boundaries plus the completed trunk and
parent circle cannot create an additional preimage of a child-interior value. -/
theorem occurrenceImage_off_child {γ : ℝ} {p : CutSample}
    (hd : P112.Marks p.1) (hg : P103.Tame p.2) (h0 : p.2.full 0 = 0)
    (hv : CornerRegular (branchPath (cutReadout γ p)))
    (hC : ∀ n c, (cutReadout γ p).exploration.offspring n = some c → Noncollapsed c.chart)
    {n : ℕ} {c : PinchDisk S05.D}
    (hc : (cutReadout γ p).exploration.offspring n = some c)
    (u : Occurrence (branchPath (cutReadout γ p))) :
    occurrenceImage (cutReadout γ p) u ∉ c.chart '' IGBlueprint.D := by
  unfold occurrenceImage
  dsimp only
  split_ifs with hu he hj
  · have houter : (cutReadout γ p).parent.point (toBool u.val.1)
        (contourHeight (branchPath (cutReadout γ p)) u.val.1 u.val.2) ∈
        sphere (0 : ℂ) 1 :=
      mem_sphere_zero_iff_norm.mpr (P91.label_mem _ hd.2.1 _)
    exact fun hin => disjoint_left.mp (offspring_interior_misses_outer hc (hC n c hc)) hin houter
  · exact fun hin => disjoint_left.mp (offspring_interior_misses_outer hc (hC n c hc)) hin
      (mem_sphere_zero_iff_norm.mpr hd.2.1)
  · cases hm : jumpComponent (cutReadout γ p)
        (contourTime (branchPath (cutReadout γ p)) u.val.1 u.val.2) u.val.1 with
    | none =>
      exact trunk_avoids_child hd hg h0 hc (hC n c hc)
        (contourTime_before_lifetime hv (lt_of_not_ge hu) (lt_of_not_ge he))
    | some e =>
      obtain ⟨m, hm'⟩ := jumpComponent_mem hm
      exact offspring_image_off_child hd hg h0 hc hm' (hC n c hc) (hC m e hm') _
  · exact trunk_avoids_child hd hg h0 hc (hC n c hc)
      (contourTime_before_lifetime hv (lt_of_not_ge hu) (lt_of_not_ge he))

end CriticalFK.P149
