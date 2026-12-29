import CriticalFK.P471Prefix
import CriticalFK.P100Region

/-! Cut times and regions under an increasing change of time on a common prefix. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05

variable {d d' : MarkedD} {g g' : Geometry} {φ : ℝ≥0 → ℝ≥0} {S : ℝ≥0}

/-- A cut point is outside the target component at its birth. -/
theorem cuts_not_target {q : ℂ} (hq : P100.Cuts d g q)
    (hd : P112.Marks d) (hg : P100.Fair g) :
    q ∉ targetComponent d g (birthTime d g q).toNNReal := by
  intro h
  exact hq.2.2.2 (P112.comp_eq hq.comp
    (P112.target_spec hd hg.1 _).1 hq.2.2.1 h)

/-- The birth time is carried by the same change of time as the remaining domains. -/
theorem birth_along_domains
    (hd : P112.Marks d) (hg : P100.Fair g)
    (hc : ContinuousOn φ (Icc 0 S)) (hm : StrictMonoOn φ (Icc 0 S)) (h0 : φ 0 = 0)
    (he : ∀ r ≤ S, targetComponent d g r = targetComponent d' g' (φ r))
    {q : ℂ} (hq : P100.Cuts d g q) (hS : (birthTime d g q).toNNReal ≤ S) :
    birthTime d' g' q = (φ (birthTime d g q).toNNReal : ℝ≥0∞) := by
  let b := (birthTime d g q).toNNReal
  have hb : b ≤ S := hS
  have hn : q ∉ targetComponent d' g' (φ b) := by
    rw [← he b hb]
    exact cuts_not_target hq hd hg
  refine le_antisymm (iInf_le_of_le ⟨φ b, hn⟩ le_rfl) (le_iInf fun u => ?_)
  by_contra h
  have hu : u.1 < φ b := ENNReal.coe_lt_coe.1 (not_le.1 h)
  have hum : u.1 ∈ φ '' Icc 0 b := by
    rw [prefix_image (hc.mono (Icc_subset_Icc_right hb))
      (hm.mono (Icc_subset_Icc_right hb)) h0 rfl]
    exact ⟨zero_le, hu.le⟩
  obtain ⟨r, hr, er⟩ := hum
  have hrb : r < b := hr.2.lt_of_ne fun e => by rw [e] at er; exact hu.ne er.symm
  apply u.2
  rw [← er, ← he r (hr.2.trans hb)]
  exact hq.early hd hg hrb hq.2.2.1

/-- The region, including its least rational probe, is unchanged. -/
theorem region_along_domains
    (hd : P112.Marks d) (hg : P100.Fair g)
    (hc : ContinuousOn φ (Icc 0 S)) (hm : StrictMonoOn φ (Icc 0 S)) (h0 : φ 0 = 0)
    (he : ∀ r ≤ S, targetComponent d g r = targetComponent d' g' (φ r))
    (ht : ∀ r ≤ S, parentTrace d' g' (φ r) = parentTrace d g r)
    {q : ℂ} (hq : P100.Cuts d g q) (hS : (birthTime d g q).toNNReal ≤ S) :
    bornRegion d' g' q = bornRegion d g q := by
  have hb := birth_along_domains hd hg hc hm h0 he hq hS
  unfold bornRegion
  rw [hb, ENNReal.toNNReal_coe]
  congr 1
  unfold complementAt
  congr 1
  rw [← prefix_image (hc.mono (Icc_subset_Icc_right hS))
    (hm.mono (Icc_subset_Icc_right hS)) h0 rfl, ← image_comp]
  exact image_congr fun r hr => ht r (hr.2.trans hS)

/-- A cut in the common prefix is still a cut toward the second target. -/
theorem cuts_along_domains
    (hd : P112.Marks d) (hg : P100.Fair g)
    (hc : ContinuousOn φ (Icc 0 S)) (hm : StrictMonoOn φ (Icc 0 S)) (h0 : φ 0 = 0)
    (he : ∀ r ≤ S, targetComponent d g r = targetComponent d' g' (φ r))
    (ht : ∀ r ≤ S, parentTrace d' g' (φ r) = parentTrace d g r)
    {q : ℂ} (hq : P100.Cuts d g q) (hS : (birthTime d g q).toNNReal ≤ S) :
    P100.Cuts d' g' q := by
  have hb := birth_along_domains hd hg hc hm h0 he hq hS
  have hr := region_along_domains hd hg hc hm h0 he ht hq hS
  refine ⟨hq.1, ?_, ?_, ?_⟩
  · rw [hb]; exact ENNReal.coe_lt_top
  · rw [hr]; exact hq.2.2.1
  · rw [hr, hb, ENNReal.toNNReal_coe, ← he _ hS]
    exact hq.2.2.2

#print axioms cuts_along_domains
end CriticalFK.P471
