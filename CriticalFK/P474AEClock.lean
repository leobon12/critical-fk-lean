import CriticalFK.P474AEPath
import CriticalFK.P474StrictClock

/-! A flat raw inverse makes
the càdlàg representative constant on the interior of that interval. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S07

theorem pathReadout_flat {γ : ℝ} {d : S05.MarkedD} {g : S05.Geometry}
    {s t : ℝ≥0} (ht : (t : ℝ≥0∞) < S05.duration γ d g)
    (he : S05.completeAt γ d g s = S05.completeAt γ d g t)
    {u v : ℝ≥0} (hu : u ∈ Ico s t) (hv : v ∈ Ico s t) :
    (P475.pathReadout γ d g).val u = (P475.pathReadout γ d g).val v := by
  by_cases h : ∃ z, AERep (P475.rawSplit γ d g) z
  · obtain ⟨z, hz⟩ := h
    rw [P475.pathReadout_of hz]
    have hc : ∀ r ∈ Ioo s t,
        P475.rawSplit γ d g r = S05.splitAt γ d g (S05.completeAt γ d g s) := by
      intro r hr
      have hrT : (r : ℝ≥0∞) < S05.duration γ d g :=
        (ENNReal.coe_lt_coe.2 hr.2).trans ht
      have htime : S05.completeAt γ d g r = S05.completeAt γ d g s :=
        le_antisymm ((P103.completeAt_mono γ d g hr.2.le ht).trans_eq he.symm)
          (P103.completeAt_mono γ d g hr.1.le hrT)
      simp only [P475.rawSplit, hrT, ite_true, htime]
    have hconst : ∀ᵐ r : ℝ, s < r.toNNReal → r.toNNReal < t →
        z.val r.toNNReal = S05.splitAt γ d g (S05.completeAt γ d g s) := by
      filter_upwards [hz] with r hr hs' ht'
      have hr0 : 0 < r := Real.toNNReal_pos.1 ((show 0 ≤ s from zero_le).trans_lt hs')
      exact (hr hr0).trans (hc _ ⟨hs', ht'⟩)
    exact (cadlag_eq_const_on hconst hu).trans (cadlag_eq_const_on hconst hv).symm
  · have he0 : P475.pathReadout γ d g = S05.constantLengths 0 := by
      exact dite_eq_right h
    rw [he0]
    rfl

theorem inverse_strict_pathReadout {γ : ℝ} {d : S05.MarkedD} {g : S05.Geometry}
    (hc : IntrinsicClock (S05.duration γ d g, P475.pathReadout γ d g))
    {s t : ℝ≥0} (hst : s < t) (ht : (t : ℝ≥0∞) < S05.duration γ d g) :
    S05.completeAt γ d g s < S05.completeAt γ d g t := by
  refine lt_of_le_of_ne (P103.completeAt_mono γ d g hst.le ht) ?_
  intro he
  let v : CornerPath := (S05.duration γ d g, P475.pathReadout γ d g)
  obtain ⟨w, hsw, hwt⟩ := exists_between hst
  obtain ⟨u, hu, hj⟩ := intrinsic_active hc .left hsw
    ((ENNReal.coe_lt_coe.2 hwt).trans ht)
  have huT : u < t := hu.2.trans_lt hwt
  have hconst : ∀ r ∈ Ico s t, v.2.val r = v.2.val s := fun r hr =>
    pathReadout_flat ht he hr ⟨le_rfl, hst⟩
  haveI : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, hu.1⟩
  have hl : sideLeft v .left u = sidePath v .left s := by
    apply leftLim_eq_of_tendsto
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu.1)] with r hr hsr
    exact (congrArg (coordinate .left)
      (hconst r ⟨hsr.le, hr.trans huT⟩)).symm
  apply hj
  change sideJump v .left u = 0
  rw [sideJump, hl]
  exact sub_eq_zero.2 (congrArg (coordinate .left) (hconst u ⟨hu.1.le, huT⟩))

theorem inverse_strict_two
    (lengthReadout_two : ∀ d g, S05.lengthReadout 2 d g = P475.pathReadout 2 d g)
    {d : S05.MarkedD} {g : S05.Geometry}
    (hc : IntrinsicClock (branchPath (cutReadout 2 (d, g))))
    {s t : ℝ≥0} (hst : s < t) (ht : (t : ℝ≥0∞) < S05.duration 2 d g) :
    S05.completeAt 2 d g s < S05.completeAt 2 d g t := by
  apply inverse_strict_pathReadout (s := s) (t := t) ?_ hst ht
  change IntrinsicClock (S05.duration 2 d g, S05.lengthReadout 2 d g) at hc
  rwa [lengthReadout_two] at hc

end CriticalFK.P474
