import CriticalFK.P231DiskTest
import CriticalFK.P231Branch
import CriticalFK.P231Tests
import CriticalFK.P229Joint

/-! P231: a branch with the laws of L5.6 (cut disks, remaining disk) is almost surely sound: its cut disks are regular, its remaining
disks at almost every time have the intrinsic boundary measure. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P231
open S07 (CriticalBranch MatchedJumps CornerRegular FullMarkedLaw MarkedPastLaw branchPath cutReadout)
open P100 (Fine2 state)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → CriticalBranch}

/-- Survival and positive lengths are the same. -/
theorem regular_iff {b : CriticalBranch} (h : CornerRegular (branchPath b)) (t : ℝ≥0) :
    b.exploration.lengths.val t ∈ F04.positiveQuadrant ↔ S05.Survives b.exploration t := by
  refine ⟨fun hq => ?_, h.2.2.2.1 t⟩
  by_contra hn
  have h1 : b.exploration.lengths.val t = 0 := h.2.2.2.2.2.1 t (not_lt.1 hn)
  rw [h1] at hq
  exact lt_irrefl _ hq.1

theorem ae_branch [SFinite μ] (hL : S04.L4_4_limit) (hI : S04.U4_3_intrinsic_version)
    (hm : AEMeasurable X μ)
    (hc : ∀ᵐ ω ∂μ, MatchedJumps (X ω) ∧ CornerRegular (branchPath (X ω)))
    (hF : FullMarkedLaw μ X) (hP : MarkedPastLaw μ X)
    (ha : ∀ᵐ ω ∂μ, ∃ d g, X ω = cutReadout 2 (d, g) ∧ P112.Marks d ∧ Fine2 g) :
    ∀ᵐ ω ∂μ, MatchedJumps (X ω) ∧ (∀ n c, (X ω).exploration.offspring n = some c → RootOK c.disk) ∧
      ∀ d g, X ω = cutReadout 2 (d, g) → Fine2 g → Sound d g := by
  have h1 := ae_child_test hm hF (hc.mono fun _ h => h.1) measurable_okTest okTest_invariant okTest_le fun l hl => okTest_K hL hI hl
  have hr : ∀ᵐ ω ∂μ, ∀ t, S05.Survives (X ω).exploration t →
      Tendsto (fun N => P229.tail (X ω).exploration (S05.dyadicAbove N t)) atTop
        (𝓝 (P229.tail (X ω).exploration t)) := ha.mono fun ω h => by
    obtain ⟨d, g, e, hd, hg⟩ := h
    rw [e]
    exact fun t hs => P229.tail_tendsto hd hg.gen hs
  have hf : ∀ t, ∀ᵐ ω ∂μ, S05.Survives (X ω).exploration t →
      P229.tail (X ω).exploration t ∈ P229.intrSet := by
    intro t
    have h2 := ae_post_test hm hP t (hc.mono fun ω h => (regular_iff h.2 _).1)
      measurable_markTest markTest_invariant markTest_le fun z hz => markTest_J hL hI hz
    filter_upwards [hc, h2, ha] with ω h hpost hactual hs
    obtain ⟨d, g, e, hd, hg⟩ := hactual
    have h3 := hpost ((regular_iff h.2 _).2 hs)
    rw [e] at hs h3 ⊢
    change S05.postValue (S05.pinchRun 2 d g) t markTest = 0 at h3
    change (t : ℝ≥0∞) < S05.duration 2 d g at hs
    rw [P104.post_elim, P229.remaining_eq t hs] at h3
    have h4 : Intr (state 2 d g (S05.completeAt 2 d g t)).1.1 := markTest_zero.1 h3
    change P229.tail (S05.pinchRun 2 d g) t ∈ P229.intrSet
    rw [P229.tail_eq hs]
    exact (P229.mem_intrSet _).2 h4
  have ht := P229.ae_times (measurable_explore.comp_aemeasurable hm)
    P229.measurableSet_intrSet hr hf
  filter_upwards [hc, h1, ht] with ω a b c
  refine ⟨a.1, fun n x hx => okTest_zero.1 (b n x hx), fun d g e hg => ⟨hg, fun n x hx => ?_, ?_⟩⟩
  · have h3 : (X ω).exploration.offspring n = some (S05.pinchChild 2 d g x) := by
      rw [e]
      show (S05.rawCut 2 _ _ n).map _ = _
      exact congrArg _ hx
    exact (okTest_zero.1 (b n _ h3)).intr
  · filter_upwards [c] with t ht ht0 hs
    have hs' : S05.Survives (X ω).exploration t.toNNReal := by rw [e]; exact hs
    have h3 := ht hs'
    change P229.tail (X ω).exploration t.toNNReal ∈ P229.intrSet at h3
    rw [e] at h3
    change P229.tail (S05.pinchRun 2 d g) t.toNNReal ∈ P229.intrSet at h3
    rw [P229.tail_eq hs] at h3
    exact (P229.mem_intrSet _).1 h3

end CriticalFK.P231
