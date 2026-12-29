import CriticalFK.P1341Neutral
import CriticalFK.P1341Transfer
import CriticalFK.P1291Entries
import CriticalFK.P1291Limit

/-! P1341: **the actual parent of a chart agrees with the readable window of its tests** (Gap 3 of
the plan P1289). The entries of a block are firm at almost every stable chart, hence the limit
continuation stays away from its target, and the support of the marked limit gives the agreement. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1341
open S48 I01 P559 P1289 P1291

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

theorem pathPositive_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (hp : IsMarkedPrimaryExtraction p) (F : LocalReaders) (c : FiniteChartCode) (b : Fin c.blocks)
    (bound i : ℕ) : PathPositive p F c b bound i := by
  have hms : ∀ j, Measurable (p.finite j) := fun j => (hp.1.2.1 j).2.1
  filter_upwards [ae_restrict_of_ae (ready_ae h1 h3 hp),
    ae_restrict_mem (P1291.stable_measurable p hms c bound)] with z g hz ε hε
  have hr : ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2 := hz.mono fun j h => h.2
  obtain ⟨δ, hδ, h⟩ := P1291.entries_firm (b := b) g.good g.upright g.dense g.neutral g.bit hr i hε
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h, g.good.scale.eventually_gt_atTop 1] with j h hP hm
  obtain ⟨d, hd, hfr⟩ := P1295.mode_entry p F c b j i z hm
  have hT : actualTree c b i (finiteJointAt p F c j z) = callerTree (p.finite j z.1).2.1 d (p.scale j)
      (pairAreaUnit (p.scale j)) := by
    refine (P1295.finite_continuation p F c b j i z).trans ?_
    rw [hd]; rfl
  have hfirm := P1291.firm_of_steps hP (h d hd hfr)
  intro q hq a
  rw [hT] at hq ⊢
  exact hfirm q hq a

/-- **Gap 3 of the plan P1289.** -/
theorem Gap3_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) :
    CriticalFK.P1289.Gap3 := by
  intro _ _ hf hread hcut Ω _ p F L hp c hsep b bound n ι hι _ η hη
  have hm := FiniteReaders_of hread hcut hf Ω p F L hp c hsep
  have haway : ∀ᵐ v ∂η, Away c b (prefixTest n).1 v.1 := by
    have h1 := positive_of_path hp hm (pathPositive_of h1 h3 hp.1 F c b bound (prefixTest n).1)
    have h2 : normalized (emptyJoint c) (limitChartJoint p L c bound)
        {x | Away c b (prefixTest n).1 x}ᶜ = 0 :=
      normalized_null _ (measurableSet_away c b _).compl (ae_iff.1 h1)
        (fun h => h fun hm => by simp [emptyJoint, freshMode] at hm)
    rw [← hη.2.1] at h2
    exact ae_of_ae_map measurable_fst.aemeasurable (ae_iff.2 h2)
  filter_upwards [marked_support hp.1 hm (TestReaders_of c b n).2 hη, haway] with v hv ha hs hc
  exact marked_agrees hp.1 hι hv ha hs hc

#print axioms Gap3_of
end CriticalFK.P1341
