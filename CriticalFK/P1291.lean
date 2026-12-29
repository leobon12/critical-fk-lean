import CriticalFK.P1291Finite
import CriticalFK.P1291Limit
import CriticalFK.P1291Entries
import CriticalFK.P1291Marks
import CriticalFK.P1289Readers

/-! P1291: `P559.Gap3`, the open window of birth queries which share a longer prefix with the actual target. -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1291
open S08 I01 P559

/-- **Firm entries** for every marked extraction. -/
theorem firmEntries_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (hp : IsMarkedPrimaryExtraction p) (F : LocalReaders)
    (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) : FirmEntries c b i p F := by
  intro bound
  have pS : IsProbabilityMeasure seedsLaw := P657.seeds_probability
  have sM : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hbit : ∀ᵐ ω ∂p.law, ∀ j, (p.finite j ω).2.2.2 = false := ae_all_iff.2 fun j => by
    have h := P1311.start_bit (p.scale j)
    rw [← (hp.1.2.1 j).2.2] at h
    exact ae_of_ae_map (hp.1.2.1 j).2.1.aemeasurable h
  have hgood := P1311.good_ae hp ((P872.mesh_of_marked hp).mono fun ω h => h.2.2.2.2) (P1311.limitCutoffs_of h1 h3 _ p hp)
  have h : ∀ᵐ ω ∂p.law, (∀ j, (p.finite j ω).2.2.2 = false) ∧ P1311.Good p ω ∧ Upright p ω ∧ Dense p ω := by
    filter_upwards [hbit, hgood, limit_nodes h1 h3 hp] with ω a1 a2 a3 using ⟨a1, a2, a3⟩
  have hms : ∀ j, Measurable (p.finite j) := fun j => (hp.1.2.1 j).2.1
  filter_upwards [ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae h), ae_restrict_of_ae (neutral_ae hp),
    ae_restrict_mem (stable_measurable p hms c bound)] with z ⟨hb, hg, hu, hd⟩ hN hS ε hε
  have hr : ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2 :=
    (show ∀ᶠ j in atTop, z ∈ finiteChartEvent p c bound j from hS).mono fun j hj => hj.2
  obtain ⟨δ, hδ, H⟩ := entries_firm (b := b) hg hu hd hN hb hr i hε
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [H, hg.scale.eventually_gt_atTop 1] with j H hP hmode
  obtain ⟨d, hd', hf⟩ := P1295.mode_entry p F c b j i z hmode
  have hT : actualTree c b i (finiteJointAt p F c j z) =
      callerTree (p.finite j z.1).2.1 d (p.scale j) (pairAreaUnit (p.scale j)) := by
    have := P1295.finite_continuation p F c b j i z
    rw [hd'] at this
    exact this
  have hR : route c b i (finiteJointAt p F c j z) = (callerPath (p.finite j z.1).2.1 d (p.scale j),
      ENNReal.ofReal ((callerTrace (p.finite j z.1).2.1 d).length / F05.peelingTime (p.scale j))) := by
    unfold route; rw [hT]; rfl
  rw [hR]
  exact firm_of_steps hP (H d hd' hf)

/-- **The open window of an inherited entry.** -/
theorem Gap3_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (hr : CriticalFK.I01.BlockReadoutBorel) (hc : CriticalFK.I01.ChartCutBorel) : CriticalFK.P559.Gap3 := by
  intro _ _ _ hf Ω _ p F L hp c hsep b
  have hm := P1289.FiniteReaders_of hr hc hf Ω p F L hp c hsep
  refine ae_all_iff.2 fun i => ?_
  exact window c b i hp hm (finiteAgreement_of c b i p F hp.1)
    (positivity_of c b i hp hm (firmEntries_of h1 h3 hp.1 F c b i))

end CriticalFK.P1291
#print axioms CriticalFK.P1291.Gap3_of
