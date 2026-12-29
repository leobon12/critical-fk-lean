import CriticalFK.P1513Settle
import CriticalFK.P548Plan
import CriticalFK.P1164Area

/-! P1513: `P548.Gap1`: "all pieces of a request are valid" is eventually constant, for random and for exact sizes. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1513
open I01 S08 P1153 P1374 P1160

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

/-- All seeds of all stages are inside of the interval, for finite laws which the tape law dominates. -/
theorem seeds_ae (hf : ∀ j, Measurable (p.finite j)) (hl : ∀ j, (p.law.map (p.finite j)).map P562.palmTape ≪ seedsLaw) :
    ∀ᵐ ω ∂p.law, ∀ j (q : SeedKey), (p.finite j ω).2.1.2 q ∈ Ioo (0:ℝ) 1 := by
  refine ae_all_iff.2 fun j => ?_
  have h1 : ∀ᵐ u ∂seedsLaw, ∀ q : SeedKey, u q ∈ Ioo (0:ℝ) 1 := by
    refine ae_all_iff.2 fun q => ?_
    have : IsProbabilityMeasure seedLaw := P657.seed_probability
    have h := measurePreserving_eval_infinitePi (fun _ : SeedKey => seedLaw) q
    have h0 : ∀ᵐ x ∂seedLaw, x ∈ Ioo (0 : ℝ) 1 := by
      rw [seedLaw, ← restrict_Ioo_eq_restrict_Ico]
      exact ae_restrict_mem measurableSet_Ioo
    exact h.quasiMeasurePreserving.ae h0
  exact ae_of_ae_map (hf j).aemeasurable (ae_of_ae_map P562.palmTape_measurable.aemeasurable ((hl j).ae_le h1))

/-- Almost every sample is ready for almost all marks. -/
theorem ready_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (X : P964.Ext p)
    (hs : ∀ᵐ ω ∂p.law, ∀ j (q : SeedKey), (p.finite j ω).2.1.2 q ∈ Ioo (0:ℝ) 1) :
    ∀ᵐ ω ∂p.law, ∀ᵐ m ∂mosaicMarkLaw, Ready p ω m := by
  have pp := X.prob
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hq := Measure.ae_ae_of_ae_prod (quiet_ae X.tree (X.conv.mono fun ω h => h.good))
  filter_upwards [P964.base_ae X, X.conv, P964.keyed_ae h1 h3 X, hs, hq] with ω a1 a2 a3 a4 a5
  filter_upwards [a5] with m a5
  exact ⟨a1, a2, fun A => by have h := (a3 A).seed; first | exact h | exact h.1.ne', a5, a4⟩

/-- **`P548.Gap1`.** -/
theorem Gap1_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P548.Gap1 := by
  intro Ω _ p hp hm h
  have key : P964.Ext p ∧ ∀ᵐ ω ∂p.law, ∀ j (q : SeedKey), (p.finite j ω).2.1.2 q ∈ Ioo (0:ℝ) 1 := by
    rcases hp with hp | ⟨n, hp⟩
    · refine ⟨P964.ext_raw h1 h3 ⟨hp, hm⟩, seeds_ae (fun j => (hp.2.1 j).2.1) fun j => ?_⟩
      rw [(hp.2.1 j).2.2]
      exact P562.pairLaw_tape_ac _
    · have X := P964.ext_exact h1 h3 hp
      refine ⟨X, seeds_ae X.finite fun j => ?_⟩
      rw [(hp.2.2.1 j).2]
      exact ((P1164.exact_ac_pair (n j) (X.pos j)).map P562.palmTape_measurable).trans (P562.pairLaw_tape_ac _)
  filter_upwards [ready_ae h1 h3 key.1 key.2] with ω hω
  filter_upwards [hω] with m g
  exact settle g h

end CriticalFK.P1513
#print axioms CriticalFK.P1513.Gap1_of
