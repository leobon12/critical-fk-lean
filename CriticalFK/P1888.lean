import CriticalFK.P1888Mean
import CriticalFK.P1888Ae
import CriticalFK.P1869Plan
import CriticalFK.S07RepairP156

/-! P1888: `P1869.Gap2`. Almost every sample is good along a subsequence of every sequence of stages, the same for all continuous functions;
then `mean_at` (one sample) and `rim_path` (the exploration) give the limit. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1888
open I01 K13 P1869 P1867

/-- **`P1869.Gap2`.** -/
theorem Gap2_of (t1 : CriticalFK.S48.TreeExists) (t2 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3)
    (h57 : CriticalFK.S07.P5_7_repaired) (hm : CriticalFK.S44.P5_3_mixed) (hd : CriticalFK.S44.Q13_dense) (hk : CriticalFK.S44.Q17_clock) :
    CriticalFK.P1869.Gap2 := by
  intro g1 κ Ω _ x hx hn hX q hq E hE he r hr
  have hprob := (P589.surface_core κ x hx).1
  have := hq.markov
  obtain ⟨s, hs, h1⟩ := P1830.fast_subsequence (A := fun ε j => {ω | ∃ z, ε < dist (surfaceMap .marks x ω j z) z}) hn
    (fun j a b hab ω ⟨z, hz⟩ => ⟨z, hab.trans_lt hz⟩) hr
  refine ⟨s, hs, ?_⟩
  filter_upwards [g1 κ Ω x hx hn hX q hq E hE he, drawn_nice ⟨h53, h53', h57, hm, hd, hk⟩ hq hE he,
    drawn_fst (q := q) hE (seen_ae t1 t2 (P599.marked_of_surface κ x hx)), drawn_fst (q := q) hE h1, drawn_fst (q := q) hE he]
    with w a1 ⟨a2, a3⟩ a4 a5 a6 f hf
  obtain ⟨φ, b1, b2, b3⟩ := rim_path a2 a3
  rw [← a6] at b2
  rw [b3 f hf]
  refine mean_at a4 b1 b2 a1 (hr.comp hs) (fun ε hε => (a5 ε hε).mono fun j hj z => ?_) hf
  by_contra hc
  exact hj ⟨z, not_le.1 hc⟩

end CriticalFK.P1888
#print axioms CriticalFK.P1888.Gap2_of
