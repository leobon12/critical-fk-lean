import CriticalFK.P1823Plan
import CriticalFK.P705Areas
import CriticalFK.P705Match

/-! P1842: different loops of the critical sphere have different areas on every choice of sides, and loops have area zero. The shift of the
field by bumps is done in `P705Areas` (`state_tie`, `DistinctAreas_of`), for the sampled sphere and the side `false` of the first loop. The
side `true` has the complementary area; two occurrences of one loop would not have disjoint traces; the area marks are forgotten. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1842
open ST3 (Occurrence occurrenceLoop)

theorem Gap1_of (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P1823.Gap1 := by
  refine P705.base_of_sample (p := P1823.LoopsApart) ?_
  have hd : ∀ᵐ y ∂S09.sphereSamplingLaw, y.1.2.IsSimpleDisjoint :=
    P705.sample_of_base (p := fun a => a.2.IsSimpleDisjoint) (Measure.quasiMeasurePreserving_snd.ae hC.2.2.2.1)
  filter_upwards [P705.DistinctAreas_of hC h9, P192.loops_two_sided h9, hd] with y h1 h3 h4
  have h0 (i : Occurrence y.1.2) := P192.two_sided_facts (h3 i)
  have sum (i : Occurrence y.1.2) (b : Bool) := P705.sides_sum (h4.1 i) (h0 i).1 (h0 i).2.1 b
  refine ⟨fun i j b c h => ?_, fun i => (h0 i).2.1⟩
  have hL : occurrenceLoop i = occurrenceLoop j := by
    cases b with
    | false => exact h1 i j c h
    | true =>
      refine h1 i j (!c) ?_
      rw [sum i false, sum j (!c), Bool.not_not]
      exact congrArg (1 - ·) h
  by_contra hij
  obtain ⟨p, hp⟩ := P170.trace_nonempty (occurrenceLoop i)
  exact disjoint_left.1 (h4.2 i j hij) hp (hL ▸ hp)

end CriticalFK.P1842
#print axioms CriticalFK.P1842.Gap1_of
