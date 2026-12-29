import CriticalFK.P2122Apart
import CriticalFK.P2122RingReads

/-! P2122: `P1192.Gap4`: if the state in front of a sweep or a designated jump converges, the state behind it converges. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2122
open I01 S08 P564 P1192

/-- **`P1192.Gap4`.** -/
theorem Gap4_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1192.Gap4 := by
  intro Ω _ p F L h c hc bound
  by_cases h0 : limitChartMeasure p c bound = 0
  · exact ⟨∅, by rw [h0, Measure.map_zero]; simp, fun s hs => hs.elim⟩
  obtain ⟨x₀, P₀, m₀, H⟩ := good_chart h1 h3 h.1 c bound h0
  refine ⟨_, apart_ae h1 h3 h hc, fun s hs t ht hb => ?_⟩
  by_cases hκ : ∃ κ, AlongKeys p c bound s κ
  · have hr : Reads p c bound s t := by
      obtain ⟨r, hr, hm⟩ := ht
      cases r with
      | sweep a u v => exact sweep_reads h hc hr
      | bridge a ε => exact bridge_reads h hc hr
      | face a ε => exact ring_reads h hc H hr rfl
      | chunk a ε u v => exact ring_reads h hc H hr rfl
      | _ => rcases hm with hm | hm <;> cases hm
    exact after_converges h.1.1.1 (real_sure h hc) ht hb hr (hs hκ t ht hb) (marks_tend h hc)
  · -- no key along s: nothing to prove
    obtain ⟨g, g1, g2, -⟩ := hb
    exact ⟨g, g1, g2, fun ε _ κ hκ' => absurd ⟨κ, hκ'⟩ hκ⟩

end CriticalFK.P2122
#print axioms CriticalFK.P2122.Gap4_of
