import CriticalFK.P1882Rim

/-! P1882: **`P1825.Gap5`**. The labels of the pool of the disk itself are fresh (`P1882Own`), the labels of the entry are read from its
windows (`P1882Rim`). -/
noncomputable section
open MeasureTheory
namespace CriticalFK.P1882
open I01 S48 P559 P1825

/-- **The piece `Gap5` of the plan of P1825**, no hypotheses. -/
theorem Gap5_of : CriticalFK.P1825.Gap5 := by
  intro h1 h3 Ω _ p F L hp c hc b i
  filter_upwards [rim_ae h1 h3 hp hc b i, own_ae hp c hc b i] with x a1 a2 hm
  obtain ⟨b1, b2, b3⟩ := a1 hm
  obtain ⟨d1, d2, d3⟩ := a2 hm b1
  refine ⟨b2, b3, d1, d2, fun j m he => ?_⟩
  obtain ⟨y, hy, -⟩ := d1 j
  exact d3 j m y hy (he ▸ hy)

end CriticalFK.P1882

#print axioms CriticalFK.P1882.Gap5_of
#check (CriticalFK.P1882.Gap5_of : CriticalFK.P1825.Gap5)
