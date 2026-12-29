import CriticalFK.P2015Near
import CriticalFK.P2015Ranks
import CriticalFK.P2015Rims
import CriticalFK.P1925Plan

/-! P2015: `P1925.Gap2`. At one key near a typical scale a chart lives at all marks which occur, and the sides fix the places and the rims.
`OneKind` is used for the births only; the places, the ranks and the spots of the marks agree for all sides. -/
noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
namespace CriticalFK.P2015
open I01 P1402 P1923 P1893
open P1925 (Good OneKind OneKey NearAt sides)

theorem Gap2_of : CriticalFK.P1925.Gap2 := by
  intro hO c hc bound P hP1 hP
  obtain ⟨ok, hok, hO⟩ := hO c hc bound P hP1 hP
  refine ⟨ok, hok, fun s hs => ?_⟩
  obtain ⟨V₁, a1, a2, n₁, a3⟩ := hO s hs
  obtain ⟨V₂, b1, b2, b3⟩ := P1984.calm_near hP1 hP hs
  obtain ⟨n₂, b3⟩ := eventually_atTop.1 b3
  refine ⟨V₁ ∩ V₂ ∩ {s | BridgesApart c s}, (a1.inter b1).inter (bridges_open c), ⟨⟨a2, b2⟩, bridges_generic hs⟩, max n₁ n₂, ?_⟩
  rintro j hj k hk hkok ⟨⟨k1, k2⟩, k3⟩ σ m x σ' m' y hx hy
  have hP0 : 0 < P j := by linarith [hP1 j]
  have Hx : H22.Whole c (P j) m x := hx.draft.whole hx.code
  have Hy : H22.Whole c (P j) m' y := hy.draft.whole hy.code
  have ex : rawChartKey c x (P j) m = k := hx.key
  have ey : rawChartKey c y (P j) m' = k := hy.key
  have D : Duo c (P j) m x m' y := ⟨hc, hP1 j, Hx, Hy, apart_of Hx (by rw [ex]; exact k3), ex.trans ey.symm⟩
  have hK : P1984.Calm c (P j) (rawChartKey c x (P j) m) := by
    rw [ex]
    refine b3 j ((le_max_right _ _).trans hj) k k2 ?_
    rw [← ex, P1960.lin_central Hx.1]
    exact div_pos (by exact_mod_cast hx.draft.2.2.2.2.1) hP0
  obtain ⟨g1, g2, g3, g4⟩ := D.move hK hx.draft
  have hl : H22.layout c (P j) m' x = H22.layout c (P j) m x := by unfold H22.layout P1751.piecesOf; rw [g4]
  have G : Good c bound (P j) k m' σ x := ⟨hy.marks, g1, g2.2, g3.trans ex, by unfold P1925.sides; rw [hl]; exact hx.side⟩
  refine ⟨G, hl, ?_⟩
  rintro rfl
  have Hx' : H22.Whole c (P j) m' x := g1.whole g2.2
  have D' : Duo c (P j) m' x m' y := ⟨hc, hP1 j, Hx', Hy, apart_of Hx' (by rw [g3, ex]; exact k3), (g3.trans ex).trans ey.symm⟩
  have hj' := (le_max_left _ _).trans hj
  have K := a3 j hj' j hj' k k hk hkok k1 hk hkok k1 _ _ _ _ _ G hy
  exact ⟨(D'.layout (G.side.trans hy.side.symm)).symm.trans hl, fun b hb => D'.rim g1 K hb⟩

end CriticalFK.P2015
#print axioms CriticalFK.P2015.Gap2_of
