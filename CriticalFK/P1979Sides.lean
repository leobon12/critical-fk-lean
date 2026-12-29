import CriticalFK.P1979Defs
import CriticalFK.P1942Plan

/-! P1979: **the plan P1942 for `P1854.Gap3` gives the kernel of P1699 itself** (`SidesRecord_of`): the same eight pieces, no new one. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1979

theorem SidesRecord_of (h9 : CriticalFK.S08.P5_9) (hC : CriticalFK.S02.CLE4SphereLaw) (g1 : CriticalFK.P1942.Gap1) (g2 : CriticalFK.P1942.Gap2)
    (g3 : CriticalFK.P1942.Gap3) (g4 : CriticalFK.P1942.Gap4) (g5 : CriticalFK.P1942.Gap5) (g6 : CriticalFK.P1942.Gap6)
    (g7 : CriticalFK.P1942.Gap7) (g8 : CriticalFK.P1942.Gap8) : CriticalFK.P1979.SidesRecord := by
  intro Ω Z i1 i2 i3 i4 T Φ ζ w
  obtain ⟨Q, hQ⟩ := g1
  have hN := g2 Q hQ
  obtain ⟨J, hJ, hl⟩ := g3 Q hQ hN
  obtain ⟨F, hF⟩ := g4 Q hQ hN J hJ hl
  have hc := g8 J F hJ hF
  obtain ⟨κ, iκ, hκ, hK, -⟩ := P1942.embedding_of h9 hC hJ w.fan w.start
  obtain ⟨Y, j1, j2, μ, q, E, y, mq, mE, my, e1, e2, e3, hr⟩ := g7 Ω Z T Φ ζ w J F hJ hF hc κ hκ
  obtain ⟨m6, h6⟩ := g6 J F hJ hF hc
  obtain ⟨S, hS⟩ := P1942.reading_of w hc.prob (g5 J F hJ hc) m6 h6 hK mq mE my e1 e2 e3 hr
  exact ⟨κ, J, ⟨iκ, hJ.sigma, hJ.palm, hJ.pairs, hJ.good, hJ.moved, hJ.good', hκ⟩, Y, j1, j2, μ, q, E, S, hS⟩

end CriticalFK.P1979
#print axioms CriticalFK.P1979.SidesRecord_of
