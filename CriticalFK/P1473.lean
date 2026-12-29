import CriticalFK.P1473Glue
import CriticalFK.P1473Cover
import CriticalFK.P1683

/-! P1473: `P599.Gap6`, places of the flags which a block does not cover. At almost every sample of a chart every flag has, from
some size on, a corner in a sweep or a terminal (`late_covers`, from the finite statement `covers_all`); so the uncovered flags
leave in the limit what the late nodes in the sweeps and terminals outside of the block leave, and these are read from tree, places
and marks by one function for all surfaces of a kind. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1473
open I01 S08

/-- **From some size on every flag has a corner in the cell of a sweep or of a terminal.** -/
theorem late_covers (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : P1824.LateCovers := by
  intro κ Ω _ x hx c
  have := P599.Cut.markLaw_sfinite
  have := (P589.surface_core κ x hx).1
  have hb := P1692.base_ae (P1621.kind_of_surface hx) h1 h3
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb,
    P1160.quiet_ae (P1819.tree_measurable hx) (hb.mono fun ω h => h.2)] with s a1 a2 hR
  have H : P1514.Typ x.primary s.1 s.2 c.key.requests := ⟨a1.1, a1.2, a2, hR.mono fun j hj => hj.1.2.1⟩
  filter_upwards [hR, P1514.sit_ev H, P1683.clean_ev H] with j k1 k2 k3
  exact covers_all (P865.adm_of k1.1) k2 k3

/-- **`P599.Gap6`**, from the existence of the tree and the fan theorem of Section 4.8, Theorem 1.1 of Section 2 and
Proposition 5.9 of Section 8. -/
theorem Gap6_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1)
    (h9 : CriticalFK.S08.P5_9) : CriticalFK.P599.Gap6 := gap6_of h1 h3 hC h9 (late_covers h1 h3)

end CriticalFK.P1473
#print axioms CriticalFK.P1473.late_covers
#print axioms CriticalFK.P1473.Gap6_of
