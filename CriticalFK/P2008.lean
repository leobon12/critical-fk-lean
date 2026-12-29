import CriticalFK.P2008Copies
import CriticalFK.P2008Moved
import CriticalFK.P2057Close
import CriticalFK.P1993Plan
import CriticalFK.P463Close

/-! P2008: **the closing theorems.** `Gap4_of`: `P1553.Gap4` (roots, classes of copies), the first goal. `Gap3_of`: `P1553.Gap3`. `Gap8_plan`: `P1993.Gap8`
(rims and roots of w and r'), the second goal, from `P1993.Gap5` (order of the routes, P2058), the only piece which is not proved yet. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2008
open CriticalFK.I01
open P1552 P1553

/-- **`P1993.Gap8`** from the neighbouring gaps. -/
theorem Gap8_from (H : Named) (m2 : S44.Q13_fresh) (g4 : P1993.Gap4) (g5 : P1993.Gap5) (g6 : P1993.Gap6) : P1993.Gap8 := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a ha U V W P Q hVU hWV hPW hPQ hQV hQc
  have hF := H.base.base.input
  have := K13.surface_finite hx.1
  have ox := K13.surface_onSphere hx.1
  have hC := P474.critMap_exists_of H.base.base.cuts.cut.h53'
  have WI : P1761.WallInputs := ⟨P201.U6_1a_new,H.base.signs,H.base.base.sphere,P202.U6_1c_disk_of P201.U6_1a_new,P200.U6_1c_removal_of,H.base.base.walls⟩
  have hw := P1992.lower hF hx.1 hq (P1853.field_ae H.base.base.sphere H.base.base.walls (P1915.pull_walls WI ⟨P463.Q13_chart_of P201.U6_1a_new,m2,P463.Q13_transport_of,hC,
    P460.Q13_trunk_of,P460.Q13_loops_of P201.U6_1a_new,H.base.base.cuts.cut.dense⟩ z ha) ox hq)
  have hS := P1992.lower hF hx.1 hq (P1991.sweeps_ae H.base.base.sphere H.base.base.walls ox hq z ha)
  have h2 := P2056.second_ae H.base.base.sphere H.base.base.walls H.base.signs H.base.base.cuts.cut.h53' H.base.base.cuts.cut.dense m2 hF hy.1 hq' z ha
  obtain ⟨S4,T4,s4,t4,h4⟩ := g4 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a ha U V W P Q hVU hWV hPW hPQ hQV hQc
  obtain ⟨S5,T5,s5,t5,h5⟩ := g5 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a ha U V W P Q hVU hWV hPW hPQ hQV hQc
  obtain ⟨S6,T6,s6,t6,h6⟩ := g6 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a ha U V W P Q hVU hWV hPW hPQ hQV hQc
  refine ⟨_,_,((typical_ae H hx.1 hq).and (hS.and hw)).and (Filter.Eventually.and s4 (Filter.Eventually.and s5 s6)),
    ((typical_ae H hy.1 hq').and h2).and (Filter.Eventually.and t4 (Filter.Eventually.and t5 t6)),?_⟩
  rintro r ⟨⟨r1,r2,r3⟩,u4,u5,u6⟩ r' ⟨⟨r1',r2'⟩,v4,v5,v6⟩ w hM A A' g f g' f' al J
  have o : P1853.Over (w.1.1,w.2) (r'.1.1,r'.2) := ⟨al.signed.symm,al.root.symm⟩
  have met : ∀ n, Visited A n → K13.Met w.2.1 n := by rintro n ⟨b,rfl⟩; exact P1991.tour_met g.tour.1 b
  have sp : ∀ n, Visited A n → Spots w.2 n := fun n hn => by
    have mn := met n hn
    obtain ⟨k,_,hk,C,e2⟩ := charts_moved ha r1.plain.whole.able r2 r3 r2' o hM mn
    exact (kin_of C (r1.plain.whole.able.node hk) (fun j => hM.sharp.nodes n j mn (hM.sharp.ends n mn j)) ha (fun j => r1.plain.whole.firm k j hk)
      (r1.plain.rimmed.tour.charts.disks k hk) (hM.sharp.disks n mn) e2).spots (r1.raw k hk).spots
  have w4 := h4 r u4 r' v4 w hM A A' g f g' f' al trivial
  obtain ⟨⟨-,c2⟩,-,-⟩ := h5 r u5 r' v5 w hM A A' g f g' f' al w4
  have hPW' : onSphere P ⊆ onSphere W := image_mono hPW
  refine ⟨rims_pair g g' f f' c2 J (h6 r u6 r' v6 w hM A A' g f g' f' al J) (image_mono (subset_closure.trans hPQ.2)) hPW' sp (r1'.typ g'.tour),?_⟩
  exact roots_alike g g' f f' hM.sharp.charts (P2043.measured_moved ha r1.plain r2' o hM g r2 r3) r1'.plain al hPW'
    (hPW'.trans (image_mono ((subset_closure.trans hWV.2).trans (subset_closure.trans hVU.2))))

end CriticalFK.P2008

/-- **`P1553.Gap4`** (roots): the first goal. -/
theorem CriticalFK.P2008.Gap4_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h61 : CriticalFK.S10.P6_1) (hl : CriticalFK.S10.P5_7_line)
    (hsg : CriticalFK.S43.U6_1a_signs) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (ha : CriticalFK.S07.P5_7a) (h57 : CriticalFK.S07.P5_7_repaired)
    (h53' : CriticalFK.S44.P5_3) (hm : CriticalFK.S44.P5_3_mixed) (hd : CriticalFK.S44.Q13_dense) (hk : CriticalFK.S44.Q17_clock) (hf : CriticalFK.S44.Q13_fork) (hw : CriticalFK.S44.Q17_law)
    (hJ : CriticalFK.S44.R_jumpNodes) : CriticalFK.P1553.Gap4 :=
  CriticalFK.P2008.Gap4_named ⟨⟨⟨⟨⟨h53,h53',h57,hm,hd,hk⟩,CriticalFK.P463.CriticalReadout_measurable_of CriticalFK.P1719.critMap,hw⟩,hJ,hC,h61⟩,hsg,h1,h3,hT,h9,hf,ha⟩,hl⟩

theorem CriticalFK.P2008.Gap3_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h61 : CriticalFK.S10.P6_1) (h68 : CriticalFK.S10.L6_8) (hl : CriticalFK.S10.P5_7_line)
    (hsg : CriticalFK.S43.U6_1a_signs) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (ha : CriticalFK.S07.P5_7a) (h57 : CriticalFK.S07.P5_7_repaired)
    (h53' : CriticalFK.S44.P5_3) (hm : CriticalFK.S44.P5_3_mixed) (hd : CriticalFK.S44.Q13_dense) (hk : CriticalFK.S44.Q17_clock) (hf : CriticalFK.S44.Q13_fork) (hw : CriticalFK.S44.Q17_law)
    (hJ : CriticalFK.S44.R_jumpNodes) : CriticalFK.P1553.Gap3 := by
  have hr : CriticalFK.S44.CriticalReadout_measurable := CriticalFK.P463.CriticalReadout_measurable_of CriticalFK.P1719.critMap
  exact CriticalFK.P2008.Gap3_named ⟨⟨⟨⟨⟨h53,h53',h57,hm,hd,hk⟩,hr,hw⟩,hJ,hC,h61⟩,hsg,h1,h3,hT,h9,hf,ha⟩,hl⟩ (CriticalFK.P2042.Gap7_of hJ hC h61 h53 h53' h57 hm hd hk hr hw)
    (CriticalFK.P2006.Gap2_of (CriticalFK.P545.fieldInputs hC h61.1) hC h9 h61 hsg hl ha h53' hm hd hk hf hr hw h68)

/-- **`P1993.Gap8`** (rims and roots of one pair): the second goal, from the one open piece `P1993.Gap5`. -/
theorem CriticalFK.P2008.Gap8_plan (g5 : CriticalFK.P1993.Gap5) (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h61 : CriticalFK.S10.P6_1)
    (hl : CriticalFK.S10.P5_7_line) (hsg : CriticalFK.S43.U6_1a_signs) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (ha : CriticalFK.S07.P5_7a)
    (h57 : CriticalFK.S07.P5_7_repaired) (h53' : CriticalFK.S44.P5_3) (hm : CriticalFK.S44.P5_3_mixed) (hd : CriticalFK.S44.Q13_dense) (hk : CriticalFK.S44.Q17_clock) (hf : CriticalFK.S44.Q13_fork)
    (hw : CriticalFK.S44.Q17_law) (hJ : CriticalFK.S44.R_jumpNodes) (m2 : CriticalFK.S44.Q13_fresh) : CriticalFK.P1993.Gap8 := by
  have hr : CriticalFK.S44.CriticalReadout_measurable := CriticalFK.P463.CriticalReadout_measurable_of CriticalFK.P1719.critMap
  exact CriticalFK.P2008.Gap8_from ⟨⟨⟨⟨⟨h53,h53',h57,hm,hd,hk⟩,hr,hw⟩,hJ,hC,h61⟩,hsg,h1,h3,hT,h9,hf,ha⟩,hl⟩ m2 (CriticalFK.P2057.Gap4_of hJ hC h61 h53 h53' h57 hm hd hk) g5
    (CriticalFK.P2042.Gap6_of hJ hC h61 h53 h53' h57 hm hd hk hr hw hsg m2)

#print axioms CriticalFK.P2008.Gap4_of
#print axioms CriticalFK.P2008.Gap3_of
#print axioms CriticalFK.P2008.Gap8_plan
