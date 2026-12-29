import CriticalFK.P2162Held
import CriticalFK.P1991
import CriticalFK.P2038
import CriticalFK.P2056

/-! P2162: **`P2058.Gap3`** (what the moved exploration inherits), from named earlier steps only. For almost every exploration r all of `Pair` holds; the good field of w is that of r' (`Alike`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2162
open CriticalFK.I01

/-- **What the moved exploration inherits.** -/
theorem Gap3_of (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.P6_1) (hli : CriticalFK.S10.P5_7_line) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (h53 : CriticalFK.S07.P5_3) (h57 : CriticalFK.S07.P5_7_repaired) (h7a : CriticalFK.S07.P5_7a) (h5 : CriticalFK.S44.P5_3) (hx3 : CriticalFK.S44.P5_3_mixed) (hd : CriticalFK.S44.Q13_dense)
    (hc : CriticalFK.S44.Q17_clock) (hw : CriticalFK.S44.Q17_law) (hr : CriticalFK.S44.CriticalReadout_measurable) (hf : CriticalFK.S44.Q13_fork) (hq6 : CriticalFK.S44.Q16_curve) :
    CriticalFK.P2058.Gap3 := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy _ _ _ ht _ q q' hq hq' z a ha U V W P Q _ _ _ _ _ _
  have H : P1860.CutInputs := ⟨h53,h5,h57,hx3,hd,hc⟩
  have K : P2005.Inputs := ⟨H,hf,hli,h7a,hr,hw,hC,h6⟩
  have g1 : P1991.Everywhere P1991.Contacts := P1991.contacts_every ⟨H,hf,h7a,hr,hw,hC,h6⟩
  have hF : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)
  refine ⟨{r | P1991.Sound r ∧ (∀ B, P1552.Tour r B → P1552.Level r B) ∧ P2036.TreeFacts r.1.1 ∧ P1991.Known (r.1.1,r.2)},{r' | P1991.Known (r'.1.1,r'.2)},?_,
    (P2056.known_ae hF hC h6 hy.1 hq').mono fun _ h => h.1,?_⟩
  · filter_upwards [P1991.sound_ae hF H h1 h3 K g1 hx hq,P2038.level_every hC h6 hli P463.Q13_transport_of hq6 hc κ Ω x hx.1 q hq,
      P2056.fst_ae hF hx.1 hq (P2036.facts_ae h1 h3 hx.1),P2056.known_ae hF hC h6 hx.1 hq] with r a1 a2 a3 a4
    exact ⟨a1,a2,a3,a4.1⟩
  · rintro r ⟨⟨⟨B,hB⟩,b2,-,b4⟩,b5,b6,b7⟩ r' k' w M A A' G Fw - - E -
    have e1 : r'.2.1.1.1 = w.2.1.1.1 := E.signed
    have e2 : r'.2.1.1.2.2.1 = w.2.1.1.2.2.1 := E.root
    have c1 : P231.Fair r'.2.1.1.1 := k'.facts.fair
    have c2 : P1896.Rooted r'.2.1.1.1 r'.2.1.1.2.2.1 := P1991.centred_of k'
    exact held_of ⟨ht,ha,M,b2 B hB,(b5 B hB).cont,b4,b6.labels,G,Fw,b7.facts.fair,e1 ▸ c1,P1991.centred_of b7,e1 ▸ e2 ▸ c2⟩

end CriticalFK.P2162
#check (CriticalFK.P2162.Gap3_of : _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → CriticalFK.P2058.Gap3)
#print axioms CriticalFK.P2162.Gap3_of
