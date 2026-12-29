import CriticalFK.P2163Kid
import CriticalFK.P2058Plan
import CriticalFK.P1991

/-! P2163: **`P2058.Gap4`** (partners of the addresses near P). The deterministic part is `partners` (`P2163Kid`); `Contacts` of r' is `P1991.contacts_every`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2163
open CriticalFK.I01
open P1552 P1553 P1993

theorem Gap4_of (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.P6_1) (h53 : CriticalFK.S07.P5_3) (h57 : CriticalFK.S07.P5_7_repaired) (h7a : CriticalFK.S07.P5_7a)
    (h5 : CriticalFK.S44.P5_3) (hx3 : CriticalFK.S44.P5_3_mixed) (hd : CriticalFK.S44.Q13_dense) (hc : CriticalFK.S44.Q17_clock) (hw : CriticalFK.S44.Q17_law)
    (hr : CriticalFK.S44.CriticalReadout_measurable) (hf : CriticalFK.S44.Q13_fork) : CriticalFK.P2058.Gap4 := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy _ _ _ _ _ q q' hq hq' z a _ U V W P Q _ _ hPW _ _ _
  have H : P1860.CutInputs := ⟨h53,h5,h57,hx3,hd,hc⟩
  have g : P1991.Everywhere P1991.Contacts := P1991.contacts_every ⟨H,hf,h7a,hr,hw,hC,h6⟩
  have hF : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)
  refine ⟨univ,{r' | (∀ A, Tour r' A → P1991.Contacts r' A) ∧ K13.Realizes r'.1.1 r'.2},ae_of_all _ fun _ => mem_univ _,
    (g κ' Ω' y T' F' N hy q' hq').and (P1991.joint_of hF hy.1 hq' hq'.shown),?_⟩
  rintro r - r' ⟨k1,k2⟩ w hwm A A' hG _ hG' _ hA ⟨hW,hH⟩
  exact partners ⟨hG,hG',hA,hW,hH,k1 A' hG'.tour,hwm.sharp.charts,k2.charts,image_mono hPW⟩

end CriticalFK.P2163
#print axioms CriticalFK.P2163.Gap4_of
#check (CriticalFK.P2163.Gap4_of : CriticalFK.S02.CLE4SphereLaw → CriticalFK.S10.P6_1 → CriticalFK.S07.P5_3 → CriticalFK.S07.P5_7_repaired → CriticalFK.S07.P5_7a → CriticalFK.S44.P5_3 →
  CriticalFK.S44.P5_3_mixed → CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock → CriticalFK.S44.Q17_law → CriticalFK.S44.CriticalReadout_measurable → CriticalFK.S44.Q13_fork → CriticalFK.P2058.Gap4)
