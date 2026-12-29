import CriticalFK.P1767Main
import CriticalFK.P1855Pos
import CriticalFK.P1855Words
import CriticalFK.P1855Near

/-! P1767: **`K13.InteriorContents`** from fair directions (`Fair`) and named earlier statements (`from_fair`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1767
open I01 K13 P1855

/-- For every surface: given marked sphere, height and J, the directions of the signed field J' against J are fair coins. -/
def Fair : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → ∀ q : Kernel Input Data, IsExploration q (inputLaw x) →
  FairBits (inputLaw x) q

theorem from_fair (hF : Fair) (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1)
    (hs : CriticalFK.S43.U6_1a_signs) (hM : CriticalFK.S43.WholePlaneMobius) (h5 : CriticalFK.S44.P5_3) (hl : CriticalFK.S44.Q13_loops)
    (hm : CriticalFK.S44.Q13_meet) (hd : CriticalFK.S44.Q13_dense) (hc : CriticalFK.S44.Q17_clock) (hJ : CriticalFK.S44.R_jumpNodes)
    (hy : CriticalFK.S44.Q13_layer) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.K13.InteriorContents := by
  intro Ω _ x hx ⟨q,hq⟩ K U hK
  have h0 : S10.U6_1a := P201.U6_1a_new
  have H : P1761.WallInputs := ⟨h0,hs,hC,P202.U6_1c_disk_of h0,P200.U6_1c_removal_of,h6⟩
  have iC : IsMarkovKernel fieldCompanionKernel := (P513.FieldCompanionExtension_of hC h6.1).1
  have iΛ : IsProbabilityMeasure (inputLaw x) := surface_finite hx
  have iP : IsMarkovKernel (P705.paintedKernel .marks) := inferInstance
  obtain ⟨S,hG,hS⟩ := goodSet_of h1 h3 hT h9 hC h6 hs h5 hl hm hd hc hJ hy hx hq
  have hO : OnSphere (inputLaw x) := surface_onSphere hx
  exact interior_core H (P706.WholeWallExhaustion_of h6 (P801.WholePlane_of h0 hs) hM) h1 h3 hT h9 hx hq hG hS (hF Ω x hx q hq)
    (worded_of hC h9 h6 hs hx iΛ hO hq) (loopsNear_of hC h6 hx) hK U

end CriticalFK.P1767
#print axioms CriticalFK.P1767.from_fair
