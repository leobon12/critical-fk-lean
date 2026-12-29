import CriticalFK.P1339
import CriticalFK.P1340
import CriticalFK.P1290Gap2

/-! P1342: the statements of Lemma 7.15 for compatible queries. `P559.Gap1` and the
stabilization statement follow from `P1289.Gap3` alone, besides the named inputs. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1342
open I01 P559

/-- Gaps 1 and 2 of P1289 are proved. -/
theorem P559Gap1_of (h3 : P1289.Gap3) (hread : I01.BlockReadoutBorel)
    (hcut : I01.ChartCutBorel) : P559.Gap1 :=
  P1289.Gap1_plan P1339.Gap1_of P1340.Gap2_of h3 hread hcut

theorem stabilization_of (h3 : P1289.Gap3) (hr : S08.P5_11) (hb : I01.L7_15_birth_keys_actual)
    (hf : I01.FiniteFanRealization) (hread : I01.BlockReadoutBorel) (hcut : I01.ChartCutBorel) :
    I01.L7_15_stabilization_actual :=
  L7_15_stabilization_actual_plan (P559Gap1_of h3 hread hcut) P1290.Gap2_of hr hb hf

/-- Every query found by the density statement may be used in the stabilization statement. -/
theorem compatible_of_dense {Ω : Type} {L : BlockLimits Ω} {c : FiniteChartCode}
    {b : Fin c.blocks} {z : Ω × MosaicMarks} {i j : ℕ} {t : ℚ}
    (hm : ((L.cut c z).2.1 (some b) i).1 = false) (hj : (diskEntryQuery j).1 = 0) :
    compatibleTest L c b z (Encodable.encode ((i,j+1,t) : PrefixTest)) := by
  have hdec : prefixTest (Encodable.encode ((i,j+1,t) : PrefixTest)) = (i,j+1,t) := by
    simp [prefixTest]
  simp only [compatibleTest, hdec]
  exact Or.inr ⟨hm, j, rfl, hj⟩

#print axioms P559Gap1_of
#print axioms stabilization_of
#print axioms compatible_of_dense
end CriticalFK.P1342
