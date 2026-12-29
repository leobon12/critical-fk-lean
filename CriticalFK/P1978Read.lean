import CriticalFK.P1864All
import CriticalFK.P227Tame

/-! P1978: **the mean of every present node of the sweep is read from its field** (`ae_nodeReads`), and infinity is not on its rim (`ae_nodeReg`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1978
open S10 P209

/-- Reading in the window or in a larger one. -/
theorem restrict_read' {U D : Window} (hD : D ≤ U) (hT : P209.Tame D) (k : Fld U) (c : ℝ) : Reads D (restrictField D k) c ↔ Reads D k c := by
  unfold Reads
  refine iff_of_eq (congrArg (fun g => Tendsto g atTop (𝓝 0)) (funext fun m => ?_))
  have h : restrictField D k (asTest D (tt (pick m D))) = k (asTest U (tt (pick m D))) := by
    let φ' : Test D := ⟨tt (pick m D), (tt (pick m D)).contDiff, (tt (pick m D)).hasCompactSupport, (pick_ok hT m).1⟩
    have e : asTest D (tt (pick m D)) = φ' := Lib.N2_3.asTest_self (U := D) φ'
    rw [e, Lib.N2_3R.restrictField_apply hD]
    rfl
  rw [h]

/-- The mean is read from the field. -/
def SelfNP : P227.NP := fun E m h => P209.Tame E → Reads E h (m * heightGap)

theorem selfNP_meas : SelfNP.Meas := fun U => by
  have h1 : MeasurableSet {y : Window × ℝ × Fld U | P209.Tame y.1 → Reads y.1 y.2.2 (y.2.1 * heightGap)} :=
    P212.meas_imp (measurable_fst measurableSet_tame)
      (((measurable_fst.prodMk measurable_snd.snd).prodMk (measurable_snd.fst.mul_const heightGap)) (measurableSet_reads U))
  convert (measurable_fst (Lib.N25_1.measurableSet_le_window U)).inter h1 using 1
  ext y
  simp only [SelfNP, mem_ofPred_eq, mem_inter_iff, mem_preimage]
  exact and_congr_right fun h => forall_congr' fun hT => restrict_read' h hT _ _

theorem selfNP_null : SelfNP.Null := fun E hE m => by
  by_cases ht : P209.Tame E
  · have e : (gffLaw E fun _ => m * heightGap).map (restrictField E) = gffLaw E fun _ => m * heightGap := by
      have : (restrictField E : Fld E → Fld E) = id := funext fun T => P214.restrictField_self' E T
      rw [this, Measure.map_id]
    exact (reads_ae le_rfl (P202.admissible_of_dirichlet hE) ht e).mono fun T h _ => h
  · exact ae_of_all _ fun T h => absurd h ht

/-- Mean and pole of a node. -/
def NodeRead (N : HalfNode) : Prop := (P209.Tame N.domain → Reads N.domain N.field (N.mean * heightGap)) ∧ P227.Reg N.domain

/-- **All present nodes of all sides of all walls.** -/
theorem ae_nodeRead (h6 : P6_1) : ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls false J) W → ∀ s a, (P231.swp J W s a).present = true →
    NodeRead (P231.swp J W s a) := by
  have h1 : U6_1a := P201.U6_1a_new
  exact P227.walls_ae h1 h6.1 h6.2.1 (selfNP_meas.and P227.regNP_meas) (selfNP_null.and P227.regNP_null)

end CriticalFK.P1978
#print axioms CriticalFK.P1978.ae_nodeRead
