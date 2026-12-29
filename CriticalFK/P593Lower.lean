import CriticalFK.P593Facts
import CriticalFK.P1825Plan

/-! P593: one Borel map finds the normalised continuations from the sight, for all extractions, from the five pieces of P1825. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P593
open I01 P559
open P887 (BlockRecord)

/-- What is known of one entry of a raw record: root shape, root area, the facts of P1825. -/
def Known (t : Bool) (i : ℕ) : Set BlockRecord :=
  P1785.Raw t i ∩ ({w | P1825.Facts i w.1.1 (w.1.2 i) (w.2 i)} ∩ {w | P559.nodeArea (w.2 i []) = (w.1.1.1 i).2.1})

theorem measurable_known (t : Bool) (i : ℕ) : MeasurableSet (Known t i) := by
  refine (P1785.measurable_raw t i).inter (.inter ?_ ?_)
  · exact (measurable_facts i).preimage (f := fun w : BlockRecord => (w.1.1, w.1.2 i, w.2 i)) (by fun_prop)
  · refine measurableSet_eq_fun ?_ (by fun_prop)
    exact P1295.continuous_nodeArea.measurable.comp (by fun_prop)

/-- Two known records with the same sight have the same normalised tree. -/
theorem known_equal {t : Bool} {i : ℕ} {v w : BlockRecord} (hv : v ∈ Known t i) (hw : w ∈ Known t i)
    (h : (normalRecord v).1 = (normalRecord w).1) : (normalRecord v).2 i = (normalRecord w).2 i := by
  have rc : ∀ {v : BlockRecord}, v ∈ Known t i → P1785.Rec t i (normalRecord v).1.1 ((normalRecord v).1.2 i) ((normalRecord v).2 i) := by
    intro v hv
    have h := (P1785.rec_of_raw hv.1).convert (r := 1) one_pos
    rwa [P887.convertPayload_one, P887.convertTree_one] at h
  have facts : ∀ {v : BlockRecord}, v ∈ Known t i → P1825.Facts i (normalRecord v).1.1 ((normalRecord v).1.2 i) ((normalRecord v).2 i) := by
    intro v hv
    have h := P1825.Facts.moved (r := 1) one_pos (show P1825.Facts i v.1.1 (v.1.2 i) (v.2 i) from hv.2.1)
    unfold P1786.moved at h
    rwa [P887.convertPayload_one, P887.convertTree_one] at h
  have area : ∀ {v : BlockRecord}, v ∈ Known t i → P559.nodeArea ((normalRecord v).2 i []) = ((normalRecord v).1.1.1 i).2.1 := by
    intro v hv
    exact (P1783.area_normal _ _ _).trans hv.2.2
  have r1 := rc hv
  have f1 := facts hv
  have a1 := area hv
  rw [h] at r1 f1 a1
  have h0 := r1.unique (rc hw)
  funext a
  by_cases ha : a = []
  · subst ha
    exact P559.node_eq_of_shape_area h0 (a1.trans (area hw).symm)
  · exact f1.equal (facts hw) h0 a ha

/-- **The maps h exist**, from the pieces of P1825. -/
theorem finds_exists (g1 : P1825.Gap1) (g2 : P1825.Gap2) (g3 : P1825.Gap3) (g4 : P1825.Gap4) (g5 : P1825.Gap5)
    (h1 : S48.TreeExists) (h3 : S48.FanTheorem) (hd : L7_15_dense_actual) :
    ∃ h : ℕ → Sight → TreeArray, (∀ n, Measurable (h n)) ∧ Finds h := by
  refine reads_of_set (Ψ := id) measurable_id (fun n => ⋂ i, Known (decide (i < n)) i) (fun n => .iInter fun i => measurable_known _ i)
    (fun n v hv w hw e => funext fun i => known_equal (mem_iInter.1 hv i) (mem_iInter.1 hw i) e) fun Ω _ p F L hp c hc b => ?_
  have hm := P1289.FiniteReaders_of P967.readout_borel P967.cut_borel P505.FiniteFanRealization_of Ω p F L hp c hc
  let g : BlockJoint c → BlockRecord := fun x => (localInput c b x, fun i => continuation c b i x)
  have hg : Measurable g := (measurable_localInput c b).prodMk (measurable_pi_iff.2 fun i => measurable_continuation c b i)
  have key : ∀ᵐ x ∂jointEnvelope p L c, ∀ i, P1825.Facts i (localInput c b x).1 ((localInput c b x).2 i) (continuation c b i x) ∧
      P559.nodeArea (continuation c b i x []) = ((localInput c b x).1.1 i).2.1 := by
    filter_upwards [P1825.facts_ae g1 g2 g3 g4 g5 h1 h3 hd hp hc b, P1295.limit_root (b := b) hp hm] with x a1 a2 i
    exact ⟨a1 i, a2 i⟩
  have hs : MeasurableSet {w : BlockRecord | ∀ i, P1825.Facts i w.1.1 (w.1.2 i) (w.2 i) ∧ P559.nodeArea (w.2 i []) = (w.1.1.1 i).2.1} := by
    simp only [ofPred_forall]
    refine .iInter fun i => .inter ?_ ?_
    · exact (measurable_facts i).preimage (f := fun w : BlockRecord => (w.1.1, w.1.2 i, w.2 i)) (by fun_prop)
    · refine measurableSet_eq_fun ?_ (by fun_prop)
      exact P1295.continuous_nodeArea.measurable.comp (by fun_prop)
  have hb : ∀ bound, ∀ᵐ z ∂limitChartMeasure p c bound, ∀ i, P1825.Facts i (L.actual c b z).2 ((L.cut c z).2.1 (some b) i) ((L.cut c z).2.2 (some b) i) ∧
      P559.nodeArea ((L.cut c z).2.2 (some b) i []) = ((L.actual c b z).2.1 i).2.1 := fun bound =>
    (ae_map_iff (p := fun x => g x ∈ {w : BlockRecord | ∀ i, P1825.Facts i w.1.1 (w.1.2 i) (w.2 i) ∧ P559.nodeArea (w.2 i []) = (w.1.1.1 i).2.1})
      (measurable_limitJointAt p F L hp c).aemeasurable (hg hs)).1 ((Measure.ae_sum_iff.1 key) bound)
  filter_upwards [ae_all_iff.2 fun i => P1785.raw_ae h1 h3 hp (b := b) hm i, (ae_allCharts p c _).2 hb] with z z1 z2
  exact mem_iInter.2 fun i => ⟨z1 i, (z2 i).1, (z2 i).2⟩

end CriticalFK.P593
