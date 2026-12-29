import CriticalFK.S07DefsConvergence
import CriticalFK.P142Measurable
import MoT.Pf.S27_F1a

/-! The finite selection in Lemma 5.4a: its minimum is an actual jump, and
the stopping time is measurable for the coordinate sigma algebra. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P145
open S07

def Selected (q : JumpTest) (v : CornerPath) (t : ℝ≥0) : Prop :=
  t ≤ q.horizon ∧ IsJump v (t, q.side) ∧
    q.threshold < |sideJump v q.side t| ∧
    F04.translatedPath (0, 0) v.2 t ∈ q.postSet ∧
    Function.leftLim v.2.val t ∈ q.preSet ∧ sideJump v q.side t ∈ q.sizeSet

theorem selected_finite (q : JumpTest) (v : CornerPath) (hq : 0 < q.threshold) :
    {t | Selected q v t}.Finite := by
  refine (MoT.Pf.S27_F1.finite_jumps (P142.cadlag_side v q.side) hq q.horizon).subset ?_
  intro t ht
  exact ⟨ht.1, ht.2.2.1⟩

theorem selectedStop_lt_iff (q : JumpTest) (v : CornerPath) (r : ℝ≥0∞) :
    selectedStop q v < r ↔ ∃ t, Selected q v t ∧ (t : ℝ≥0∞) < r := by
  simp only [selectedStop, iInf_lt_iff]
  exact ⟨fun ⟨t, ht⟩ => ⟨t.val, t.property, ht⟩,
    fun ⟨t, ht, hr⟩ => ⟨⟨t, ht⟩, hr⟩⟩

theorem selectedStop_eq_top_iff (q : JumpTest) (v : CornerPath) :
    selectedStop q v = ⊤ ↔ ¬ ∃ t, Selected q v t := by
  rw [← not_lt_top_iff, selectedStop_lt_iff]
  simp

theorem selectedStop_attained (q : JumpTest) (v : CornerPath) (hq : 0 < q.threshold)
    (h : ∃ t, Selected q v t) :
    ∃ t, Selected q v t ∧ selectedStop q v = (t : ℝ≥0∞) ∧
      ∀ s, Selected q v s → t ≤ s := by
  obtain ⟨t, ht, hmin⟩ := Set.exists_min_image {t | Selected q v t} id
    (selected_finite q v hq) h
  refine ⟨t, ht, le_antisymm ?_ ?_, hmin⟩
  · exact iInf_le (fun s : {s // Selected q v s} => (s.val : ℝ≥0∞)) ⟨t, ht⟩
  · exact le_iInf fun s => ENNReal.coe_le_coe.2 (hmin s.val s.property)

theorem selectedStop_spec (q : JumpTest) (v : CornerPath) (hq : 0 < q.threshold)
    (h : selectedStop q v < v.1) :
    Selected q v (selectedStop q v).toNNReal := by
  obtain ⟨t, ht, he, -⟩ := selectedStop_attained q v hq
    ((selectedStop_lt_iff q v v.1).1 h |>.imp fun _ h => h.1)
  simpa [he] using ht

theorem selectedStop_pos (q : JumpTest) (v : CornerPath) (hq : 0 < q.threshold) :
    0 < selectedStop q v := by
  by_cases h : ∃ t, Selected q v t
  · obtain ⟨t, ht, he, -⟩ := selectedStop_attained q v hq h
    rw [he]
    exact ENNReal.coe_pos.2 ht.2.1.1
  · rw [(selectedStop_eq_top_iff q v).2 h]
    exact ENNReal.zero_lt_top

theorem leftLim_pair (v : CornerPath) (t : ℝ≥0) :
    Function.leftLim v.2.val t = (sideLeft v .left t, sideLeft v .right t) := by
  rcases eq_or_lt_of_le (show 0 ≤ t from zero_le) with ht | ht
  · subst t
    simp only [sideLeft, leftLim_eq_of_eq_bot _
      (show 𝓝[<] (0 : ℝ≥0) = ⊥ by simp)]
    rfl
  · have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    exact tendsto_nhds_unique (v.2.property.tendsto_nhdsLT_leftLim t)
      (((P142.cadlag_side v .left).tendsto_nhdsLT_leftLim t).prodMk_nhds
        ((P142.cadlag_side v .right).tendsto_nhdsLT_leftLim t))

theorem measurable_path_joint :
    Measurable (fun p : CornerPath × ℝ≥0 => p.1.2.val p.2) :=
  (P142.measurable_side_joint .left).prodMk (P142.measurable_side_joint .right)

theorem measurable_leftLim_joint :
    Measurable (fun p : CornerPath × ℝ≥0 => Function.leftLim p.1.2.val p.2) := by
  simp only [leftLim_pair]
  exact (P142.measurable_left_joint .left).prodMk (P142.measurable_left_joint .right)

theorem measurable_sideJump_joint (a : Side) :
    Measurable (fun p : CornerPath × ℝ≥0 => sideJump p.1 a p.2) :=
  (P142.measurable_side_joint a).sub (P142.measurable_left_joint a)

theorem measurableSet_selected (q : JumpTest) (hq : AdmissibleTest q)
    {t : CornerPath → ℝ≥0} (ht : Measurable t) :
    MeasurableSet {v | Selected q v (t v)} := by
  have mp := measurable_id.prodMk ht
  have mj := (measurable_sideJump_joint q.side).comp mp
  have ml := measurable_leftLim_joint.comp mp
  have mv := measurable_path_joint.comp mp
  have hj : MeasurableSet {v | IsJump v (t v, q.side)} :=
    (measurableSet_lt measurable_const ht).inter
      ((measurableSet_lt ht.coe_nnreal_ennreal measurable_fst).inter
        (measurableSet_eq_fun mj measurable_const).compl)
  convert (measurableSet_le ht (measurable_const (a := q.horizon))).inter (hj.inter
    ((measurableSet_lt (measurable_const (a := q.threshold)) mj.abs).inter
      ((mv hq.2.2.1.measurableSet).inter
        ((ml hq.2.1.measurableSet).inter (mj hq.2.2.2.1.measurableSet))))) using 1
  ext v
  simp [Selected, F04.translatedPath, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl]

theorem selectedStop_lt_enumeration (q : JumpTest) (v : CornerPath) (r : ℝ≥0∞) :
    selectedStop q v < r ↔ ∃ n : ℕ,
      Selected q v (P142.code (jumpEnumeration v n)).2.1 ∧
      ((P142.code (jumpEnumeration v n)).2.1 : ℝ≥0∞) < r := by
  rw [selectedStop_lt_iff]
  constructor
  · rintro ⟨t, ht, hr⟩
    obtain ⟨n, hn⟩ := (P142.isJumpEnumeration.2 v).1 (t, q.side) |>.1 ht.2.1
    exact ⟨n, by simpa [hn, P142.code] using ht,
      by simpa [hn, P142.code] using hr⟩
  · rintro ⟨n, ht, hr⟩
    exact ⟨_, ht, hr⟩

theorem measurable_selectedStop (q : JumpTest) (hq : AdmissibleTest q) :
    Measurable (selectedStop q) := by
  refine measurable_of_Iio fun r => ?_
  simp only [preimage, mem_Iio, selectedStop_lt_enumeration, ofPred_exists]
  refine MeasurableSet.iUnion fun n => ?_
  have mt := (P142.measurable_code n).snd.fst
  exact (measurableSet_selected q hq mt).inter
    (measurableSet_lt mt.coe_nnreal_ennreal measurable_const)

#print axioms selectedStop_attained
#print axioms measurable_selectedStop

end CriticalFK.P145
