import CriticalFK.P145Selection
import CriticalFK.P145Polarity

/-! Jumps of stopped and of shifted paths. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P756
open S07 P145

theorem left_of_eq {v w : CornerPath} {a : Side} {t : ℝ≥0} (ht : 0 < t) {q : ℝ}
    (h : ∀ r < t, sidePath v a r = sidePath w a r + q) :
    sideLeft v a t = sideLeft w a t + q := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  refine leftLim_eq_of_tendsto ?_
  refine (((P142.cadlag_side w a).tendsto_nhdsLT_leftLim t).add_const q).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr using (h r hr).symm

theorem jump_of_eq {v w : CornerPath} {a : Side} {t : ℝ≥0} (ht : 0 < t) {q : ℝ}
    (h : ∀ r ≤ t, sidePath v a r = sidePath w a r + q) : sideJump v a t = sideJump w a t := by
  unfold sideJump
  rw [h t le_rfl, left_of_eq ht fun r hr => h r hr.le]; ring

theorem stop_val (T : ℝ≥0) (w : RawPath) (r : ℝ≥0) : (stopPath T w).val r = w.val (min r T) := rfl

/-- The stopped path as a path with infinite lifetime. -/
def stp (T : ℝ≥0) (w : RawPath) : CornerPath := (⊤, stopPath T w)

theorem measurable_stp (T : ℝ≥0) : Measurable (stp T) :=
  measurable_const.prodMk (measurable_stopPath T)

theorem stp_jump {v : CornerPath} {T t : ℝ≥0} {a : Side} (ht : 0 < t) (htT : t ≤ T) :
    sideJump (stp T v.2) a t = sideJump v a t := by
  refine jump_of_eq (q := 0) ht fun r hr => ?_
  rw [add_zero]
  change coordinate a (v.2.val (min r T)) = coordinate a (v.2.val r)
  rw [min_eq_left (hr.trans htT)]

theorem stp_jump_late {v : CornerPath} {T t : ℝ≥0} {a : Side} (htT : T < t) :
    sideJump (stp T v.2) a t = 0 := by
  have ht : 0 < t := lt_of_le_of_lt zero_le htT
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have h : ∀ r, T ≤ r → sidePath (stp T v.2) a r = sidePath v a T := fun r hr => by
    change coordinate a (v.2.val (min r T)) = _
    rw [min_eq_right hr]; rfl
  unfold sideJump sideLeft
  rw [h t htT.le, sub_eq_zero]
  refine (leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)).symm
  filter_upwards [Ioo_mem_nhdsLT htT] with r hr using (h r hr.1.le).symm

theorem stp_isJump {v : CornerPath} {T : ℝ≥0} (hT : (T : ℝ≥0∞) < v.1) (j : ℝ≥0 × Side) :
    IsJump (stp T v.2) j ↔ IsJump v j ∧ j.1 ≤ T := by
  obtain ⟨t, a⟩ := j
  constructor
  · rintro ⟨h0, -, h⟩
    have htT : t ≤ T := by
      by_contra hc
      exact h (stp_jump_late (not_le.1 hc))
    exact ⟨⟨h0, (ENNReal.coe_le_coe.2 htT).trans_lt hT, by rwa [← stp_jump h0 htT]⟩, htT⟩
  · rintro ⟨⟨h0, -, h⟩, htT⟩
    exact ⟨h0, ENNReal.coe_lt_top, by rwa [stp_jump h0 htT]⟩

/-- Two paths which agree up to `T` after a constant shift. -/
def Shifted (z : ℝ × ℝ) (T : ℝ≥0) (v w : CornerPath) : Prop :=
  stopPath T w.2 = shiftPath z (stopPath T v.2)

theorem Shifted.jump {z : ℝ × ℝ} {T : ℝ≥0} {v w : CornerPath} (h : Shifted z T v w)
    {t : ℝ≥0} (ht : 0 < t) (htT : t ≤ T) (a : Side) : sideJump w a t = sideJump v a t := by
  refine jump_of_eq (q := coordinate a z) ht fun r hr => ?_
  have := congrFun (congrArg Subtype.val h) r
  change w.2.val (min r T) = z + v.2.val (min r T) at this
  rw [min_eq_left (hr.trans htT)] at this
  unfold sidePath
  rw [this]
  cases a <;> simp [coordinate, add_comm]

theorem Shifted.isJump {z : ℝ × ℝ} {T : ℝ≥0} {v w : CornerPath} (h : Shifted z T v w)
    (hv : (T : ℝ≥0∞) < v.1) (hw : (T : ℝ≥0∞) < w.1) {j : ℝ≥0 × Side} (hj : j.1 ≤ T) :
    IsJump w j ↔ IsJump v j := by
  constructor
  · rintro ⟨h0, -, h1⟩
    exact ⟨h0, (ENNReal.coe_le_coe.2 hj).trans_lt hv, by rwa [← h.jump h0 hj]⟩
  · rintro ⟨h0, -, h1⟩
    exact ⟨h0, (ENNReal.coe_le_coe.2 hj).trans_lt hw, by rwa [h.jump h0 hj]⟩

theorem shift_shift (z : ℝ × ℝ) (w : RawPath) : shiftPath (-z) (shiftPath z w) = w := by
  apply Subtype.ext
  funext r
  change -z + (z + w.val r) = w.val r
  simp

theorem measurable_isJump {T : Type*} [MeasurableSpace T] {v : T → CornerPath}
    {j : T → ℝ≥0 × Side} (hv : Measurable v) (hj : Measurable j) :
    MeasurableSet {x | IsJump (v x) (j x)} := by
  have h : ∀ a, MeasurableSet {x | sideJump (v x) a (j x).1 ≠ 0} := fun a =>
    (measurableSet_eq_fun ((measurable_sideJump_joint a).comp (hv.prodMk hj.fst))
      measurable_const).compl
  have e : {x | IsJump (v x) (j x)} = {x | 0 < (j x).1} ∩ ({x | ((j x).1 : ℝ≥0∞) < (v x).1} ∩
      (({x | (j x).2 = .left} ∩ {x | sideJump (v x) .left (j x).1 ≠ 0}) ∪
       ({x | (j x).2 = .right} ∩ {x | sideJump (v x) .right (j x).1 ≠ 0}))) := by
    ext x
    simp only [IsJump, mem_ofPred_eq, mem_inter_iff, mem_union]
    cases (j x).2 <;> simp
  rw [e]
  exact (measurableSet_lt measurable_const hj.fst).inter
    ((measurableSet_lt hj.fst.coe_nnreal_ennreal hv.fst).inter
      (((hj.snd (measurableSet_singleton _)).inter (h _)).union
        ((hj.snd (measurableSet_singleton _)).inter (h _))))

#print axioms measurable_isJump
end CriticalFK.P756
