import CriticalFK.P962Fan

/-! P962: modes, nodes and continuation trees are measurable in the tape. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P962
open I01

variable {k : ℕ} (y : ST1.Sample (ST4.size k)) (c : FanCaller (ST1.representative y.1))

theorem callerDirection_measurable : Measurable (fun u : Seeds => callerDirection (y,u) c) :=
  (direction_disc y c.disk.outerFlag).measurable (fun b => c.positive && b)

/-- The side path as a function of the selected target and of the trace. -/
def pathOf (P : ℝ) (o : Option ℕ) (l : List (PeelEvent (ST1.representative y.1))) : S12.SidePath :=
  let initial := frameAt c.disk.boundary c.sourceIndex
    (c.disk.boundary.idxOf (o.getD c.active))
  let lengths := initial.lengths :: l.map (·.after.frame.lengths)
  GMCTilings.stepPath (Real.toNNReal (1 / F05.peelingTime P)) fun j =>
    let q := lengths[min j (lengths.length-1)]?.getD initial.lengths
    WithLp.toLp 2 ![(q.left : ℝ) / P, (q.right : ℝ) / P]

theorem callerPath_eq (P : ℝ) (u : Seeds) :
    callerPath (y,u) c P = pathOf y c P (c.target (y,u)) (callerTrace (y,u) c) := rfl

theorem callerPath_measurable (P : ℝ) : Measurable (fun u : Seeds => callerPath (y,u) c P) := by
  simp only [callerPath_eq]
  exact ((target_disc y c).comp₂ (trace_disc y c) Prod.mk).measurable
    fun q => pathOf y c P q.1 q.2

theorem callerNode_measurable (birth : ℕ) (P unit : ℝ) :
    Measurable (fun u : Seeds => callerNode (y,u) c birth P unit) := by
  unfold callerNode
  refine measurable_const.prodMk ?_
  refine measurable_const.prodMk ?_
  refine (callerDirection_measurable y c).prodMk ?_
  refine Measurable.prodMk ?_ ?_
  rotate_left
  refine Measurable.prodMk ?_ ?_
  rotate_left
  refine (show Measurable (fun _ : Seeds =>
    ENNReal.ofReal (unit * (S03.diskVolume c.disk.filling.2 : ℝ))) from
      measurable_const).prodMk ?_
  refine (callerPath_measurable y c P).prodMk ?_
  refine Measurable.prodMk ?_ ?_
  rotate_left 2
  · by_cases hf : c.fresh = true ∧ 0 < c.disk.filling.1
    · simp only [hf, and_self, ite_true]
      exact measurable_pi_apply _
    · simp only [hf, ite_false]
      exact measurable_const
  · exact (trace_disc y c).measurable fun l => ENNReal.ofReal (l.length / F05.peelingTime P)
  · refine measurable_pi_iff.2 fun j => ?_
    exact (targetAt_disc y c j).measurable fun o => (match o with
      | none => .inl ()
      | some slot => .inr ((c.disk.boundary.idxOf slot : ℝ) / c.disk.filling.1) : Unit ⊕ ℝ)
  · refine measurable_pi_iff.2 fun j => ?_
    exact ((targetAt_disc y c j.unpair.1).comp₂ (targetAt_disc y c j.unpair.2)
      Prod.mk).measurable fun o => (match o.1, o.2 with
      | some s, some t => .inr (if c.disk.boundary.idxOf s ≤ c.disk.boundary.idxOf t then 0 else 1)
      | _, _ => .inl () : Unit ⊕ ℕ)

theorem callerMode_measurable : Measurable (fun u : Seeds => callerMode (y,u) c) := by
  by_cases hf : c.fresh = true
  · simp only [callerMode, hf, ite_true]
    exact measurable_const.prodMk
      ((measurable_const.prodMk (callerDirection_measurable y c)).prodMk measurable_const)
  · simp only [callerMode, hf]
    have h := callerNode_measurable y c 0 1 1
    have h2 := h.snd.snd
    have h7 := h2.snd.snd.snd.snd.snd
    exact measurable_const.prodMk ((h.snd.fst.prodMk h2.fst).prodMk (h7.fst.prodMk h7.snd))

theorem callerTree_measurable (P unit : ℝ) :
    Measurable (fun u : Seeds => callerTree (y,u) c P unit) := by
  refine measurable_pi_iff.2 fun a => ?_
  have hm := (descend_disc y c a).read (g := fun o (u : Seeds) => (match o with
    | none => .inl ()
    | some d => .inr (callerNode (y,u) d (Encodable.encode a) P unit) :
      Unit ⊕ S12.PrimaryNode)) (by
    intro o
    cases o with
    | none => exact measurable_const
    | some d => exact measurable_inr.comp (callerNode_measurable y d _ P unit))
  convert hm using 1
  funext u
  unfold callerTree
  cases descendCaller (y,u) c a <;> rfl

end CriticalFK.P962
