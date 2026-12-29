import CriticalFK.P505Measurable
import CriticalFK.P505Marks
import CriticalFK.P505Incidence
import CriticalFK.I01StatementsPrimary

noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P505
open I01

variable {k : ℕ} (y : ST1.Sample (ST4.size k))

/-- The path as a function of the target and the trace. -/
def pathOf (c : FanCaller (ST1.representative y.1)) (P : ℝ)
    (q : Option ℕ × List (PeelEvent (ST1.representative y.1))) : S12.SidePath :=
  let initial := frameAt c.disk.boundary c.sourceIndex
    (c.disk.boundary.idxOf (q.1.getD c.active))
  let lengths := initial.lengths ::
    q.2.map (fun e : PeelEvent (ST1.representative y.1) => e.after.frame.lengths)
  GMCTilings.stepPath (Real.toNNReal (1 / F05.peelingTime P)) fun j =>
    let b := lengths[min j (lengths.length-1)]?.getD initial.lengths
    WithLp.toLp 2 ![(b.left : ℝ) / P, (b.right : ℝ) / P]

theorem callerPath_measurable (c : FanCaller (ST1.representative y.1)) (P : ℝ) :
    Measurable (fun u : Seeds => callerPath (y,u) c P) := by
  have h : (fun u : Seeds => callerPath (k := k) (y,u) c P) =
      fun u => pathOf y c P (c.target (y,u), callerTape y c u) := by
    funext u
    rfl
  rw [h]
  exact (measurable_of_countable (pathOf y c P)).comp
    ((target_measurable y c).prodMk (callerTrace_measurable y c))

def labelOf (c : FanCaller (ST1.representative y.1)) (o : Option ℕ) : Unit ⊕ ℝ :=
  o.elim (.inl ()) fun slot => .inr ((c.disk.boundary.idxOf slot : ℝ) / c.disk.filling.1)

def orderOf (c : FanCaller (ST1.representative y.1)) (q : Option ℕ × Option ℕ) : Unit ⊕ ℕ :=
  q.1.elim (.inl ()) fun s => q.2.elim (.inl ()) fun t =>
    .inr (if c.disk.boundary.idxOf s ≤ c.disk.boundary.idxOf t then 0 else 1)

theorem callerNode_eq (c : FanCaller (ST1.representative y.1)) (birth : ℕ) (P unit : ℝ)
    (u : Seeds) : callerNode (k := k) (y,u) c birth P unit =
    (birth, c.positive, c.positive && physicalDirection (k := k) (y,u) c.disk.outerFlag,
      (if c.fresh ∧ 0 < c.disk.filling.1 then sourceSeed u c.disk.key else 0),
      ENNReal.ofReal ((callerTape y c u).length / F05.peelingTime P),
      ENNReal.ofReal (unit * (S03.diskVolume c.disk.filling.2 : ℝ)), callerPath (k := k) (y,u) c P,
      (fun j => labelOf y c (c.targetAt (y,u) j)),
      (fun j => orderOf y c (c.targetAt (y,u) j.unpair.1, c.targetAt (y,u) j.unpair.2))) := by
  have h1 : (fun j => labelOf y c (c.targetAt (y,u) j)) = fun j => match c.targetAt (y,u) j with
      | none => .inl ()
      | some slot => .inr ((c.disk.boundary.idxOf slot : ℝ) / c.disk.filling.1) := by
    funext j
    cases c.targetAt (y,u) j <;> rfl
  have h2 : (fun j : ℕ => orderOf y c (c.targetAt (y,u) j.unpair.1, c.targetAt (y,u) j.unpair.2)) =
      fun j => match c.targetAt (y,u) j.unpair.1, c.targetAt (y,u) j.unpair.2 with
      | some s, some t => .inr (if c.disk.boundary.idxOf s ≤ c.disk.boundary.idxOf t then 0 else 1)
      | _, _ => .inl () := by
    funext j
    cases c.targetAt (y,u) j.unpair.1 <;> cases c.targetAt (y,u) j.unpair.2 <;> rfl
  rw [h1, h2]
  rfl

theorem callerNode_measurable (c : FanCaller (ST1.representative y.1))
    (birth : ℕ) (P unit : ℝ) : Measurable (fun u : Seeds => callerNode (y,u) c birth P unit) := by
  have hd : Measurable (fun u : Seeds =>
      c.positive && physicalDirection (k := k) (y,u) c.disk.outerFlag) :=
    (measurable_of_countable (fun b : Bool => c.positive && b)).comp
      (physicalDirection_measurable y c.disk.outerFlag)
  have hs : Measurable (fun u : Seeds =>
      if c.fresh ∧ 0 < c.disk.filling.1 then sourceSeed u c.disk.key else 0) := by
    split
    · exact measurable_pi_apply _
    · exact measurable_const
  have ht : Measurable (fun u : Seeds =>
      ENNReal.ofReal ((callerTape y c u).length / F05.peelingTime P)) :=
    (measurable_of_countable (fun l : List (PeelEvent (ST1.representative y.1)) =>
      ENNReal.ofReal (l.length / F05.peelingTime P))).comp (callerTrace_measurable y c)
  have hl : Measurable (fun u : Seeds => fun j => labelOf y c (c.targetAt (y,u) j)) :=
    Measurable.of_eval fun j =>
      (measurable_of_countable (labelOf y c)).comp (targetAt_measurable y c j)
  have ho : Measurable (fun u : Seeds => fun j : ℕ =>
      orderOf y c (c.targetAt (y,u) j.unpair.1, c.targetAt (y,u) j.unpair.2)) :=
    Measurable.of_eval fun j => (measurable_of_countable (orderOf y c)).comp
      ((targetAt_measurable y c j.unpair.1).prodMk (targetAt_measurable y c j.unpair.2))
  simp only [callerNode_eq]
  exact measurable_const.prodMk (measurable_const.prodMk (hd.prodMk (hs.prodMk
    (ht.prodMk (measurable_const.prodMk ((callerPath_measurable y c P).prodMk (hl.prodMk ho)))))))

theorem finitePrimary_seed_measurable (t : ST1.Flag (ST4.size k)) (a : List ℕ)
    (P unit : ℝ) : Measurable (fun u : Seeds => finitePrimary ⟨k,(y,u),t⟩ P unit a) := by
  let F : Seeds → Option (FanCaller (ST1.representative y.1)) → Unit ⊕ S12.PrimaryNode :=
    fun u o => o.elim (.inl ()) fun c => .inr (callerNode (k := k) (y,u) c (Encodable.encode a) P unit)
  have h : (fun u : Seeds => finitePrimary ⟨k,(y,u),t⟩ P unit a) =
      fun u => F u (finiteTape y t a u) := by
    funext u
    simp only [finitePrimary, finiteTape, F]
    cases finiteCaller ⟨k,(y,u),t⟩ a <;> rfl
  rw [h]
  refine measurable_varying (f := F) (fun o => ?_) (finiteCaller_measurable y t a)
  cases o with
  | none => exact measurable_const
  | some c => exact measurable_inr.comp (callerNode_measurable y c _ P unit)

theorem sample_class_measurable (n : ℕ+) : Measurable (fun y : ST1.Sample n => y.1) :=
  P191.measurable_sigma_out _ (fun _ => measurable_const)

theorem finitePrimary_measurable (P unit : ℝ) (a : List ℕ) :
    Measurable (fun z : PalmSample => finitePrimary z P unit a) := by
  apply P191.measurable_sigma_out
  intro k
  apply measurable_from_prod_countable_left
  intro t
  let f : ST1.F (ST4.size k) × Seeds → Unit ⊕ S12.PrimaryNode := fun q =>
    finitePrimary ⟨k,(⟨q.1,ST1.cornerMarks _⟩,q.2),t⟩ P unit a
  have hm : Measurable f := measurable_from_prod_countable_right fun M =>
    finitePrimary_seed_measurable ⟨M,ST1.cornerMarks _⟩ t a P unit
  convert hm.comp (((sample_class_measurable _).comp measurable_fst).prodMk measurable_snd) using 1
  funext x
  obtain ⟨⟨M,m⟩,u⟩ := x
  exact finitePrimary_marks m (ST1.cornerMarks _) u t P unit a

theorem palmWeight_measurable (P : ℝ) : Measurable (palmWeight P) := by
  apply P191.measurable_sigma_out
  intro k
  apply measurable_from_prod_countable_left
  intro t
  let f : ST1.F (ST4.size k) → ℝ≥0∞ := fun M =>
    palmWeight P ⟨k,(⟨M,ST1.cornerMarks _⟩,fun _ => 0),t⟩
  exact (measurable_of_countable f).comp ((sample_class_measurable _).comp measurable_fst)

theorem pairLaw_cut (hr : S03.U3_ring) (P : ℝ) :
    ∀ᵐ z ∂pairLaw P, ∃ pair, embeddedCut (markedLoop z) = some pair := by
  apply Measure.ae_smul_measure
  apply (ae_withDensity_iff (palmWeight_measurable P)).mpr
  apply Filter.Eventually.of_forall
  intro z hz
  have hb : z.2.2.2 = false := by
    by_contra h
    exact hz (by simp [palmWeight,h])
  exact embeddedCut_exists hr (markedLoop z) hb

end CriticalFK.P505
