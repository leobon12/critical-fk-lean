import CriticalFK.P564FanBorel
import CriticalFK.I01DefsChartCuts

/-! The whole continuation tree of a fixed caller is a Borel function of the tape (after
`P505Measurable` and `P505Readout`). -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P564
open I01

variable {k : ℕ} (y : ST1.Sample (ST4.size k))

theorem terminalCaller_measurable (c : Cl y) :
    Measurable (β := Option (Cl y)) (fun u : Seeds => terminalCaller (k := k) (y,u) c) := by
  let f : Option ℕ × List (Ev y) → Option (Cl y) := fun q => do
    let t ← q.1
    let last := q.2.getLast?
    let D := (last.map (fun e : Ev y => e.after.disk)).getD c.disk
    let active := (last.map (fun e : Ev y => e.after.frame.active)).getD c.active
    let eligible := c.eligible.filter (fun u => u ≠ t ∧ u ∈ D.boundary)
    if eligible = [] then none else
      some (⟨D,c.poolKey,c.originalRim,eligible,D.boundary.idxOf active,false,false⟩ : Cl y)
  exact (measurable_of_countable f).comp
    ((target_measurable y c).prodMk (callerTrace_measurable y c))

theorem callerChildren_measurable (c : Cl y) :
    Measurable (β := List (Cl y)) (fun u : Seeds => callerChildren (k := k) (y,u) c) := by
  have hmap (l : List (Ev y)) :
      Measurable (β := List (Cl y)) (fun u : Seeds => l.map (detachedCaller (k := k) (y,u) c)) := by
    induction l with
    | nil => exact measurable_const
    | cons a l ih =>
      exact (measurable_of_countable (fun q : Cl y × List (Cl y) => q.1 :: q.2)).comp
        ((detachedCaller_measurable y c a).prodMk ih)
  exact (measurable_of_countable (fun q : List (Cl y) × Option (Cl y) =>
    (q.1 ++ q.2.toList).mergeSort (fun a b => a.disk.filling.1 ≥ b.disk.filling.1))).comp
    ((measurable_varying (B := List (Cl y)) hmap (callerTrace_measurable y c)).prodMk
      (terminalCaller_measurable y c))

theorem descendCaller_measurable (a : List ℕ) (c : Cl y) :
    Measurable (β := Option (Cl y)) (fun u : Seeds => descendCaller (k := k) (y,u) c a) := by
  induction a generalizing c with
  | nil =>
    simp only [descendCaller]
    exact measurable_const
  | cons i a ih =>
    simp only [descendCaller]
    exact measurable_varying (B := Option (Cl y))
      (f := fun u (o : Option (Cl y)) => o.bind (fun d => descendCaller (k := k) (y,u) d a))
      (fun o => by cases o with
        | none => exact measurable_const
        | some d => exact ih d)
      ((measurable_of_countable (fun l : List (Cl y) => l[i]?)).comp
        (callerChildren_measurable y c))

theorem callerPath_measurable (c : Cl y) (P : ℝ) :
    Measurable (fun u : Seeds => callerPath (k := k) (y,u) c P) := by
  let f : Option ℕ × List (Ev y) → S12.SidePath := fun q =>
    let initial := frameAt c.disk.boundary c.sourceIndex
      (c.disk.boundary.idxOf (q.1.getD c.active))
    let lengths := initial.lengths :: q.2.map (fun e : Ev y => e.after.frame.lengths)
    GMCTilings.stepPath (Real.toNNReal (1 / F05.peelingTime P)) fun j =>
      let b := lengths[min j (lengths.length-1)]?.getD initial.lengths
      WithLp.toLp 2 ![(b.left : ℝ) / P, (b.right : ℝ) / P]
  have h := (measurable_of_countable f).comp
    ((target_measurable y c).prodMk (callerTrace_measurable y c))
  convert h using 1
  funext u
  simp only [callerPath, f, Function.comp_apply]

theorem callerNode_measurable (c : Cl y) (birth : ℕ) (P unit : ℝ) :
    Measurable (fun u : Seeds => callerNode (k := k) (y,u) c birth P unit) := by
  have hd : Measurable (fun u : Seeds => callerDirection (k := k) (y,u) c) :=
    (measurable_of_countable (fun b : Bool => c.positive && b)).comp
      (physicalDirection_measurable y c.disk.outerFlag)
  have hs : Measurable (fun u : Seeds =>
      if c.fresh ∧ 0 < c.disk.filling.1 then sourceSeed u c.disk.key else 0) := by
    split
    · exact measurable_pi_apply _
    · exact measurable_const
  have ht : Measurable (fun u : Seeds =>
      ENNReal.ofReal ((callerTrace (k := k) (y,u) c).length / F05.peelingTime P)) :=
    (measurable_of_countable (fun l : List (Ev y) =>
      ENNReal.ofReal (l.length / F05.peelingTime P))).comp (callerTrace_measurable y c)
  have hl : Measurable (fun u : Seeds => fun j => match c.targetAt (k := k) (y,u) j with
      | none => (Sum.inl () : Unit ⊕ ℝ)
      | some slot => .inr ((c.disk.boundary.idxOf slot : ℝ) / c.disk.filling.1)) := by
    refine measurable_pi_iff.2 fun j => ?_
    exact (measurable_of_countable (fun o : Option ℕ => match o with
      | none => (Sum.inl () : Unit ⊕ ℝ)
      | some slot => .inr ((c.disk.boundary.idxOf slot : ℝ) / c.disk.filling.1))).comp
        (targetAt_measurable y c j)
  have ho : Measurable (fun u : Seeds => fun j : ℕ =>
      match c.targetAt (k := k) (y,u) j.unpair.1, c.targetAt (k := k) (y,u) j.unpair.2 with
      | some s, some t => (Sum.inr (if c.disk.boundary.idxOf s ≤ c.disk.boundary.idxOf t
          then 0 else 1) : Unit ⊕ ℕ)
      | _, _ => .inl ()) := by
    refine measurable_pi_iff.2 fun j => ?_
    exact (measurable_of_countable (fun q : Option ℕ × Option ℕ => match q.1, q.2 with
      | some s, some t => (Sum.inr (if c.disk.boundary.idxOf s ≤ c.disk.boundary.idxOf t
          then 0 else 1) : Unit ⊕ ℕ)
      | _, _ => .inl ())).comp
      ((targetAt_measurable y c j.unpair.1).prodMk (targetAt_measurable y c j.unpair.2))
  exact measurable_const.prodMk (measurable_const.prodMk (hd.prodMk (hs.prodMk
    (ht.prodMk ((measurable_const (a := ENNReal.ofReal
      (unit * (S03.diskVolume c.disk.filling.2 : ℝ)))).prodMk ((callerPath_measurable y c P).prodMk (hl.prodMk ho)))))))

theorem callerTree_measurable (c : Cl y) (P unit : ℝ) :
    Measurable (fun u : Seeds => callerTree (k := k) (y,u) c P unit) := by
  refine measurable_pi_iff.2 fun a => ?_
  have h := measurable_varying (B := Unit ⊕ S12.PrimaryNode)
    (f := fun u (o : Option (Cl y)) => match o with
      | none => .inl ()
      | some d => .inr (callerNode (k := k) (y,u) d (Encodable.encode a) P unit))
    (fun o => by
      cases o with
      | none => exact measurable_const
      | some d => exact measurable_inr.comp (callerNode_measurable y d _ P unit))
    (descendCaller_measurable y a c)
  convert h using 1
  funext u
  simp only [callerTree]
  cases descendCaller (k := k) (y,u) c a <;> rfl

#print axioms callerTree_measurable
end CriticalFK.P564
