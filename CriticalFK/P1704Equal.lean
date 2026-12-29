import CriticalFK.P1115Congr
import CriticalFK.P1651Key
import CriticalFK.P1637Defs

/-! P1704: the marks of the finite maps are replaced by others. The exploration does not read the marks, so all clauses of a
primary extraction stay true (`P1704Marks`). Here: the readings of one finite map. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1704
open I01

abbrev Marks (z : PalmSample) := ST1.MarkTriple (ST1.representative z.2.1.1.1).1.val

/-- The finite map z with the marks m. -/
def remark (z : PalmSample) (m : Marks z) : PalmSample := ⟨z.1,((⟨z.2.1.1.1,m⟩,z.2.1.2),z.2.2)⟩

section one
variable (z : PalmSample) (m : Marks z)

theorem finiteCaller_eq (a : S12.Address) : finiteCaller (remark z m) a = finiteCaller z a :=
  P505.finiteCaller_marks m z.2.1.1.2 z.2.1.2 z.2.2 a

theorem callerTrace_eq (c : FanCaller (ST1.representative z.2.1.1.1)) :
    callerTrace (remark z m).2.1 c = callerTrace z.2.1 c := P505.callerTrace_marks m z.2.1.1.2 z.2.1.2 c

theorem requestTrace_eq (a : S12.Address) : requestTrace (remark z m) a = requestTrace z a := by
  unfold requestTrace
  rw [finiteCaller_eq]
  cases finiteCaller z a with
  | none => rfl
  | some c => exact callerTrace_eq z m c

theorem requestState_eq (a : S12.Address) (i : ℕ) : requestState (remark z m) a i = requestState z a i := by
  unfold requestState
  rw [finiteCaller_eq]
  cases finiteCaller z a with
  | none => rfl
  | some c =>
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    exact congrArg (fun q : List (PeelEvent (ST1.representative z.2.1.1.1)) => (q[i-1]?).map (·.after)) (callerTrace_eq z m c)

theorem finitePrimary_eq (P u : ℝ) : finitePrimary (remark z m) P u = finitePrimary z P u :=
  funext fun a => P505.finitePrimary_marks m z.2.1.1.2 z.2.1.2 z.2.2 P u a

theorem requestJump_eq (a : S12.Address) (P : ℝ) (ε : ℚ) (f : Bool) (r : ℕ) :
    requestJump (remark z m) a P ε f r = requestJump z a P ε f r := by
  unfold requestJump jumpIndices
  exact congrArg (fun q : List (PeelEvent (ST1.representative z.2.1.1.1)) =>
    (((List.range q.length).filter fun i : ℕ =>
      match ((q[i]?).map (fun e => e.step) : Option F14.Step) with
      | some (.bridge _ j) => !f ∧ (ε:ℝ)*P < j
      | some (.face _ runs) => f ∧ (ε:ℝ)*P < max runs.length runs.sum
      | none => false)[r]?).bind fun i => (q[i]?).bind fun e => some (i,e)) (requestTrace_eq z m a)

theorem exploredCell_eq (a : S12.Address) (l r : ℕ) : exploredCell (remark z m) a l r = exploredCell z a l r := by
  unfold exploredCell
  simp only [requestTrace_eq, requestState_eq]
  rfl

theorem data_eq (a : S12.Address) : P564.callerData z.2.1.1.1 z.2.2 a (z.2.1.1.2,z.2.1.2) =
    P564.callerData z.2.1.1.1 z.2.2 a (m,z.2.1.2) := by
  have h1 := P564.mosaicCaller_marks (M := z.2.1.1.1) (t := z.2.2) (z.2.1.1.2,z.2.1.2) (m,z.2.1.2) rfl a
  have h2 : callerTrace (k := z.1) (⟨z.2.1.1.1,z.2.1.1.2⟩,z.2.1.2) = callerTrace (k := z.1) (⟨z.2.1.1.1,m⟩,z.2.1.2) :=
    funext fun c => P505.callerTrace_marks z.2.1.1.2 m z.2.1.2 c
  have h3 : ∀ o : Option (FanCaller (ST1.representative z.2.1.1.1)),
      ((o.map (callerTrace (k := z.1) (⟨z.2.1.1.1,z.2.1.1.2⟩,z.2.1.2))).getD []) =
        ((o.map (callerTrace (k := z.1) (⟨z.2.1.1.1,m⟩,z.2.1.2))).getD []) := fun o => by rw [h2]
  refine Prod.ext h1 (Prod.ext ?_ ?_)
  · exact congrArg (fun o : Option (FanCaller (ST1.representative z.2.1.1.1)) =>
      o.bind fun c => c.target (k := z.1) (⟨z.2.1.1.1,m⟩,z.2.1.2)) h1
  · exact (congrArg (fun o : Option (FanCaller (ST1.representative z.2.1.1.1)) =>
      (o.map (callerTrace (k := z.1) (⟨z.2.1.1.1,z.2.1.1.2⟩,z.2.1.2))).getD []) h1).trans (h3 _)

theorem pieces_eq (P : ℝ) (h : ℕ) (w : MosaicMarks) : finiteMosaicPieces (remark z m) P h w =
    (finiteMosaicPieces z P h w).map (P564.conv (M := z.2.1.1.1) (t := z.2.2) (z.2.1.1.2,z.2.1.2) (m,z.2.1.2)) :=
  P564.finiteMosaicPieces_congr (M := z.2.1.1.1) (t := z.2.2) (u := (z.2.1.1.2,z.2.1.2)) (v := (m,z.2.1.2)) P h w fun _ _ => data_eq z m _

theorem source_eq (a : S12.Address) : P1115.sourceOk (remark z m) a ↔ P1115.sourceOk z a := by
  have h : mosaicCaller (remark z m) a = mosaicCaller z a := (congrArg Prod.fst (data_eq z m a)).symm
  unfold P1115.sourceOk
  rw [h]
  cases mosaicCaller z a <;> exact Iff.rfl

theorem valid_of {P : ℝ} {h : ℕ} {w : MosaicMarks}
    (hv : ∀ q ∈ finiteMosaicPieces (remark z m) P h w, q.Valid P (mosaicRequests h) w) :
    ∀ q ∈ finiteMosaicPieces z P h w, q.Valid P (mosaicRequests h) w := fun q hq =>
  (P1115.valid_conv (M := z.2.1.1.1) (t := z.2.2) (u := (z.2.1.1.2,z.2.1.2)) (v := (m,z.2.1.2)) P _ w q (data_eq z m _)
    (source_eq z m _).symm).1 (hv _ (by rw [pieces_eq]; exact List.mem_map_of_mem hq))

theorem image_eq (P : ℝ) (h : ℕ) (w : MosaicMarks) (i : ℕ)
    (H : ST1.FlagSphere (ST1.representative z.2.1.1.1).1.val → ST1.Sphere) :
    (((finiteMosaicPieces (remark z m) P h w)[i]?).map fun q => H '' q.cell).getD ∅ =
      (((finiteMosaicPieces z P h w)[i]?).map fun q => H '' q.cell).getD ∅ := by
  refine (congrArg (fun l : List (MosaicPiece (remark z m)) => ((l[i]?).map fun q => H '' q.cell).getD ∅) (pieces_eq z m P h w)).trans ?_
  refine (congrArg (fun o : Option (MosaicPiece (remark z m)) => (o.map fun q => H '' q.cell).getD ∅) List.getElem?_map).trans ?_
  cases (finiteMosaicPieces z P h w)[i]? with
  | none => rfl
  | some q => exact congrArg (H '' ·) (P1115.cell_conv (M := z.2.1.1.1) (t := z.2.2) (u := (z.2.1.1.2,z.2.1.2))
      (v := (m,z.2.1.2)) q)

end one

end CriticalFK.P1704
