import CriticalFK.P564KeyBorel
import CriticalFK.I01DefsChartCompiler

/-! P536: the list of raw pieces, the mark keys and the chart code are functions of countable
Borel codes of the marked map, the tape and the marks. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P536
open I01 P564

/-- The map M with its flag t, fixed area marks and the zero tape. -/
abbrev base {k : ℕ} (M : ST1.F (ST4.size k)) (t : ST1.Flag (ST4.size k)) : PalmSample :=
  tapeAt M t (ST1.cornerMarks _,fun _ => 0)

/-- Size, map, central flag and list of pieces. -/
abbrev Code := Σ k : ℕ, Σ M : ST1.F (ST4.size k), Σ t : ST1.Flag (ST4.size k),
  List (MosaicPiece (base M t))

instance : Countable Code := by infer_instance
instance : MeasurableSpace Code := ⊤
instance : DiscreteMeasurableSpace Code := ⟨fun _ => trivial⟩

abbrev Code.map (d : Code) : ST1.Decorated (ST4.size d.1) := ST1.representative d.2.1

/-- An address whose caller is fresh at every base sample (the blue root), and an address without
a caller (its selector has the cutoff 0). They carry one bit inside of a request. -/
def bitAddress : Bool → S12.Address
  | true => []
  | false => [Encodable.encode ((false,0,0) : Bool × ℚ × ℕ) + 1]

/-- The piece, read as a piece of the base sample. The interface of a terminal reads whether its
caller is fresh; this bit s is kept in the address, which no other reader of a terminal sees. -/
def withBit (x : PalmSample) (s : Bool) (p : MosaicPiece x) :
    MosaicPiece (base x.2.1.1.1 x.2.2) :=
  { conv (M := x.2.1.1.1) (t := x.2.2) (x.2.1.1.2,x.2.1.2) (ST1.cornerMarks _,fun _ => 0) p with
    request := match p.request with
      | .terminal _ t => .terminal (bitAddress s) t
      | q => q }

/-- The caller of the piece is fresh. -/
def freshBit (x : PalmSample) (p : MosaicPiece x) : Bool :=
  ((mosaicCaller x p.request.address).map (·.fresh)).getD false

def toBase (x : PalmSample) (p : MosaicPiece x) : MosaicPiece (base x.2.1.1.1 x.2.2) :=
  withBit x (freshBit x p) p

theorem descend_none (x : PalmSample) (c : FanCaller (ST1.representative x.2.1.1.1)) :
    descendMosaicCaller x c [Encodable.encode ((false,0,0) : Bool × ℚ × ℕ)] = none := by
  rw [descendMosaic_cons]
  simp [pick]

/-- The base sample reads the bit back from the address. -/
theorem bitAddress_fresh (x : PalmSample) (p : MosaicPiece x) :
    ((mosaicCaller (base x.2.1.1.1 x.2.2) (bitAddress (freshBit x p))).map (·.fresh)).getD false =
      freshBit x p := by
  cases hb : freshBit x p with
  | false =>
    change (((embeddedCut (markedLoop (base x.2.1.1.1 x.2.2))).bind fun pair =>
      descendMosaicCaller (base x.2.1.1.1 x.2.2) (freshCaller _ pair.1 true)
        [Encodable.encode ((false,0,0) : Bool × ℚ × ℕ)]).map (·.fresh)).getD false = false
    simp only [descend_none]
    cases embeddedCut (markedLoop (base x.2.1.1.1 x.2.2)) <;> rfl
  | true =>
    change (((embeddedCut (markedLoop x)).bind fun pair =>
      some (freshCaller (base x.2.1.1.1 x.2.2).2.1 pair.1 true)).map (·.fresh)).getD false = true
    cases hc : embeddedCut (markedLoop x) with
    | some pair => rfl
    | none =>
      have h0 : mosaicCaller x p.request.address = none := by
        unfold mosaicCaller
        rw [hc]
        rfl
      simp [freshBit, h0] at hb

def codeOf (P : ℝ) (h : ℕ) (x : PalmSample) (m : MosaicMarks) : Code :=
  ⟨x.1,x.2.1.1.1,x.2.2,(finiteMosaicPieces x P h m).map (toBase x)⟩

theorem codeOf_measurable (P : ℝ) (h : ℕ) :
    Measurable fun z : PalmSample × MosaicMarks => codeOf P h z.1 z.2 := by
  refine measurable_glue (f := codeOf P h)
    (sampleCode_measurable ⟨⟨h,[]⟩,[],[],[],[]⟩) (fun x => ?_) ?_
  · exact (measurable_of_countable (fun l : List (MosaicPiece x) =>
      (⟨x.1,x.2.1.1.1,x.2.2,l.map (toBase x)⟩ : Code))).comp (finiteMosaicPieces_measurable x P h)
  · rintro ⟨k,⟨⟨M,a⟩,u⟩,t⟩ ⟨k',⟨⟨M',a'⟩,u'⟩,t'⟩ he
    simp only [sampleCode, Sigma.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    simp only [heq_eq_eq, Sigma.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    simp only [heq_eq_eq, Prod.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    funext m
    have hp := pieces_of_tapeData (u := (a,u)) (v := (a',u')) he P m
    have : (finiteMosaicPieces (tapeAt M t (a,u)) P h m).map (toBase (tapeAt M t (a,u))) =
        (finiteMosaicPieces (tapeAt M t (a',u')) P h m).map (toBase (tapeAt M t (a',u'))) := by
      refine Eq.trans ?_ (congrArg (List.map (toBase (tapeAt M t (a',u')))) hp).symm
      rw [List.map_map]
      refine List.map_congr_left fun p hm => ?_
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.1 hm
      have hb : freshBit (tapeAt M t (a,u)) p =
          freshBit (tapeAt M t (a',u')) (conv (a,u) (a',u') p) :=
        congrArg (fun o : Option (FanCaller (ST1.representative M)) =>
          (o.map fun c : FanCaller (ST1.representative M) => c.fresh).getD false)
          (congrArg Prod.fst (data_of_tapeData (u := (a,u)) (v := (a',u')) he _ (request_mem hi)))
      exact congrArg (fun s => withBit (tapeAt M t (a,u)) s p) hb
    exact congrArg (fun l => (⟨k,M,t,l⟩ : Code)) this

/-! The geometry of a piece does not see the tape, whatever the bit is. For `toBase` the bit is
`freshBit x p`. -/

theorem panel_toBase (x : PalmSample) (p : MosaicPiece x) (s : Bool := false) :
    (withBit x s p).panel = p.panel := by
  have hp := panel_conv (M := x.2.1.1.1) (t := x.2.2) (u := (x.2.1.1.2,x.2.1.2))
    (v := (ST1.cornerMarks _,fun _ => 0)) p
  obtain ⟨q,a,b,z,w,l,i,j⟩ := p
  cases q <;> exact hp

theorem exposed_toBase (x : PalmSample) (z : PeelState (ST1.representative x.2.1.1.1))
    (e : PeelEvent (ST1.representative x.2.1.1.1)) :
    exposedOperation (base x.2.1.1.1 x.2.2).2.1 z e = exposedOperation x.2.1 z e := by
  obtain ⟨s,_,_,_⟩ := e
  cases s <;> rfl

theorem cell_toBase (x : PalmSample) (p : MosaicPiece x) (s : Bool := false) :
    (withBit x s p).cell = p.cell := by
  have hp := panel_toBase x p s
  obtain ⟨q,a,b,z,w,l,i,j⟩ := p
  cases q with
  | sweep _ _ _ =>
    refine iUnion_congr fun r : Fin l.length => ?_
    refine congrArg (l[r].child.cell ∪ ·) ?_
    refine congrArg (fun F : PeelState (ST1.representative x.2.1.1.1) → Set _ =>
      ((if r.val = 0 then z else (l[r.val-1]?).map (·.after)).map F).getD ∅) ?_
    funext y
    exact exposed_toBase x y _
  | central _ _ | chunk _ _ _ _ => exact congrArg (fun r => RingPanel.slice r i j) hp
  | face _ _ => exact congrArg (fun r => RingPanel.slice r 0 r.outer) hp
  | _ => rfl

theorem star_toBase (x : PalmSample) (p : MosaicPiece x) (s : Bool := false) :
    (withBit x s p).star = p.star := by
  have hc := cell_toBase x p s
  exact congrArg (fun K : Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val) =>
    ⋃ t : ST1.Flag (ST4.size x.1), ⋃ (_ : ∃ i : Fin 3,
      ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t (ST1.triangleCorner i) ∈ K),
        Set.range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t)) hc

theorem outputs_toBase (x : PalmSample) (p : MosaicPiece x) :
    (toBase x p).outputs = p.outputs := by
  have hp := panel_toBase x p (freshBit x p)
  obtain ⟨q,a,b,z,w,l,i,j⟩ := p
  cases q with
  | central _ _ => exact congrArg (fun r => [RingPanel.interface r i j true,
      RingPanel.interface r i j false]) hp
  | face _ _ | chunk _ _ _ _ =>
    cases w with
    | none => rfl
    | some w => exact congrArg (fun r => [(RingPanel.interface r i j true).filter
        (fun a => a.1 ∈ w.disk.boundary), RingPanel.interface r i j false]) hp
  | sweep _ _ _ => cases z <;> cases w <;> rfl
  | _ => rfl

theorem holdsRoot_toBase (x : PalmSample) (p : MosaicPiece x) :
    (toBase x p).holdsRoot = p.holdsRoot := by
  have hp := panel_toBase x p (freshBit x p)
  obtain ⟨q,a,b,z,w,l,i,j⟩ := p
  cases q with
  | chunk _ _ _ _ => exact congrArg (fun r : RingPanel (ST1.representative x.2.1.1.1) =>
      ∃ s : Fin r.length, s.val = 0 ∧ i ≤ r.baseIndex s ∧ r.baseIndex s < j) hp
  | _ => rfl

theorem inputs_toBase (x : PalmSample) (p : MosaicPiece x) :
    (toBase x p).inputs = p.inputs := by
  have hp := holdsRoot_toBase x p
  have hb := bitAddress_fresh x p
  obtain ⟨q,a,b,z,w,l,i,j⟩ := p
  cases q with
  | bridge _ _ => cases z with
    | none => rfl
    | some z => cases l <;> rfl
  | face _ _ | chunk _ _ _ _ =>
    cases z with
    | none => rfl
    | some z =>
      cases l with
      | nil => rfl
      | cons e l => exact congrArg (fun r : Prop => if r then
          z.freshSides (e.after.disk.boundary ++ e.child.boundary) else []) hp
  | sweep _ _ _ => cases z <;> cases w <;> rfl
  | terminal _ _ =>
    cases w with
    | none => rfl
    | some w => exact congrArg (fun r : Bool => if b = 0 ∧ r = true
        then [w.disk.boundary.zipIdx] else
          [(w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx,
            sideLabels w.frame .right]) hb
  | _ => rfl

end CriticalFK.P536
