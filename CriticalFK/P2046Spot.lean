import CriticalFK.P2046Goals
import CriticalFK.P886Cells
import CriticalFK.P2051Repair

/-! P2046: the tiles at the places of a block are read from the countable code of the pieces, so it is a Borel event of sample and marks
that such a tile meets a given open set. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2046
open I01 P1856

theorem facePanel_base (x : PalmSample) (z : PeelState (ST1.representative x.2.1.1.1)) (e : PeelEvent (ST1.representative x.2.1.1.1)) :
    facePanel (P536.base x.2.1.1.1 x.2.2).2.1 z e = facePanel x.2.1 z e := by
  obtain ⟨s,_,_,_⟩ := e
  cases s <;> rfl

/-- Sides which one step of a sweep takes off. -/
def stepSides {n : ℕ+} {M : ST1.Decorated n} (o : Option (PeelState M)) (e : PeelEvent M) (f : PeelState M → PeelEvent M → RingPanel M) :
    List (S03.TutteSide M) :=
  match o with
  | none => []
  | some z => z.activeSides ++ (match e.step with
      | .bridge _ _ => []
      | .face _ _ => (f z e).sides 0 (f z e).outer) ++ e.child.sides

theorem sweep_sides {x : PalmSample} (a t u i j z w) (l : List (PeelEvent (ST1.representative x.2.1.1.1))) (o o') :
    (⟨.sweep a t u,i,j,z,w,l,o,o'⟩ : MosaicPiece x).sides = (List.finRange l.length).flatMap fun r : Fin l.length =>
      stepSides (if r.val = 0 then z else (l[r.val-1]?).map (·.after)) (l.get r) (facePanel x.2.1) := by
  refine congrArg (fun f => (List.finRange l.length).flatMap f) (funext fun r : Fin l.length => ?_)
  unfold stepSides MosaicPiece.eventBefore
  dsimp only
  generalize (if r.val = 0 then z else (l[r.val-1]?).map (·.after)) = y
  cases y with
  | none => rfl
  | some y =>
    dsimp only
    cases (l.get r).step <;> rfl

/-- The list of the sides of a piece does not see the tape. -/
theorem sides_toBase (x : PalmSample) (p : MosaicPiece x) (s : Bool) : (P536.withBit x s p).sides = p.sides := by
  have hp := P536.panel_toBase x p s
  obtain ⟨q,a,b,z,w,l,i,j⟩ := p
  cases q with
  | sweep _ _ _ =>
    have h1 : facePanel (P536.base x.2.1.1.1 x.2.2).2.1 = facePanel x.2.1 := funext fun z => funext fun e => facePanel_base x z e
    refine (sweep_sides (x := P536.base x.2.1.1.1 x.2.2) _ _ _ a b z w l i j).trans (Eq.trans ?_ (sweep_sides (x := x) _ _ _ a b z w l i j).symm)
    rw [h1]
  | central _ _ | chunk _ _ _ _ => exact congrArg (fun r => RingPanel.sides r i j) hp
  | face _ _ => exact congrArg (fun r => RingPanel.sides r 0 r.outer) hp
  | _ => rfl

/-- The corrected order of the sides (`P2051.rawSides`): a terminal disk is rooted at its active slot. -/
theorem rawSides_toBase (x : PalmSample) (p : MosaicPiece x) : P2051.rawSides (P536.toBase x p) = P2051.rawSides p := by
  have hs := sides_toBase x p (P536.freshBit x p)
  have hb := P536.bitAddress_fresh x p
  obtain ⟨q,a,b,z,w,l,i,j⟩ := p
  cases q with
  | terminal d t =>
    change (Option.map EmbeddedDisk.sides (Option.map (fun z : PeelState (ST1.representative x.2.1.1.1) => if b = 0 ∧
        ((mosaicCaller (P536.base x.2.1.1.1 x.2.2) (P536.bitAddress (P536.freshBit x _))).map (·.fresh)).getD false = true then z.disk else z.pointedDisk) w)).getD [] = _
    rw [hb]
    rfl
  | _ => exact hs

/-- The same for the installed order: a slice of the central ring begins with its first outer base. -/
theorem rawSides_toBase' (x : PalmSample) (p : MosaicPiece x) : P1856.rawSides (P536.toBase x p) = P1856.rawSides p := by
  have hp := P536.panel_toBase x p (P536.freshBit x p)
  have h0 := rawSides_toBase x p
  obtain ⟨q,a,b,z,w,l,i,j⟩ := p
  cases q with
  | central _ _ =>
    exact congrArg (fun r : RingPanel (ST1.representative x.2.1.1.1) =>
      let I := (List.finRange r.length).filter fun k => i ≤ r.baseIndex k ∧ r.baseIndex k < j
      let q := fun k => decide (r.outerBase k = true ∧ r.baseIndex k = i)
      ((I.filter q ++ I.filter fun k => !q k).filterMap r.flag).map (Sum.inl (β := S03.TutteTriangle (ST1.representative x.2.1.1.1)))) hp
  | _ => exact h0

/-- Lists of sides which do not see the tape. -/
def Blind (f : ∀ x : PalmSample, MosaicPiece x → List (S03.TutteSide (ST1.representative x.2.1.1.1))) : Prop :=
  ∀ x p, f _ (P536.toBase x p) = f x p

/-- `Scene.flag` reads such a list, in the present text and in the corrected one. -/
theorem flag_reads : ∃ f, Blind f ∧ ∀ (S : Scene) (a : Spot), S.flag a =
    (((S.piece a.1).bind fun p => (f S.real.sample p)[a.2.1]?).bind crossedFlag).map fun t => if a.2.2 then S03.seam S.map t else t := by
  exact ⟨fun _ p => P1856.rawSides p, rawSides_toBase', fun _ _ => rfl⟩

section reader
variable (f : ∀ x : PalmSample, MosaicPiece x → List (S03.TutteSide (ST1.representative x.2.1.1.1)))

/-- The flag at a place of a piece. -/
def flagSet {x : PalmSample} (n : ℕ) (b : Bool) (p : MosaicPiece x) : Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val) :=
  ((((f x p)[n]?).bind crossedFlag).map fun t => range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val
    (if b then S03.seam (ST1.representative x.2.1.1.1) t else t))).getD ∅

theorem flagSet_compact {x : PalmSample} (n : ℕ) (b : Bool) (p : MosaicPiece x) : IsCompact (flagSet f n b p) :=
  P536.getD_compact _ _ fun _ => isCompact_range (P536.flag_continuous _ _)

theorem flagSet_toBase (hf : Blind f) (x : PalmSample) (n : ℕ) (b : Bool) (p : MosaicPiece x) : flagSet f n b (P536.toBase x p) = flagSet f n b p := by
  unfold flagSet
  exact congrArg (fun l : List (S03.TutteSide (ST1.representative x.2.1.1.1)) => (((l[n]?).bind crossedFlag).map fun t =>
    range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val (if b then S03.seam (ST1.representative x.2.1.1.1) t else t))).getD ∅)
      (hf x p)

/-- The flag at a place of the block, from the code of the pieces. -/
def codeSpot (c : FiniteChartCode) (b : Fin c.blocks) (a : Spot) (d : P536.Code) : Set (ST1.FlagSphere d.map.1.val) :=
  ((((c.groups.getD b.val [])[a.1]?).bind fun i => d.2.2.2[i]?).map (flagSet f a.2.1 a.2.2)).getD ∅

theorem codeSpot_compact (c : FiniteChartCode) (b : Fin c.blocks) (a : Spot) (d : P536.Code) : IsCompact (codeSpot f c b a d) :=
  P536.getD_compact _ _ fun p => flagSet_compact _ _ _ p

/-- The flag at a place of the block. -/
def placeSet (c : FiniteChartCode) (b : Fin c.blocks) (a : Spot) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val) := ((blockPiece c b x P m a.1).map (flagSet f a.2.1 a.2.2)).getD ∅

theorem codeSpot_eq (hf : Blind f) (c : FiniteChartCode) (b : Fin c.blocks) (a : Spot) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    codeSpot f c b a (P536.codeOf P c.key.requests x m) = placeSet f c b a x P m := by
  have key : (((c.groups.getD b.val [])[a.1]?).bind fun i => (P536.codeOf P c.key.requests x m).2.2.2[i]?) =
        (blockPiece c b x P m a.1).map (P536.toBase x) := by
    refine (congrArg (Option.bind _) (funext fun i => List.getElem?_map)).trans ?_
    change _ = (((c.groups.getD b.val [])[a.1]?).bind fun i => (finiteMosaicPieces x P c.key.requests m)[i]?).map (P536.toBase x)
    cases (c.groups.getD b.val [])[a.1]? <;> rfl
  refine (congrArg (fun o : Option (MosaicPiece (P536.base x.2.1.1.1 x.2.2)) => (o.map (flagSet f a.2.1 a.2.2)).getD ∅) key).trans ?_
  unfold placeSet
  cases blockPiece c b x P m a.1 with
  | none => rfl
  | some p => exact flagSet_toBase f hf x _ _ p

theorem spot_eq (hf : ∀ (S : Scene) (a : Spot), S.flag a =
    (((S.piece a.1).bind fun p => (f S.real.sample p)[a.2.1]?).bind crossedFlag).map fun t => if a.2.2 then S03.seam S.map t else t) (S : Scene) (a : Spot) :
    S.spot a = S.real.placement '' placeSet f S.code S.block a S.real.sample S.real.scale S.real.marks := by
  unfold Scene.spot placeSet
  rw [hf]
  unfold Scene.piece
  cases blockPiece S.code S.block S.real.sample S.real.scale S.real.marks a.1 with
  | none => simp
  | some p =>
    simp only [Option.bind_some, Option.map_some, Option.getD_some]
    unfold flagSet
    cases ((f S.real.sample p)[a.2.1]?).bind crossedFlag with
    | none => simp
    | some t => rfl

end reader

/-- **It is a Borel event that the tile at a place meets an open set.** -/
theorem spot_hits (C : Case) (hf : ∀ j, Measurable (C.x.primary.finite j)) (hc : HasMeasurableCharts C.x.primary) (hs : Measurable C.x.sphere)
    (j : ℕ) (a : Spot) {O : Set ST1.Sphere} (hO : IsOpen O) : MeasurableSet {s | ((C.scene j s).spot a ∩ O).Nonempty} := by
  obtain ⟨f, hf0, hf1⟩ := flag_reads
  let K : ∀ s : C.Ω × MosaicMarks, Set ST1.Sphere := fun s => C.x.primary.placement s.1 j ''
    placeSet f C.c C.b a (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2
  have hm : Measurable fun z : C.Ω × MosaicMarks => (C.x.primary.finite j z.1,z.2) := ((hf j).comp measurable_fst).prodMk measurable_snd
  have h1 : ∀ B : Set ST1.Sphere, IsCompact B → MeasurableSet {s | (K s ∩ B).Nonempty} := fun B hB => by
    refine P536.hit_measurable C.x.primary j (hf j) (hc j).1 (fun d : P536.Code => d.1)
      (fun d => d.2.1) (codeSpot f C.c C.b a) (codeSpot_compact f C.c C.b a) Prod.fst measurable_fst _
      ((P536.codeOf_measurable (C.x.primary.scale j) C.c.key.requests).comp hm) _ (fun z => ?_) hB
    exact congrArg (fun K => (⟨_,_,K⟩ : Σ k, Σ M : ST1.F (ST4.size k), Set (ST1.FlagSphere (ST1.representative M).1.val)))
      (codeSpot_eq f hf0 C.c C.b a (C.x.primary.finite j z.1) (C.x.primary.scale j) z.2).symm
  have h2 : Measurable fun s => P591.placesOf (K s) := by
    refine measurable_pi_iff.2 fun i => measurable_to_bool ?_
    obtain ⟨F,hF,hF',hFU,-⟩ := (P591.ballUnion_open i).exists_iUnion_isClosed
    have he : (fun s => P591.placesOf (K s) i) ⁻¹' {true} = ⋃ n, {s | (K s ∩ F n).Nonempty} := by
      ext z
      simp only [mem_preimage, P591.placesOf, mem_singleton_iff, decide_eq_true_eq, mem_iUnion, mem_ofPred_eq]
      rw [← hFU, inter_iUnion, nonempty_iUnion]
    rw [he]
    exact MeasurableSet.iUnion fun n => h1 _ (hF n).isCompact
  have h3 : Measurable fun s : C.Ω × MosaicMarks => P591.placesOf (gaugeMap C.g (C.x.sphere s.1).1 '' K s) := by
    have he : (fun s : C.Ω × MosaicMarks => P591.placesOf (gaugeMap C.g (C.x.sphere s.1).1 '' K s)) =
        fun s => P591.gaugeRead C.g ((C.x.sphere s.1).1,P591.placesOf (K s)) := funext fun s => P591.gaugeRead_eq _ _ _
    rw [he]
    exact (P591.gaugeRead_measurable C.g).comp ((measurable_fst.comp (hs.comp measurable_fst)).prodMk h2)
  have hO' : IsOpen (C.move.symm ⁻¹' O) := hO.preimage C.move.symm.continuous
  have h4 : {s | ((C.scene j s).spot a ∩ O).Nonempty} =
      ⋃ i, ⋃ (_ : ballUnion i ⊆ C.move.symm ⁻¹' O), {s | P591.placesOf (gaugeMap C.g (C.x.sphere s.1).1 '' K s) i = true} := by
    ext s
    have h5 : (C.scene j s).spot a = C.move.symm '' (gaugeMap C.g (C.x.sphere s.1).1 '' K s) := by
      rw [spot_eq f hf1, image_image, image_image]
      rfl
    simp only [mem_ofPred_eq, mem_iUnion, h5, P591.placesOf, decide_eq_true_eq]
    constructor
    · rintro ⟨-, ⟨y, hy, rfl⟩, hz⟩
      obtain ⟨i, h6, h7⟩ := P591.exists_ballUnion isCompact_singleton hO' (singleton_subset_iff.2 hz)
      exact ⟨i, h7, y, hy, h6 rfl⟩
    · rintro ⟨i, hi, y, hy, h6⟩
      exact ⟨_, ⟨y, hy, rfl⟩, hi h6⟩
  rw [h4]
  exact .iUnion fun i => .iUnion fun _ => ((measurable_pi_apply i).comp h3) (measurableSet_singleton true)

end CriticalFK.P2046
