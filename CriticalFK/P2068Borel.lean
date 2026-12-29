import CriticalFK.P1995Read
import CriticalFK.P2068Density

/-! P2068, part 2: the exact cuts of y over the points of x are a Borel set. The cell of a jump and the cell of a caller are read from the countable codes of P536; a caller is the terminal piece at time 0. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2068
open I01 P701 P1621 P1622 P598 P1998 P1995 P536

/-- Cell of the disk cut off by the first event of the piece number i, read from a code. -/
def jumpCell (i : ℕ) (d : Code) : Set (ST1.FlagSphere d.map.1.val) := (((d.2.2.2[i]?).bind (·.events.head?)).map (·.child.cell)).getD ∅

/-- The list with one terminal piece: the whole caller at the address A. -/
def wholeCaller (A : S12.Address) : ℕ := Encodable.encode ([.terminal A .start] : MosaicRequests)

variable {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)

theorem callerAt_eq (ω : Ω) (A : S12.Address) (m : MosaicMarks) : callerAt x ω A = pieceAt x (wholeCaller A) (ω,m) 0 := by
  unfold callerAt pieceAt
  congr 1; funext j
  have e : mosaicRequests (wholeCaller A) = [.terminal A .start] := by simp [mosaicRequests, wholeCaller]
  congr 1
  simp only [finiteMosaicPieces, e, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.map_some, Option.getD_some,
    readMosaicPiece, MosaicPiece.cell, MosaicRequest.address, requestStep, mosaicState, ite_true]
  cases mosaicCaller (x.primary.finite j ω) A <;> rfl

variable {κ : SurfaceKind} {x}

theorem pieceAt_places (hx : IsSurface κ x) (h i : ℕ) : Measurable fun p : Ω × MosaicMarks => P591.placesOf (pieceAt x h p i) := by
  obtain ⟨hf,hs,hc⟩ := P886.surface_borel κ x hx
  have e : (fun p : Ω × MosaicMarks => P591.placesOf (pieceAt x h p i)) = fun p => P591.gaugeRead .marks ((x.sphere p.1).1,
      P591.placesOf (spatialUpperLimit fun j => retainedCell x.primary j p.1 h p.2 i)) := by
    funext p
    unfold pieceAt
    rw [P591.gaugePlacement_image, P591.gaugeRead_eq]
    refine congrArg (fun S => P591.gaugeRead .marks ((x.sphere p.1).1,P591.placesOf (spatialUpperLimit S))) (funext fun j => ?_)
    unfold retainedCell mosaicPieceAt
    cases (finiteMosaicPieces (x.primary.finite j p.1) (x.primary.scale j) h p.2)[i]? with
    | none => simp
    | some q => rfl
  rw [e]
  exact (P591.gaugeRead_measurable .marks).comp ((measurable_fst.comp (hs.comp measurable_fst)).prodMk
    (P1994.places_measurable fun j _ C hC => P536.cell_hits x.primary j h (hf j) (hc j).1 i C hC))

theorem callerAt_places (hx : IsSurface κ x) (A : S12.Address) : Measurable fun ω : Ω => P591.placesOf (callerAt x ω A) := by
  have h := (pieceAt_places hx (wholeCaller A) 0).comp (measurable_id.prodMk (measurable_const (a := ((fun _ => 0,[]) : MosaicMarks))))
  convert h using 2 with ω
  exact congrArg P591.placesOf (callerAt_eq x ω A _)

theorem jumpCell_eq (h i : ℕ) (P : ℝ) (z : PalmSample) (m : MosaicMarks) :
    jumpCell i (codeOf P h z m) = (((((finiteMosaicPieces z P h m)[i]?).bind (·.events.head?)).map (·.child.cell)).getD ∅ : Set (ST1.FlagSphere (ST1.representative z.2.1.1.1).1.val)) := by
  have he : (codeOf P h z m).2.2.2[i]? = ((finiteMosaicPieces z P h m)[i]?).map (toBase z) := List.getElem?_map
  unfold jumpCell
  rw [he]
  cases (finiteMosaicPieces z P h m)[i]? with
  | none => rfl
  | some p => rfl

theorem jumpAt_places (hx : IsSurface κ x) (h i : ℕ) : Measurable fun p : Ω × MosaicMarks => P591.placesOf (jumpAt x h p i) := by
  obtain ⟨hf,hs,hc⟩ := P886.surface_borel κ x hx
  have e : (fun p : Ω × MosaicMarks => P591.placesOf (jumpAt x h p i)) = fun p : Ω × MosaicMarks => P591.gaugeRead .marks ((x.sphere p.1).1,
      P591.placesOf (spatialUpperLimit fun j => x.primary.placement p.1 j ''
        (jumpCell i (codeAt x.primary j h p) : Set (ST1.FlagSphere (ST1.representative (x.primary.finite j p.1).2.1.1.1).1.val)))) := by
    funext p
    unfold jumpAt
    rw [P591.gaugePlacement_image, P591.gaugeRead_eq]
    refine congrArg (fun S => P591.gaugeRead .marks ((x.sphere p.1).1,P591.placesOf (spatialUpperLimit S))) (funext fun j => ?_)
    exact congrArg (fun S => x.primary.placement p.1 j '' S) (jumpCell_eq h i (x.primary.scale j) (x.primary.finite j p.1) p.2).symm
  rw [e]
  exact (P591.gaugeRead_measurable .marks).comp ((measurable_fst.comp (hs.comp measurable_fst)).prodMk
    (P1994.places_measurable fun j _ C hC => P536.placed_hit x.primary j h (hf j) (hc j).1 (jumpCell i) (fun d => getD_compact _ _ fun e => disk_compact _) hC))

/-! Equality of closed sets through the similarity. -/

theorem moved_places {A : Type} [MeasurableSpace A] {S : A → Set ST1.Sphere} (hS : Measurable fun p => P591.placesOf (S p)) (z : ℂ) {a : ℂ} (ha : a ≠ 0) :
    Measurable fun p => P591.placesOf (affineSphere z a ⁻¹' S p) := by
  refine measurable_pi_iff.2 fun i => measurable_to_bool ?_
  have : (fun p => P591.placesOf (affineSphere z a ⁻¹' S p) i) ⁻¹' {true} = ⋃ i', {p | ballUnion i' ⊆ affineSphere z a '' ballUnion i} ∩ {p | P591.placesOf (S p) i' = true} := by
    ext p
    simp only [mem_preimage, mem_singleton_iff, P591.placesOf, decide_eq_true_eq, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact P1625.meets_moved z ha _ i
  rw [this]
  exact .iUnion fun i' => (MeasurableSet.const _).inter (((measurable_pi_apply i').comp hS) (measurableSet_singleton true))

theorem same_measurable {A : Type} [MeasurableSpace A] {S S' : A → Set ST1.Sphere} (hS : Measurable fun p => P591.placesOf (S p)) (hS' : Measurable fun p => P591.placesOf (S' p))
    (cS : ∀ p, IsClosed (S p)) (cS' : ∀ p, IsClosed (S' p)) (z : ℂ) {a : ℂ} (ha : a ≠ 0) : MeasurableSet {p | S' p = affineSphere z a ⁻¹' S p} := by
  obtain ⟨B,hB⟩ := P1625.affine_homeo z ha
  convert measurableSet_eq_fun hS' (moved_places hS z ha) using 1
  ext p
  refine ⟨fun h => congrArg _ h,fun h => places_inj (cS' p) ?_ h⟩
  rw [← hB]; exact (cS p).preimage B.continuous

/-- **The exact cuts are a Borel set.** -/
theorem exact_measurable {Ω' : Type} [MeasurableSpace Ω'] {κ' : SurfaceKind} {y : RawSurfaceData Ω'} (hx : IsSurface κ x) (hy : IsSurface κ' y) (z : ℂ) {a : ℂ} (ha : a ≠ 0) (e : LocalChartType)
    (h' : ℕ) (l' : List ℕ) : MeasurableSet {q : ((Ω × MosaicMarks) × Ω') × Seeds | Exact x y z a e q.1.1 q.1.2 h' l' q.2} := by
  have mp : Measurable fun q : ((Ω × MosaicMarks) × Ω') × Seeds => q.1.1 := measurable_fst.fst
  have my : Measurable fun q : ((Ω × MosaicMarks) × Ω') × Seeds => ((q.1.2,(q.2,l')) : Ω' × MosaicMarks) := measurable_fst.snd.prodMk (measurable_snd.prodMk measurable_const)
  have h1 : MeasurableSet {q : ((Ω × MosaicMarks) × Ω') × Seeds | SameForm (mosaicRequests e.1.key.requests) (mosaicRequests h')} := .const _
  have h2 : MeasurableSet {q : ((Ω × MosaicMarks) × Ω') × Seeds | marksHaveShape (mosaicRequests h') (q.2,l')} := .const (marksHaveShape (mosaicRequests h') ((fun _ => 0 : Seeds),l'))
  have h3 : MeasurableSet {q : ((Ω × MosaicMarks) × Ω') × Seeds | ∀ r ∈ mosaicRequests h', ∀ t ∈ r.times, t.Interior (q.2,l')} := by
    simp only [ofPred_forall]
    refine .iInter fun r => .iInter fun _ => .iInter fun t => .iInter fun _ => ?_
    cases t with
    | mark lo hi k =>
      have m : Measurable fun q : ((Ω × MosaicMarks) × Ω') × Seeds => mosaicTime (q.2,l') (.mark lo hi k) := by unfold mosaicTime; fun_prop
      exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((measurableSet_lt measurable_const m).inter (measurableSet_lt m measurable_const)))
    | _ => exact .const True
  have h4 : MeasurableSet {q : ((Ω × MosaicMarks) × Ω') × Seeds | ∀ key, q.2 key ∈ Ioo (0 : ℝ) 1} := by
    simp only [ofPred_forall]
    exact .iInter fun key => ((measurable_pi_apply key).comp measurable_snd) measurableSet_Ioo
  have h5 : MeasurableSet {q : ((Ω × MosaicMarks) × Ω') × Seeds | ∀ i, pieceAt y h' (q.1.2,(q.2,l')) i = affineSphere z a ⁻¹' pieceAt x e.1.key.requests q.1.1 i} := by
    rw [ofPred_forall]
    exact .iInter fun i => same_measurable ((pieceAt_places hx _ i).comp mp) ((pieceAt_places hy _ i).comp my) (fun _ => limit_closed _) (fun _ => limit_closed _) z ha
  have h6 : MeasurableSet {q : ((Ω × MosaicMarks) × Ω') × Seeds | ∀ (i : ℕ) (r : MosaicRequest), (mosaicRequests e.1.key.requests)[i]? = some r → r.isJump = true →
      jumpAt y h' (q.1.2,(q.2,l')) i = affineSphere z a ⁻¹' jumpAt x e.1.key.requests q.1.1 i} := by
    simp only [ofPred_forall]
    exact .iInter fun i => .iInter fun r => .iInter fun _ => .iInter fun _ =>
      same_measurable ((jumpAt_places hx _ i).comp mp) ((jumpAt_places hy _ i).comp my) (fun _ => limit_closed _) (fun _ => limit_closed _) z ha
  have h7 : MeasurableSet {q : ((Ω × MosaicMarks) × Ω') × Seeds | ∀ (i : ℕ) (r r' : MosaicRequest), (mosaicRequests e.1.key.requests)[i]? = some r → (mosaicRequests h')[i]? = some r' →
      ∀ n ≤ r.address.length, callerAt y q.1.2 (r'.address.take n) = affineSphere z a ⁻¹' callerAt x q.1.1.1 (r.address.take n)} := by
    simp only [ofPred_forall]
    exact .iInter fun i => .iInter fun r => .iInter fun r' => .iInter fun _ => .iInter fun _ => .iInter fun n => .iInter fun _ =>
      same_measurable ((callerAt_places hx _).comp (measurable_fst.comp mp)) ((callerAt_places hy _).comp measurable_fst.snd) (fun _ => limit_closed _) (fun _ => limit_closed _) z ha
  convert (h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter h7)))))).inter (MeasurableSet.const (∃ κ : S12.Address → ℚ, (∀ n, 0 < κ n) ∧ ∀ n s, P865.Occurs (mosaicRequests h') (P873.child n s) → ∃ f ρ, s = P865.kid f (κ n) ρ))
    |>.inter (MeasurableSet.const (∀ (i j : ℕ) (a : S12.Address) (t : MosaicTime) (r : MosaicRequest), (mosaicRequests h')[i]? = some (.terminal a t) → (mosaicRequests h')[j]? = some r →
      P1752.isCut r = true → i < j → Encodable.encode a ≠ j)) using 1
  ext q
  exact ⟨fun h => ⟨⟨⟨h.form,h.shape,h.bands,h.cube,h.pieces,h.jumps,h.callers⟩,h.cut⟩,h.free⟩,fun ⟨⟨⟨h1,h2,h3,h4,h5,h6,h7⟩,h8⟩,h9⟩ => ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩⟩

end CriticalFK.P2068
